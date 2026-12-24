"""Exact raw-reading regression plus tuple-vs-packed state crosscheck."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import importlib.util

if not __debug__:
    raise RuntimeError("Assertions are required")
spec = importlib.util.spec_from_file_location("rate", Path(__file__).with_name("verify_4a_record.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

def packrow(row): return sum(v << (5*i) for i,v in enumerate(sorted(row)))
def pack3(rows): return sum(v << (15*i) for i,v in enumerate(sorted(rows)))
def tuplepack(rows): return pack3(tuple(packrow(row) for row in rows))
def to_table(state): return tuple(state[i:i+3] for i in (0,3,6))
def check_table(table):
    exact = min(map(min,table))
    key = tuplepack(table)
    assert V.packed_minimum(key) == exact
    old = key & 31
    assert old >= exact
    return old > exact

witness = ((1,0,0),(1,0,1),(2,0,0),(2,0,1))
table = tuple(tuple(sum(r != u and h != (v+c*r)%3 for u,v,c in witness)
                    for h in range(3)) for r in range(3))
assert check_table(table) and min(map(min,table)) == 0
assert tuplepack(table) == 4535553656865
steps = [tuple(int(r != u and h != (v+c*r)%3) for r,h in product(range(3),repeat=2))
         for u,v,c in product(range(3),repeat=3)]
states = Counter({(0,)*9:1})
for n,expected_bad in enumerate((0,0,2916,87480),1):
    nxt = Counter()
    for a,count in states.items():
        for b in steps:
            nxt[tuple(x+y for x,y in zip(a,b))] += count
    states = nxt
    bad = sum(count for state,count in states.items() if check_table(to_table(state)))
    assert sum(states.values()) == 27**n and bad == expected_bad
    print(f"raw tag-2 n={n}: {bad}/{27**n} old extraction overstated; repaired all")

@cache
def step_tuple(row):
    return tuple(tuple(sorted(x+(i!=h) for i,x in enumerate(row))) for h in range(4))
p = V.p2/(V.p1+V.p2)
d = p.numerator
o = 9*(p.denominator-d)
den = 27*p.denominator
T = {((0,0,0),)*3:1}
P = {0:1}
for n,expected_count in enumerate((2,9,34,117,355,1002,2545,6009),1):
    tn = defaultdict(int)
    pn = defaultdict(int)
    for rows,c in T.items():
        for i in range(3):
            a,b,e = rows[i],step_tuple(rows[(i+1)%3]),step_tuple(rows[(i+2)%3])
            tn[tuple(sorted((a,b[3],e[3])))]+=o*c
            for x,y in product(b[:3],e[:3]):
                tn[tuple(sorted((a,x,y)))]+=d*c
    for key,c in P.items():
        rows = tuple((key>>(15*i))&32767 for i in range(3))
        for i in range(3):
            a,b,e = rows[i],V.step_packed_row(rows[(i+1)%3]),V.step_packed_row(rows[(i+2)%3])
            pn[pack3((a,b[3],e[3]))]+=o*c
            for x,y in product(b[:3],e[:3]):
                pn[pack3((a,x,y))]+=d*c
    assert len(tn) == expected_count
    assert sum(tn.values()) == sum(pn.values()) == den**n
    assert {tuplepack(k):v for k,v in tn.items()} == pn
    reference = [0]*(n+1)
    repaired = reference.copy()
    old = reference.copy()
    for k,c in tn.items(): reference[min(map(min,k))]+=c
    for k,c in pn.items():
        repaired[V.packed_minimum(k)]+=c
        old[k&31]+=c
    assert reference == repaired
    for cutoff in range(n+1):
        assert sum(old[cutoff:])>=sum(repaired[cutoff:])
    print(f"mixed-tag n={n}: {len(tn)} states, exact counts and repaired bins agree")
    T,P=tn,pn
print("PASS independent raw and tuple/packed discount regression")
