from pathlib import Path
from fractions import Fraction as F
import inspect,sys,json
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d/'endpoint_replay'))
import verify_grouped_variance as V
# Instrument only the previously used source function to expose its integer
# minimum histogram before evaluation. Replay implementation is copied to a
# separate namespace; original unchanged.
src=inspect.getsource(V.compute_discounts)
needle="        den_n = den ** n\n"
assert src.count(needle)==1
# Record no normalized probabilities, only exact integer bins and denominator.
ns=vars(V).copy(); ns['_capture']={}
src=src.replace(needle,needle+"        _capture[n] = (tuple(bins), den_n)\n")
exec(src,ns)
result=ns['compute_discounts']()
capt=ns['_capture']
fresh={}
for line in (d/'discount_fresh.csv').read_text().splitlines():
    n,i,b,den=line.split(',')
    n=int(n);i=int(i);b=int(b,16);den=int(den,16)
    fresh.setdefault(n, [[],den])[0].append((i,b))
for n,(raw,den) in fresh.items():
    vals=[b for i,b in sorted(raw)]
    assert tuple(vals)==capt[n][0] and den==capt[n][1],n
assert set(fresh)==set(capt)==set(range(1,16))
# Independent moment evaluation and capped binomial propagation with the
# same outward floor convention, comparing all 11*208 values.
U2=1<<96; U=V.U; t=V.t_tilt
cost=[[0] for _ in range(V.K_MOM)]
for n,(raw,den) in sorted(fresh.items()):
    for k in range(1,V.K_MOM+1):
        total=0
        for i,b in raw:
            frac=1-t**(-9*i); dl=frac*U2//1
            total+=b*(U*dl**k//U2**k)
        cost[k-1].append(total//den)
p=V.p1+V.p2
ours=[]
for row in cost:
    prev=row[:];q=[prev[0]]
    for x in range(V.W):
        prev=[((1-p)*prev[i]+p*prev[min(i+1,V.N_CAP)])//1 for i in range(V.N_CAP+1)]
        q.append(prev[0])
    ours.append(q)
assert ours==result
out={'depths':len(fresh),'minimum_hist_cells':sum(len(v[0]) for v in fresh.values()),
     'outward_moment_cells':sum(map(len,ours)),'all_exact_matches':True}
(d/'discount_compare.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
