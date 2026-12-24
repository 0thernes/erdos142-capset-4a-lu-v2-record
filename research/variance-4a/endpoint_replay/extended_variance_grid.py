"""Exact conditional variance from private a and b coefficient integration.
S = tag1 shared u, F = tag1 free u, T = tag2 shared c/free u,v.
"""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from math import lcm
from pathlib import Path
ROOT=Path(__file__).resolve().parent
N=12
TMAX=5
def read_counts():
    data=defaultdict(dict);ds={}
    for line in (ROOT/"private_extended_counts.csv").read_text(encoding="ascii").splitlines():
        s,f,t,m,n,c,den=map(int,line.split(","))
        assert min(s,f,t)>=0 and s+f+t<=N and t<=TMAX and min(m,n)>=0 and max(m,n)<=s+f+t
        assert c>0 and den==3**s*9**f*243**t and (m,n) not in data[s,f,t]
        data[s,f,t][m,n]=c;ds[s,f,t]=den
    assert len(data)==sum(1 for s in range(N+1) for f in range(N+1-s) for t in range(min(TMAX,N-s-f)+1))
    for key,d in data.items():
        assert sum(d.values())==ds[key] and all(c==d[n,m] for (m,n),c in d.items())
    return data

def raw_replay(data):
    # Direct 18-reading pairs, with actually shared type-specific variables.
    s=[tuple(int(r!=u) for r,h in product(range(3),repeat=2))*2 for u in range(3)]
    f=[tuple(int(r!=uu) for uu in (u,u2) for r,h in product(range(3),repeat=2)) for u,u2 in product(range(3),repeat=2)]
    t=[tuple(int(r!=uu and h!=(vv+c*r)%3) for uu,vv in ((u,v),(u2,v2)) for r,h in product(range(3),repeat=2))
       for c,u,v,u2,v2 in product(range(3),repeat=5)]
    for a in range(4):
        for b in range(4-a):
            for c in range(4-a-b):
                # Maximum 243^3=14.3M shared/raw pairs; n3 all-T excluded
                # here, checked by C++ conservation and other mixed fixtures.
                if c==3: continue
                states=Counter({(0,)*18:1})
                for steps in [s]*a+[f]*b+[t]*c:
                    nxt=Counter()
                    for x,w in states.items():
                        for y in steps:nxt[tuple(i+j for i,j in zip(x,y))]+=w
                    states=nxt
                result=Counter()
                for x,w in states.items():result[min(x[:9]),min(x[9:])]+=w
                assert dict(result)==data[a,b,c],(a,b,c)
    print("PASS independent raw 18-reading DP, mixed types through 3 clauses except all-T3")

def variance_grid(p1,p2,t,W,U,extra=0):
    counts=read_counts()
    cv={}
    dd=[1-t**(-9*m) for m in range(N+1)]
    for (a,b,c),hist in counts.items():
        v=sum(F(w,2*3**a*9**b*243**c)*(dd[m]-dd[n])**2*(dd[m]+dd[n])**extra for (m,n),w in hist.items())
        cv[a,b,c]=v*U//1
    prob=(p2,p1-p2,p2)
    d=lcm(*(p.denominator for p in prob))
    a,b,c=(int(p*d) for p in prob);z=d-a-b-c
    assert min(a,b,c,z)>0
    states={(0,0,0):1};result=[]
    for j in range(W+1):
        den=d**j
        assert sum(states.values())<=den
        result.append(sum(w*cv[k] for k,w in states.items())//den)
        nxt=defaultdict(int)
        for (s,f,t0),w in states.items():
            nxt[s,f,t0]+=z*w
            if s+f+t0<N:
                nxt[s+1,f,t0]+=a*w
                nxt[s,f+1,t0]+=b*w
                if t0<TMAX: nxt[s,f,t0+1]+=c*w
        states=nxt
    return result
if __name__=="__main__":
    import verify_4a_record as V
    raw_replay(read_counts())
    vs=variance_grid(V.p1,V.p2,V.t_tilt,V.W,V.U)
    for j in (10,20,30,35,40,50,60,80,100):
        print(j,vs[j]*10**12//V.U)
