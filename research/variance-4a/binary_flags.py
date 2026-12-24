"""Physical F2 replay of Lu v2 mixed EEF flag/label recovery.
No upstream code executed. Canonical subspace categories and exact XOR algebra.
"""
import ast,collections,hashlib,itertools,json,random,time
from pathlib import Path
D=Path(__file__).resolve().parent
tabs=json.loads((D/'tables.json').read_bytes())
def check(b,msg):
    if not b:raise RuntimeError(msg)
def bit(v,i):return ((v>>i)&1) if i>=0 else 0
def first(v):return (v&-v).bit_length()-1
def reduce(v,B):
    for p,u in B:
        if bit(v,p):v^=u
    return v
def norm(vs):
    vs=list(vs); B=[]
    while vs:
        v=min((v for v in vs if v),key=first,default=0)
        if not v:break
        p=first(v); vs.remove(v)
        vs=[u^v if bit(u,p) else u for u in vs]
        B=[(q,u^v if bit(u,p) else u) for q,u in B]
        B.append((p,v))
    return B
def parity(x):return x.bit_count()%2
def basis(k,n,R,seed):
    P=list(range(k-1))+[k+1] if R else list(range(k-2))+[k+1,k+4]
    S=set(P); rng=random.Random(seed)
    forbidden={(k-2,k-1)} if R else {(k-3,k-2),(k-3,k-1),(k-4,k-1),(k-5,k-1)}
    return [(p,(1<<p) | sum(1<<j for j in range(p+1,n) if j not in S and (p,j) not in forbidden and (seed!=0 and rng.randrange(2)))) for p in P]
def dual(B,n):
    P={p for p,u in B}
    return [(j,(1<<j)|sum((1<<p) for p,u in B if bit(u,j))) for j in range(n) if j not in P]
def perm(v,order):return sum(bit(v,r)<<i for i,r in enumerate(order))
def evt(B,k,R,extra=True):
    P=[p for p,u in B]; expected=list(range(k-1))+[k+1] if R else list(range(k-2))+[k+1,k+4]
    if P!=expected:return False
    if not extra:return True
    b=dict(B)
    return not bit(b[k-2],k-1) if R else not any(bit(b[p],j) for p,j in ((k-3,k-2),(k-3,k-1),(k-4,k-1),(k-5,k-1)))
def order_for(B,k,n,R):
    P={p for p,u in B}
    if R: o=list(range(n-1,k+1,-1))+[k,k+1,k-2,k-1]
    else:o=sorted(set(range(n))-P-{k-2,k-1},reverse=True)+[k+4,k+1,k-3,k-2,k-4,k-5,k-1]
    return o+sorted(set(range(n))-set(o),reverse=True)
def dual_test(B,k,n,R):
    D=dual(B,n);check(len(D)==n-k,'dual rank')
    check(all(not parity(v&u) for _,v in B for _,u in D),'orthogonality')
    o=order_for(B,k,n,R); check(sorted(o)==list(range(n)),'row permutation')
    E=norm(perm(v,o) for _,v in D); check(evt(E,n-k,R,R),'dual event')
    return E
edges={}; old={}
for i,(side,p,ds) in enumerate(tabs['stars']):
    for a in ds:
        l=p-(1<<a)*side;e=l,l|(1<<a);old[e]=i;edges[e]=i,'o'
ex=json.loads((D/'extra_edges.json').read_bytes())
for p,a,u,v,j in ex:
    for e,i in old.items():
        if i==u:edges[e]=u,'e'
        if i==v:edges[e]=u,'g'
    edges[(p,p|(1<<a))]=u,'f'
def flagged(B,hole):
    v=reduce(hole,B); check(v!=0,'dependent hole'); d=first(v)
    s=len(B); switch=B[s-5][0]+1 if s>4 else 0
    if not switch<=d<switch+9:return None
    l=sum(1<<(p-switch) for p,u in B if switch<=p<switch+9)
    e=l,l|(1<<(d-switch))
    if e not in edges:return None
    ell=(1<<d)|sum(1<<p for p,u in B if bit(u,d))
    check(not any(parity(ell&u) for p,u in B) and parity(ell&hole)==1,'functional')
    check(first(v)==d and not any(bit(v,p) for p,u in B),'residual')
    return (e,edges[e],s,d,v,ell,switch)
def read(flag,R):
    e,(i,kind),s,d,v,ell,st=flag
    if i==18:return bit(v,d+1)^bit(ell,d-1)
    if R and i==16:return bit(v,s)
    if R and i==1:return bit(v,s+3)
    if not R and i==64:return bit(ell,s-2)
    if not R and i==69:return bit(ell,s-1)
    raise RuntimeError(f'unexpected retained mixed star {i}')
def active(flag):
    e,(i,kind),s,d,v,ell,st=flag
    side,p,ds=tabs['stars'][i]
    return tuple(bit(ell if side else v,st+j) for j in ds)
def pair(f,g,R,hits):
    if f is None or g is None:return
    (e,(i,a),s,d,v,l,st),(e2,(j,b),s2,d2,v2,l2,st2)=f,g
    check(i==j and a==b=='o' and e==e2 and d==d2 and st==st2,'different flag classes')
    check(i in ((1,16,18) if R else (18,64,69)),'unexpected intersection')
    check((l==l2 if R else v==v2),'shared normalized reading')
    check(read(f,R)!=read(g,R),'opposite signs')
    if i==1:check(active(f)==active(g)==(1,0),'R star1 active label')
    if i in (64,69):check(active(f)==active(g)==(0,1),'L active label')
    hits[('R' if R else 'L',i)]+=1
def quotient_maps(k):
    # A unique map for every codimension-two subspace: first nonzero
    # image is 1 and next image outside its span is 2.
    for q in itertools.product(range(4),repeat=k):
        nz=[x for x in q if x]
        if not nz or nz[0]!=1:continue
        if next((x for x in nz if x!=1),0)!=2:continue
        yield q
def r_case(B,hits):
    vs=[v for p,v in B];k=len(vs);total=0
    for q in quotient_maps(k):
        i=q.index(1);j=q.index(2);a,b=vs[i],vs[j];rep={0:0,1:a,2:b,3:a^b}
        C=norm(v^rep[q[t]] for t,v in enumerate(vs) if t not in (i,j))
        check(len(C)==k-2,'R kernel rank')
        fs=[flagged(C,rep[h]) for h in (1,2,3)]
        for i,j in ((0,1),(0,2),(1,2)):pair(fs[i],fs[j],True,hits);total+=1
    check(total==3*((2**k-1)*(2**k-2)//6),'R quotient count')
    return total
def l_case(B,n,hits):
    P={p for p,u in B};F=[j for j in range(n) if j not in P]
    reps=[sum(1<<r for j,r in enumerate(F) if bit(i,j)) for i in range(1,1<<len(F))]
    old=[norm([*(v for p,v in B),a]) for a in reps];total=0
    for i,a in enumerate(reps):
        for j in range(i+1,len(reps)):
            b=reps[j];pair(flagged(old[i],b),flagged(old[j],a),False,hits);total+=1
    return total
def main():
    start=time.monotonic()
    dual_n=0; l_n=0; r_n=0; hits=collections.Counter(); dual_l_extra_fails=0
    for k in range(8,19):
        for h in range(8,19):
            n=k+h
            for R in (True,False):
                for seed in range(12):
                    B=basis(k,n,R,seed);check(evt(B,k,R),'source event')
                    E=dual_test(B,k,n,R);dual_n+=1
                    if not R and not evt(E,h,R,True):dual_l_extra_fails+=1
    # Full quotient-subspace census at padding dimensions 8+8, for four
    # independent admissible normalized bases (including identity).
    for seed in range(4):
        r_n+=r_case(basis(8,16,True,seed),hits)
        l_n+=l_case(basis(8,16,False,seed),16,hits)
    check(set(hits)=={('R',1),('R',16),('R',18),('L',18),('L',64),('L',69)},f'missing cases {hits}')
    # Deliberately omit R zero requirement; basis vector k-2 gains row k-1.
    B=basis(8,16,True,0);B=[(p,u|(1<<7) if p==6 else u) for p,u in B]
    D=dual(B,16); E=norm(perm(v,order_for(B,8,16,True)) for p,v in D)
    check(not evt(E,8,True,True) or not evt(B,8,True,True),'R control not rejected')
    out={'source_sha256':{x:hashlib.sha256((DROOT/x).read_bytes()).hexdigest() for x in ['tables.json','extra_edges.json']},'dual_cases':dual_n,'dual_L_extra_bits_not_forced':dual_l_extra_fails,'R_pairs':r_n,'L_pairs':l_n,'retained_intersections':{str(k):v for k,v in hits.items()},'elapsed_s':round(time.monotonic()-start,3),'scope':'full local quotient census per listed normalized basis; not all higher-dimensional physical matrices'}
    (DROOT/'replay.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
DROOT=Path(__file__).resolve().parent
if __name__=='__main__':main()
