"""Exact small joint tilt fixture with cross-level shared tag-one/slope
coefficients, private tag clauses and selected D signs.
It tests the algebraic interface, not a finite cap witness."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
def mean(x):return sum(x,F(0))/len(x)
def m1(us):return min(sum(r!=u for u in us) for r in range(3))
def m2(cs,uv):return min(sum(r!=u and h!=(v+c*r)%3 for c,(u,v) in zip(cs,uv)) for r in range(3) for h in range(3))
t=F(3,2)
def vals(b,sgn,m):
    a,bm=((4,-8) if sgn else (-8,4))
    P=b+a;Q=4*b+bm
    ap=t**P;am=t**Q
    A=(1+ap+am)/3
    W=1/A # gamma=1 rational fixture
    u=ap/(3*A)
    D=u*(1-t**(-9*m))
    return W,D,W/(1-D)
def expectation_split(b,by_sign):
    W=[row[0][0] for row in by_sign]
    Z=sum(W)
    mu=[mean([D for _,D,_ in row]) for row in by_sign]
    var=[mean([(D-mu[i])**2 for _,D,_ in row]) for i,row in enumerate(by_sign)]
    avg=sum(W[i]*mu[i] for i in range(2))/Z
    private=sum(W[i]*var[i] for i in range(2))/Z
    orientation=sum(W[i]*(mu[i]-avg)**2 for i in range(2))/Z
    direct=sum(W[i]*mean([(D-avg)**2 for _,D,_ in row]) for i,row in enumerate(by_sign))/Z
    assert private+orientation==direct
    return (mu,private,orientation,direct)

cases=[];direct=F(0);outerX=[];outerY=[];factor=[];xs=[];ys=[]
for shared in product(range(3),repeat=3):
    # c=-u is a permitted affine sharing pattern. Private variables differ
    # between the two factors and the two replicas; no conditional covariance assumed.
    slopes=tuple(-u%3 for u in shared)
    X=[[vals(4,sgn,m1(shared+(u,))) for u in range(3)] for sgn in range(2)]
    Y=[[vals(3,sgn,m2(slopes,uv)) for uv in product(list(product(range(3),repeat=2)),repeat=3)] for sgn in range(2)]
    x=[v[2] for row in X for v in row];y=[v[2] for row in Y for v in row]
    mx,my=mean(x),mean(y);outerX.append(mx);outerY.append(my);factor.append(mx*my)
    direct+=mean([a*b for a in x for b in y])
    xs.append(expectation_split(4,X));ys.append(expectation_split(3,Y))
    cases.append((len(x),len(y)))
direct/=len(cases)
assert direct==mean(factor)
# Finite mixture inequality for the conditional mean vector under the same sign-tilt weights.
def mixture(b,data):
    W=[vals(b,i,0)[0] for i in range(2)]
    Z=sum(W)
    mu=[mean([a[0][i] for a in data]) for i in range(2)]
    center=sum(W[i]*mu[i] for i in range(2))/Z
    lower=sum(W[i]*(mu[i]-center)**2 for i in range(2))/Z
    actual=mean([a[2] for a in data])
    assert lower<=actual
    return {'proved_inequality': True,'strict':lower<actual}
out={'shared_states':len(cases),'private_X_per_shared':cases[0][0],'private_Y_per_shared':cases[0][1],
     'joint_products':sum(x*y for x,y in cases),'conditional_factorization_matches':True,
     'unconditional_product_is_not_used':True,'unconditional_product_differs':direct!=mean(outerX)*mean(outerY),
     'variance_total_exact_cases':2*len(cases),'mixture_X':mixture(4,xs),'mixture_Y':mixture(3,ys)}
print(json.dumps(out,indent=2));(Path(__file__).resolve().parent/'joint_tilt.json').write_text(json.dumps(out,indent=2)+'\n')
