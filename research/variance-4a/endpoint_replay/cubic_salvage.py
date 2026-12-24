from fractions import Fraction as F
from json import dumps
import verify_grouped_variance as V
z0=F(223043235,100000000)
def interval(x):
    a=(x-1)/(x+1);s=2*sum(a**(2*i+1)/F(2*i+1) for i in range(75))
    return s,s+2*a**151/(151*(1-a*a))
V.theta=F((interval(z0)[0]/interval(F(3))[1]*2**36)//1,2**36)
print("candidate gamma",V.theta,flush=True)
G,n=V.compute_exact_packet_G(); gf=G*10**18//1; G=F(gf,10**18)
lo=2230432350000;hi=2230432400000
L0,m0,_=V.verify_rates(F(lo,10**12),G)
print("base margin floor",m0*10**18//1,flush=True)
if m0<=0:
    print("base rejected");lo=2230432315000
assert V.verify_rates(F(lo,10**12),G)[1]>0 and V.verify_rates(F(hi,10**12),G)[1]<0
while hi-lo>1:
    m=(lo+hi)//2
    if V.verify_rates(F(m,10**12),G)[1]>0:lo=m
    else:hi=m
L,m,_=V.verify_rates(F(lo,10**12),G); L2,m2,_=V.verify_rates(F(hi,10**12),G)
assert m>0 and m2<0
qlo,qhi=interval(F(lo,10**12)); lzlo=qlo*10**18//1;lzhi=qhi*10**18//1+1
ln3hi=interval(F(3))[1]*10**18//1+1
assert qlo*10**18//1==qhi*10**18//1
slack=L*10**18//1+gf-36*lzhi
gslack=lzlo*V.theta.denominator-ln3hi*V.theta.numerator
assert min(slack,gslack)>0
r={"theta_num":V.theta.numerator,"theta_den":V.theta.denominator,"histograms":n,"Gfloor":gf,"endpoint_num_1e12":lo,"Lfloor":L*10**18//1,"marginfloor":m*10**18//1,"negative_num_1e12":hi,"negative_marginfloor":m2*10**18//1,"lnzlo":lzlo,"lnzhi":lzhi,"ln3hi":ln3hi,"rate_slack":slack,"gamma_slack":gslack}
print(dumps(r,indent=2),flush=True)
open("tower_salvage.json","w",encoding="utf8").write(dumps(r,indent=2)+"\n")
