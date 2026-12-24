from pathlib import Path
from fractions import Fraction as F
from math import comb
import inspect,sys,json,time
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d/'endpoint_replay'))
import verify_grouped_variance as V
V.theta=F(50178258363,68719476736)
targets={(71,5,0,63),(50,2,0,80),(90,10,1,45)}
def check_direct(b,c,f,dd,score,pairs,Ds,Vs,V3s,V4s,U,ms):
    # Reconstruct oriented scalar score from individual row classes, without
    # convolution/reversal/center slicing. Same exact outward score interval.
    a=V.W-b-c-f-dd
    direct=[0]*(len(pairs)+3)
    weights_b=[comb(b,j) for j in range(b+1)]
    weights_c=[comb(c,j) for j in range(c+1)]
    weights_d=[comb(dd,j) for j in range(dd+1)]
    jvals=[]
    for j in range(b+1):
        jvals.append([U if rr==0 else Ds[rr-1][j] if ss==0 else
                      Ds[rr-1][j]*Ds[ss-1][b-j]//U for rr,ss in pairs])
    n_pair_count=0
    pair_index={p:i for i,p in enumerate(pairs)}
    for j in range(b+1):
        base_p=-2*a+16*f+4*b-3*j
        base_m=-2*a+16*f+b+3*j
        for k in range(c+1):
            cplus=base_p+4*c+6*k
            cminus=base_m+10*c-6*k
            for i in range(dd+1):
                plus=cplus+4*dd-12*i
                minus=cminus-8*dd+12*i
                vals=score(plus,minus);w=weights_b[j]*weights_c[k]*weights_d[i]
                for q,x in enumerate(vals):direct[q]+=w*x*jvals[j][q]
                for v,k2,z in [(Vs,2,0),(V3s,3,1),(V4s,4,2)]:
                    direct[len(pairs)+z]+=w*vals[pair_index[(k2,0)]]*v[j]
                n_pair_count+=1
    assert direct[:len(pairs)]==ms, ('direct mismatch',b,c,f,dd)
    return direct[len(pairs):],n_pair_count

src=inspect.getsource(V.compute_exact_packet_G)
src=src.replace('    for l in sorted(agenda):','    for l in sorted(agenda):\n        if l not in {b+2*c+4*f for b,c,f,dd in _targets}: continue')
needle='                b, c, t0_, C_ = tasks[ti]\n'
assert src.count(needle)==1
src=src.replace(needle,needle+'''                f=(l-b-2*c)//4
                if (b,c,f,d) not in _targets: continue
''')
needle='                Xs = [0] * (K_MOM + 1)\n'
assert src.count(needle)==1
src=src.replace(needle,'''                fresh_chans,n_direct=_check_direct(b,c,f,d,score,pairs,Ds,Vs,V3s,V4s,U,ms)
                for z,k2 in enumerate((2,3,4)):
                    original=sum(map(mul,seq[pair_idx[(k2,0)]][lo_idx:hi_idx], C_[n_pairs+z]))
                    assert original==fresh_chans[z], (b,c,f,d,z)
                _done.append({'hist':[W-b-c-f-d,b,c,d,f],'direct_orientation_triples':n_direct,
                              'moment_accumulators':len(ms),'variance_accumulators':3})
'''+needle)
src=src.replace('    if not (0 < mass <= K):','    return _done\n    if not (0 < mass <= K):')
ns=vars(V).copy();ns.update(_targets=targets,_check_direct=check_direct,_done=[])
exec(src,ns)
out=ns['compute_exact_packet_G']()
assert len(out)==len(targets),out
(d/'direct_histogram_controls.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
