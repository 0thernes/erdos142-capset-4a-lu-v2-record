"""Source-symbol dependency census for the 4a variance quotient.
This verifies whole concrete layouts in addition to the combinatorial local
classification. Layouts exercise the actual R/H/M transition grammar;
they do not assert the astronomical prescribed stationary quotas."""
import random,itertools,json,collections
from pathlib import Path
def req(b,s):
    if not b:raise RuntimeError(s)
rows=('RA','RC','HA','HC','RBR','RBM','HBR','HBM','DH','DM','ER','EM','ZH','ZM')
def io(r):
    if r in ('RA','RC','HA','HC'):return r[0],'R'
    if len(r)==3:return r[0],r[-1]
    return 'M',r[-1]
def rb(r):return r in ('RBR','RBM')
def tag(seq,j):
    if j<3 or not rb(seq[j]):return 0 # zero index j=3 is level 4
    if seq[j-1]=='HBR':return 1
    if seq[j-2]=='HBR' and seq[j-1]=='RBR':return 2
    return 0
def actual_d(r):return r in ('DH','DM')
def deps(seq,j,i):
    # W and own orientation depend on current sign.
    own={('s',j,i)}
    t=tag(seq,j)
    if t:
        own.update((('s',j-1,i),('a',j-1,i)))
    if t==2:own.update((('s',j-2,i),('a',j-2,i),('b',j-2,i)))
    return own
def private(seq,j,i,selected_D):
    t=tag(seq,j); ret=set()
    if t==1 and not (j+1<len(seq) and tag(seq,j+1)==2):ret.add(('a',j-1,i))
    if t==2:ret.update((('a',j-1,i),('b',j-2,i)))
    if selected_D and actual_d(seq[j]):ret.add(('s',j,i))
    return ret
by_in=collections.defaultdict(list)
for row in rows:by_in[io(row)[0]].append(row)
rng=random.Random(261130110)
tot=collections.Counter();N=207*3;h=18
for trial in range(45):
    seqs=[]
    for i in range(N):
        state=rng.choice('RHM');seq=[]
        for j in range(h):
            r=rng.choice(by_in[state]);seq.append(r);state=io(r)[1]
        seqs.append(seq)
    order=list(range(N));rng.shuffle(order);packet={i:k//207 for k,i in enumerate(order)}
    uses=collections.defaultdict(set);owns=collections.defaultdict(set)
    for i,seq in enumerate(seqs):
        for j in range(h):
            nu=(j,packet[i])
            for v in deps(seq,j,i):uses[v].add(nu)
            for v in private(seq,j,i,True):owns[v].add(nu)
            tot['tag'+str(tag(seq,j))]+=1
            if 3<=j<h-1:
                req((tag(seq,j+1)==2)==(tag(seq,j)==1 and seq[j]=='RBR' and rb(seq[j+1])),'overlap')
    for x,nu in owns.items():
        req(len(nu)==1 and uses[x]==nu,'private variable leaks')
    tot['layouts']+=1;tot['private_variables']+=len(owns);tot['dependency_variables']+=len(uses)
    tot['shared_across_factors']+=sum(len(v)>1 for v in uses.values())
# Direct negative control: an HB sign cannot be classified D-private.
seq=['RA','HA','HBR','RBR','RBM'] # adjust start into H from D
seq=['DM','DH','HBR','RBR','RBM']
req(all(io(a)[1]==io(b)[0] for a,b in zip(seq,seq[1:])),'control path invalid')
req(('s',2,0) in deps(seq,3,0) and ('s',2,0) in deps(seq,4,0),'HB sign negative control')
tot['negative_control_HB_shared']=1
p=Path(__file__).resolve().parent
(p/'dependency_replay.json').write_text(json.dumps(dict(tot),indent=2)+'\n')
print(dict(tot))
