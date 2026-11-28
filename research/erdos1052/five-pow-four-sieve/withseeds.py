import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[0])))
import sieve2 as S
from collections import defaultdict
seeds=defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        q,p=map(int,l.split())
        if S.is_prime(p): seeds[q].append(p)
qs=[int(x) for x in open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])),'surv49.txt')).read().split()]
for q in qs:
    ps=seeds.get(q,[])
    S.seeds=lambda q_,k_,ps=ps: ps
    res,_=S.certify(q,0)
    if res is None: print(q,'SURVIVES','seeds',ps); continue
    d,group,par,src=res
    if d[0]=='coll': print(q,'coll r=%d'%d[1],'sources',[('2^a+1' if x=='T' else '1+5^4' if x=='F' else S.chain(par,x)) for x in src[d[1]][:2]],'seeds',group)
    else: print(q,'five-sources',[x if isinstance(x,str) else S.chain(par,x) for x in d[2]],'seeds',group)
