import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[0])))
import sieve2 as S
from collections import defaultdict
SEEDS=defaultdict(list)
import glob
for f in glob.glob(os.path.join(os.path.dirname(os.path.abspath(sys.argv[0])),'seeds_s49_*.txt')):
    for l in open(f):
        a,b=map(int,l.split())
        if S.is_prime(b): SEEDS[a].append(b)
S.seeds=lambda q,k: SEEDS.get(q,[])
from collections import Counter
qs=[int(x) for x in open(sys.argv[1]).read().split()]
kmax=int(sys.argv[2])
facts=set(); rows=[]
def path(par,x):
    return S.chain(par,x)
for q in qs:
    res,ps=S.certify(q,kmax)
    if res is None: continue
    d,group,par,src=res
    for p in group:
        facts.add(('pdvd',q,p))
    if d[0]=='coll':
        r=d[1]; srcs=src[r]
        nodes=[x for x in srcs if x not in ('T','F')]
        cert=('coll',r,[('2^a+1' if x=='T' else '1+5^4' if x=='F' else path(par,x)) for x in srcs[:2]])
    else:
        nodes=[x for x in d[2] if not isinstance(x,str)]
        cert=('five',[x if isinstance(x,str) else path(par,x) for x in d[2]])
    for x in nodes:
        c=path(par,x)
        for a,b in zip(c,c[1:]): facts.add(('link',a,b))
        for y in c: facts.add(('prime',y))
    if d[0]=='coll':
        for x in srcs[:2]:
            if x=='T': facts.add(('pdvd_r',q,d[1]))
            elif x=='F': pass
            else: facts.add(('link',x,d[1]))
        if srcs[0]==srcs[1] and srcs[0] not in ('T','F'): facts.add(('sq',srcs[0],d[1]))
    else:
        cnt=Counter(x for x in d[2] if not isinstance(x,str))
        for x,e in cnt.items(): facts.add(('pow5',x,e))
    for p in group: facts.add(('prime',p))
    rows.append((q,group,cert))
out=open(sys.argv[3],'w')
out.write('import Mathlib\n\n-- Finite data behind the sieve certificates (generated).\n\n')
i=0
for f in sorted(facts,key=str):
    i+=1
    if f[0]=='prime': out.write('example : Nat.Prime %d := by norm_num\n'%f[1])
    elif f[0]=='pdvd': out.write('example : (2 ^ (2 * %d) + 1) %% %d = 0 := by decide\n'%(f[1],f[2]))
    elif f[0]=='pdvd_r': out.write('example : (2 ^ (2 * %d) + 1) %% %d = 0 := by decide\n'%(f[1],f[2]))
    elif f[0]=='link': out.write('example : (%d + 1) %% %d = 0 := by decide\n'%(f[1],f[2]))
    elif f[0]=='sq': out.write('example : (%d + 1) %% (%d ^ 2) = 0 := by decide\n'%(f[1],f[2]))
    elif f[0]=='pow5': out.write('example : (%d + 1) %% (5 ^ %d) = 0 := by decide\n'%(f[1],f[2]))
open(sys.argv[4],'w').write('\n'.join('%d;%s;%s'%(q,g,c) for q,g,c in rows)+'\n')
print(len(rows),'rows',i,'facts')
