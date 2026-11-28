import sys, math, random
from collections import Counter
def is_prime(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n);f=lambda x:(x*x+c)%n
        x=y=random.randrange(2,n);d=1
        while d==1: x=f(x);y=f(f(y));d=math.gcd(abs(x-y),n)
        if d!=n: return d
def factor(n,out=None):
    out=Counter() if out is None else out
    if n==1: return out
    if is_prime(n): out[n]+=1; return out
    for p in range(2,1000):
        if n%p==0:
            while n%p==0: n//=p; out[p]+=1
            return factor(n,out)
    d=rho(n); factor(d,out); factor(n//d,out); return out
def seeds(q,kmax):
    # primes p=4qk+1 dividing 2^(2q)+1
    res=[]
    for k in range(1,kmax+1):
        p=4*q*k+1
        if pow(2,2*q,p)==p-1 and is_prime(p): res.append(p)
    return res
def certify(q,kmax,maxnodes=400):
    ps=seeds(q,kmax)
    if not ps: return None,ps
    # try single seeds first, then all together
    for group in [[p] for p in ps]+([ps] if len(ps)>1 else []):
        occ=Counter(); src={313:['F']}; fives=1; fsrc=['2^a+1']  # 5 | 2^a+1 (80 = 79+1 is counted when 79 is processed)
        S=[313]; occ.update({313:1}); par={313:None}
        for p in group:
            occ[p]+=1; par.setdefault(p,None); src.setdefault(p,[]).append('T')
            if occ[p]>1: return ('seedcoll',p,group),ps
            S.append(p)
        i=0; done=None
        seen=set(S)
        while i<len(S) and i<maxnodes:
            s=S[i]; i+=1
            for r,e in factor(s+1).items():
                if r==2: continue
                if r==5:
                    fives+=e; fsrc.extend([s]*e)
                    if fives>4: done=('five',s,list(fsrc)); break
                    continue
                occ[r]+=e; src.setdefault(r,[]).extend([s]*e)
                if occ[r]>1: done=('coll',r,s); break
                if r not in seen: seen.add(r); S.append(r); par[r]=s
            if done: break
        if done:
            return (done,group,par,src),ps
    return None,ps
def chain(par,x):
    c=[]
    while x is not None: c.append(x); x=par.get(x)
    return c[::-1]
if __name__=='__main__':
    lo,hi,kmax=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    for q in range(lo,hi+1):
        if not is_prime(q): continue
        res,ps=certify(q,kmax)
        if res is None: print(q,'SURVIVES','seeds',ps); continue
        d,group,par,src=res
        if d[0]=='coll':
            r,s=d[1],d[2]
            print(q,'coll r=%d'%r,'sources',[('2^a+1' if x=='T' else '1+5^4' if x=='F' else chain(par,x)) for x in src[r]],'seeds',group)
        else: print(q,'five-sources',[x if isinstance(x,str) else chain(par,x) for x in d[2]],'seeds',group)
        sys.stdout.flush()
