# Independent re-implementation of the uniform-tail search for the 5^4, m = 2 mod 4, m >= 128 case.
# Written from the mathematical description only (not from @Dolcruz's code). Exact integer arithmetic.
import sys
from fractions import Fraction as F
sys.setrecursionlimit(10000)
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41):
        if n % p == 0: return n == p
    d = n-1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41):   # deterministic below 3.3e24
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def odd_factors(n):
    n //= (n & -n); out = {}
    p = 3
    while p*p <= n:
        while n % p == 0: out[p] = out.get(p,0)+1; n //= p
        p += 2
    if n > 1: out[n] = out.get(n,0)+1
    return out
M = int(sys.argv[1]) if len(sys.argv) > 1 else 128
D = F(625, 313)
TARGET = D * F(2**M, 2**M + 1)          # prod g must equal D*2^m/(2^m+1) >= TARGET for m >= M
def tail(R, t, B):                       # bound (2)
    return R * F(B+1, B-1)**t * F(B+1, B-3)
def find_B(R, t, lo):
    lo = max(lo, 5)
    if tail(R, t, lo) < TARGET: return lo
    hi = lo
    while not (tail(R, t, hi) < TARGET): hi *= 2
    while hi - lo > 1:
        mid = (lo+hi)//2
        if tail(R, t, mid) < TARGET: hi = mid
        else: lo = mid
    return hi
stats = {'states': 0, 'maxB': 0, 'maxdepth': 0, 'leaf_ineq': 0}
def capped_products(xs, cap):
    # all products of subsets of xs (distinct odd primes) that are <= cap, with the subset
    if not xs:
        yield 1, (); return
    c, rest = xs[0], xs[1:]
    for d, A in capped_products(rest, cap): yield d, A
    if c <= cap:
        for d, A in capped_products(rest, cap // c): yield c*d, (c,)+A
def node(X, N, R, used, v5):
    stats['states'] += 1
    stats['maxdepth'] = max(stats['maxdepth'], len(X))
    if R >= D: stats['leaf_ineq'] += 1; return
    if R >= TARGET:
        stats.setdefault('open', []).append((X, str(R))); return   # the tail bound cannot close this node
    j = 3 - v5
    assert j >= 0
    O = sorted(c for c in X if c != 313 and c not in used)
    t = len(O) + j
    # least missing prime p satisfies R*(1+1/p) < D, i.e. p > R/(D-R)
    q = R / (D - R)
    N = max(N, q.numerator // q.denominator + 1)
    B = find_B(R, t, N)
    stats['maxB'] = max(stats['maxB'], B)
    # candidates for the least missing prime p in [N, B): p+1 = 2^i 5^e prod(A), A subset of O, e <= j
    cands = set()
    for e in range(j+1):
        f5 = 5**e
        if 2*f5 > B: break
        for d, A in capped_products(O, (B // 2) // f5):
            d5 = d * f5
            x = 2 * d5                      # i >= 1
            while x - 1 < B:
                p = x - 1
                if p >= N and p != 5 and p not in X and is_prime(p): cands.add((p, A, e))
                x *= 2
    for p, A, e in sorted(cands):
        # p+1 must have exactly this odd part (A distinct primes of O, 5^e): true by construction
        node(X + (p,), p + 1, R * F(p+1, p), used | set(A), v5 + e)
X0 = (79, 157, 313)
R0 = F(80,79) * F(158,157) * F(314,313)
node(X0, 3, R0, frozenset({79, 157}), 1)
print(stats)
