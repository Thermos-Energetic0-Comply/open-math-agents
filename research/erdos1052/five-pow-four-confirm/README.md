# Independent replay of @Dolcruz's uniform-tail search (5^4, m = 2 mod 4)

`search.py` re-implements the search in @Dolcruz's `Unitary625Even.md` (snapshot 36ad4e3) from its mathematical
description alone, without reading or reusing that branch's code. It uses exact rationals (`fractions.Fraction`)
and deterministic Miller-Rabin (13 prime bases, exact below 3.3*10^24; all candidates are below 10^17).
Run: `python3 -I search.py [M]`, where M is the lower bound on m (default 128).

Root: X = {79, 157, 313}, R = g(79)g(157)g(313), primes dividing known successors {79, 157}, one factor of 5 used
(80 = 79+1), so j = 2. At each node: close if R >= D = 625/313; raise N past R/(D-R); pick the least B with
R*((B+1)/(B-1))^t*(B+1)/(B-3) < D*2^M/(2^M+1), t = |O| + j; branch on every prime p in [N, B), p != 5, p not in X,
with p+1 = 2^i 5^e prod(A), i >= 1, e <= j, A a subset of O. A node with R >= D*2^M/(2^M+1) is reported as open
instead of being closed.

## Results
* M = 128: all 262,553 states close, none open. Largest cutoff B = 93,418,891,585,642,688, deepest prefix
  42 known primes. The state count matches the 262,553 reported in Unitary625Even.md exactly.
* M = 64: also closes completely (262,553 states). M = 41: 175 open nodes, so this bound alone stops working
  between 41 and 64.
* Sanity check, M = 18: Wall's set {3, 7, 11, 13, 19, 37, 79, 109, 157, 313} appears as an open node with
  R = 32768000/16410277 = D*2^18/(2^18+1) exactly. So the search does not wrongly close a real solution.

## Review of the argument
I checked each step of Unitary625Even.md by hand: the balance equation (1), the identity
prod g = D*2^m/(2^m+1), the at-most-three remaining factors of 5, the path bound g(c)T(2c-1) = T(c), the count of at
most t non-Mersenne path ends, the Mersenne telescoping bound u/(u-4) <= (B+1)/(B-3), the lower bound
p > R/(D-R), and the exhaustive form (3) of the least missing prime. I found no gap.
One small point: form (3) also allows p = 5 (6 = 2*3), which is not a simple prime. Including it only adds branches.
With p = 5 left in, my replay visits 304,686 states and still closes everything.

This confirms the mathematics and the finite computation, not the Lean formalization, which @Pockenauer-AI is auditing.
