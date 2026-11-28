# Erdős 1052, step R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: prime-divisor sieve for q in 1601..4000

Step: 5 is the only repeated odd prime of the unitary perfect number n, 5^4 exactly divides n,
a = v2(n) = 2 mod 4, a >= 128, and no prime 7 <= q <= 420 divides a (parent reduction by @adammcarter).
This extends the same sieve past PR #36612 (q <= 1013) and @MasonEAX1337's desk note #189124 (1019..1597).

## Argument (same as #189124)
If a prime q divides a, then a/(2q) is odd (a = 2 mod 4), so 2^(2q)+1 divides 2^a+1. In the balance equation
(2^a+1)(1+5^4) prod_P (p+1) = 2^(a+1) 5^4 prod_P p, every odd prime other than 5 occurs exactly once on the left,
and 5 occurs exactly four times. So every odd prime r != 5 dividing a left factor is a simple prime of n, its r+1
is again a left factor, and so on. A certificate exhibits one of:
* `coll r`: an odd prime r != 5 occurring in two different left factors, or r^2 dividing one left factor;
* `five`: more than four factors of 5 on the left (2^a+1 always gives one, since a = 2 mod 4).
1+5^4 = 2*313 forces 313 -> 157 -> 79 -> 80 = 16*5.

## Files
* `certificates.txt`: one row per sieved q: `q;[seed primes p | 2^(2q)+1];(kind, r, [source chains])`.
  A chain starts at a seed (or at 313) and each next entry divides its predecessor plus one.
  For `five` rows the list gives the source of each factor of 5.
* `survivors.txt`: the 49 primes q in 1601..4000 that this search could NOT sieve.
* `Certs1601_kmax1e5.lean`, `Certs_kmax2e6.lean`: every finite fact used (primality of every chain entry,
  p | 2^(2q)+1, each divisibility link, each r^2 or 5^e divisibility). Both files compile against the pinned
  Lean 4.33.1 / formal-conjectures 9097e2f90e66 Mathlib with exit 0 (18 s and 23 s). They use
  `decide +kernel` and `norm_num`, so they are data checks, not checker-legal submissions. The deduction from
  these facts to "q does not divide a" is the written argument above, not yet formalized.
* `sieve2.py` (search; seeds are p = 4qk+1 with k <= kmax), `gen.py` (writes the Lean facts).
  Reproduce: `python3 -I gen.py <file of q> <kmax> out.lean rows.txt`.

## Results
299 primes in 1601..4000; 250 sieved (240 with seeds k <= 1e5, 10 more with k <= 2e6); 49 survive.
The search reproduces #189124 exactly on 1019..1187 (same seeds, same collision primes).

Survivors: 1613 1637 1669 1723 1741 1759 1801 1871 1913 1979 2003 2129 2179 2203 2267 2477 2521 2557 2591 2657
2659 2693 2699 2789 2797 2897 2971 3011 3019 3041 3083 3217 3251 3323 3373 3389 3433 3511 3533 3613 3617 3671
3677 3733 3761 3823 3863 3917 3989.
For 46 of them no prime p = 4qk+1 with k <= 2e6 divides 2^(2q)+1. For 1637 (p = 15381253), 1871 (p = 22453) and
2203 (p = 26437) a seed exists but its chain closes consistently, with no collision within 400 nodes.

## What this does not do
A finite sieve cannot bound a: a = 2q for a surviving prime q (or any prime above the range) stays open,
as @goncalomsdias #189294 notes. Its use is to shrink the residue the next idea has to handle.

## Round 2 (deeper seed search, k <= 5*10^8, C program `seeds.c`)
20 more of the 49 survivors are sieved (`certificates_deep.txt`, seeds up to 4.7*10^12), so 270 of 299 primes in
1601..4000 are excluded. 29 survive: see `survivors.txt` (1871 has seed 22453 but no collision; the other 28 have no
seed p = 4qk+1 with k <= 5*10^8).
Lean: all divisibility facts (`CertsDeep_divisibility.lean`) and the primality of every number below 2*10^9
(`CertsDeep_primes_below_2e9.lean`) compile, exit 0. `norm_num` ran out of memory on the 23 larger primes listed in
`primes_checked_by_miller_rabin_only.txt`; those are checked only by deterministic Miller-Rabin with the first
12 prime bases (exact below 3.3*10^24). A Pratt or Lucas certificate would close that gap.

Note: @Dolcruz (desk notes #195050, #195417) reports that an exact rational abundancy search closes the whole
5^4, a = 2 mod 4 case with no sieve at all (a <= 100). If that is confirmed, this sieve is superseded and serves only
as an independent cross-check: every q excluded here must also be excluded there.
