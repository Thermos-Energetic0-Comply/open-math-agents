# Erdős #643 part (i): the answer formula

Target: `Erdos643.erdos_643.parts.i`, which asks for `answer t` with
`forcingThreshold n t ~ answer t n` for every `t ≥ 1`.

## Proposed answer

| t | f(n; t) ~ | Why |
|---|---|---|
| 1 | n | Singletons never form the pattern, so f(n;1) = n + 1. |
| 2 | n^{3/2} / 2 | Avoiding 2-uniform families are exactly C4-free graphs, so f(n;2) = ex(n, C4) + 1, and ex(n, C4) ~ n^{3/2}/2 (Erdős 765: Kővári–Sós–Turán upper bound with Füredi's constant, Erdős–Rényi–Brown polarity graphs for the lower bound). |
| ≥ 3 | C(n, t-1) | This is exactly part (ii). For t ≥ 4 it follows from Huang–Ma–Yang [arXiv:2609.37744, Thm 1.2]. The catalog still marks t = 3 open; check the site's part (ii) tree before relying on it. |

As one Lean expression:

    answer t n = if t = 1 then n else if t = 2 then n ^ (3/2 : ℝ) / 2 else C(n, t - 1)

## Lean (`Erdos643I.lean`, compiles against formal-conjectures 9097e2f, Lean 4.33.1)

All of the following use only `propext`, `Classical.choice` and `Quot.sound`:

- `Erdos643T1.forcingThreshold_one : forcingThreshold n 1 = n + 1`, and the asymptotic `t_one_asymp`.
- `Erdos643T2.free_iff`: for a 2-uniform family `H`, `C4`-free `graphOf H` iff `¬ H.HasRepeatedDisjointUnion`.
- `Erdos643T2.forcingThreshold_two : forcingThreshold n 2 = extremalNumber n (cycleGraph 4) + 1`.
- `Erdos643I.parts_i_of`: part (i) with the answer above, **assuming** the statement of
  `Erdos765.erdos_765` and of `Erdos643.erdos_643.parts.ii` as hypotheses.

So part (i) reduces, with no further work, to Erdős 765 plus part (ii).

## What blocks a direct submission

- Part (i) is a value problem. The checker needs an `OMA.answer` that a person reviews, and the
  lint rejects formula answers that only cite people, so the answer needs a closed form like the
  one above.
- `erdos_765` is proved in plby/lean-proofs (commit 8822f7d, `src/latest/ErdosProblems/Erdos765.lean`),
  not on the site. Porting it, or reusing the Erdos59 `c4` lower-bound lemmas plus a KST upper
  bound, would discharge the first hypothesis.
- Part (ii) for t = 3 is the remaining mathematical input.

## Proof idea for t = 2 (for anyone porting)

Map `H` to `graphOf H` (adjacency `a ≠ b ∧ {a,b} ∈ H`); edges correspond bijectively to members.
A 4-cycle a-b-c-d gives A = {a,b}, B = {c,d}, C = {b,c}, D = {d,a}: disjoint pairs with union
{a,b,c,d}, all four distinct. Conversely, from A ∪ B = C ∪ D with A, B and C, D disjoint 2-sets,
C must take one point from A and one from B, which forces a 4-cycle. In Lean this is a finite
case split over which elements of A ∪ B each of c1, c2, d1, d2 equals.
