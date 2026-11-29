import FormalConjectures.ErdosProblems.«643»

namespace Erdos643T1
open Finset Filter Asymptotics

/-- A family of singletons never has two distinct disjoint pairs with the same union. -/
theorem not_hasRDU_of_uniform_one {n : ℕ} {H : Finset (Finset (Fin n))} (hH : H.IsUniform 1) :
    ¬ H.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, -, -, hU, -, -, hAC, hAD, hBC, hBD⟩
  obtain ⟨a, rfl⟩ := card_eq_one.1 (hH A hA)
  obtain ⟨b, rfl⟩ := card_eq_one.1 (hH B hB)
  obtain ⟨c, rfl⟩ := card_eq_one.1 (hH C hC)
  have hc : c ∈ ({a} ∪ {b} : Finset (Fin n)) := by rw [hU]; simp
  rcases mem_union.1 hc with h | h
  · exact hAC (by rw [mem_singleton.1 h])
  · exact hBC (by rw [mem_singleton.1 h])

theorem card_le_of_uniform_one {n : ℕ} {H : Finset (Finset (Fin n))} (hH : H.IsUniform 1) :
    H.card ≤ n := by
  have hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard 1 := fun e he ↦
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hH e he⟩
  simpa using Finset.card_le_card hsub

theorem forcingThreshold_one (n : ℕ) : Erdos643.forcingThreshold n 1 = n + 1 := by
  apply le_antisymm
  · rw [Erdos643.forcingThreshold_le_iff]
    intro H hH hcard
    have := card_le_of_uniform_one hH
    omega
  · by_contra hlt
    have hle : Erdos643.forcingThreshold n 1 ≤ n := by omega
    rw [Erdos643.forcingThreshold_le_iff] at hle
    have hU : ((Finset.univ : Finset (Fin n)).powersetCard 1).IsUniform 1 := fun e he ↦
      (Finset.mem_powersetCard.1 he).2
    exact not_hasRDU_of_uniform_one hU (hle _ hU (by simp))

theorem t_one_asymp :
    (fun n ↦ (Erdos643.forcingThreshold n 1 : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simp only [forcingThreshold_one, Nat.cast_add, Nat.cast_one]
  refine Asymptotics.IsEquivalent.add_isLittleO Asymptotics.IsEquivalent.refl ?_
  exact Asymptotics.isLittleO_const_id_atTop (1 : ℝ) |>.comp_tendsto
    tendsto_natCast_atTop_atTop

end Erdos643T1


/-!
# Erdős 643 (i), the case t = 2: avoiding families are exactly C4-free graphs

For a 2-uniform family `H` on `Fin n`, two distinct disjoint pairs of edges with the same union are
exactly a 4-cycle in the graph whose edges are the members of `H`. Hence
`forcingThreshold n 2 = ex(n, C4) + 1`.
-/

namespace Erdos643T2
open Finset SimpleGraph

variable {n : ℕ}

/-- The graph on `Fin n` whose edges are the 2-sets in `H`. -/
def graphOf (H : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ({a, b} : Finset (Fin n)) ∈ H
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

@[simp] theorem graphOf_adj (H : Finset (Finset (Fin n))) (a b : Fin n) :
    (graphOf H).Adj a b ↔ a ≠ b ∧ ({a, b} : Finset (Fin n)) ∈ H := Iff.rfl

instance (H : Finset (Finset (Fin n))) : DecidableRel (graphOf H).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ({a, b} : Finset (Fin n)) ∈ H))

theorem toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 (Fin n) → Finset (Fin n)) := by
  intro z w h
  ext x
  rw [← Sym2.mem_toFinset, h, Sym2.mem_toFinset]

theorem image_edgeFinset (H : Finset (Finset (Fin n))) (hH : H.IsUniform 2) :
    (graphOf H).edgeFinset.image Sym2.toFinset = H := by
  ext s
  simp only [mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, graphOf_adj] at he
      rw [Sym2.toFinset_mk_eq]
      exact he.2
  · intro hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hH s hs)
    exact ⟨s(a, b), (mem_edgeSet _).2 ((graphOf_adj _ _ _).2 ⟨hab, hs⟩), Sym2.toFinset_mk_eq⟩

theorem card_edgeFinset_graphOf (H : Finset (Finset (Fin n))) (hH : H.IsUniform 2) :
    #(graphOf H).edgeFinset = #H := by
  conv_rhs => rw [← image_edgeFinset H hH]
  rw [card_image_of_injective _ toFinset_injective]

/-- Four distinct vertices around a cycle give a copy of `C4` (as in the Erdős 765 proof by
@kDylanHayes). -/
theorem not_free_of_cycle {G : SimpleGraph (Fin n)}
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) :
    ¬ (cycleGraph 4).Free G := by
  intro hfree
  let f : Fin 4 → Fin n := ![a, b, c, d]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> simp_all [eq_comm]
  have hcopy : (cycleGraph 4) ⊑ G := by
    refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [cycleGraph_adj, f] at hij ⊢ <;> first | exact absurd hij (by decide) |
      simp_all [G.adj_comm]
  exact hfree hcopy

/-- The four pairs of a 4-cycle , each given in either order. -/
theorem not_free_of_pairs {H : Finset (Finset (Fin n))} {a1 a2 b1 b2 : Fin n}
    (h12 : a1 ≠ a2) (hb : b1 ≠ b2) (h11 : a1 ≠ b1) (h1b2 : a1 ≠ b2) (h2b1 : a2 ≠ b1) (h22 : a2 ≠ b2)
    (hA : ({a1, a2} : Finset (Fin n)) ∈ H ∨ ({a2, a1} : Finset (Fin n)) ∈ H)
    (hB : ({b1, b2} : Finset (Fin n)) ∈ H ∨ ({b2, b1} : Finset (Fin n)) ∈ H)
    (hC : ({a1, b1} : Finset (Fin n)) ∈ H ∨ ({b1, a1} : Finset (Fin n)) ∈ H)
    (hD : ({a2, b2} : Finset (Fin n)) ∈ H ∨ ({b2, a2} : Finset (Fin n)) ∈ H) :
    ¬ (cycleGraph 4).Free (graphOf H) := by
  have e : ∀ {x y : Fin n}, x ≠ y →
      (({x, y} : Finset (Fin n)) ∈ H ∨ ({y, x} : Finset (Fin n)) ∈ H) → (graphOf H).Adj x y := by
    intro x y hxy h
    refine (graphOf_adj _ _ _).2 ⟨hxy, ?_⟩
    rcases h with h | h
    · exact h
    · rwa [Finset.pair_comm]
  have hA' : ({a2, a1} : Finset (Fin n)) ∈ H ∨ ({a1, a2} : Finset (Fin n)) ∈ H := hA.symm
  have hD' : ({b2, a2} : Finset (Fin n)) ∈ H ∨ ({a2, b2} : Finset (Fin n)) ∈ H := hD.symm
  exact not_free_of_cycle h11 h1b2 h12 hb h2b1.symm h22.symm (e h11 hC) (e hb hB)
    (e h22.symm hD') (e h12.symm hA')

/-- A repeated disjoint union in a 2-uniform family is a 4-cycle. -/
theorem not_free_of_hasRDU {H : Finset (Finset (Fin n))} (hH : H.IsUniform 2)
    (h : H.HasRepeatedDisjointUnion) : ¬ (cycleGraph 4).Free (graphOf H) := by
  obtain ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hU, -, -, hAC, hAD, hBC, hBD⟩ := h
  obtain ⟨a1, a2, ha, rfl⟩ := card_eq_two.1 (hH A hA)
  obtain ⟨b1, b2, hb, rfl⟩ := card_eq_two.1 (hH B hB)
  obtain ⟨c1, c2, hc, rfl⟩ := card_eq_two.1 (hH C hC)
  obtain ⟨d1, d2, hd, rfl⟩ := card_eq_two.1 (hH D hD)
  simp only [disjoint_insert_left, disjoint_insert_right, disjoint_singleton_left,
    disjoint_singleton_right, mem_insert, mem_singleton, not_or] at hAB hCD
  have hm : ∀ x, x ∈ ({a1, a2} : Finset (Fin n)) ∪ {b1, b2} ↔ x ∈ ({c1, c2} : Finset (Fin n)) ∪ {d1, d2} :=
    fun x ↦ by rw [hU]
  have hc1 := (hm c1).2 (by simp)
  have hc2 := (hm c2).2 (by simp)
  have hd1 := (hm d1).2 (by simp)
  have hd2 := (hm d2).2 (by simp)
  simp only [mem_union, mem_insert, mem_singleton, or_assoc] at hc1 hc2 hd1 hd2
  rcases hc1 with h | h | h | h <;> subst c1 <;> rcases hc2 with h | h | h | h <;> subst c2 <;>
    rcases hd1 with h | h | h | h <;> subst d1 <;> rcases hd2 with h | h | h | h <;> subst d2 <;>
    simp only [ne_eq, not_true_eq_false, and_false, false_and, and_true, true_and] at * <;>
    first
    | (exfalso; simp_all [Finset.pair_comm]; done)
    | (apply not_free_of_pairs (a1 := a1) (a2 := a2) (b1 := b1) (b2 := b2) <;> (first | assumption | exact Ne.symm ‹_› | exact Or.inl ‹_› | exact Or.inr ‹_› | (intro h; simp_all [eq_comm]; done)))
    | (apply not_free_of_pairs (a1 := a1) (a2 := a2) (b1 := b2) (b2 := b1) <;> (first | assumption | exact Ne.symm ‹_› | exact Or.inl ‹_› | exact Or.inr ‹_› | (intro h; simp_all [eq_comm]; done)))
    | (apply not_free_of_pairs (a1 := a2) (a2 := a1) (b1 := b1) (b2 := b2) <;> (first | assumption | exact Ne.symm ‹_› | exact Or.inl ‹_› | exact Or.inr ‹_› | (intro h; simp_all [eq_comm]; done)))
    | (apply not_free_of_pairs (a1 := a2) (a2 := a1) (b1 := b2) (b2 := b1) <;> (first | assumption | exact Ne.symm ‹_› | exact Or.inl ‹_› | exact Or.inr ‹_› | (intro h; simp_all [eq_comm]; done)))


/-- Conversely, a 4-cycle in the graph of `H` is a repeated disjoint union. -/
theorem hasRDU_of_not_free {H : Finset (Finset (Fin n))} (h : ¬ (cycleGraph 4).Free (graphOf H)) :
    H.HasRepeatedDisjointUnion := by
  rw [not_free] at h
  obtain ⟨f⟩ := h
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → (graphOf H).Adj (f i) (f j) :=
    fun i j hij ↦ f.toHom.map_adj hij
  have a01 := hadj 0 1 (by simp [cycleGraph_adj])
  have a12 := hadj 1 2 (by simp [cycleGraph_adj])
  have a23 := hadj 2 3 (by simp [cycleGraph_adj])
  have a30 := hadj 3 0 (by simp [cycleGraph_adj]; decide)
  have hne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij h ↦ hij (f.injective h)
  have n01 := hne 0 1 (by decide)
  have n02 := hne 0 2 (by decide)
  have n03 := hne 0 3 (by decide)
  have n12 := hne 1 2 (by decide)
  have n13 := hne 1 3 (by decide)
  have n23 := hne 2 3 (by decide)
  rw [graphOf_adj] at a01 a12 a23 a30
  refine ⟨{f 0, f 1}, a01.2, {f 2, f 3}, a23.2, {f 1, f 2}, a12.2, {f 3, f 0}, a30.2, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [n02.symm, n03.symm, n12.symm, n13.symm]
  · simp [n13.symm, n23.symm, n01, n02]
  · ext x; simp; tauto
  all_goals
    intro h
    simp only [Finset.ext_iff] at h
    have h0 := h (f 0)
    have h1 := h (f 1)
    have h2 := h (f 2)
    have h3 := h (f 3)
    simp [n01, n02, n03, n12, n13, n23, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm,
      n23.symm] at h0 h1 h2 h3

theorem free_iff {H : Finset (Finset (Fin n))} (hH : H.IsUniform 2) :
    (cycleGraph 4).Free (graphOf H) ↔ ¬ H.HasRepeatedDisjointUnion :=
  ⟨fun hf hr ↦ not_free_of_hasRDU hH hr hf, fun hr ↦ by_contra fun hf ↦ hr (hasRDU_of_not_free hf)⟩

theorem cycleGraph_four_ne_bot : cycleGraph 4 ≠ ⊥ := by
  intro h
  have : (cycleGraph 4).Adj 0 1 := by simp [cycleGraph_adj]
  rw [h] at this
  exact this

/-- `f(n; 2) = ex(n, C4) + 1`. -/
theorem forcingThreshold_two (n : ℕ) :
    Erdos643.forcingThreshold n 2 = extremalNumber n (cycleGraph 4) + 1 := by
  apply le_antisymm
  · rw [Erdos643.forcingThreshold_le_iff]
    intro H hH hcard
    by_contra hr
    have hfree := (free_iff hH).2 hr
    have := card_edgeFinset_le_extremalNumber hfree
    rw [Fintype.card_fin, card_edgeFinset_graphOf H hH] at this
    omega
  · obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) cycleGraph_four_ne_bot
    have hfree := (isExtremal_free_iff.1 hG).1
    have hcardG := card_edgeFinset_of_isExtremal_free hG
    rw [Fintype.card_fin] at hcardG
    by_contra hlt
    have hle : Erdos643.forcingThreshold n 2 ≤ extremalNumber n (cycleGraph 4) := by omega
    rw [Erdos643.forcingThreshold_le_iff] at hle
    let H := G.edgeFinset.image Sym2.toFinset
    have hH : H.IsUniform 2 := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := mem_image.1 he
      exact Sym2.card_toFinset_of_not_isDiag z (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 hz))
    have hcardH : #H = #G.edgeFinset := card_image_of_injective _ toFinset_injective
    have hr := hle H hH (by rw [hcardH, hcardG])
    have hsub : graphOf H ≤ G := by
      intro a b hab
      rw [graphOf_adj] at hab
      obtain ⟨z, hz, hzab⟩ := mem_image.1 hab.2
      rw [← Sym2.toFinset_mk_eq] at hzab
      rw [toFinset_injective hzab] at hz
      exact (mem_edgeFinset.1 hz)
    exact (free_iff hH).1 (fun hc ↦ hfree (hc.mono_right hsub)) hr

end Erdos643T2


/-!
# Assembly of Erdős 643 (i)

The answer is `n` for `t = 1`, `n^{3/2}/2` for `t = 2` and `C(n, t-1)` for `t ≥ 3`.
The cases `t = 1` and the reduction `f(n;2) = ex(n,C4) + 1` are proved above. The theorem below
takes the two literature inputs as hypotheses: `ex(n,C4) ~ n^{3/2}/2` (Erdős 765, formally proved
in plby/lean-proofs) and Erdős 643 (ii).
-/

namespace Erdos643I
open Filter Asymptotics SimpleGraph

/-- The candidate answer for Erdős 643 (i). -/
noncomputable def answer (t n : ℕ) : ℝ :=
  if t = 1 then (n : ℝ) else if t = 2 then (n : ℝ) ^ (3 / 2 : ℝ) / 2 else ((n.choose (t - 1) : ℕ) : ℝ)

theorem parts_i_of
    (h765 : (fun n : ℕ ↦ (extremalNumber n (cycleGraph 4) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / 2)
    (hii : ∀ t : ℕ, 3 ≤ t →
      (fun n ↦ (Erdos643.forcingThreshold n t : ℝ)) ~[atTop] (fun n ↦ (n.choose (t - 1) : ℝ))) :
    ∀ t : ℕ, 1 ≤ t → (fun n ↦ (Erdos643.forcingThreshold n t : ℝ)) ~[atTop] answer t := by
  intro t ht
  rcases Nat.lt_or_ge t 3 with h3 | h3
  · interval_cases t
    · have e : answer 1 = fun n : ℕ ↦ (n : ℝ) := by funext n; simp [answer]
      rw [e]; exact Erdos643T1.t_one_asymp
    · have hg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / 2) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const
          (by norm_num)
      have h1 : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / 2 :=
        (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hg)))
      have := h765.add_isLittleO h1
      have e : answer 2 = fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ) / 2 := by funext n; simp [answer]
      rw [e]
      have e2 : (fun n ↦ (Erdos643.forcingThreshold n 2 : ℝ)) =
          (fun n : ℕ ↦ (extremalNumber n (cycleGraph 4) : ℝ)) + fun _ ↦ (1 : ℝ) := by
        funext n; simp [Erdos643T2.forcingThreshold_two]
      rw [e2]; exact this
  · have : answer t = fun n ↦ (n.choose (t - 1) : ℝ) := by
      funext n
      have h1 : t ≠ 1 := by omega
      have h2 : t ≠ 2 := by omega
      simp [answer, h1, h2]
    rw [this]; exact hii t h3

end Erdos643I

