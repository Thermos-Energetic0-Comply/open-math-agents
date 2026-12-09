import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3

-- Step Erdos827.erdos_827.variants.n_five_le.R3.H2: hypothesis H2 of reduction Erdos827.erdos_827.variants.n_five_le.R3
-- Credit: @Thermos-Energetic0-Comply
-- Refutation of H2. Counterexample found by @aren209 (desk note 2059109); formalized here.
--
-- If a + b = c + d, the point reflection x ↦ (c + d) - x swaps a with b and c with d and preserves
-- distances, so the triangles {a, c, d} and {b, c, d} have the same circumradius and share the edge
-- {c, d}. The 37 integer points below (the cube {0,1}^5 and five more points of {0,1}^6, mapped to
-- the plane by a generic linear map) are in general position and contain 837 parallelograms. No
-- 5-subset contains two of them, so the 837 · 33 = 27621 sets Q ∪ {e} are distinct shared-edge
-- 5-sets, more than the 21978 that H2 allows.

open EuclideanGeometry

namespace W827

def pts : List (ℤ × ℤ) :=
  [(0, 0), (177, -148), (-86, -129), (91, -277), (-60, -75), (117, -223), (-146, -204), (31, -352), (-188, 179), (-11, 31), (-274, 50), (-97, -98), (-248, 104), (-71, -44), (-334, -25), (-157, -173), (127, -143), (304, -291), (41, -272), (218, -420), (67, -218), (244, -366), (-19, -347), (158, -495), (-61, 36), (116, -112), (-147, -93), (30, -241), (-121, -39), (56, -187), (-207, -168), (-30, -316), (146, 179), (273, 36), (-42, 358), (86, 104), (85, 215)]

def ptN (n : ℕ) : ℤ × ℤ := pts.getD n (0, 0)

def pt (i : Fin 37) : ℤ × ℤ := ptN i.val

def crN (i j k : ℕ) : ℤ :=
  ((ptN j).1 - (ptN i).1) * ((ptN k).2 - (ptN i).2) - ((ptN j).2 - (ptN i).2) * ((ptN k).1 - (ptN i).1)

def dtN (i j k l : ℕ) : ℤ :=
  let x1 := (ptN j).1 - (ptN i).1; let y1 := (ptN j).2 - (ptN i).2
  let x2 := (ptN k).1 - (ptN i).1; let y2 := (ptN k).2 - (ptN i).2
  let x3 := (ptN l).1 - (ptN i).1; let y3 := (ptN l).2 - (ptN i).2
  (x1^2 + y1^2) * (x2 * y3 - x3 * y2) - (x2^2 + y2^2) * (x1 * y3 - x3 * y1)
    + (x3^2 + y3^2) * (x1 * y2 - x2 * y1)

def crZ (i j k : Fin 37) : ℤ := crN i.val j.val k.val
def dtZ (i j k l : Fin 37) : ℤ := dtN i.val j.val k.val l.val

def injRow (i : ℕ) : Bool := (List.range 37).all fun j => i == j || ptN i != ptN j

def colRow (i : ℕ) : Bool := (List.range 37).all fun j =>
  (List.range 37).all fun k => i == j || j == k || i == k || crN i j k != 0

def upN (i : ℕ) : List ℕ := List.range' (i + 1) (36 - i)

def cycRow (i : ℕ) : Bool := (upN i).all fun j => (upN j).all fun k =>
  (upN k).all fun l => dtN i j k l != 0

theorem inj_0 : injRow 0 = true := by decide +kernel
theorem inj_1 : injRow 1 = true := by decide +kernel
theorem inj_2 : injRow 2 = true := by decide +kernel
theorem inj_3 : injRow 3 = true := by decide +kernel
theorem inj_4 : injRow 4 = true := by decide +kernel
theorem inj_5 : injRow 5 = true := by decide +kernel
theorem inj_6 : injRow 6 = true := by decide +kernel
theorem inj_7 : injRow 7 = true := by decide +kernel
theorem inj_8 : injRow 8 = true := by decide +kernel
theorem inj_9 : injRow 9 = true := by decide +kernel
theorem inj_10 : injRow 10 = true := by decide +kernel
theorem inj_11 : injRow 11 = true := by decide +kernel
theorem inj_12 : injRow 12 = true := by decide +kernel
theorem inj_13 : injRow 13 = true := by decide +kernel
theorem inj_14 : injRow 14 = true := by decide +kernel
theorem inj_15 : injRow 15 = true := by decide +kernel
theorem inj_16 : injRow 16 = true := by decide +kernel
theorem inj_17 : injRow 17 = true := by decide +kernel
theorem inj_18 : injRow 18 = true := by decide +kernel
theorem inj_19 : injRow 19 = true := by decide +kernel
theorem inj_20 : injRow 20 = true := by decide +kernel
theorem inj_21 : injRow 21 = true := by decide +kernel
theorem inj_22 : injRow 22 = true := by decide +kernel
theorem inj_23 : injRow 23 = true := by decide +kernel
theorem inj_24 : injRow 24 = true := by decide +kernel
theorem inj_25 : injRow 25 = true := by decide +kernel
theorem inj_26 : injRow 26 = true := by decide +kernel
theorem inj_27 : injRow 27 = true := by decide +kernel
theorem inj_28 : injRow 28 = true := by decide +kernel
theorem inj_29 : injRow 29 = true := by decide +kernel
theorem inj_30 : injRow 30 = true := by decide +kernel
theorem inj_31 : injRow 31 = true := by decide +kernel
theorem inj_32 : injRow 32 = true := by decide +kernel
theorem inj_33 : injRow 33 = true := by decide +kernel
theorem inj_34 : injRow 34 = true := by decide +kernel
theorem inj_35 : injRow 35 = true := by decide +kernel
theorem inj_36 : injRow 36 = true := by decide +kernel

theorem h_inj : ∀ i, i < 37 → injRow i = true := by
  intro i hi
  interval_cases i
  exacts [inj_0, inj_1, inj_2, inj_3, inj_4, inj_5, inj_6, inj_7, inj_8, inj_9, inj_10, inj_11, inj_12, inj_13, inj_14, inj_15, inj_16, inj_17, inj_18, inj_19, inj_20, inj_21, inj_22, inj_23, inj_24, inj_25, inj_26, inj_27, inj_28, inj_29, inj_30, inj_31, inj_32, inj_33, inj_34, inj_35, inj_36]

theorem col_0 : colRow 0 = true := by decide +kernel
theorem col_1 : colRow 1 = true := by decide +kernel
theorem col_2 : colRow 2 = true := by decide +kernel
theorem col_3 : colRow 3 = true := by decide +kernel
theorem col_4 : colRow 4 = true := by decide +kernel
theorem col_5 : colRow 5 = true := by decide +kernel
theorem col_6 : colRow 6 = true := by decide +kernel
theorem col_7 : colRow 7 = true := by decide +kernel
theorem col_8 : colRow 8 = true := by decide +kernel
theorem col_9 : colRow 9 = true := by decide +kernel
theorem col_10 : colRow 10 = true := by decide +kernel
theorem col_11 : colRow 11 = true := by decide +kernel
theorem col_12 : colRow 12 = true := by decide +kernel
theorem col_13 : colRow 13 = true := by decide +kernel
theorem col_14 : colRow 14 = true := by decide +kernel
theorem col_15 : colRow 15 = true := by decide +kernel
theorem col_16 : colRow 16 = true := by decide +kernel
theorem col_17 : colRow 17 = true := by decide +kernel
theorem col_18 : colRow 18 = true := by decide +kernel
theorem col_19 : colRow 19 = true := by decide +kernel
theorem col_20 : colRow 20 = true := by decide +kernel
theorem col_21 : colRow 21 = true := by decide +kernel
theorem col_22 : colRow 22 = true := by decide +kernel
theorem col_23 : colRow 23 = true := by decide +kernel
theorem col_24 : colRow 24 = true := by decide +kernel
theorem col_25 : colRow 25 = true := by decide +kernel
theorem col_26 : colRow 26 = true := by decide +kernel
theorem col_27 : colRow 27 = true := by decide +kernel
theorem col_28 : colRow 28 = true := by decide +kernel
theorem col_29 : colRow 29 = true := by decide +kernel
theorem col_30 : colRow 30 = true := by decide +kernel
theorem col_31 : colRow 31 = true := by decide +kernel
theorem col_32 : colRow 32 = true := by decide +kernel
theorem col_33 : colRow 33 = true := by decide +kernel
theorem col_34 : colRow 34 = true := by decide +kernel
theorem col_35 : colRow 35 = true := by decide +kernel
theorem col_36 : colRow 36 = true := by decide +kernel

theorem h_col : ∀ i, i < 37 → colRow i = true := by
  intro i hi
  interval_cases i
  exacts [col_0, col_1, col_2, col_3, col_4, col_5, col_6, col_7, col_8, col_9, col_10, col_11, col_12, col_13, col_14, col_15, col_16, col_17, col_18, col_19, col_20, col_21, col_22, col_23, col_24, col_25, col_26, col_27, col_28, col_29, col_30, col_31, col_32, col_33, col_34, col_35, col_36]

theorem cyc_0 : cycRow 0 = true := by decide +kernel
theorem cyc_1 : cycRow 1 = true := by decide +kernel
theorem cyc_2 : cycRow 2 = true := by decide +kernel
theorem cyc_3 : cycRow 3 = true := by decide +kernel
theorem cyc_4 : cycRow 4 = true := by decide +kernel
theorem cyc_5 : cycRow 5 = true := by decide +kernel
theorem cyc_6 : cycRow 6 = true := by decide +kernel
theorem cyc_7 : cycRow 7 = true := by decide +kernel
theorem cyc_8 : cycRow 8 = true := by decide +kernel
theorem cyc_9 : cycRow 9 = true := by decide +kernel
theorem cyc_10 : cycRow 10 = true := by decide +kernel
theorem cyc_11 : cycRow 11 = true := by decide +kernel
theorem cyc_12 : cycRow 12 = true := by decide +kernel
theorem cyc_13 : cycRow 13 = true := by decide +kernel
theorem cyc_14 : cycRow 14 = true := by decide +kernel
theorem cyc_15 : cycRow 15 = true := by decide +kernel
theorem cyc_16 : cycRow 16 = true := by decide +kernel
theorem cyc_17 : cycRow 17 = true := by decide +kernel
theorem cyc_18 : cycRow 18 = true := by decide +kernel
theorem cyc_19 : cycRow 19 = true := by decide +kernel
theorem cyc_20 : cycRow 20 = true := by decide +kernel
theorem cyc_21 : cycRow 21 = true := by decide +kernel
theorem cyc_22 : cycRow 22 = true := by decide +kernel
theorem cyc_23 : cycRow 23 = true := by decide +kernel
theorem cyc_24 : cycRow 24 = true := by decide +kernel
theorem cyc_25 : cycRow 25 = true := by decide +kernel
theorem cyc_26 : cycRow 26 = true := by decide +kernel
theorem cyc_27 : cycRow 27 = true := by decide +kernel
theorem cyc_28 : cycRow 28 = true := by decide +kernel
theorem cyc_29 : cycRow 29 = true := by decide +kernel
theorem cyc_30 : cycRow 30 = true := by decide +kernel
theorem cyc_31 : cycRow 31 = true := by decide +kernel
theorem cyc_32 : cycRow 32 = true := by decide +kernel
theorem cyc_33 : cycRow 33 = true := by decide +kernel
theorem cyc_34 : cycRow 34 = true := by decide +kernel
theorem cyc_35 : cycRow 35 = true := by decide +kernel
theorem cyc_36 : cycRow 36 = true := by decide +kernel

theorem h_cyc : ∀ i, i < 37 → cycRow i = true := by
  intro i hi
  interval_cases i
  exacts [cyc_0, cyc_1, cyc_2, cyc_3, cyc_4, cyc_5, cyc_6, cyc_7, cyc_8, cyc_9, cyc_10, cyc_11, cyc_12, cyc_13, cyc_14, cyc_15, cyc_16, cyc_17, cyc_18, cyc_19, cyc_20, cyc_21, cyc_22, cyc_23, cyc_24, cyc_25, cyc_26, cyc_27, cyc_28, cyc_29, cyc_30, cyc_31, cyc_32, cyc_33, cyc_34, cyc_35, cyc_36]

def ParP (a b c d : Fin 37) : Prop :=
  ((pt a).1 + (pt b).1 = (pt c).1 + (pt d).1 ∧ (pt a).2 + (pt b).2 = (pt c).2 + (pt d).2) ∨
  ((pt a).1 + (pt c).1 = (pt b).1 + (pt d).1 ∧ (pt a).2 + (pt c).2 = (pt b).2 + (pt d).2) ∨
  ((pt a).1 + (pt d).1 = (pt b).1 + (pt c).1 ∧ (pt a).2 + (pt d).2 = (pt b).2 + (pt c).2)

def parN (a b c d : ℕ) : Bool :=
  ((ptN a).1 + (ptN b).1 == (ptN c).1 + (ptN d).1 && (ptN a).2 + (ptN b).2 == (ptN c).2 + (ptN d).2) ||
  ((ptN a).1 + (ptN c).1 == (ptN b).1 + (ptN d).1 && (ptN a).2 + (ptN c).2 == (ptN b).2 + (ptN d).2) ||
  ((ptN a).1 + (ptN d).1 == (ptN b).1 + (ptN c).1 && (ptN a).2 + (ptN d).2 == (ptN b).2 + (ptN c).2)

lemma parN_iff (a b c d : Fin 37) : parN a.val b.val c.val d.val = true ↔ ParP a b c d := by
  simp only [parN, ParP, pt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

abbrev Quad := Fin 37 × Fin 37 × Fin 37 × Fin 37
abbrev QuadN := ℕ × ℕ × ℕ × ℕ

def qchk (q : QuadN) : Bool :=
  decide (q.1 < q.2.1) && decide (q.2.1 < q.2.2.1) && decide (q.2.2.1 < q.2.2.2) &&
  decide (q.2.2.2 < 37) && parN q.1 q.2.1 q.2.2.1 q.2.2.2 &&
  (List.range 37).all fun x =>
    (x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2) ||
    (!parN x q.2.1 q.2.2.1 q.2.2.2 && !parN q.1 x q.2.2.1 q.2.2.2 &&
     !parN q.1 q.2.1 x q.2.2.2 && !parN q.1 q.2.1 q.2.2.1 x)

def QN0 : List QuadN := [(0, 1, 2, 3), (0, 1, 4, 5), (0, 1, 6, 7), (0, 1, 8, 9), (0, 1, 10, 11), (0, 1, 12, 13), (0, 1, 14, 15), (0, 1, 16, 17), (0, 1, 18, 19), (0, 1, 20, 21), (0, 1, 22, 23), (0, 1, 24, 25), (0, 1, 26, 27), (0, 1, 28, 29), (0, 1, 30, 31), (0, 2, 4, 6), (0, 2, 5, 7), (0, 2, 8, 10), (0, 2, 9, 11), (0, 2, 12, 14), (0, 2, 13, 15), (0, 2, 16, 18), (0, 2, 17, 19), (0, 2, 20, 22), (0, 2, 21, 23), (0, 2, 24, 26), (0, 2, 25, 27), (0, 2, 28, 30), (0, 2, 29, 31), (0, 3, 4, 7)]
theorem hQ0 : QN0.all qchk = true := by decide +kernel
def QN1 : List QuadN := [(0, 3, 8, 11), (0, 3, 12, 15), (0, 3, 16, 19), (0, 3, 20, 23), (0, 3, 24, 27), (0, 3, 28, 31), (0, 4, 8, 12), (0, 4, 9, 13), (0, 4, 10, 14), (0, 4, 11, 15), (0, 4, 16, 20), (0, 4, 17, 21), (0, 4, 18, 22), (0, 4, 19, 23), (0, 4, 24, 28), (0, 4, 25, 29), (0, 4, 26, 30), (0, 4, 27, 31), (0, 4, 32, 35), (0, 5, 8, 13), (0, 5, 10, 15), (0, 5, 16, 21), (0, 5, 18, 23), (0, 5, 24, 29), (0, 5, 26, 31), (0, 6, 8, 14), (0, 6, 9, 15), (0, 6, 16, 22), (0, 6, 17, 23), (0, 6, 24, 30)]
theorem hQ1 : QN1.all qchk = true := by decide +kernel
def QN2 : List QuadN := [(0, 6, 25, 31), (0, 7, 8, 15), (0, 7, 16, 23), (0, 7, 24, 31), (0, 8, 16, 24), (0, 8, 17, 25), (0, 8, 18, 26), (0, 8, 19, 27), (0, 8, 20, 28), (0, 8, 21, 29), (0, 8, 22, 30), (0, 8, 23, 31), (0, 8, 32, 34), (0, 8, 33, 36), (0, 9, 16, 25), (0, 9, 18, 27), (0, 9, 20, 29), (0, 9, 22, 31), (0, 10, 16, 26), (0, 10, 17, 27), (0, 10, 20, 30), (0, 10, 21, 31), (0, 11, 16, 27), (0, 11, 20, 31), (0, 12, 16, 28), (0, 12, 17, 29), (0, 12, 18, 30), (0, 12, 19, 31), (0, 13, 16, 29), (0, 13, 18, 31)]
theorem hQ2 : QN2.all qchk = true := by decide +kernel
def QN3 : List QuadN := [(0, 14, 16, 30), (0, 14, 17, 31), (0, 15, 16, 31), (0, 16, 32, 33), (0, 16, 34, 36), (0, 24, 32, 36), (1, 2, 5, 6), (1, 2, 9, 10), (1, 2, 13, 14), (1, 2, 17, 18), (1, 2, 21, 22), (1, 2, 25, 26), (1, 2, 29, 30), (1, 3, 4, 6), (1, 3, 5, 7), (1, 3, 8, 10), (1, 3, 9, 11), (1, 3, 12, 14), (1, 3, 13, 15), (1, 3, 16, 18), (1, 3, 17, 19), (1, 3, 20, 22), (1, 3, 21, 23), (1, 3, 24, 26), (1, 3, 25, 27), (1, 3, 28, 30), (1, 3, 29, 31), (1, 4, 9, 12), (1, 4, 11, 14), (1, 4, 17, 20)]
theorem hQ3 : QN3.all qchk = true := by decide +kernel
def QN4 : List QuadN := [(1, 4, 19, 22), (1, 4, 25, 28), (1, 4, 27, 30), (1, 5, 8, 12), (1, 5, 9, 13), (1, 5, 10, 14), (1, 5, 11, 15), (1, 5, 16, 20), (1, 5, 17, 21), (1, 5, 18, 22), (1, 5, 19, 23), (1, 5, 24, 28), (1, 5, 25, 29), (1, 5, 26, 30), (1, 5, 27, 31), (1, 5, 32, 35), (1, 6, 9, 14), (1, 6, 17, 22), (1, 6, 25, 30), (1, 7, 8, 14), (1, 7, 9, 15), (1, 7, 16, 22), (1, 7, 17, 23), (1, 7, 24, 30), (1, 7, 25, 31), (1, 8, 17, 24), (1, 8, 19, 26), (1, 8, 21, 28), (1, 8, 23, 30), (1, 9, 16, 24)]
theorem hQ4 : QN4.all qchk = true := by decide +kernel
def QN5 : List QuadN := [(1, 9, 17, 25), (1, 9, 18, 26), (1, 9, 19, 27), (1, 9, 20, 28), (1, 9, 21, 29), (1, 9, 22, 30), (1, 9, 23, 31), (1, 9, 32, 34), (1, 9, 33, 36), (1, 10, 17, 26), (1, 10, 21, 30), (1, 11, 16, 26), (1, 11, 17, 27), (1, 11, 20, 30), (1, 11, 21, 31), (1, 12, 17, 28), (1, 12, 19, 30), (1, 13, 16, 28), (1, 13, 17, 29), (1, 13, 18, 30), (1, 13, 19, 31), (1, 14, 17, 30), (1, 15, 16, 30), (1, 15, 17, 31), (1, 17, 32, 33), (1, 17, 34, 36), (1, 25, 32, 36), (2, 3, 4, 5), (2, 3, 6, 7), (2, 3, 8, 9)]
theorem hQ5 : QN5.all qchk = true := by decide +kernel
def QN6 : List QuadN := [(2, 3, 10, 11), (2, 3, 12, 13), (2, 3, 14, 15), (2, 3, 16, 17), (2, 3, 18, 19), (2, 3, 20, 21), (2, 3, 22, 23), (2, 3, 24, 25), (2, 3, 26, 27), (2, 3, 28, 29), (2, 3, 30, 31), (2, 4, 10, 12), (2, 4, 11, 13), (2, 4, 18, 20), (2, 4, 19, 21), (2, 4, 26, 28), (2, 4, 27, 29), (2, 5, 10, 13), (2, 5, 18, 21), (2, 5, 26, 29), (2, 6, 8, 12), (2, 6, 9, 13), (2, 6, 10, 14), (2, 6, 11, 15), (2, 6, 16, 20), (2, 6, 17, 21), (2, 6, 18, 22), (2, 6, 19, 23), (2, 6, 24, 28), (2, 6, 25, 29)]
theorem hQ6 : QN6.all qchk = true := by decide +kernel
def QN7 : List QuadN := [(2, 6, 26, 30), (2, 6, 27, 31), (2, 6, 32, 35), (2, 7, 8, 13), (2, 7, 10, 15), (2, 7, 16, 21), (2, 7, 18, 23), (2, 7, 24, 29), (2, 7, 26, 31), (2, 8, 18, 24), (2, 8, 19, 25), (2, 8, 22, 28), (2, 8, 23, 29), (2, 9, 18, 25), (2, 9, 22, 29), (2, 10, 16, 24), (2, 10, 17, 25), (2, 10, 18, 26), (2, 10, 19, 27), (2, 10, 20, 28), (2, 10, 21, 29), (2, 10, 22, 30), (2, 10, 23, 31), (2, 10, 32, 34), (2, 10, 33, 36), (2, 11, 16, 25), (2, 11, 18, 27), (2, 11, 20, 29), (2, 11, 22, 31), (2, 12, 18, 28)]
theorem hQ7 : QN7.all qchk = true := by decide +kernel
def QN8 : List QuadN := [(2, 12, 19, 29), (2, 13, 18, 29), (2, 14, 16, 28), (2, 14, 17, 29), (2, 14, 18, 30), (2, 14, 19, 31), (2, 15, 16, 29), (2, 15, 18, 31), (2, 18, 32, 33), (2, 18, 34, 36), (2, 26, 32, 36), (3, 4, 11, 12), (3, 4, 19, 20), (3, 4, 27, 28), (3, 5, 10, 12), (3, 5, 11, 13), (3, 5, 18, 20), (3, 5, 19, 21), (3, 5, 26, 28), (3, 5, 27, 29), (3, 6, 9, 12), (3, 6, 11, 14), (3, 6, 17, 20), (3, 6, 19, 22), (3, 6, 25, 28), (3, 6, 27, 30), (3, 7, 8, 12), (3, 7, 9, 13), (3, 7, 10, 14), (3, 7, 11, 15)]
theorem hQ8 : QN8.all qchk = true := by decide +kernel
def QN9 : List QuadN := [(3, 7, 16, 20), (3, 7, 17, 21), (3, 7, 18, 22), (3, 7, 19, 23), (3, 7, 24, 28), (3, 7, 25, 29), (3, 7, 26, 30), (3, 7, 27, 31), (3, 7, 32, 35), (3, 8, 19, 24), (3, 8, 23, 28), (3, 9, 18, 24), (3, 9, 19, 25), (3, 9, 22, 28), (3, 9, 23, 29), (3, 10, 17, 24), (3, 10, 19, 26), (3, 10, 21, 28), (3, 10, 23, 30), (3, 11, 16, 24), (3, 11, 17, 25), (3, 11, 18, 26), (3, 11, 19, 27), (3, 11, 20, 28), (3, 11, 21, 29), (3, 11, 22, 30), (3, 11, 23, 31), (3, 11, 32, 34), (3, 11, 33, 36), (3, 12, 19, 28)]
theorem hQ9 : QN9.all qchk = true := by decide +kernel
def QN10 : List QuadN := [(3, 13, 18, 28), (3, 13, 19, 29), (3, 14, 17, 28), (3, 14, 19, 30), (3, 15, 16, 28), (3, 15, 17, 29), (3, 15, 18, 30), (3, 15, 19, 31), (3, 19, 32, 33), (3, 19, 34, 36), (3, 27, 32, 36), (4, 5, 6, 7), (4, 5, 8, 9), (4, 5, 10, 11), (4, 5, 12, 13), (4, 5, 14, 15), (4, 5, 16, 17), (4, 5, 18, 19), (4, 5, 20, 21), (4, 5, 22, 23), (4, 5, 24, 25), (4, 5, 26, 27), (4, 5, 28, 29), (4, 5, 30, 31), (4, 6, 8, 10), (4, 6, 9, 11), (4, 6, 12, 14), (4, 6, 13, 15), (4, 6, 16, 18), (4, 6, 17, 19)]
theorem hQ10 : QN10.all qchk = true := by decide +kernel
def QN11 : List QuadN := [(4, 6, 20, 22), (4, 6, 21, 23), (4, 6, 24, 26), (4, 6, 25, 27), (4, 6, 28, 30), (4, 6, 29, 31), (4, 7, 8, 11), (4, 7, 12, 15), (4, 7, 16, 19), (4, 7, 20, 23), (4, 7, 24, 27), (4, 7, 28, 31), (4, 8, 20, 24), (4, 8, 21, 25), (4, 8, 22, 26), (4, 8, 23, 27), (4, 8, 34, 35), (4, 9, 20, 25), (4, 9, 22, 27), (4, 10, 20, 26), (4, 10, 21, 27), (4, 11, 20, 27), (4, 12, 16, 24), (4, 12, 17, 25), (4, 12, 18, 26), (4, 12, 19, 27), (4, 12, 20, 28), (4, 12, 21, 29), (4, 12, 22, 30), (4, 12, 23, 31)]
theorem hQ11 : QN11.all qchk = true := by decide +kernel
def QN12 : List QuadN := [(4, 12, 32, 34), (4, 12, 33, 36), (4, 13, 16, 25), (4, 13, 18, 27), (4, 13, 20, 29), (4, 13, 22, 31), (4, 14, 16, 26), (4, 14, 17, 27), (4, 14, 20, 30), (4, 14, 21, 31), (4, 15, 16, 27), (4, 15, 20, 31), (4, 16, 33, 35), (4, 20, 32, 33), (4, 20, 34, 36), (4, 24, 35, 36), (4, 28, 32, 36), (5, 6, 9, 10), (5, 6, 13, 14), (5, 6, 17, 18), (5, 6, 21, 22), (5, 6, 25, 26), (5, 6, 29, 30), (5, 7, 8, 10), (5, 7, 9, 11), (5, 7, 12, 14), (5, 7, 13, 15), (5, 7, 16, 18), (5, 7, 17, 19), (5, 7, 20, 22)]
theorem hQ12 : QN12.all qchk = true := by decide +kernel
def QN13 : List QuadN := [(5, 7, 21, 23), (5, 7, 24, 26), (5, 7, 25, 27), (5, 7, 28, 30), (5, 7, 29, 31), (5, 8, 21, 24), (5, 8, 23, 26), (5, 9, 20, 24), (5, 9, 21, 25), (5, 9, 22, 26), (5, 9, 23, 27), (5, 9, 34, 35), (5, 10, 21, 26), (5, 11, 20, 26), (5, 11, 21, 27), (5, 12, 17, 24), (5, 12, 19, 26), (5, 12, 21, 28), (5, 12, 23, 30), (5, 13, 16, 24), (5, 13, 17, 25), (5, 13, 18, 26), (5, 13, 19, 27), (5, 13, 20, 28), (5, 13, 21, 29), (5, 13, 22, 30), (5, 13, 23, 31), (5, 13, 32, 34), (5, 13, 33, 36), (5, 14, 17, 26)]
theorem hQ13 : QN13.all qchk = true := by decide +kernel
def QN14 : List QuadN := [(5, 14, 21, 30), (5, 15, 16, 26), (5, 15, 17, 27), (5, 15, 20, 30), (5, 15, 21, 31), (5, 17, 33, 35), (5, 21, 32, 33), (5, 21, 34, 36), (5, 25, 35, 36), (5, 29, 32, 36), (6, 7, 8, 9), (6, 7, 10, 11), (6, 7, 12, 13), (6, 7, 14, 15), (6, 7, 16, 17), (6, 7, 18, 19), (6, 7, 20, 21), (6, 7, 22, 23), (6, 7, 24, 25), (6, 7, 26, 27), (6, 7, 28, 29), (6, 7, 30, 31), (6, 8, 22, 24), (6, 8, 23, 25), (6, 9, 22, 25), (6, 10, 20, 24), (6, 10, 21, 25), (6, 10, 22, 26), (6, 10, 23, 27), (6, 10, 34, 35)]
theorem hQ14 : QN14.all qchk = true := by decide +kernel
def QN15 : List QuadN := [(6, 11, 20, 25), (6, 11, 22, 27), (6, 12, 18, 24), (6, 12, 19, 25), (6, 12, 22, 28), (6, 12, 23, 29), (6, 13, 18, 25), (6, 13, 22, 29), (6, 14, 16, 24), (6, 14, 17, 25), (6, 14, 18, 26), (6, 14, 19, 27), (6, 14, 20, 28), (6, 14, 21, 29), (6, 14, 22, 30), (6, 14, 23, 31), (6, 14, 32, 34), (6, 14, 33, 36), (6, 15, 16, 25), (6, 15, 18, 27), (6, 15, 20, 29), (6, 15, 22, 31), (6, 18, 33, 35), (6, 22, 32, 33), (6, 22, 34, 36), (6, 26, 35, 36), (6, 30, 32, 36), (7, 8, 23, 24), (7, 9, 22, 24), (7, 9, 23, 25)]
theorem hQ15 : QN15.all qchk = true := by decide +kernel
def QN16 : List QuadN := [(7, 10, 21, 24), (7, 10, 23, 26), (7, 11, 20, 24), (7, 11, 21, 25), (7, 11, 22, 26), (7, 11, 23, 27), (7, 11, 34, 35), (7, 12, 19, 24), (7, 12, 23, 28), (7, 13, 18, 24), (7, 13, 19, 25), (7, 13, 22, 28), (7, 13, 23, 29), (7, 14, 17, 24), (7, 14, 19, 26), (7, 14, 21, 28), (7, 14, 23, 30), (7, 15, 16, 24), (7, 15, 17, 25), (7, 15, 18, 26), (7, 15, 19, 27), (7, 15, 20, 28), (7, 15, 21, 29), (7, 15, 22, 30), (7, 15, 23, 31), (7, 15, 32, 34), (7, 15, 33, 36), (7, 19, 33, 35), (7, 23, 32, 33), (7, 23, 34, 36)]
theorem hQ16 : QN16.all qchk = true := by decide +kernel
def QN17 : List QuadN := [(7, 27, 35, 36), (7, 31, 32, 36), (8, 9, 10, 11), (8, 9, 12, 13), (8, 9, 14, 15), (8, 9, 16, 17), (8, 9, 18, 19), (8, 9, 20, 21), (8, 9, 22, 23), (8, 9, 24, 25), (8, 9, 26, 27), (8, 9, 28, 29), (8, 9, 30, 31), (8, 10, 12, 14), (8, 10, 13, 15), (8, 10, 16, 18), (8, 10, 17, 19), (8, 10, 20, 22), (8, 10, 21, 23), (8, 10, 24, 26), (8, 10, 25, 27), (8, 10, 28, 30), (8, 10, 29, 31), (8, 11, 12, 15), (8, 11, 16, 19), (8, 11, 20, 23), (8, 11, 24, 27), (8, 11, 28, 31), (8, 12, 16, 20), (8, 12, 17, 21)]
theorem hQ17 : QN17.all qchk = true := by decide +kernel
def QN18 : List QuadN := [(8, 12, 18, 22), (8, 12, 19, 23), (8, 12, 24, 28), (8, 12, 25, 29), (8, 12, 26, 30), (8, 12, 27, 31), (8, 12, 32, 35), (8, 13, 16, 21), (8, 13, 18, 23), (8, 13, 24, 29), (8, 13, 26, 31), (8, 14, 16, 22), (8, 14, 17, 23), (8, 14, 24, 30), (8, 14, 25, 31), (8, 15, 16, 23), (8, 15, 24, 31), (8, 16, 33, 34), (8, 24, 32, 33), (8, 24, 34, 36), (9, 10, 13, 14), (9, 10, 17, 18), (9, 10, 21, 22), (9, 10, 25, 26), (9, 10, 29, 30), (9, 11, 12, 14), (9, 11, 13, 15), (9, 11, 16, 18), (9, 11, 17, 19), (9, 11, 20, 22)]
theorem hQ18 : QN18.all qchk = true := by decide +kernel
def QN19 : List QuadN := [(9, 11, 21, 23), (9, 11, 24, 26), (9, 11, 25, 27), (9, 11, 28, 30), (9, 11, 29, 31), (9, 12, 17, 20), (9, 12, 19, 22), (9, 12, 25, 28), (9, 12, 27, 30), (9, 13, 16, 20), (9, 13, 17, 21), (9, 13, 18, 22), (9, 13, 19, 23), (9, 13, 24, 28), (9, 13, 25, 29), (9, 13, 26, 30), (9, 13, 27, 31), (9, 13, 32, 35), (9, 14, 17, 22), (9, 14, 25, 30), (9, 15, 16, 22), (9, 15, 17, 23), (9, 15, 24, 30), (9, 15, 25, 31), (9, 17, 33, 34), (9, 25, 32, 33), (9, 25, 34, 36), (10, 11, 12, 13), (10, 11, 14, 15), (10, 11, 16, 17)]
theorem hQ19 : QN19.all qchk = true := by decide +kernel
def QN20 : List QuadN := [(10, 11, 18, 19), (10, 11, 20, 21), (10, 11, 22, 23), (10, 11, 24, 25), (10, 11, 26, 27), (10, 11, 28, 29), (10, 11, 30, 31), (10, 12, 18, 20), (10, 12, 19, 21), (10, 12, 26, 28), (10, 12, 27, 29), (10, 13, 18, 21), (10, 13, 26, 29), (10, 14, 16, 20), (10, 14, 17, 21), (10, 14, 18, 22), (10, 14, 19, 23), (10, 14, 24, 28), (10, 14, 25, 29), (10, 14, 26, 30), (10, 14, 27, 31), (10, 14, 32, 35), (10, 15, 16, 21), (10, 15, 18, 23), (10, 15, 24, 29), (10, 15, 26, 31), (10, 18, 33, 34), (10, 26, 32, 33), (10, 26, 34, 36), (11, 12, 19, 20)]
theorem hQ20 : QN20.all qchk = true := by decide +kernel
def QN21 : List QuadN := [(11, 12, 27, 28), (11, 13, 18, 20), (11, 13, 19, 21), (11, 13, 26, 28), (11, 13, 27, 29), (11, 14, 17, 20), (11, 14, 19, 22), (11, 14, 25, 28), (11, 14, 27, 30), (11, 15, 16, 20), (11, 15, 17, 21), (11, 15, 18, 22), (11, 15, 19, 23), (11, 15, 24, 28), (11, 15, 25, 29), (11, 15, 26, 30), (11, 15, 27, 31), (11, 15, 32, 35), (11, 19, 33, 34), (11, 27, 32, 33), (11, 27, 34, 36), (12, 13, 14, 15), (12, 13, 16, 17), (12, 13, 18, 19), (12, 13, 20, 21), (12, 13, 22, 23), (12, 13, 24, 25), (12, 13, 26, 27), (12, 13, 28, 29), (12, 13, 30, 31)]
theorem hQ21 : QN21.all qchk = true := by decide +kernel
def QN22 : List QuadN := [(12, 14, 16, 18), (12, 14, 17, 19), (12, 14, 20, 22), (12, 14, 21, 23), (12, 14, 24, 26), (12, 14, 25, 27), (12, 14, 28, 30), (12, 14, 29, 31), (12, 15, 16, 19), (12, 15, 20, 23), (12, 15, 24, 27), (12, 15, 28, 31), (12, 20, 33, 34), (12, 24, 33, 35), (12, 28, 32, 33), (12, 28, 34, 36), (13, 14, 17, 18), (13, 14, 21, 22), (13, 14, 25, 26), (13, 14, 29, 30), (13, 15, 16, 18), (13, 15, 17, 19), (13, 15, 20, 22), (13, 15, 21, 23), (13, 15, 24, 26), (13, 15, 25, 27), (13, 15, 28, 30), (13, 15, 29, 31), (13, 21, 33, 34), (13, 25, 33, 35)]
theorem hQ22 : QN22.all qchk = true := by decide +kernel
def QN23 : List QuadN := [(13, 29, 32, 33), (13, 29, 34, 36), (14, 15, 16, 17), (14, 15, 18, 19), (14, 15, 20, 21), (14, 15, 22, 23), (14, 15, 24, 25), (14, 15, 26, 27), (14, 15, 28, 29), (14, 15, 30, 31), (14, 22, 33, 34), (14, 26, 33, 35), (14, 30, 32, 33), (14, 30, 34, 36), (15, 23, 33, 34), (15, 27, 33, 35), (15, 31, 32, 33), (15, 31, 34, 36), (16, 17, 18, 19), (16, 17, 20, 21), (16, 17, 22, 23), (16, 17, 24, 25), (16, 17, 26, 27), (16, 17, 28, 29), (16, 17, 30, 31), (16, 18, 20, 22), (16, 18, 21, 23), (16, 18, 24, 26), (16, 18, 25, 27), (16, 18, 28, 30)]
theorem hQ23 : QN23.all qchk = true := by decide +kernel
def QN24 : List QuadN := [(16, 18, 29, 31), (16, 19, 20, 23), (16, 19, 24, 27), (16, 19, 28, 31), (16, 20, 24, 28), (16, 20, 25, 29), (16, 20, 26, 30), (16, 20, 27, 31), (16, 20, 32, 35), (16, 21, 24, 29), (16, 21, 26, 31), (16, 22, 24, 30), (16, 22, 25, 31), (16, 23, 24, 31), (16, 24, 32, 34), (16, 24, 33, 36), (17, 18, 21, 22), (17, 18, 25, 26), (17, 18, 29, 30), (17, 19, 20, 22), (17, 19, 21, 23), (17, 19, 24, 26), (17, 19, 25, 27), (17, 19, 28, 30), (17, 19, 29, 31), (17, 20, 25, 28), (17, 20, 27, 30), (17, 21, 24, 28), (17, 21, 25, 29), (17, 21, 26, 30)]
theorem hQ24 : QN24.all qchk = true := by decide +kernel
def QN25 : List QuadN := [(17, 21, 27, 31), (17, 21, 32, 35), (17, 22, 25, 30), (17, 23, 24, 30), (17, 23, 25, 31), (17, 25, 32, 34), (17, 25, 33, 36), (18, 19, 20, 21), (18, 19, 22, 23), (18, 19, 24, 25), (18, 19, 26, 27), (18, 19, 28, 29), (18, 19, 30, 31), (18, 20, 26, 28), (18, 20, 27, 29), (18, 21, 26, 29), (18, 22, 24, 28), (18, 22, 25, 29), (18, 22, 26, 30), (18, 22, 27, 31), (18, 22, 32, 35), (18, 23, 24, 29), (18, 23, 26, 31), (18, 26, 32, 34), (18, 26, 33, 36), (19, 20, 27, 28), (19, 21, 26, 28), (19, 21, 27, 29), (19, 22, 25, 28), (19, 22, 27, 30)]
theorem hQ25 : QN25.all qchk = true := by decide +kernel
def QN26 : List QuadN := [(19, 23, 24, 28), (19, 23, 25, 29), (19, 23, 26, 30), (19, 23, 27, 31), (19, 23, 32, 35), (19, 27, 32, 34), (19, 27, 33, 36), (20, 21, 22, 23), (20, 21, 24, 25), (20, 21, 26, 27), (20, 21, 28, 29), (20, 21, 30, 31), (20, 22, 24, 26), (20, 22, 25, 27), (20, 22, 28, 30), (20, 22, 29, 31), (20, 23, 24, 27), (20, 23, 28, 31), (20, 24, 34, 35), (20, 28, 32, 34), (20, 28, 33, 36), (21, 22, 25, 26), (21, 22, 29, 30), (21, 23, 24, 26), (21, 23, 25, 27), (21, 23, 28, 30), (21, 23, 29, 31), (21, 25, 34, 35), (21, 29, 32, 34), (21, 29, 33, 36)]
theorem hQ26 : QN26.all qchk = true := by decide +kernel
def QN27 : List QuadN := [(22, 23, 24, 25), (22, 23, 26, 27), (22, 23, 28, 29), (22, 23, 30, 31), (22, 26, 34, 35), (22, 30, 32, 34), (22, 30, 33, 36), (23, 27, 34, 35), (23, 31, 32, 34), (23, 31, 33, 36), (24, 25, 26, 27), (24, 25, 28, 29), (24, 25, 30, 31), (24, 26, 28, 30), (24, 26, 29, 31), (24, 27, 28, 31), (24, 28, 32, 35), (25, 26, 29, 30), (25, 27, 28, 30), (25, 27, 29, 31), (25, 29, 32, 35), (26, 27, 28, 29), (26, 27, 30, 31), (26, 30, 32, 35), (27, 31, 32, 35), (28, 29, 30, 31), (32, 33, 34, 36)]
theorem hQ27 : QN27.all qchk = true := by decide +kernel

def QN : List QuadN := QN0 ++ QN1 ++ QN2 ++ QN3 ++ QN4 ++ QN5 ++ QN6 ++ QN7 ++ QN8 ++ QN9 ++ QN10 ++ QN11 ++ QN12 ++ QN13 ++ QN14 ++ QN15 ++ QN16 ++ QN17 ++ QN18 ++ QN19 ++ QN20 ++ QN21 ++ QN22 ++ QN23 ++ QN24 ++ QN25 ++ QN26 ++ QN27

theorem h_QNall : QN.all qchk = true := by
  unfold QN
  simp only [List.all_append, hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8, hQ9, hQ10, hQ11, hQ12, hQ13, hQ14, hQ15, hQ16, hQ17, hQ18, hQ19, hQ20, hQ21, hQ22, hQ23, hQ24, hQ25, hQ26, hQ27, Bool.and_self]

theorem h_QN : ∀ q ∈ QN, qchk q = true := List.all_eq_true.1 h_QNall

def code (q : QuadN) : ℕ := ((q.1 * 37 + q.2.1) * 37 + q.2.2.1) * 37 + q.2.2.2

def incr : List ℕ → Bool
  | a :: b :: t => decide (a < b) && incr (b :: t)
  | _ => true

theorem h_incr : incr (QN.map code) = true := by decide +kernel
theorem h_lenN : QN.length = 837 := by decide +kernel


lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma collinear_cross {S : Set ℝ²} (h : Collinear ℝ S) {p q s : ℝ²} (hp : p ∈ S) (hq : q ∈ S)
    (hs : s ∈ S) : (q 0 - p 0) * (s 1 - p 1) - (q 1 - p 1) * (s 0 - p 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, v, hv⟩ := h
  obtain ⟨r1, h1⟩ := hv p hp
  obtain ⟨r2, h2⟩ := hv q hq
  obtain ⟨r3, h3⟩ := hv s hs
  subst h1 h2 h3
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cosph_det {S : Set ℝ²} (h : Cospherical S) {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) :
    let x1 := b 0 - a 0; let y1 := b 1 - a 1; let x2 := c 0 - a 0; let y2 := c 1 - a 1
    let x3 := d 0 - a 0; let y3 := d 1 - a 1
    (x1^2 + y1^2) * (x2 * y3 - x3 * y2) - (x2^2 + y2^2) * (x1 * y3 - x3 * y1)
      + (x3^2 + y3^2) * (x1 * y2 - x2 * y1) = 0 := by
  obtain ⟨o, ρ, hρ⟩ := h
  have ea := dist_sq a o; have eb := dist_sq b o; have ec := dist_sq c o; have ed := dist_sq d o
  rw [hρ a ha] at ea; rw [hρ b hb] at eb; rw [hρ c hc] at ec; rw [hρ d hd] at ed
  intro x1 y1 x2 y2 x3 y3
  linear_combination (x2 * y3 - x3 * y2) * (ea - eb) - (x1 * y3 - x3 * y1) * (ea - ec)
    + (x1 * y2 - x2 * y1) * (ea - ed)

lemma par_same_radius {a b c d : ℝ²} (h : a + b = c + d) (hnc : ¬ Collinear ℝ {a, c, d}) :
    ∃ r : ℝ, Erdos827.OnCircleOfRadius {a, c, d} r ∧ Erdos827.OnCircleOfRadius {b, c, d} r := by
  have hind : AffineIndependent ℝ ![a, c, d] := affineIndependent_iff_not_collinear_set.2 hnc
  let s : Affine.Simplex ℝ ℝ² 2 := ⟨![a, c, d], hind⟩
  have m0 := s.mem_circumsphere 0
  have m1 := s.mem_circumsphere 1
  have m2 := s.mem_circumsphere 2
  rw [EuclideanGeometry.mem_sphere] at m0 m1 m2
  set o := s.circumsphere.center
  set ρ := s.circumsphere.radius
  have ea : dist a o = ρ := m0
  have ec : dist c o = ρ := m1
  have ed : dist d o = ρ := m2
  refine ⟨ρ, ⟨o, ?_⟩, ⟨(c + d) - o, ?_⟩⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hb : b = c + d - a := by rw [← h]; abel
    rcases hp with rfl | rfl | rfl
    · rw [hb, dist_eq_norm, ← ea, dist_eq_norm, ← norm_neg]; congr 1; abel
    · rw [dist_eq_norm, ← ed, dist_eq_norm, ← norm_neg]; congr 1; abel
    · rw [dist_eq_norm, ← ec, dist_eq_norm, ← norm_neg]; congr 1; abel


/-! ## Soundness of the finite checks -/

lemma inj_pt {i j : Fin 37} (h : pt i = pt j) : i = j := by
  have := List.all_eq_true.1 (h_inj i.val i.isLt) j.val (List.mem_range.2 j.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h' | h'
  · exact Fin.ext h'
  · exact absurd h h'

lemma cr_ne {i j k : Fin 37} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : crZ i j k ≠ 0 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (h_col i.val i.isLt) j.val (List.mem_range.2 j.isLt))
    k.val (List.mem_range.2 k.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with ((h | h) | h) | h
  · exact absurd (Fin.ext h) hij
  · exact absurd (Fin.ext h) hjk
  · exact absurd (Fin.ext h) hik
  · exact h

lemma mem_upN {i j : ℕ} (hij : i < j) (hj : j < 37) : j ∈ upN i := by
  simp only [upN, List.mem_range'_1]; omega

lemma dt_ne {i j k l : Fin 37} (hij : i < j) (hjk : j < k) (hkl : k < l) : dtZ i j k l ≠ 0 := by
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (h_cyc i.val i.isLt) j.val
    (mem_upN hij j.isLt)) k.val (mem_upN hjk k.isLt)) l.val (mem_upN hkl l.isLt)
  simpa only [bne_iff_ne, ne_eq, dtZ] using this

def toQ (q : QuadN) : Quad :=
  (Fin.ofNat 37 q.1, Fin.ofNat 37 q.2.1, Fin.ofNat 37 q.2.2.1, Fin.ofNat 37 q.2.2.2)

def Q : List Quad := QN.map toQ

lemma Q_prop {q : Quad} (hq : q ∈ Q) :
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ ParP q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
    ∀ x, x ≠ q.1 → x ≠ q.2.1 → x ≠ q.2.2.1 → x ≠ q.2.2.2 →
      ¬ ParP x q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ ParP q.1 x q.2.2.1 q.2.2.2 ∧
      ¬ ParP q.1 q.2.1 x q.2.2.2 ∧ ¬ ParP q.1 q.2.1 q.2.2.1 x := by
  obtain ⟨⟨a, b, c, d⟩, hn, rfl⟩ := List.mem_map.1 hq
  have h := h_QN _ hn
  simp only [qchk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hpar⟩, hx⟩ := h
  have va : (Fin.ofNat 37 a).val = a := by simp [Fin.val_ofNat]; omega
  have vb : (Fin.ofNat 37 b).val = b := by simp [Fin.val_ofNat]; omega
  have vc : (Fin.ofNat 37 c).val = c := by simp [Fin.val_ofNat]; omega
  have vd : (Fin.ofNat 37 d).val = d := by simp [Fin.val_ofNat]; omega
  simp only [toQ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.lt_def, va, vb]; exact h1
  · rw [Fin.lt_def, vb, vc]; exact h2
  · rw [Fin.lt_def, vc, vd]; exact h3
  · rw [← parN_iff, va, vb, vc, vd]; exact hpar
  · intro x hx1 hx2 hx3 hx4
    have nx1 : x.val ≠ a := fun h => hx1 (Fin.ext (h.trans va.symm))
    have nx2 : x.val ≠ b := fun h => hx2 (Fin.ext (h.trans vb.symm))
    have nx3 : x.val ≠ c := fun h => hx3 (Fin.ext (h.trans vc.symm))
    have nx4 : x.val ≠ d := fun h => hx4 (Fin.ext (h.trans vd.symm))
    rcases hx x.val x.isLt with (((e | e) | e) | e) | e
    · exact absurd e nx1
    · exact absurd e nx2
    · exact absurd e nx3
    · exact absurd e nx4
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at e
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← parN_iff]; simp only [va, vb, vc, vd]; rw [e1]; simp
      · rw [← parN_iff]; simp only [va, vb, vc, vd]; rw [e2]; simp
      · rw [← parN_iff]; simp only [va, vb, vc, vd]; rw [e3]; simp
      · rw [← parN_iff]; simp only [va, vb, vc, vd]; rw [e4]; simp

lemma incr_pairwise : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·)
  | [] , _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: t, h => by
    simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := incr_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact h.1.trans (List.rel_of_pairwise_cons ih hx)

lemma code_inj {p q : QuadN} (hp : p ∈ QN) (hq : q ∈ QN) (h : code p = code q) : p = q := by
  have hp' := h_QN _ hp
  have hq' := h_QN _ hq
  simp only [qchk, Bool.and_eq_true, decide_eq_true_eq] at hp' hq'
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only [code] at h hp' hq'
  simp only [Prod.mk.injEq]
  omega

theorem h_nodup : Q.Nodup := by
  have h1 : (QN.map code).Nodup := (incr_pairwise _ h_incr).imp (fun h => h.ne)
  have h2 : QN.Nodup := List.Nodup.of_map _ h1
  refine List.Nodup.map_on ?_ h2
  intro p hp q hq h
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  have hp' := h_QN _ hp
  have hq' := h_QN _ hq
  simp only [qchk, Bool.and_eq_true, decide_eq_true_eq] at hp' hq'
  obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, -⟩, -⟩ := hp'
  obtain ⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, -⟩, -⟩ := hq'
  simp only [toQ, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h
  simp only [Prod.mk.injEq]
  omega

theorem h_len : Q.length = 837 := by rw [Q, List.length_map, h_lenN]

/-! ## The points -/

noncomputable def P (i : Fin 37) : ℝ² := !₂[((pt i).1 : ℝ), ((pt i).2 : ℝ)]

@[simp] lemma P0 (i : Fin 37) : P i 0 = (pt i).1 := by simp [P]
@[simp] lemma P1 (i : Fin 37) : P i 1 = (pt i).2 := by simp [P]

lemma P_inj : Function.Injective P := by
  intro i j h
  apply inj_pt
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [P0, P1, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

lemma noncol {i j k : Fin 37} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {P i, P j, P k} := by
  intro h
  have := collinear_cross h (p := P i) (q := P j) (s := P k) (by simp) (by simp) (by simp)
  apply cr_ne hij hjk hik
  have e : ((crZ i j k : ℤ) : ℝ) = 0 := by
    rw [← this]; simp only [crZ, crN, P0, P1, pt]; push_cast; ring
  exact_mod_cast e

lemma list4 {α : Type*} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl⟩

noncomputable def X : Finset ℝ² := (Finset.univ : Finset (Fin 37)).image P

lemma X_card : X.card = 37 := by
  rw [X, Finset.card_image_of_injective _ P_inj]; simp

lemma mem_X {x : ℝ²} (hx : x ∈ (X : Set ℝ²)) : ∃ i, P i = x := by
  simpa [X] using hx

lemma X_gp : InGeneralPosition (X : Set ℝ²) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨i, rfl⟩ := mem_X hx
    obtain ⟨j, rfl⟩ := mem_X hy
    obtain ⟨k, rfl⟩ := mem_X hz
    exact noncol (fun h => hxy (h ▸ rfl)) (fun h => hyz (h ▸ rfl)) (fun h => hxz (h ▸ rfl))
  · intro T hT h4 hcos
    classical
    let I : Finset (Fin 37) := Finset.univ.filter (fun i => P i ∈ T)
    have hTI : T = ((I.image P : Finset ℝ²) : Set ℝ²) := by
      ext x; constructor
      · intro hx
        obtain ⟨i, rfl⟩ := mem_X (hT hx)
        rw [Finset.coe_image]
        exact ⟨i, by simp [I, hx], rfl⟩
      · intro hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, I, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact hi
    have hI : I.card = 4 := by
      rw [hTI, Set.ncard_coe_finset, Finset.card_image_of_injective _ P_inj] at h4
      exact h4
    have hlen : I.sort.length = 4 := by rw [Finset.length_sort, hI]
    obtain ⟨i0, i1, i2, i3, hl⟩ := list4 _ hlen
    have hs := (Finset.sortedLT_sort I).pairwise
    rw [hl] at hs
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hs
    have hm : ∀ i, i ∈ I.sort → P i ∈ T := by
      intro i hi
      rw [Finset.mem_sort] at hi
      simpa [I] using hi
    rw [hl] at hm
    have d := cosph_det hcos (hm i0 (by simp)) (hm i1 (by simp)) (hm i2 (by simp))
      (hm i3 (by simp))
    apply dt_ne hs.1.1 hs.2.1.1 hs.2.2
    have e : ((dtZ i0 i1 i2 i3 : ℤ) : ℝ) = 0 := by
      rw [← d]; simp only [dtZ, dtN, P0, P1, pt]; push_cast; ring
    exact_mod_cast e

/-! ## Equal radii from parallelograms -/

lemma par_real {u v w z : Fin 37} (h1 : (pt u).1 + (pt v).1 = (pt w).1 + (pt z).1)
    (h2 : (pt u).2 + (pt v).2 = (pt w).2 + (pt z).2) : P u + P v = P w + P z := by
  ext k
  fin_cases k
  · show P u 0 + P v 0 = P w 0 + P z 0
    simp only [P0]; exact_mod_cast h1
  · show P u 1 + P v 1 = P w 1 + P z 1
    simp only [P1]; exact_mod_cast h2

open scoped Classical in
lemma witness {Y : Finset ℝ²} {u v w z : Fin 37} (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (h1 : (pt u).1 + (pt v).1 = (pt w).1 + (pt z).1)
    (h2 : (pt u).2 + (pt v).2 = (pt w).2 + (pt z).2)
    (hu : P u ∈ Y) (hv : P v ∈ Y) (hw : P w ∈ Y) (hz : P z ∈ Y) :
    ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
        T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
          Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r := by
  have iuv : P u ≠ P v := P_inj.ne huv
  have iuw : P u ≠ P w := P_inj.ne huw
  have iuz : P u ≠ P z := P_inj.ne huz
  have ivw : P v ≠ P w := P_inj.ne hvw
  have ivz : P v ≠ P z := P_inj.ne hvz
  have iwz : P w ≠ P z := P_inj.ne hwz
  obtain ⟨r, hr1, hr2⟩ := par_same_radius (par_real h1 h2) (noncol huw hwz huz)
  refine ⟨{P u, P w, P z}, ?_, {P v, P w, P z}, ?_, ?_, ?_, r, hr1, hr2⟩
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [iuw, iuz]),
        Finset.card_insert_of_notMem (by simp [iwz]), Finset.card_singleton]
  · rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [ivw, ivz]),
        Finset.card_insert_of_notMem (by simp [iwz]), Finset.card_singleton]
  · intro h
    have : P u ∈ ({P v, P w, P z} : Finset ℝ²) := h ▸ (by simp)
    simp [iuv, iuw, iuz] at this
  · have : ({P u, P w, P z} : Finset ℝ²) ∩ {P v, P w, P z} = {P w, P z} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h | h, h' | h' | h'⟩ <;> subst h <;> simp_all
      · rintro (h | h) <;> simp [h]
    rw [this, Finset.card_insert_of_notMem (by simp [iwz]), Finset.card_singleton]

/-! ## Counting -/

def qs (q : Fin 37 × Fin 37 × Fin 37 × Fin 37) : Finset (Fin 37) :=
  {q.1, q.2.1, q.2.2.1, q.2.2.2}

lemma par_perm {a b c d w x y z : Fin 37} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a = w ∨ a = x ∨ a = y ∨ a = z) (hb : b = w ∨ b = x ∨ b = y ∨ b = z)
    (hc : c = w ∨ c = x ∨ c = y ∨ c = z) (hd : d = w ∨ d = x ∨ d = y ∨ d = z)
    (h : ParP a b c d) : ParP w x y z := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had |
      exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd |
      (unfold ParP at h ⊢; omega)

lemma min4 {a b c d x : Fin 37} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) : a ≤ x := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact h1.le
  · exact (h1.trans h2).le
  · exact (h1.trans (h2.trans h3)).le

lemma max4 {a b c d x : Fin 37} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) : x ≤ d := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact (h1.trans (h2.trans h3)).le
  · exact (h2.trans h3).le
  · exact h3.le
  · exact le_rfl

lemma sorted4_eq {a b c d a' b' c' d' : Fin 37} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h1' : a' < b') (h2' : b' < c') (h3' : c' < d')
    (ha : a = a' ∨ a = b' ∨ a = c' ∨ a = d') (hb : b = a' ∨ b = b' ∨ b = c' ∨ b = d')
    (hc : c = a' ∨ c = b' ∨ c = c' ∨ c = d') (hd : d = a' ∨ d = b' ∨ d = c' ∨ d = d')
    (ha' : a' = a ∨ a' = b ∨ a' = c ∨ a' = d) (hb' : b' = a ∨ b' = b ∨ b' = c ∨ b' = d)
    (hc' : c' = a ∨ c' = b ∨ c' = c ∨ c' = d) (hd' : d' = a ∨ d' = b ∨ d' = c ∨ d' = d) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e1 : a = a' := le_antisymm (min4 h1 h2 h3 ha') (min4 h1' h2' h3' ha)
  have e4 : d = d' := le_antisymm (max4 h1' h2' h3' hd) (max4 h1 h2 h3 hd')
  subst e1 e4
  have lb : a < b := h1; have lb' : a < b' := h1'
  have ub : b < d := h2.trans h3; have ub' : b' < d := h2'.trans h3'
  have lc : a < c := h1.trans h2; have lc' : a < c' := h1'.trans h2'
  have hb2 : b = b' ∨ b = c' := by
    rcases hb with h | h | h | h
    · exact absurd h lb.ne'
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h ub.ne
  have hc2 : c = b' ∨ c = c' := by
    rcases hc with h | h | h | h
    · exact absurd h lc.ne'
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h h3.ne
  have hb'2 : b' = b ∨ b' = c := by
    rcases hb' with h | h | h | h
    · exact absurd h lb'.ne'
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h ub'.ne
  clear ha hb hc hd ha' hb' hc' hd'
  rcases hb2 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hb'2 with h | h <;>
    first
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact absurd h2 (lt_irrefl _)
    | exact absurd h2' (lt_irrefl _)
    | exact absurd (h2.trans h2') (lt_irrefl _)
    | (subst h; exact absurd (h2.trans h2') (lt_irrefl _))
    | (subst h; exact absurd h2 (lt_irrefl _))
    | (subst h; exact ⟨rfl, rfl, rfl, rfl⟩)


lemma sel1 {x e a b c d : Fin 37} (h : x ≠ a) (hx : x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :
    x = e ∨ x = b ∨ x = c ∨ x = d := by
  rcases hx with h' | h' | h' | h' | h'
  · exact Or.inl h'
  · exact absurd h' h
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr h'))

lemma sel2 {x e a b c d : Fin 37} (h : x ≠ b) (hx : x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :
    x = a ∨ x = e ∨ x = c ∨ x = d := by
  rcases hx with h' | h' | h' | h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inl h'
  · exact absurd h' h
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inr (Or.inr (Or.inr h'))

lemma sel3 {x e a b c d : Fin 37} (h : x ≠ c) (hx : x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :
    x = a ∨ x = b ∨ x = e ∨ x = d := by
  rcases hx with h' | h' | h' | h' | h'
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact absurd h' h
  · exact Or.inr (Or.inr (Or.inr h'))

lemma sel4 {x e a b c d : Fin 37} (h : x ≠ d) (hx : x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :
    x = a ∨ x = b ∨ x = c ∨ x = e := by
  rcases hx with h' | h' | h' | h' | h'
  · exact Or.inr (Or.inr (Or.inr h'))
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h'))
  · exact absurd h' h

lemma drop_e {x e a b c d : Fin 37} (h : x ≠ e) (hx : x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  rcases hx with h' | h'
  · exact absurd h' h
  · exact h'


def QProp (q : Quad) : Prop :=
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ ParP q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
    ∀ x, x ≠ q.1 → x ≠ q.2.1 → x ≠ q.2.2.1 → x ≠ q.2.2.2 →
      ¬ ParP x q.2.1 q.2.2.1 q.2.2.2 ∧ ¬ ParP q.1 x q.2.2.1 q.2.2.2 ∧
      ¬ ParP q.1 q.2.1 x q.2.2.2 ∧ ¬ ParP q.1 q.2.1 q.2.2.1 x

lemma key_inj {a b c d e a' b' c' d' e' : Fin 37}
    (hq : QProp (a, b, c, d)) (hq' : QProp (a', b', c', d'))
    (he : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d) (he' : e' ≠ a' ∧ e' ≠ b' ∧ e' ≠ c' ∧ e' ≠ d')
    (mem : ∀ x, (x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) ↔
        (x = e' ∨ x = a' ∨ x = b' ∨ x = c' ∨ x = d')) :
    (a, b, c, d) = (a', b', c', d') ∧ e = e' := by
  obtain ⟨h1, h2, h3, hpar, hchk⟩ := hq
  obtain ⟨h1', h2', h3', hpar', -⟩ := hq'
  simp only at h1 h2 h3 hpar hchk h1' h2' h3' hpar'
  have ma : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x = e' ∨ x = a' ∨ x = b' ∨ x = c' ∨ x = d') :=
    fun x hx => (mem x).1 (Or.inr hx)
  have ma' : ∀ x, (x = a' ∨ x = b' ∨ x = c' ∨ x = d') → (x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) :=
    fun x hx => (mem x).2 (Or.inr hx)
  by_cases hee : e = e'
  · subst hee
    obtain ⟨k1, k2, k3, k4⟩ := sorted4_eq h1 h2 h3 h1' h2' h3'
      (drop_e he.1.symm (ma a (by simp))) (drop_e he.2.1.symm (ma b (by simp)))
      (drop_e he.2.2.1.symm (ma c (by simp))) (drop_e he.2.2.2.symm (ma d (by simp)))
      (drop_e he'.1.symm (ma' a' (by simp))) (drop_e he'.2.1.symm (ma' b' (by simp)))
      (drop_e he'.2.2.1.symm (ma' c' (by simp))) (drop_e he'.2.2.2.symm (ma' d' (by simp)))
    subst k1 k2 k3 k4
    exact ⟨rfl, rfl⟩
  · exfalso
    have he'q : e' = a ∨ e' = b ∨ e' = c ∨ e' = d := drop_e (Ne.symm hee) ((mem e').2 (Or.inl rfl))
    have dab := h1'.ne; have dbc := h2'.ne; have dcd := h3'.ne
    have dac : a' ≠ c' := (h1'.trans h2').ne; have dbd : b' ≠ d' := (h2'.trans h3').ne
    have dad : a' ≠ d' := (h1'.trans (h2'.trans h3')).ne
    have na' := ma' a' (by simp); have nb' := ma' b' (by simp)
    have nc' := ma' c' (by simp); have nd' := ma' d' (by simp)
    obtain ⟨c1, c2, c3, c4⟩ := hchk e he.1 he.2.1 he.2.2.1 he.2.2.2
    rcases he'q with rfl | rfl | rfl | rfl
    · exact c1 (par_perm dab dac dad dbc dbd dcd (sel1 he'.1.symm na') (sel1 he'.2.1.symm nb')
        (sel1 he'.2.2.1.symm nc') (sel1 he'.2.2.2.symm nd') hpar')
    · exact c2 (par_perm dab dac dad dbc dbd dcd (sel2 he'.1.symm na') (sel2 he'.2.1.symm nb')
        (sel2 he'.2.2.1.symm nc') (sel2 he'.2.2.2.symm nd') hpar')
    · exact c3 (par_perm dab dac dad dbc dbd dcd (sel3 he'.1.symm na') (sel3 he'.2.1.symm nb')
        (sel3 he'.2.2.1.symm nc') (sel3 he'.2.2.2.symm nd') hpar')
    · exact c4 (par_perm dab dac dad dbc dbd dcd (sel4 he'.1.symm na') (sel4 he'.2.1.symm nb')
        (sel4 he'.2.2.1.symm nc') (sel4 he'.2.2.2.symm nd') hpar')

lemma qs_card {a b c d : Fin 37} (h1 : a < b) (h2 : b < c) (h3 : c < d) : (qs (a, b, c, d)).card = 4 := by
  have dab := h1.ne; have dbc := h2.ne; have dcd := h3.ne
  have dac : a ≠ c := (h1.trans h2).ne; have dbd : b ≠ d := (h2.trans h3).ne
  have dad : a ≠ d := (h1.trans (h2.trans h3)).ne
  rw [qs, Finset.card_insert_of_notMem (by simp [dab, dac, dad]),
    Finset.card_insert_of_notMem (by simp [dbc, dbd]),
    Finset.card_insert_of_notMem (by simp [dcd]), Finset.card_singleton]

def SL (L : List Quad) : Finset (Σ _ : Quad, Fin 37) :=
  L.toFinset.sigma (fun q => Finset.univ \ qs q)

lemma card_SL (L : List Quad) (hn : L.Nodup) (hL : ∀ q ∈ L, QProp q) :
    (SL L).card = L.length * 33 := by
  unfold SL
  rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ => 33)]
  · rw [Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hn]
  · intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨h1, h2, h3, -⟩ := hL q hq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      show q = (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl, qs_card h1 h2 h3]

open scoped Classical in
noncomputable def F (p : Σ _ : Quad, Fin 37) : Finset ℝ² := (insert p.2 (qs p.1)).image P

lemma mem_SL {L : List Quad} {q : Quad} {e : Fin 37} (h : (⟨q, e⟩ : Σ _ : Quad, Fin 37) ∈ SL L) :
    q ∈ L ∧ e ≠ q.1 ∧ e ≠ q.2.1 ∧ e ≠ q.2.2.1 ∧ e ≠ q.2.2.2 := by
  simp only [SL, Finset.mem_sigma, List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ,
    true_and, qs, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact h

open scoped Classical in
lemma F_inj (L : List Quad) (hL : ∀ q ∈ L, QProp q) : Set.InjOn F (SL L) := by
  rintro ⟨⟨a, b, c, d⟩, e⟩ hp ⟨⟨a', b', c', d'⟩, e'⟩ hp' hf
  obtain ⟨hq, he⟩ := mem_SL (Finset.mem_coe.1 hp)
  obtain ⟨hq', he'⟩ := mem_SL (Finset.mem_coe.1 hp')
  have hset : insert e (qs (a, b, c, d)) = insert e' (qs (a', b', c', d')) :=
    Finset.image_injective P_inj hf
  have mem : ∀ x, (x = e ∨ x = a ∨ x = b ∨ x = c ∨ x = d) ↔
      (x = e' ∨ x = a' ∨ x = b' ∨ x = c' ∨ x = d') := by
    intro x
    have := congrArg (fun s => x ∈ s) hset
    simpa only [qs, Finset.mem_insert, Finset.mem_singleton, eq_iff_iff] using this
  obtain ⟨h1, h2⟩ := key_inj (hL _ hq) (hL _ hq') he he' mem
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  subst h2
  rfl

open scoped Classical in
lemma F_sub (L : List Quad) (hL : ∀ q ∈ L, QProp q) : (SL L).image F ⊆ (X.powersetCard 5).filter (fun Y =>
    ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
      T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
        Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r) := by
  intro Y hY
  rw [Finset.mem_image] at hY
  obtain ⟨⟨⟨a, b, c, d⟩, e⟩, hp, rfl⟩ := hY
  obtain ⟨hq, he⟩ := mem_SL hp
  obtain ⟨h1, h2, h3, hpar, -⟩ := hL _ hq
  simp only at h1 h2 h3 hpar he
  have dab := h1.ne; have dbc := h2.ne; have dcd := h3.ne
  have dac : a ≠ c := (h1.trans h2).ne; have dbd : b ≠ d := (h2.trans h3).ne
  have dad : a ≠ d := (h1.trans (h2.trans h3)).ne
  have hm : ∀ i, (i = a ∨ i = b ∨ i = c ∨ i = d) → P i ∈ F ⟨(a, b, c, d), e⟩ := by
    intro i hi
    simp only [F, qs, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨i, Or.inr hi, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    simp only [F, Finset.mem_image] at hy
    obtain ⟨i, -, rfl⟩ := hy
    exact Finset.mem_image_of_mem P (Finset.mem_univ i)
  · simp only [F]
    rw [Finset.card_image_of_injective _ P_inj,
      Finset.card_insert_of_notMem (by
        simp only [qs, Finset.mem_insert, Finset.mem_singleton, not_or]; exact he),
      qs_card h1 h2 h3]
  · rcases hpar with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact witness dab dac dad dbc dbd dcd p1 p2 (hm a (by simp)) (hm b (by simp))
        (hm c (by simp)) (hm d (by simp))
    · exact witness dac dab dad dbc.symm dcd dbd p1 p2 (hm a (by simp)) (hm c (by simp))
        (hm b (by simp)) (hm d (by simp))
    · exact witness dad dab dac dbd.symm dcd.symm dbc p1 p2 (hm a (by simp)) (hm d (by simp))
        (hm b (by simp)) (hm c (by simp))

open scoped Classical in
lemma big_count (L : List Quad) (hn : L.Nodup) (hL : ∀ q ∈ L, QProp q) :
    L.length * 33 ≤ ((X.powersetCard 5).filter (fun Y =>
    ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
      T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
        Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)).card := by
  have h := Finset.card_le_card (F_sub L hL)
  rwa [Finset.card_image_of_injOn (F_inj L hL), card_SL L hn hL] at h

end W827


set_option maxRecDepth 100000 in
open W827 in
theorem OMA.disproof : ¬ (OMA.R_Erdos827_erdos_827_variants_n_five_le_R3.H2) := by
  intro hH
  have hb := hH X X_card X_gp
  have hc := big_count Q h_nodup (fun q hq => Q_prop hq)
  have hl := h_len
  omega
