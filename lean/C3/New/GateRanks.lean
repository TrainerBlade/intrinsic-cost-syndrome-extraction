import C3.New.RankBounds

/-!
# Exact operator Schmidt ranks of the operations named in Remark 14

The register is a set `S` of two sites `u ≠ v`, and `A` is a subset that separates them, so both
orders of the two sides are covered.  All statements are about `opRank`, the smallest number of
products.

* CNOT (either direction) and CZ have rank two (`opRank_cnotOn`, `opRank_czOn`).
* The projector `(I + σ P(w))/2` has rank two when the Pauli operator acts on both sites and
  `σ ≠ 0` (`opRank_pauliProj`).
* SWAP has the decomposition `(II + XX + YY + ZZ)/2` into orthogonal terms and rank four
  (`swapOn_eq`, `swap_terms_orthogonal`, `opRank_swapOn`).
* A Bell projector `|b⟩⟨b|` has rank four (`opRank_bellProj`).

`RankLE 2` holds for the three named classes (`RankLE.of_isRankTwo`).  It is strictly larger:
`fusedOp`, a CNOT followed by a readout of the control bit, belongs to `RankLE 2` and to no named
class (`fusedOp_rankLE`, `fusedOp_not_isRankTwo`).
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR t35_tens t35_rV)

namespace C3

section Lower

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A nonzero minor of the reshuffled matrix bounds the operator Schmidt rank from below. -/
lemma le_opRank_of_minor (A : Finset X) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) {m : ℕ}
    (r : Fin m → (↥A → Fin 2) × (↥A → Fin 2))
    (c : Fin m → ({x : X // x ∉ A} → Fin 2) × ({x : X // x ∉ A} → Fin 2))
    (h : ((cutMatrix A (vecOp M)).submatrix r c).det ≠ 0) : m ≤ opRank A M := by
  have h1 : ((cutMatrix A (vecOp M)).submatrix r c).rank = m := by
    have := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rwa [Fintype.card_fin] at this
  calc m = ((cutMatrix A (vecOp M)).submatrix r c).rank := h1.symm
    _ ≤ (cutMatrix A (vecOp M)).rank := Matrix.rank_submatrix_le _ r c

/-- The operator `∑_k P_k ⊗ Q_k` with `P_k` on `u` and `Q_k` on `v`. -/
def pairOp (u v : X) {m : ℕ} (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  fun x y => ∑ k, P k (x u) (y u) * Q k (x v) (y v)

omit [Fintype X] [DecidableEq X] in
lemma pairOp_comm (u v : X) {m : ℕ} (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    pairOp u v P Q = pairOp v u Q P := by
  ext x y
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma pairOp_le {A : Finset X} {u v : X} (hu : u ∈ A) (hv : v ∉ A) {m : ℕ}
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) : opRank A (pairOp u v P Q) ≤ m := by
  refine (opRank_le_iff _ _ _).mpr ⟨fun k a b => P k (a ⟨u, hu⟩) (b ⟨u, hu⟩),
    fun k c d => Q k (c ⟨v, hv⟩) (d ⟨v, hv⟩), ?_⟩
  ext x y
  rw [Matrix.sum_apply]
  rfl

/-- The matrix of the entries of the operators `P_k` at the positions `r i`. -/
def minorOf {m : ℕ} (P : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (r : Fin m → Fin 2 × Fin 2) :
    Matrix (Fin m) (Fin m) ℂ := fun i k => P k (r i).1 (r i).2

omit [Fintype X] [DecidableEq X] in
lemma glueCfg_const {A : Finset X} {u v : X} (hu : u ∈ A) (hv : v ∉ A) (a b : Fin 2) :
    glueCfg A (fun _ => a) (fun _ => b) u = a ∧ glueCfg A (fun _ => a) (fun _ => b) v = b := by
  simp [glueCfg, hu, hv]

lemma le_pairOp {A : Finset X} {u v : X} (hu : u ∈ A) (hv : v ∉ A) {m : ℕ}
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin m → Fin 2 × Fin 2)
    (hP : (minorOf P r).det ≠ 0) (hQ : (minorOf Q c).det ≠ 0) :
    m ≤ opRank A (pairOp u v P Q) := by
  refine le_opRank_of_minor A _ (fun i => (fun _ => (r i).1, fun _ => (r i).2))
    (fun j => (fun _ => (c j).1, fun _ => (c j).2)) ?_
  have h : (cutMatrix A (vecOp (pairOp u v P Q))).submatrix
      (fun i => ((fun _ => (r i).1, fun _ => (r i).2) : (↥A → Fin 2) × (↥A → Fin 2)))
      (fun j => ((fun _ => (c j).1, fun _ => (c j).2) :
        ({x : X // x ∉ A} → Fin 2) × ({x : X // x ∉ A} → Fin 2))) =
      minorOf P r * (minorOf Q c)ᵀ := by
    ext i j
    simp only [Matrix.submatrix_apply, cutMatrix, vecOp, pairOp, (glueCfg_const hu hv _ _).1,
      (glueCfg_const hu hv _ _).2, Matrix.mul_apply, minorOf, Matrix.transpose_apply]
  rw [h, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hP hQ

/-- A proper nonempty subset of a register with the two sites `u, v` separates them. -/
lemma separates {A : Finset X} {u v : X} (hX : ∀ w, w = u ∨ w = v) (h0 : A ≠ ∅)
    (h1 : A ≠ Finset.univ) : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.mpr h)
  rcases hX a with rfl | rfl <;> rcases hX b with rfl | rfl
  · exact absurd ha hb
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd ha hb

/-- Two-term, three-term, … decompositions whose factors are linearly independent on both sites
are minimal, for both orders of the two sides. -/
theorem opRank_pairOp {A : Finset X} {u v : X} (hX : ∀ w, w = u ∨ w = v) (h0 : A ≠ ∅)
    (h1 : A ≠ Finset.univ) {m : ℕ} (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (r c : Fin m → Fin 2 × Fin 2) (hP : (minorOf P r).det ≠ 0) (hQ : (minorOf Q c).det ≠ 0) :
    opRank A (pairOp u v P Q) = m := by
  rcases separates hX h0 h1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact le_antisymm (pairOp_le hu hv P Q) (le_pairOp hu hv P Q r c hP hQ)
  · rw [pairOp_comm]
    exact le_antisymm (pairOp_le hv hu Q P) (le_pairOp hv hu Q P c r hQ hP)

lemma opRank_pairOp_le {A : Finset X} {u v : X} (hX : ∀ w, w = u ∨ w = v) {m : ℕ} (hm : 0 < m)
    (P Q : Fin m → Matrix (Fin 2) (Fin 2) ℂ) : opRank A (pairOp u v P Q) ≤ m := by
  by_cases h0 : A = ∅
  · rw [h0]; exact (opRank_empty_le _).trans hm
  by_cases h1 : A = Finset.univ
  · rw [h1]; exact (opRank_univ_le _).trans hm
  rcases separates hX h0 h1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact pairOp_le hu hv P Q
  · rw [pairOp_comm]
    exact pairOp_le hv hu Q P

end Lower

/-! ### The named operations -/

section Gates

variable {W : Type} [DecidableEq W] {S : Finset W}

lemma pair_cover (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) (w : ↥S) : w = u ∨ w = v := by
  have h : (Finset.univ : Finset ↥S) = {u, v} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair huv, Fintype.card_coe, hS]
  have := Finset.mem_univ w
  rw [h] at this
  simpa using this

/-- `CNOT = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ X`, control first (Eq. (cnot-schmidt-decomposition)). -/
theorem cnotOn_eq (hS : S.card = 2) {c t : ↥S} (hct : c ≠ t) :
    QOp.cnotOn c t = pairOp c t (fun k : Fin 2 => Matrix.single k k 1)
      ![1, pauli1 1 0] := by
  ext x y
  have h : (∀ w, w ≠ t → x w = y w) ↔ x c = y c :=
    ⟨fun h => h c hct, fun h w hw => (pair_cover hS hct w).elim (fun e => e ▸ h)
      (fun e => absurd e hw)⟩
  simp only [QOp.cnotOn, pairOp, h, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauli1, Matrix.single_apply, Matrix.one_apply]
  generalize x c = a1
  generalize y c = a2
  generalize x t = b1
  generalize y t = b2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [CheckP10.l33_hv1]

/-- `CZ = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ Z`. -/
theorem czOn_eq (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) :
    QOp.czOn u v = pairOp u v (fun k : Fin 2 => Matrix.single k k 1) ![1, pauli1 0 1] := by
  ext x y
  have h : x = y ↔ x u = y u ∧ x v = y v :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun w =>
      (pair_cover hS huv w).elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)⟩
  simp only [QOp.czOn, pairOp, h, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauli1, Matrix.single_apply, Matrix.one_apply]
  generalize x u = a1
  generalize y u = a2
  generalize x v = b1
  generalize y v = b2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp

/-- The projector `(I + σ P(w))/2` as a sum of two products. -/
theorem pauliProj_eq (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) (w : BinVec ↥S) (σ : ℂ) :
    ((1 / 2 : ℂ) • (1 + σ • pauliOp w) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) =
      pairOp u v ![(1 / 2 : ℂ) • 1, (σ / 2) • pauli1 (w (u, 0)) (w (u, 1))]
        ![1, pauli1 (w (v, 0)) (w (v, 1))] := by
  ext x y
  have h : x = y ↔ x u = y u ∧ x v = y v :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun w =>
      (pair_cover hS huv w).elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)⟩
  have huniv : (Finset.univ : Finset ↥S) = {u, v} := by
    ext w
    simpa using pair_cover hS huv w
  simp only [pairOp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliOp, huniv, Finset.prod_pair huv,
    Matrix.one_apply, h]
  by_cases h1 : x u = y u <;> by_cases h2 : x v = y v <;> simp [h1, h2] <;> ring

lemma pauli1_minor {x z : ZMod 2} (h : ¬ (x = 0 ∧ z = 0)) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ r : Fin 2 → Fin 2 × Fin 2, (minorOf ![α • 1, β • pauli1 x z] r).det ≠ 0 := by
  rcases CheckP10.l33_zmod2_cases x with rfl | rfl <;>
    rcases CheckP10.l33_zmod2_cases z with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ h
  · refine ⟨![(0, 0), (1, 1)], ?_⟩
    rw [Matrix.det_fin_two]
    simp only [minorOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, pauli1,
      Matrix.one_apply, CheckP10.l33_hv0]
    norm_num
    intro h
    have : (2 : ℂ) * (α * β) = 0 := by linear_combination -h
    simp [hα, hβ] at this
  · refine ⟨![(0, 0), (0, 1)], ?_⟩
    rw [Matrix.det_fin_two]
    simp [minorOf, pauli1, CheckP10.l33_hv1, hα, hβ]
  · refine ⟨![(0, 0), (0, 1)], ?_⟩
    rw [Matrix.det_fin_two]
    simp [minorOf, pauli1, CheckP10.l33_hv1, hα, hβ]

/-- A CNOT gate has operator Schmidt rank two across the cut between its sites. -/
theorem opRank_cnotOn (hS : S.card = 2) {c t : ↥S} (hct : c ≠ t) {A : Finset ↥S} (h0 : A ≠ ∅)
    (h1 : A ≠ Finset.univ) : opRank A (QOp.cnotOn c t) = 2 := by
  rw [cnotOn_eq hS hct]
  refine opRank_pairOp (pair_cover hS hct) h0 h1 _ _ ![(0, 0), (1, 1)] ![(0, 0), (0, 1)] ?_ ?_
  · rw [Matrix.det_fin_two]; simp [minorOf]
  · rw [Matrix.det_fin_two]; simp [minorOf, pauli1, CheckP10.l33_hv1]

/-- A CZ gate has operator Schmidt rank two across the cut between its sites. -/
theorem opRank_czOn (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) {A : Finset ↥S} (h0 : A ≠ ∅)
    (h1 : A ≠ Finset.univ) : opRank A (QOp.czOn u v) = 2 := by
  rw [czOn_eq hS huv]
  refine opRank_pairOp (pair_cover hS huv) h0 h1 _ _ ![(0, 0), (1, 1)] ![(0, 0), (1, 1)] ?_ ?_
  · rw [Matrix.det_fin_two]; simp [minorOf]
  · rw [Matrix.det_fin_two]
    simp only [minorOf, Matrix.cons_val_zero, Matrix.cons_val_one, pauli1, Matrix.one_apply,
      CheckP10.l33_hv0]
    norm_num

/-- The projectors `(I + σ P ⊗ P')/2` of a measurement of one two-qubit Pauli operator have
operator Schmidt rank two when `P` and `P'` are not the identity. -/
theorem opRank_pauliProj (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) (w : BinVec ↥S) {σ : ℂ}
    (hσ : σ ≠ 0) (hu : ¬ (w (u, 0) = 0 ∧ w (u, 1) = 0)) (hv : ¬ (w (v, 0) = 0 ∧ w (v, 1) = 0))
    {A : Finset ↥S} (h0 : A ≠ ∅) (h1 : A ≠ Finset.univ) :
    opRank A ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) = 2 := by
  rw [pauliProj_eq hS huv]
  obtain ⟨r, hr⟩ := pauli1_minor hu (α := 1 / 2) (β := σ / 2) (by norm_num) (by simpa using hσ)
  obtain ⟨c, hc⟩ := pauli1_minor hv (α := 1) (β := 1) one_ne_zero one_ne_zero
  rw [one_smul, one_smul] at hc
  exact opRank_pairOp (pair_cover hS huv) h0 h1 _ _ r c hr hc

/-- The SWAP gate on two sites. -/
def swapOn (u v : ↥S) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
  fun x y => if x u = y v ∧ x v = y u then 1 else 0

/-- The binary vector of `P ⊗ P` with `P = X^a Z^b` up to phase. -/
def bothPauli (a b : ZMod 2) : BinVec ↥S := fun p => if p.2 = 0 then a else b

/-- `SWAP = (I⊗I + X⊗X + Y⊗Y + Z⊗Z)/2`. -/
theorem swapOn_eq (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) :
    swapOn u v = (1 / 2 : ℂ) • (1 + pauliOp (bothPauli 1 0) + pauliOp (bothPauli 1 1) +
      pauliOp (bothPauli 0 1)) := by
  ext x y
  have h : x = y ↔ x u = y u ∧ x v = y v :=
    ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => funext fun w =>
      (pair_cover hS huv w).elim (fun e => e ▸ h.1) (fun e => e ▸ h.2)⟩
  have huniv : (Finset.univ : Finset ↥S) = {u, v} := by
    ext w
    simpa using pair_cover hS huv w
  simp only [swapOn, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, pauliOp, huniv,
    Finset.prod_pair huv, Matrix.one_apply, h, bothPauli, pauli1]
  generalize x u = a1
  generalize y u = a2
  generalize x v = b1
  generalize y v = b2
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [CheckP10.l33_hv1] <;> norm_num

/-- The four products in the decomposition of SWAP are orthogonal in the Hilbert–Schmidt inner
product. -/
theorem swap_terms_orthogonal (hS : S.card = 2) (a b a' b' : ZMod 2) (h : (a, b) ≠ (a', b')) :
    Matrix.trace ((pauliOp (bothPauli a b : BinVec ↥S))ᴴ * pauliOp (bothPauli a' b')) = 0 := by
  classical
  rw [CheckP10.l33_pauliOp_herm, CheckP10.l33_pauliOp_eq, CheckP10.l33_pauliOp_eq,
    Matrix.smul_mul, Matrix.mul_smul, CheckP10.l33_XZ_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, CheckP10.l33_XZ_trace, if_neg, smul_zero, smul_zero, smul_zero]
  intro h0
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hS]; norm_num : 0 < S.card)
  have h1 := congrFun h0 (⟨u, hu⟩, 0)
  have h2 := congrFun h0 (⟨u, hu⟩, 1)
  simp only [bothPauli, Pi.add_apply, Pi.zero_apply, if_true, one_ne_zero, if_false] at h1 h2
  have key : ∀ p q : ZMod 2, p + q = 0 → p = q := by decide
  exact h (Prod.ext (key _ _ h1) (key _ _ h2))

/-- The SWAP gate has operator Schmidt rank four across the cut between its sites. -/
theorem opRank_swapOn (hS : S.card = 2) {u v : ↥S} (huv : u ≠ v) {A : Finset ↥S} (h0 : A ≠ ∅)
    (h1 : A ≠ Finset.univ) : opRank A (swapOn u v) = 4 := by
  refine le_antisymm (opRank_two_sites_le hS A _) ?_
  have key : ∀ {u v : ↥S}, u ∈ A → v ∉ A → 4 ≤ opRank A (swapOn u v) := by
    intro u v hu hv
    let f : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let e : Fin 4 ≃ Fin 2 × Fin 2 := f.symm
    refine le_opRank_of_minor A _ (fun i => (fun _ => (e i).1, fun _ => (e i).2))
      (fun j => (fun _ => (e j).2, fun _ => (e j).1)) ?_
    have h : (cutMatrix A (vecOp (swapOn u v))).submatrix
        (fun i => ((fun _ => (e i).1, fun _ => (e i).2) : (↥A → Fin 2) × (↥A → Fin 2)))
        (fun j => ((fun _ => (e j).2, fun _ => (e j).1) :
          ({x : ↥S // x ∉ A} → Fin 2) × ({x : ↥S // x ∉ A} → Fin 2))) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, cutMatrix, vecOp, swapOn, (glueCfg_const hu hv _ _).1,
        (glueCfg_const hu hv _ _).2, Matrix.one_apply]
      have : ((e i).1 = (e j).1 ∧ (e j).2 = (e i).2) ↔ i = j :=
        ⟨fun h => e.injective (Prod.ext h.1 h.2.symm), fun h => h ▸ ⟨rfl, rfl⟩⟩
      simp only [this]
    rw [h, Matrix.det_one]
    exact one_ne_zero
  rcases separates (pair_cover hS huv) h0 h1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact key hu hv
  · have : swapOn u v = swapOn v u := by
      ext x y
      simp only [swapOn, and_comm]
    rw [this]
    exact key hv hu

/-- The projectors of a measurement in the Bell basis, which measures `XX` and `ZZ` together, have
operator Schmidt rank four. -/
theorem opRank_bellProj (s : Fin bellPairCode.r → ZMod 2) :
    opRank {0} (bellPairCode.proj s) = 4 := by
  have h := CheckP10.t35_rank_proj bellPairCode CheckP6.r36_bell_comm CheckP6.r36_bell_indep s {0}
  rw [Finset.coe_singleton, CheckP6.r36_bell_chi] at h
  exact h

end Gates

/-! ### The class of operator Schmidt rank at most two -/

section Class

variable {X : Type} [DecidableEq X]

/-- The three named kinds of operations belong to the class: for each of their Kraus operators the
rank is at most two across every bipartition of the sites. -/
theorem opRank_le_two_of_isRankTwo {p : QOp X} (h : p.IsRankTwo) (o : Fin p.nOut) (a : Fin p.nKr)
    (A : Finset ↥p.sites) : opRank A (p.kraus o a) ≤ 2 := by
  have key : ∀ (z : ℂ) {M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ},
      opRank A M ≤ 2 → opRank A (z • M) ≤ 2 := by
    intro z M hM
    exact (opRank_le_iff _ _ _).mpr (CheckP10.t35_SR_smul A z ((opRank_le_iff _ _ _).mp hM))
  rcases h with ⟨hS, c, t, hct, hK⟩ | ⟨hS, u, v, huv, hK⟩ | ⟨hS, w, b, hK⟩
  · obtain ⟨z, hz⟩ := hK o a
    rw [hz, cnotOn_eq hS hct]
    exact key z (opRank_pairOp_le (pair_cover hS hct) two_pos _ _)
  · obtain ⟨z, hz⟩ := hK o a
    rw [hz, czOn_eq hS huv]
    exact key z (opRank_pairOp_le (pair_cover hS huv) two_pos _ _)
  · obtain ⟨z, hz⟩ := hK o a
    obtain ⟨u, v, huv, -⟩ := Finset.card_eq_two.mp (by
      rw [Finset.card_univ, Fintype.card_coe]; exact hS : (Finset.univ : Finset ↥p.sites).card = 2)
    rw [hz, pauliProj_eq hS huv]
    exact key z (opRank_pairOp_le (pair_cover hS huv) two_pos _ _)

theorem RankLE.of_isRankTwo {p : QOp X} (h : p.IsRankTwo) : RankLE 2 p := fun o =>
  ⟨p.nKr, p.kraus o, SameMap.refl _, fun a A => opRank_le_two_of_isRankTwo h o a A⟩

/-- Every two-qubit operation has operator Schmidt rank at most four. -/
theorem RankLE.of_isTwoQubit {p : QOp X} (h : p.IsTwoQubit) : RankLE 4 p := fun o =>
  ⟨p.nKr, p.kraus o, SameMap.refl _, fun _ A => opRank_two_sites_le h A _⟩

end Class

/-! ### An operation outside the named list -/

section Fused

variable {X : Type} [DecidableEq X] {S : Finset X}

/-- The projector `|t⟩⟨t|` on the site `a`. -/
def readout (a : ↥S) (t : Fin 2) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
  Matrix.diagonal fun x => if x a = t then 1 else 0

lemma readout_tp (a : ↥S) : ∑ t, (readout a t)ᴴ * readout a t = 1 := by
  ext x y
  simp only [readout, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Fin.sum_univ_two, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases h : x = y
  · subst h
    generalize x a = b
    fin_cases b <;> simp
  · simp [h]

/-- The function on basis states of a CNOT gate. -/
def cnotFun (c t : ↥S) (y : ↥S → Fin 2) : ↥S → Fin 2 := Function.update y t (y t + y c)

lemma cnotOn_apply (c t : ↥S) (x y : ↥S → Fin 2) :
    QOp.cnotOn c t x y = if x = cnotFun c t y then 1 else 0 := by
  have h : (x = cnotFun c t y) ↔ ((∀ w, w ≠ t → x w = y w) ∧ x t = y t + y c) := by
    rw [cnotFun, Function.eq_update_iff, and_comm]
  simp only [QOp.cnotOn, h]

lemma cnotFun_invol {c t : ↥S} (hct : c ≠ t) : Function.Involutive (cnotFun c t) := by
  intro y
  have key : ∀ a b : Fin 2, a + b + b = a := by decide
  funext w
  by_cases hw : w = t
  · subst hw
    simp [cnotFun, Function.update_of_ne hct, key]
  · simp [cnotFun, Function.update_of_ne hw]

lemma cnotOn_unitary {c t : ↥S} (hct : c ≠ t) : (QOp.cnotOn c t)ᴴ * QOp.cnotOn c t = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotOn_apply, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [(cnotFun_invol hct).injective.eq_iff]

/-- `K_t = (|t⟩⟨t|_a ⊗ I) CNOT`, control `c` and target `a`. -/
noncomputable def fusedK (c a : ↥S) (t : Fin 2) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
  readout a t * QOp.cnotOn c a

lemma fusedK_tp {c a : ↥S} (hca : c ≠ a) : ∑ t, (fusedK c a t)ᴴ * fusedK c a t = 1 := by
  simp only [fusedK, Matrix.conjTranspose_mul]
  calc ∑ t, (QOp.cnotOn c a)ᴴ * (readout a t)ᴴ * (readout a t * QOp.cnotOn c a)
      = (QOp.cnotOn c a)ᴴ * (∑ t, (readout a t)ᴴ * readout a t) * QOp.cnotOn c a := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [readout_tp, Matrix.mul_one, cnotOn_unitary hca]

/-- A CNOT gate from `c` to `a` followed by the readout of `a` in the `Z` basis, as one operation
with two outcomes (`sections/depth_on_fixed_layouts.tex`, lines 330-337). -/
noncomputable def fusedOp (c a : ↥S) (hca : c ≠ a) : QOp X where
  sites := S
  nOut := 2
  nKr := 1
  kraus t _ := fusedK c a t
  tp := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact fusedK_tp hca

lemma fusedK_apply (c a : ↥S) (t : Fin 2) (x y : ↥S → Fin 2) :
    fusedK c a t x y = if x a = t ∧ x = cnotFun c a y then 1 else 0 := by
  rw [fusedK, readout, Matrix.diagonal_mul, cnotOn_apply]
  by_cases h1 : x a = t <;> by_cases h2 : x = cnotFun c a y <;> simp [h1, h2]

/-- `K_t = ∑_k |t⟩⟨t + k|_a ⊗ |k⟩⟨k|_c`. -/
theorem fusedK_eq (hS : S.card = 2) {c a : ↥S} (hca : c ≠ a) (t : Fin 2) :
    fusedK c a t =
      pairOp c a (fun j : Fin 2 => Matrix.single j j 1) (fun j => Matrix.single t (t + j) 1) := by
  ext x y
  rw [fusedK_apply]
  have h : x = cnotFun c a y ↔ x c = y c ∧ x a = y a + y c := by
    constructor
    · intro h
      rw [h]
      exact ⟨by simp [cnotFun, Function.update_of_ne hca], by simp [cnotFun]⟩
    · rintro ⟨h1, h2⟩
      funext w
      rcases pair_cover hS hca w with rfl | rfl
      · simp [cnotFun, Function.update_of_ne hca, h1]
      · simp [cnotFun, h2]
  simp only [h, pairOp, Fin.sum_univ_two, Matrix.single_apply]
  generalize x c = a1
  generalize y c = a2
  generalize x a = b1
  generalize y a = b2
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  fin_cases t <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp [h11]

/-- The fused operation is in the class of operator Schmidt rank at most two. -/
theorem fusedOp_rankLE (hS : S.card = 2) {c a : ↥S} (hca : c ≠ a) :
    RankLE 2 (fusedOp c a hca) := by
  have key : ∀ (o : Fin 2) (A : Finset ↥S), opRank A (fusedK c a o) ≤ 2 := fun o A => by
    rw [fusedK_eq hS hca o]
    exact opRank_pairOp_le (pair_cover hS hca) two_pos _ _
  exact fun o => ⟨1, fun _ => fusedK c a o, SameMap.refl _, fun _ A => key o A⟩

lemma fusedK_not_named {c a : ↥S} (hca : c ≠ a) :
    (∀ i j : ↥S, i ≠ j → ¬ ∃ z : ℂ, fusedK c a 0 = z • QOp.cnotOn i j) ∧
    (∀ i j : ↥S, ¬ ∃ z : ℂ, fusedK c a 0 = z • QOp.czOn i j) ∧
    (∀ (w : BinVec ↥S) (σ : ℂ), star σ = σ → ¬ ∃ z : ℂ,
      fusedK c a 0 = z • ((1 / 2 : ℂ) • (1 + σ • pauliOp w))) := by
  let cfg : Fin 2 → Fin 2 → (↥S → Fin 2) := fun i j w => if w = c then i else if w = a then j else 0
  have hc : ∀ i j, cfg i j c = i := fun i j => by simp [cfg]
  have ha : ∀ i j, cfg i j a = j := fun i j => by simp [cfg, hca.symm]
  have hf : ∀ i j, cnotFun c a (cfg i j) = cfg i (j + i) := by
    intro i j
    funext w
    by_cases h1 : w = a
    · subst h1; simp [cnotFun, hc, ha]
    · by_cases h2 : w = c
      · subst h2; simp [cnotFun, Function.update_of_ne h1, hc]
      · simp [cnotFun, cfg, h1, h2]
  -- entry `1` at `(c, a) = (1, 0), (1, 1)` and entry `0` at the transposed position
  have e1 : fusedK c a 0 (cfg 1 0) (cfg 1 1) = 1 := by
    rw [fusedK_apply, hf, ha]; simp
  have e2 : fusedK c a 0 (cfg 1 1) (cfg 1 0) = 0 := by
    rw [fusedK_apply, ha]; simp
  have hne : cfg 1 0 ≠ cfg 1 1 := fun h => by
    have := congrFun h a
    rw [ha, ha] at this
    exact absurd this (by decide)
  refine ⟨fun i j hij ⟨z, hz⟩ => ?_, fun i j ⟨z, hz⟩ => ?_, fun w σ hσ ⟨z, hz⟩ => ?_⟩
  · rw [hz, Matrix.smul_apply, smul_eq_mul] at e1 e2
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    have h3 : QOp.cnotOn i j (cfg 1 1) (cfg 1 0) = 0 := (mul_eq_zero.mp e2).resolve_left hz0
    have h4 : QOp.cnotOn i j (cfg 1 0) (cfg 1 1) ≠ 0 := fun h => by
      rw [h, mul_zero] at e1; exact zero_ne_one e1
    rw [cnotOn_apply] at h3 h4
    have h5 : cfg 1 0 = cnotFun i j (cfg 1 1) := by
      by_contra h
      rw [if_neg h] at h4
      exact h4 rfl
    have h6 : cfg 1 1 = cnotFun i j (cfg 1 0) := by rw [h5, cnotFun_invol hij]
    rw [if_pos h6] at h3
    exact one_ne_zero h3
  · rw [hz, Matrix.smul_apply, QOp.czOn, if_neg hne, smul_zero] at e1
    exact zero_ne_one e1
  · rw [hz, Matrix.smul_apply, smul_eq_mul] at e1 e2
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    have h3 := (mul_eq_zero.mp e2).resolve_left hz0
    have hP := congrFun (congrFun (CheckP10.l33_pauliOp_herm w) (cfg 1 1)) (cfg 1 0)
    rw [Matrix.conjTranspose_apply] at hP
    have h5 : star (((1 / 2 : ℂ) • (1 + σ • pauliOp w)) (cfg 1 0) (cfg 1 1)) =
        ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) (cfg 1 1) (cfg 1 0) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul', star_add, hσ, hP,
        Matrix.one_apply, if_neg hne, if_neg hne.symm, star_zero]
      congr 1
      simp
    rw [h3, star_eq_zero] at h5
    rw [h5, mul_zero] at e1
    exact zero_ne_one e1

/-- The fused operation is none of the named operations: it is not a CNOT gate, not a CZ gate and
not a projective measurement of a Pauli operator. -/
theorem fusedOp_not_isRankTwo {c a : ↥S} (hca : c ≠ a) : ¬ (fusedOp c a hca).IsRankTwo := by
  obtain ⟨h1, h2, h3⟩ := fusedK_not_named hca
  rintro (⟨-, i, j, hij, hK⟩ | ⟨-, i, j, -, hK⟩ | ⟨-, w, b, hK⟩)
  · exact h1 i j hij (hK (0 : Fin 2) (0 : Fin 1))
  · exact h2 i j (hK (0 : Fin 2) (0 : Fin 1))
  · let b' : Fin 2 → ZMod 2 := b
    exact h3 w (if b' 0 = 1 then (-1 : ℂ) else 1) (by split_ifs <;> simp)
      (hK (0 : Fin 2) (0 : Fin 1))

end Fused

end C3
