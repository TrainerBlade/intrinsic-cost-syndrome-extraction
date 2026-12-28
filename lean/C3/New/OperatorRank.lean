import C3.AdaptiveCut

/-!
# Operator Schmidt rank across a cut

Remark 14 and the paragraph before it (`sections/depth_on_fixed_layouts.tex`, lines 59-104), and
the last sentence of Lemma S1.

`opRank A M` is the operator Schmidt rank of `M` across `A | Aᶜ`, defined as the rank of the
reshuffled matrix.  `opRank_isLeast` proves that it is the smallest number of tensor products, with
one factor on each side, whose sum equals `M`.  No list of gates enters the definition.

The paper assumes that the Kraus operators on boundary edges *can be chosen* with operator Schmidt
rank at most two.  `KrausRankLE m p` therefore asks, for each observed outcome of `p`, for some
finite Kraus representation of the same completely positive map.  The circuit, its observed
outcomes and its schedule are not changed: the other representation is used only to decompose the
map of one fixed sequence of observed outcomes.
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR t35_tens t35_rV)

namespace C3

/-! ### The rank of the reshuffled matrix is the minimal number of products -/

section Rank

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The operator Schmidt rank of `M` across `A | Aᶜ`: the rank of the matrix of `M` reshuffled so
that rows carry the input and output indices of `A` and columns those of `Aᶜ`. -/
noncomputable def opRank (A : Finset X) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) : ℕ :=
  (cutMatrix A (vecOp M)).rank

lemma exists_sum_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ∃ (u : Fin A.rank → m → ℂ) (v : Fin A.rank → n → ℂ), A = ∑ k, vecMulVec (u k) (v k) := by
  classical
  let b := Module.finBasis ℂ (LinearMap.range A.mulVecLin)
  let c : n → LinearMap.range A.mulVecLin :=
    fun j => ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun k => (b k : m → ℂ), fun k j => b.repr (c j) k, ?_⟩
  ext i j
  have h : ∑ k, b.repr (c j) k * (b k : m → ℂ) i = A i j := by
    have h := congrArg (fun z : LinearMap.range A.mulVecLin => (z : m → ℂ) i) (b.sum_repr (c j))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    rw [h]
    simp [c]
  rw [Matrix.sum_apply, ← h]
  exact Finset.sum_congr rfl fun k _ => by simp only [vecMulVec_apply]; exact mul_comm _ _

omit [Fintype X] in
lemma glue_restrict (A : Finset X) (x : X → Fin 2) :
    glueCfg A (restrictCfg A x) (t35_rV A x) = x := (CheckP10.t35_split A).left_inv x

lemma cutMatrix_tens (A : Finset X) (P : Matrix (↥A → Fin 2) (↥A → Fin 2) ℂ)
    (Q : Matrix ({w : X // w ∉ A} → Fin 2) ({w : X // w ∉ A} → Fin 2) ℂ) :
    cutMatrix A (vecOp (t35_tens A P Q)) =
      vecMulVec (fun p => P p.1 p.2) (fun p => Q p.1 p.2) := by
  ext p q
  simp only [cutMatrix, vecOp, t35_tens, CheckP10.t35_restrict_glue, CheckP10.t35_rV_glue,
    vecMulVec_apply]

/-- `opRank A M ≤ m` exactly when `M` is a sum of `m` products across `A | Aᶜ`. -/
theorem opRank_le_iff (A : Finset X) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) (m : ℕ) :
    opRank A M ≤ m ↔ t35_SR A m M := by
  constructor
  · intro h
    refine CheckP10.t35_SR_mono A h ?_
    obtain ⟨u, v, huv⟩ := exists_sum_vecMulVec (cutMatrix A (vecOp M))
    refine ⟨fun k => fun a b => u k (a, b), fun k => fun c d => v k (c, d), ?_⟩
    ext x y
    have h1 := congrFun (congrFun huv (restrictCfg A x, restrictCfg A y)) (t35_rV A x, t35_rV A y)
    have h2 : cutMatrix A (vecOp M) (restrictCfg A x, restrictCfg A y) (t35_rV A x, t35_rV A y) =
        M x y := by
      simp only [cutMatrix, vecOp, glue_restrict]
    rw [← h2, h1, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [vecMulVec_apply, t35_tens]
  · rintro ⟨P, Q, rfl⟩
    unfold opRank
    rw [CheckP10.t35_cut_sum]
    have := CheckP10.t35_rank_sum_le Finset.univ
      (fun i => cutMatrix A (vecOp (t35_tens A (P i) (Q i))))
      (fun i => by rw [cutMatrix_tens]; exact Matrix.rank_vecMulVec_le _ _)
    rwa [Finset.card_univ, Fintype.card_fin] at this

/-- The operator Schmidt rank is the smallest number of tensor products, with one factor on each
side, whose sum equals the operator. -/
theorem opRank_isLeast (A : Finset X) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    IsLeast {m | t35_SR A m M} (opRank A M) :=
  ⟨(opRank_le_iff A M _).mp le_rfl, fun _ h => (opRank_le_iff A M _).mpr h⟩

lemma opRank_zero (A : Finset X) : opRank A (0 : Matrix (X → Fin 2) (X → Fin 2) ℂ) = 0 :=
  Nat.le_zero.mp ((opRank_le_iff A 0 0).mpr ⟨fun k => k.elim0, fun k => k.elim0, by simp⟩)

lemma opRank_pos (A : Finset X) {M : Matrix (X → Fin 2) (X → Fin 2) ℂ} (h : M ≠ 0) :
    0 < opRank A M := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨P, Q, hPQ⟩ := (opRank_le_iff A M 0).mp h0.le
  exact h (by rw [hPQ]; simp)

lemma opRank_smul (A : Finset X) {z : ℂ} (hz : z ≠ 0) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    opRank A (z • M) = opRank A M := by
  unfold opRank
  rw [CheckP10.t35_cut_smul, CheckP10.t35_rank_smul z hz]

/-- Both orders of the two sides give the same rank. -/
theorem opRank_compl (A : Finset X) (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    opRank Aᶜ M = opRank A M := by
  have key : ∀ (B : Finset X) (m : ℕ), t35_SR B m M → t35_SR Bᶜ m M := by
    rintro B m ⟨P, Q, rfl⟩
    have h1 : ∀ w : {w : X // w ∉ Bᶜ}, w.1 ∈ B := fun w => by simpa using w.2
    refine ⟨fun k => fun a b => Q k (fun w => a ⟨w.1, by simpa using w.2⟩)
        (fun w => b ⟨w.1, by simpa using w.2⟩),
      fun k => fun c d => P k (fun w => c ⟨w.1, by simp⟩) (fun w => d ⟨w.1, by simp⟩), ?_⟩
    ext x y
    rw [Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [t35_tens]
      rw [mul_comm]
      rfl
  refine le_antisymm ((opRank_le_iff _ _ _).mpr (key A _ ((opRank_le_iff _ _ _).mp le_rfl))) ?_
  have h := key Aᶜ _ ((opRank_le_iff Aᶜ M _).mp le_rfl)
  rw [compl_compl] at h
  exact (opRank_le_iff _ _ _).mpr h

/-- The sites of `S` that lie in the region `L`, as a subset of the register `S`. -/
def side (S L : Finset X) : Finset ↥S := Finset.univ.filter fun s => s.1 ∈ L

omit [Fintype X] in
lemma mem_side {S L : Finset X} {s : ↥S} : s ∈ side S L ↔ s.1 ∈ L := by simp [side]

/-- A product decomposition on the sites of an operation extends to the whole register. -/
theorem SR_embed (L S : Finset X) {m : ℕ} {M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ}
    (h : t35_SR (side S L) m M) : t35_SR L m (embedOp S M) := by
  classical
  obtain ⟨P, Q, rfl⟩ := h
  refine ⟨fun k => fun a b => (if ∀ w : ↥L, w.1 ∉ S → a w = b w then 1 else 0) *
        P k (fun s => a ⟨s.1.1, mem_side.mp s.2⟩) (fun s => b ⟨s.1.1, mem_side.mp s.2⟩),
      fun k => fun c d => (if ∀ w : {w : X // w ∉ L}, w.1 ∉ S → c w = d w then 1 else 0) *
        Q k (fun s => c ⟨s.1.1, fun hs => s.2 (mem_side.mpr hs)⟩)
          (fun s => d ⟨s.1.1, fun hs => s.2 (mem_side.mpr hs)⟩), ?_⟩
  ext x y
  rw [Matrix.sum_apply]
  simp only [embedOp, t35_tens]
  by_cases hxy : ∀ w, w ∉ S → x w = y w
  · have h1 : ∀ w : ↥L, w.1 ∉ S → restrictCfg L x w = restrictCfg L y w := fun w hw => hxy w.1 hw
    have h2 : ∀ w : {w : X // w ∉ L}, w.1 ∉ S → t35_rV L x w = t35_rV L y w :=
      fun w hw => hxy w.1 hw
    rw [if_pos hxy, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos h1, if_pos h2, one_mul, one_mul]
    rfl
  · rw [if_neg hxy]
    push Not at hxy
    obtain ⟨w, hwS, hne⟩ := hxy
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hwL : w ∈ L
    · rw [if_neg (fun h' => hne (h' ⟨w, hwL⟩ hwS))]
      ring
    · rw [if_neg (show ¬ ∀ w' : {w : X // w ∉ L}, w'.1 ∉ S → t35_rV L x w' = t35_rV L y w' from
        fun h' => hne (h' ⟨w, hwL⟩ hwS))]
      ring

end Rank

end C3
