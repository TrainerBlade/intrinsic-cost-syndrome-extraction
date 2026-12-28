import Mathlib

/-!
# Tensor codes, dual tensor codes and robustness

Binary codes on a finite set of coordinates are subspaces of `ι → ZMod 2`.  A word on `ι × κ` is a binary array with rows `ι` and columns `κ`.

* `minDist C`: the least weight of a nonzero codeword.
* `dual C`: the dual code; `dual_dual`.
* `colCode C`, `rowCode C`: the arrays whose columns, respectively rows, are codewords; `tensor` is their intersection, `dualTensor` their sum;
  `dual_tensor`: the dual tensor code is the dual of the tensor code of the dual codes.
* `punct C A`: the punctured code on the coordinates in `A`.
* `Robust CA CB w`: Definition 5 of Leverrier and Zémor (arXiv:2202.13641v3): every word of the dual tensor code of weight at most `w` is
  supported on few rows and columns.  `Resistant CA CB w p`: Definition 8, robustness of all punctured codes.
* `split`: a word of the dual tensor code that vanishes outside few rows and few columns is a sum of codewords on these rows and columns.
* `near_tensor`: a word near the column code and near the row code is near the tensor code.
* `lift`: words of the tensor code of the punctured codes lift to words of the tensor code.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

section Words

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Hamming weight of a binary word. -/
abbrev wt (x : ι → ZMod 2) : ℕ := hammingNorm x

lemma wt_eq (x : ι → ZMod 2) : wt x = (univ.filter fun i => x i ≠ 0).card := rfl

lemma bit_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma word_add_self (x : ι → ZMod 2) : x + x = 0 := funext fun i => bit_add_self (x i)

lemma word_add_cancel (x y : ι → ZMod 2) : x + y + y = x := by rw [add_assoc, word_add_self, add_zero]

lemma wt_zero : wt (0 : ι → ZMod 2) = 0 := hammingNorm_zero

lemma wt_add_le (x y : ι → ZMod 2) : wt (x + y) ≤ wt x + wt y := by
  classical
  rw [wt_eq, wt_eq, wt_eq]
  refine le_trans (card_le_card fun i hi => ?_) (card_union_le _ _)
  rw [mem_filter] at hi
  rw [mem_union, mem_filter, mem_filter]
  by_contra h
  push Not at h
  have h1 : x i = 0 := h.1 (mem_univ i)
  have h2 : y i = 0 := h.2 (mem_univ i)
  exact hi.2 (by rw [Pi.add_apply, h1, h2, add_zero])

lemma wt_le_add (x y : ι → ZMod 2) : wt x ≤ wt (x + y) + wt y := by
  calc wt x = wt (x + y + y) := by rw [word_add_cancel]
    _ ≤ _ := wt_add_le _ _

lemma wt_le_card {x : ι → ZMod 2} {s : Finset ι} (h : ∀ i, i ∉ s → x i = 0) : wt x ≤ s.card := by
  rw [wt_eq]
  refine card_le_card fun i hi => ?_
  by_contra h1
  exact (mem_filter.mp hi).2 (h i h1)

/-- The weight of an array is the sum of the weights of its rows. -/
lemma wt_rows (x : ι × κ → ZMod 2) : wt x = ∑ i, wt fun k => x (i, k) := by
  classical
  simp only [wt_eq]
  rw [card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (card_filter _ _).symm

/-- The weight of an array is the sum of the weights of its columns. -/
lemma wt_cols (x : ι × κ → ZMod 2) : wt x = ∑ k, wt fun i => x (i, k) := by
  classical
  simp only [wt_eq]
  rw [card_filter, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun i _ => (card_filter _ _).symm

/-! ### Minimum distance and dual codes -/

/-- The minimum distance of a binary code: the least weight of a nonzero codeword. -/
noncomputable def minDist (C : Submodule (ZMod 2) (ι → ZMod 2)) : ℕ := sInf {n | ∃ x ∈ C, x ≠ 0 ∧ wt x = n}

lemma minDist_le {C : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι → ZMod 2} (hx : x ∈ C) (h0 : x ≠ 0) : minDist C ≤ wt x :=
  Nat.sInf_le ⟨x, hx, h0, rfl⟩

lemma exists_minDist {C : Submodule (ZMod 2) (ι → ZMod 2)} (h : C ≠ ⊥) : ∃ x ∈ C, x ≠ 0 ∧ wt x = minDist C := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact Nat.sInf_mem (s := {n | ∃ x ∈ C, x ≠ 0 ∧ wt x = n}) ⟨wt x, x, hx, h0, rfl⟩

lemma le_minDist {C : Submodule (ZMod 2) (ι → ZMod 2)} (h : C ≠ ⊥) {d : ℝ} (hd : ∀ x ∈ C, x ≠ 0 → d ≤ wt x) : d ≤ minDist C := by
  obtain ⟨x, hx, h0, h1⟩ := exists_minDist h
  rw [← h1]
  exact hd x hx h0

/-- The dual code. -/
def dual (C : Submodule (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {y | ∀ x ∈ C, ∑ i, x i * y i = 0}
  zero_mem' := fun x _ => by simp
  add_mem' := fun {y z} hy hz x hx => by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    rw [hy x hx, hz x hx, add_zero]
  smul_mem' := fun c y hy x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
    rw [← mul_sum, hy x hx, mul_zero]

lemma mem_dual {C : Submodule (ZMod 2) (ι → ZMod 2)} {y : ι → ZMod 2} : y ∈ dual C ↔ ∀ x ∈ C, ∑ i, x i * y i = 0 := Iff.rfl

/-- The standard bilinear form. -/
def dotForm (ι : Type*) [Fintype ι] : LinearMap.BilinForm (ZMod 2) (ι → ZMod 2) := dotProductBilin (ZMod 2) (ZMod 2)

lemma dotForm_apply (x y : ι → ZMod 2) : dotForm ι x y = ∑ i, x i * y i := rfl

lemma dotForm_symm : (dotForm ι).IsSymm := ⟨fun x y => by
  rw [dotForm_apply, dotForm_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _⟩

lemma dotForm_nondegenerate : (dotForm ι).Nondegenerate := by
  classical
  have h : ∀ x : ι → ZMod 2, (∀ y, dotForm ι x y = 0) → x = 0 := by
    intro x hx
    funext i
    have h1 := hx (Pi.single i 1)
    rw [dotForm_apply] at h1
    simpa [Pi.single_apply] using h1
  refine ⟨fun x hx => h x hx, fun x hx => h x fun y => ?_⟩
  rw [dotForm_symm.eq y x |>.symm] at *
  exact hx y

lemma dual_eq (C : Submodule (ZMod 2) (ι → ZMod 2)) : dual C = (dotForm ι).orthogonal C := by
  ext y
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

/-- **The dual of the dual code is the code.** -/
theorem dual_dual (C : Submodule (ZMod 2) (ι → ZMod 2)) : dual (dual C) = C := by
  rw [dual_eq, dual_eq]
  exact LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate dotForm_symm.isRefl C

lemma finrank_dual (C : Submodule (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) (dual C) = Fintype.card ι := by
  rw [dual_eq, LinearMap.BilinForm.finrank_orthogonal dotForm_nondegenerate, Module.finrank_pi]
  have := Submodule.finrank_le C
  rw [Module.finrank_pi] at this
  omega

/-! ### Rows and columns -/

/-- `C ⊗ F^κ`: the arrays all of whose columns are in `C`. -/
def colCode (κ : Type*) (C : Submodule (ZMod 2) (ι → ZMod 2)) : Submodule (ZMod 2) (ι × κ → ZMod 2) where
  carrier := {x | ∀ k, (fun i => x (i, k)) ∈ C}
  zero_mem' := fun _ => C.zero_mem
  add_mem' := fun hx hy k => C.add_mem (hx k) (hy k)
  smul_mem' := fun c _ hx k => C.smul_mem c (hx k)

/-- `F^ι ⊗ C`: the arrays all of whose rows are in `C`. -/
def rowCode (ι : Type*) (C : Submodule (ZMod 2) (κ → ZMod 2)) : Submodule (ZMod 2) (ι × κ → ZMod 2) where
  carrier := {x | ∀ i, (fun k => x (i, k)) ∈ C}
  zero_mem' := fun _ => C.zero_mem
  add_mem' := fun hx hy k => C.add_mem (hx k) (hy k)
  smul_mem' := fun c _ hx k => C.smul_mem c (hx k)

lemma mem_colCode {C : Submodule (ZMod 2) (ι → ZMod 2)} {x : ι × κ → ZMod 2} : x ∈ colCode κ C ↔ ∀ k, (fun i => x (i, k)) ∈ C := Iff.rfl

lemma mem_rowCode {C : Submodule (ZMod 2) (κ → ZMod 2)} {x : ι × κ → ZMod 2} : x ∈ rowCode ι C ↔ ∀ i, (fun k => x (i, k)) ∈ C := Iff.rfl

/-- The tensor code `C_A ⊗ C_B`: all columns are in `C_A` and all rows are in `C_B`. -/
def tensor (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) : Submodule (ZMod 2) (ι × κ → ZMod 2) :=
  colCode κ CA ⊓ rowCode ι CB

/-- The dual tensor code `C_A ⊗ F^B + F^A ⊗ C_B`. -/
def dualTensor (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) : Submodule (ZMod 2) (ι × κ → ZMod 2) :=
  colCode κ CA ⊔ rowCode ι CB

lemma dual_sup {ι : Type*} [Fintype ι] (C D : Submodule (ZMod 2) (ι → ZMod 2)) : dual (C ⊔ D) = dual C ⊓ dual D := by
  ext y
  constructor
  · intro h
    exact ⟨fun x hx => h x (Submodule.mem_sup_left hx), fun x hx => h x (Submodule.mem_sup_right hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    rw [h1 u hu, h2 v hv, add_zero]

lemma dual_colCode (C : Submodule (ZMod 2) (ι → ZMod 2)) : dual (colCode κ C) = colCode κ (dual C) := by
  classical
  ext y
  constructor
  · intro h k x hx
    have h1 := h (fun p => if p.2 = k then x p.1 else 0) fun k' => by
      by_cases hk : k' = k
      · simpa [hk] using hx
      · have h2 : (fun i => (fun p : ι × κ => if p.2 = k then x p.1 else 0) (i, k')) = 0 := funext fun i => if_neg hk
        rw [h2]
        exact C.zero_mem
    rw [Fintype.sum_prod_type_right] at h1
    simpa using h1
  · intro h x hx
    rw [Fintype.sum_prod_type_right]
    exact sum_eq_zero fun k _ => h k _ (hx k)

lemma dual_rowCode (C : Submodule (ZMod 2) (κ → ZMod 2)) : dual (rowCode ι C) = rowCode ι (dual C) := by
  classical
  ext y
  constructor
  · intro h i x hx
    have h1 := h (fun p => if p.1 = i then x p.2 else 0) fun i' => by
      by_cases hi : i' = i
      · simpa [hi] using hx
      · have h2 : (fun k => (fun p : ι × κ => if p.1 = i then x p.2 else 0) (i', k)) = 0 := funext fun k => if_neg hi
        rw [h2]
        exact C.zero_mem
    rw [Fintype.sum_prod_type] at h1
    simpa using h1
  · intro h x hx
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun i _ => h i _ (hx i)

/-- **The dual tensor code is the dual of the tensor code of the dual codes.** -/
theorem dual_tensor (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) :
    dual (tensor (dual CA) (dual CB)) = dualTensor CA CB := by
  have h : tensor (dual CA) (dual CB) = dual (dualTensor CA CB) := by
    unfold tensor dualTensor
    rw [dual_sup, dual_colCode, dual_rowCode]
  rw [h, dual_dual]

/-! ### Weights of tensor and dual tensor codewords -/

/-- A nonzero word of the dual tensor code has at least the weight of a nonzero codeword of one of the two codes. -/
lemma wt_dualTensor {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} {d : ℝ}
    (hA : ∀ x ∈ CA, x ≠ 0 → d ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → d ≤ wt x) {x : ι × κ → ZMod 2} (hx : x ∈ dualTensor CA CB) (h0 : x ≠ 0) :
    d ≤ wt x := by
  classical
  by_cases h : ∀ k, (fun i => x (i, k)) ∈ CA
  · obtain ⟨⟨i, k⟩, hik⟩ := Function.ne_iff.mp h0
    refine (hA _ (h k) (Function.ne_iff.mpr ⟨i, hik⟩)).trans ?_
    rw [wt_cols x]
    exact_mod_cast single_le_sum (f := fun k => wt fun i => x (i, k)) (fun _ _ => Nat.zero_le _) (mem_univ k)
  push Not at h
  obtain ⟨k₀, hk₀⟩ := h
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have h1 : ∃ y ∈ dual CA, ∑ i, y i * (u + v) (i, k₀) ≠ 0 := by
    by_contra h2
    push Not at h2
    exact hk₀ (by rw [← dual_dual CA]; exact h2)
  obtain ⟨y, hy, hy0⟩ := h1
  have h3 : (fun k => ∑ i, y i * (u + v) (i, k)) ∈ CB := by
    have h4 : (fun k => ∑ i, y i * (u + v) (i, k)) = ∑ i, y i • fun k => v (i, k) := by
      funext k
      rw [Finset.sum_apply]
      have h5 : ∑ i, y i * u (i, k) = 0 := by
        have h6 := hy _ (hu k)
        simpa only [mul_comm] using h6
      simp only [Pi.add_apply, mul_add, sum_add_distrib, h5, zero_add, Pi.smul_apply, smul_eq_mul]
    rw [h4]
    exact CB.sum_mem fun i _ => CB.smul_mem _ (hv i)
  refine (hB _ h3 (Function.ne_iff.mpr ⟨k₀, hy0⟩)).trans ?_
  rw [wt_cols (u + v), wt_eq, card_filter]
  push_cast
  refine sum_le_sum fun k _ => ?_
  split_ifs with h4
  · have h5 : (fun i => (u + v) (i, k)) ≠ 0 := by
      intro h6
      refine h4 (sum_eq_zero fun i _ => ?_)
      have h7 : (u + v) (i, k) = 0 := congrFun h6 i
      rw [h7, mul_zero]
    exact_mod_cast hammingNorm_pos_iff.mpr h5
  · simp

/-- A nonzero word of the tensor code has at least the product of the two weights. -/
lemma wt_tensor {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} {d e : ℝ} (he : 0 ≤ e)
    (hA : ∀ x ∈ CA, x ≠ 0 → d ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → e ≤ wt x) {x : ι × κ → ZMod 2} (hx : x ∈ tensor CA CB) (h0 : x ≠ 0) :
    d * e ≤ wt x := by
  classical
  obtain ⟨⟨i₀, k₀⟩, h1⟩ := Function.ne_iff.mp h0
  have h2 : d ≤ wt fun i => x (i, k₀) := hA _ (hx.1 k₀) (Function.ne_iff.mpr ⟨i₀, h1⟩)
  rw [wt_rows x]
  push_cast
  calc d * e ≤ (wt fun i => x (i, k₀)) * e := mul_le_mul_of_nonneg_right h2 he
    _ = ∑ i, if x (i, k₀) ≠ 0 then e else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := sum_le_sum fun i _ => by
      split_ifs with h3
      · exact hB _ (hx.2 i) (Function.ne_iff.mpr ⟨k₀, h3⟩)
      · exact Nat.cast_nonneg _

/-! ### Puncturing -/

/-- The punctured code: all restrictions of codewords to the coordinates in `A`. -/
def punct (C : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset ι) : Submodule (ZMod 2) (A → ZMod 2) :=
  C.map (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : A → ι))

lemma mem_punct {C : Submodule (ZMod 2) (ι → ZMod 2)} {A : Finset ι} {y : A → ZMod 2} : y ∈ punct C A ↔ ∃ x ∈ C, ∀ i : A, x i = y i := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, fun _ => rfl⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, funext h⟩

lemma restrict_mem {C : Submodule (ZMod 2) (ι → ZMod 2)} (A : Finset ι) {x : ι → ZMod 2} (hx : x ∈ C) : (fun i : A => x i) ∈ punct C A :=
  mem_punct.mpr ⟨x, hx, fun _ => rfl⟩

/-- The restriction of an array. -/
def restr (A : Finset ι) (B : Finset κ) (x : ι × κ → ZMod 2) : A × B → ZMod 2 := fun p => x (p.1, p.2)

/-- The weight on `A` and the number of removed coordinates bound the weight. -/
lemma wt_restrict_le (A : Finset ι) (x : ι → ZMod 2) : wt x ≤ wt (fun i : A => x i) + (Fintype.card ι - A.card) := by
  classical
  rw [wt_eq, wt_eq]
  have h1 : (univ.filter fun i : A => x i ≠ 0).card = (A.filter fun i => x i ≠ 0).card := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩
  rw [h1, ← card_compl]
  refine le_trans (card_le_card fun i hi => ?_) (card_union_le _ _)
  rw [mem_union, mem_filter, mem_compl]
  by_cases h : i ∈ A
  · exact Or.inl ⟨h, (mem_filter.mp hi).2⟩
  · exact Or.inr h

lemma wt_restr_le (A : Finset ι) (B : Finset κ) (x : ι × κ → ZMod 2) :
    wt x ≤ wt (restr A B x) + ((Fintype.card ι - A.card) * Fintype.card κ + Fintype.card ι * (Fintype.card κ - B.card)) := by
  classical
  have h1 : wt x ≤ ∑ i : ι, (wt (fun k : B => x (i, k)) + (Fintype.card κ - B.card)) := by
    rw [wt_rows x]
    exact sum_le_sum fun i _ => wt_restrict_le B _
  have h2 : ∑ i : ι, wt (fun k : B => x (i, k)) ≤ wt (restr A B x) + (Fintype.card ι - A.card) * Fintype.card κ := by
    have h3 : wt (restr A B x) = ∑ i ∈ A, wt (fun k : B => x (i, k)) := by
      rw [wt_rows, ← sum_coe_sort A fun i => wt fun k : B => x (i, k)]
      rfl
    rw [h3, ← sum_add_sum_compl A, ← card_compl]
    refine Nat.add_le_add_left ?_ _
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    exact hammingNorm_le_card_fintype.trans (by rw [Fintype.card_coe]; exact card_le_univ B)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h1
  omega

/-- The distance of a punctured code drops at most by the number of removed coordinates. -/
lemma punct_dist {C : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℝ} (hC : ∀ x ∈ C, x ≠ 0 → d ≤ wt x) (A : Finset ι) {y : A → ZMod 2}
    (hy : y ∈ punct C A) (h0 : y ≠ 0) : d - ((Fintype.card ι - A.card : ℕ) : ℝ) ≤ wt y := by
  obtain ⟨x, hx, hxy⟩ := mem_punct.mp hy
  have h1 : x ≠ 0 := by
    rintro rfl
    exact h0 (funext fun i => (hxy i).symm)
  have h2 : (fun i : A => x i) = y := funext hxy
  have h3 := wt_restrict_le A x
  rw [h2] at h3
  have h4 : (wt x : ℝ) ≤ wt y + ((Fintype.card ι - A.card : ℕ) : ℝ) := by exact_mod_cast h3
  linarith [hC x hx h1]

lemma punct_ne_bot {C : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℝ} (hC : ∀ x ∈ C, x ≠ 0 → d ≤ wt x) (h : C ≠ ⊥) (A : Finset ι)
    (hA : ((Fintype.card ι - A.card : ℕ) : ℝ) < d) : punct C A ≠ ⊥ := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  intro h1
  have h2 : (fun i : A => x i) = 0 := (Submodule.mem_bot _).mp (h1 ▸ restrict_mem A hx)
  have h3 := wt_restrict_le A x
  rw [h2, wt_zero, zero_add] at h3
  have h4 : (wt x : ℝ) ≤ ((Fintype.card ι - A.card : ℕ) : ℝ) := by exact_mod_cast h3
  linarith [hC x hx h0]

lemma restr_dualTensor {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} (A : Finset ι) (B : Finset κ)
    {x : ι × κ → ZMod 2} (hx : x ∈ dualTensor CA CB) : restr A B x ∈ dualTensor (punct CA A) (punct CB B) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨restr A B u, fun k => restrict_mem A (hu k), restr A B v, fun i => restrict_mem B (hv i), rfl⟩

/-- A linear map that sends the words of a punctured code to codewords with these entries. -/
lemma exists_section (C : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset ι) :
    ∃ P : (A → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2), ∀ y ∈ punct C A, P y ∈ C ∧ ∀ i : A, P y i = y i := by
  let f : C →ₗ[ZMod 2] punct C A := ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : A → ι)).comp C.subtype).codRestrict (punct C A)
    fun x => ⟨x, x.2, rfl⟩
  have hf : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective hf
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (C.subtype.comp g)
  refine ⟨P, fun y hy => ?_⟩
  have h1 : P y = g ⟨y, hy⟩ := LinearMap.congr_fun hP ⟨y, hy⟩
  rw [h1]
  refine ⟨(g ⟨y, hy⟩).2, fun i => ?_⟩
  have h2 : f (g ⟨y, hy⟩) = ⟨y, hy⟩ := LinearMap.congr_fun hg ⟨y, hy⟩
  exact congrFun (congrArg Subtype.val h2) i

lemma linear_eq_sum [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (P : (ι → ZMod 2) →ₗ[ZMod 2] M) (w : ι → ZMod 2) :
    P w = ∑ i, w i • P (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single w]
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  congr 1
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- **Words of the tensor code of the punctured codes lift to words of the tensor code.** -/
theorem lift {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} (A : Finset ι) (B : Finset κ)
    {y : A × B → ZMod 2} (hy : y ∈ tensor (punct CA A) (punct CB B)) : ∃ x ∈ tensor CA CB, restr A B x = y := by
  classical
  obtain ⟨P, hP⟩ := exists_section CA A
  obtain ⟨R, hR⟩ := exists_section CB B
  have h1 : ∀ i, (fun k : B => P (fun j => y (j, k)) i) ∈ punct CB B := by
    intro i
    have h2 : (fun k : B => P (fun j => y (j, k)) i) = ∑ j, P (Pi.single j 1) i • fun k : B => y (j, k) := by
      funext k
      rw [linear_eq_sum P, Finset.sum_apply, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy.2 j)
  refine ⟨fun p => R (fun k : B => P (fun j => y (j, k)) p.1) p.2, ⟨fun k => ?_, fun i => (hR _ (h1 i)).1⟩, ?_⟩
  · have h2 : (fun i => R (fun k : B => P (fun j => y (j, k)) i) k) = ∑ l : B, R (Pi.single l 1) k • P (fun j => y (j, l)) := by
      funext i
      rw [linear_eq_sum R, Finset.sum_apply, Finset.sum_apply]
      exact sum_congr rfl fun j _ => mul_comm _ _
    change (fun i => R (fun k : B => P (fun j => y (j, k)) i) k) ∈ CA
    rw [h2]
    exact CA.sum_mem fun l _ => CA.smul_mem _ (hP _ (hy.1 l)).1
  · funext ⟨i, k⟩
    change R (fun k : B => P (fun j => y (j, k)) i) k = y (i, k)
    rw [(hR _ (h1 i)).2 k, (hP _ (hy.1 k)).2 i]

/-! ### Robustness -/

/-- **Definition 5 of Leverrier and Zémor.**  The dual tensor code is `w`-robust: every word `x` of weight at most `w` vanishes outside at most
`|x| / d_B` rows and at most `|x| / d_A` columns. -/
def Robust (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) (w : ℝ) : Prop :=
  ∀ x ∈ dualTensor CA CB, (wt x : ℝ) ≤ w → ∃ (A : Finset ι) (B : Finset κ), A.card * minDist CB ≤ wt x ∧ B.card * minDist CA ≤ wt x ∧
    ∀ i, i ∉ A → ∀ k, k ∉ B → x (i, k) = 0

/-- **Definition 8 of Leverrier and Zémor.**  The dual tensor code is `w`-robust with `p`-resistance to puncturing: it stays `w`-robust after
the removal of any `w' ≤ p` rows and of the same number of columns. -/
def Resistant (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) (w p : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : Finset κ) (w' : ℕ), (w' : ℝ) ≤ p → A.card + w' = Fintype.card ι → B.card + w' = Fintype.card κ →
    Robust (punct CA A) (punct CB B) w

/-- **Decomposition.**  A word of the dual tensor code that vanishes outside fewer than `d` rows and fewer than `d` columns is the sum of
codewords of `C_A` on these columns and codewords of `C_B` on these rows. -/
theorem split {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} {dA dB : ℝ} (hA : ∀ x ∈ CA, x ≠ 0 → dA ≤ wt x)
    (hB : ∀ x ∈ CB, x ≠ 0 → dB ≤ wt x) {x : ι × κ → ZMod 2} (hx : x ∈ dualTensor CA CB) (A : Finset ι) (B : Finset κ) (h1 : (A.card : ℝ) < dA)
    (h2 : (B.card : ℝ) < dB) (h : ∀ i, i ∉ A → ∀ k, k ∉ B → x (i, k) = 0) :
    ∃ c ∈ colCode κ CA, ∃ r ∈ rowCode ι CB, x = c + r ∧ (∀ i k, k ∉ B → c (i, k) = 0) ∧ ∀ i k, i ∉ A → r (i, k) = 0 := by
  classical
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
  have h3 : restr Aᶜ Bᶜ c = restr Aᶜ Bᶜ r := by
    funext ⟨i, k⟩
    have h4 := h i (mem_compl.mp i.2) k (mem_compl.mp k.2)
    exact CharTwo.add_eq_zero.mp h4
  have h4 : restr Aᶜ Bᶜ c ∈ tensor (punct CA Aᶜ) (punct CB Bᶜ) := by
    refine ⟨fun k => restrict_mem Aᶜ (hc k), ?_⟩
    rw [h3]
    exact fun i => restrict_mem Bᶜ (hr i)
  obtain ⟨t, ht, h5⟩ := lift Aᶜ Bᶜ h4
  have h6 : ∀ i, i ∉ A → ∀ k, k ∉ B → t (i, k) = c (i, k) := fun i hi k hk => congrFun h5 (⟨i, mem_compl.mpr hi⟩, ⟨k, mem_compl.mpr hk⟩)
  have h7 : ∀ i, i ∉ A → ∀ k, k ∉ B → c (i, k) = r (i, k) := fun i hi k hk => congrFun h3 (⟨i, mem_compl.mpr hi⟩, ⟨k, mem_compl.mpr hk⟩)
  refine ⟨c + t, (colCode κ CA).add_mem hc ht.1, r + t, (rowCode ι CB).add_mem hr ht.2, ?_, ?_, ?_⟩
  · calc c + r = c + r + (t + t) := by rw [word_add_self, add_zero]
      _ = _ := by abel
  · intro i k hk
    by_contra h8
    have h9 : (fun i => (c + t) (i, k)) ≠ 0 := Function.ne_iff.mpr ⟨i, h8⟩
    have h10 := hA _ (((colCode κ CA).add_mem hc ht.1) k) h9
    have h11 : wt (fun i => (c + t) (i, k)) ≤ A.card := wt_le_card fun i hi => by
      rw [Pi.add_apply, h6 i hi k hk]
      exact bit_add_self _
    have h12 : (wt (fun i => (c + t) (i, k)) : ℝ) ≤ A.card := by exact_mod_cast h11
    linarith
  · intro i k hi
    by_contra h8
    have h9 : (fun k => (r + t) (i, k)) ≠ 0 := Function.ne_iff.mpr ⟨k, h8⟩
    have h10 := hB _ (((rowCode ι CB).add_mem hr ht.2) i) h9
    have h11 : wt (fun k => (r + t) (i, k)) ≤ B.card := wt_le_card fun k hk => by
      rw [Pi.add_apply, h6 i hi k hk, h7 i hi k hk]
      exact bit_add_self _
    have h12 : (wt (fun k => (r + t) (i, k)) : ℝ) ≤ B.card := by exact_mod_cast h11
    linarith

/-- **Near the column code and near the row code implies near the tensor code** (Proposition 7 of Leverrier and Zémor). -/
theorem near_tensor {CA : Submodule (ZMod 2) (ι → ZMod 2)} {CB : Submodule (ZMod 2) (κ → ZMod 2)} {w : ℝ} (hR : Robust CA CB w)
    (hA0 : CA ≠ ⊥) (hB0 : CB ≠ ⊥) {dA dB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB)
    (hA : ∀ x ∈ CA, x ≠ 0 → dA ≤ wt x) (hB : ∀ x ∈ CB, x ≠ 0 → dB ≤ wt x)
    {x c r : ι × κ → ZMod 2} (hc : c ∈ colCode κ CA) (hr : r ∈ rowCode ι CB) (h1 : (wt (x + c) + wt (x + r) : ℝ) ≤ w)
    (h2 : (wt (x + c) + wt (x + r) : ℝ) ≤ dA * dB / 2) : ∃ t ∈ tensor CA CB, wt (x + t) ≤ 2 * wt (x + c) + wt (x + r) := by
  classical
  have e1 : c + r = (x + c) + (x + r) := by
    calc c + r = c + r + (x + x) := by rw [word_add_self, add_zero]
      _ = _ := by abel
  have h3 : wt (c + r) ≤ wt (x + c) + wt (x + r) := by
    rw [e1]
    exact wt_add_le _ _
  have h3' : (wt (c + r) : ℝ) ≤ wt (x + c) + wt (x + r) := by exact_mod_cast h3
  obtain ⟨A, B, h4, h5, h6⟩ := hR (c + r) (Submodule.add_mem_sup hc hr) (h3'.trans h1)
  have h7 : dA ≤ minDist CA := le_minDist hA0 hA
  have h8 : dB ≤ minDist CB := le_minDist hB0 hB
  have h9 : (A.card : ℝ) ≤ dA / 2 := by
    have h10 : (A.card * minDist CB : ℝ) ≤ wt (c + r) := by exact_mod_cast h4
    have h11 : (A.card : ℝ) * dB ≤ A.card * minDist CB := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
    have h12 : (A.card : ℝ) * dB ≤ dA / 2 * dB := by linarith
    exact le_of_mul_le_mul_right h12 hdB
  have h10 : (B.card : ℝ) ≤ dB / 2 := by
    have h10 : (B.card * minDist CA : ℝ) ≤ wt (c + r) := by exact_mod_cast h5
    have h11 : (B.card : ℝ) * dA ≤ B.card * minDist CA := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
    have h12 : (B.card : ℝ) * dA ≤ dB / 2 * dA := by linarith
    exact le_of_mul_le_mul_right h12 hdA
  obtain ⟨c', hc', r', hr', h11, h12, h13⟩ := split hA hB (Submodule.add_mem_sup hc hr) A B (by linarith) (by linarith) h6
  have h14 : c + c' = r + r' := by
    calc c + c' = (c + r) + r + c' := by rw [word_add_cancel]
      _ = (c' + r') + r + c' := by rw [h11]
      _ = r + r' + (c' + c') := by abel
      _ = _ := by rw [word_add_self, add_zero]
  have h15 : wt c' ≤ wt (c + r) := by
    rw [h11, wt_rows c', wt_rows (c' + r')]
    refine sum_le_sum fun i _ => ?_
    by_cases h16 : (fun k => r' (i, k)) = 0
    · refine le_of_eq (congrArg _ (funext fun k => ?_))
      have h17 : r' (i, k) = 0 := congrFun h16 k
      rw [Pi.add_apply, h17, add_zero]
    · have h17 := hB _ (hr' i) h16
      have h18 : wt (fun k => c' (i, k)) ≤ B.card := wt_le_card fun k hk => h12 i k hk
      have h19 : wt (fun k => r' (i, k)) ≤ wt (fun k => (c' + r') (i, k)) + wt (fun k => c' (i, k)) := by
        have h20 : (fun k => (c' + r') (i, k)) = (fun k => r' (i, k)) + fun k => c' (i, k) := funext fun k => add_comm _ _
        rw [h20]
        exact wt_le_add _ _
      have h21 : (wt (fun k => r' (i, k)) : ℝ) ≤ wt (fun k => (c' + r') (i, k)) + wt (fun k => c' (i, k)) := by exact_mod_cast h19
      have h22 : (wt (fun k => c' (i, k)) : ℝ) ≤ B.card := by exact_mod_cast h18
      have h23 : (wt (fun k => c' (i, k)) : ℝ) ≤ wt (fun k => (c' + r') (i, k)) := by linarith
      exact_mod_cast h23
  refine ⟨c + c', ⟨(colCode κ CA).add_mem hc hc', ?_⟩, ?_⟩
  · rw [h14]
    exact (rowCode ι CB).add_mem hr hr'
  · have h16 : wt (x + (c + c')) ≤ wt (x + c) + wt c' := by
      rw [← add_assoc]
      exact wt_add_le _ _
    omega

/-! ### The dimension of the tensor code -/

/-- **`dim (C_A ⊗ C_B) = dim C_A · dim C_B`.** -/
theorem finrank_tensor (CA : Submodule (ZMod 2) (ι → ZMod 2)) (CB : Submodule (ZMod 2) (κ → ZMod 2)) :
    Module.finrank (ZMod 2) (tensor CA CB) = Module.finrank (ZMod 2) CA * Module.finrank (ZMod 2) CB := by
  classical
  set r := Module.finrank (ZMod 2) CA with hr
  let e : Module.Basis (Fin r) (ZMod 2) CA := Module.finBasis (ZMod 2) CA
  let f : (Fin r → CB) →ₗ[ZMod 2] tensor CA CB :=
    { toFun := fun c => ⟨fun p => ∑ j, (e j : ι → ZMod 2) p.1 * (c j : κ → ZMod 2) p.2, by
        refine ⟨fun k => ?_, fun i => ?_⟩
        · have h1 : (fun i => ∑ j, (e j : ι → ZMod 2) i * (c j : κ → ZMod 2) k) = ∑ j, (c j : κ → ZMod 2) k • (e j : ι → ZMod 2) := by
            funext i
            rw [Finset.sum_apply]
            exact sum_congr rfl fun j _ => mul_comm _ _
          change (fun i => ∑ j, (e j : ι → ZMod 2) i * (c j : κ → ZMod 2) k) ∈ CA
          rw [h1]
          exact CA.sum_mem fun j _ => CA.smul_mem _ (e j).2
        · have h1 : (fun k => ∑ j, (e j : ι → ZMod 2) i * (c j : κ → ZMod 2) k) = ∑ j, (e j : ι → ZMod 2) i • (c j : κ → ZMod 2) := by
            funext k
            rw [Finset.sum_apply]
            rfl
          change (fun k => ∑ j, (e j : ι → ZMod 2) i * (c j : κ → ZMod 2) k) ∈ CB
          rw [h1]
          exact CB.sum_mem fun j _ => CB.smul_mem _ (c j).2⟩
      map_add' := fun c c' => by
        ext p
        simp only [Pi.add_apply, Submodule.coe_add, mul_add, sum_add_distrib]
      map_smul' := fun t c => by
        ext p
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply, mul_left_comm _ t, mul_sum] }
  have hf : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      funext j
      ext k
      have h1 : ∑ j, (c j : κ → ZMod 2) k • e j = 0 := by
        ext i
        have h2 : (∑ j, (e j : ι → ZMod 2) i * (c j : κ → ZMod 2) k) = 0 := congrFun (congrArg Subtype.val hc) (i, k)
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        refine Eq.trans (sum_congr rfl fun j _ => ?_) h2
        exact mul_comm _ _
      exact Fintype.linearIndependent_iff.mp e.linearIndependent _ h1 j
    · rintro ⟨x, hx⟩
      have h1 : ∀ j, ∃ φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2, φ.comp CA.subtype = e.coord j := fun j => LinearMap.exists_extend (e.coord j)
      choose φ hφ using h1
      have h2 : ∀ j, (fun k => φ j fun i => x (i, k)) ∈ CB := by
        intro j
        have h3 : (fun k => φ j fun i => x (i, k)) = ∑ i, φ j (Pi.single i 1) • fun k => x (i, k) := by
          funext k
          rw [linear_eq_sum (φ j), Finset.sum_apply]
          exact sum_congr rfl fun i _ => mul_comm _ _
        rw [h3]
        exact CB.sum_mem fun i _ => CB.smul_mem _ (hx.2 i)
      refine ⟨fun j => ⟨_, h2 j⟩, ?_⟩
      ext ⟨i, k⟩
      change ∑ j, (e j : ι → ZMod 2) i * φ j (fun i => x (i, k)) = x (i, k)
      have h3 : ∀ j, φ j (fun i => x (i, k)) = e.repr ⟨_, hx.1 k⟩ j := fun j => LinearMap.congr_fun (hφ j) ⟨_, hx.1 k⟩
      have h4 := congrFun (congrArg Subtype.val (e.sum_repr ⟨_, hx.1 k⟩)) i
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h4
      refine Eq.trans (sum_congr rfl fun j _ => ?_) h4
      rw [h3 j]
      exact mul_comm _ _
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Words

end C3.Tanner
