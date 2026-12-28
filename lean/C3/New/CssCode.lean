import C3.New.BitRank
import Audit.Parameters

/-!
# CSS check lists

`cssCode kind H σ` is the signed check list in which check `j` is the product of `X` or of `Z` over
the support of row `j`.  The order of the two types is free, so the lists of all finite examples
have this form.  The file gives criteria for commutation, independence, the number of logical qubits
and the distance that can be evaluated on bit masks.
-/

namespace C3

open IntrinsicCutCost Matrix

section Css

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

/-- The signed CSS list with rows `H`: check `j` is a product of `X` if `kind j = false` and a
product of `Z` if `kind j = true`. -/
def cssCode (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2) : PauliList D where
  r := r
  bin := fun j q => if q.2 = (bif kind j then 1 else 0) then H j q.1 else 0
  sign := σ

variable (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

omit [DecidableEq D] in
lemma cssCode_isCSS : (cssCode kind H σ).IsCSS := by
  intro j
  cases h : kind j
  · exact Or.inl fun q => by simp [cssCode, h]
  · exact Or.inr fun q => by simp [cssCode, h]

omit [DecidableEq D] in
lemma symp_css_left (v : BinVec D) (j : Fin r) : symp v ((cssCode kind H σ).bin j) =
    ∑ q, v (q, bif kind j then 0 else 1) * H j q := by
  unfold symp
  refine Finset.sum_congr rfl fun q _ => ?_
  cases h : kind j <;> simp [cssCode, h]

omit [DecidableEq D] in
lemma symp_css (i j : Fin r) :
    symp ((cssCode kind H σ).bin i) ((cssCode kind H σ).bin j) =
      if kind i = kind j then 0 else ∑ q, H i q * H j q := by
  rw [symp_css_left]
  cases hi : kind i <;> cases hj : kind j <;> simp [cssCode, hi]

omit [DecidableEq D] in
/-- A CSS list commutes when every `X` row is orthogonal to every `Z` row. -/
lemma css_commuting (h : ∀ i j, kind i = false → kind j = true → ∑ q, H i q * H j q = 0) :
    (cssCode kind H σ).Commuting := by
  intro (i : Fin r) (j : Fin r)
  rw [symp_css]
  cases hi : kind i <;> cases hj : kind j
  · simp
  · rw [if_neg (by simp)]
    exact h i j hi hj
  · rw [if_neg (by simp)]
    rw [← h j i hj hi]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  · simp

/-- A vector supported on at most two qubits is zero if the columns of `H` are nonzero and pairwise
different on the rows that see it. -/
lemma small_kernel {ι : Type*} (M : ι → D → ZMod 2) (h1 : ∀ q, ∃ j, M j q ≠ 0)
    (h2 : ∀ q q', q ≠ q' → ∃ j, M j q ≠ M j q') (x : D → ZMod 2)
    (hx : ∀ j, ∑ q, x q * M j q = 0) (hc : (Finset.univ.filter fun q => x q ≠ 0).card ≤ 2) :
    x = 0 := by
  have hsum : ∀ j, ∑ q ∈ Finset.univ.filter (fun q => x q ≠ 0), M j q = 0 := by
    intro j
    refine Eq.trans ?_ (hx j)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : x q = 0
    · simp [h]
    · rw [if_pos h, (IntrinsicCost.zmod2_cases (x q)).resolve_left h, one_mul]
  have hcases : (Finset.univ.filter fun q => x q ≠ 0).card = 0 ∨
      (Finset.univ.filter fun q => x q ≠ 0).card = 1 ∨
      (Finset.univ.filter fun q => x q ≠ 0).card = 2 := by omega
  rcases hcases with h | h | h
  · funext q
    by_contra hq
    have : q ∈ Finset.univ.filter fun q => x q ≠ 0 := by simpa using hq
    rw [Finset.card_eq_zero.mp h] at this
    simp at this
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    obtain ⟨j, hj⟩ := h1 a
    have := hsum j
    rw [ha, Finset.sum_singleton] at this
    exact absurd this hj
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h
    obtain ⟨j, hj⟩ := h2 a b hab
    have := hsum j
    rw [he, Finset.sum_pair hab] at this
    refine absurd ?_ hj
    rw [← CharTwo.sub_eq_add] at this
    exact sub_eq_zero.mp this

/-- **Distance at least three.**  Every qubit is in an `X` check and in a `Z` check, and the checks
of either type distinguish any two qubits. -/
theorem css_distance_ge_three (hC : (cssCode kind H σ).Commuting) (hI : (cssCode kind H σ).Indep)
    (h1 : ∀ b q, ∃ j, kind j = b ∧ H j q ≠ 0)
    (h2 : ∀ b q q', q ≠ q' → ∃ j, kind j = b ∧ H j q ≠ H j q') :
    3 ≤ (cssCode kind H σ).distance := by
  rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI]
  refine le_iInf₂ fun v hv => ?_
  by_contra hlt
  have hw : (bsupp v).card ≤ 2 := by
    have : ((bsupp v).card : ℕ∞) < 3 := not_le.mp hlt
    have h3 : (bsupp v).card < 3 := by exact_mod_cast this
    omega
  refine hv.2 ?_
  have h0 : ∀ b : Bool, (fun q => v (q, bif b then 0 else 1)) = 0 := by
    intro b
    refine small_kernel (ι := {j // kind j = b}) (fun j => H j.1) (fun q => ?_)
      (fun q q' hq => ?_) _ (fun j => ?_) (le_trans (Finset.card_le_card fun q hq => ?_) hw)
    · obtain ⟨j, hj, h⟩ := h1 b q
      exact ⟨⟨j, hj⟩, h⟩
    · obtain ⟨j, hj, h⟩ := h2 b q q' hq
      exact ⟨⟨j, hj⟩, h⟩
    · have := hv.1 j.1
      rw [symp_css_left, j.2] at this
      exact this
    · rw [Finset.mem_filter] at hq
      unfold bsupp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases b
      · exact Or.inr hq.2
      · exact Or.inl hq.2
  have hv0 : v = 0 := by
    funext ⟨q, s⟩
    rcases IntrinsicCost.fin2_cases s with rfl | rfl
    · exact congrFun (h0 true) q
    · exact congrFun (h0 false) q
  rw [hv0]
  exact Submodule.zero_mem _

/-- The same criterion on bit masks: `c q` is the column of qubit `q`, and `mX`, `mZ` select the
rows of the two types. -/
theorem css_distance_ge_three_masks (hC : (cssCode kind H σ).Commuting)
    (hI : (cssCode kind H σ).Indep) (c : D → ℕ) (mX mZ : ℕ)
    (hc : ∀ q (j : Fin r), (c q).testBit j.1 = decide (H j q ≠ 0))
    (hm : ∀ j : Fin r, mX.testBit j.1 = !kind j ∧ mZ.testBit j.1 = kind j)
    (hlt : mX < 2 ^ r ∧ mZ < 2 ^ r)
    (h1 : ∀ q, c q &&& mX ≠ 0 ∧ c q &&& mZ ≠ 0)
    (h2 : ∀ q q', q ≠ q' → c q &&& mX ≠ c q' &&& mX ∧ c q &&& mZ ≠ c q' &&& mZ) :
    3 ≤ (cssCode kind H σ).distance := by
  have hbit : ∀ (m a b : ℕ), m < 2 ^ r → a &&& m ≠ b &&& m →
      ∃ j : Fin r, m.testBit j.1 = true ∧ a.testBit j.1 ≠ b.testBit j.1 := by
    intro m a b hm h
    by_contra hcon
    push Not at hcon
    refine h (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hi : m.testBit i = true
    · have hir : i < r := by
        by_contra hge
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num)
          (not_lt.mp hge)))] at hi
        exact absurd hi (by simp)
      rw [hcon ⟨i, hir⟩ hi]
    · rw [Bool.eq_false_iff.mpr hi, Bool.and_false, Bool.and_false]
  have hz : ∀ (m a : ℕ), m < 2 ^ r → a &&& m ≠ 0 →
      ∃ j : Fin r, m.testBit j.1 = true ∧ a.testBit j.1 = true := by
    intro m a hm h
    obtain ⟨j, hj, h3⟩ := hbit m a 0 hm (by simpa using h)
    rw [Nat.zero_testBit] at h3
    exact ⟨j, hj, by simpa using h3⟩
  refine css_distance_ge_three kind H σ hC hI (fun b q => ?_) (fun b q q' hq => ?_)
  · cases b
    · obtain ⟨j, hj, h⟩ := hz mX (c q) hlt.1 (h1 q).1
      rw [hc] at h
      rw [(hm j).1] at hj
      exact ⟨j, by simpa using hj, of_decide_eq_true h⟩
    · obtain ⟨j, hj, h⟩ := hz mZ (c q) hlt.2 (h1 q).2
      rw [hc] at h
      rw [(hm j).2] at hj
      exact ⟨j, hj, of_decide_eq_true h⟩
  · cases b
    · obtain ⟨j, hj, h⟩ := hbit mX (c q) (c q') hlt.1 (h2 q q' hq).1
      rw [hc, hc] at h
      rw [(hm j).1] at hj
      exact ⟨j, by simpa using hj, fun h' => h (by rw [h'])⟩
    · obtain ⟨j, hj, h⟩ := hbit mZ (c q) (c q') hlt.2 (h2 q q' hq).2
      rw [hc, hc] at h
      rw [(hm j).2] at hj
      exact ⟨j, hj, fun h' => h (by rw [h'])⟩

omit [DecidableEq D] in
/-- An operator that anticommutes with an element of the normalizer is not in the span of the
checks. -/
lemma not_mem_space {C : PauliList D} {v w : BinVec D} (hw : ∀ j, symp (C.bin j) w = 0)
    (hvw : symp v w ≠ 0) : v ∉ C.space := by
  refine fun h => hvw ?_
  clear hvw
  unfold PauliList.space at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact hw j
  | zero => simp [symp]
  | add x y _ _ hx hy =>
    rw [IntrinsicCost.Upstream.Lemma33.l33_symp_add_left, hx, hy, add_zero]
  | smul c x _ hx =>
    rw [IntrinsicCost.Upstream.Lemma33.l33_symp_smul_left, hx, smul_zero]

/-- An upper bound on the distance from a logical operator and a partner that anticommutes. -/
theorem distance_le {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) (v w : BinVec D)
    (hv : ∀ j, symp v (C.bin j) = 0) (hw : ∀ j, symp (C.bin j) w = 0) (hvw : symp v w ≠ 0) :
    C.distance ≤ (bsupp v).card := by
  rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI]
  exact iInf₂_le (f := fun (v : BinVec D) (_ : (∀ j, symp v (C.bin j) = 0) ∧ v ∉ C.space) =>
    ((bsupp v).card : ℕ∞)) v ⟨hv, not_mem_space hw hvw⟩

end Css

section Masks

variable {D : Type} [Fintype D]

/-- Independence and the dimension of the stabilizer space from one rank evaluation. -/
theorem indep_of_rank (C : PauliList D) (e : D × Fin 2 → ℕ) {N : ℕ} (he : ∀ q < N, ∃ k, e k = q)
    (rows : List ℕ) (hm : rows.length = C.r)
    (hH : ∀ i : Fin C.r, C.bin i = vecOf e (rows.get (i.cast hm.symm))) {a : ℕ}
    (ha : rankOf N rows = some a) :
    Module.finrank (ZMod 2) C.space = a ∧ (a = C.r → C.Indep) := by
  have h1 : C.space = spanL e rows := by
    unfold PauliList.space spanL
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨rows.get (i.cast hm.symm), List.get_mem rows _, (hH i).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hy
      exact ⟨i.cast hm, by rw [hH]; rfl⟩
  have h2 : Module.finrank (ZMod 2) C.space = a := by rw [h1, finrank_of_rankOf e he ha]
  refine ⟨h2, fun h3 => ?_⟩
  unfold PauliList.Indep
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact h3.symm.trans h2.symm

end Masks

end C3
