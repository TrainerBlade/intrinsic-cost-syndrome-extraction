import Mathlib
import IntrinsicCost.Main.Theorem25

/-!
# Theorem 25 for an arbitrary bounded generating list

`theorem_25` speaks about an independent list of generators together with a second, possibly
redundant, list of bounded weight.  Here we prove that this is no restriction:

* `mem_space_iff`, `space_eq`, `k_eq`: the binary space, and with it `k`, depends only on the
  stabilizer group;
* `exists_independent`: every stabilizer group has an independent list of generators, contained in
  any given list;
* `Dmin_eq`: the minimum depth depends only on the group;
* `theorem_25_generators`: Theorem 25 for a code given by *any* list of commuting signed Pauli
  operators of bounded weight and incidence that does not generate `-I`.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix Upstream.Lemma33

variable {D : Type} [Fintype D] [DecidableEq D]

lemma sg_ne_zero (b : ZMod 2) : l33_sg b ≠ 0 := by
  unfold l33_sg
  split_ifs <;> norm_num

omit [Fintype D] [DecidableEq D] in
lemma binVec_add_self (v : BinVec D) : v + v = 0 := by
  funext p
  exact CharTwo.add_self_eq_zero (v p)

/-- Pauli operators with different binary vectors are not proportional. -/
lemma XZ_injective {v w : BinVec D} {c c' : ℂ} (hc : c ≠ 0)
    (h : c • l33_XZ v = c' • l33_XZ w) : v = w := by
  by_contra hne
  have h3 : v + w ≠ 0 := fun h' => hne (by
    calc v = v + (w + w) := by rw [binVec_add_self, add_zero]
      _ = w := by rw [← add_assoc, h', zero_add])
  have h1 : Matrix.trace (l33_XZ v * (c • l33_XZ v)) =
      Matrix.trace (l33_XZ v * (c' • l33_XZ w)) := by rw [h]
  rw [Matrix.mul_smul, Matrix.mul_smul, l33_XZ_mul, l33_XZ_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, l33_XZ_trace, l33_XZ_trace,
    if_pos (binVec_add_self v), if_neg h3, smul_zero, smul_zero, smul_eq_mul, smul_eq_mul] at h1
  exact mul_ne_zero hc (mul_ne_zero (sg_ne_zero _) (l33_two_pow_ne _)) h1

omit [DecidableEq D] in
lemma check_eq_XZ (C : PauliList D) (j : Fin C.r) :
    ∃ c : ℂ, c ≠ 0 ∧ C.check j = c • l33_XZ (C.bin j) := by
  refine ⟨(if C.sign j = 1 then (-1 : ℂ) else 1) * l33_th (C.bin j), mul_ne_zero ?_ (l33_th_ne _),
    ?_⟩
  · split_ifs <;> norm_num
  · rw [PauliList.check, l33_pauliOp_eq, smul_smul]

/-- Every element of the group is a phase times a Pauli operator of the binary space. -/
lemma group_eq_XZ (C : PauliList D) {X : Matrix (D → Fin 2) (D → Fin 2) ℂ}
    (hX : X ∈ stabGroup C) : ∃ v ∈ C.space, ∃ c : ℂ, c ≠ 0 ∧ X = c • l33_XZ v := by
  unfold stabGroup at hX
  induction hX using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨c, h1, h2⟩ := check_eq_XZ C j
    exact ⟨C.bin j, Submodule.subset_span ⟨j, rfl⟩, c, h1, h2⟩
  | one => exact ⟨0, Submodule.zero_mem _, 1, one_ne_zero, by rw [l33_XZ_zero, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, hv, c, h1, rfl⟩ := hx
    obtain ⟨w, hw, c', h2, rfl⟩ := hy
    refine ⟨v + w, Submodule.add_mem _ hv hw, c * c' * l33_sg (l33_sv v w),
      mul_ne_zero (mul_ne_zero h1 h2) (sg_ne_zero _), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]

/-- The binary space consists of the vectors of the group elements. -/
lemma mem_space_iff (C : PauliList D) (v : BinVec D) :
    v ∈ C.space ↔ ∃ c : ℂ, c ≠ 0 ∧ c • l33_XZ v ∈ stabGroup C := by
  constructor
  · intro hv
    unfold PauliList.space at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨c, h1, h2⟩ := check_eq_XZ C j
      exact ⟨c, h1, h2 ▸ check_mem_stabGroup C j⟩
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [l33_XZ_zero, one_smul]
      exact Submonoid.one_mem _
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨c', h3, h4⟩ := hy
      refine ⟨c * c' * l33_sg (l33_sv x y), mul_ne_zero (mul_ne_zero h1 h3) (sg_ne_zero _), ?_⟩
      have h5 := Submonoid.mul_mem _ h2 h4
      rwa [Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul] at h5
    | smul b x _ hx =>
      rcases zmod2_cases b with rfl | rfl
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [zero_smul, l33_XZ_zero, one_smul]
        exact Submonoid.one_mem _
      · rwa [one_smul]
  · rintro ⟨c, hc, h⟩
    obtain ⟨w, hw, c', -, h2⟩ := group_eq_XZ C h
    rw [XZ_injective hc h2]
    exact hw

variable {B C : PauliList D}

/-- The binary space depends only on the group. -/
theorem space_eq (h : SameGroup B C) : B.space = C.space := by
  ext v
  rw [mem_space_iff, mem_space_iff, h]

/-- The number of logical qubits depends only on the group. -/
theorem k_eq (h : SameGroup B C) : B.k = C.k := by
  unfold PauliList.k
  rw [space_eq h]

/-- **Every stabilizer group has independent generators**, which can be taken from any list of
generators. -/
theorem exists_independent (hB : B.Commuting) (hV : B.Valid) :
    ∃ C : PauliList D, C.Commuting ∧ C.Indep ∧ SameGroup B C := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) B.bin
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  let C : PauliList D :=
    { r := Fintype.card κ
      bin := fun i => B.bin (a (e.symm i))
      sign := fun i => B.sign (a (e.symm i)) }
  have hcheck : ∀ i, C.check i = B.check (a (e.symm i)) := fun _ => rfl
  have hle : stabGroup C ≤ stabGroup B := by
    refine Submonoid.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨a (e.symm i), (hcheck i).symm⟩
  have hsp : C.space = B.space := by
    have h1 : Set.range C.bin = Set.range (B.bin ∘ a) := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨e x, congrArg (fun y => B.bin (a y)) (e.symm_apply_apply x)⟩
    unfold PauliList.space
    rw [h1, hspan]
  refine ⟨C, fun i j => hB _ _, hli.comp _ e.symm.injective, le_antisymm ?_ hle⟩
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  -- the group of `C` contains a multiple of the check `j` of `B`; validity fixes the factor
  have h1 : B.bin j ∈ C.space := by
    rw [hsp]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc, h2⟩ := (mem_space_iff C _).mp h1
  obtain ⟨c', -, h3⟩ := check_eq_XZ B j
  obtain ⟨χ, h4, h5⟩ := group_mul_proj B hB (hle h2)
  have h6 := h5 0
  have h7 := l33_check_proj B hB j
  rw [h4, show zs 0 = 1 by simp [zs], one_smul, Matrix.smul_mul] at h6
  rw [h3, Matrix.smul_mul] at h7
  have h8 : c = c' := by
    have h9 : (c - c') • (l33_XZ (B.bin j) * B.proj 0) = 0 := by
      rw [sub_smul, h6, h7, sub_self]
    refine sub_eq_zero.mp ((smul_eq_zero.mp h9).resolve_right fun h10 => hV ?_)
    rw [← h6, h10, smul_zero]
  change B.check j ∈ stabGroup C
  rw [h3, ← h8]
  exact h2

/-- **The minimum depth depends only on the stabilizer group.** -/
theorem exactDepths_eq (hB : B.Commuting) (hC : C.Commuting) (h : SameGroup B C) (ℓ : ℕ) :
    exactDepths B ℓ = exactDepths C ℓ := by
  ext t
  constructor
  · rintro ⟨pos, c, h1, h2⟩
    obtain ⟨c', h3, h4, -⟩ := exact_transfer hB hC h c h1
    exact ⟨pos, c', h3, h4.trans h2⟩
  · rintro ⟨pos, c, h1, h2⟩
    obtain ⟨c', h3, h4, -⟩ := exact_transfer hC hB h.symm c h1
    exact ⟨pos, c', h3, h4.trans h2⟩

theorem Dmin_eq (hB : B.Commuting) (hC : C.Commuting) (h : SameGroup B C) (ℓ : ℕ) :
    Dmin B ℓ = Dmin C ℓ := by
  unfold Dmin
  rw [exactDepths_eq hB hC h]

/-- **Theorem 25 for a code given by any bounded generating list.**  The list `B` may be redundant;
the only assumptions are those of the paper: the operators commute and do not generate `-I`, each
has weight in `[1, w]`, at most `δ` of them act on each qubit, `k ≥ R n` and `d ≥ a n`. -/
theorem theorem_25_generators (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (B : PauliList D),
        B.Commuting → B.Valid → (∀ j, (bsupp (B.bin j)).Nonempty) → B.WeightLE w →
        B.IncidenceLE δ → R * Fintype.card D ≤ B.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ B.distance →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          (exactDepths B ℓ).Nonempty ∧
          c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ Dmin B ℓ ∧
          (Dmin B ℓ : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_25 R a hR ha w δ
  refine ⟨c₁, c₂, h1, h2, n₀, ?_⟩
  intro D _ _ B hB hV hne hw hδ hk hd hn ℓ hℓ
  obtain ⟨C, hC, hI, hg⟩ := exists_independent hB hV
  rw [exactDepths_eq hB hC hg, Dmin_eq hB hC hg]
  rw [k_eq hg] at hk
  rw [distance_eq hB hC hg] at hd
  exact h D C hC hI hk hd ⟨B, hg, hne, hw, hδ⟩ hn ℓ hℓ

end IntrinsicCost
