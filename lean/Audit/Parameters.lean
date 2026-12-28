import Mathlib
import IntrinsicCost.Main.Theorem25

/-!
# The parameters `n, k, d` and the grid of the formal model are the usual ones

The upstream definitions describe a code by a list of signed Pauli checks.  These lemmas compare
the resulting parameters with the textbook ones.

* `trace_proj_zero`: the projector `Π₀` onto the code space has trace `2 ^ k`, so `k` is the number
  of logical qubits.
* `distance_eq_symplectic`: `distance` is the minimum weight of a Pauli operator that commutes with
  every check and does not belong, up to a phase, to the stabilizer group.
* `distance_le_card`: the distance of a code with `k > 0` is at most `n`, in particular finite.
* `gridGraph_adj_iff`: two sites of `gridGraph a b` are adjacent exactly when they are neighbours in
  a row or in a column.
-/

namespace IntrinsicCost.Audit

open IntrinsicCutCost Matrix

section Parameters

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The code space has dimension `2 ^ k`. -/
theorem trace_proj_zero {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) :
    (C.proj 0).trace = (2 : ℂ) ^ C.k ∧ C.proj 0 * C.proj 0 = C.proj 0 ∧
      (C.proj 0)ᴴ = C.proj 0 ∧ C.k + C.r = Fintype.card D :=
  ⟨Upstream.Lemma33.l33_trace_proj C hC hI, Upstream.Lemma33.l33_proj0_sq C hC,
    Upstream.Lemma33.l33_proj0_herm C hC, Upstream.Lemma33.l33_k_add C hC hI⟩

/-- A logical operator in the sense of `PauliList.IsLogical` commutes with every check. -/
lemma symp_of_isLogical {C : PauliList D} (hC : C.Commuting) {v : BinVec D} (hv : C.IsLogical v)
    (j : Fin C.r) : symp v (C.bin j) = 0 := by
  rcases zmod2_cases (symp v (C.bin j)) with h | h
  · exact h
  · refine absurd ⟨(0 : ℂ), ?_⟩ hv.2
    have h1 : pauliOp v * C.check j = -(C.check j * pauliOp v) := by
      unfold PauliList.check
      rw [Matrix.mul_smul, pauliOp_anticomm _ _ h, smul_neg, Matrix.smul_mul]
    have h2 : C.proj 0 * pauliOp v * C.proj 0 = -(C.proj 0 * pauliOp v * C.proj 0) := by
      calc C.proj 0 * pauliOp v * C.proj 0
          = C.proj 0 * pauliOp v * (C.check j * C.proj 0) := by
            rw [Upstream.Lemma33.l33_check_proj C hC j]
        _ = C.proj 0 * (pauliOp v * C.check j) * C.proj 0 := by simp only [Matrix.mul_assoc]
        _ = -(C.proj 0 * C.check j * pauliOp v * C.proj 0) := by
            rw [h1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = _ := by rw [Upstream.Lemma33.l33_proj_check C hC j]
    rw [zero_smul]
    have h3 : (2 : ℂ) • (C.proj 0 * pauliOp v * C.proj 0) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h2]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- A stabilizer element acts as a scalar on the code space. -/
lemma scalar_of_mem_space {C : PauliList D} (hC : C.Commuting) {v : BinVec D} (hv : v ∈ C.space) :
    ∃ c : ℂ, pauliOp v * C.proj 0 = c • C.proj 0 := by
  unfold PauliList.space at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    have h1 := Upstream.Lemma33.l33_check_proj C hC j
    unfold PauliList.check at h1
    rw [Matrix.smul_mul] at h1
    split_ifs at h1 with h2
    · refine ⟨-1, ?_⟩
      rw [neg_one_smul] at h1 ⊢
      rw [← neg_eq_iff_eq_neg]
      exact h1
    · refine ⟨1, ?_⟩
      rwa [one_smul] at h1 ⊢
  | zero =>
    refine ⟨Upstream.Lemma33.l33_th (0 : BinVec D), ?_⟩
    rw [Upstream.Lemma33.l33_pauliOp_eq, Upstream.Lemma33.l33_XZ_zero, Matrix.smul_mul,
      Matrix.one_mul]
  | add x y _ _ hx hy =>
    obtain ⟨c, h1⟩ := hx
    obtain ⟨c', h2⟩ := hy
    -- `P(x + y)` is a multiple of `P(x) P(y)`
    obtain ⟨z, h3⟩ : ∃ z : ℂ, pauliOp (x + y) = z • (pauliOp x * pauliOp y) := by
      have ha := Upstream.Lemma33.l33_th_ne x
      have hb := Upstream.Lemma33.l33_th_ne y
      have hs : Upstream.Lemma33.l33_sg (Upstream.Lemma33.l33_sv x y) ≠ 0 := by
        unfold Upstream.Lemma33.l33_sg
        split_ifs <;> norm_num
      refine ⟨Upstream.Lemma33.l33_th (x + y) * (Upstream.Lemma33.l33_th x *
        Upstream.Lemma33.l33_th y * Upstream.Lemma33.l33_sg (Upstream.Lemma33.l33_sv x y))⁻¹, ?_⟩
      rw [Upstream.Lemma33.l33_pauliOp_eq, Upstream.Lemma33.l33_pauliOp_eq,
        Upstream.Lemma33.l33_pauliOp_eq, Matrix.smul_mul, Matrix.mul_smul,
        Upstream.Lemma33.l33_XZ_mul, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    refine ⟨z * (c' * c), ?_⟩
    rw [h3, Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, h1, smul_smul, smul_smul,
      mul_assoc]
  | smul b x _ hx =>
    rcases zmod2_cases b with rfl | rfl
    · refine ⟨Upstream.Lemma33.l33_th (0 : BinVec D), ?_⟩
      rw [zero_smul, Upstream.Lemma33.l33_pauliOp_eq, Upstream.Lemma33.l33_XZ_zero,
        Matrix.smul_mul, Matrix.one_mul]
    · rwa [one_smul]

/-- For a commuting independent list, the logical operators of the formal model are the Pauli
operators in the normalizer that do not belong to the stabilizer group up to a phase. -/
theorem isLogical_iff {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) (v : BinVec D) :
    C.IsLogical v ↔ (∀ j, symp v (C.bin j) = 0) ∧ v ∉ C.space := by
  have hP := Upstream.Lemma33.l33_proj0_sq C hC
  constructor
  · intro h
    refine ⟨symp_of_isLogical hC h, fun hmem => h.2 ?_⟩
    obtain ⟨c, h1⟩ := scalar_of_mem_space hC hmem
    exact ⟨c, by rw [Matrix.mul_assoc, h1, Matrix.mul_smul, hP]⟩
  · rintro ⟨h1, h2⟩
    have hcomm := Upstream.Lemma33.l33_pauli_comm_proj C v h1
    have h3 : C.proj 0 * pauliOp v * C.proj 0 = C.proj 0 * pauliOp v := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP]
    refine ⟨by rw [h3, hcomm], ?_⟩
    rintro ⟨c, h4⟩
    rw [h3] at h4
    have h5 := congrArg Matrix.trace h4
    rw [Upstream.Lemma33.l33_trace_proj_pauli_out C v h2, Matrix.trace_smul,
      Upstream.Lemma33.l33_trace_proj C hC hI, smul_eq_mul] at h5
    have h6 : c = 0 := by
      rcases mul_eq_zero.mp h5.symm with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ two_ne_zero)
    rw [h6, zero_smul] at h4
    have h7 : C.proj 0 = 0 := by
      calc C.proj 0 = C.proj 0 * (pauliOp v * pauliOp v) := by
            rw [Upstream.Lemma33.l33_pauliOp_sq, Matrix.mul_one]
        _ = 0 := by rw [← Matrix.mul_assoc, h4, Matrix.zero_mul]
    have h8 := Upstream.Lemma33.l33_trace_proj C hC hI
    rw [h7, Matrix.trace_zero] at h8
    exact pow_ne_zero _ two_ne_zero h8.symm

/-- **The formal distance is the usual one**: the minimum weight of a Pauli operator that commutes
with every check but does not belong, up to a phase, to the stabilizer group. -/
theorem distance_eq_symplectic {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) :
    C.distance = ⨅ (v : BinVec D) (_ : (∀ j, symp v (C.bin j) = 0) ∧ v ∉ C.space),
      ((bsupp v).card : ℕ∞) := by
  unfold PauliList.distance
  exact iInf_congr fun v => iInf_congr_Prop (isLogical_iff hC hI v) fun _ => rfl

/-- The distance of a code with at least one logical qubit is finite and at most `n`. -/
theorem distance_le_card {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) (hk : 0 < C.k) :
    C.distance ≤ Fintype.card D := by
  by_contra h
  rw [not_le] at h
  have h1 := k_le_sum_chi_prefix C hC hI 1 (fun j => if j = 0 then ∅ else Finset.univ)
    (by
      intro i j hij
      by_cases hi : i = 0
      · simp [hi]
      · have hj : j ≠ 0 := by omega
        simp [hi, hj])
    (if_pos rfl) (if_neg one_ne_zero) (fun j _ => by
      refine lt_of_le_of_lt ?_ h
      exact_mod_cast (Finset.card_le_univ _))
  rw [Finset.Ico_self, Finset.sum_empty] at h1
  omega

end Parameters

/-- The grid is the usual nearest-neighbour grid. -/
theorem gridGraph_adj_iff {a b : ℕ} (u v : Fin a × Fin b) :
    (gridGraph a b).Adj u v ↔
      (u.2 = v.2 ∧ ((u.1 : ℕ) + 1 = v.1 ∨ (v.1 : ℕ) + 1 = u.1)) ∨
        (u.1 = v.1 ∧ ((u.2 : ℕ) + 1 = v.2 ∨ (v.2 : ℕ) + 1 = u.2)) := by
  unfold gridGraph
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  tauto

end IntrinsicCost.Audit
