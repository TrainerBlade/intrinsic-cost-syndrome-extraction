import C3.New.Channels
import C3.New.CutFormulas

/-!
# The test on the reference input

Let `K β` be the Kraus operators of any measurement channel on the data that returns a syndrome `rep β`.  The normalized
reference input is `|Φ⟩ = 2^{-n/2} ∑_z |z⟩|z⟩`.

* `refOut` is the output on `Φ` with the syndrome register (`measOut_ref`); for a circuit it is `approxOut`.
* `idealTest` reads the syndrome `s` and then projects the data and their reference on `|Π̂_s⟩`.  `passProb` is the
  probability `W` that the output passes; `passProb_eq` is its value as an average over the branches.
* `fidelity_eq`, `fidelity_le_pass`: `F = (∑_s √(p_s q_s f_s))² ≤ W`.
* `pass_ge_dist`, `pass_ge_diamond`: `W ≥ 1 - ‖ρ - σ‖₁ / 2`, hence `W ≥ 1 - ε` at diamond distance `ε`.
* `overlap_le`, `pass_le_rank`: a branch whose operator has Schmidt rank at most `R` across `U` passes with probability at
  most `min (1, R / 2^χ)`.
-/

set_option linter.unusedSectionVars false

namespace C3

open Matrix IntrinsicCutCost IntrinsicCost.Upstream.Corollary39
open scoped ComplexOrder Kronecker

variable {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι]

/-- The normalized reference input `|Φ⟩⟨Φ|` on the data and an equal number of reference qubits. -/
noncomputable def refState (D : Type) [Fintype D] [DecidableEq D] :
    Matrix ((D → Fin 2) × (D → Fin 2)) ((D → Fin 2) × (D → Fin 2)) ℂ :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then ((2 : ℂ) ^ Fintype.card D)⁻¹ else 0

/-- The output on the reference input, with the syndrome in a classical register. -/
noncomputable def refOut (C : PauliList D) (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (rep : ι → Fin C.r → ZMod 2) :
    Matrix ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2))) ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2))) ℂ :=
  fun x y => if x.1 = y.1 then ((2 : ℂ) ^ Fintype.card D)⁻¹ *
    ∑ β ∈ Finset.univ.filter (fun β => rep β = x.1), vecOp (K β) x.2 * star (vecOp (K β) y.2) else 0

lemma refOut_circuit {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) : refOut C c.K c.report = approxOut C c := rfl

lemma refState_density : IsDensity (refState D) := by
  have h1 : refState D = (((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) •
      Matrix.vecMulVec (fun x : (D → Fin 2) × (D → Fin 2) => if x.1 = x.2 then (1 : ℂ) else 0)
        (star fun x : (D → Fin 2) × (D → Fin 2) => if x.1 = x.2 then (1 : ℂ) else 0) := by
    ext x y
    simp only [refState, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases h1 : x.1 = x.2 <;> by_cases h2 : y.1 = y.2 <;> simp [h1, h2]
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)
  · unfold Matrix.trace
    rw [Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, refState, and_self, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)

/-- `refOut` is the output of the channel for the reference input. -/
theorem measOut_ref (C : PauliList D) (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (rep : ι → Fin C.r → ZMod 2) :
    measOut K rep (refState D) = refOut C K rep := by
  have h : ∀ (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) (x y : (D → Fin 2) × (D → Fin 2)),
      ((M ⊗ₖ (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) * refState D *
        (M ⊗ₖ (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ))ᴴ) x y =
      ((2 : ℂ) ^ Fintype.card D)⁻¹ * (vecOp M x * star (vecOp M y)) := by
    intro M x y
    have e1 : ∀ z : (D → Fin 2) × (D → Fin 2),
        ((M ⊗ₖ (1 : Matrix (D → Fin 2) (D → Fin 2) ℂ)) * refState D) x z =
          if z.1 = z.2 then ((2 : ℂ) ^ Fintype.card D)⁻¹ * M x.1 x.2 else 0 := by
      intro z
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.2]
      · rw [Finset.sum_eq_single x.2]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, refState, true_and, if_true, mul_one, mul_ite, mul_zero]
          rw [mul_comm]
        · intro b _ hb
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg (Ne.symm hb), mul_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases h1 : x.2 = b
        · subst h1
          simp only [refState, ha, false_and, if_false, mul_zero]
        · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, if_neg h1, mul_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y.2]
    · rw [Finset.sum_eq_single y.2]
      · rw [e1, if_pos rfl, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, mul_assoc]
        rfl
      · intro b _ hb
        rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb), mul_zero, star_zero,
          mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : y.2 = b
      · subst h1
        rw [e1, if_neg ha, zero_mul]
      · rw [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_ne h1, mul_zero, star_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext x y
  unfold measOut refOut
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun β _ => if_congr Iff.rfl (h _ _ _) rfl

/-- The output of the ideal measurement on the reference input. -/
lemma refOut_ideal (C : PauliList D) : refOut C C.proj id = idealOut C := by
  ext x y
  unfold refOut idealOut
  refine if_congr Iff.rfl (congrArg _ ?_) rfl
  rw [Finset.sum_filter, Finset.sum_eq_single x.1]
  · exact if_pos rfl
  · intro b _ hb
    exact if_neg hb
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The fidelity for any family of Kraus operators -/

section Fidelity

variable (C : PauliList D) (K : ι → Matrix (D → Fin 2) (D → Fin 2) ℂ) (rep : ι → Fin C.r → ZMod 2)

/-- The output vector of a branch with its syndrome. -/
def branchVec (β : ι) : (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)) → ℂ :=
  fun x => if x.1 = rep β then vecOp (K β) x.2 else 0

lemma refOut_eq : refOut C K rep = ∑ β, ((((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) : ℂ) •
    Matrix.vecMulVec (branchVec C K rep β) (star (branchVec C K rep β)) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [refOut, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, branchVec, smul_eq_mul]
  push_cast
  by_cases h : x.1 = y.1
  · rw [if_pos h, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hb : rep β = x.1
    · rw [if_pos hb, if_pos hb.symm, if_pos (h.symm.trans hb.symm)]
    · rw [if_neg hb, if_neg (fun h' => hb h'.symm), zero_mul, mul_zero]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun β _ => ?_).symm
    by_cases hb : x.1 = rep β
    · rw [if_pos hb, if_neg (fun h' => h (hb.trans h'.symm)), star_zero, mul_zero, mul_zero]
    · rw [if_neg hb, zero_mul, mul_zero]

lemma u_dot_branch (s : Fin C.r → ZMod 2) (β : ι) :
    star (c39_u C s) ⬝ᵥ branchVec C K rep β = if rep β = s then c39_ip (C.proj s) (K β) else 0 := by
  unfold dotProduct
  have h : ∀ x : (Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)),
      (star (c39_u C s)) x * branchVec C K rep β x =
        (if x.1 = s then star (vecOp (C.proj s) x.2) else 0) * branchVec C K rep β x := by
    intro x
    simp only [Pi.star_apply, c39_u]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x), c39_dot_split C (branchVec C K rep β) s (fun p => star (vecOp (C.proj s) p))]
  unfold c39_ip branchVec
  by_cases hb : rep β = s
  · rw [if_pos hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_pos hb.symm]
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_neg (fun h => hb h.symm), mul_zero]

/-- The weight of the ideal state with syndrome `s` in the output, up to normalization. -/
noncomputable def sectorWeight (s : Fin C.r → ZMod 2) : ℝ := ∑ β, ‖star (c39_u C s) ⬝ᵥ branchVec C K rep β‖ ^ 2

lemma sectorWeight_nonneg (s : Fin C.r → ZMod 2) : 0 ≤ sectorWeight C K rep s :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fidelity_raw (hC : C.Commuting) (hI : C.Indep) : fidelity (refOut C K rep) (idealOut C) =
    (((2 : ℝ) ^ Fintype.card D)⁻¹ * ∑ s, Real.sqrt (sectorWeight C K rep s)) ^ 2 := by
  set w : ℝ := ((2 : ℝ) ^ Fintype.card D)⁻¹ with hwdef
  have hw : 0 ≤ w := by positivity
  set e : (Fin C.r → ZMod 2) → ℝ := fun s => Real.sqrt w / Real.sqrt (c39_n2 (c39_u C s)) with he
  have he0 : ∀ s, 0 ≤ e s := fun s => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : hsqrt (idealOut C) = ∑ s, ((e s : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [c39_ideal]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) (fun _ => w) (fun _ => hw)
  set d' : (Fin C.r → ZMod 2) → ℝ := fun s => e s * e s * w * sectorWeight C K rep s with hd'
  have hd'0 : ∀ s, 0 ≤ d' s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw) (sectorWeight_nonneg C K rep s)
  have h2 : hsqrt (idealOut C) * refOut C K rep * hsqrt (idealOut C) =
      ∑ s, ((d' s : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h1, refOut_eq]
    refine c39_sandwich (c39_u C) (branchVec C K rep) e w fun s s' β h => ?_
    rw [c39_star_dot (c39_u C s') (branchVec C K rep β), u_dot_branch, u_dot_branch]
    by_cases hb : rep β = s
    · rw [if_neg (fun h' => h (hb.symm.trans h')), star_zero, mul_zero]
    · rw [if_neg hb, zero_mul]
  have h3 : hsqrt (hsqrt (idealOut C) * refOut C K rep * hsqrt (idealOut C)) =
      ∑ s, ((Real.sqrt (d' s) / Real.sqrt (c39_n2 (c39_u C s)) : ℝ) : ℂ) •
        Matrix.vecMulVec (c39_u C s) (star (c39_u C s)) := by
    rw [h2]
    exact c39_sqrt_orth (c39_u C) (c39_u_orth C) d' hd'0
  unfold fidelity
  rw [h3, c39_trace_orth, ← Complex.ofReal_sum, Complex.ofReal_re]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hn := c39_n2_pos C hC hI s
  have hsn : 0 < Real.sqrt (c39_n2 (c39_u C s)) := Real.sqrt_pos.mpr hn
  have hsq : Real.sqrt (d' s) = e s * Real.sqrt w * Real.sqrt (sectorWeight C K rep s) := by
    simp only [hd']
    rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (he0 s) (he0 s)) hw), Real.sqrt_mul (mul_nonneg (he0 s) (he0 s)),
      Real.sqrt_mul_self (he0 s)]
  rw [hsq]
  simp only [he]
  have hww : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
  have hnn : Real.sqrt (c39_n2 (c39_u C s)) * Real.sqrt (c39_n2 (c39_u C s)) = c39_n2 (c39_u C s) :=
    Real.mul_self_sqrt hn.le
  field_simp
  simp only [Real.sq_sqrt hw, Real.sq_sqrt hn.le]
  ring

/-! ### The test -/

/-- The test of Appendix A: read the syndrome `s`, then project the data and their reference on `|Π̂_s⟩`. -/
noncomputable def idealTest : Matrix ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)))
    ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2))) ℂ :=
  ∑ s, (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec (c39_u C s) (star (c39_u C s))

/-- The probability `W` that the output on the reference input passes the test. -/
noncomputable def passProb : ℝ := (idealTest C * refOut C K rep).trace.re

/-- The probability of a branch on the reference input. -/
noncomputable def branchWeight (β : ι) : ℝ := c39_n2 (vecOp (K β)) / 2 ^ Fintype.card D

lemma branchWeight_nonneg (β : ι) : 0 ≤ branchWeight K β := div_nonneg (c39_n2_nonneg _) (by positivity)

lemma branchWeight_circuit {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}
    (c : HwCircuit G pos R) (β : c.FTraj) : branchWeight c.K β = trajProb c β := rfl

lemma branchWeight_sum (hK : ∑ β, (K β)ᴴ * K β = 1) : ∑ β, branchWeight K β = 1 := by
  have h1 : ∀ β, ((K β)ᴴ * K β).trace = ((c39_n2 (vecOp (K β)) : ℝ) : ℂ) := by
    intro β
    unfold Matrix.trace c39_n2
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.conj_mul', vecOp]
  have h2 := congrArg Matrix.trace hK
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin] at h2
  simp only [h1] at h2
  unfold branchWeight
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  have h3 := congrArg Complex.re h2
  rw [← Complex.ofReal_sum, Complex.ofReal_re, Complex.natCast_re] at h3
  rw [h3]
  push_cast
  rfl

lemma rank_one_trace {X : Type} [Fintype X] [DecidableEq X] (u k : X → ℂ) :
    (Matrix.vecMulVec u (star u) * Matrix.vecMulVec k (star k)).trace = ((‖star u ⬝ᵥ k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u (star k),
    c39_star_dot u k, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma idealTest_sq (hC : C.Commuting) (hI : C.Indep) : idealTest C * idealTest C = idealTest C := by
  unfold idealTest
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul_vecMulVec, c39_dot_self]
    have h1 : (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) * (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) * (c39_n2 (c39_u C s) : ℂ) =
        (((c39_n2 (c39_u C s))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have h2 := (c39_n2_pos C hC hI s).ne'
      field_simp
    ext x y
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [← h1]
    ring
  · intro t _ ht
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, c39_u_orth C s t (Ne.symm ht), zero_smul]
    ext x y
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The test is a projector, so `0 ≤ E ≤ 1`. -/
theorem idealTest_isTest (hC : C.Commuting) (hI : C.Indep) : IsTest (idealTest C) := by
  have h1 : (idealTest C).PosSemidef := Matrix.posSemidef_sum _ fun s _ =>
    (Matrix.posSemidef_vecMulVec_self_star _).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (c39_n2_nonneg (c39_u C s))))
  refine ⟨h1, ?_⟩
  have h2 : 1 - idealTest C = (1 - idealTest C)ᴴ * (1 - idealTest C) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1.1.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, idealTest_sq C hC hI, sub_self, sub_zero]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The ideal state with syndrome `s` has the squared norm `2^k` before normalization. -/
lemma u_norm (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) : c39_n2 (c39_u C s) = 2 ^ C.k := by
  have h1 : (C.proj s).trace = 2 ^ C.k := (projector_schmidt C hC hI s ∅).1
  rw [c39_n2_u, c39_n2_proj C hC, h1]
  norm_cast

/-- The probability of the test, sorted by syndromes: `W = ∑_s q_s f_s`. -/
lemma passProb_raw : passProb C K rep =
    ∑ s, (c39_n2 (c39_u C s))⁻¹ * ((2 : ℝ) ^ Fintype.card D)⁻¹ * sectorWeight C K rep s := by
  unfold passProb idealTest
  rw [refOut_eq, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  unfold sectorWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, rank_one_trace, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The squared overlap of the normalized output of a branch with the ideal state of the syndrome that it returns. -/
noncomputable def overlap (β : ι) : ℝ :=
  ‖c39_ip (C.proj (rep β)) (K β)‖ ^ 2 / (c39_n2 (vecOp (C.proj (rep β))) * c39_n2 (vecOp (K β)))

lemma overlap_nonneg (β : ι) : 0 ≤ overlap C K rep β :=
  div_nonneg (sq_nonneg _) (mul_nonneg (c39_n2_nonneg _) (c39_n2_nonneg _))

lemma overlap_le_one (β : ι) : overlap C K rep β ≤ 1 :=
  div_le_one_of_le₀ (c39_ip_cs _ _) (mul_nonneg (c39_n2_nonneg _) (c39_n2_nonneg _))

/-- The part of the test probability that comes from the branches with syndrome `s`. -/
lemma passProb_sector (s : Fin C.r → ZMod 2) :
    (c39_n2 (c39_u C s))⁻¹ * ((2 : ℝ) ^ Fintype.card D)⁻¹ * sectorWeight C K rep s =
      ∑ β ∈ Finset.univ.filter (fun β => rep β = s), branchWeight K β * overlap C K rep β := by
  unfold sectorWeight
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [u_dot_branch]
  by_cases hb : rep β = s
  · rw [if_pos hb, if_pos hb]
    unfold branchWeight overlap
    rw [hb, c39_n2_u]
    by_cases h0 : c39_n2 (vecOp (K β)) = 0
    · have h2 : ‖c39_ip (C.proj s) (K β)‖ ^ 2 = 0 := by
        have h3 := c39_ip_cs (C.proj s) (K β)
        rw [h0, mul_zero] at h3
        exact le_antisymm h3 (sq_nonneg _)
      rw [h2, h0]
      simp
    · field_simp
  · rw [if_neg hb, if_neg hb, norm_zero]
    ring

/-- **The probability of the test is the average overlap of the branches.** -/
theorem passProb_eq : passProb C K rep = ∑ β, branchWeight K β * overlap C K rep β := by
  rw [passProb_raw]
  simp only [passProb_sector]
  exact Finset.sum_fiberwise Finset.univ rep fun β => branchWeight K β * overlap C K rep β

lemma ideal_prob (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) :
    ((2 : ℝ) ^ Fintype.card D)⁻¹ * c39_n2 (c39_u C s) = ((2 : ℝ) ^ C.r)⁻¹ := by
  rw [u_norm C hC hI, ← IntrinsicCost.Upstream.Lemma33.l33_k_add C hC hI, pow_add]
  field_simp

/-- **The fidelity on the reference input** is `(∑_s √(p_s q_s f_s))²` with `p_s = 2^{-r}` and `q_s f_s` the part of the
test probability that comes from the branches with syndrome `s`. -/
theorem fidelity_eq (hC : C.Commuting) (hI : C.Indep) : fidelity (refOut C K rep) (idealOut C) =
    (∑ s, Real.sqrt (((2 : ℝ) ^ C.r)⁻¹ *
      ∑ β ∈ Finset.univ.filter (fun β => rep β = s), branchWeight K β * overlap C K rep β)) ^ 2 := by
  rw [fidelity_raw C K rep hC hI, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hn := c39_n2_pos C hC hI s
  have hw : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card D)⁻¹ := by positivity
  rw [← passProb_sector C K rep s, ← ideal_prob C hC hI s]
  have h1 : ((2 : ℝ) ^ Fintype.card D)⁻¹ * c39_n2 (c39_u C s) *
      ((c39_n2 (c39_u C s))⁻¹ * ((2 : ℝ) ^ Fintype.card D)⁻¹ * sectorWeight C K rep s) =
      (((2 : ℝ) ^ Fintype.card D)⁻¹ * ((2 : ℝ) ^ Fintype.card D)⁻¹) * sectorWeight C K rep s := by
    field_simp
  rw [h1, Real.sqrt_mul (mul_nonneg hw hw), Real.sqrt_mul_self hw]

/-- **The squared fidelity is at most the probability of the test.** -/
theorem fidelity_le_pass (hC : C.Commuting) (hI : C.Indep) :
    fidelity (refOut C K rep) (idealOut C) ≤ passProb C K rep := by
  rw [fidelity_eq C K rep hC hI, passProb_eq]
  have h0 : ∀ s, 0 ≤ ∑ β ∈ Finset.univ.filter (fun β => rep β = s), branchWeight K β * overlap C K rep β := fun s =>
    Finset.sum_nonneg fun β _ => mul_nonneg (branchWeight_nonneg K β) (overlap_nonneg C K rep β)
  have hr : (0 : ℝ) ≤ ((2 : ℝ) ^ C.r)⁻¹ := by positivity
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin C.r → ZMod 2 => Real.sqrt (((2 : ℝ) ^ C.r)⁻¹))
    (fun s => Real.sqrt (∑ β ∈ Finset.univ.filter (fun β => rep β = s), branchWeight K β * overlap C K rep β))
  simp only [← Real.sqrt_mul hr] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [Real.sq_sqrt hr, Real.sq_sqrt (h0 _)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_fiberwise]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), one_mul]

/-- The ideal measurement passes the test with certainty. -/
lemma passProb_ideal (hC : C.Commuting) (hI : C.Indep) : passProb C C.proj id = 1 := by
  rw [passProb_eq]
  have h1 : ∀ s, overlap C C.proj id s = 1 := by
    intro s
    have h2 : c39_ip (C.proj s) (C.proj s) = ((c39_n2 (vecOp (C.proj s)) : ℝ) : ℂ) := c39_dot_self _
    have h3 : 0 < c39_n2 (vecOp (C.proj s)) := by
      rw [← c39_n2_u]
      exact c39_n2_pos C hC hI s
    unfold overlap
    rw [show C.proj (id s) = C.proj s from rfl, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    exact div_self (mul_pos h3 h3).ne'
  simp only [h1, mul_one]
  refine branchWeight_sum C.proj ?_
  simp only [t35_proj_herm C hC, r36_proj_idem C hC]
  exact r36_proj_sum C

/-- **The trace distance on the reference input bounds the test probability.** -/
theorem pass_ge_dist (hC : C.Commuting) (hI : C.Indep) (hK : ∑ β, (K β)ᴴ * K β = 1) :
    1 - traceNorm (refOut C K rep - idealOut C) / 2 ≤ passProb C K rep := by
  have hP : ∑ s, (C.proj s)ᴴ * C.proj s = 1 := by
    simp only [t35_proj_herm C hC, r36_proj_idem C hC]
    exact r36_proj_sum C
  have h1 : IsDensity (refOut C K rep) := measOut_ref C K rep ▸ measOut_density hK rep refState_density
  have h2 : IsDensity (refOut C C.proj id) := measOut_ref C C.proj id ▸ measOut_density hP id refState_density
  have h3 := trace_distance_test h2 h1 (idealTest_isTest C hC hI)
  have h4 : (idealTest C * refOut C C.proj id).trace.re = 1 := passProb_ideal C hC hI
  rw [h4, refOut_ideal, ← neg_sub (refOut C K rep) (idealOut C), traceNorm_neg] at h3
  unfold passProb
  linarith

/-- **A guarantee in diamond distance bounds the test probability directly.** -/
theorem pass_ge_diamond (hC : C.Commuting) (hI : C.Indep) (hK : ∑ β, (K β)ᴴ * K β = 1) {ε : ℝ}
    (h : diamondDist K rep C.proj id ≤ ε) : 1 - ε ≤ passProb C K rep := by
  have hP : ∑ s, (C.proj s)ᴴ * C.proj s = 1 := by
    simp only [t35_proj_herm C hC, r36_proj_idem C hC]
    exact r36_proj_sum C
  have h1 := (le_diamond (rep := rep) (rep' := id) hK hP (refState_density (D := D))).trans h
  rw [measOut_ref, measOut_ref, refOut_ideal] at h1
  have h2 := pass_ge_dist C K rep hC hI hK
  linarith

/-! ### Branches of low Schmidt rank -/

/-- **A branch of Schmidt rank `R` across `U` has squared overlap at most `R / 2^χ` with the ideal state.** -/
theorem overlap_le (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (β : ι) {R : ℕ}
    (hR : (cutMatrix U (vecOp (K β))).rank ≤ R) :
    overlap C K rep β ≤ R / 2 ^ chi C.space (U : Set D) := by
  set s := rep β with hs
  set M' := cutMatrix U (vecOp (K β)) with hM'
  obtain ⟨u, v, huv⟩ := exists_sum_vecMulVec M'
  have h34 := lemma_3_4 C hC hI s U
  simp only [] at h34
  obtain ⟨hRR, -, -⟩ := h34
  set t : ℝ := (C.proj s).trace.re with ht
  have htn : t = c39_n2 (vecOp (C.proj s)) := (c39_n2_proj C hC s).symm
  have htpos : 0 < t := by
    rw [htn, ← c39_n2_u]
    exact c39_n2_pos C hC hI s
  set σ : ℂ := ((Real.sqrt t : ℝ) : ℂ)⁻¹ with hσ
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
  set M := cutMatrix U (fun p => σ * vecOp (C.proj s) p) with hM
  have hRR' : (M * Mᴴ) * (M * Mᴴ) = ((((2 : ℝ) ^ chi C.space (U : Set D))⁻¹ : ℝ) : ℂ) • (M * Mᴴ) := by
    rw [hRR]; push_cast; rfl
  have hGS := c39_GS M (((2 : ℝ) ^ chi C.space (U : Set D))⁻¹) (by positivity) hRR' M'.rank u v
  have hentry : ∀ i j, ∑ k, u k i * v k j = M' i j := by
    intro i j
    conv_rhs => rw [huv]
    rw [Matrix.sum_apply]
    rfl
  simp only [hentry] at hGS
  have hip : c39_ip (C.proj s) (K β) = ((Real.sqrt t : ℝ) : ℂ) * ∑ i, ∑ j, star (M i j) * M' i j := by
    rw [c39_ip_cut U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hM, cutMatrix, star_mul', hσ, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    rfl
  have hn2 : c39_n2 (vecOp (K β)) = ∑ i, ∑ j, ‖M' i j‖ ^ 2 := c39_n2_cut U (K β)
  unfold overlap
  rw [← hs, ← htn, hip, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq, Real.sq_sqrt htpos.le]
  have hN := c39_n2_nonneg (vecOp (K β))
  rcases eq_or_lt_of_le hN with h0 | h0
  · rw [← h0, mul_zero, div_zero]
    positivity
  · rw [mul_div_mul_left _ _ htpos.ne', div_le_iff₀ h0, hn2]
    refine hGS.trans ?_
    have h5 : (M'.rank : ℝ) ≤ R := by exact_mod_cast hR
    have h6 : 0 ≤ ∑ i, ∑ j, ‖M' i j‖ ^ 2 := hn2 ▸ hN
    rw [div_eq_mul_inv, mul_comm (R : ℝ)]
    gcongr

/-- **The bound on the test probability** by the Schmidt ranks of the branches with nonzero operator. -/
theorem pass_le_rank (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (R : ι → ℕ)
    (hR : ∀ β, K β ≠ 0 → (cutMatrix U (vecOp (K β))).rank ≤ R β) :
    passProb C K rep ≤ ∑ β, branchWeight K β * min 1 ((R β : ℝ) / 2 ^ chi C.space (U : Set D)) := by
  rw [passProb_eq]
  refine Finset.sum_le_sum fun β _ => ?_
  by_cases h0 : K β = 0
  · have h1 : branchWeight K β = 0 := by
      unfold branchWeight c39_n2
      rw [h0]
      simp [vecOp]
    rw [h1, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (le_min (overlap_le_one C K rep β) (overlap_le C K rep hC hI U β (hR β h0)))
      (branchWeight_nonneg K β)

/-- If every branch has Schmidt rank at most `R`, the test probability is at most `min (1, R / 2^χ)`. -/
theorem pass_le_uniform (hC : C.Commuting) (hI : C.Indep) (hK : ∑ β, (K β)ᴴ * K β = 1) (U : Finset D) (R : ℕ)
    (hR : ∀ β, K β ≠ 0 → (cutMatrix U (vecOp (K β))).rank ≤ R) :
    passProb C K rep ≤ min 1 ((R : ℝ) / 2 ^ chi C.space (U : Set D)) := by
  refine (pass_le_rank C K rep hC hI U (fun _ => R) hR).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, branchWeight_sum K hK, one_mul]

/-- **The tail bound.**  If the test probability is at least `α` and `0 ≤ θ < 1`, the branches with `θ ≤ m β`, where
`m β` bounds the overlap, have total probability at least `(α - θ) / (1 - θ)`. -/
theorem tail_bound (hK : ∑ β, (K β)ᴴ * K β = 1) (m : ι → ℝ)
    (hW : passProb C K rep ≤ ∑ β, branchWeight K β * min 1 (m β)) {α θ : ℝ} (hα : α ≤ passProb C K rep)
    (hθ : θ < 1) : (α - θ) / (1 - θ) ≤ ∑ β ∈ Finset.univ.filter (fun β => θ ≤ m β), branchWeight K β := by
  classical
  have hq := branchWeight_sum K hK
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β => θ ≤ m β)] at hq hW
  have h1 : ∑ β ∈ Finset.univ.filter (fun β => θ ≤ m β), branchWeight K β * min 1 (m β) ≤
      ∑ β ∈ Finset.univ.filter (fun β => θ ≤ m β), branchWeight K β :=
    Finset.sum_le_sum fun β _ => mul_le_of_le_one_right (branchWeight_nonneg K β) (min_le_left _ _)
  have h2 : ∑ β ∈ Finset.univ.filter (fun β => ¬ θ ≤ m β), branchWeight K β * min 1 (m β) ≤
      ∑ β ∈ Finset.univ.filter (fun β => ¬ θ ≤ m β), branchWeight K β * θ :=
    Finset.sum_le_sum fun β hβ => mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (not_le.mp (Finset.mem_filter.mp hβ).2).le) (branchWeight_nonneg K β)
  rw [← Finset.sum_mul] at h2
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Fidelity

end C3
