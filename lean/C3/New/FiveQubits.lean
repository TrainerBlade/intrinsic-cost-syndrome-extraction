import C3.New.Readout
import C3.New.ParityExact

/-!
# The five-qubit example of the introduction

`t` data qubits `ℓ₁, …, ℓ_t` on the left and one data qubit `r` on the right carry the parities `S_i = Z_{ℓ_i} Z_r`.  The paper has
`t = 4`; `r` is the data qubit `0` and `ℓ_i` the data qubit `i`.

* `conf s b`: the two complementary bit strings with the parities `s`.
* `ideal_plus`, `read_plus`: on `|+⟩^{⊗(t+1)}`, the ideal measurement leaves the superposition of these two bit strings and the readout
  their mixture, both with probability `2^{-t}` for each syndrome.
* `flip_test`: the measurement of `X^{⊗(t+1)}` returns `+1` with certainty on the superposition and with probability `1/2` on the mixture.
* `space_dim`, `read_logical`: every eigenspace is one logical qubit, and the readout measures a logical `Z` operator.
* `shared_after`: after every outcome of the ideal measurement, the two sides share the entanglement of one Bell pair.
* `onePair`: the protocol with one Bell pair, a CZ gate on each side and three local parities.
* `read_optimal`: the readout has diamond distance `1/2`, the smallest value without entanglement.
-/

set_option linter.unusedSectionVars false

namespace C3.Generators

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc C3.TwoParty C3.Parity
open scoped ComplexOrder

variable {t : ℕ}

/-! ### Two bit strings for every syndrome -/

/-- An element of `𝔽₂` as a bit. -/
def ob (a : ZMod 2) : Fin 2 := if a = 1 then 1 else 0

lemma bt_ob (a : ZMod 2) : bt (ob a) = a := by
  revert a
  decide

/-- The bit string with the parities `s` and the value `b` at `r`. -/
def conf (s : Fin t → ZMod 2) (b : Fin 2) : Fin (t + 1) → Fin 2 := Fin.cases b fun i => ob (s i) + b

lemma conf_zero (s : Fin t → ZMod 2) (b : Fin 2) : conf s b 0 = b := rfl

lemma conf_succ (s : Fin t → ZMod 2) (b : Fin 2) (i : Fin t) : conf s b i.succ = ob (s i) + b := rfl

lemma par_given (z : Fin (t + 1) → Fin 2) (i : Fin t) : par (givenH t) z i = bt (z 0) + bt (z i.succ) := dt_given i z

/-- The parities of a bit string determine it up to the value at `r`. -/
lemma par_iff (z : Fin (t + 1) → Fin 2) (s : Fin t → ZMod 2) : par (givenH t) z = s ↔ z = conf s (z 0) := by
  have h1 : ∀ (a b : Fin 2) (c : ZMod 2), bt a + bt b = c ↔ b = ob c + a := by decide
  constructor
  · intro h
    funext q
    refine Fin.cases rfl (fun i => ?_) q
    rw [conf_succ]
    exact (h1 _ _ _).mp ((par_given z i).symm.trans (congrFun h i))
  · intro h
    funext i
    rw [par_given]
    exact (h1 _ _ _).mpr (congrFun h i.succ)

lemma par_conf (s : Fin t → ZMod 2) (b : Fin 2) : par (givenH t) (conf s b) = s := (par_iff _ s).mpr rfl

/-- The two bit strings with the same parities are complementary. -/
lemma conf_compl (s : Fin t → ZMod 2) (b : Fin 2) (q : Fin (t + 1)) : conf s (b + 1) q = conf s b q + 1 := by
  refine Fin.cases rfl (fun i => ?_) q
  rw [conf_succ, conf_succ, add_assoc]

lemma conf_injective (s : Fin t → ZMod 2) : Function.Injective (conf s) := fun _ _ h => congrFun h 0

/-- **Exactly two complementary bit strings** are compatible with any parities, and the readout reveals which of the two occurred. -/
theorem two_strings (z z' : Fin (t + 1) → Fin 2) : par (givenH t) z = par (givenH t) z' ↔ z' = z ∨ z' = fun q => z q + 1 := by
  constructor
  · intro h
    have h1 := (par_iff z _).mp h
    have h2 := (par_iff z' _).mp rfl
    have h3 : ∀ a b : Fin 2, a = b ∨ a = b + 1 := by decide
    rcases h3 (z' 0) (z 0) with h4 | h4
    · left
      rw [h2, h1, h4]
    · right
      funext q
      rw [h2, h4, conf_compl]
      exact congrArg (· + 1) (congrFun h1 q).symm
  · rintro (rfl | rfl)
    · rfl
    · funext i
      rw [par_given, par_given]
      have h3 : ∀ a b : Fin 2, bt a + bt b = bt (a + 1) + bt (b + 1) := by decide
      exact h3 _ _

/-- The two bit strings with the parities `s`. -/
def fibre (s : Fin t → ZMod 2) : Fin 2 ≃ {z : Fin (t + 1) → Fin 2 // par (givenH t) z = s} where
  toFun b := ⟨conf s b, par_conf s b⟩
  invFun z := z.1 0
  left_inv _ := rfl
  right_inv z := Subtype.ext ((par_iff z.1 s).mp z.2).symm

lemma fibre_card (s : Fin t → ZMod 2) : Fintype.card {z : Fin (t + 1) → Fin 2 // par (givenH t) z = s} = 2 :=
  (Fintype.card_congr (fibre s).symm).trans (Fintype.card_fin 2)

/-! ### The plus state -/

/-- The state `|+⟩` on every data qubit. -/
noncomputable def plusV (t : ℕ) : (Fin (t + 1) → Fin 2) → ℂ := fun _ => rt ^ (t + 1)

/-- The superposition `(|z⟩ + |z̄⟩)/√2` of the two bit strings with the parities `s`; for `s = 0`, these are `0…0` and `1…1`. -/
noncomputable def cat (s : Fin t → ZMod 2) : (Fin (t + 1) → Fin 2) → ℂ :=
  fun x => rt * ((if x = conf s 0 then 1 else 0) + if x = conf s 1 then 1 else 0)

/-- The density matrix of a vector. -/
noncomputable def pure {n : Type} (v : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec v (star v)

/-- The equal mixture of the two bit strings. -/
noncomputable def mixture (s : Fin t → ZMod 2) : Matrix (Fin (t + 1) → Fin 2) (Fin (t + 1) → Fin 2) ℂ :=
  (1 / 2 : ℂ) • ketbra (conf s 0) + (1 / 2 : ℂ) • ketbra (conf s 1)

lemma cat_eq (s : Fin t → ZMod 2) (x : Fin (t + 1) → Fin 2) : cat s x = if par (givenH t) x = s then rt else 0 := by
  unfold cat
  by_cases h : par (givenH t) x = s
  · rw [if_pos h]
    have h1 := (par_iff x s).mp h
    have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases h2 (x 0) with h3 | h3
    · rw [h3] at h1
      rw [if_pos h1, if_neg fun h4 => zero_ne_one (conf_injective s (h1.symm.trans h4)), add_zero, mul_one]
    · rw [h3] at h1
      rw [if_pos h1, if_neg fun h4 => zero_ne_one (conf_injective s (h4.symm.trans h1)), zero_add, mul_one]
  · rw [if_neg h, if_neg fun h4 : x = conf s 0 => h (by rw [h4]; exact par_conf s 0),
      if_neg fun h4 : x = conf s 1 => h (by rw [h4]; exact par_conf s 1), add_zero, mul_zero]

/-- For the trivial syndrome, the two bit strings are `0…0` and `1…1`. -/
lemma conf_trivial : conf (0 : Fin t → ZMod 2) 0 = 0 ∧ conf (0 : Fin t → ZMod 2) 1 = 1 := by
  constructor
  · funext q
    refine Fin.cases rfl (fun i => ?_) q
    rfl
  · funext q
    refine Fin.cases rfl (fun i => ?_) q
    rfl

lemma cat_zero : cat (0 : Fin t → ZMod 2) = fun x => rt * ((if x = 0 then 1 else 0) + if x = 1 then 1 else 0) := by
  unfold cat
  rw [conf_trivial.1, conf_trivial.2]

lemma mixture_zero : mixture (0 : Fin t → ZMod 2) = (1 / 2 : ℂ) • ketbra 0 + (1 / 2 : ℂ) • ketbra 1 := by
  unfold mixture
  rw [conf_trivial.1, conf_trivial.2]

lemma rt_pow_sq (n : ℕ) : rt ^ n * rt ^ n = (1 / 2 : ℂ) ^ n := by rw [← mul_pow, rt_sq]

lemma plus_norm : ∑ x, ‖plusV t x‖ ^ 2 = 1 := by
  have h1 : ∀ x, ‖plusV t x‖ ^ 2 = ((2 : ℝ) ^ (t + 1))⁻¹ := by
    intro x
    unfold plusV rt
    rw [norm_pow, ← pow_mul, mul_comm (t + 1) 2, pow_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  simp only [h1]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- **The ideal measurement of the plus state.**  Every syndrome has probability `2^{-t}` and leaves the superposition. -/
theorem ideal_plus (s : Fin t → ZMod 2) :
    (zChecks (givenH t)).proj s * pure (plusV t) * (zChecks (givenH t)).proj s = ((1 / 2 : ℂ) ^ t) • pure (cat s) := by
  rw [zProj]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  unfold pure
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.star_apply, cat_eq, cat_eq, smul_eq_mul]
  have h2 : ∀ x, (∀ j, dt (mb (givenH t j)) x = s j) ↔ par (givenH t) x = s := fun x => ⟨fun h => funext h, fun h j => congrFun h j⟩
  have h3 : plusV t x * star (plusV t y) = (1 / 2 : ℂ) ^ t * (rt * star rt) := by
    unfold plusV
    rw [star_pow, rt_star, rt_pow_sq, rt_sq, pow_succ]
  by_cases hx : par (givenH t) x = s
  · by_cases hy : par (givenH t) y = s
    · rw [if_pos ((h2 x).mpr hx), if_pos ((h2 y).mpr hy), if_pos hx, if_pos hy, one_mul, mul_one, h3]
    · rw [if_neg fun h => hy ((h2 y).mp h), if_neg hy, star_zero, mul_zero, mul_zero, mul_zero]
  · rw [if_neg fun h => hx ((h2 x).mp h), if_neg hx, zero_mul, zero_mul, zero_mul, mul_zero]

lemma read_plus_sum (s : Fin t → ZMod 2) :
    ∑ z : {z : Fin (t + 1) → Fin 2 // par (givenH t) z = s}, ketbra z.1 * pure (plusV t) * ketbra z.1 = ((1 / 2 : ℂ) ^ t) • mixture s := by
  rw [← Equiv.sum_comp (fibre s) fun z => ketbra z.1 * pure (plusV t) * ketbra z.1, Fin.sum_univ_two]
  have h1 : ∀ z : Fin (t + 1) → Fin 2, ketbra z * pure (plusV t) * ketbra z = ((1 / 2 : ℂ) ^ t) • ((1 / 2 : ℂ) • ketbra z) := by
    intro z
    ext x y
    rw [ketbra_mul, Matrix.smul_apply, Matrix.smul_apply]
    unfold pure ketbra
    rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.diagonal_apply]
    unfold plusV
    rw [star_pow, rt_star, rt_pow_sq, pow_succ]
    by_cases h : x = z ∧ y = z
    · rw [if_pos h, if_pos (h.1.trans h.2.symm), if_pos h.1]
      simp only [smul_eq_mul, mul_one]
    · rw [if_neg h]
      by_cases h3 : x = y
      · rw [if_pos h3, if_neg fun h4 => h ⟨h4, h3 ▸ h4⟩, smul_zero, smul_zero]
      · rw [if_neg h3, smul_zero, smul_zero]
  rw [h1, h1]
  unfold mixture
  rw [smul_add]
  rfl

/-- **The readout of the plus state.**  Every syndrome has the same probability `2^{-t}`, but the state is the mixture. -/
theorem read_plus (own : Fin (t + 1) → Bool) (s : Fin (zChecks (givenH t)).r → ZMod 2) :
    ∑ γ ∈ univ.filter (fun γ : (parRead (givenH t) own).Branch => (parRead (givenH t) own).report γ = s),
      (parRead (givenH t) own).K γ * pure (plusV t) * ((parRead (givenH t) own).K γ)ᴴ = ((1 / 2 : ℂ) ^ t) • mixture (t := t) s :=
  (read_states (own := own) (par (givenH t)) s (pure (plusV t))).trans (read_plus_sum s)

/-! ### The later test -/

/-- The operator `X` on every data qubit. -/
noncomputable def flipAll (t : ℕ) : Matrix (Fin (t + 1) → Fin 2) (Fin (t + 1) → Fin 2) ℂ := pauliOp fun p => if p.2 = 0 then 1 else 0

lemma flipAll_apply (x y : Fin (t + 1) → Fin 2) : flipAll t x y = if ∀ q, x q = y q + 1 then 1 else 0 := by
  unfold flipAll pauliOp
  have h1 : ∀ a b : Fin 2, pauli1 1 0 a b = if a = b + 1 then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [pauli1, IntrinsicCost.Upstream.Lemma33.l33_hv1]
  change (∏ q, pauli1 1 0 (x q) (y q)) = _
  simp only [h1]
  by_cases h : ∀ q, x q = y q + 1
  · rw [if_pos h]
    exact prod_eq_one fun q _ => if_pos (h q)
  · rw [if_neg h]
    push Not at h
    obtain ⟨q, hq⟩ := h
    exact prod_eq_zero (mem_univ q) (if_neg hq)

/-- The projector on the value `+1` of `X^{⊗(t+1)}`. -/
noncomputable def flipProj (t : ℕ) : Matrix (Fin (t + 1) → Fin 2) (Fin (t + 1) → Fin 2) ℂ := (1 / 2 : ℂ) • (1 + flipAll t)

/-- The operator exchanges the two bit strings. -/
lemma flip_conf (s : Fin t → ZMod 2) (b : Fin 2) (x : Fin (t + 1) → Fin 2) :
    (∀ q, x q = conf s b q + 1) ↔ x = conf s (b + 1) :=
  ⟨fun h => funext fun q => (h q).trans (conf_compl s b q).symm, fun h q => by rw [h, conf_compl]⟩

lemma flip_trace_pure (s : Fin t → ZMod 2) : (flipAll t * pure (cat s)).trace = 1 := by
  unfold pure
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  have h1 : flipAll t *ᵥ cat s = cat s := by
    funext x
    unfold Matrix.mulVec dotProduct
    have h3 : ∀ y, flipAll t x y * cat s y = if y = fun q => x q + 1 then cat s x else 0 := by
      intro y
      rw [flipAll_apply]
      have h4 : (∀ q, x q = y q + 1) ↔ y = fun q => x q + 1 := by
        have h5 : ∀ a b : Fin 2, a = b + 1 ↔ b = a + 1 := by decide
        exact ⟨fun h => funext fun q => (h5 _ _).mp (h q), fun h q => (h5 _ _).mpr (congrFun h q)⟩
      by_cases h : y = fun q => x q + 1
      · rw [if_pos (h4.mpr h), if_pos h, one_mul, cat_eq, cat_eq]
        exact if_congr (by rw [(two_strings x y).mpr (Or.inr h)]) rfl rfl
      · rw [if_neg fun h6 => h (h4.mp h6), if_neg h, zero_mul]
    simp only [h3, sum_ite_eq', mem_univ, if_true]
  rw [h1]
  unfold dotProduct
  have h2 : ∀ x, cat s x * star (cat s) x = (1 / 2) * ((if x = conf s 0 then 1 else 0) + if x = conf s 1 then 1 else 0) := by
    intro x
    rw [Pi.star_apply, cat_eq]
    have h3 := cat_eq s x
    unfold cat at h3
    by_cases h : par (givenH t) x = s
    · rw [if_pos h] at h3 ⊢
      rw [rt_star, rt_sq]
      have h4 : rt ≠ 0 := fun h5 => by
        have h6 := rt_sq
        rw [h5, mul_zero] at h6
        norm_num at h6
      rw [mul_right_eq_self₀.mp h3 |>.resolve_right h4, mul_one]
    · rw [if_neg h] at h3 ⊢
      have h4 : rt ≠ 0 := fun h5 => by
        have h6 := rt_sq
        rw [h5, mul_zero] at h6
        norm_num at h6
      rw [(mul_eq_zero.mp h3).resolve_left h4, star_zero, mul_zero, mul_zero]
  simp only [h2]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]
  norm_num

lemma flip_trace_mixture (s : Fin t → ZMod 2) : (flipAll t * mixture s).trace = 0 := by
  have h1 : ∀ z : Fin (t + 1) → Fin 2, (flipAll t * ketbra z).trace = 0 := by
    intro z
    unfold Matrix.trace ketbra
    refine sum_eq_zero fun x _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, flipAll_apply, if_neg, zero_mul]
    intro h
    have h2 : ∀ a : Fin 2, a ≠ a + 1 := by decide
    exact h2 _ (h 0)
  unfold mixture
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h1, h1, smul_zero, add_zero]

lemma ketbra_trace {D : Type} [Fintype D] [DecidableEq D] (z : D → Fin 2) : (ketbra z).trace = 1 := by
  unfold ketbra
  rw [Matrix.trace_diagonal, sum_ite_eq', if_pos (mem_univ _)]

lemma cat_norm (s : Fin t → ZMod 2) : (pure (cat s)).trace = 1 := by
  have h1 : cat s ⬝ᵥ star (cat s) = ∑ x, (1 / 2) * (((if x = conf s 0 then 1 else 0) + if x = conf s 1 then 1 else 0 : ℂ)) := by
    unfold dotProduct
    refine sum_congr rfl fun x _ => ?_
    rw [Pi.star_apply]
    unfold cat
    rw [star_mul', rt_star, star_add]
    have h2 : ∀ p : Prop, [Decidable p] → star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
      intro p _
      split <;> simp
    rw [h2, h2]
    have h3 := rt_sq
    by_cases ha : x = conf s 0
    · rw [if_pos ha, if_neg fun h4 => zero_ne_one (conf_injective s (ha.symm.trans h4))]
      linear_combination h3
    · rw [if_neg ha]
      split
      · linear_combination h3
      · ring
  unfold pure
  rw [Matrix.trace_vecMulVec, h1, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_univ _),
    if_pos (mem_univ _)]
  norm_num

/-- **The later test.**  Both states have the same syndrome.  The measurement of `X^{⊗(t+1)}` returns `+1` with certainty on the
superposition and with probability `1/2` on the mixture. -/
theorem flip_test (s : Fin t → ZMod 2) :
    (flipProj t * pure (cat s)).trace = 1 ∧ (flipProj t * mixture s).trace = 1 / 2 ∧ (pure (cat s)).trace = 1 ∧ (mixture s).trace = 1 := by
  have h1 : (mixture s).trace = 1 := by
    unfold mixture
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ketbra_trace, ketbra_trace]
    norm_num
  refine ⟨?_, ?_, cat_norm s, h1⟩
  · unfold flipProj
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, flip_trace_pure, cat_norm]
    norm_num
  · unfold flipProj
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add, flip_trace_mixture, h1]
    norm_num

/-! ### One logical qubit -/

/-- **Every joint eigenspace has dimension two**: the four checks leave one logical qubit, for every syndrome. -/
theorem space_dim (t : ℕ) (s : Fin (zChecks (givenH t)).r → ZMod 2) :
    (zChecks (givenH t)).k = 1 ∧ ((zChecks (givenH t)).proj s).rank = 2 := by
  have h1 : (zChecks (givenH t)).k = 1 := by
    unfold PauliList.k
    have h2 : Module.finrank (ZMod 2) (zChecks (givenH t)).space = t :=
      (finrank_span_eq_card (given_indep t)).trans (Fintype.card_fin t)
    rw [h2, Fintype.card_fin]
    omega
  refine ⟨h1, ?_⟩
  rw [(proj_rank _ (zChecks_commuting _) (given_indep t) s).2.1, h1, pow_one]

/-- The vector of `Z` on one data qubit. -/
def zAt (q : Fin (t + 1)) : BinVec (Fin (t + 1)) := fun p => if p.2 = 1 then (if p.1 = q then 1 else 0) else 0

/-- **The readout measures a logical operator.**  `Z` on any one of the data qubits is a logical operator of the code, and every operator
of the readout projects on one of its two values. -/
theorem read_logical (q : Fin (t + 1)) (z : Fin (t + 1) → Fin 2) :
    (zChecks (givenH t)).IsLogical (zAt q) ∧ pauliOp (zAt q) * ketbra z = zs (bt (z q)) • ketbra z := by
  constructor
  · rw [Audit.isLogical_iff (zChecks_commuting _) (given_indep t)]
    constructor
    · intro j
      unfold symp
      refine sum_eq_zero fun p _ => ?_
      have h1 : zAt q (p, 0) = 0 := if_neg (by exact zero_ne_one)
      have h2 : (zChecks (givenH t)).bin j (p, 0) = 0 := bin_zero (givenH t) j p
      rw [h1, h2, zero_mul, mul_zero, add_zero]
    · intro h
      have h1 := given_even t h
      have h2 : ∀ p : Fin (t + 1), zAt q (p, 1) = if p = q then 1 else 0 := fun p => if_pos rfl
      simp only [h2, sum_ite_eq', mem_univ, if_true] at h1
      exact one_ne_zero h1
  · have h1 : pauliOp (zAt q) = _ := pauliOp_z fun p => if p = q then 1 else 0
    rw [h1]
    unfold ketbra
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases h : x = z
    · subst h
      congr 2
      rw [dt_mb]
      simp
    · rw [if_neg h, mul_zero, mul_zero]

/-! ### Entanglement after every outcome -/

/-- The matrix of a state of the data qubits across a bipartition; its singular values are the Schmidt coefficients. -/
noncomputable def stateCut {D : Type} [Fintype D] [DecidableEq D] (U : Finset D) (v : (D → Fin 2) → ℂ) :
    Matrix (↥U → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ := fun a c => v (glueCfg U a c)

/-- **One Bell pair after every outcome.**  The two sides start in a product state.  After every outcome, all Schmidt coefficients across
the bipartition are equal to `1/√2` and their number is two, as for one Bell pair. -/
theorem shared_after (ht : 0 < t) (s : Fin t → ZMod 2) :
    stateCut (left t) (plusV t) = Matrix.vecMulVec (fun _ => rt ^ t) (fun _ => rt) ∧
      (stateCut (left t) (cat s))ᴴ * stateCut (left t) (cat s) = (1 / 2 : ℂ) • 1 ∧ (stateCut (left t) (cat s)).rank = 2 := by
  have hr : (0 : Fin (t + 1)) ∉ left t := fun h => mem_left.mp h rfl
  -- the only qubit on the right
  have hone : ∀ x : {x : Fin (t + 1) // x ∉ left t}, x = ⟨0, hr⟩ := by
    intro x
    refine Subtype.ext ?_
    by_contra h
    exact x.2 (mem_left.mpr h)
  have h1 : ∀ (a : ↥(left t) → Fin 2) (c : {x : Fin (t + 1) // x ∉ left t} → Fin 2),
      stateCut (left t) (cat s) a c = if a = fun q => conf s (c ⟨0, hr⟩) q.1 then rt else 0 := by
    intro a c
    unfold stateCut
    rw [cat_eq]
    refine if_congr ?_ rfl rfl
    rw [par_iff]
    have h2 : glueCfg (left t) a c 0 = c ⟨0, hr⟩ := by
      unfold glueCfg
      rw [dif_neg hr]
    rw [h2]
    constructor
    · intro h
      funext q
      have h3 := congrFun h q.1
      unfold glueCfg at h3
      rw [dif_pos q.2] at h3
      exact h3
    · intro h
      funext q
      unfold glueCfg
      by_cases hq : q ∈ left t
      · rw [dif_pos hq, h]
      · rw [dif_neg hq]
        have h3 := hone ⟨q, hq⟩
        rw [h3]
        have h4 : q = 0 := congrArg Subtype.val h3
        rw [h4, conf_zero]
  have h5 : (stateCut (left t) (cat s))ᴴ * stateCut (left t) (cat s) = (1 / 2 : ℂ) • 1 := by
    ext c c'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, h1]
    by_cases h : c = c'
    · subst h
      rw [Finset.sum_eq_single fun q : ↥(left t) => conf s (c ⟨0, hr⟩) q.1]
      · rw [if_pos rfl, if_pos rfl, rt_star, rt_sq, smul_eq_mul, mul_one]
      · intro a _ ha
        rw [if_neg ha, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    · rw [if_neg h, smul_zero]
      refine sum_eq_zero fun a _ => ?_
      by_cases h2 : a = fun q => conf s (c ⟨0, hr⟩) q.1
      · rw [if_pos h2, if_neg, mul_zero]
        intro h3
        refine h (funext fun x => ?_)
        rw [hone x]
        have h4 : (Fin.succ ⟨0, ht⟩ : Fin (t + 1)) ∈ left t := mem_left.mpr (Fin.succ_ne_zero _)
        have h6 := congrFun (h2.symm.trans h3) ⟨_, h4⟩
        exact add_left_cancel h6
      · rw [if_neg h2, star_zero, zero_mul]
  refine ⟨?_, h5, ?_⟩
  · ext a c
    unfold stateCut plusV
    rw [Matrix.vecMulVec_apply, pow_succ]
  · rw [← Matrix.rank_conjTranspose_mul_self, h5, CheckP10.t35_rank_smul _ (by norm_num), Matrix.rank_one, Fintype.card_fun,
      Fintype.card_fin]
    have h6 : Fintype.card {x : Fin (t + 1) // x ∉ left t} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, hr⟩, hone⟩
    rw [h6, pow_one]

/-! ### The protocol with one Bell pair -/

section OnePair

/-- The first party of a check `S'_i`. -/
noncomputable abbrev fstP (t : ℕ) (k : Fin (zChecks (pathH t)).r) : Bool := firstSide (left t) ((zChecks (pathH t)).bin k)

/-- The second party of a check `S'_i`. -/
noncomputable abbrev sndP (t : ℕ) (k : Fin (zChecks (pathH t)).r) : Bool := secondSide (left t) ((zChecks (pathH t)).bin k)

/-- **The protocol of the introduction.**  The parties measure `S'_1 = S_1` with one Bell pair and the products `S'_i = S_{i-1} S_i` with
local ancilla qubits on the left, and report the sums `s_i = s'_1 + ⋯ + s'_i`. -/
noncomputable def onePair (t : ℕ) : Proto (bipOwn (left t)) (some ∅) (Fin (zChecks (givenH t)).r → ZMod 2) :=
  protocol (bipOwn (left t)) (zChecks (pathH t)) (fstP t) (sndP t) (prefixM t).mulVec

/-- The report is the sequence of the partial sums. -/
lemma prefix_apply (s : Fin t → ZMod 2) (i : Fin t) : (prefixM t).mulVec s i = ∑ j ∈ univ.filter (· ≤ i), s j := by
  rw [Finset.sum_filter]
  change ∑ j, (if j ≤ i then (1 : ZMod 2) else 0) * s j = _
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [one_mul]
  · rw [zero_mul]

/-- The first partial sum has one term. -/
lemma prefix_first (ht : 0 < t) (s : Fin t → ZMod 2) : (prefixM t).mulVec s ⟨0, ht⟩ = s ⟨0, ht⟩ := by
  rw [prefix_apply]
  have h3 : (univ.filter fun j : Fin t => j ≤ ⟨0, ht⟩) = {⟨0, ht⟩} := by
    ext j
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ j)]
    constructor
    · intro h
      exact Fin.ext (Nat.le_zero.mp h)
    · intro h
      rw [h]
  rw [h3, sum_singleton]

/-- The eigenspace of the `S'_i` with the syndrome `s'` is the eigenspace of the given checks with the partial sums. -/
lemma path_proj (s : Fin t → ZMod 2) : (zChecks (pathH t)).proj s = (zChecks (givenH t)).proj ((prefixM t).mulVec s) := by
  rw [zProj, zProj]
  congr 1
  funext x
  refine if_congr ?_ rfl rfl
  have h := path_relabel (t := t) (fun n => if h : n < t then s ⟨n, h⟩ else 0) x
  have h1 : (fun j : Fin t => if h : j.val < t then s ⟨j.val, h⟩ else 0) = s := funext fun j => dif_pos j.2
  rw [h1] at h
  constructor
  · intro h2 i
    rw [dt_given]
    refine h.mp (fun i => ?_) i
    rw [← dt_path, h2 i]
    exact (show (if h : i.val < t then s ⟨i.val, h⟩ else 0) = s i from dif_pos i.2).symm
  · intro h2 i
    rw [dt_path]
    refine (h.mpr (fun i => ?_) i).trans (dif_pos i.2)
    rw [← dt_given, h2 i]

/-- The CZ gate between the ancilla qubit `k` of a party and its data qubit `q`. -/
def cz {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {p : P} {n : ℕ} (k : Fin n)
    (q : {q : D // own q = p}) : LocOp own (fun _ => n) p :=
  Matrix.diagonal fun u => if u.2 k = 1 ∧ u.1 q = 1 then -1 else 1

/-- The controlled factor of a `Z` check with one data qubit `q` of the party is a CZ gate. -/
lemma ctrl_cz {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {p : P} {r : ℕ}
    (H : Fin r → D → ZMod 2) (α : Fin (zChecks H).r → P) (k : Fin r) (q : {q : D // own q = p}) (h1 : H k q.1 = 1)
    (h0 : ∀ q' : {q : D // own q = p}, q' ≠ q → H k q'.1 = 0) :
    ctrl (n := r) (factor own (zChecks H) α p) k = cz k q := by
  have h2 : factor own (zChecks H) α p k = Matrix.diagonal fun x : Dat own p => zs (bt (x q)) := by
    unfold factor
    have h3 : (if p = α k then IntrinsicCost.Upstream.Lemma34.l33_sg ((zChecks H).sign k) else 1) = 1 := by
      split
      · exact if_neg (by exact zero_ne_one)
      · rfl
    rw [h3, one_smul]
    have h4 := pauliOp_z fun q' : {q : D // own q = p} => H k q'.1
    refine Eq.trans ?_ (h4.trans ?_)
    · rfl
    · congr 1
      funext x
      rw [dt_mb, Finset.sum_eq_single q (fun q' _ hq => by rw [h0 q' hq, zero_mul]) (fun h => absurd (mem_univ _) h), h1, one_mul]
  unfold ctrl cz
  rw [h2]
  ext u v
  change (if u.2 = v.2 then (if u.2 k = 1 then Matrix.diagonal fun x : Dat own p => zs (bt (x q)) else 1) u.1 v.1 else 0) = _
  rw [Matrix.diagonal_apply]
  by_cases hu : u = v
  · subst hu
    rw [if_pos rfl, if_pos rfl]
    by_cases h3 : u.2 k = 1
    · rw [if_pos h3, Matrix.diagonal_apply_eq]
      unfold zs
      refine if_congr ?_ rfl rfl
      rw [and_iff_right h3, ← bt_one, bt_inj]
    · rw [if_neg h3, Matrix.one_apply_eq, if_neg fun h => h3 h.1]
  · rw [if_neg hu]
    by_cases h3 : u.2 = v.2
    · rw [if_pos h3]
      have h4 : u.1 ≠ v.1 := fun h => hu (Prod.ext h h3)
      split
      · exact Matrix.diagonal_apply_ne _ h4
      · exact Matrix.one_apply_ne h4
    · rw [if_neg h3]

lemma dec_iff (p : Prop) (h : Decidable p) : @decide p h = true ↔ p := decide_eq_true_iff

lemma fst_iff (i : Fin t) : fstP t i = true ↔ ∃ q ∈ bsupp ((zChecks (pathH t)).bin i), q ∈ left t := by
  unfold fstP firstSide
  exact dec_iff _ _

lemma snd_iff (i : Fin t) : sndP t i = true ↔ ¬ ∃ q ∈ bsupp ((zChecks (pathH t)).bin i), q ∉ left t := by
  unfold sndP secondSide
  exact dec_iff _ _

lemma path_left (i : Fin t) : pathH t i i.castSucc = 1 := if_pos (Or.inl rfl)

lemma path_right (i : Fin t) : pathH t i i.succ = 1 := if_pos (Or.inr rfl)

/-- The parties of the check `S'_1`: one data qubit on each side.  Every other `S'_i` acts on the left alone. -/
lemma path_sides (ht : 0 < t) :
    fstP t (⟨0, ht⟩ : Fin t) = true ∧ sndP t (⟨0, ht⟩ : Fin t) = false ∧
      ∀ i : Fin t, i.val ≠ 0 → fstP t i = true ∧ sndP t i = true := by
  have h1 : ∀ i : Fin t, i.succ ∈ bsupp ((zChecks (pathH t)).bin i) := fun i =>
    (mem_supp (pathH t) i _).mpr ((path_right i).trans_ne one_ne_zero)
  have h2 : ∀ i : Fin t, fstP t i = true := fun i => (fst_iff i).mpr ⟨_, h1 i, mem_left.mpr (Fin.succ_ne_zero _)⟩
  refine ⟨h2 _, ?_, fun i hi => ⟨h2 i, (snd_iff i).mpr ?_⟩⟩
  · refine Bool.eq_false_iff.mpr fun h => (snd_iff _).mp h ⟨0, ?_, fun h => mem_left.mp h rfl⟩
    exact (mem_supp (pathH t) _ _).mpr ((path_left (⟨0, ht⟩ : Fin t)).trans_ne one_ne_zero)
  · rintro ⟨q, hq, hq2⟩
    have h3 : q = 0 := by
      by_contra h
      exact hq2 (mem_left.mpr h)
    subst h3
    refine (mem_supp (pathH t) i 0).mp hq (if_neg ?_)
    rintro (h | h)
    · exact hi (congrArg Fin.val h).symm
    · exact Fin.succ_ne_zero i h.symm

/-- The qubit `ℓ₁` of the left side. -/
def ellOne (ht : 0 < t) : {q : Fin (t + 1) // bipOwn (left t) q = true} :=
  ⟨Fin.succ ⟨0, ht⟩, by unfold bipOwn; exact decide_eq_true (mem_left.mpr (Fin.succ_ne_zero _))⟩

/-- The qubit `r` of the right side. -/
def rightOne (t : ℕ) : {q : Fin (t + 1) // bipOwn (left t) q = false} :=
  ⟨0, by unfold bipOwn; exact decide_eq_false fun h => mem_left.mp h rfl⟩

/-- **The one-pair protocol is exact**, uses one Bell pair and no operation between the two sides; the operations for `S'_1` are a CZ gate
between the half of the pair and `ℓ₁` on the left and a CZ gate between the other half and `r` on the right; the right side takes part
in no other check. -/
theorem onePair_exact (ht : 0 < t) :
    (onePair t).nBell = 1 ∧ (onePair t).IsExact (zChecks (givenH t)) ∧
      ((onePair t).tree.AllPrims fun p => ¬ NCrossing (bipOwn (left t)) p) ∧
      ctrl (n := t) (factor (bipOwn (left t)) (zChecks (pathH t)) (fstP t) true) ⟨0, ht⟩ =
        cz ⟨0, ht⟩ (ellOne ht) ∧
      ctrl (n := t) (factor (bipOwn (left t)) (zChecks (pathH t)) (fstP t) false) ⟨0, ht⟩ =
        cz ⟨0, ht⟩ (rightOne t) ∧
      ∀ i : Fin t, i.val ≠ 0 → ¬ Takes (fstP t) (sndP t) false i := by
  obtain ⟨h1, h2, h3⟩ := path_sides ht
  refine ⟨?_, ?_, no_edges _, ?_, ?_, fun i hi => ?_⟩
  · exact (between_card _ (path_indep t) (left t)).trans (path_cross ht)
  · exact exact_report (sides_acts _) (zChecks_commuting _) _ fun s => path_proj s
  · refine ctrl_cz (pathH t) (fstP t) ⟨0, ht⟩ (ellOne ht) (path_right ⟨0, ht⟩) fun q hq => if_neg ?_
    rintro (h | h)
    · have h4 : q.1 ∈ left t := of_decide_eq_true q.2
      exact mem_left.mp h4 (h.trans (Fin.ext rfl))
    · exact hq (Subtype.ext h)
  · refine ctrl_cz (pathH t) (fstP t) ⟨0, ht⟩ (rightOne t) (path_left ⟨0, ht⟩) fun q hq => absurd ?_ hq
    refine Subtype.ext ?_
    by_contra h
    exact absurd (mem_left.mpr h) (of_decide_eq_false q.2)
  · obtain ⟨h4, h5⟩ := h3 i hi
    rintro (h | h)
    · rw [h4] at h
      exact absurd h (by decide)
    · rw [h5] at h
      exact absurd h (by decide)

/-- **The outcomes of the two halves of the pair.**  Each of them alone is uniformly random, for every input, and the report of `S_1`,
the first given check, is their sum. -/
theorem onePair_bits (ht : 0 < t) (ρ : Matrix (Fin (t + 1) → Fin 2) (Fin (t + 1) → Fin 2) ℂ) (p : Bool) (b : Fin 2)
    (γ : (onePair t).Branch) :
    (∑ γ ∈ univ.filter (fun γ : (onePair t).Branch =>
        C3.Parity.record (zChecks (pathH t)) (fstP t) (sndP t) (prefixM t).mulVec γ.2.1 p (⟨0, ht⟩ : Fin t) = b),
      (onePair t).K γ * ρ * ((onePair t).K γ)ᴴ).trace = ρ.trace / 2 ∧
    (onePair t).report γ (⟨0, ht⟩ : Fin t) =
      bt (C3.Parity.record (zChecks (pathH t)) (fstP t) (sndP t) (prefixM t).mulVec γ.2.1 true (⟨0, ht⟩ : Fin t)) +
        bt (C3.Parity.record (zChecks (pathH t)) (fstP t) (sndP t) (prefixM t).mulVec γ.2.1 false (⟨0, ht⟩ : Fin t)) := by
  obtain ⟨h1, h2, -⟩ := path_sides ht
  constructor
  · refine bit_uniform (C := zChecks (pathH t)) (prefixM t).mulVec (zChecks_commuting _) (sides_acts _) ρ (k := (⟨0, ht⟩ : Fin t)) ?_ ?_ b
    · rw [show firstSide (left t) ((zChecks (pathH t)).bin (⟨0, ht⟩ : Fin t)) = true from h1,
        show secondSide (left t) ((zChecks (pathH t)).bin (⟨0, ht⟩ : Fin t)) = false from h2]
      decide
    · cases p
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
  · refine (prefix_first ht _).trans ?_
    exact Fintype.sum_bool _

/-- **One Bell pair is necessary**: every exact protocol without operations between the two sides uses at least one. -/
theorem onePair_needed (ht : 0 < t) (π : Proto (bipOwn (left t)) (some ∅) (Fin (zChecks (givenH t)).r → ZMod 2))
    (hex : π.IsExact (zChecks (givenH t))) : 1 ≤ π.nBell := by
  have h := bell_needed (zChecks_commuting _) π hex
  rwa [given_chi ht] at h

/-- **The readout is optimal without entanglement.**  Its diamond distance to the ideal measurement is `1/2`, and no protocol without
Bell pairs and without operations between the two sides has a smaller one. -/
theorem read_optimal (ht : 0 < t) :
    diamondDist (parRead (givenH t) (bipOwn (left t))).K (parRead (givenH t) (bipOwn (left t))).report (zChecks (givenH t)).proj id = 1 / 2 ∧
      IsLeast {ε | ∃ π : Proto (bipOwn (left t)) (some ∅) (Fin (zChecks (givenH t)).r → ZMod 2), π.nBell = 0 ∧
        ε = diamondDist π.K π.report (zChecks (givenH t)).proj id} (1 / 2) := by
  have h1 : ∀ π : Proto (bipOwn (left t)) (some ∅) (Fin (zChecks (givenH t)).r → ZMod 2), π.nBell = 0 →
      1 / 2 ≤ diamondDist π.K π.report (zChecks (givenH t)).proj id := by
    intro π hπ
    have h2 := missing_lower (zChecks_commuting (givenH t)) π hπ.le
    unfold pairLimit at h2
    rw [given_chi ht] at h2
    norm_num at h2
    linarith
  have h3 : diamondDist (parRead (givenH t) (bipOwn (left t))).K (parRead (givenH t) (bipOwn (left t))).report (zChecks (givenH t)).proj id =
      1 / 2 := by
    refine le_antisymm ?_ (h1 _ rfl)
    have h4 := read_diamond (givenH t) (bipOwn (left t)) fibre_card two_ne_zero
    norm_num at h4
    linarith
  refine ⟨h3, ⟨_, rfl, h3.symm⟩, ?_⟩
  rintro ε ⟨π, hπ, rfl⟩
  exact h1 π hπ

end OnePair

/-! ### The dimensions, the Bell measurement and the numbers of the introduction -/

/-- `dim S = t`, `dim S_U = t - 1` and `dim S_{Uᶜ} = 0` for the left side `U`. -/
lemma given_dims (ht : 0 < t) :
    Module.finrank (ZMod 2) (zChecks (givenH t)).space = t ∧
      Module.finrank (ZMod 2) (supportedIn (zChecks (givenH t)).space (left t : Set (Fin (t + 1)))) = t - 1 ∧
      Module.finrank (ZMod 2) (supportedIn (zChecks (givenH t)).space ((left t : Set (Fin (t + 1)))ᶜ)) = 0 := by
  have h1 : Module.finrank (ZMod 2) (zChecks (givenH t)).space = t := by
    rw [PauliList.space, finrank_span_eq_card (given_indep t), Fintype.card_fin]
    rfl
  have h2 : supportedIn (zChecks (givenH t)).space ((left t : Set (Fin (t + 1)))ᶜ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h3 : ∀ q : Fin (t + 1), q ≠ 0 → ∀ i, v (q, i) = 0 := fun q hq i =>
      hv.2 q (fun h => h (Finset.mem_coe.mpr (mem_left.mpr hq))) i
    have h4 : v (0, 1) = 0 := by
      have h5 := given_even t hv.1
      rwa [Finset.sum_eq_single (0 : Fin (t + 1)) (fun q _ hq => h3 q hq 1) (fun h => absurd (Finset.mem_univ _) h)] at h5
    have h6 : ∀ v ∈ (zChecks (givenH t)).space, ∀ q, v (q, 0) = 0 := by
      intro v hv q
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact bin_zero (givenH t) i q
      | zero => rfl
      | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
      | smul a x _ hx => rw [Pi.smul_apply, hx, smul_zero]
    funext ⟨q, i⟩
    have h7 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h7 i with rfl | rfl
    · exact h6 v hv.1 q
    · by_cases hq : q = 0
      · rw [hq]
        exact h4
      · exact h3 q hq 1
  have h3 : Module.finrank (ZMod 2) (supportedIn (zChecks (givenH t)).space ((left t : Set (Fin (t + 1)))ᶜ)) = 0 := by
    rw [h2, finrank_bot]
  have h4 := given_chi ht
  unfold chi at h4
  exact ⟨h1, by omega, h3⟩

/-- The product vector of two one-qubit vectors. -/
def prodV (u v : Fin 2 → ℂ) : (Fin 2 → Fin 2) → ℂ := fun x => u (x 0) * v (x 1)

lemma bell_xx (ψ : (Fin 2 → Fin 2) → ℂ) (x : Fin 2 → Fin 2) :
    (bellPairCode.check (0 : Fin 2)).mulVec ψ x = ψ fun q => x q + 1 := by
  have h1 : bellPairCode.check (0 : Fin 2) = flipAll 1 := by
    unfold PauliList.check
    rw [show bellPairCode.sign (0 : Fin 2) = 0 from rfl, if_neg zero_ne_one, one_smul]
    rfl
  rw [h1, Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun q => x q + 1)]
  · refine (congrArg (· * _) ((flipAll_apply (t := 1) _ _).trans (if_pos fun q => ?_))).trans (one_mul _)
    have h2 : ∀ c : Fin 2, c = c + 1 + 1 := by decide
    exact h2 _
  · intro y _ hy
    refine (congrArg (· * _) ((flipAll_apply (t := 1) _ _).trans (if_neg fun h => hy (funext fun q => ?_)))).trans (zero_mul _)
    have h2 : ∀ c d : Fin 2, c = d + 1 → d = c + 1 := by decide
    exact h2 _ _ (h q)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma bell_zz (ψ : (Fin 2 → Fin 2) → ℂ) (x : Fin 2 → Fin 2) :
    (bellPairCode.check (1 : Fin 2)).mulVec ψ x = zs (bt (x 0) + bt (x 1)) * ψ x := by
  have h1 : bellPairCode.check (1 : Fin 2) = Matrix.diagonal fun x : Fin 2 → Fin 2 => zs (dt (mb fun _ : Fin 2 => 1) x) := by
    unfold PauliList.check
    rw [show bellPairCode.sign (1 : Fin 2) = 0 from rfl, if_neg zero_ne_one, one_smul, ← pauliOp_z]
    rfl
  rw [h1, Matrix.mulVec_diagonal, dt_mb, Fin.sum_univ_two, one_mul, one_mul]

/-- **A general stabilizer group has no product basis of common eigenvectors**: no product vector is an eigenvector of both `XX` and
`ZZ`. -/
theorem no_product_vector (u v : Fin 2 → ℂ) (a b : ℂ) (h : prodV u v ≠ 0)
    (hx : (bellPairCode.check (0 : Fin 2)).mulVec (prodV u v) = a • prodV u v)
    (hz : (bellPairCode.check (1 : Fin 2)).mulVec (prodV u v) = b • prodV u v) : False := by
  have h1 : ∀ x : Fin 2 → Fin 2, u (x 0 + 1) * v (x 1 + 1) = a * (u (x 0) * v (x 1)) := fun x =>
    (bell_xx (prodV u v) x).symm.trans (congrFun hx x)
  have h2 : ∀ x : Fin 2 → Fin 2, zs (bt (x 0) + bt (x 1)) * (u (x 0) * v (x 1)) = b * (u (x 0) * v (x 1)) := fun x =>
    (bell_zz (prodV u v) x).symm.trans (congrFun hz x)
  have a1 : u 1 * v 1 = a * (u 0 * v 0) := h1 ![0, 0]
  have a2 : u 1 * v 0 = a * (u 0 * v 1) := h1 ![0, 1]
  have a3 : u 0 * v 1 = a * (u 1 * v 0) := h1 ![1, 0]
  have a4 : u 0 * v 0 = a * (u 1 * v 1) := h1 ![1, 1]
  have z0 : zs (bt (0 : Fin 2) + bt (0 : Fin 2)) = 1 := if_neg (by decide)
  have z1 : zs (bt (0 : Fin 2) + bt (1 : Fin 2)) = -1 := if_pos (by decide)
  have z2 : zs (bt (1 : Fin 2) + bt (0 : Fin 2)) = -1 := if_pos (by decide)
  have z3 : zs (bt (1 : Fin 2) + bt (1 : Fin 2)) = 1 := if_neg (by decide)
  have b1 : 1 * (u 0 * v 0) = b * (u 0 * v 0) := z0 ▸ h2 ![0, 0]
  have b2 : -1 * (u 0 * v 1) = b * (u 0 * v 1) := z1 ▸ h2 ![0, 1]
  have b3 : -1 * (u 1 * v 0) = b * (u 1 * v 0) := z2 ▸ h2 ![1, 0]
  have b4 : 1 * (u 1 * v 1) = b * (u 1 * v 1) := z3 ▸ h2 ![1, 1]
  have hne : u 0 * v 0 ≠ 0 ∨ u 0 * v 1 ≠ 0 ∨ u 1 * v 0 ≠ 0 ∨ u 1 * v 1 ≠ 0 := by
    by_contra h3
    push Not at h3
    refine h (funext fun x => ?_)
    change u (x 0) * v (x 1) = 0
    have h4 : ∀ c d : Fin 2, u c * v d = 0 := by
      intro c d
      fin_cases c <;> fin_cases d
      exacts [h3.1, h3.2.1, h3.2.2.1, h3.2.2.2]
    exact h4 _ _
  by_cases hb : b = 1
  · subst hb
    have c2 : u 0 * v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * b2
    have c3 : u 1 * v 0 = 0 := by linear_combination (-1 / 2 : ℂ) * b3
    have c4 : (u 0 * v 0) * (u 1 * v 1) = 0 := by linear_combination (u 1 * v 0) * c2
    rcases mul_eq_zero.mp c4 with h5 | h5
    · rw [h5, mul_zero] at a1
      rcases hne with h6 | h6 | h6 | h6
      exacts [h6 h5, h6 c2, h6 c3, h6 a1]
    · rw [h5, mul_zero] at a4
      rcases hne with h6 | h6 | h6 | h6
      exacts [h6 a4, h6 c2, h6 c3, h6 h5]
  · have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr fun h => hb h.symm
    have c1 : u 0 * v 0 = 0 := (mul_eq_zero.mp (show (1 - b) * (u 0 * v 0) = 0 by linear_combination b1)).resolve_left hb'
    have c4 : u 1 * v 1 = 0 := (mul_eq_zero.mp (show (1 - b) * (u 1 * v 1) = 0 by linear_combination b4)).resolve_left hb'
    have c5 : (u 0 * v 1) * (u 1 * v 0) = 0 := by linear_combination (u 1 * v 1) * c1
    rcases mul_eq_zero.mp c5 with h5 | h5
    · rw [h5, mul_zero] at a2
      rcases hne with h6 | h6 | h6 | h6
      exacts [h6 c1, h6 h5, h6 a2, h6 c4]
    · rw [h5, mul_zero] at a3
      rcases hne with h6 | h6 | h6 | h6
      exacts [h6 c1, h6 a3, h6 h5, h6 c4]

/-- **The Bell measurement with zero, one and two pairs.**  Its intrinsic cost is two, and the smallest diamond distances are `3/4`,
`1/2` and `0`. -/
theorem bell_measurement :
    chi bellPairCode.space (({0} : Finset (Fin 2)) : Set (Fin 2)) = 2 ∧
      ∀ m : ℕ, IsLeast {ε | ∃ π : Proto (bipOwn ({0} : Finset (Fin 2))) (some ∅) (Fin bellPairCode.r → ZMod 2), π.nBell ≤ m ∧
        ε = diamondDist π.K π.report bellPairCode.proj id} (if m = 0 then 3 / 4 else if m = 1 then 1 / 2 else 0) := by
  have h1 : chi bellPairCode.space (({0} : Finset (Fin 2)) : Set (Fin 2)) = 2 := by
    rw [Finset.coe_singleton]
    exact IntrinsicCost.Upstream.Corollary39.r36_bell_chi
  refine ⟨h1, fun m => ?_⟩
  have h2 := (missing_pairs_optimal bellPairCode IntrinsicCost.Upstream.Corollary39.r36_bell_comm {0} m).1
  rw [h1] at h2
  have h3 : (1 : ℝ) - 2 ^ (-(max (((2 : ℕ) : ℤ) - m) 0)) = if m = 0 then 3 / 4 else if m = 1 then 1 / 2 else 0 := by
    rcases m with _ | _ | m
    · norm_num
    · norm_num
    · rw [if_neg (by omega), if_neg (by omega), max_eq_right (by push_cast; omega), neg_zero, zpow_zero, sub_self]
  rwa [h3] at h2

/-- **The five-qubit example of the introduction**, with `ℓ₁, …, ℓ₄` on the left (data qubits `1, …, 4`) and `r` on the right (data
qubit `0`), and the checks `S_i = Z_{ℓ_i} Z_r`. -/
theorem five_qubits :
    let C := zChecks (givenH 4)
    let own := bipOwn (left 4)
    let readout := parRead (givenH 4) own
    -- the readout has the syndrome distribution of the ideal measurement for every input
    (∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (Fin 5 → Fin 2) (Fin 5 → Fin 2) ℂ),
      (∑ γ ∈ univ.filter (fun γ : readout.Branch => readout.report γ = s), readout.K γ * ρ * (readout.K γ)ᴴ).trace =
        (C.proj s * ρ * C.proj s).trace) ∧
    -- on the input `|+⟩^{⊗5}`, the trivial syndrome has probability `1/16`; the ideal measurement leaves the superposition of `|00000⟩`
    -- and `|11111⟩`, and the readout leaves their equal mixture
    C.proj 0 * pure (plusV 4) * C.proj 0 = (1 / 16 : ℂ) • pure (cat (t := 4) 0) ∧
    cat (t := 4) 0 = (fun x => rt * ((if x = 0 then 1 else 0) + if x = 1 then 1 else 0)) ∧
    ∑ γ ∈ univ.filter (fun γ : readout.Branch => readout.report γ = 0), readout.K γ * pure (plusV 4) * (readout.K γ)ᴴ =
      (1 / 16 : ℂ) • mixture (t := 4) 0 ∧
    mixture (t := 4) 0 = (1 / 2 : ℂ) • ketbra 0 + (1 / 2 : ℂ) • ketbra 1 ∧
    -- the outcome `+1` of `X^{⊗5}` has probability `1` on the superposition and `1/2` on the mixture
    (flipProj 4 * pure (cat (t := 4) 0)).trace = 1 ∧ (flipProj 4 * mixture (t := 4) 0).trace = 1 / 2 ∧
    -- `16` eigenspaces of dimension two; the readout of each data qubit measures a logical operator
    Fintype.card (Fin C.r → ZMod 2) = 16 ∧ C.k = 1 ∧ (∀ s, (C.proj s).rank = 2) ∧
    (∀ (q : Fin 5) (z : Fin 5 → Fin 2), C.IsLogical (zAt q) ∧ pauliOp (zAt q) * ketbra z = zs (bt (z q)) • ketbra z) ∧
    -- the sides start in a product state and share two equal Schmidt coefficients after every outcome
    stateCut (left 4) (plusV 4) = Matrix.vecMulVec (fun _ => rt ^ 4) (fun _ => rt) ∧
    (∀ s : Fin 4 → ZMod 2, (stateCut (left 4) (cat s))ᴴ * stateCut (left 4) (cat s) = (1 / 2 : ℂ) • 1 ∧
      (stateCut (left 4) (cat s)).rank = 2) ∧
    -- `χ = 4 - 3 - 0 = 1`; one Bell pair is sufficient and necessary for an exact protocol
    Module.finrank (ZMod 2) C.space = 4 ∧ Module.finrank (ZMod 2) (supportedIn C.space (left 4 : Set (Fin 5))) = 3 ∧
    Module.finrank (ZMod 2) (supportedIn C.space ((left 4 : Set (Fin 5))ᶜ)) = 0 ∧ chi C.space (left 4 : Set (Fin 5)) = 1 ∧
    ((onePair 4).nBell = 1 ∧ (onePair 4).IsExact C ∧ (onePair 4).tree.AllPrims fun p => ¬ NCrossing own p) ∧
    (∀ π : Proto own (some ∅) (Fin C.r → ZMod 2), π.IsExact C → 1 ≤ π.nBell) ∧
    -- without entanglement, the readout is optimal, with the diamond distance `1/2`
    diamondDist readout.K readout.report C.proj id = 1 / 2 ∧
    IsLeast {ε | ∃ π : Proto own (some ∅) (Fin C.r → ZMod 2), π.nBell = 0 ∧ ε = diamondDist π.K π.report C.proj id} (1 / 2) := by
  intro C own readout
  have ht : 0 < 4 := by decide
  have h16 : (1 / 2 : ℂ) ^ 4 = 1 / 16 := by norm_num
  obtain ⟨d1, d2, d3⟩ := given_dims ht
  obtain ⟨o1, o2, o3, -⟩ := onePair_exact ht
  obtain ⟨r1, r2⟩ := read_optimal ht
  refine ⟨fun s ρ => read_law (givenH 4) own s ρ, ?_, cat_zero, ?_, mixture_zero, (flip_test _).1, (flip_test _).2.1, ?_, (space_dim 4 0).1,
    fun s => (space_dim 4 s).2, fun q z => read_logical q z, (shared_after ht 0).1, fun s => (shared_after ht s).2, d1, d2, d3, given_chi ht,
    ⟨o1, o2, o3⟩, fun π => onePair_needed ht π, r1, r2⟩
  · rw [← h16]
    exact ideal_plus (t := 4) 0
  · rw [← h16]
    exact read_plus (t := 4) own 0
  · exact (Fintype.card_fun (α := Fin 4) (β := ZMod 2)).trans (by rw [ZMod.card, Fintype.card_fin]; norm_num)

end C3.Generators
