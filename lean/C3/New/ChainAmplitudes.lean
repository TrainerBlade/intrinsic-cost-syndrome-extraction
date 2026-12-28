import C3.New.BellChains

/-!
# Probabilities and amplitudes of joined Bell pairs and teleported CNOT gates

Appendix E joins Bell pairs along paths by Bell measurements and uses the result for teleported CNOT gates.  `C3.New.BellChains` proves that every
outcome gives a multiple of the intended operator.  This module contains the scalars of the text, for all paths of a batch at once.  `J` is the
number of Bell measurements and `ι` the set of paths.

* `chain_probability`: every string of outcomes of the Bell measurements has probability `4^(-J)`, for every state of the data qubits.
* `chain_state`: after the correction the normalized Bell pairs are left with the amplitude `2^(-J)`, up to a phase.
* `teleported_kraus`: for every outcome of the measurements, the teleported gates apply `1/2` times the CNOT gate for each path to the data qubits, next to a
  normalized state of the routing qubits.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {D : Type} [Fintype D] [DecidableEq D]

lemma ic_star (P : Prop) : star (ic P) = ic P := by
  by_cases h : P
  · rw [ic_pos h, star_one]
  · rw [ic_neg h, star_zero]

lemma ic_sq (P : Prop) : ic P * ic P = ic P := by
  rw [← ic_and, and_self]

lemma sg_star (a b : Fin 2) : star (sg a b) = sg a b := by
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp [sg]

/-- **Counting.**  If each column of `A` has entries of modulus one on the image of an injective map from `K`, and the images for different columns are
disjoint, then `Aᴴ A` is `|K|` times the identity. -/
lemma gram_of {Z Y K : Type} [Fintype Z] [Fintype Y] [DecidableEq Y] [Fintype K] (A : Matrix Z Y ℂ) (s : Z → ℂ) (R : Z → Y → Prop)
    (hA : ∀ z y, A z y = s z * ic (R z y)) (hs : ∀ z, star (s z) * s z = 1) (hR : ∀ z y y', R z y → R z y' → y = y') (e : Y → K → Z)
    (he : ∀ y, Function.Injective (e y)) (hr : ∀ z y, R z y ↔ ∃ k, e y k = z) : Aᴴ * A = (Fintype.card K : ℂ) • 1 := by
  classical
  ext y y'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [conjTranspose_apply, hA, star_mul, ic_star]
  have h0 : ∀ z, ic (R z y) * star (s z) * (s z * ic (R z y')) = ic (R z y) * ic (R z y') := fun z => by
    linear_combination (ic (R z y) * ic (R z y')) * hs z
  simp only [h0]
  by_cases hy : y = y'
  · subst hy
    rw [if_pos rfl, mul_one]
    simp only [ic_sq]
    refine (Fintype.sum_of_injective (e y) (he y) (fun _ => (1 : ℂ)) (fun z => ic (R z y)) (fun z hz => ic_neg fun h => hz ((hr z y).mp h))
      fun k => (ic_pos ((hr _ y).mpr ⟨k, rfl⟩)).symm).symm.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · rw [if_neg hy, mul_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : R z y
    · rw [ic_neg fun h => hy (hR z y y' h1 h), mul_zero]
    · rw [ic_neg h1, zero_mul]

lemma card_bits (K : Type) [Fintype K] [DecidableEq K] : (Fintype.card (K → Fin 2) : ℂ) = 2 ^ Fintype.card K := by
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rfl

lemma prod_star_one {κ : Type} [Fintype κ] (f : κ → ℂ) (h : ∀ k, star (f k) * f k = 1) : star (∏ k, f k) * ∏ k, f k = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => h k

lemma sg_unit (a b : Fin 2) : star (sg a b) * sg a b = 1 := by rw [sg_star, sg_sq]

/-- The unnormalized Bell pairs of all visits have the squared norm `2` each. -/
lemma bell_gram : (bellM (D := D) (m := m) fun _ => True)ᴴ * bellM (D := D) (m := m) (fun _ => True) = ((2 : ℂ) ^ Fintype.card (Visit m)) • 1 := by
  classical
  rw [← card_bits]
  refine gram_of _ (fun _ => 1) (fun z y => (∀ d, z (dS d) = y d) ∧ ∀ j, z (aS j) = z (bS j)) (fun z y => ?_) (fun _ => by simp)
    (fun z y y' h h' => funext fun d => (h.1 d).symm.trans (h'.1 d)) (fun y v => Sum.elim y (Sum.elim v v)) (fun y v v' h => funext fun j => congrFun h (aS j))
    fun z y => ⟨fun h => ⟨fun j => z (bS j), funext fun k => ?_⟩, ?_⟩
  · rw [one_mul]
    exact ic_congr (and_congr Iff.rfl (forall_congr' fun j => ⟨fun h => h.1 trivial, fun h => ⟨fun _ => h, fun h' => absurd trivial h'⟩⟩))
  · rcases k with d | j | j
    · exact (h.1 d).symm
    · exact (h.2 j).symm
    · rfl
  · rintro ⟨v, rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The values of the routing qubits `aS`: free at the first visit of a path, given by the outcomes at all others. -/
def valA (q : Join m → Fin 2) (u : ι → Fin 2) : Visit m → Fin 2 := fun j => Fin.cases (u j.1) (fun k => q ⟨j.1, k⟩) j.2

/-- The values of the routing qubits `bS`: free at the last visit of a path, given by the outcomes at all others. -/
def valB (p : Join m → Fin 2) (u : ι → Fin 2) : Visit m → Fin 2 := fun j => Fin.lastCases (u j.1) (fun k => p ⟨j.1, k⟩) j.2

lemma valA_first (q : Join m → Fin 2) (u : ι → Fin 2) (i : ι) : valA q u (first i) = u i := rfl

lemma valA_tgt (q : Join m → Fin 2) (u : ι → Fin 2) (x : Join m) : valA q u (tgt x) = q x := rfl

lemma valB_last (p : Join m → Fin 2) (u : ι → Fin 2) (i : ι) : valB p u (last i) = u i := by
  unfold valB last
  exact Fin.lastCases_last

lemma valB_src (p : Join m → Fin 2) (u : ι → Fin 2) (x : Join m) : valB p u (src x) = p x := by
  unfold valB src
  exact Fin.lastCases_castSucc _

/-- Two values are free up to one bit for each path. -/
lemma path_gram (q p : Join m → Fin 2) (f : ι → Fin 2) (s : (Chain D m → Fin 2) → ℂ) (hs : ∀ z, star (s z) * s z = 1)
    (A : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ)
    (hA : ∀ z y, A z y = s z * ic ((∀ d, z (dS d) = y d) ∧ (∀ x, z (aS (tgt x)) = q x) ∧ (∀ x, z (bS (src x)) = p x) ∧
      ∀ i, z (bS (last i)) = z (aS (first i)) + f i)) : Aᴴ * A = ((2 : ℂ) ^ Fintype.card ι) • 1 := by
  classical
  rw [← card_bits]
  refine gram_of A s _ hA hs (fun z y y' h h' => funext fun d => (h.1 d).symm.trans (h'.1 d))
    (fun y u => Sum.elim y (Sum.elim (valA q u) (valB p fun i => u i + f i))) (fun y u u' h => funext fun i => congrFun h (aS (first i)))
    fun z y => ⟨fun h => ⟨fun i => z (aS (first i)), funext fun k => ?_⟩, ?_⟩
  · rcases k with d | j | j
    · exact (h.1 d).symm
    · change valA q (fun i => z (aS (first i))) j = z (aS j)
      rcases first_or_tgt j with ⟨i, rfl⟩ | ⟨x, rfl⟩
      · rfl
      · exact (h.2.1 x).symm
    · change valB p (fun i => z (aS (first i)) + f i) j = z (bS j)
      rcases last_or_src j with ⟨i, rfl⟩ | ⟨x, rfl⟩
      · rw [valB_last]
        exact (h.2.2.2 i).symm
      · rw [valB_src]
        exact (h.2.2.1 x).symm
  · rintro ⟨u, rfl⟩
    refine ⟨fun _ => rfl, fun _ => rfl, fun x => valB_src p (fun i => u i + f i) x, fun i => ?_⟩
    change valB p (fun i => u i + f i) (last i) = valA q u (first i) + f i
    rw [valB_last, valA_first]

lemma joined_gram (q p : Join m → Fin 2) : (joined (D := D) q p)ᴴ * joined (D := D) q p = ((2 : ℂ) ^ Fintype.card ι) • 1 :=
  path_gram q p (fun i => pre q (last i)) (fun z => ∏ x : Join m, sg (p x) (z (aS (first x.1)) + pre q (src x)))
    (fun _ => prod_star_one _ fun _ => sg_unit _ _) _ fun _ _ => rfl

lemma paired_gram (q p : Join m → Fin 2) : (paired (D := D) q p)ᴴ * paired (D := D) q p = ((2 : ℂ) ^ Fintype.card ι) • 1 :=
  path_gram q p (fun _ => 0) (fun _ => 1) (fun _ => by simp) _ fun z y => by
    rw [one_mul]
    exact ic_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => by rw [add_zero]))))

lemma card_visits : Fintype.card (Visit m) = Fintype.card ι + Fintype.card (Join m) := by
  rw [Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-! ### The Bell measurements -/

/-- The operator of the Bell measurements with the outcomes `q` and `p`, from the data qubits to the register, for unnormalized Bell pairs. -/
noncomputable def measured (q p : Join m → Fin 2) : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ :=
  sitesM (joinSites (D := D) (m := m)) (fun x => projZ (Sum.elim q p x)) * hopH (D := D) (m := m)

/-- **Every string of outcomes has probability `4^(-J)`**, where `J` is the number of Bell measurements, whatever the state of the data qubits is. -/
theorem chain_probability (q p : Join m → Fin 2) :
    (measured (D := D) q p)ᴴ * measured (D := D) q p = ((1 / 4 : ℂ) ^ Fintype.card (Join m)) •
      ((bellM (D := D) (m := m) fun _ => True)ᴴ * bellM (D := D) (m := m) fun _ => True) ∧
    ∀ {R : Type} [Fintype R] (ψ : Matrix (D → Fin 2) R ℂ), (measured (D := D) q p * ψ * (measured (D := D) q p * ψ)ᴴ).trace =
      (1 / 4 : ℂ) ^ Fintype.card (Join m) * ((bellM (D := D) (m := m) fun _ => True) * ψ * ((bellM (D := D) (m := m) fun _ => True) * ψ)ᴴ).trace := by
  have h1 : (measured (D := D) q p)ᴴ * measured (D := D) q p = ((1 / 4 : ℂ) ^ Fintype.card (Join m)) •
      ((bellM (D := D) (m := m) fun _ => True)ᴴ * bellM (D := D) (m := m) fun _ => True) := by
    unfold measured
    rw [join_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, joined_gram, bell_gram, smul_smul, smul_smul, star_pow, rh_star, ← mul_pow, rh_mul,
      card_visits, pow_add (2 : ℂ)]
    congr 1
    rw [mul_comm ((2 : ℂ) ^ Fintype.card ι), ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨h1, fun ψ => ?_⟩
  have h2 : ∀ A : Matrix (Chain D m → Fin 2) (D → Fin 2) ℂ, (A * ψ * (A * ψ)ᴴ).trace = (Aᴴ * A * (ψ * ψᴴ)).trace := fun A => by
    rw [conjTranspose_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm ψᴴ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h2, h2, h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The correction with the two parities of the outcomes at the end of each path. -/
noncomputable def correction (q p : Join m → Fin 2) : Matrix (Chain D m → Fin 2) (Chain D m → Fin 2) ℂ :=
  sitesM (bSites (D := D) (m := m) last last_injective) fun i => pauli1 ((pre q (last i) : ℕ) : ZMod 2) ((∑ k : Fin (m i), p ⟨i, k⟩ : Fin 2) : ℕ)

/-- **The state after the correction.**  Normalized Bell pairs on all visits are turned into `2^(-J)` times one normalized Bell pair for each path, next to the
measured qubits, up to a phase. -/
theorem chain_state (q p : Join m → Fin 2) : ∃ k : ℂ, ‖k‖ = 1 ∧
    correction (D := D) q p * (rh ^ Fintype.card (Visit m) • measured (D := D) q p) =
      (k * (1 / 2) ^ Fintype.card (Join m)) • (rh ^ Fintype.card ι • paired (D := D) q p) ∧
    (rh ^ Fintype.card ι • paired (D := D) q p)ᴴ * (rh ^ Fintype.card ι • paired (D := D) q p) = 1 := by
  obtain ⟨k, hk⟩ := fix_eq (D := D) q p
  have hpow : ((1 / 2 : ℂ)) ^ Fintype.card ι * 2 ^ Fintype.card ι = 1 := by
    rw [← mul_pow]
    norm_num
  have hU : (correction (D := D) q p)ᴴ * correction (D := D) q p = 1 := by
    obtain ⟨v, hv⟩ := sitesM_pauli (bSites (D := D) (m := m) last last_injective) fun i =>
      (((pre q (last i) : ℕ) : ZMod 2), (((∑ k : Fin (m i), p ⟨i, k⟩ : Fin 2) : ℕ) : ZMod 2))
    have h1 : correction (D := D) q p = pauliOp v := hv.symm
    rw [h1, IntrinsicCost.Upstream.Lemma33.l33_pauliOp_herm, IntrinsicCost.Upstream.Lemma33.l33_pauliOp_sq]
  have hk' : correction (D := D) q p * joined (D := D) q p = k • paired (D := D) q p := hk
  have hk1 : star k * k = 1 := by
    have h1 : (correction (D := D) q p * joined (D := D) q p)ᴴ * (correction (D := D) q p * joined (D := D) q p) = ((2 : ℂ) ^ Fintype.card ι) • 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (correction q p) (joined q p), hU, Matrix.one_mul, joined_gram]
    rw [hk', conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, paired_gram, smul_smul] at h1
    have h2 := congrFun (congrFun h1 0) 0
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
    exact mul_right_cancel₀ (pow_ne_zero (Fintype.card ι) (two_ne_zero (α := ℂ))) (h2.trans (one_mul _).symm)
  refine ⟨k, ?_, ?_, ?_⟩
  · have h1 : ((‖k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hk1, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ‖k‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg k) two_ne_zero).mp h2
  · have h1 : measured (D := D) q p = rh ^ Fintype.card (Join m) • joined (D := D) q p := join_eq q p
    rw [h1, Matrix.mul_smul, Matrix.mul_smul, hk', smul_smul, smul_smul, smul_smul, card_visits, pow_add]
    congr 1
    have h2 : (1 / 2 : ℂ) ^ Fintype.card (Join m) = rh ^ Fintype.card (Join m) * rh ^ Fintype.card (Join m) := by
      rw [← mul_pow, rh_mul]
    rw [h2]
    ring
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, paired_gram, smul_smul, star_pow, rh_star, ← mul_pow, rh_mul, hpow, one_smul]

/-! ### The teleported CNOT gates -/

/-- The normalized state of the routing qubits at the end. -/
noncomputable def ancState (q p : Join m → Fin 2) (μ ν : ι → Fin 2) : (Visit m ⊕ Visit m → Fin 2) → ℂ := fun w =>
  rh ^ Fintype.card ι * teleA (D := D) q p μ ν (Sum.elim 0 w)

/-- **The Kraus operator of the teleported gates.**  Start with one normalized Bell pair for each path.  The gates `CNOT` from the control, the measurement
of `Z` with outcome `μ`, the correction `X^μ`, the gates `CNOT` to the target, the measurement of `X` with outcome `ν` and the correction `Z^ν` apply `1/2`
times the CNOT gate for each path to the data qubits, next to a normalized state of the routing qubits.  This holds for all outcomes. -/
theorem teleported_kraus {c t : ι → D} (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (q p : Join m → Fin 2) (μ ν : ι → Fin 2) :
    (∀ z y, (sitesM (⟨fun i => dS (c i), dS_injective.comp hc⟩ : ι ↪ Chain D m) (fun i => pauli1 0 ((ν i : ℕ) : ZMod 2)) *
      (sitesM (bSites (D := D) (m := m) last last_injective) (fun i => projX (ν i)) *
        (detM (addF (fun i => bS (D := D) (m := m) (last i)) fun i => dS (t i)) *
          (sitesM (bSites (D := D) (m := m) last last_injective) (fun i => pauli1 ((μ i : ℕ) : ZMod 2) 0) *
            (sitesM (aSites (D := D) (m := m) first first_injective) (fun i => projZ (μ i)) *
              (detM (addF (fun i => dS (D := D) (m := m) (c i)) fun i => aS (first i)) * (rh ^ Fintype.card ι • paired (D := D) q p))))))) z y =
      (1 / 2 : ℂ) ^ Fintype.card ι * (detM (addF c t) (fun d => z (dS d)) y * ancState (D := D) q p μ ν fun k => z (Sum.inr k))) ∧
    ∑ w, ‖ancState (D := D) (m := m) q p μ ν w‖ ^ 2 = 1 := by
  classical
  constructor
  · intro z y
    rw [Matrix.mul_smul, Matrix.mul_smul, tele₂_eq, one_smul, Matrix.mul_smul, tele₃_eq, one_smul, Matrix.mul_smul, tele₄_eq ht hct, one_smul, Matrix.mul_smul,
      tele₅_eq ht hct, smul_smul, Matrix.mul_smul, tele₆_eq hc, one_smul, Matrix.smul_apply, smul_eq_mul]
    unfold tele₆ ancState
    have h1 : teleA (D := D) q p μ ν (Sum.elim 0 fun k => z (Sum.inr k)) = teleA (D := D) q p μ ν z := rfl
    rw [h1]
    ring
  · have h1 : ∀ w : Visit m ⊕ Visit m → Fin 2, ((‖ancState (D := D) (m := m) q p μ ν w‖ ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) ^ Fintype.card ι *
        ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i) := by
      intro w
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      unfold ancState teleA
      rw [star_mul, star_mul, ic_star, star_pow, rh_star]
      have h2 := prod_star_one (fun i => sg (ν i) ((Sum.elim 0 w : Chain D m → Fin 2) (bS (last i)))) fun i => sg_unit _ _
      have h3 := ic_sq ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i)
      have h4 : (1 / 2 : ℂ) ^ Fintype.card ι = rh ^ Fintype.card ι * rh ^ Fintype.card ι := by rw [← mul_pow, rh_mul]
      rw [h4]
      change rh ^ Fintype.card ι * ((∏ i, sg (ν i) ((Sum.elim 0 w : Chain D m → Fin 2) (bS (last i)))) * ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i)) *
        (ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i) * star (∏ i, sg (ν i) ((Sum.elim 0 w : Chain D m → Fin 2) (bS (last i)))) * rh ^ Fintype.card ι) = _
      linear_combination (rh ^ Fintype.card ι * rh ^ Fintype.card ι * (ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i) *
        ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i))) * h2 + (rh ^ Fintype.card ι * rh ^ Fintype.card ι) * h3
    have h5 : ((∑ w, ‖ancState (D := D) (m := m) q p μ ν w‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, Finset.sum_congr rfl fun w _ => h1 w, ← Finset.mul_sum]
      have h6 : ∑ w : Visit m ⊕ Visit m → Fin 2, ic ((∀ x, w (Sum.inl (tgt x)) = q x) ∧ (∀ x, w (Sum.inr (src x)) = p x) ∧ ∀ i, w (Sum.inl (first i)) = μ i) =
          2 ^ Fintype.card ι := by
        rw [← card_bits]
        refine (Fintype.sum_of_injective (fun u : ι → Fin 2 => (Sum.elim (valA q μ) (valB p u) : Visit m ⊕ Visit m → Fin 2)) (fun u u' h => funext fun i => ?_)
          (fun _ => (1 : ℂ)) _ ?_ ?_).symm.trans ?_
        · have h7 := congrFun h (Sum.inr (last i))
          change valB p u (last i) = valB p u' (last i) at h7
          rwa [valB_last, valB_last] at h7
        · intro w hw
          refine ic_neg fun h => hw ⟨fun i => w (Sum.inr (last i)), funext fun k => ?_⟩
          rcases k with j | j
          · change valA q μ j = w (Sum.inl j)
            rcases first_or_tgt j with ⟨i, rfl⟩ | ⟨x, rfl⟩
            · exact (h.2.2 i).symm
            · exact (h.1 x).symm
          · change valB p (fun i => w (Sum.inr (last i))) j = w (Sum.inr j)
            rcases last_or_src j with ⟨i, rfl⟩ | ⟨x, rfl⟩
            · rw [valB_last]
            · rw [valB_src]
              exact (h.2.1 x).symm
        · exact fun u => (ic_pos ⟨fun _ => rfl, fun x => valB_src p u x, fun _ => rfl⟩).symm
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [h6, ← mul_pow]
      norm_num
    exact_mod_cast h5

end C3.Slots
