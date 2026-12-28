import C3.New.Conventions
import C3.New.CircuitModel

/-!
# The projector of a syndrome as a sum over cosets (Appendix A, second part)

* `coset_decomposition`: `Π_s = 2^{-χ} ∑_t (P_t Π_U) ⊗ (P'_t Π_Uᶜ)` with one representative for each coset of the stabilizers supported on one side,
  tensor factors that commute with the projectors of their side, and Hilbert-Schmidt products `δ_{tt'} 2^{|U| - a}`, `δ_{tt'} 2^{|Uᶜ| - b}`.
* `projection_dim`, `correctable_complement`: the dimension identities used for correctable regions.
* `omega_expansion`: the maximally mixed code state as an average of the stabilizer group.
* `probabilities_only`: correct probabilities force `K = K Π_s`, and nothing more.
-/

set_option linter.unusedSectionVars false

namespace C3.Coset

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma33 C3.Symplectic C3.NormalForm C3.Conventions

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Lists on the two sides -/

/-- Concatenation of two lists. -/
def cat (A B : PauliList D) : PauliList D := ⟨A.r + B.r, Fin.append A.bin B.bin, Fin.append A.sign B.sign⟩

lemma cat_proj (A B : PauliList D) : (cat A B).proj 0 = A.proj 0 * B.proj 0 := by
  unfold PauliList.proj
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    show (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • ((if Fin.append A.sign B.sign (Fin.castAdd _ i) = 1 then (-1 : ℂ) else 1) •
      pauliOp (Fin.append A.bin B.bin (Fin.castAdd _ i)))) = _
    rw [Fin.append_left, Fin.append_left]
    rfl
  · rw [Fin.append_right]
    show (1 / 2 : ℂ) • (1 + (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • ((if Fin.append A.sign B.sign (Fin.natAdd _ i) = 1 then (-1 : ℂ) else 1) •
      pauliOp (Fin.append A.bin B.bin (Fin.natAdd _ i)))) = _
    rw [Fin.append_right, Fin.append_right]
    rfl

lemma cat_check_left (A B : PauliList D) (i : Fin A.r) : (cat A B).check (Fin.castAdd _ i) = A.check i := by
  show (if Fin.append A.sign B.sign (Fin.castAdd _ i) = 1 then (-1 : ℂ) else 1) • pauliOp (Fin.append A.bin B.bin (Fin.castAdd _ i)) = _
  rw [Fin.append_left, Fin.append_left]
  rfl

lemma cat_check_right (A B : PauliList D) (i : Fin B.r) : (cat A B).check (Fin.natAdd _ i) = B.check i := by
  show (if Fin.append A.sign B.sign (Fin.natAdd _ i) = 1 then (-1 : ℂ) else 1) • pauliOp (Fin.append A.bin B.bin (Fin.natAdd _ i)) = _
  rw [Fin.append_right, Fin.append_right]
  rfl

/-- An operator on `U` as an operator on all qubits. -/
def inU (U : Finset D) : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ →* Matrix (D → Fin 2) (D → Fin 2) ℂ where
  toFun A := cutTensor U A 1
  map_one' := cutTensor_one U
  map_mul' A B := by rw [cutTensor_mul, Matrix.one_mul]

/-- An operator on the complement of `U` as an operator on all qubits. -/
def inV (U : Finset D) : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ →* Matrix (D → Fin 2) (D → Fin 2) ℂ where
  toFun B := cutTensor U 1 B
  map_one' := cutTensor_one U
  map_mul' A B := by rw [cutTensor_mul, Matrix.one_mul]

/-- A list on `U` as a list on all qubits. -/
def liftU (U : Finset D) (A : PauliList ↥U) : PauliList D := ⟨A.r, fun j => glue U (A.bin j, 0), A.sign⟩

/-- A list on the complement of `U` as a list on all qubits. -/
def liftV (U : Finset D) (B : PauliList {x : D // x ∉ U}) : PauliList D := ⟨B.r, fun j => glue U (0, B.bin j), B.sign⟩

lemma liftU_check (U : Finset D) (A : PauliList ↥U) (j : Fin A.r) : (liftU U A).check j = cutTensor U (A.check j) 1 := by
  have h1 : cutTensor U (A.check j) (1 : Matrix ({x : D // x ∉ U} → Fin 2) _ ℂ) = cutTensor U (A.check j) ((1 : ℂ) • 1) := by rw [one_smul]
  rw [h1]
  show (if A.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (glue U (A.bin j, 0)) = cutTensor U ((if A.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (A.bin j)) _
  rw [cutTensor_smul, mul_one, pauli_glue, pauliOp_zero_vec]

lemma liftV_check (U : Finset D) (B : PauliList {x : D // x ∉ U}) (j : Fin B.r) : (liftV U B).check j = cutTensor U 1 (B.check j) := by
  have h1 : cutTensor U (1 : Matrix (↥U → Fin 2) _ ℂ) (B.check j) = cutTensor U ((1 : ℂ) • 1) (B.check j) := by rw [one_smul]
  rw [h1]
  show (if B.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (glue U (0, B.bin j)) = cutTensor U _ ((if B.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (B.bin j))
  rw [cutTensor_smul, one_mul, pauli_glue, pauliOp_zero_vec]

lemma fac_eq (X : Type) [Fintype X] [DecidableEq X] (L : PauliList X) :
    L.proj 0 = (List.ofFn fun j => (1 / 2 : ℂ) • (1 + L.check j)).prod := by
  unfold PauliList.proj
  congr 2
  funext j
  rw [Pi.zero_apply, if_neg zero_ne_one, one_smul]

lemma half_in (U : Finset D) (M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) :
    (1 / 2 : ℂ) • (1 + cutTensor U M 1) = cutTensor U ((1 / 2 : ℂ) • (1 + M)) 1 := by
  ext x y
  have h := congrFun (congrFun (cutTensor_one U) x) y
  simp only [Matrix.smul_apply, Matrix.add_apply, cutTensor, smul_eq_mul] at h ⊢
  rw [← h]
  ring

lemma half_out (U : Finset D) (M : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ) :
    (1 / 2 : ℂ) • (1 + cutTensor U 1 M) = cutTensor U 1 ((1 / 2 : ℂ) • (1 + M)) := by
  ext x y
  have h := congrFun (congrFun (cutTensor_one U) x) y
  simp only [Matrix.smul_apply, Matrix.add_apply, cutTensor, smul_eq_mul] at h ⊢
  rw [← h]
  ring

lemma liftU_proj (U : Finset D) (A : PauliList ↥U) : (liftU U A).proj 0 = cutTensor U (A.proj 0) 1 := by
  have h0 : ∀ j : Fin A.r, (1 / 2 : ℂ) • (1 + (liftU U A).check j) = cutTensor U ((1 / 2 : ℂ) • (1 + A.check j)) 1 := fun j =>
    (congrArg (fun M => (1 / 2 : ℂ) • (1 + M)) (liftU_check U A j)).trans (half_in U _)
  rw [fac_eq, fac_eq]
  refine Eq.trans ?_ (map_list_prod (inU U) _).symm
  rw [List.map_ofFn]
  congr 2
  funext j
  exact h0 j

lemma liftV_proj (U : Finset D) (B : PauliList {x : D // x ∉ U}) : (liftV U B).proj 0 = cutTensor U 1 (B.proj 0) := by
  have h0 : ∀ j : Fin B.r, (1 / 2 : ℂ) • (1 + (liftV U B).check j) = cutTensor U 1 ((1 / 2 : ℂ) • (1 + B.check j)) := fun j =>
    (congrArg (fun M => (1 / 2 : ℂ) • (1 + M)) (liftV_check U B j)).trans (half_out U _)
  rw [fac_eq, fac_eq]
  refine Eq.trans ?_ (map_list_prod (inV U) _).symm
  rw [List.map_ofFn]
  congr 2
  funext j
  exact h0 j

/-! ### One tensor factor -/

/-- A product of checks is the Pauli operator of its vector up to a sign. -/
lemma G_sign (C : PauliList D) (hC : C.Commuting) (e : Fin C.r → ZMod 2) :
    ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ l33_G C.check e = z • pauliOp (l33_g C e) := by
  obtain ⟨c, hc⟩ := l33_G_IsXZ C e
  have hsq : l33_G C.check e * l33_G C.check e = 1 := by
    rw [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C), add_self_bits]
    exact l33_G_zero C
  have h1 : l33_G C.check e = (c / l33_th (l33_g C e)) • pauliOp (l33_g C e) := by
    rw [l33_pauliOp_eq, smul_smul, div_mul_cancel₀ _ (l33_th_ne _)]
    exact hc
  refine ⟨c / l33_th (l33_g C e), mul_self_eq_one_iff.mp ?_, h1⟩
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, l33_pauliOp_sq, smul_smul] at hsq
  have h3 := congrFun (congrFun hsq (fun _ => 0)) (fun _ => 0)
  rwa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3

/-- **One tensor factor.**  Let `A` be a list on one side, and let the vectors `w_i` commute with it and be independent modulo its space.  The operators
`P_x Π_A`, with `P_x` the Pauli operator of `∑ x_i w_i` up to a sign, satisfy `P_x Π_A = Π_A P_x`, and are orthogonal with squared norm `tr Π_A`. -/
theorem factor {Y : Type} [Fintype Y] [DecidableEq Y] (A : PauliList Y) (hA : A.Commuting) (hI : A.Indep) {c : ℕ} (w : Fin c → BinVec Y)
    (hw : ∀ i j, symp (w i) (A.bin j) = 0) (hind : LinearIndependent (ZMod 2) (Sum.elim w A.bin)) (z : (Fin c → ZMod 2) → ℂ)
    (hz : ∀ x, z x = 1 ∨ z x = -1) :
    let P : (Fin c → ZMod 2) → Matrix (Y → Fin 2) (Y → Fin 2) ℂ := fun x => z x • pauliOp (∑ i, x i • w i)
    (∀ x, P x * A.proj 0 = A.proj 0 * P x) ∧
    ∀ x x', ((P x * A.proj 0)ᴴ * (P x' * A.proj 0)).trace = if x = x' then 2 ^ A.k else 0 := by
  intro P
  have hc : ∀ x, P x * A.proj 0 = A.proj 0 * P x := by
    intro x
    have h1 : ∀ j, symp (∑ i, x i • w i) (A.bin j) = 0 := by
      intro j
      rw [l33_symp_comm, symp_sum_right]
      refine sum_eq_zero fun i _ => ?_
      rw [symp_smul_right, l33_symp_comm, hw, mul_zero]
    show (z x • pauliOp (∑ i, x i • w i)) * A.proj 0 = A.proj 0 * (z x • pauliOp (∑ i, x i • w i))
    rw [Matrix.smul_mul, Matrix.mul_smul, l33_pauli_comm_proj A _ h1]
  refine ⟨hc, fun x x' => ?_⟩
  have hsq := l33_proj0_sq A hA
  have hstar : (P x)ᴴ = P x := by
    show (z x • pauliOp (∑ i, x i • w i))ᴴ = z x • pauliOp (∑ i, x i • w i)
    rw [conjTranspose_smul, l33_pauliOp_herm]
    rcases hz x with h | h <;> rw [h] <;> simp
  have h1 : ((P x * A.proj 0)ᴴ * (P x' * A.proj 0)).trace = (A.proj 0 * (P x * P x')).trace := by
    rw [conjTranspose_mul, l33_proj0_herm A hA, hstar]
    calc (A.proj 0 * P x * (P x' * A.proj 0)).trace = (A.proj 0 * P x * P x' * A.proj 0).trace := by rw [Matrix.mul_assoc (A.proj 0 * P x)]
      _ = (A.proj 0 * (A.proj 0 * P x * P x')).trace := trace_mul_comm _ _
      _ = (A.proj 0 * (P x * P x')).trace := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hsq, Matrix.mul_assoc]
  rw [h1]
  by_cases h : x = x'
  · subst h
    have h2 : P x * P x = 1 := by
      show (z x • pauliOp (∑ i, x i • w i)) * (z x • pauliOp (∑ i, x i • w i)) = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, l33_pauliOp_sq, smul_smul]
      rcases hz x with h | h <;> rw [h] <;> simp
    rw [if_pos rfl, h2, Matrix.mul_one, l33_trace_proj A hA hI]
  · rw [if_neg h]
    obtain ⟨a, ha, h2⟩ := pauli_add (∑ i, x i • w i) (∑ i, x' i • w i)
    have h3 : P x * P x' = (z x * z x' * a⁻¹) • pauliOp (∑ i, x i • w i + ∑ i, x' i • w i) := by
      show (z x • pauliOp (∑ i, x i • w i)) * (z x' • pauliOp (∑ i, x' i • w i)) = _
      rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    have h4 : ∑ i, x i • w i + ∑ i, x' i • w i ∉ A.space := by
      intro h5
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h5
      have h6 := Fintype.linearIndependent_iff.mp hind (Sum.elim (fun i => x i + x' i) d) (by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, add_smul, sum_add_distrib]
        rw [hd]
        exact add_self_vec _)
      refine h (funext fun i => ?_)
      have h7 := h6 (Sum.inl i)
      rw [Sum.elim_inl] at h7
      have h8 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact h8 _ _ h7
    rw [h3, Matrix.mul_smul, trace_smul, l33_trace_proj_pauli_out A _ h4, smul_zero]

/-! ### The decomposition -/

/-- The restrictions of an adapted basis to `U` are independent. -/
lemma indep_in {C : PauliList D} {U : Finset D} (F : Form C U) :
    LinearIndependent (ZMod 2) (Sum.elim (Sum.elim (Sum.elim (fun i => rin U (F.e i)) fun i => rin U (F.f i)) fun i => rin U (F.g i)) fun k => rin U (F.s k)) := by
  let pos : ((Fin F.p ⊕ Fin F.p) ⊕ Fin F.q) ⊕ Fin F.m → ↥U × Fin 2 :=
    Sum.elim (Sum.elim (Sum.elim (fun i => (F.α (Sum.inl i), 0)) fun i => (F.α (Sum.inl i), 1)) fun j => (F.α (Sum.inr (Sum.inl j)), 1))
      fun k => (F.α (Sum.inr (Sum.inr k)), 1)
  have hpos : Function.Injective pos := by
    rintro (((i | i) | i) | i) (((j | j) | j) | j) h <;> simp_all [pos, F.α_inj.eq_iff]
  refine LinearIndependent.of_comp F.φU.toLinearMap ?_
  convert (Pi.linearIndependent_single_one (↥U × Fin 2) (ZMod 2)).comp pos hpos using 1
  funext x
  rcases x with ((i | i) | i) | i
  · exact F.e_in i
  · exact F.f_in i
  · exact F.g_in i
  · exact F.s_in i

/-- The restrictions of an adapted basis to the complement are independent. -/
lemma indep_out {C : PauliList D} {U : Finset D} (F : Form C U) :
    LinearIndependent (ZMod 2) (Sum.elim (Sum.elim (Sum.elim (fun i => rout U (F.e i)) fun i => rout U (F.f i)) fun i => rout U (F.g i)) fun k => rout U (F.t k)) := by
  let pos : ((Fin F.p ⊕ Fin F.p) ⊕ Fin F.q) ⊕ Fin F.l → {x : D // x ∉ U} × Fin 2 :=
    Sum.elim (Sum.elim (Sum.elim (fun i => (F.β (Sum.inl i), 0)) fun i => (F.β (Sum.inl i), 1)) fun j => (F.β (Sum.inr (Sum.inl j)), 1))
      fun k => (F.β (Sum.inr (Sum.inr k)), 1)
  have hpos : Function.Injective pos := by
    rintro (((i | i) | i) | i) (((j | j) | j) | j) h <;> simp_all [pos, F.β_inj.eq_iff]
  refine LinearIndependent.of_comp F.φV.toLinearMap ?_
  convert (Pi.linearIndependent_single_one ({x : D // x ∉ U} × Fin 2) (ZMod 2)).comp pos hpos using 1
  funext x
  rcases x with ((i | i) | i) | i
  · exact F.e_out i
  · exact F.f_out i
  · exact F.g_out i
  · exact F.t_out i

/-- **The projector of a syndrome as a sum over cosets.**  `A` and `B` generate the stabilizers with syndrome `s` that are supported on `U` and on the
complement; for each `t` the Pauli operators `P_t` (with a sign) and `P'_t` form a representative `h_t = P_t ⊗ P'_t` of one coset. -/
theorem coset_decomposition (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (s : Fin C.r → ZMod 2) (U : Finset D) :
    ∃ (A : PauliList ↥U) (B : PauliList {x : D // x ∉ U}) (P : (Fin (chi C.space (U : Set D)) → ZMod 2) → Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ)
      (P' : (Fin (chi C.space (U : Set D)) → ZMod 2) → Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ),
      A.Commuting ∧ A.Indep ∧ B.Commuting ∧ B.Indep ∧ P 0 = 1 ∧ P' 0 = 1 ∧
      (∀ v, v ∈ supportedIn C.space (U : Set D) ↔ ∃ u ∈ A.space, v = glue U (u, 0)) ∧
      (∀ v, v ∈ supportedIn C.space (U : Set D)ᶜ ↔ ∃ u ∈ B.space, v = glue U (0, u)) ∧
      (∀ j, cutTensor U (A.check j) 1 * C.proj s = C.proj s) ∧ (∀ j, cutTensor U 1 (B.check j) * C.proj s = C.proj s) ∧
      (∀ t, ∃ v ∈ C.space, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ P t = z • pauliOp (rin U v) ∧ P' t = pauliOp (rout U v) ∧ cutTensor U (P t) (P' t) * C.proj s = C.proj s) ∧
      C.proj s = ((2 : ℂ) ^ chi C.space (U : Set D))⁻¹ • ∑ t, cutTensor U (P t * A.proj 0) (P' t * B.proj 0) ∧
      (∀ t, P t * A.proj 0 = A.proj 0 * P t) ∧ (∀ t, P' t * B.proj 0 = B.proj 0 * P' t) ∧
      (∀ t t', ((P t * A.proj 0)ᴴ * (P t' * A.proj 0)).trace =
        if t = t' then 2 ^ (U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) else 0) ∧
      (∀ t t', ((P' t * B.proj 0)ᴴ * (P' t' * B.proj 0)).trace =
        if t = t' then 2 ^ (Uᶜ.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ)) else 0) := by
  obtain ⟨F⟩ := exists_form C hC U
  set χ := chi C.space (U : Set D) with hχ
  have hcard : Fintype.card ((Fin F.p ⊕ Fin F.p) ⊕ Fin F.q) = χ := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hχ, F.chi_eq, two_mul]
  let ε : Fin χ ≃ (Fin F.p ⊕ Fin F.p) ⊕ Fin F.q := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin χ → BinVec D := fun i => Sum.elim (Sum.elim F.e F.f) F.g (ε i)
  have hv : ∀ i, v i ∈ C.space := by
    intro i
    show Sum.elim (Sum.elim F.e F.f) F.g (ε i) ∈ C.space
    rcases ε i with (j | j) | j
    · exact F.e_mem j
    · exact F.f_mem j
    · exact F.g_mem j
  -- the signed list
  let b : Fin (χ + (F.m + F.l)) → BinVec D := Fin.append v (Fin.append F.s F.t)
  have hb : Submodule.span (ZMod 2) (Set.range b) = (shiftSign C s).space := by
    show _ = C.space
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx => ?_
    · rintro _ ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · show Fin.append v _ (Fin.castAdd _ i) ∈ C.space
        rw [Fin.append_left]
        exact hv i
      · show Fin.append v _ (Fin.natAdd _ i) ∈ C.space
        rw [Fin.append_right]
        refine Fin.addCases (fun k => ?_) (fun k => ?_) i
        · rw [Fin.append_left]
          exact F.s_mem k
        · rw [Fin.append_right]
          exact F.t_mem k
    · have h1 : ∀ y, Sum.elim (Sum.elim F.e F.f) F.g y ∈ Submodule.span (ZMod 2) (Set.range b) := by
        intro y
        refine Submodule.subset_span ⟨Fin.castAdd _ (ε.symm y), ?_⟩
        show Fin.append v _ (Fin.castAdd _ (ε.symm y)) = _
        rw [Fin.append_left]
        exact congrArg _ (ε.apply_symm_apply y)
      have h2 : ∀ k, F.s k ∈ Submodule.span (ZMod 2) (Set.range b) := by
        intro k
        refine Submodule.subset_span ⟨Fin.natAdd _ (Fin.castAdd _ k), ?_⟩
        show Fin.append v _ (Fin.natAdd _ (Fin.castAdd _ k)) = _
        rw [Fin.append_right, Fin.append_left]
      have h3 : ∀ k, F.t k ∈ Submodule.span (ZMod 2) (Set.range b) := by
        intro k
        refine Submodule.subset_span ⟨Fin.natAdd _ (Fin.natAdd _ k), ?_⟩
        show Fin.append v _ (Fin.natAdd _ (Fin.natAdd _ k)) = _
        rw [Fin.append_right, Fin.append_right]
      obtain ⟨a, b', c, d, h, rfl⟩ := F.span x hx
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inl (Sum.inl i)))
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inl (Sum.inr i)))
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 (Sum.inr i))
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h2 i)
      · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h3 i)
  have hCs : (shiftSign C s).Commuting := hC
  have hps : (shiftSign C s).proj 0 = C.proj s := (shiftSign_proj C s 0).trans (congrArg C.proj (zero_add s))
  have hVs : (shiftSign C s).Valid := by
    show (shiftSign C s).proj 0 ≠ 0
    rw [hps]
    exact (proj_rank C hC hI s).2.2
  obtain ⟨σ, hσ⟩ := exists_signed_list (shiftSign C s) hCs hVs b hb
  let L : PauliList D := ⟨χ + (F.m + F.l), b, σ⟩
  have hbS : ∀ j, b j ∈ C.space := fun j => by
    have h1 : b j ∈ Submodule.span (ZMod 2) (Set.range b) := Submodule.subset_span ⟨j, rfl⟩
    rw [hb] at h1
    exact h1
  have hLc : L.Commuting := fun i j => l33_iso C hC (hbS i) (hbS j)
  let LV : PauliList D := ⟨χ, v, fun i => σ (Fin.castAdd _ i)⟩
  let A : PauliList ↥U := ⟨F.m, fun k => rin U (F.s k), fun k => σ (Fin.natAdd _ (Fin.castAdd _ k))⟩
  let B : PauliList {x : D // x ∉ U} := ⟨F.l, fun k => rout U (F.t k), fun k => σ (Fin.natAdd _ (Fin.natAdd _ k))⟩
  have hs : ∀ k, glue U (rin U (F.s k), 0) = F.s k := fun k => by
    have h := glue_rs U (F.s k)
    rwa [F.s_out] at h
  have ht : ∀ k, glue U (0, rout U (F.t k)) = F.t k := fun k => by
    have h := glue_rs U (F.t k)
    rwa [F.t_in] at h
  have hL : L = cat LV (cat (liftU U A) (liftV U B)) := by
    have h1 : b = Fin.append v (Fin.append (fun k => glue U (rin U (F.s k), 0)) fun k => glue U (0, rout U (F.t k))) := by
      simp only [hs, ht]
      rfl
    have h2 : σ = Fin.append (fun i => σ (Fin.castAdd _ i)) (Fin.append (fun k => σ (Fin.natAdd _ (Fin.castAdd _ k))) fun k => σ (Fin.natAdd _ (Fin.natAdd _ k))) := by
      rw [Fin.append_castAdd_natAdd (f := fun i => σ (Fin.natAdd χ i)), Fin.append_castAdd_natAdd]
    show (⟨χ + (F.m + F.l), b, σ⟩ : PauliList D) = ⟨χ + (F.m + F.l), _, _⟩
    exact congrArg₂ (fun x y => (⟨χ + (F.m + F.l), x, y⟩ : PauliList D)) h1 h2
  have hLp : L.proj 0 = C.proj s := (proj_zero_eq hLc hCs hσ).trans hps
  have hproj : C.proj s = LV.proj 0 * cutTensor U (A.proj 0) (B.proj 0) := by
    rw [← hLp, hL, cat_proj, cat_proj, liftU_proj, liftV_proj, cutTensor_mul, Matrix.mul_one, Matrix.one_mul]
  -- products with the vectors on one side
  have hk1 : ∀ k, ∀ w ∈ C.space, symp (rin U (F.s k)) (rin U w) = 0 := by
    intro k w hw
    have h1 := (symp_split U (F.s k) w).symm.trans (l33_iso C hC (F.s_mem k) hw)
    rwa [F.s_out, l33_symp_comm 0, symp_zero_right, add_zero] at h1
  have hk2 : ∀ k, ∀ w ∈ C.space, symp (rout U (F.t k)) (rout U w) = 0 := by
    intro k w hw
    have h1 := (symp_split U (F.t k) w).symm.trans (l33_iso C hC (F.t_mem k) hw)
    rwa [F.t_in, l33_symp_comm 0, symp_zero_right, zero_add] at h1
  have hAc : A.Commuting := fun i j => hk1 i _ (F.s_mem j)
  have hBc : B.Commuting := fun i j => hk2 i _ (F.t_mem j)
  have hLVc : LV.Commuting := fun i j => l33_iso C hC (hv i) (hv j)
  have hiA : LinearIndependent (ZMod 2) (Sum.elim (fun i => rin U (v i)) A.bin) := by
    convert (indep_in F).comp (Sum.map ε id) (ε.injective.sumMap Function.injective_id) using 1
    funext x
    rcases x with i | k
    · show rin U (Sum.elim (Sum.elim F.e F.f) F.g (ε i)) = Sum.elim (Sum.elim (fun i => rin U (F.e i)) fun i => rin U (F.f i)) (fun i => rin U (F.g i)) (ε i)
      rcases ε i with (j | j) | j <;> rfl
    · rfl
  have hiB : LinearIndependent (ZMod 2) (Sum.elim (fun i => rout U (v i)) B.bin) := by
    convert (indep_out F).comp (Sum.map ε id) (ε.injective.sumMap Function.injective_id) using 1
    funext x
    rcases x with i | k
    · show rout U (Sum.elim (Sum.elim F.e F.f) F.g (ε i)) = Sum.elim (Sum.elim (fun i => rout U (F.e i)) fun i => rout U (F.f i)) (fun i => rout U (F.g i)) (ε i)
      rcases ε i with (j | j) | j <;> rfl
    · rfl
  have hAi : A.Indep := hiA.comp Sum.inr Sum.inr_injective
  have hBi : B.Indep := hiB.comp Sum.inr Sum.inr_injective
  choose z hz hG using fun x => G_sign LV hLVc x
  have hin : ∀ x, rin U (l33_g LV x) = ∑ i, x i • rin U (v i) := fun x => by
    show rin U (∑ i, x i • v i) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_smul _ _ _
  have hout : ∀ x, rout U (l33_g LV x) = ∑ i, x i • rout U (v i) := fun x => by
    show rout U (∑ i, x i • v i) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_smul _ _ _
  let P : (Fin χ → ZMod 2) → Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ := fun x => z x • pauliOp (∑ i, x i • rin U (v i))
  let P' : (Fin χ → ZMod 2) → Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ := fun x => (1 : ℂ) • pauliOp (∑ i, x i • rout U (v i))
  have hcut : ∀ x, cutTensor U (P x) (P' x) = l33_G LV.check x := by
    intro x
    show cutTensor U (z x • pauliOp (∑ i, x i • rin U (v i))) ((1 : ℂ) • pauliOp (∑ i, x i • rout U (v i))) = _
    rw [hG x, cutTensor_smul, mul_one, ← hin, ← hout, ← pauli_cutTensor]
  obtain ⟨fA1, fA2⟩ := factor A hAc hAi (fun i => rin U (v i)) (fun i j => (l33_symp_comm _ _).trans (hk1 j _ (hv i))) hiA z hz
  obtain ⟨fB1, fB2⟩ := factor B hBc hBi (fun i => rout U (v i)) (fun i j => (l33_symp_comm _ _).trans (hk2 j _ (hv i))) hiB (fun _ => 1) fun _ => Or.inl rfl
  have hAk : A.k = U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) := by
    show Fintype.card ↥U - Module.finrank (ZMod 2) A.space = _
    rw [l33_finrank_space A hAi, F.dim_in, Fintype.card_coe]
  have hBk : B.k = Uᶜ.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) := by
    show Fintype.card {x : D // x ∉ U} - Module.finrank (ZMod 2) B.space = _
    rw [l33_finrank_space B hBi, F.dim_out, Fintype.card_subtype_compl, Fintype.card_coe, card_compl]
  have hLVs : ∀ x, l33_g LV x ∈ C.space := fun x => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i)
  have hGp : ∀ x, l33_G LV.check x * C.proj s = C.proj s := by
    intro x
    rw [hproj, ← Matrix.mul_assoc, G_mul_proj LV hLVc x 0]
    have h1 : ∑ j, x j * (0 : Fin LV.r → ZMod 2) j = 0 := sum_eq_zero fun j _ => mul_zero _
    rw [h1, show zs 0 = 1 from if_neg zero_ne_one, one_smul]
  rw [hAk] at fA2
  rw [hBk] at fB2
  have hLc' : (cat LV (cat (liftU U A) (liftV U B))).Commuting := hL ▸ hLc
  have hLp' : (cat LV (cat (liftU U A) (liftV U B))).proj 0 = C.proj s := hL ▸ hLp
  have h00 : l33_g LV 0 = 0 := sum_eq_zero fun j _ => zero_smul _ _
  have hz0 : z 0 = 1 := by
    have h1 := hG 0
    rw [l33_G_zero LV, h00, pauliOp_zero_vec] at h1
    have h2 := congrFun (congrFun h1 (fun _ => 0)) (fun _ => 0)
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have hP0 : P 0 = 1 := by
    show z 0 • pauliOp (∑ i, (0 : Fin χ → ZMod 2) i • rin U (v i)) = 1
    rw [← hin, h00, map_zero, pauliOp_zero_vec, hz0, one_smul]
  have hP0' : P' 0 = 1 := by
    show (1 : ℂ) • pauliOp (∑ i, (0 : Fin χ → ZMod 2) i • rout U (v i)) = 1
    rw [← hout, h00, map_zero, pauliOp_zero_vec, one_smul]
  refine ⟨A, B, P, P', hAc, hAi, hBc, hBi, hP0, hP0', ?_, ?_, ?_, ?_, ?_, ?_, fA1, fB1, fA2, fB2⟩
  · intro x
    rw [mem_in]
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨a, b', c, d, h, rfl⟩ := F.span x hx
      simp only [map_add, map_sum, map_smul, F.s_out, smul_zero, sum_const_zero, zero_add] at h0
      have h1 := Fintype.linearIndependent_iff.mp (indep_out F) (Sum.elim (Sum.elim (Sum.elim a b') c) h) (by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        exact h0)
      have ha : a = 0 := funext fun i => h1 (Sum.inl (Sum.inl (Sum.inl i)))
      have hb' : b' = 0 := funext fun i => h1 (Sum.inl (Sum.inl (Sum.inr i)))
      have hc : c = 0 := funext fun i => h1 (Sum.inl (Sum.inr i))
      have hh : h = 0 := funext fun i => h1 (Sum.inr i)
      refine ⟨∑ k, d k • rin U (F.s k), Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
      rw [ha, hb', hc, hh]
      simp only [Pi.zero_apply, zero_smul, sum_const_zero, zero_add, add_zero]
      have h2 : ((∑ k, d k • rin U (F.s k), 0) : BinVec ↥U × BinVec {x : D // x ∉ U}) = ∑ k, d k • (rin U (F.s k), 0) := by
        rw [Prod.ext_iff]
        constructor
        · rw [Prod.fst_sum]
          rfl
        · rw [Prod.snd_sum]
          exact (sum_eq_zero fun k _ => smul_zero _).symm
      rw [h2, map_sum]
      exact sum_congr rfl fun k _ => by rw [map_smul, hs]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, rout_glue U _⟩
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hu
      have hd' : ∑ k, d k • rin U (F.s k) = u := hd
      have h2 : ((u, 0) : BinVec ↥U × BinVec {x : D // x ∉ U}) = ∑ k, d k • (rin U (F.s k), 0) := by
        rw [Prod.ext_iff]
        constructor
        · rw [Prod.fst_sum]
          exact hd'.symm
        · rw [Prod.snd_sum]
          exact (sum_eq_zero fun k _ => smul_zero _).symm
      rw [h2, map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul, hs]
        exact Submodule.smul_mem _ _ (F.s_mem k)
  · intro x
    rw [mem_out]
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨a, b', c, d, h, rfl⟩ := F.span x hx
      simp only [map_add, map_sum, map_smul, F.t_in, smul_zero, sum_const_zero, add_zero] at h0
      have h1 := Fintype.linearIndependent_iff.mp (indep_in F) (Sum.elim (Sum.elim (Sum.elim a b') c) d) (by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
        exact h0)
      have ha : a = 0 := funext fun i => h1 (Sum.inl (Sum.inl (Sum.inl i)))
      have hb' : b' = 0 := funext fun i => h1 (Sum.inl (Sum.inl (Sum.inr i)))
      have hc : c = 0 := funext fun i => h1 (Sum.inl (Sum.inr i))
      have hd : d = 0 := funext fun i => h1 (Sum.inr i)
      refine ⟨∑ k, h k • rout U (F.t k), Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
      rw [ha, hb', hc, hd]
      simp only [Pi.zero_apply, zero_smul, sum_const_zero, zero_add]
      have h2 : ((0, ∑ k, h k • rout U (F.t k)) : BinVec ↥U × BinVec {x : D // x ∉ U}) = ∑ k, h k • (0, rout U (F.t k)) := by
        rw [Prod.ext_iff]
        constructor
        · rw [Prod.fst_sum]
          exact (sum_eq_zero fun k _ => smul_zero _).symm
        · rw [Prod.snd_sum]
          rfl
      rw [h2, map_sum]
      exact sum_congr rfl fun k _ => by rw [map_smul, ht]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, rin_glue U _⟩
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hu
      have hd' : ∑ k, d k • rout U (F.t k) = u := hd
      have h2 : ((0, u) : BinVec ↥U × BinVec {x : D // x ∉ U}) = ∑ k, d k • (0, rout U (F.t k)) := by
        rw [Prod.ext_iff]
        constructor
        · rw [Prod.fst_sum]
          exact (sum_eq_zero fun k _ => smul_zero _).symm
        · rw [Prod.snd_sum]
          exact hd'.symm
      rw [h2, map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [map_smul, ht]
        exact Submodule.smul_mem _ _ (F.t_mem k)
  · intro j
    have h1 := l33_check_proj _ hLc' (Fin.natAdd LV.r (Fin.castAdd (liftV U B).r j))
    rw [cat_check_right LV (cat (liftU U A) (liftV U B)) (Fin.castAdd (liftV U B).r j), cat_check_left (liftU U A) (liftV U B) j, hLp'] at h1
    rw [← liftU_check]
    exact h1
  · intro j
    have h1 := l33_check_proj _ hLc' (Fin.natAdd LV.r (Fin.natAdd (liftU U A).r j))
    rw [cat_check_right LV (cat (liftU U A) (liftV U B)) (Fin.natAdd (liftU U A).r j), cat_check_right (liftU U A) (liftV U B) j, hLp'] at h1
    rw [← liftV_check]
    exact h1
  · intro t
    refine ⟨l33_g LV t, hLVs t, z t, hz t, ?_, ?_, ?_⟩
    · show z t • pauliOp (∑ i, t i • rin U (v i)) = _
      rw [hin]
    · show (1 : ℂ) • pauliOp (∑ i, t i • rout U (v i)) = _
      rw [hout, one_smul]
    · rw [hcut]
      exact hGp t
  · rw [hproj, l33_proj0 LV, Matrix.smul_mul, sum_mul]
    show ((2 : ℂ) ^ χ)⁻¹ • _ = _
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [← hcut, cutTensor_mul]

/-- The coefficient of the normalized Schmidt decomposition: `2^{-c} 2^{(|U|-a)/2} 2^{(|Uᶜ|-b)/2} / 2^{(n-r)/2} = 2^{-c/2}` for `n = |U| + |Uᶜ|` and
`r = a + b + c`. -/
lemma schmidt_coefficient (u u' a b c : ℝ) :
    (2 : ℝ) ^ (-c) * 2 ^ ((u - a) / 2) * 2 ^ ((u' - b) / 2) / 2 ^ ((u + u' - (a + b + c)) / 2) = 2 ^ (-c / 2) := by
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
  congr 1
  ring

/-! ### The maximally mixed code state -/

/-- The maximally mixed code state is `2^{-n}` times the sum of the stabilizer group. -/
theorem omega_expansion (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) :
    C.omega = ((2 : ℂ) ^ Fintype.card D)⁻¹ • ∑ e : Fin C.r → ZMod 2, l33_G C.check e ∧
    (∀ e, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ l33_G C.check e = z • pauliOp (l33_g C e)) ∧ (∀ e, l33_G C.check e ∈ stabGroup C) ∧
    Function.Injective (l33_g C) ∧ ∀ v, v ∈ C.space ↔ ∃ e, l33_g C e = v := by
  refine ⟨?_, G_sign C hC, fun e => ?_, fun e e' h => ?_, fun v => ?_⟩
  · rw [PauliList.omega, l33_proj0, smul_smul, ← l33_k_add C hC hI, pow_add, mul_inv]
  · refine Submonoid.list_prod_mem _ fun x hx => ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    split_ifs
    · exact Submonoid.subset_closure ⟨j, rfl⟩
    · exact Submonoid.one_mem _
  · have h1 : l33_g C (e + e') = 0 := by
      rw [l33_g_add, h]
      exact add_self_vec _
    have h2 := l33_g_inj C hI h1
    have h3 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact funext fun j => h3 _ _ (congrFun h2 j)
  · exact Submodule.mem_span_range_iff_exists_fun (ZMod 2)

/-- The partial trace of a tensor product. -/
lemma ptrace_cutTensor (U : Finset D) (M : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ) (N : Matrix ({x : D // x ∉ U} → Fin 2) ({x : D // x ∉ U} → Fin 2) ℂ) :
    ptrace U (cutTensor U M N) = N.trace • M := by
  have hi : ∀ (a : ↥U → Fin 2) (c : {x : D // x ∉ U} → Fin 2), (fun q : ↥U => glueCfg U a c q) = a := fun a c => funext fun q => l33_glue_in U a c q.1 q.2
  have ho : ∀ (a : ↥U → Fin 2) (c : {x : D // x ∉ U} → Fin 2), (fun q : {x : D // x ∉ U} => glueCfg U a c q) = c := fun a c => funext fun q => l33_glue_out U a c q.1 q.2
  ext a b
  show ∑ c : {x : D // x ∉ U} → Fin 2, M (fun q => glueCfg U a c q) (fun q => glueCfg U b c q) * N (fun q => glueCfg U a c q) (fun q => glueCfg U b c q) = N.trace * M a b
  simp only [hi, ho]
  rw [← mul_sum, mul_comm]
  rfl

/-- **The reduced state is a normalized projector**: tracing out the complement keeps the stabilizers supported on `U`, and `ω_U` is the projector onto
their joint eigenspace divided by its rank `2^{|U| - dim S_U}`. -/
theorem reduced_projector (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    ∃ A : PauliList ↥U, A.Commuting ∧ A.Indep ∧ (∀ v, v ∈ supportedIn C.space (U : Set D) ↔ ∃ u ∈ A.space, v = glue U (u, 0)) ∧
      (∀ j, cutTensor U (A.check j) 1 * C.proj 0 = C.proj 0) ∧ A.k = U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) ∧
      ptrace U C.omega = A.omega := by
  obtain ⟨A, B, P, P', hA, hAi, hB, hBi, hP, hP', hs, hs', hc, -, -, hdec, -, -, htA, htB⟩ := coset_decomposition C hC hI 0 U
  have hAk : (2 : ℂ) ^ A.k = 2 ^ (U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) := by
    have h1 := htA 0 0
    rw [if_pos rfl, hP, Matrix.one_mul, l33_proj0_herm A hA, l33_proj0_sq A hA, l33_trace_proj A hA hAi] at h1
    exact h1
  have hAk' : A.k = U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) := by
    have h1 : ((2 ^ A.k : ℕ) : ℂ) = ((2 ^ (U.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D))) : ℕ) : ℂ) := by
      push_cast
      exact hAk
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h1)
  refine ⟨A, hA, hAi, hs, hc, hAk', ?_⟩
  have htr : ∀ t, (P' t * B.proj 0).trace = if t = 0 then 2 ^ (Uᶜ.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ)) else 0 := by
    intro t
    have h1 := htB 0 t
    rw [hP', Matrix.one_mul, l33_proj0_herm B hB, trace_mul_comm, Matrix.mul_assoc, l33_proj0_sq B hB] at h1
    rw [h1]
    exact if_congr eq_comm rfl rfl
  rw [PauliList.omega, PauliList.omega, hdec, l33_ptrace_smul, l33_ptrace_smul, l33_ptrace_sum]
  simp only [ptrace_cutTensor, htr, ite_smul, zero_smul]
  rw [sum_ite_eq' univ, if_pos (mem_univ _), hP, Matrix.one_mul, smul_smul, smul_smul]
  congr 1
  have h1 := chi_add_finrank C.space (U : Set D)
  have h2 := l33_k_add C hC hI
  have h3 := l33_finrank_space C hI
  have h4 := card_add_card_compl U
  obtain ⟨m, hm, -⟩ := reduced_flat C hC hI U
  obtain ⟨m', hm', -⟩ := reduced_flat C hC hI Uᶜ
  rw [coe_compl] at hm'
  have h6 : C.k + chi C.space (U : Set D) = A.k + (Uᶜ.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ)) := by
    rw [hAk']
    omega
  have h7 : (2 : ℂ) ^ C.k * 2 ^ chi C.space (U : Set D) = 2 ^ A.k * 2 ^ (Uᶜ.card - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ)) := by
    rw [← pow_add, ← pow_add, h6]
  have h8 : ∀ m : ℕ, (2 : ℂ) ^ m ≠ 0 := fun m => pow_ne_zero m two_ne_zero
  rw [← mul_inv, h7, mul_inv, mul_assoc, inv_mul_cancel₀ (h8 _), mul_one]

/-- The entropies of the maximally mixed code state on both sides and on all qubits. -/
theorem entropies (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) :
    vnEntropy (ptrace U C.omega) = (U.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) ∧
    vnEntropy (ptrace Uᶜ C.omega) = (Uᶜ.card : ℝ) - Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) ∧
    vnEntropy C.omega = (Fintype.card D : ℝ) - Module.finrank (ZMod 2) C.space := by
  obtain ⟨m, hm, -, -, h1⟩ := reduced_flat C hC hI U
  obtain ⟨m', hm', -, -, h2⟩ := reduced_flat C hC hI Uᶜ
  rw [coe_compl] at hm'
  have h3 := l33_k_add C hC hI
  have h4 := l33_finrank_space C hI
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, ← hm]
    push_cast
    ring
  · rw [h2, ← hm']
    push_cast
    ring
  · rw [l33_entropy_omega C hC hI, h4, ← h3]
    push_cast
    ring

/-! ### Correctable regions -/

/-- A vector on `U` is orthogonal to the projection `p_U S` if and only if it commutes with all stabilizers. -/
lemma complement_iff (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) (u : BinVec ↥U) :
    (∀ w ∈ S, symp (rin U w) u = 0) ↔ glue U (u, 0) ∈ normalizer S := by
  rw [mem_normalizer]
  refine forall₂_congr fun w _ => ?_
  rw [symp_split U, rin_glue, rout_glue, symp_zero_right, add_zero]

/-- The kernel of the projection of `S` to `U` consists of the vectors supported on the complement: `dim p_U S + dim S_Uᶜ = dim S`, and therefore
`χ_U = dim p_U S - dim S_U`. -/
theorem projection_dim (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) :
    Module.finrank (ZMod 2) (S.map (rin U)) + Module.finrank (ZMod 2) (supportedIn S (U : Set D)ᶜ) = Module.finrank (ZMod 2) S ∧
    chi S (U : Set D) + Module.finrank (ZMod 2) (supportedIn S (U : Set D)) = Module.finrank (ZMod 2) (S.map (rin U)) := by
  have h1 : Module.finrank (ZMod 2) (S.map (rin U)) + Module.finrank (ZMod 2) (supportedIn S (U : Set D)ᶜ) = Module.finrank (ZMod 2) S := by
    have hr := LinearMap.finrank_range_add_finrank_ker ((rin U).domRestrict S)
    rw [LinearMap.range_domRestrict] at hr
    have hk : Submodule.map S.subtype (LinearMap.ker ((rin U).domRestrict S)) = supportedIn S (U : Set D)ᶜ := by
      ext v
      rw [mem_out, Submodule.mem_map]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s.2, LinearMap.mem_ker.mp hs⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨v, h1⟩, LinearMap.mem_ker.mpr h2, rfl⟩
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker ((rin U).domRestrict S)), hk] at hr
    exact hr
  have h2 := chi_add_finrank S (U : Set D)
  exact ⟨h1, by omega⟩

/-- **Correctable regions.**  If the erasure of `U` is correctable, a vector supported on `U` that commutes with every stabilizer is a stabilizer:
`(p_U S)^⊥ = S^⊥ ∩ F₂^{2U} = S_U`.  Hence `dim p_U S = 2|U| - dim S_U` and `χ_U = 2(|U| - dim S_U)`. -/
theorem correctable_complement (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (hU : C.Correctable U) :
    supportedIn (normalizer C.space) (U : Set D) = supportedIn C.space (U : Set D) ∧
    Module.finrank (ZMod 2) (C.space.map (rin U)) + Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) = 2 * U.card ∧
    chi C.space (U : Set D) + 2 * Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)) = 2 * U.card := by
  have h1 := l33_dim_identity C hC hI U hU
  have h2 := projection_dim C.space U
  have h3 := l33_finrank_space C hI
  refine ⟨?_, by omega, by omega⟩
  ext v
  rw [l33_mem_supportedIn, l33_mem_supportedIn]
  refine and_congr_left fun hv => ⟨fun h => ?_, fun h => (mem_normalizer _ _).mpr fun w hw => l33_iso C hC hw h⟩
  refine l33_no_logical C hC hI U hU v (fun q hq i => hv q hq i) fun j => ?_
  rw [l33_symp_comm]
  exact (mem_normalizer _ _).mp h _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Expectation values in a code state: a Pauli operator that anticommutes with a stabilizer has expectation value zero, and a stabilizer has the
expectation value given by its sign. -/
theorem expectation (C : PauliList D) (hC : C.Commuting) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) (hρ : C.IsCodeState ρ) :
    (∀ v, (∃ j, symp v (C.bin j) = 1) → (ρ * pauliOp v).trace = 0) ∧
    ∀ v (z : ℂ), z • pauliOp v ∈ stabGroup C → z * (ρ * pauliOp v).trace = 1 := by
  have hfix : ∀ g ∈ stabGroup C, g * ρ = ρ := by
    intro g hg
    rw [← hρ.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, group_proj C hC hg]
  have hfix' : ∀ j, ρ * C.check j = ρ := by
    intro j
    have h1 := l33_check_proj C hC j
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_mul, l33_proj0_herm C hC, l33_check_herm] at h2
    rw [← hρ.2, Matrix.mul_assoc, h2]
  constructor
  · rintro v ⟨j, hj⟩
    have h1 : pauliOp v * C.check j = -(C.check j * pauliOp v) := by
      show pauliOp v * ((if C.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j)) = -(((if C.sign j = 1 then (-1 : ℂ) else 1) • pauliOp (C.bin j)) * pauliOp v)
      rw [Matrix.mul_smul, Matrix.smul_mul, l33_pauliOp_anti v _ hj, smul_neg]
    have h2 : (ρ * pauliOp v).trace = -(ρ * pauliOp v).trace := by
      calc (ρ * pauliOp v).trace = (C.check j * ρ * pauliOp v).trace := by rw [hfix _ (Submonoid.subset_closure ⟨j, rfl⟩)]
        _ = (ρ * (pauliOp v * C.check j)).trace := by rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
        _ = -(ρ * pauliOp v).trace := by rw [h1, Matrix.mul_neg, trace_neg, ← Matrix.mul_assoc, hfix' j]
    exact self_eq_neg.mp h2
  · intro v z hz
    have h1 := hfix _ hz
    have h2 : (z • pauliOp v * ρ).trace = 1 := by
      rw [h1]
      exact hρ.1.2
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm] at h2
    exact h2

/-! ### Correct probabilities without the correct state -/

/-- **Correct probabilities alone.**  If the operators `K_i` of one syndrome give the probability `tr (Π ρ)` for every state, then `∑ K_i† K_i = Π` and
`K_i = K_i Π`.  The converse holds, and the action within the eigenspace is not determined: `V Π` has the same probabilities for every unitary `V`. -/
theorem probabilities_only {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] (Q : Matrix n n ℂ) (hQ : Q * Q = Q) (hQ' : Qᴴ = Q) (K : ι → Matrix n n ℂ) :
    ((∀ ρ, IsDensity ρ → ∑ i, (K i * ρ * (K i)ᴴ).trace = (Q * ρ).trace) ↔ ∑ i, (K i)ᴴ * K i = Q) ∧
    (∑ i, (K i)ᴴ * K i = Q → ∀ i, K i = K i * Q) ∧
    ∀ V ∈ Matrix.unitaryGroup n ℂ, (V * Q)ᴴ * (V * Q) = Q := by
  have htr : ∀ M : Matrix n n ℂ, ∑ i, (K i * M * (K i)ᴴ).trace = ((∑ i, (K i)ᴴ * K i) * M).trace := by
    intro M
    rw [Finset.sum_mul, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm, Matrix.mul_assoc]
  refine ⟨⟨fun h => ?_, fun h ρ _ => by rw [htr, h]⟩, fun h i => ?_, fun V hV => ?_⟩
  · let f : Matrix n n ℂ →ₗ[ℂ] Matrix Unit Unit ℂ :=
      { toFun := fun M => Matrix.of fun _ _ => ((∑ i, (K i)ᴴ * K i) * M).trace
        map_add' := fun x y => by
          ext a b
          rw [Matrix.of_apply, Matrix.mul_add, trace_add]
          rfl
        map_smul' := fun z x => by
          ext a b
          rw [Matrix.of_apply, Matrix.mul_smul, trace_smul]
          rfl }
    let g : Matrix n n ℂ →ₗ[ℂ] Matrix Unit Unit ℂ :=
      { toFun := fun M => Matrix.of fun _ _ => (Q * M).trace
        map_add' := fun x y => by
          ext a b
          rw [Matrix.of_apply, Matrix.mul_add, trace_add]
          rfl
        map_smul' := fun z x => by
          ext a b
          rw [Matrix.of_apply, Matrix.mul_smul, trace_smul]
          rfl }
    have hfg : f = g := by
      refine eq_of_states f g fun ρ hρ => ?_
      ext a b
      show ((∑ i, (K i)ᴴ * K i) * ρ).trace = (Q * ρ).trace
      rw [← htr, h ρ hρ]
    refine Matrix.ext_iff_trace_mul_right.mpr fun M => ?_
    have h1 := congrFun (congrFun (LinearMap.congr_fun hfg M) ()) ()
    exact h1
  · have h0 : ∑ j, ((K j * (1 - Q))ᴴ * (K j * (1 - Q))) = 0 := by
      have h1 : ∀ j, (K j * (1 - Q))ᴴ * (K j * (1 - Q)) = (1 - Q) * ((K j)ᴴ * K j) * (1 - Q) := by
        intro j
        rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hQ']
        simp only [Matrix.mul_assoc]
      rw [sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, ← Finset.mul_sum, h, Matrix.sub_mul, Matrix.one_mul, hQ, sub_self, Matrix.zero_mul]
    have h1 : ∑ j, ∑ a, ∑ b, Complex.normSq ((K j * (1 - Q)) a b) = 0 := by
      have h2 := congrArg Matrix.trace h0
      rw [trace_sum, trace_zero] at h2
      have h3 : ∀ j, ((K j * (1 - Q))ᴴ * (K j * (1 - Q))).trace = ((∑ a, ∑ b, Complex.normSq ((K j * (1 - Q)) a b) : ℝ) : ℂ) := by
        intro j
        rw [Matrix.trace]
        push_cast
        rw [Finset.sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [diag_apply, Matrix.mul_apply]
        refine sum_congr rfl fun a _ => ?_
        rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
        rfl
      rw [sum_congr rfl fun j _ => h3 j] at h2
      exact_mod_cast h2
    have h2 : K i * (1 - Q) = 0 := by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp h1 i (mem_univ i)
      ext a b
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp h3 a (mem_univ a)
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp h4 b (mem_univ b))
    rw [Matrix.mul_sub, Matrix.mul_one] at h2
    exact sub_eq_zero.mp h2
  · have h1 : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
    rw [conjTranspose_mul, hQ', Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h1, Matrix.one_mul, hQ]

end C3.Coset
