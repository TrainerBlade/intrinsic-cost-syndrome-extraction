import C3.New.CutFormulas
import C3.New.SignedLists

/-!
# Symplectic maps and Clifford unitaries

* `solve`: a system of equations `⟨z, u_i⟩ = t_i` has a solution if the values respect all relations between the `u_i`.
* `witt`: two linearly independent families with the same symplectic products are related by a symplectic automorphism (product of
  transvections).
* `exists_clifford`: every symplectic map of the binary vectors is implemented by a unitary, `W P(v) W† = ± P(φ v)`.
-/

set_option linter.unusedSectionVars false

namespace C3.Symplectic

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma33

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Transvections -/

lemma two_bits (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma symp_add_right (v w w' : BinVec X) : symp v (w + w') = symp v w + symp v w' := by
  rw [l33_symp_comm, l33_symp_add_left, l33_symp_comm w, l33_symp_comm w']

lemma symp_smul_right (c : ZMod 2) (v w : BinVec X) : symp v (c • w) = c * symp v w := by
  rw [l33_symp_comm, l33_symp_smul_left, l33_symp_comm w, smul_eq_mul]

lemma symp_smul_left (c : ZMod 2) (v w : BinVec X) : symp (c • v) w = c * symp v w := by
  rw [l33_symp_smul_left, smul_eq_mul]

lemma symp_self (v : BinVec X) : symp v v = 0 := by
  unfold symp
  refine sum_eq_zero fun q _ => ?_
  rw [mul_comm (v (q, 1))]
  exact two_bits _

lemma symp_zero_right (v : BinVec X) : symp v 0 = 0 := by
  unfold symp
  exact sum_eq_zero fun q _ => by simp

lemma symp_sum_right {ι : Type} (s : Finset ι) (v : BinVec X) (w : ι → BinVec X) : symp v (∑ i ∈ s, w i) = ∑ i ∈ s, symp v (w i) := by
  rw [← l33_B_apply, map_sum]
  rfl

/-- The transvection `x ↦ x + ⟨x, u⟩ u`. -/
noncomputable def shear (u : BinVec X) : BinVec X →ₗ[ZMod 2] BinVec X := LinearMap.id + ((l33_B X).flip u).smulRight u

lemma shear_apply (u x : BinVec X) : shear u x = x + symp x u • u := rfl

lemma shear_symp (u x y : BinVec X) : symp (shear u x) (shear u y) = symp x y := by
  rw [shear_apply, shear_apply, l33_symp_add_left, symp_add_right, symp_add_right, symp_smul_left, symp_smul_left, symp_smul_right,
    symp_smul_right, symp_self, l33_symp_comm u y]
  have h : ∀ a b c : ZMod 2, a + b * c + (c * b + c * (b * 0)) = a := by decide
  exact h _ _ _

lemma shear_shear (u x : BinVec X) : shear u (shear u x) = x := by
  rw [shear_apply, shear_apply, l33_symp_add_left, symp_smul_left, symp_self, mul_zero, add_zero, add_assoc, ← add_smul, two_bits, zero_smul,
    add_zero]

/-- A transvection as an automorphism. -/
noncomputable def shearE (u : BinVec X) : BinVec X ≃ₗ[ZMod 2] BinVec X :=
  LinearEquiv.ofInvolutive (shear u) (shear_shear u)

lemma shearE_apply (u x : BinVec X) : shearE u x = x + symp x u • u := rfl

/-! ### Linear systems for the symplectic form -/

/-- **A system `⟨z, u_i⟩ = t_i` has a solution** if every relation between the `u_i` holds for the values `t_i`. -/
theorem solve {ι : Type} [Fintype ι] (u : ι → BinVec X) (t : ι → ZMod 2) (h : ∀ c : ι → ZMod 2, ∑ i, c i • u i = 0 → ∑ i, c i * t i = 0) :
    ∃ z, ∀ i, symp z (u i) = t i := by
  classical
  let A : (ι → ZMod 2) →ₗ[ZMod 2] BinVec X := Fintype.linearCombination (ZMod 2) u
  let τ : Module.Dual (ZMod 2) (ι → ZMod 2) := Fintype.linearCombination (ZMod 2) t
  have h1 : τ ∈ LinearMap.range A.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro c hc
    exact h c hc
  obtain ⟨f, hf⟩ := h1
  have h2 : ∀ i, f (u i) = t i := by
    intro i
    have h3 := LinearMap.congr_fun hf (Pi.single i 1)
    have h4 : A (Pi.single i 1) = u i := by
      change ∑ j, (Pi.single i 1 : ι → ZMod 2) j • u j = _
      rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_smul]
    have h5 : τ (Pi.single i 1) = t i := by
      change ∑ j, (Pi.single i 1 : ι → ZMod 2) j • t j = _
      rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_smul]
    rw [LinearMap.dualMap_apply, h4, h5] at h3
    exact h3
  let z : BinVec X := fun p => f (Pi.single (p.1, p.2 + 1) 1)
  have h3 : l33_B X z = f := by
    refine LinearMap.pi_ext' fun p => LinearMap.ext_ring ?_
    change symp z (Pi.single p 1) = f (Pi.single p 1)
    obtain ⟨q, i⟩ := p
    rw [l33_symp_single]
    have h4 : ∀ i : Fin 2, i + 1 + 1 = i := by decide
    change f (Pi.single (q, i + 1 + 1) 1) = _
    rw [h4]
  refine ⟨z, fun i => ?_⟩
  rw [← h2 i, ← h3]
  rfl

/-! ### Extension of partial isometries -/

lemma add_self_vec (v : BinVec X) : v + v = 0 := funext fun x => two_bits (v x)

/-- One step: move `x` to `y` without changing vectors that have the same products with both. -/
lemma move {m : ℕ} (w : Fin m → BinVec X) (x y : BinVec X) (h : ∀ i, symp x (w i) = symp y (w i))
    (hx : ∀ c : Fin m → ZMod 2, ∑ i, c i • w i + x ≠ 0) (hy : ∀ c : Fin m → ZMod 2, ∑ i, c i • w i + y ≠ 0) :
    ∃ φ : BinVec X ≃ₗ[ZMod 2] BinVec X, (∀ a b, symp (φ a) (φ b) = symp a b) ∧ φ x = y ∧ ∀ i, φ (w i) = w i := by
  classical
  have fix : ∀ (u v : BinVec X) (i : Fin m), symp u (w i) = symp v (w i) → shearE (u + v) (w i) = w i := by
    intro u v i h1
    rw [shearE_apply, symp_add_right, l33_symp_comm, l33_symp_comm (w i) v, h1, two_bits, zero_smul, add_zero]
  have go : ∀ u v : BinVec X, symp u v = 1 → shearE (u + v) u = v := by
    intro u v h1
    rw [shearE_apply, symp_add_right, symp_self, h1, zero_add, one_smul, ← add_assoc, add_self_vec, zero_add]
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h2 (symp x y) with h0 | h1
  · -- an intermediate vector
    obtain ⟨z, hz⟩ := solve (X := X) (Sum.elim w fun b : Fin 2 => if b = 0 then x else y) (Sum.elim (fun i => symp x (w i)) fun _ => 1) (by
      intro c hc
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, if_pos, one_ne_zero, mul_one] at hc ⊢
      rw [if_neg (by decide)] at hc
      have e1 : ∑ i, c (Sum.inl i) * symp x (w i) = 0 := by
        have e2 := congrArg (symp x) hc
        rw [symp_zero_right, symp_add_right, symp_add_right, symp_smul_right, symp_smul_right, symp_self, h0, mul_zero, mul_zero, add_zero,
          add_zero, symp_sum_right] at e2
        rw [← e2]
        exact sum_congr rfl fun i _ => (symp_smul_right _ _ _).symm
      rw [e1, zero_add]
      rcases h2 (c (Sum.inr 0)) with a0 | a1 <;> rcases h2 (c (Sum.inr 1)) with b0 | b1
      · rw [a0, b0, add_zero]
      · rw [a0, b1, zero_smul, zero_add, one_smul] at hc
        exact absurd hc (hy _)
      · rw [a1, b0, zero_smul, add_zero, one_smul] at hc
        exact absurd hc (hx _)
      · rw [a1, b1]
        exact two_bits 1)
    have z1 : ∀ i, symp z (w i) = symp x (w i) := fun i => hz (Sum.inl i)
    have z2 : symp z x = 1 := by simpa using hz (Sum.inr 0)
    have z3 : symp z y = 1 := by simpa using hz (Sum.inr 1)
    refine ⟨(shearE (x + z)).trans (shearE (z + y)), fun a b => ?_, ?_, fun i => ?_⟩
    · change symp (shear (z + y) (shear (x + z) a)) (shear (z + y) (shear (x + z) b)) = _
      rw [shear_symp, shear_symp]
    · rw [LinearEquiv.trans_apply, go x z ((l33_symp_comm _ _).trans z2), go z y z3]
    · rw [LinearEquiv.trans_apply, fix x z i (z1 i).symm, fix z y i ((z1 i).trans (h i))]
  · exact ⟨shearE (x + y), shear_symp _, go x y h1, fun i => fix x y i (h i)⟩

/-- **Witt's extension theorem over `𝔽₂`** for independent families. -/
theorem witt : ∀ (m : ℕ) (v w : Fin m → BinVec X), LinearIndependent (ZMod 2) v → LinearIndependent (ZMod 2) w →
    (∀ i j, symp (v i) (v j) = symp (w i) (w j)) →
    ∃ φ : BinVec X ≃ₗ[ZMod 2] BinVec X, (∀ a b, symp (φ a) (φ b) = symp a b) ∧ ∀ i, φ (v i) = w i
  | 0, _, _, _, _, _ => ⟨LinearEquiv.refl _ _, fun _ _ => rfl, fun i => i.elim0⟩
  | m + 1, v, w, hv, hw, h => by
      obtain ⟨φ, h1, h2⟩ := witt m (fun i => v i.castSucc) (fun i => w i.castSucc) (hv.comp _ (Fin.castSucc_injective m))
        (hw.comp _ (Fin.castSucc_injective m)) fun i j => h _ _
      have indep : ∀ u : Fin (m + 1) → BinVec X, LinearIndependent (ZMod 2) u → ∀ c : Fin m → ZMod 2,
          ∑ i, c i • u i.castSucc + u (Fin.last m) ≠ 0 := by
        intro u hu c hc
        have h3 := Fintype.linearIndependent_iff.mp hu (Fin.snoc c 1) (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
          exact hc) (Fin.last m)
        rw [Fin.snoc_last] at h3
        exact one_ne_zero h3
      obtain ⟨ψ, h3, h4, h5⟩ := move (fun i => w i.castSucc) (φ (v (Fin.last m))) (w (Fin.last m)) (fun i => by
          rw [← h2 i, h1, h, h2 i]) (fun c hc => by
          refine indep v hv c (φ.injective ?_)
          rw [map_add, map_sum, map_zero, ← hc]
          congr 1
          exact sum_congr rfl fun i _ => by rw [map_smul, h2 i]) (indep w hw)
      refine ⟨φ.trans ψ, fun a b => ?_, fun i => ?_⟩
      · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h3, h1]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [LinearEquiv.trans_apply, h4]
        · rw [LinearEquiv.trans_apply, h2 i, h5 i]

/-- The extension theorem for families with any finite index set. -/
theorem witt' {ι : Type} [Fintype ι] (v w : ι → BinVec X) (hv : LinearIndependent (ZMod 2) v) (hw : LinearIndependent (ZMod 2) w)
    (h : ∀ i j, symp (v i) (v j) = symp (w i) (w j)) :
    ∃ φ : BinVec X ≃ₗ[ZMod 2] BinVec X, (∀ a b, symp (φ a) (φ b) = symp a b) ∧ ∀ i, φ (v i) = w i := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨φ, h1, h2⟩ := witt _ (v ∘ e.symm) (w ∘ e.symm) (hv.comp _ e.symm.injective) (hw.comp _ e.symm.injective) fun i j => h _ _
  refine ⟨φ, h1, fun i => ?_⟩
  have h3 := h2 (e i)
  rwa [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply] at h3

/-! ### The Clifford unitary of a symplectic map -/

lemma symp_single (q q' : X) (i j : Fin 2) : symp (Pi.single (q, i) (1 : ZMod 2)) (Pi.single (q', j) 1) = if q = q' ∧ i ≠ j then 1 else 0 := by
  rw [l33_symp_single, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [Prod.mk.injEq]
  have h : ∀ i j : Fin 2, j + 1 = i ↔ i ≠ j := by decide
  rw [h, eq_comm]

lemma symplectic_injective (φ : BinVec X →ₗ[ZMod 2] BinVec X) (hφ : ∀ a b, symp (φ a) (φ b) = symp a b) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : l33_B X v = 0 := LinearMap.ext fun w => by
    rw [l33_B_apply, ← hφ, hv, l33_symp_comm, symp_zero_right, LinearMap.zero_apply]
  have h2 : v ∈ LinearMap.ker (l33_B X) := h1
  rwa [l33_B_ker, Submodule.mem_bot] at h2

/-- Commutation of two Pauli operators. -/
lemma pauli_swap (v w : BinVec X) : pauliOp v * pauliOp w = l33_sg (symp v w) • (pauliOp w * pauliOp v) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (symp v w) with h0 | h1
  · rw [l33_pauliOp_comm v w h0, h0, show l33_sg 0 = 1 from if_neg zero_ne_one, one_smul]
  · rw [l33_pauliOp_anti v w h1, h1, show l33_sg 1 = -1 from if_pos rfl, neg_one_smul]

/-- A sum of vectors gives a product of operators, up to a phase. -/
lemma pauli_add (v w : BinVec X) : ∃ c : ℂ, c ≠ 0 ∧ pauliOp (v + w) = c • (pauliOp v * pauliOp w) := by
  refine ⟨l33_th (v + w) * (l33_sg (l33_sv v w) * (l33_th v)⁻¹ * (l33_th w)⁻¹), ?_, ?_⟩
  · refine mul_ne_zero (l33_th_ne _) (mul_ne_zero (mul_ne_zero ?_ (inv_ne_zero (l33_th_ne _))) (inv_ne_zero (l33_th_ne _)))
    intro h
    have h1 := l33_sg_mul_self (l33_sv v w)
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  · rw [l33_pauliOp_eq (v + w), l33_pauliOp_eq v, l33_pauliOp_eq w, Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul, smul_smul]
    congr 1
    have h1 := l33_sg_mul_self (l33_sv v w)
    field_simp [l33_th_ne]
    linear_combination -h1

lemma pauliOp_zero_vec : pauliOp (0 : BinVec X) = 1 := by
  rw [l33_pauliOp_eq, l33_XZ_zero]
  unfold l33_th
  rw [prod_eq_one fun q _ => if_neg fun h => zero_ne_one h.1, one_smul]

lemma pauli1_zero (z : ZMod 2) (a b : Fin 2) (h : a ≠ b) : pauli1 0 z a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all [pauli1]

lemma pauli1_one (a b : Fin 2) (h : a ≠ b + 1) : pauli1 1 0 a b = 0 := by
  have h1 : ∀ a b : Fin 2, a ≠ b + 1 → ¬ (a : ℕ) = ((b : ℕ) + (1 : ZMod 2).val) % 2 := by decide
  unfold pauli1
  rw [if_neg (h1 a b h), mul_zero, zero_mul]

lemma pauli1_id (a : Fin 2) : pauli1 0 0 a a = 1 := by
  fin_cases a <;> simp [pauli1]

lemma pauli1_flip (a : Fin 2) : pauli1 1 0 (a + 1) a = 1 := by
  have h : ∀ a : Fin 2, ((a + 1 : Fin 2) : ℕ) = ((a : ℕ) + (1 : ZMod 2).val) % 2 := by decide
  unfold pauli1
  rw [if_neg fun h => zero_ne_one h.2, if_pos (h a), if_neg fun h => zero_ne_one h.1, one_mul, one_mul]

lemma pauli1_phase (a : Fin 2) : pauli1 0 1 a a = l33_sg (if a = 1 then 1 else 0) := by
  fin_cases a <;> simp [pauli1, l33_sg]

/-- `Z` on the qubit `q` in the computational basis. -/
lemma pauli_z_apply (q : X) (x y : X → Fin 2) : pauliOp (Pi.single (q, 1) (1 : ZMod 2)) x y = if x = y then l33_sg (if x q = 1 then 1 else 0) else 0 := by
  have h0 : ∀ p, (Pi.single (q, 1) (1 : ZMod 2) : BinVec X) (p, 0) = 0 := fun p => Pi.single_eq_of_ne (fun h => zero_ne_one (Prod.mk.inj h).2) _
  unfold pauliOp
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, prod_eq_single q]
    · rw [h0, Pi.single_eq_same, pauli1_phase]
    · intro p _ hp
      rw [h0, Pi.single_eq_of_ne (fun h => hp (Prod.mk.inj h).1), pauli1_id]
    · exact fun h => absurd (mem_univ q) h
  · rw [if_neg h]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ p) ?_
    rw [h0]
    exact pauli1_zero _ _ _ hp

/-- `X` on the qubit `q` in the computational basis. -/
lemma pauli_x_apply (q : X) (x y : X → Fin 2) : pauliOp (Pi.single (q, 0) (1 : ZMod 2)) x y = if x = Function.update y q (y q + 1) then 1 else 0 := by
  have h0 : ∀ p, (Pi.single (q, 0) (1 : ZMod 2) : BinVec X) (p, 1) = 0 := fun p => Pi.single_eq_of_ne (fun h => one_ne_zero (Prod.mk.inj h).2) _
  have h1 : ∀ p, p ≠ q → (Pi.single (q, 0) (1 : ZMod 2) : BinVec X) (p, 0) = 0 := fun p hp => Pi.single_eq_of_ne (fun h => hp (Prod.mk.inj h).1) _
  unfold pauliOp
  by_cases h : x = Function.update y q (y q + 1)
  · subst h
    rw [if_pos rfl]
    refine prod_eq_one fun p _ => ?_
    by_cases hp : p = q
    · subst hp
      rw [h0, Pi.single_eq_same, Function.update_self, pauli1_flip]
    · rw [h0, h1 p hp, Function.update_of_ne hp, pauli1_id]
  · rw [if_neg h]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ p) ?_
    by_cases hq : p = q
    · subst hq
      rw [Function.update_self] at hp
      rw [h0, Pi.single_eq_same]
      exact pauli1_one _ _ hp
    · rw [Function.update_of_ne hq] at hp
      rw [h0, h1 p hq]
      exact pauli1_zero _ _ _ hp

/-- A nonzero vector can be normalized. -/
lemma exists_scale {n : Type} [Fintype n] (u : n → ℂ) (hu : u ≠ 0) : ∃ c : ℂ, star (c • u) ⬝ᵥ (c • u) = 1 := by
  have h1 : star u ⬝ᵥ u = ((∑ a, Complex.normSq (u a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun a _ => (Complex.normSq_eq_conj_mul_self).symm
  have h2 : 0 < ∑ a, Complex.normSq (u a) := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    exact sum_pos' (fun a _ => Complex.normSq_nonneg _) ⟨a, mem_univ a, Complex.normSq_pos.mpr ha⟩
  set r := ∑ a, Complex.normSq (u a) with hr
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have h3 : (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r) = 1 := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  rw [h3, Complex.ofReal_one]

/-- Commuting independent checks have a normalized common eigenvector with all signs `+`. -/
lemma exists_fixed (C : PauliList X) (hC : C.Commuting) (hI : C.Indep) :
    ∃ ψ : (X → Fin 2) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ ∀ j, C.check j *ᵥ ψ = ψ := by
  obtain ⟨-, -, h0⟩ := proj_rank C hC hI 0
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h0
  obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
  let u : (X → Fin 2) → ℂ := fun x => C.proj 0 x b
  have hu : u ≠ 0 := Function.ne_iff.mpr ⟨a, hb⟩
  obtain ⟨c, hc⟩ := exists_scale u hu
  refine ⟨c • u, hc, fun j => ?_⟩
  rw [mulVec_smul]
  congr 1
  ext x
  exact congrFun (congrFun (l33_check_proj C hC j) x) b

/-- The bits of a configuration. -/
def bits (x : X → Fin 2) (q : X) : ZMod 2 := if x q = 1 then 1 else 0

lemma bits_flip (x : X → Fin 2) (q : X) : bits (Function.update x q (x q + 1)) = Pi.single q 1 + bits x := by
  have h : ∀ a : Fin 2, (if a + 1 = 1 then (1 : ZMod 2) else 0) = 1 + if a = 1 then 1 else 0 := by decide
  ext p
  by_cases hp : p = q
  · subst hp
    simp only [bits, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    exact h _
  · simp only [bits, Function.update_of_ne hp, Pi.add_apply, Pi.single_eq_of_ne hp, zero_add]

lemma bits_injective : Function.Injective (bits : (X → Fin 2) → X → ZMod 2) := by
  have h : ∀ a b : Fin 2, (if a = 1 then (1 : ZMod 2) else 0) = (if b = 1 then 1 else 0) → a = b := by decide
  exact fun x y hxy => funext fun q => h _ _ (congrFun hxy q)

/-- Every symplectic map of the binary vectors is implemented by a unitary. -/
theorem exists_clifford (φ : BinVec X ≃ₗ[ZMod 2] BinVec X) (hφ : ∀ a b, symp (φ a) (φ b) = symp a b) :
    ∃ W ∈ Matrix.unitaryGroup (X → Fin 2) ℂ, ∀ v, ∃ z : ℂ, (z = 1 ∨ z = -1) ∧ W * pauliOp v * Wᴴ = z • pauliOp (φ v) := by
  let e := Fintype.equivFin X
  let xi : X → BinVec X := fun q => φ (Pi.single (q, 0) 1)
  let zi : X → BinVec X := fun q => φ (Pi.single (q, 1) 1)
  have hxx : ∀ q q', symp (xi q) (xi q') = 0 := fun q q' => (hφ _ _).trans ((symp_single q q' 0 0).trans (if_neg fun h => h.2 rfl))
  have hzz : ∀ q q', symp (zi q) (zi q') = 0 := fun q q' => (hφ _ _).trans ((symp_single q q' 1 1).trans (if_neg fun h => h.2 rfl))
  have hzx : ∀ q q', symp (zi q) (xi q') = if q = q' then 1 else 0 := fun q q' =>
    (hφ _ _).trans ((symp_single q q' 1 0).trans (if_congr (and_iff_left one_ne_zero) rfl rfl))
  -- the joint eigenvector of the images of the `Z` operators
  let C0 : PauliList X := ⟨Fintype.card X, fun j => zi (e.symm j), 0⟩
  have hC0 : C0.Commuting := fun i j => hzz _ _
  have hI0 : C0.Indep := by
    have h1 : LinearIndependent (ZMod 2) (fun p : X × Fin 2 => (Pi.single p (1 : ZMod 2) : BinVec X)) := Pi.linearIndependent_single_one _ _
    have h2 := (h1.comp (fun j : Fin (Fintype.card X) => (e.symm j, (1 : Fin 2)))
      (fun i j h => e.symm.injective (Prod.mk.inj h).1)).map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)
    exact h2
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_fixed C0 hC0 hI0
  have hψ : ∀ q, pauliOp (zi q) *ᵥ ψ = ψ := by
    intro q
    have h1 := hψ2 (e q)
    have h2 : C0.check (e q) = pauliOp (zi q) := by
      show (if (0 : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (zi (e.symm (e q))) = _
      rw [if_neg zero_ne_one, one_smul, e.symm_apply_apply]
    rwa [h2] at h1
  -- the products of the images of the `X` operators
  let c : Fin (Fintype.card X) → Matrix (X → Fin 2) (X → Fin 2) ℂ := fun j => pauliOp (xi (e.symm j))
  have hc1 : ∀ i j, c i * c j = c j * c i := fun i j => l33_pauliOp_comm _ _ (hxx _ _)
  have hc2 : ∀ i, c i * c i = 1 := fun i => l33_pauliOp_sq _
  have hc3 : ∀ i, (c i)ᴴ = c i := fun i => l33_pauliOp_herm _
  let A : (X → ZMod 2) → Matrix (X → Fin 2) (X → Fin 2) ℂ := fun s => l33_G c fun j => s (e.symm j)
  have hA1 : ∀ s t, A s * A t = A (s + t) := fun s t => l33_G_mul _ c hc1 hc2 _ _
  have hA2 : ∀ q, A (Pi.single q 1) = pauliOp (xi q) := by
    intro q
    have h1 : (fun j => (Pi.single q (1 : ZMod 2) : X → ZMod 2) (e.symm j)) = Pi.single (e q) 1 := by
      ext j
      rw [Pi.single_apply, Pi.single_apply]
      exact if_congr (e.symm_apply_eq) rfl rfl
    show l33_G c (fun j => (Pi.single q (1 : ZMod 2) : X → ZMod 2) (e.symm j)) = _
    rw [h1, l33_G_single]
    show pauliOp (xi (e.symm (e q))) = _
    rw [e.symm_apply_apply]
  have hA3 : ∀ s, (A s)ᴴ = A s := fun s => l33_G_herm _ c hc1 hc3 _
  have hA4 : A 0 = 1 := l33_G_zero' c
  have hA5 : ∀ q s, pauliOp (zi q) * A s = l33_sg (s q) • (A s * pauliOp (zi q)) := by
    intro q s
    let P : (X → ZMod 2) → Prop := fun s => pauliOp (zi q) * A s = l33_sg (s q) • (A s * pauliOp (zi q))
    have h0 : P 0 := by
      show pauliOp (zi q) * A 0 = l33_sg 0 • (A 0 * pauliOp (zi q))
      rw [hA4, Matrix.mul_one, Matrix.one_mul, show l33_sg 0 = 1 from if_neg zero_ne_one, one_smul]
    have h1 : ∀ s t, P s → P t → P (s + t) := by
      intro s t hs ht
      show pauliOp (zi q) * A (s + t) = l33_sg (s q + t q) • (A (s + t) * pauliOp (zi q))
      have hs' : pauliOp (zi q) * A s = l33_sg (s q) • (A s * pauliOp (zi q)) := hs
      have ht' : pauliOp (zi q) * A t = l33_sg (t q) • (A t * pauliOp (zi q)) := ht
      rw [← hA1, ← Matrix.mul_assoc, hs', Matrix.smul_mul, Matrix.mul_assoc, ht', Matrix.mul_smul, smul_smul, l33_sg_add, Matrix.mul_assoc]
    have h2 : ∀ p, P (Pi.single p (s p)) := by
      intro p
      rcases l33_zmod2_cases (s p) with h | h
      · rw [h, Pi.single_zero]
        exact h0
      · rw [h]
        show pauliOp (zi q) * A (Pi.single p 1) = l33_sg ((Pi.single p (1 : ZMod 2) : X → ZMod 2) q) • (A (Pi.single p 1) * pauliOp (zi q))
        rw [hA2, pauli_swap, hzx, Pi.single_apply]
    have h3 : P (∑ p, Pi.single p (s p)) := Finset.sum_induction _ P h1 h0 fun p _ => h2 p
    rwa [Finset.univ_sum_single] at h3
  -- the unitary
  let col : (X → Fin 2) → (X → Fin 2) → ℂ := fun x => A (bits x) *ᵥ ψ
  let W : Matrix (X → Fin 2) (X → Fin 2) ℂ := fun a x => col x a
  have hz : ∀ q x, pauliOp (zi q) *ᵥ col x = l33_sg (bits x q) • col x := by
    intro q x
    show pauliOp (zi q) *ᵥ (A (bits x) *ᵥ ψ) = l33_sg (bits x q) • (A (bits x) *ᵥ ψ)
    rw [mulVec_mulVec, hA5, smul_mulVec, ← mulVec_mulVec, hψ]
  have hx : ∀ q x, pauliOp (xi q) *ᵥ col x = col (Function.update x q (x q + 1)) := by
    intro q x
    show pauliOp (xi q) *ᵥ (A (bits x) *ᵥ ψ) = A (bits (Function.update x q (x q + 1))) *ᵥ ψ
    rw [mulVec_mulVec, ← hA2, hA1, bits_flip]
  have hself : ∀ x, star (col x) ⬝ᵥ col x = 1 := by
    intro x
    show star (A (bits x) *ᵥ ψ) ⬝ᵥ (A (bits x) *ᵥ ψ) = 1
    rw [star_mulVec, hA3, dotProduct_mulVec, vecMul_vecMul, hA1]
    have h1 : bits x + bits x = 0 := funext fun q => two_bits _
    rw [h1, hA4, vecMul_one, hψ1]
  have horth : ∀ x y, x ≠ y → star (col x) ⬝ᵥ col y = 0 := by
    intro x y hxy
    obtain ⟨q, hq⟩ : ∃ q, bits x q ≠ bits y q := by
      by_contra h
      push Not at h
      exact hxy (bits_injective (funext h))
    have h1 : star (pauliOp (zi q) *ᵥ col x) ⬝ᵥ col y = star (col x) ⬝ᵥ (pauliOp (zi q) *ᵥ col y) := by
      rw [star_mulVec, l33_pauliOp_herm]
      exact (dotProduct_mulVec _ _ _).symm
    rw [hz, hz, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    have h2 : star (l33_sg (bits x q)) = l33_sg (bits x q) := by
      unfold l33_sg
      split_ifs <;> simp
    rw [h2] at h1
    have h3 : l33_sg (bits x q) ≠ l33_sg (bits y q) := by
      rcases l33_zmod2_cases (bits x q) with h | h <;> rcases l33_zmod2_cases (bits y q) with h' | h' <;> rw [h, h'] at hq ⊢ <;>
        first
          | exact absurd rfl hq
          | (simp only [l33_sg, if_pos, if_neg zero_ne_one]; norm_num)
    by_contra h4
    exact h3 (mul_right_cancel₀ h4 h1)
  have hW : Wᴴ * W = 1 := by
    ext x y
    rw [mul_apply, one_apply]
    show ∑ a, star (col x a) * col y a = _
    by_cases h : x = y
    · rw [if_pos h, h]
      exact hself y
    · rw [if_neg h]
      exact horth x y h
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  refine ⟨W, mem_unitaryGroup_iff.mpr hW', ?_⟩
  -- the generators
  have hgx : ∀ q, W * pauliOp (Pi.single (q, 0) 1) = pauliOp (xi q) * W := by
    intro q
    ext a y
    have h1 : (pauliOp (xi q) * W) a y = (pauliOp (xi q) *ᵥ col y) a := rfl
    rw [h1, hx, mul_apply]
    simp only [pauli_x_apply, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' univ (Function.update y q (y q + 1)) fun b => W a b, if_pos (mem_univ _)]
  have hgz : ∀ q, W * pauliOp (Pi.single (q, 1) 1) = pauliOp (zi q) * W := by
    intro q
    ext a y
    have h1 : (pauliOp (zi q) * W) a y = (pauliOp (zi q) *ᵥ col y) a := rfl
    rw [h1, hz, mul_apply]
    simp only [pauli_z_apply, mul_ite, mul_zero]
    rw [sum_ite_eq' univ y fun b => W a b * l33_sg (if b q = 1 then 1 else 0), if_pos (mem_univ _), mul_comm]
    rfl
  -- all vectors
  let P : BinVec X → Prop := fun v => ∃ z : ℂ, W * pauliOp v = z • (pauliOp (φ v) * W)
  have h0 : P 0 := ⟨1, by rw [map_zero, pauliOp_zero_vec, one_smul, Matrix.mul_one, Matrix.one_mul]⟩
  have h1 : ∀ v w, P v → P w → P (v + w) := by
    rintro v w ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c1, hc1, hc2⟩ := pauli_add v w
    obtain ⟨c2, hc3, hc4⟩ := pauli_add (φ v) (φ w)
    refine ⟨c1 * (a * b) * c2⁻¹, ?_⟩
    rw [map_add, hc2, hc4, Matrix.mul_smul, ← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.mul_assoc, hb, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, smul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  have h2 : ∀ (v : BinVec X) (p : X × Fin 2), P (Pi.single p (v p)) := by
    rintro v ⟨q, i⟩
    rcases l33_zmod2_cases (v (q, i)) with h | h
    · rw [h, Pi.single_zero]
      exact h0
    · rw [h]
      refine ⟨1, ?_⟩
      rw [one_smul]
      fin_cases i
      · exact hgx q
      · exact hgz q
  have h3 : ∀ v, P v := by
    intro v
    have h4 : P (∑ p, Pi.single p (v p)) := Finset.sum_induction _ P h1 h0 fun p _ => h2 v p
    rwa [Finset.univ_sum_single] at h4
  intro v
  obtain ⟨z, hz'⟩ := h3 v
  have h5 : W * pauliOp v * Wᴴ = z • pauliOp (φ v) := by
    rw [hz', Matrix.smul_mul, Matrix.mul_assoc, hW', Matrix.mul_one]
  refine ⟨z, ?_, h5⟩
  have h6 : (W * pauliOp v * Wᴴ) * (W * pauliOp v * Wᴴ) = 1 := by
    calc (W * pauliOp v * Wᴴ) * (W * pauliOp v * Wᴴ) = W * pauliOp v * (Wᴴ * W) * pauliOp v * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, Matrix.mul_assoc W, l33_pauliOp_sq, Matrix.mul_one, hW']
  rw [h5, Matrix.smul_mul, Matrix.mul_smul, smul_smul, l33_pauliOp_sq] at h6
  have h7 := congrFun (congrFun h6 0) 0
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h7
  exact mul_self_eq_one_iff.mp h7

end C3.Symplectic
