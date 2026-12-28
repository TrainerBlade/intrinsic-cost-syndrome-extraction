import Mathlib
import IntrinsicCost.Circuit.Layer

/-!
# The gates used by the grid compiler

The compiler uses one-qubit Clifford gates, one-qubit `Z` measurements, CNOT and SWAP gates on
the edges of the hardware graph.  For each kind this file proves that the gate is a `BasicGate`,
and gives the operator of a whole layer:

* `Proto.locals`: a one-qubit Clifford gate on every site, operator `locOp U`;
* `Proto.measZ`: `Z` measurements on a family of distinct sites, operator `measOp s r`;
* `Proto.cnots`: disjoint CNOT gates, operator `detM (addF c t)`;
* `Proto.swaps`: the SWAP gates of an involution, operator `detM (fun z => z ∘ τ)`.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

/-! ### Bits, signs and Pauli matrices -/

lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The phase in `P(x, z) = i^{x z} X^x Z^z`. -/
noncomputable def pf (x z : ZMod 2) : ℂ := if x = 1 ∧ z = 1 then Complex.I else 1

lemma pf_ne_zero (x z : ZMod 2) : pf x z ≠ 0 := by
  unfold pf
  split_ifs
  · exact Complex.I_ne_zero
  · exact one_ne_zero

/-- Entries of `X^x Z^z` as integers. -/
def xzI (x z : ZMod 2) (a b : Fin 2) : ℤ :=
  (if (a : ℕ) = ((b : ℕ) + x.val) % 2 then 1 else 0) * (if z = 1 ∧ (b : ℕ) = 1 then -1 else 1)

lemma pauli1_eq (x z : ZMod 2) (a b : Fin 2) : pauli1 x z a b = pf x z * (xzI x z a b : ℂ) := by
  unfold pauli1 pf xzI
  push_cast
  rw [mul_assoc]

lemma pauli1_zero : pauli1 0 0 = 1 := by
  ext a b
  rw [pauli1_eq, Matrix.one_apply]
  have h : ∀ a b : Fin 2, xzI 0 0 a b = if a = b then 1 else 0 := by decide
  rw [h]
  simp [pf]

lemma pauli1_herm (x z : ZMod 2) : (pauli1 x z)ᴴ = pauli1 x z := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [pauli1, ZMod.val_one, ZMod.val_zero]

lemma pauli1_sq (x z : ZMod 2) : pauli1 x z * pauli1 x z = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [pauli1, ZMod.val_one, ZMod.val_zero]

/-! ### One-qubit Clifford gates -/

/-- One-qubit Clifford unitaries. -/
def Cl1 (u : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  uᴴ * u = 1 ∧ ∀ x z : ZMod 2, ∃ (x' z' : ZMod 2) (c : ℂ), u * pauli1 x z * uᴴ = c • pauli1 x' z'

lemma Cl1.one : Cl1 1 :=
  ⟨by simp, fun x z => ⟨x, z, 1, by simp⟩⟩

lemma Cl1.mul {u v : Matrix (Fin 2) (Fin 2) ℂ} (hu : Cl1 u) (hv : Cl1 v) : Cl1 (u * v) := by
  refine ⟨?_, fun x z => ?_⟩
  · calc (u * v)ᴴ * (u * v) = vᴴ * (uᴴ * u) * v := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu.1, Matrix.mul_one, hv.1]
  · obtain ⟨x₁, z₁, c₁, h₁⟩ := hv.2 x z
    obtain ⟨x₂, z₂, c₂, h₂⟩ := hu.2 x₁ z₁
    refine ⟨x₂, z₂, c₁ * c₂, ?_⟩
    calc u * v * pauli1 x z * (u * v)ᴴ = u * (v * pauli1 x z * vᴴ) * uᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (c₁ * c₂) • pauli1 x₂ z₂ := by
          rw [h₁, Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

lemma pauli1_conj (x z x' z' : ZMod 2) :
    ∃ c : ℂ, pauli1 x z * pauli1 x' z' * pauli1 x z = c • pauli1 x' z' := by
  refine ⟨if x * z' + z * x' = 1 then -1 else 1, ?_⟩
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.smul_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases zmod2_cases x' with rfl | rfl <;> rcases zmod2_cases z' with rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [pauli1, ZMod.val_one, ZMod.val_zero, h11]

lemma Cl1.pauli (x z : ZMod 2) : Cl1 (pauli1 x z) := by
  refine ⟨by rw [pauli1_herm, pauli1_sq], fun x' z' => ?_⟩
  obtain ⟨c, hc⟩ := pauli1_conj x z x' z'
  exact ⟨x', z', c, by rw [pauli1_herm, hc]⟩

/-- The amplitude `1 / √2`. -/
noncomputable def rh : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma rh_mul : rh * rh = 1 / 2 := by
  unfold rh
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast
  norm_num

lemma rh_star : star rh = rh := by
  unfold rh
  rw [Complex.star_def, Complex.conj_ofReal]

/-- The Hadamard gate. -/
noncomputable def hada : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => rh * (if a = 1 ∧ b = 1 then -1 else 1)

lemma hada_herm : hadaᴴ = hada := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold hada
  rw [star_mul', rh_star]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

lemma hada_sq : hada * hada = 1 := by
  have h := rh_mul
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  unfold hada
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp <;>
    linear_combination 2 * h

lemma hada_conj (x z : ZMod 2) :
    hada * pauli1 x z * hada = (if x = 1 ∧ z = 1 then (-1 : ℂ) else 1) • pauli1 z x := by
  have h := rh_mul
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.smul_apply]
  unfold hada
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [pauli1, ZMod.val_one, ZMod.val_zero] <;>
    first
      | ring1
      | linear_combination 2 * h
      | linear_combination (-2) * h
      | linear_combination 2 * Complex.I * h
      | linear_combination (-2) * Complex.I * h

lemma Cl1.hada : Cl1 hada :=
  ⟨by rw [hada_herm, hada_sq], fun x z => ⟨z, x, _, by rw [hada_herm, hada_conj]⟩⟩

/-- The phase gate `S = diag(1, i)`. -/
noncomputable def phS : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => if a = b then (if a = 1 then Complex.I else 1) else 0

lemma phS_conj (x z : ZMod 2) :
    phS * pauli1 x z * phSᴴ = (if x = 1 ∧ z = 1 then (-1 : ℂ) else 1) • pauli1 x (z + x) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
  unfold phS
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;>
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [pauli1, ZMod.val_one, ZMod.val_zero, h11]

lemma phS_unitary : phSᴴ * phS = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]
  unfold phS
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

lemma phS_unitary' : phS * phSᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.conjTranspose_apply]
  unfold phS
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

lemma Cl1.phS : Cl1 phS := ⟨phS_unitary, fun x z => ⟨x, z + x, _, phS_conj x z⟩⟩

lemma phS_adj_conj (x z : ZMod 2) :
    phSᴴ * pauli1 x z * phS =
      (if x = 1 ∧ z + x = 1 then (-1 : ℂ) else 1) • pauli1 x (z + x) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h := phS_conj x (z + x)
  have h2 : z + x + x = z := by
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;> decide
  rw [h2] at h
  have hc : (if x = 1 ∧ z + x = 1 then (-1 : ℂ) else 1) *
      (if x = 1 ∧ z + x = 1 then (-1 : ℂ) else 1) = 1 := by split_ifs <;> norm_num
  have h3 : pauli1 x z = (if x = 1 ∧ z + x = 1 then (-1 : ℂ) else 1) •
      (phS * pauli1 x (z + x) * phSᴴ) := by
    rw [h, smul_smul, hc, one_smul]
  rw [h3, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc phSᴴ * (phS * pauli1 x (z + x) * phSᴴ) * phS
      = (phSᴴ * phS) * pauli1 x (z + x) * (phSᴴ * phS) := by simp only [Matrix.mul_assoc]
    _ = pauli1 x (z + x) := by rw [phS_unitary, Matrix.one_mul, Matrix.mul_one]

lemma Cl1.phS_adj : Cl1 (IntrinsicCost.phS)ᴴ :=
  ⟨by rw [Matrix.conjTranspose_conjTranspose, phS_unitary'],
    fun x z => ⟨x, z + x, _, by rw [Matrix.conjTranspose_conjTranspose, phS_adj_conj]⟩⟩

/-! ### One-site registers -/

section OneSite

variable {X : Type} [DecidableEq X]

/-- The configurations of a one-site register. -/
def siteEquiv (v : X) : (↥({v} : Finset X) → Fin 2) ≃ Fin 2 where
  toFun x := x ⟨v, Finset.mem_singleton_self v⟩
  invFun a := fun _ => a
  left_inv x := by
    funext s
    exact congrArg x (Subtype.ext (Finset.mem_singleton.mp s.2).symm)
  right_inv _ := rfl

/-- A one-qubit matrix on the one-site register `{v}`. -/
def lift1 (v : X) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (↥({v} : Finset X) → Fin 2) (↥({v} : Finset X) → Fin 2) ℂ :=
  u.submatrix (siteEquiv v) (siteEquiv v)

lemma lift1_mul (v : X) (u u' : Matrix (Fin 2) (Fin 2) ℂ) :
    lift1 v u * lift1 v u' = lift1 v (u * u') := by
  unfold lift1
  rw [Matrix.submatrix_mul_equiv]

omit [DecidableEq X] in
lemma lift1_one (v : X) : lift1 v (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  unfold lift1
  rw [Matrix.submatrix_one_equiv]

omit [DecidableEq X] in
lemma lift1_conjTranspose (v : X) (u : Matrix (Fin 2) (Fin 2) ℂ) :
    (lift1 v u)ᴴ = lift1 v uᴴ := rfl

omit [DecidableEq X] in
lemma pauliOp_site (v : X) (w : BinVec ↥({v} : Finset X)) :
    pauliOp w = lift1 v (pauli1 (w (⟨v, Finset.mem_singleton_self v⟩, 0))
      (w (⟨v, Finset.mem_singleton_self v⟩, 1))) := by
  ext x y
  unfold pauliOp
  rw [Fintype.prod_eq_single ⟨v, Finset.mem_singleton_self v⟩]
  · rfl
  · intro q hq
    exact absurd (Subtype.ext (Finset.mem_singleton.mp q.2)) hq

lemma sum_kraus_one {T : Type*} [Fintype T] [DecidableEq T] {W : Matrix T T ℂ} (h : Wᴴ * W = 1) :
    ∑ _o : Fin 1, Wᴴ * W = 1 := by simpa using h

lemma clifford_site (v : X) {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : Cl1 u)
    (h : ∑ _o : Fin 1, (lift1 v u)ᴴ * lift1 v u = 1) :
    (mkPrim {v} (fun _ : Fin 1 => lift1 v u) h).IsCliffordUnitary := by
  refine ⟨lift1 v u, ?_, fun o a => ⟨1, (one_smul _ _).symm⟩,
    fun (w : BinVec ↥({v} : Finset X)) => ?_⟩
  · refine (Matrix.mem_unitaryGroup_iff' (n := ↥({v} : Finset X) → Fin 2)).mpr ?_
    change (lift1 v u)ᴴ * lift1 v u = 1
    rw [lift1_conjTranspose, lift1_mul, hu.1, lift1_one]
  · obtain ⟨x', z', c, hc⟩ := hu.2 (w (⟨v, Finset.mem_singleton_self v⟩, 0))
      (w (⟨v, Finset.mem_singleton_self v⟩, 1))
    let w' : BinVec ↥({v} : Finset X) := fun p => if p.2 = 0 then x' else z'
    refine ⟨w', c, ?_⟩
    change lift1 v u * pauliOp w * (lift1 v u)ᴴ = c • pauliOp w'
    rw [pauliOp_site, pauliOp_site, lift1_conjTranspose, lift1_mul, lift1_mul, hc]
    rfl

lemma compilerGates_of_card_one {p : QOp X} (h1 : p.sites.card = 1)
    (h : p.IsCliffordUnitary ∨ p.IsPauliMeas ∨ p.IsPrep) : CompilerGates p := by
  refine ⟨fun h2 => ?_, fun _ => h⟩
  unfold QOp.IsTwoQubit at h2
  omega

end OneSite

/-! ### Layers of one-qubit gates -/

section Locals

variable {X : Type} [DecidableEq X] [Fintype X] {G : SimpleGraph X} {Y : Type*}

/-- The operator of a layer with the one-qubit gate `U v` on every site `v`. -/
def locOp (U : X → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  fun x y => ∏ v, U v (x v) (y v)

theorem Proto.locals (U : X → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ v, Cl1 (U v))
    (A : Matrix (X → Fin 2) Y ℂ) : Proto G A (fun _ : Unit => locOp U * A) 1 := by
  have htp : ∀ v : X, ∑ _o : Fin 1, (lift1 v (U v))ᴴ * lift1 v (U v) = 1 := fun v =>
    sum_kraus_one (by rw [lift1_conjTranspose, lift1_mul, (hU v).1, lift1_one])
  have h := Proto.uLayer (G := G) (A := A) (fun v : X => ({v} : Finset X))
    (fun v (_ : Fin 1) => lift1 v (U v)) htp
    (fun v w hvw => Finset.disjoint_singleton.mpr hvw)
    (fun v => Or.inl (Finset.card_singleton v))
    (fun v => Or.inl (clifford_site v (hU v) (htp v)))
  refine h.map (fun _ => ()) fun r => ⟨1, ?_⟩
  rw [one_smul]
  congr 1
  ext x y
  unfold uOp locOp
  rw [if_pos fun w hw => absurd (Finset.mem_singleton_self w) (hw w)]
  rfl

/-- The operator of `Z` measurements at the sites `s p` with outcomes `r p`. -/
noncomputable def measOp {P : Type} (s : P → X) (r : P → Fin 2) :
    Matrix (X → Fin 2) (X → Fin 2) ℂ := by
  classical
  exact fun x y => if x = y ∧ ∀ p, x (s p) = r p then 1 else 0

/-- The projector onto the computational basis state `o`. -/
def projZ (o : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun a b => if a = b ∧ a = o then 1 else 0

lemma projZ_eq (o : Fin 2) :
    projZ o =
      (1 / 2 : ℂ) • (1 + (if ((o : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauli1 0 1) := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  ext a b
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;>
    simp [projZ, pauli1, ZMod.val_zero] <;> norm_num

lemma projZ_tp : ∑ o, (projZ o)ᴴ * projZ o = 1 := by
  ext a b
  rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, projZ]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> simp

omit [DecidableEq X] [Fintype X] in
lemma lift1_sum {ι : Type*} (s : Finset ι) (v : X) (u : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    lift1 v (∑ i ∈ s, u i) = ∑ i ∈ s, lift1 v (u i) := by
  ext x y
  simp only [lift1, Matrix.submatrix_apply, Matrix.sum_apply]

omit [Fintype X] in
lemma pauliMeas_site (v : X) (h : ∑ o : Fin 2, (lift1 v (projZ o))ᴴ * lift1 v (projZ o) = 1) :
    (mkPrim {v} (fun o : Fin 2 => lift1 v (projZ o)) h).IsPauliMeas := by
  let w : BinVec ↥({v} : Finset X) := fun p => if p.2 = 0 then 0 else 1
  have key : ∀ o : Fin 2, lift1 v (projZ o) = (1 / 2 : ℂ) • (1 +
      (if ((o : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp w) := by
    intro o
    rw [pauliOp_site, projZ_eq, ← lift1_one v]
    rfl
  exact ⟨w, fun o => ((o : ℕ) : ZMod 2), fun o a => ⟨1, (key o).trans (one_smul _ _).symm⟩⟩

theorem Proto.measZ {P : Type} [Fintype P] (s : P → X) (hs : Function.Injective s)
    (A : Matrix (X → Fin 2) Y ℂ) : Proto G A (fun r : P → Fin 2 => measOp s r * A) 1 := by
  have htp : ∀ p : P, ∑ o : Fin 2, (lift1 (s p) (projZ o))ᴴ * lift1 (s p) (projZ o) = 1 := by
    intro p
    simp only [lift1_conjTranspose, lift1_mul]
    rw [← lift1_sum, projZ_tp, lift1_one]
  have h := Proto.uLayer (G := G) (A := A) (fun p : P => ({s p} : Finset X))
    (fun p (o : Fin 2) => lift1 (s p) (projZ o)) htp
    (fun p q hpq => Finset.disjoint_singleton.mpr fun h => hpq (hs h))
    (fun p => Or.inl (Finset.card_singleton _))
    (fun p => Or.inr ⟨Finset.card_singleton _, pauliMeas_site _ (htp p)⟩)
  refine h.congr fun r => ?_
  congr 1
  ext x y
  unfold uOp measOp
  have hprod : ∏ p, lift1 (s p) (projZ (r p)) (restrictCfg {s p} x) (restrictCfg {s p} y) =
      ∏ p, if x (s p) = y (s p) ∧ x (s p) = r p then (1 : ℂ) else 0 := rfl
  rw [hprod]
  by_cases hxy : x = y ∧ ∀ p, x (s p) = r p
  · rw [if_pos hxy, if_pos fun w _ => congrFun hxy.1 w]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [if_pos ⟨congrFun hxy.1 _, hxy.2 p⟩]
  · rw [if_neg hxy]
    split_ifs with h1
    · by_cases h2 : ∀ p, x (s p) = y (s p) ∧ x (s p) = r p
      · refine absurd ⟨funext fun w => ?_, fun p => (h2 p).2⟩ hxy
        by_cases hw : ∃ p, w = s p
        · obtain ⟨p, rfl⟩ := hw
          exact (h2 p).1
        · exact h1 w fun p hp => hw ⟨p, Finset.mem_singleton.mp hp⟩
      · push Not at h2
        obtain ⟨p, hp⟩ := h2
        exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg fun h => hp h.1 h.2)
    · rfl

end Locals

/-! ### Reversible classical gates -/

section Reversible

/-- The matrix of a map between basis states: column `y` is the basis state `g y`. -/
def detM {T Y : Type*} [DecidableEq T] (g : Y → T) : Matrix T Y ℂ :=
  fun x y => if x = g y then 1 else 0

lemma detM_mul {T T' Y : Type*} [DecidableEq T] [Fintype T'] [DecidableEq T'] (f : T' → T)
    (g : Y → T') : detM f * detM g = detM (f ∘ g) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · simp [detM]
  · intro z _ hz
    simp [detM, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma detM_id {T : Type*} [DecidableEq T] : detM (id : T → T) = 1 := by
  ext x y
  simp [detM, Matrix.one_apply]

lemma detM_conj {T : Type*} [Fintype T] [DecidableEq T] {f : T → T}
    (hf : Function.Involutive f) (M : Matrix T T ℂ) :
    detM f * M * (detM f)ᴴ = M.submatrix f f := by
  have h1 : ∀ x b, (detM f * M) x b = M (f x) b := by
    intro x b
    rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
    · simp [detM, hf x]
    · intro a _ ha
      rw [detM, if_neg, zero_mul]
      intro h
      exact ha (by rw [h, hf a])
    · intro h
      exact absurd (Finset.mem_univ _) h
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y)]
  · rw [h1, Matrix.conjTranspose_apply]
    simp [detM, hf y]
  · intro b _ hb
    rw [Matrix.conjTranspose_apply, detM, if_neg, star_zero, mul_zero]
    intro h
    exact hb (by rw [h, hf b])
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma detM_conjTranspose_mul {T Y : Type*} [Fintype T] [DecidableEq T] [DecidableEq Y] {f : Y → T}
    (hf : Function.Injective f) : (detM f)ᴴ * detM f = 1 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (f y), Matrix.conjTranspose_apply, Matrix.one_apply]
  · by_cases h : x = y
    · simp [detM, h]
    · have : f y ≠ f x := fun h' => h (hf h').symm
      simp [detM, h, this]
  · intro z _ hz
    simp [detM, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma detM_unitary {T : Type*} [Fintype T] [DecidableEq T] {f : T → T}
    (hf : Function.Injective f) : (detM f)ᴴ * detM f = 1 := detM_conjTranspose_mul hf

variable {X : Type} [DecidableEq X]

lemma clifford_of_perm (S : Finset X) (f : (↥S → Fin 2) → (↥S → Fin 2))
    (hf : Function.Involutive f)
    (hP : ∀ v : BinVec ↥S, ∃ (w : BinVec ↥S) (z : ℂ),
      ∀ x y, pauliOp v (f x) (f y) = z * pauliOp w x y)
    (h : ∑ _o : Fin 1, (detM f)ᴴ * detM f = 1) :
    (mkPrim S (fun _ : Fin 1 => detM f) h).IsCliffordUnitary := by
  refine ⟨detM f, ?_, fun o a => ⟨1, (one_smul _ _).symm⟩, fun (v : BinVec ↥S) => ?_⟩
  · exact (Matrix.mem_unitaryGroup_iff' (n := ↥S → Fin 2)).mpr (detM_unitary hf.injective)
  · obtain ⟨w, z, hw⟩ := hP v
    refine ⟨w, z, ?_⟩
    change detM f * pauliOp v * (detM f)ᴴ = z • pauliOp w
    rw [detM_conj hf]
    ext x y
    exact hw x y

/-! #### CNOT -/

/-- The action of a CNOT gate on the two sites of an edge. -/
def cnotF {S : Finset X} (c t : ↥S) (y : ↥S → Fin 2) : ↥S → Fin 2 :=
  Function.update y t (y t + y c)

lemma fin2_add_add (a b : Fin 2) : a + b + b = a := by revert a b; decide

lemma cnotF_involutive {S : Finset X} {c t : ↥S} (h : c ≠ t) : Function.Involutive (cnotF c t) := by
  intro y
  funext w
  unfold cnotF
  by_cases hw : w = t
  · subst hw
    rw [Function.update_self, Function.update_self, Function.update_of_ne h, fin2_add_add]
  · rw [Function.update_of_ne hw, Function.update_of_ne hw]

lemma cnot_pauli (x z x' z' : ZMod 2) : ∃ φ : ℂ, ∀ a a' b b' : Fin 2,
    pauli1 x z a b * pauli1 x' z' (a' + a) (b' + b) =
      φ * (pauli1 x (z + z') a b * pauli1 (x' + x) z' a' b') := by
  have hI : ∀ (x z x' z' : ZMod 2) (a a' b b' : Fin 2),
      xzI x z a b * xzI x' z' (a' + a) (b' + b) =
        xzI x (z + z') a b * xzI (x' + x) z' a' b' := by decide
  refine ⟨pf x z * pf x' z' / (pf x (z + z') * pf (x' + x) z'), fun a a' b b' => ?_⟩
  have h := congrArg (Int.cast : ℤ → ℂ) (hI x z x' z' a a' b b')
  push_cast at h
  have h1 := pf_ne_zero x (z + z')
  have h2 := pf_ne_zero (x' + x) z'
  rw [pauli1_eq, pauli1_eq, pauli1_eq, pauli1_eq]
  field_simp
  linear_combination pf x z * pf x' z' * h

lemma clifford_cnot {S : Finset X} (c t : ↥S) (hne : c ≠ t) (hS : ∀ q : ↥S, q = c ∨ q = t)
    (h : ∑ _o : Fin 1, (detM (cnotF c t))ᴴ * detM (cnotF c t) = 1) :
    (mkPrim S (fun _ : Fin 1 => detM (cnotF c t)) h).IsCliffordUnitary := by
  refine clifford_of_perm _ _ (cnotF_involutive hne) (fun v => ?_) h
  obtain ⟨φ, hφ⟩ := cnot_pauli (v (c, 0)) (v (c, 1)) (v (t, 0)) (v (t, 1))
  refine ⟨fun p => if p.1 = c then (if p.2 = 0 then v (c, 0) else v (c, 1) + v (t, 1))
    else (if p.2 = 0 then v (t, 0) + v (c, 0) else v (t, 1)), φ, fun x y => ?_⟩
  have hprod : ∀ F : ↥S → ℂ, ∏ q, F q = F c * F t := fun F =>
    Fintype.prod_eq_mul _ _ hne fun q hq => (hS q).elim (fun h => absurd h hq.1)
      fun h => absurd h hq.2
  have e1 : ∀ y : ↥S → Fin 2, cnotF c t y c = y c := fun y => Function.update_of_ne hne _ _
  have e2 : ∀ y : ↥S → Fin 2, cnotF c t y t = y t + y c := fun y => Function.update_self _ _ _
  unfold pauliOp
  rw [hprod, hprod]
  simp only [e1, e2, if_true, if_neg hne.symm, one_ne_zero, if_false]
  exact hφ _ _ _ _

/-- The classical action of simultaneous CNOT gates with controls `c i` and targets `t i`. -/
def addF {ι : Type*} [Fintype ι] {V : Type*} [DecidableEq V] (c t : ι → V) (z : V → Fin 2) :
    V → Fin 2 :=
  fun v => z v + ∑ i, if t i = v then z (c i) else 0

lemma addF_target {ι : Type*} [Fintype ι] {V : Type*} [DecidableEq V] {c t : ι → V}
    (ht : Function.Injective t) (z : V → Fin 2) (i : ι) : addF c t z (t i) = z (t i) + z (c i) := by
  classical
  unfold addF
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg fun h => hj (ht h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma addF_other {ι : Type*} [Fintype ι] {V : Type*} [DecidableEq V] {c t : ι → V}
    (z : V → Fin 2) {v : V} (hv : ∀ i, t i ≠ v) : addF c t z v = z v := by
  unfold addF
  rw [Finset.sum_eq_zero fun i _ => if_neg (hv i), add_zero]

variable [Fintype X] {G : SimpleGraph X} {Y : Type*}

theorem Proto.cnots {ι : Type} [Fintype ι] (c t : ι → X) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (hadj : ∀ i, G.Adj (c i) (t i))
    (A : Matrix (X → Fin 2) Y ℂ) : Proto G A (fun _ : Unit => detM (addF c t) * A) 1 := by
  let c' : ∀ i, ↥({c i, t i} : Finset X) := fun i => ⟨c i, Finset.mem_insert_self _ _⟩
  let t' : ∀ i, ↥({c i, t i} : Finset X) := fun i =>
    ⟨t i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : ∀ i, c' i ≠ t' i := fun i h => hct i i (congrArg Subtype.val h)
  have htp : ∀ i, ∑ _o : Fin 1, (detM (cnotF (c' i) (t' i)))ᴴ * detM (cnotF (c' i) (t' i)) = 1 :=
    fun i => sum_kraus_one (detM_unitary (cnotF_involutive (hne i)).injective)
  have h := Proto.uLayer (G := G) (A := A) (fun i : ι => ({c i, t i} : Finset X))
    (fun i (_ : Fin 1) => detM (cnotF (c' i) (t' i))) htp
    (fun i j hij => by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_insert.mp hv with h1 | h1 <;> rcases Finset.mem_insert.mp hv' with h2 | h2
      · exact hij (hc (h1.symm.trans h2))
      · exact hct i j (h1.symm.trans (Finset.mem_singleton.mp h2))
      · exact hct j i (h2.symm.trans (Finset.mem_singleton.mp h1))
      · exact hij (ht ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2))))
    (fun i => Or.inr ⟨c i, t i, hadj i, rfl⟩)
    (fun i => Or.inl (clifford_cnot (c' i) (t' i) (hne i) (fun q =>
      (Finset.mem_insert.mp q.2).imp (fun h => Subtype.ext h)
        fun h => Subtype.ext (Finset.mem_singleton.mp h)) (htp i)))
  refine h.map (fun _ => ()) fun r => ⟨1, ?_⟩
  rw [one_smul]
  congr 1
  ext x y
  unfold uOp detM
  have hkey : x = addF c t y ↔ (∀ w, (∀ i, w ∉ ({c i, t i} : Finset X)) → x w = y w) ∧
      ∀ i, restrictCfg {c i, t i} x = cnotF (c' i) (t' i) (restrictCfg {c i, t i} y) := by
    constructor
    · rintro rfl
      refine ⟨fun w hw => addF_other y fun i h => hw i ?_, fun i => ?_⟩
      · rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · funext s
        by_cases hs : s = t' i
        · rw [hs]
          unfold cnotF
          rw [Function.update_self]
          exact addF_target ht y i
        · unfold cnotF
          rw [Function.update_of_ne hs]
          have hs' : s.1 = c i := by
            rcases Finset.mem_insert.mp s.2 with h1 | h1
            · exact h1
            · exact absurd (Subtype.ext (Finset.mem_singleton.mp h1)) hs
          change addF c t y s.1 = y s.1
          rw [hs']
          exact addF_other y fun j h => hct i j h.symm
    · rintro ⟨h1, h2⟩
      funext w
      by_cases hw : ∃ i, t i = w
      · obtain ⟨i, rfl⟩ := hw
        rw [addF_target ht]
        have := congrFun (h2 i) (t' i)
        unfold cnotF at this
        rw [Function.update_self] at this
        exact this
      · push Not at hw
        rw [addF_other y hw]
        by_cases hw' : ∃ i, c i = w
        · obtain ⟨i, rfl⟩ := hw'
          have := congrFun (h2 i) (c' i)
          unfold cnotF at this
          rw [Function.update_of_ne (hne i)] at this
          exact this
        · push Not at hw'
          refine h1 w fun i hi => ?_
          rcases Finset.mem_insert.mp hi with h3 | h3
          · exact hw' i h3.symm
          · exact hw i (Finset.mem_singleton.mp h3).symm
  by_cases hx : x = addF c t y
  · obtain ⟨h1, h2⟩ := hkey.mp hx
    rw [if_pos hx, if_pos h1]
    exact Finset.prod_eq_one fun i _ => if_pos (h2 i)
  · rw [if_neg hx]
    split_ifs with h1
    · by_cases h2 : ∀ i, restrictCfg {c i, t i} x =
          cnotF (c' i) (t' i) (restrictCfg {c i, t i} y)
      · exact absurd (hkey.mpr ⟨h1, h2⟩) hx
      · push Not at h2
        obtain ⟨i, hi⟩ := h2
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · rfl

/-! #### SWAP -/

lemma pauliOp_reindex {S : Type*} [Fintype S] (τ : S → S) (hτ : Function.Involutive τ)
    (v : BinVec S) (x y : S → Fin 2) :
    pauliOp v (x ∘ τ) (y ∘ τ) = pauliOp (fun p => v (τ p.1, p.2)) x y := by
  unfold pauliOp
  refine Fintype.prod_equiv hτ.toPerm _ _ fun q => ?_
  simp only [Function.Involutive.coe_toPerm, Function.comp_apply, hτ q]

/-- Simultaneous SWAP gates along the edges `{v, τ v}` of an involution `τ` that moves every
site to itself or to a neighbour. -/
theorem Proto.swaps (τ : X → X) (hτ : Function.Involutive τ)
    (hadj : ∀ v, τ v = v ∨ G.Adj v (τ v)) (A : Matrix (X → Fin 2) Y ℂ) :
    Proto G A (fun _ : Unit => detM (fun z : X → Fin 2 => z ∘ τ) * A) 1 := by
  classical
  let I : Finset (Finset X) := Finset.univ.image fun v => ({v, τ v} : Finset X)
  have hI : ∀ i : ↥I, ∃ v, ({v, τ v} : Finset X) = i.1 := fun i => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp i.2
    exact ⟨v, hv⟩
  have hmem : ∀ i : ↥I, ∀ w ∈ i.1, i.1 = {w, τ w} := by
    intro i w hw
    obtain ⟨v, hv⟩ := hI i
    rw [← hv] at hw ⊢
    rcases Finset.mem_insert.mp hw with h | h
    · rw [h]
    · rw [Finset.mem_singleton.mp h, hτ v, Finset.pair_comm]
  have hstab : ∀ i : ↥I, ∀ w : ↥i.1, τ w.1 ∈ i.1 := by
    intro i w
    exact (Finset.ext_iff.mp (hmem i w.1 w.2) _).mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let τ' : ∀ i : ↥I, ↥i.1 → ↥i.1 := fun i w => ⟨τ w.1, hstab i w⟩
  have hτ' : ∀ i, Function.Involutive (τ' i) := fun i w => Subtype.ext (hτ w.1)
  let F : ∀ i : ↥I, (↥i.1 → Fin 2) → (↥i.1 → Fin 2) := fun i z => z ∘ τ' i
  have hF : ∀ i, Function.Involutive (F i) := fun i z => funext fun w => by
    change z (τ' i (τ' i w)) = z w
    rw [hτ' i w]
  have htp : ∀ i, ∑ _o : Fin 1, (detM (F i))ᴴ * detM (F i) = 1 := fun i =>
    sum_kraus_one (detM_unitary (hF i).injective)
  have hcl : ∀ i, (mkPrim i.1 (fun _ : Fin 1 => detM (F i)) (htp i)).IsCliffordUnitary := fun i =>
    clifford_of_perm _ _ (hF i) (fun v => ⟨fun p => v (τ' i p.1, p.2), 1, fun x y => by
      rw [one_mul]; exact pauliOp_reindex (τ' i) (hτ' i) v x y⟩) (htp i)
  have h := Proto.uLayer (G := G) (A := A) (fun i : ↥I => i.1)
    (fun i (_ : Fin 1) => detM (F i)) htp
    (fun i j hij => by
      rw [Finset.disjoint_left]
      intro w hw hw'
      exact hij (Subtype.ext ((hmem i w hw).trans (hmem j w hw').symm)))
    (fun i => by
      obtain ⟨v, hv⟩ := hI i
      rcases hadj v with h1 | h1
      · left
        change i.1.card = 1
        rw [← hv, h1, Finset.pair_eq_singleton, Finset.card_singleton]
      · right
        exact ⟨v, τ v, h1, hv.symm⟩)
    (fun i => Or.inl (hcl i))
  refine h.map (fun _ => ()) fun r => ⟨1, ?_⟩
  rw [one_smul]
  congr 1
  ext x y
  unfold uOp detM
  have hcov : ∀ w, ∃ i : ↥I, w ∈ i.1 := fun w =>
    ⟨⟨{w, τ w}, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩, Finset.mem_insert_self _ _⟩
  rw [if_pos fun w hw => by obtain ⟨i, hi⟩ := hcov w; exact absurd hi (hw i)]
  by_cases hx : x = y ∘ τ
  · rw [if_pos hx]
    refine Finset.prod_eq_one fun i _ => if_pos ?_
    rw [hx]
    rfl
  · rw [if_neg hx]
    by_cases h2 : ∀ i : ↥I, restrictCfg i.1 x = F i (restrictCfg i.1 y)
    · refine absurd (funext fun w => ?_) hx
      obtain ⟨i, hi⟩ := hcov w
      exact congrFun (h2 i) ⟨w, hi⟩
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end Reversible

end IntrinsicCost
