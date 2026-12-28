import Mathlib
import IntrinsicCost.Circuit.Gates

/-!
# Coherent classical steps

`ClStep G Z f t`: a protocol with at most `t` layers acts as the classical map `f` on the basis
states in `Z`.  The states may carry any label, so the statement also covers superpositions and
states entangled with a reference: the matrix with columns `|g y⟩` becomes the matrix with
columns `|f (g y)⟩`, up to one scalar for each trajectory.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A protocol with at most `t` layers acts as `f` on the basis states in `Z`. -/
def ClStep (G : SimpleGraph V) (Z : Set (V → Fin 2)) (f : (V → Fin 2) → V → Fin 2) (t : ℕ) :
    Prop :=
  ∀ (Y : Type) (g : Y → V → Fin 2), (∀ y, g y ∈ Z) →
    Proto G (detM g) (fun _ : Unit => detM (f ∘ g)) t

variable {Z Z' : Set (V → Fin 2)} {f f' : (V → Fin 2) → V → Fin 2} {t t' t₁ t₂ : ℕ}

theorem ClStep.of_op
    (h : ∀ (Y : Type) (A : Matrix (V → Fin 2) Y ℂ), Proto G A (fun _ : Unit => detM f * A) t) :
    ClStep G Set.univ f t := fun Y g _ => (h Y (detM g)).congr fun _ => detM_mul f g

theorem ClStep.comp (h₁ : ClStep G Z f t₁) (h₂ : ClStep G Z' f' t₂) (hZ : ∀ z ∈ Z, f z ∈ Z') :
    ClStep G Z (f' ∘ f) (t₁ + t₂) := fun Y g hg =>
  (h₁ Y g hg).bind fun _ => h₂ Y (f ∘ g) fun y => hZ _ (hg y)

theorem ClStep.dom (h : ClStep G Z' f t) (hZ : Z ⊆ Z') : ClStep G Z f t := fun Y g hg =>
  h Y g fun y => hZ (hg y)

theorem ClStep.time (h : ClStep G Z f t) (ht : t ≤ t') : ClStep G Z f t' := fun Y g hg =>
  (h Y g hg).mono ht

theorem ClStep.congr (h : ClStep G Z f t) (hf : ∀ z ∈ Z, f z = f' z) : ClStep G Z f' t :=
  fun Y g hg => (h Y g hg).congr fun _ => by
    congr 1
    exact funext fun y => hf _ (hg y)

theorem ClStep.id : ClStep G Z (fun z => z) 0 := fun _ _ _ =>
  Proto.ret () ⟨1, (one_smul _ _).symm⟩

/-- Simultaneous CNOT gates on disjoint edges. -/
theorem ClStep.cnots {ι : Type} [Fintype ι] (c t : ι → V) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (hadj : ∀ i, G.Adj (c i) (t i)) :
    ClStep G Set.univ (addF c t) 1 :=
  ClStep.of_op fun _ A => Proto.cnots c t hc ht hct hadj A

/-- Simultaneous SWAP gates. -/
theorem ClStep.swaps (τ : V → V) (hτ : Function.Involutive τ)
    (hadj : ∀ v, τ v = v ∨ G.Adj v (τ v)) :
    ClStep G Set.univ (fun z : V → Fin 2 => z ∘ τ) 1 :=
  ClStep.of_op fun _ A => Proto.swaps τ hτ hadj A

/-! ### Entries of some products -/

lemma mul_detM_apply {T Y : Type*} [Fintype T] [DecidableEq T] {S : Type*} (M : Matrix S T ℂ)
    (g : Y → T) (x : S) (y : Y) : (M * detM g) x y = M x (g y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · simp [detM]
  · intro z _ hz
    simp [detM, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma detM_mul_apply {T Y : Type*} [Fintype T] [DecidableEq T] {f : T → T}
    (hf : Function.Involutive f) (M : Matrix T Y ℂ) (x : T) (y : Y) :
    (detM f * M) x y = M (f x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [detM, hf x]
  · intro a _ ha
    rw [detM, if_neg, zero_mul]
    intro h
    exact ha (by rw [h, hf a])
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma measOp_mul_apply {P : Type} {Y : Type*} (s : P → V) (r : P → Fin 2)
    (M : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) [Decidable (∀ p, x (s p) = r p)] :
    (measOp s r * M) x y = if ∀ p, x (s p) = r p then M x y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · unfold measOp
    by_cases h : ∀ p, x (s p) = r p
    · rw [if_pos h, if_pos ⟨rfl, h⟩, one_mul]
    · rw [if_neg h, if_neg fun h' => h h'.2, zero_mul]
  · intro a _ ha
    unfold measOp
    rw [if_neg fun h => ha h.1.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma locOp_mul (U U' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    locOp U * locOp U' = locOp fun v => U v * U' v := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [locOp, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib.symm

omit [Fintype V] in
lemma addF_involutive {ι : Type*} [Fintype ι] {c t : ι → V} (ht : Function.Injective t)
    (hct : ∀ i j, c i ≠ t j) : Function.Involutive (addF c t) := by
  intro z
  funext v
  by_cases hv : ∃ i, t i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [addF_target ht, addF_target ht, addF_other z fun j h => hct i j h.symm, fin2_add_add]
  · push Not at hv
    rw [addF_other _ hv, addF_other _ hv]

/-! ### Pauli corrections and joint parity measurements -/

lemma pauliX_apply (q a b : Fin 2) :
    pauli1 ((q : ℕ) : ZMod 2) 0 a b = if a = b + q then 1 else 0 := by
  rcases fin2_cases q with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;> simp [pauli1, ZMod.val_one, ZMod.val_zero]

/-- The sign `(-1)^{a b}`. -/
noncomputable def sg (a b : Fin 2) : ℂ := if a = 1 ∧ b = 1 then -1 else 1

lemma pauliZ_apply (q a b : Fin 2) :
    pauli1 0 ((q : ℕ) : ZMod 2) a b = if a = b then sg q b else 0 := by
  rcases fin2_cases q with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;>
    rcases fin2_cases b with rfl | rfl <;> simp [pauli1, sg, ZMod.val_zero]

/-- A layer of bit flips `X^{q v}`. -/
theorem Proto.flips {Y : Type*} (q : V → Fin 2) (A : Matrix (V → Fin 2) Y ℂ) :
    Proto G A (fun _ : Unit => detM (fun (z : V → Fin 2) v => z v + q v) * A) 1 := by
  refine (Proto.locals (G := G) (fun v => pauli1 ((q v : ℕ) : ZMod 2) 0)
    (fun v => Cl1.pauli _ _) A).congr fun _ => ?_
  congr 1
  ext x y
  unfold locOp detM
  simp only [pauliX_apply]
  by_cases h : x = fun v => y v + q v
  · rw [if_pos h]
    exact Finset.prod_eq_one fun v _ => if_pos (congrFun h v)
  · rw [if_neg h]
    have h' : ∃ v, x v ≠ y v + q v := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨v, hv⟩ := h'
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

/-- The projector onto the configurations with `x (t i) + x (c i) = r i`. -/
noncomputable def zzOp {ι : Type} (c t : ι → V) (r : ι → Fin 2) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ := by
  classical
  exact fun x y => if x = y ∧ ∀ i, x (t i) + x (c i) = r i then 1 else 0

lemma zzOp_mul_apply {ι : Type} {Y : Type*} (c t : ι → V) (r : ι → Fin 2)
    (M : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y)
    [Decidable (∀ i, x (t i) + x (c i) = r i)] :
    (zzOp c t r * M) x y = if ∀ i, x (t i) + x (c i) = r i then M x y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · unfold zzOp
    by_cases h : ∀ i, x (t i) + x (c i) = r i
    · rw [if_pos h, if_pos ⟨rfl, h⟩, one_mul]
    · rw [if_neg h, if_neg fun h' => h h'.2, zero_mul]
  · intro a _ ha
    unfold zzOp
    rw [if_neg fun h => ha h.1.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Joint `ZZ` measurements on disjoint edges, by CNOT, `Z` measurement, CNOT. -/
theorem Proto.zz {ι : Type} [Fintype ι] {Y : Type*} (c t : ι → V) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (hadj : ∀ i, G.Adj (c i) (t i))
    (A : Matrix (V → Fin 2) Y ℂ) : Proto G A (fun r : ι → Fin 2 => zzOp c t r * A) 3 := by
  have hinv := addF_involutive (V := V) ht hct
  refine (Proto.cnots c t hc ht hct hadj A).bind (t₂ := 2) fun _ =>
    (Proto.measZ t ht _).bind (t₂ := 1) fun r =>
      (Proto.cnots c t hc ht hct hadj _).map (fun _ => r) fun _ => ⟨1, ?_⟩
  classical
  rw [one_smul]
  ext x y
  rw [detM_mul_apply hinv, measOp_mul_apply, detM_mul_apply hinv, hinv x, zzOp_mul_apply]
  refine if_congr (forall_congr' fun i => ?_) rfl rfl
  rw [addF_target ht]

end IntrinsicCost
