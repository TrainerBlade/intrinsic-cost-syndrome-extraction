import C3.Base
import C3.V2.PropositionF1

/-!
# Exact circuits and a reference system

The definition of exact extraction is an equality for all matrices on the data qubits.  `exact_with_reference`
shows that the equality then also holds for all matrices on the data qubits and a finite reference system `R`
on which the circuit does not act.  This covers all states of the data that are entangled with a reference.
`branch_with_reference` is the statement for one trajectory: it acts on the data and the reference as a multiple
of the syndrome projector on the data, so it preserves all superpositions in the joint eigenspace.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

open scoped Kronecker

section Kron

variable {X Y R : Type*} [Fintype X] [Fintype Y] [Fintype R] [DecidableEq R]

/-- The block of a matrix on `X × R` for two elements of the reference. -/
def refBlock (ρ : Matrix (X × R) (X × R) ℂ) (r r' : R) : Matrix X X ℂ := fun x y => ρ (x, r) (y, r')

omit [Fintype Y] in
/-- An operator on `X` acts on every block. -/
lemma refBlock_mul (A : Matrix Y X ℂ) (B : Matrix X Y ℂ) (ρ : Matrix (X × R) (X × R) ℂ) (r r' : R) :
    refBlock ((A ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (B ⊗ₖ (1 : Matrix R R ℂ))) r r' = A * refBlock ρ r r' * B := by
  ext x y
  change ((A ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (B ⊗ₖ (1 : Matrix R R ℂ))) (x, r) (y, r') = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single r']
  · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun x'' _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]; rfl
    · intro r'' _ h
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm h), mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r'' _ h
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype X] [Fintype R] [DecidableEq R] in
lemma refBlock_ext {ρ ρ' : Matrix (X × R) (X × R) ℂ} (h : ∀ r r', refBlock ρ r r' = refBlock ρ' r r') :
    ρ = ρ' := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  exact congrFun (congrFun (h r r') x) y

omit [Fintype Y] in
/-- A Kraus sum acts on every block. -/
lemma refBlock_sum {μ : Type*} (U : Finset μ) (M : μ → Matrix Y X ℂ) (ρ : Matrix (X × R) (X × R) ℂ)
    (r r' : R) :
    refBlock (∑ i ∈ U, (M i ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (M i ⊗ₖ (1 : Matrix R R ℂ))ᴴ) r r' =
      ∑ i ∈ U, M i * refBlock ρ r r' * (M i)ᴴ := by
  have h1 : ∀ i, refBlock ((M i ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (M i ⊗ₖ (1 : Matrix R R ℂ))ᴴ) r r' =
      M i * refBlock ρ r r' * (M i)ᴴ := fun i => by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, refBlock_mul]
  rw [← Finset.sum_congr rfl fun i _ => h1 i]
  ext x y
  simp only [refBlock, Matrix.sum_apply]

omit [Fintype Y] in
/-- **Two completely positive maps that agree on all matrices agree with any finite reference.** -/
theorem kraus_with_reference {ι κ : Type*} (S : Finset ι) (S' : Finset κ) (K : ι → Matrix Y X ℂ)
    (L : κ → Matrix Y X ℂ)
    (h : ∀ ρ : Matrix X X ℂ, ∑ i ∈ S, K i * ρ * (K i)ᴴ = ∑ j ∈ S', L j * ρ * (L j)ᴴ)
    (ρ : Matrix (X × R) (X × R) ℂ) :
    ∑ i ∈ S, (K i ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
      ∑ j ∈ S', (L j ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (L j ⊗ₖ (1 : Matrix R R ℂ))ᴴ :=
  refBlock_ext fun r r' => by rw [refBlock_sum, h, refBlock_sum]

end Kron

section Exact

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {C : PauliList D} {R : Type} [Fintype R] [DecidableEq R]

/-- **Exact extraction with a reference system.** -/
theorem exact_with_reference (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (s : Fin C.r → ZMod 2) (ρ : Matrix ((D → Fin 2) × R) ((D → Fin 2) × R) ℂ) :
    ∑ β ∈ Finset.univ.filter (fun β => c.report β = s),
        (c.K β ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (c.K β ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
      (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) := by
  have h := kraus_with_reference (R := R) (Finset.univ.filter fun β => c.report β = s) {()} c.K
    (fun _ => C.proj s) (fun ρ => by
      rw [hex s ρ, Finset.sum_singleton, proj_herm C hC s]) ρ
  rw [h, Finset.sum_singleton, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, proj_herm C hC s]

omit [Fintype R] in
/-- **One trajectory with a reference system**: a multiple of the syndrome projector on the data. -/
theorem branch_with_reference (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (β : c.FTraj) : ∃ z : ℂ, c.K β ⊗ₖ (1 : Matrix R R ℂ) = z • (C.proj (c.report β) ⊗ₖ (1 : Matrix R R ℂ)) := by
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex β
  exact ⟨z, by rw [hz, Matrix.smul_kronecker]⟩

end Exact

end C3
