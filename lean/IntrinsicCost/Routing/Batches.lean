import Mathlib
import IntrinsicCost.Circuit.Classical

/-!
# Families of CNOT gates: conjugation by a copy, and splitting into batches
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ι : Type} [Fintype ι]

omit [Fintype V] in
lemma addF_control {c t : ι → V} (hct : ∀ i j, c i ≠ t j) (z : V → Fin 2) (i : ι) :
    addF c t z (c i) = z (c i) := addF_other z fun j h => hct i j h.symm

omit [Fintype V] in
/-- Repeating a family of CNOT gates undoes it, also when targets are repeated. -/
lemma addF_addF {c t : ι → V} (hct : ∀ i j, c i ≠ t j) (z : V → Fin 2) :
    addF c t (addF c t z) = z := by
  funext v
  change addF c t z v + ∑ i, (if t i = v then addF c t z (c i) else 0) = z v
  have h : ∑ i, (if t i = v then addF c t z (c i) else 0) = ∑ i, if t i = v then z (c i) else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [addF_control hct]
  rw [h]
  exact fin2_add_add _ _

/-- **CNOT through a parked copy.**  Copy the controls to parking sites in `|0⟩`, use the copies
as controls, and remove the copies. -/
theorem conj_copy {Z Z₁ Z₂ : Set (V → Fin 2)} {c p t : ι → V} {T₁ T₂ : ℕ}
    (hp : Function.Injective p) (ht : Function.Injective t)
    (hcp : ∀ i j, c i ≠ p j) (hpt : ∀ i j, p i ≠ t j) (hct : ∀ i j, c i ≠ t j)
    (h0 : ∀ z ∈ Z, ∀ i, z (p i) = 0)
    (h1 : ClStep G Z₁ (addF c p) T₁) (h2 : ClStep G Z₂ (addF p t) T₂)
    (hZ1 : Z ⊆ Z₁) (hZ2 : ∀ z ∈ Z, addF c p z ∈ Z₂)
    (hZ3 : ∀ z ∈ Z, addF p t (addF c p z) ∈ Z₁) : ClStep G Z (addF c t) (T₁ + T₂ + T₁) := by
  refine (((h1.dom hZ1).comp h2 hZ2).comp h1 hZ3).congr fun z hz => ?_
  funext v
  change addF c p (addF p t (addF c p z)) v = addF c t z v
  by_cases hv : ∃ i, p i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [addF_target hp, addF_control hpt, addF_target hp, addF_other _ fun j h => hct i j h.symm,
      addF_control hcp, addF_other _ fun j h => hpt i j h.symm, fin2_add_add]
  · push Not at hv
    rw [addF_other _ hv]
    by_cases hv' : ∃ i, t i = v
    · obtain ⟨i, rfl⟩ := hv'
      rw [addF_target ht, addF_target ht, addF_other _ hv, addF_target hp, h0 z hz, zero_add]
    · push Not at hv'
      rw [addF_other _ hv', addF_other _ hv', addF_other _ hv]

omit [Fintype V] in
lemma addF_subtype (P : ι → Prop) [DecidablePred P] (c t : ι → V) (z : V → Fin 2) (v : V) :
    addF (fun i : {i // P i} => c i.1) (fun i => t i.1) z v =
      z v + ∑ i ∈ Finset.univ.filter P, if t i = v then z (c i) else 0 := by
  unfold addF
  congr 1
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp)
    (fun i => if t i = v then z (c i) else 0)).symm

/-- **Batches.**  If the gates carry a batch number `f i < K` and every batch can be done in `T`
layers, the whole family can be done in `K * T` layers. -/
theorem batches {Z : Set (V → Fin 2)} {c t : ι → V} (hct : ∀ i j, c i ≠ t j) (f : ι → ℕ)
    (K T : ℕ) (hf : ∀ i, f i < K)
    (hZ : ∀ z ∈ Z, ∀ s : Finset ι, (fun v => z v + ∑ i ∈ s, if t i = v then z (c i) else 0) ∈ Z)
    (h : ∀ k < K, ClStep G Z (addF (fun i : {i // f i = k} => c i.1) (fun i => t i.1)) T) :
    ClStep G Z (addF c t) (K * T) := by
  classical
  have key : ∀ k ≤ K, ClStep G Z (addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1))
      (k * T) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      refine ClStep.id.congr fun z _ => ?_
      funext v
      rw [addF_subtype]
      simp
    | succ k ih =>
      intro hk
      have h1 := (ih (by omega)).comp (h k (by omega)) (by
        intro z hz
        have : addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1) z =
            fun v => z v + ∑ i ∈ Finset.univ.filter (fun i => f i < k),
              if t i = v then z (c i) else 0 := funext fun v => addF_subtype _ c t z v
        rw [this]
        exact hZ z hz _)
      rw [Nat.succ_mul]
      refine h1.congr fun z _ => ?_
      funext v
      change addF (fun i : {i // f i = k} => c i.1) (fun i => t i.1)
        (addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1) z) v = _
      rw [addF_subtype, addF_subtype, addF_subtype]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => f i = k), (if t i = v then
          addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1) z (c i) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i => f i = k), if t i = v then z (c i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [addF_other z fun j h' => hct i j.1 h'.symm]
      rw [h2, add_assoc]
      congr 1
      have h3 : Finset.univ.filter (fun i => f i < k + 1) =
          Finset.univ.filter (fun i => f i < k) ∪ Finset.univ.filter (fun i => f i = k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [h3, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      omega
  refine (key K le_rfl).congr fun z _ => ?_
  funext v
  rw [addF_subtype]
  unfold addF
  congr 1
  refine Finset.sum_congr (Finset.filter_true_of_mem fun i _ => hf i) fun _ _ => rfl

end IntrinsicCost
