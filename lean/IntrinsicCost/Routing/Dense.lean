import Mathlib
import IntrinsicCost.Routing.Batches
import IntrinsicCost.Routing.Perm

/-!
# CNOT matchings on a full grid

On the `a × b` grid any family of CNOT gates on disjoint pairs of sites, wherever the sites are
and without any free ancilla, is done in `3 (2 (2 b + a) + 1)` layers: the pairs are treated in
three batches; each batch is routed to disjoint dominoes, where the gates are applied, and routed
back.  The dominoes are horizontal when `b ≥ 2` and vertical on a grid with a single column.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {a b : ℕ} {ι : Type} [Fintype ι]

theorem domino_matching (c t dc dt : ι → Fin a × Fin b) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) (hdc : Function.Injective dc)
    (hdt : Function.Injective dt) (hdct : ∀ i j, dc i ≠ dt j)
    (hadj : ∀ i, (gridGraph a b).Adj (dc i) (dt i)) :
    ClStep (gridGraph a b) Set.univ (addF c t) (2 * (2 * b + a) + 1) := by
  obtain ⟨π, hπ⟩ := exists_perm_extending (Sum.elim c t) (Sum.elim dc dt)
    (hc.sumElim ht hct) (hdc.sumElim hdt hdct)
  have hπc : ∀ i, π (c i) = dc i := fun i => hπ (Sum.inl i)
  have hπt : ∀ i, π (t i) = dt i := fun i => hπ (Sum.inr i)
  have h := ((perm_route π).comp (ClStep.cnots dc dt hdc hdt hdct hadj)
    fun _ _ => Set.mem_univ _).comp (perm_route π.symm) fun _ _ => Set.mem_univ _
  refine (h.time (by omega)).congr fun z _ => funext fun v => ?_
  change addF dc dt (z ∘ π.symm) (π v) = addF c t z v
  by_cases hv : ∃ i, t i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [hπt, addF_target hdt, addF_target ht, ← hπt, ← hπc]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · push Not at hv
    rw [addF_other _ hv, addF_other]
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    · intro i h
      rw [← hπt] at h
      exact hv i (π.injective h)

/-- A CNOT matching on a grid with at least two columns, by horizontal dominoes. -/
theorem dense_matching_row (hb : 2 ≤ b) (c t : ι → Fin a × Fin b) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) :
    ClStep (gridGraph a b) Set.univ (addF c t) (3 * (2 * (2 * b + a) + 1)) := by
  refine batches hct (fun i => (c i).2.1 % 3) 3 _ (fun i => Nat.mod_lt _ (by norm_num))
    (fun _ _ _ => Set.mem_univ _) fun k _ => ?_
  have hlt : ∀ i : {i // (c i).2.1 % 3 = k}, 2 * ((c i.1).2.1 / 3) + 1 < b := by
    intro i
    have := (c i.1).2.2
    omega
  have hcol : ∀ i j : {i // (c i).2.1 % 3 = k}, (c i.1).1 = (c j.1).1 →
      (c i.1).2.1 / 3 = (c j.1).2.1 / 3 → i = j := by
    intro i j h1 h2
    have h3 := i.2
    have h4 := j.2
    exact Subtype.ext (hc (Prod.ext h1 (Fin.ext (by omega))))
  refine domino_matching (fun i : {i // (c i).2.1 % 3 = k} => c i.1) (fun i => t i.1)
    (fun i => ((c i.1).1, ⟨2 * ((c i.1).2.1 / 3), by have := hlt i; omega⟩))
    (fun i => ((c i.1).1, ⟨2 * ((c i.1).2.1 / 3) + 1, hlt i⟩))
    (fun i j h => Subtype.ext (hc h)) (fun i j h => Subtype.ext (ht h)) (fun i j => hct _ _)
    ?_ ?_ ?_ ?_
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact hcol i j h.1 (by omega)
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact hcol i j h.1 (by omega)
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    omega
  · intro i
    exact grid_adj_row _ _ _ rfl

/-- A CNOT matching on a grid with at least two rows, by vertical dominoes. -/
theorem dense_matching_col (ha : 2 ≤ a) (c t : ι → Fin a × Fin b) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) :
    ClStep (gridGraph a b) Set.univ (addF c t) (3 * (2 * (2 * b + a) + 1)) := by
  refine batches hct (fun i => (c i).1.1 % 3) 3 _ (fun i => Nat.mod_lt _ (by norm_num))
    (fun _ _ _ => Set.mem_univ _) fun k _ => ?_
  have hlt : ∀ i : {i // (c i).1.1 % 3 = k}, 2 * ((c i.1).1.1 / 3) + 1 < a := by
    intro i
    have := (c i.1).1.2
    omega
  have hrow : ∀ i j : {i // (c i).1.1 % 3 = k}, (c i.1).2 = (c j.1).2 →
      (c i.1).1.1 / 3 = (c j.1).1.1 / 3 → i = j := by
    intro i j h1 h2
    have h3 := i.2
    have h4 := j.2
    exact Subtype.ext (hc (Prod.ext (Fin.ext (by omega)) h1))
  refine domino_matching (fun i : {i // (c i).1.1 % 3 = k} => c i.1) (fun i => t i.1)
    (fun i => (⟨2 * ((c i.1).1.1 / 3), by have := hlt i; omega⟩, (c i.1).2))
    (fun i => (⟨2 * ((c i.1).1.1 / 3) + 1, hlt i⟩, (c i.1).2))
    (fun i j h => Subtype.ext (hc h)) (fun i j h => Subtype.ext (ht h)) (fun i j => hct _ _)
    ?_ ?_ ?_ ?_
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact hrow i j h.2 (by omega)
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact hrow i j h.2 (by omega)
  · intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    omega
  · intro i
    exact grid_adj_col _ _ _ rfl

/-- **Any CNOT matching on the full grid** in `3 (2 (2 b + a) + 1)` layers. -/
theorem dense_matching (c t : ι → Fin a × Fin b) (hc : Function.Injective c)
    (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) :
    ClStep (gridGraph a b) Set.univ (addF c t) (3 * (2 * (2 * b + a) + 1)) := by
  rcases Nat.lt_or_ge b 2 with hb | hb
  · rcases Nat.lt_or_ge a 2 with ha | ha
    · -- at most one site: there is no pair of distinct sites
      have hι : IsEmpty ι := by
        refine ⟨fun i => hct i i ?_⟩
        have h1 := (c i).1.2
        have h2 := (t i).1.2
        have h3 := (c i).2.2
        have h4 := (t i).2.2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      refine (ClStep.id.time (Nat.zero_le _)).congr fun z _ => funext fun v => ?_
      exact (addF_other z fun i => (hι.false i).elim).symm
    · exact dense_matching_col ha c t hc ht hct
  · exact dense_matching_row hb c t hc ht hct

end IntrinsicCost
