import C3.New.CssCode
import IntrinsicCost.LowerBound.Chi

/-!
# Counting checks that act on both sides

The rank formula for the intrinsic cost counts checks if no change of generators helps on either side:
when the checks that act on a side have linearly independent restrictions to it, for both sides of a
bipartition, then `χ_U` is the number of checks that act on both sides (`chi_eq_card`).  This is the way in
which the paper evaluates the cuts of the rotated surface code by hand.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The check `j` acts on a data qubit of `U`. -/
def ActsOn (C : PauliList D) (U : Set D) (j : Fin C.r) : Prop := ∃ q ∈ U, ∃ b, C.bin j (q, b) ≠ 0

/-- The checks that act on `U` have linearly independent restrictions to `U`. -/
def IndepOn (C : PauliList D) (U : Set D) : Prop :=
  ∀ a : Fin C.r → ZMod 2, (∀ q ∈ U, ∀ b, ∑ j, a j * C.bin j (q, b) = 0) → ∀ j, ActsOn C U j → a j = 0

omit [DecidableEq D] in
/-- The checks without support in the complement span the stabilizers supported on `U`. -/
lemma supportedIn_eq_span (C : PauliList D) (U : Set D) (h2 : IndepOn C Uᶜ) :
    supportedIn C.space U =
      Submodule.span (ZMod 2) (Set.range fun j : {j : Fin C.r // ¬ ActsOn C Uᶜ j} => C.bin j) := by
  classical
  apply le_antisymm
  · rintro v ⟨hv, hz⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
    have h3 := h2 a fun q hq b => by
      have h4 := hz q hq b
      rw [Finset.sum_apply] at h4
      exact h4
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : ActsOn C Uᶜ j
    · rw [h3 j hj, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    refine ⟨Submodule.subset_span ⟨j, rfl⟩, fun q hq b => ?_⟩
    by_contra h3
    exact hj ⟨q, hq, b, h3⟩

omit [DecidableEq D] in
/-- **The intrinsic cost counts the checks that act on both sides** if on each side the checks that act on
that side have linearly independent restrictions to it.  The checks are then independent as well. -/
theorem chi_eq_card (C : PauliList D) (U : Set D) (h1 : IndepOn C U) (h2 : IndepOn C Uᶜ)
    (h0 : ∀ j, C.bin j ≠ 0) :
    C.Indep ∧ chi C.space U = Nat.card {j : Fin C.r // ActsOn C U j ∧ ActsOn C Uᶜ j} := by
  classical
  have hside : ∀ j, ActsOn C U j ∨ ActsOn C Uᶜ j := by
    intro j
    by_contra hc
    push Not at hc
    refine h0 j (funext fun p => ?_)
    by_contra h3
    by_cases hp : p.1 ∈ U
    · exact hc.1 ⟨p.1, hp, p.2, h3⟩
    · exact hc.2 ⟨p.1, hp, p.2, h3⟩
  have hI : C.Indep := by
    refine Fintype.linearIndependent_iff.mpr fun a ha j => ?_
    have h3 : ∀ q b, ∑ j, a j * C.bin j (q, b) = 0 := fun q b => by
      have h4 := congrFun ha (q, b)
      rw [Finset.sum_apply] at h4
      exact h4
    rcases hside j with h | h
    · exact h1 a (fun q _ b => h3 q b) j h
    · exact h2 a (fun q _ b => h3 q b) j h
  refine ⟨hI, ?_⟩
  have e1 := chi_add_finrank C.space U
  have r1 : Module.finrank (ZMod 2) C.space = C.r := by
    have := finrank_span_eq_card hI
    rwa [Fintype.card_fin] at this
  have r2 : ∀ W : Set D, IndepOn C Wᶜ → Module.finrank (ZMod 2) (supportedIn C.space W) =
      (Finset.univ.filter fun j => ¬ ActsOn C Wᶜ j).card := fun W hW => by
    rw [supportedIn_eq_span C W hW]
    refine (finrank_span_eq_card
      (hI.comp (fun j : {j : Fin C.r // ¬ ActsOn C Wᶜ j} => j.1) Subtype.val_injective)).trans ?_
    rw [Fintype.card_subtype]
  rw [r1, r2 U h2, r2 Uᶜ (by rwa [compl_compl])] at e1
  have e2 : Nat.card {j : Fin C.r // ActsOn C U j ∧ ActsOn C Uᶜ j} =
      (Finset.univ.filter fun j => ActsOn C U j ∧ ActsOn C Uᶜ j).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e3 : (Finset.univ.filter fun j => ActsOn C U j ∧ ActsOn C Uᶜ j).card +
      (Finset.univ.filter fun j => ¬ ActsOn C Uᶜ j).card +
        (Finset.univ.filter fun j => ¬ ActsOn C Uᶜᶜ j).card = C.r := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_ : _ = ∑ _j : Fin C.r, 1) (by simp)
    rw [compl_compl]
    rcases hside j with h | h
    · by_cases h' : ActsOn C Uᶜ j <;> simp [h, h']
    · by_cases h' : ActsOn C U j <;> simp [h, h']
  rw [e2]
  omega

end C3
