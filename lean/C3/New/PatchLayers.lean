import C3.New.PatchStrips
import C3.New.LargePatch
import C3.New.Theorem16

/-!
# Three layers do not suffice, by the count of legs

Section VII, "Arbitrary two-qubit operations", and Appendix F.  This module joins the two parts of the argument for the
lower bound of Theorem 16: the counting argument by hand for `h, w ≥ 5` (`large_four_le`) and the rank tests on strips
when the shorter side has length three or four (`short_side_four_le`).

* `patch_layers`: every branch of nonzero probability of an exact circuit on a patch with both sides at least three has at
  least four layers of two-qubit operations.
* `patch_depth`: the same for the depth `T₂` of the circuit, the maximum over the branches of nonzero probability.
* `large_patch_depth`: the part for `h, w ≥ 5`.  It does not use the computer search.
* `theorem_16_of_legs`: Theorem 16 with this proof of the lower bound.

`C3.Patch.theorem_16` has the same statement and another proof of the lower bound, by a window at the center or at an end
of the patch.
-/

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

section Joined

variable {h w : ℕ} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- **Three layers do not suffice in any branch**, for all patches with both sides at least three. -/
theorem patch_layers (hh : 3 ≤ h) (hw : 3 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2)) (hex : c.IsExact (patch h w σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) : 4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 := by
  by_cases hs : h ≤ 4 ∨ w ≤ 4
  · exact short_side_four_le σ hh hw hs c hex β hβ
  · exact large_four_le (by omega) (by omega) c hex β hβ

/-- The depth is at least the number of layers of any branch of nonzero probability. -/
lemma layers_le_depth {D : Type} [Fintype D] [DecidableEq D] {C : PauliList D}
    (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2)) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ c.T2 := by
  unfold HwCircuit.T2 HwCircuit.worstLayersWith
  exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith QOp.IsTwoQubit β.2.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩)

/-- **The lower bound of Theorem 16 by the count of legs.** -/
theorem patch_depth (hh : 3 ≤ h) (hw : 3 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2)) (hex : c.IsExact (patch h w σ)) :
    4 ≤ c.T2 := by
  obtain ⟨β, hβ⟩ := exists_K_ne_zero c
  exact (patch_layers σ hh hw c hex β hβ).trans (layers_le_depth c β hβ)

/-- **The part of the lower bound proved by hand**, for `h, w ≥ 5`. -/
theorem large_patch_depth (hh : 5 ≤ h) (hw : 5 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2)) (hex : c.IsExact (patch h w σ)) :
    4 ≤ c.T2 := by
  obtain ⟨β, hβ⟩ := exists_K_ne_zero c
  exact (large_four_le hh hw c hex β hβ).trans (layers_le_depth c β hβ)

/-- **Theorem 16** with the lower bound by the count of legs. -/
theorem theorem_16_of_legs (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsLeast {t | ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ))
      (Fin (patch h w σ).r → ZMod 2), c.IsExact (patch h w σ) ∧ c.T2 = t} 4 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, h2, -, -, -, h3, -⟩ := patch_circuit (by omega) (by omega) σ
    exact ⟨c, h2, h3⟩
  · rintro t ⟨c, h2, rfl⟩
    exact patch_depth σ hh hw c h2

end Joined

end C3.Legs
