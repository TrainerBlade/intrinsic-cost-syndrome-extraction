import IntrinsicCost.Upstream.Theorem35
import C3.V2.PropositionF1

/-!
Theorem 13 of v3. The layer induction below adapts @wurtle's Formalpedia
Remark 3.6 (Apache-2.0). It counts all two-site layers, removes the CNOT
hypothesis, and uses the crossing test and depth argument of Proposition F.1.
This lower bound already holds with free initial product ancillas. A schedule
which charges preparation must count those operations explicitly.
-/
open IntrinsicCutCost
namespace C3

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

open Classical in
theorem cross_le_two_layers (G : SimpleGraph V) (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤ t.layersWith QOp.IsTwoQubit β *
        (edgeBoundary G L).card
  | GTree.stop _, _ => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, ⟨o, _, β⟩ => by
    have ih := cross_le_two_layers G L (next o) β
    simp only [GTree.countWith, GTree.layersWith]
    by_cases hc : ∃ i, (Lr.prim i).IsTwoQubit
    · rw [if_pos hc]
      calc _ ≤ (edgeBoundary G L).card + GTree.layersWith QOp.IsTwoQubit (next o) β *
            (edgeBoundary G L).card := by
              convert Nat.add_le_add (CheckP10.t35_layer_cross_le G L Lr) ih using 2
           _ = _ := by ring
    · rw [if_neg hc]
      have he : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        exact hc ⟨i, CheckP10.f1_cross_twoQubit G L _ (Lr.prim_ok i) (Finset.mem_filter.mp hi).2⟩
      calc _ ≤ 0 + GTree.layersWith QOp.IsTwoQubit (next o) β * (edgeBoundary G L).card := by
              convert Nat.add_le_add (le_of_eq (Finset.card_eq_zero.mpr (by convert he))) ih using 2
           _ = _ := by ring
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layersWith]
    exact cross_le_two_layers G L (next i) β

theorem two_le_depth {G : SimpleGraph V} {pos : D ↪ V} {R : Type} (c : HwCircuit G pos R) :
    c.T2 ≤ c.depth := by
  classical
  unfold HwCircuit.T2 HwCircuit.worstLayersWith
  apply Finset.sup_le
  intro β hβ
  have hK : c.K β ≠ 0 := by simpa using hβ
  exact (CheckP10.f1_layersWith_le _ _ _).trans (CheckP10.t35_layers_le_depth c β hK)

theorem branch_two_le_T2 {G : SimpleGraph V} {pos : D ↪ V} {R : Type}
    (c : HwCircuit G pos R) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ c.T2 := by
  classical
  unfold HwCircuit.T2 HwCircuit.worstLayersWith
  exact Finset.le_sup (f := fun b : c.FTraj => c.tree.layersWith QOp.IsTwoQubit b.2.1)
    (by simp [hβ])

/-- Both inequalities of Theorem 13, the zero-boundary case, and the
stronger per-trajectory estimate before taking a maximum. -/
theorem theorem_13 (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D)
    (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    c.T2 ≤ c.depth ∧
    ∀ L : Finset V,
      (∀ β : c.FTraj, c.K β ≠ 0 →
        chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β ∧
        c.cross L β ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 * (edgeBoundary G L).card) ∧
      (0 < (edgeBoundary G L).card →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * (edgeBoundary G L).card) ≤ c.T2) ∧
      (edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0) := by
  classical
  obtain ⟨bound, _, empty⟩ := theorem_3_5 G pos C hC hI c hex
  refine ⟨two_le_depth c, fun L => ⟨fun β h => ⟨bound L β h,
    cross_le_two_layers G L c.tree β.2.1⟩, ?_, empty L⟩⟩
  intro hb
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  have h : c.cross L β ≤ c.T2 * (edgeBoundary G L).card :=
    (cross_le_two_layers G L c.tree β.2.1).trans
      (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ))
  have hnat := (bound L β hβ).trans (Nat.mul_le_mul_left 2 h)
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show (c.T2 : ℝ) * (2 * (edgeBoundary G L).card) =
    2 * (c.T2 * ((edgeBoundary G L).card : ℝ)) by ring]
  exact_mod_cast hnat

end C3
