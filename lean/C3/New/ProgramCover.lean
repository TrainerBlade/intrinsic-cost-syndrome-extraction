import C3.New.EdgeCover
import C3.New.ProgramTree

/-!
# The CNOT gates of a program

`progTree_applies`: every trajectory of the circuit of a program applies every CNOT gate of the program.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {dec : ℕ → V} {R : Type}
  {rep : (ℕ → ZMod 2) → R}

/-- Every trajectory applies every CNOT gate of the program. -/
theorem progTree_applies : ∀ (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l)
    (ρ : ℕ → ZMod 2) (β : (progTree G dec rep P h ρ).Traj) (a b : ℕ), (∃ l ∈ P, Gate.cx a b ∈ l) →
      Applies {dec a, dec b} (progTree G dec rep P h ρ) β
  | [], _, _, _, _, _, ⟨_, h, _⟩ => absurd h (by simp)
  | l :: P, h, ρ, ⟨o, _, β⟩, a, b, ⟨l', hl', hab⟩ => by
    rcases List.mem_cons.mp hl' with rfl | hl'
    · refine Or.inl ?_
      obtain ⟨i, hi⟩ := List.get_of_mem hab
      refine ⟨i, ?_, ?_⟩
      · change (gateOp dec ρ (l'.get i)).IsCNOT
        exact (((h l' List.mem_cons_self).legal _ (List.get_mem l' i)).isCx_iff ρ).mpr (by rw [hi]; rfl)
      · change (gateOp dec ρ (l'.get i)).sites = _
        rw [gateOp_sites, hi]; rfl
    · exact Or.inr (progTree_applies P _ _ β a b ⟨l', hl', hab⟩)

end C3
