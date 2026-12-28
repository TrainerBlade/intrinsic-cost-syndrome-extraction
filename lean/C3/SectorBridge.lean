import C3.V2.PropositionA2
import IntrinsicCost.Upstream.Corollary39

set_option autoImplicit true
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

/- Independent audit of the interface in Proposition A.2 of arXiv:2609.39705v2.
   This file is additional work. It is separate from the accepted proofs.
   Run it with tools/replay.py, which gives the solutions their own namespaces. -/
open IntrinsicCutCost Matrix
namespace Audit239

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D)
  (hC : C.Commuting) (hI : C.Indep)
  (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D))

/-- The two tests in A.2, summed over the complete Kraus refinement.
    The syndrome and frame come only from the observed report.
    No assumption on off-diagonal inputs or on the cut is made. -/
def SectorTests : Prop :=
  ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
    C.proj t *ᵥ ψ = ψ →
    (∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 ≠ t),
      ∑ x, ‖(c.K β *ᵥ ψ) x‖ ^ 2 = 0) ∧
    ∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 = t),
      (pauliOp (c.report β).2)ᴴ *
        Matrix.vecMulVec (c.K β *ᵥ ψ) (star (c.K β *ᵥ ψ)) *
          pauliOp (c.report β).2 = Matrix.vecMulVec ψ (star ψ)

include hC hI

/-- Apply the first conjunct of A.2 with a singleton Kraus index per trajectory.
    The completeness relation follows from the circuit, using the proof of 3.9. -/
theorem sector_to_framed (tests : SectorTests C c) : c.IsFramedExact C := by
  classical
  have inst := (proposition_A_2 C hC hI).1 c.FTraj 1
    (fun β _ => c.K β) (fun β => (c.report β).1)
    (fun β => (c.report β).2) (fun _ => 0)
  dsimp only at inst
  have tp : ∑ β : c.FTraj, ∑ _ : Fin 1, (c.K β)ᴴ * c.K β = 1 := by
    simpa using IntrinsicCost.Upstream.Corollary39.c39_KK c
  have full := inst tp
    (fun t ψ hn hp => by simpa using (tests t ψ hn hp).1)
    (fun t ψ hn hp => by simpa using (tests t ψ hn hp).2)
  intro t X
  simpa [mul_assoc] using full.2.1 t X

/-- Compose with the second conjunct. Keep the entire set of hardware conclusions. -/
theorem sector_to_cuts (tests : SectorTests C c) :
      (∀ (L : Finset V) (β : c.FTraj), c.K β ≠ 0 →
          chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β) ∧
      kappa G pos C.space / 2 ≤ (c.depth : ℝ) ∧
      (∀ L : Finset V, edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsRankTwo) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsCNOT) →
          0 < (edgeBoundary G L).card →
          (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤
            c.worstLayersWith QOp.IsCNOT) ∧
      (∀ L : Finset V, c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
          ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
            2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
              c.crossWith L QOp.IsPauliMeas β) ∧
      (∀ L : Finset V, 0 < bdryMatching G L →
          (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.depth) := by
  exact (proposition_A_2 C hC hI).2 G pos c (sector_to_framed C hC hI c tests)

#print axioms Audit239.sector_to_framed
#print axioms Audit239.sector_to_cuts
end Audit239
