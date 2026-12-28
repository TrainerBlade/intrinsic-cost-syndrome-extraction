import C3.New.GateRanks

/-!
# Remark 14 as one statement

`remark_14` collects every assertion of Remark 14: the exact operator Schmidt ranks of the named
operations across either cut between their two sites, the decomposition of SWAP into four
orthogonal products, both inequalities for Kraus operators that can be chosen with operator
Schmidt rank at most two, the weighted count for arbitrary unitary gates with Pauli measurements,
and the Bell measurement that attains the general bound.
-/

open IntrinsicCutCost Matrix

namespace C3

/-- The class of operations in the hypothesis of Remark 14 contains the three named kinds. -/
theorem named_rankAt {X : Type} [DecidableEq X] [Fintype X] (L : Finset X) {p : QOp X}
    (h : p.IsCNOT ∨ p.IsCZ ∨ (p.IsTwoQubit ∧ p.IsPauliMeas)) : RankAt L 2 p :=
  (RankLE.of_isRankTwo h).at L

/-- Remark 14 (Operator Schmidt rank of common operations). -/
theorem remark_14 :
    -- operator Schmidt ranks of the two-qubit gates and projectors, for both orders of the sides
    (∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset V), S.card = 2 → ∀ u v : ↥S, u ≠ v →
      ∀ A : Finset ↥S, A ≠ ∅ → A ≠ Finset.univ →
        opRank A (QOp.cnotOn u v) = 2 ∧ opRank A (QOp.czOn u v) = 2 ∧
        (∀ (w : BinVec ↥S) (σ : ℂ), σ ≠ 0 → ¬ (w (u, 0) = 0 ∧ w (u, 1) = 0) →
          ¬ (w (v, 0) = 0 ∧ w (v, 1) = 0) →
            opRank A ((1 / 2 : ℂ) • (1 + σ • pauliOp w)) = 2) ∧
        swapOn u v = (1 / 2 : ℂ) • (1 + pauliOp (bothPauli 1 0) + pauliOp (bothPauli 1 1) +
          pauliOp (bothPauli 0 1)) ∧
        (∀ a b a' b' : ZMod 2, (a, b) ≠ (a', b') →
          Matrix.trace ((pauliOp (bothPauli a b : BinVec ↥S))ᴴ * pauliOp (bothPauli a' b')) = 0) ∧
        opRank A (swapOn u v) = 4) ∧
    (∀ s, opRank {0} (bellPairCode.proj s) = 4) ∧
    -- the bounds for a single region
    (∀ {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
      (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D), C.Commuting → C.Indep →
      ∀ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C → ∀ L : Finset V,
      (c.AllPrims (fun p => p.Crosses L → RankAt L 2 p) →
        (∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
        (0 < (edgeBoundary G L).card →
          (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤ c.T2)) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
        ∀ β, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
          2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
            c.crossWith L QOp.IsPauliMeas β)) ∧
    -- the general factor one half is attained
    (chi bellPairCode.space ({0} : Set (Fin 2)) = 2 ∧
      (edgeBoundary (⊤ : SimpleGraph (Fin 2)) {0}).card = 1 ∧
      ∃ c : HwCircuit (⊤ : SimpleGraph (Fin 2)) (Function.Embedding.refl (Fin 2))
          (Fin bellPairCode.r → ZMod 2),
        c.IsExact bellPairCode ∧ c.depth = 1 ∧ c.AllPrims QOp.IsTwoQubit) := by
  refine ⟨?_, opRank_bellProj, ?_, remark_3_6.2⟩
  · intro V _ _ S hS u v huv A h0 h1
    exact ⟨opRank_cnotOn hS huv h0 h1, opRank_czOn hS huv h0 h1,
      fun w σ hσ hu hv => opRank_pauliProj hS huv w hσ hu hv h0 h1, swapOn_eq hS huv,
      swap_terms_orthogonal hS, opRank_swapOn hS huv h0 h1⟩
  · intro V D _ _ _ _ G pos C hC hI c hex L
    refine ⟨fun hr => ?_, (remark_3_6.1 G pos C hC hI c hex L).2.2.1⟩
    exact ⟨(remark_14_rank_two C hC hI c hex L hr).1, (remark_14_rank_two C hC hI c hex L hr).2.1⟩

end C3
