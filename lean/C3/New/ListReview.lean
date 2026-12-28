import C3.New.SignedLists
import C3.New.Postprocess
import C3.New.RankBounds
import C3.New.FrameTransfer

/-!
# The weighted cut bound for redundant signed check lists

The manuscript fixes independent syndrome generators. These corollaries also
allow an exact circuit to report a longer commuting list with relations.
Only the classical report changes when passing to an independent list.
The sites, operations, branch weights and layer counts stay fixed.
-/

open IntrinsicCutCost

namespace C3

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Lemma S1 for a commuting list. The sharper inequality allows the
Kraus representation to be chosen separately for each region. -/
theorem lemma_S1_list (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting)
    {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    c.T2 ≤ c.depth ∧
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (2 * ∑ v, y v) ≤ c.T2 ∧
    ((∀ i, c.AllPrims fun p => p.Crosses (W i) → RankAt (W i) 2 p) →
      (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2) := by
  obtain ⟨B, φ, hB, hI, hS, hex'⟩ := independent_recast C hC c hex
  have h := lemma_S1 G pos B hB hI W w y hw hy hfeas hpos (recast φ c) hex'
  obtain ⟨hD, hT, _⟩ := recast_counts φ c
  rw [hS, hD, hT] at h
  exact ⟨h.1, h.2.1, fun hr => h.2.2 fun i => (recast_ops φ c).1 _ (hr i)⟩

/-- The sharper bound for any commuting list when all two-site operations
admit Kraus families of operator Schmidt rank at most two. -/
theorem lemma_S1_rank_two_list (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting)
    {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) :
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2 := by
  obtain ⟨B, φ, hB, hI, hS, hex'⟩ := independent_recast C hC c hex
  have h := lemma_S1_rank_two G pos B hB hI W w y hw hy hfeas hpos (recast φ c) hex'
    ((recast_ops φ c).1 _ hr)
  rwa [hS, (recast_counts φ c).2.1] at h

/-- The same weighted bound holds when the circuit records a Pauli frame.
Removing it adds only one-site operations, so the two-site count stays fixed. -/
theorem framed_S1_list {G : SimpleGraph V} {pos : D ↪ V} (C : PauliList D) (hC : C.Commuting)
    {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (h : FrameTests C c) :
    c.T2 ≤ c.depth ∧
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (2 * ∑ v, y v) ≤ c.T2 ∧
    ((∀ i, c.AllPrims fun p => p.Crosses (W i) → RankAt (W i) 2 p) →
      (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2) := by
  have hex := (corrected_exact_iff C c).mpr ((frame_tests_iff C hC c).mp h)
  have h1 := lemma_S1_list G pos C hC W w y hw hy hfeas hpos (corrected c) hex
  rw [corrected_T2] at h1
  exact ⟨two_le_depth c, h1.2.1, fun hr => h1.2.2 fun i =>
    corrected_allPrims (fun p hp hc => absurd hc (one_not_crosses hp (W i))) c (hr i)⟩

end C3
