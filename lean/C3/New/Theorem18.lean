import C3.New.AttachedGrid

/-!
# Theorem 18: square grids with attached qubits

`triangle_six` and `triangle_seven` contain the counting argument.  It uses the two triangular
regions, the `ℓ` single data qubits on the diagonal and, for `ℓ = 6`, the two regions with one
diagonal site moved.  It is stated for any coefficients of the layers, so it applies to all layers,
to the layers that remain after Lemma 17, and to the weights for arbitrary operations.
-/

namespace C3

open IntrinsicCutCost Matrix

/-! ### Boundary edges and the diagonal -/

/-- The two triangles and the single data qubits. -/
def cuts (ℓ : ℕ) : Fin 2 ⊕ Fin ℓ → GridSite (ℓ + 3) → GridSite (ℓ + 3) → Bool :=
  Sum.elim (fun i => cutE (tri (ℓ + 3) (ℓ - 2 + i.1))) (fun j => cutE (leaf ℓ j))

lemma cuts_symm (ℓ : ℕ) (i : Fin 2 ⊕ Fin ℓ) (u v : GridSite (ℓ + 3)) :
    cuts ℓ i u v = cuts ℓ i v u := by
  rcases i with i | i
  · exact cutE_symm _ u v
  · exact cutE_symm _ u v

/-- Every boundary edge of these regions ends at exactly one routing qubit of the diagonal. -/
lemma cuts_six : ∀ u v, (attachedGrid 9).Adj u v →
    ∑ i, (cuts 6 i u v).toNat = ∑ j, (atE (dgR 6 j) u v).toNat := by
  refine attached_edges (fun u v h => ?_) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [cuts_symm _ _ v u, atE_symm _ v u]
  exact h

lemma cuts_seven : ∀ u v, (attachedGrid 10).Adj u v →
    ∑ i, (cuts 7 i u v).toNat = ∑ j, (atE (dgR 7 j) u v).toNat := by
  refine attached_edges (fun u v h => ?_) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [cuts_symm _ _ v u, atE_symm _ v u]
  exact h

/-- Moving the diagonal site `(0, 5)` with its data qubit into the smaller triangle. -/
lemma plus_six : ∀ u v, (attachedGrid 9).Adj u v →
    ∑ i : Fin 4, ((![cutE triPlus, inner, inner, cutE (leaf 6 0)] : Fin 4 → _) i u v).toNat =
      ∑ i : Fin 2, ((![cutE (tri 9 4), atE (dgR 6 0)] : Fin 2 → _) i u v).toNat := by
  refine attached_edges (fun u v h => ?_) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h ⊢
  rw [cutE_symm _ v u, inner_symm v u, cutE_symm _ v u, cutE_symm _ v u, atE_symm _ v u]
  exact h

/-- What the smaller triangle gains or loses by this move, the larger one loses or gains by the
opposite move. -/
lemma move_six : ∀ u v, (attachedGrid 9).Adj u v →
    ∑ i : Fin 2, ((![cutE triPlus, cutE triMinus] : Fin 2 → _) i u v).toNat =
      ∑ i : Fin 2, ((![cutE (tri 9 4), cutE (tri 9 5)] : Fin 2 → _) i u v).toNat := by
  refine attached_edges (fun u v h => ?_) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  rw [cutE_symm _ v u, cutE_symm _ v u, cutE_symm _ v u, cutE_symm _ v u]
  exact h

/-! ### The counting argument -/

section Counting

variable {R : Type}

/-- The boundary counts of the triangles and of the single data qubits add up to the operations at
the diagonal. -/
lemma cuts_total (ℓ : ℕ) (h : ∀ u v, (attachedGrid (ℓ + 3)).Adj u v →
      ∑ i, (cuts ℓ i u v).toNat = ∑ j, (atE (dgR ℓ j) u v).toNat)
    (l : List (GLayer (GridSite (ℓ + 3)) (HwLocal (attachedGrid (ℓ + 3))))) (cs : List ℕ) :
    wsum (tot (cutE (tri (ℓ + 3) (ℓ - 2)))) l cs + wsum (tot (cutE (tri (ℓ + 3) (ℓ - 2 + 1)))) l cs +
      ∑ j, wsum (tot (cutE (leaf ℓ j))) l cs = ∑ j, wsum (tot (atE (dgR ℓ j))) l cs := by
  have e := wsum_edges_eq Finset.univ Finset.univ (cuts ℓ) (fun j => atE (dgR ℓ j))
    (cuts_symm ℓ) (fun j => atE_symm _) h l cs
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at e
  exact e

/-- **Side six.**  If the boundary counts with coefficients `cs` bound the cut costs of all regions,
the layers have capacity at least eleven.  With capacity ten all inequalities are equalities, and
moving the site `(0, 5)` between the triangles contradicts parity. -/
theorem triangle_six (C : PauliList (HD 6)) (hS : C.space = (hgp 6).space)
    (l : List (GLayer (GridSite 9) (HwLocal (attachedGrid 9)))) (cs : List ℕ)
    (h : ∀ L, chi C.space (dataIn (hgpPos 6) L : Set (HD 6)) ≤ wsum (crossIn L) l cs) :
    11 ≤ wsum twoIn l cs := by
  have cut : ∀ P, chi (hgp 6).space (dataIn (hgpPos 6) (reg P) : Set (HD 6)) ≤
      wsum (tot (cutE P)) l cs := fun P => by
    rw [← wsum_congr (crossIn_reg P), ← hS]
    exact h _
  have hA := cut (tri 9 4)
  have hB := cut (tri 9 5)
  have hP := cut triPlus
  have hM := cut triMinus
  rw [chi_A45] at hA
  rw [chi_B45] at hB
  rw [chi_plus45] at hP
  rw [chi_minus45] at hM
  have hL : ∀ j, 2 ≤ wsum (tot (cutE (leaf 6 j))) l cs := fun j => leaf45 j ▸ cut (leaf 6 j)
  have hO : ∀ j, wsum (tot (atE (dgR 6 j))) l cs ≤ wsum twoIn l cs := fun j =>
    wsum_mono (at_site_le (dgR 6 j)) l cs
  have e1 : wsum (tot (cutE (tri 9 4))) l cs + wsum (tot (cutE (tri 9 5))) l cs +
      ∑ j, wsum (tot (cutE (leaf 6 j))) l cs = ∑ j, wsum (tot (atE (dgR 6 j))) l cs :=
    cuts_total 6 cuts_six l cs
  have e2 := wsum_edges_eq Finset.univ Finset.univ
    (![cutE triPlus, inner, inner, cutE (leaf 6 0)] : Fin 4 → _)
    (![cutE (tri 9 4), atE (dgR 6 0)] : Fin 2 → _)
    (fun i u v => by fin_cases i <;> simp [cutE_symm _ u v, inner_symm u v])
    (fun i u v => by fin_cases i <;> simp [cutE_symm _ u v, atE_symm _ u v]) plus_six l cs
  have e3 := wsum_edges_eq Finset.univ Finset.univ (![cutE triPlus, cutE triMinus] : Fin 2 → _)
    (![cutE (tri 9 4), cutE (tri 9 5)] : Fin 2 → _)
    (fun i u v => by fin_cases i <;> simp [cutE_symm _ u v])
    (fun i u v => by fin_cases i <;> simp [cutE_symm _ u v]) move_six l cs
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e2 e3
  simp only [Fin.sum_univ_six] at e1
  have l0 := hL 0
  have l1 := hL 1
  have l2 := hL 2
  have l3 := hL 3
  have l4 := hL 4
  have l5 := hL 5
  have o0 := hO 0
  have o1 := hO 1
  have o2 := hO 2
  have o3 := hO 3
  have o4 := hO 4
  have o5 := hO 5
  omega

/-- **Side seven.**  The total `74` exceeds `7 · 10`. -/
theorem triangle_seven (C : PauliList (HD 7)) (hS : C.space = (hgp 7).space)
    (l : List (GLayer (GridSite 10) (HwLocal (attachedGrid 10)))) (cs : List ℕ)
    (h : ∀ L, chi C.space (dataIn (hgpPos 7) L : Set (HD 7)) ≤ wsum (crossIn L) l cs) :
    11 ≤ wsum twoIn l cs := by
  have cut : ∀ P, chi (hgp 7).space (dataIn (hgpPos 7) (reg P) : Set (HD 7)) ≤
      wsum (tot (cutE P)) l cs := fun P => by
    rw [← wsum_congr (crossIn_reg P), ← hS]
    exact h _
  have hA := cut (tri 10 5)
  have hB := cut (tri 10 6)
  rw [chi_A58] at hA
  rw [chi_B58] at hB
  have hL : ∑ j : Fin 7, 2 ≤ ∑ j, wsum (tot (cutE (leaf 7 j))) l cs :=
    Finset.sum_le_sum fun j _ => leaf58 j ▸ cut (leaf 7 j)
  have hO : ∑ j, wsum (tot (atE (dgR 7 j))) l cs ≤ ∑ j : Fin 7, wsum twoIn l cs :=
    Finset.sum_le_sum fun j _ => wsum_mono (at_site_le (dgR 7 j)) l cs
  have e1 : wsum (tot (cutE (tri 10 5))) l cs + wsum (tot (cutE (tri 10 6))) l cs +
      ∑ j, wsum (tot (cutE (leaf 7 j))) l cs = ∑ j, wsum (tot (atE (dgR 7 j))) l cs :=
    cuts_total 7 cuts_seven l cs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hL hO
  omega

end Counting

/-! ### The theorem -/

/-- **Theorem 18.**  Let `ℓ = 6` (the `[[45,9,3]]` code) or `ℓ = 7` (the `[[58,16,3]]` code), and let
`C` be any signed commuting independent list of generators of the stabilizer group.  Consider an
exact circuit on the grid with attached qubits and the placement `hgpPos ℓ`.
(i) If every two-qubit Kraus operator has operator Schmidt rank at most two, then `T₂ ≥ 11`.
(ii) If every two-qubit operation is a CNOT gate, a CZ gate or a projective measurement of one
two-qubit Pauli operator, then `D ≥ 13` when ancilla preparation is counted, and `D ≥ 12` when the
ancilla qubits are supplied in product states at no cost.
(iii) For arbitrary two-qubit operations `T₂ ≥ 7`, and `D ≥ 8` when ancilla preparation is
counted. -/
theorem theorem_18 (ℓ : ℕ) (hℓ : ℓ = 6 ∨ ℓ = 7) (C : PauliList (HD ℓ)) (hC : C.Commuting)
    (hI : C.Indep) (hS : C.space = (hgp ℓ).space)
    (c : HwCircuit (attachedGrid (ℓ + 3)) (hgpPos ℓ) (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ((c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → 11 ≤ c.T2) ∧
    ((c.AllPrims fun p => p.IsTwoQubit → p.IsRankTwo) →
      (IntrinsicCost.CountsPreparation c → 13 ≤ c.depth) ∧ 12 ≤ c.depth) ∧
    (7 ≤ c.T2 ∧ (IntrinsicCost.CountsPreparation c → 8 ≤ c.depth)) := by
  have hG := attached_ancilla ℓ
  have key : ∀ (l : List (GLayer (GridSite (ℓ + 3)) (HwLocal (attachedGrid (ℓ + 3)))))
      (cs : List ℕ), (∀ L, chi C.space (dataIn (hgpPos ℓ) L : Set (HD ℓ)) ≤
        wsum (crossIn L) l cs) → 11 ≤ wsum twoIn l cs := by
    rcases hℓ with rfl | rfl
    · exact triangle_six C hS
    · exact triangle_seven C hS
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  have hT := branch_two_le_T2 c β hβ
  have hD := CheckP10.t35_layers_le_depth c β hβ
  rw [layersWith_eq] at hT
  refine ⟨fun hr => ?_, fun hr => ?_, ?_⟩
  · exact (key _ _ (chi_le_all C hC hI c hex hr β hβ)).trans hT
  · have h1 := key _ _ (chi_le_kept hG C hC hI c hex hr β hβ)
    refine ⟨fun hp => ?_, ?_⟩
    · have h2 := kept_le_prepared hG c.tree β.2.1 hp
      omega
    · have h2 := kept_le c.tree β.2.1
      omega
  · have h1 := key _ _ (chi_le_gen hG C hC hI c hex β hβ)
    rw [wsum_cGen] at h1
    refine ⟨by omega, fun hp => ?_⟩
    have h2 := two_lt_layers hG c.tree β.2.1 hp
    rw [layersWith_eq] at h2
    omega

end C3
