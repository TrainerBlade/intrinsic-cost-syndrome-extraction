import C3.New.PatchCuts

/-!
# Numbers stated in two captions

* `boundary_edges`: on every rotated surface-code patch with at least three rows and two columns, each of the two regions of the proof
  for operator Schmidt rank at most two has exactly `2 w - 1` boundary edges, as many as its intrinsic cost.
* `boundaries_disjoint`: the two boundaries have no edge in common, and `boundary_second_row`: every boundary edge ends at a data qubit
  of the second row.
* `patch3_boundaries`: the numbers of the introductory figure (five and five edges, ten operations at the three data qubits 3, 4 and 5).
* `table_ratios`: the ratios quoted in the caption of the table with three circuits for four codes.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Boundaries

variable {h w : ℕ} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- The pairs of a data qubit of the second row and a check that are joined by a boundary edge of the region with parity `b`. -/
noncomputable def boundaryPairs (h w b : ℕ) : Finset ((Fin h × Fin w) × Fin (Fintype.card (Cell h w))) := by
  classical
  exact Finset.univ.filter fun p => patchRow h w p.2 p.1 ≠ 0 ∧ (p.1.1 : ℕ) = 1 ∧
    (((p.1.2 : ℕ) % 2 = b) ↔ ((patchCell h w p.2).1.1 : ℕ) = 2)

lemma mem_boundaryPairs {b : ℕ} (p : (Fin h × Fin w) × Fin (Fintype.card (Cell h w))) :
    p ∈ boundaryPairs h w b ↔ patchRow h w p.2 p.1 ≠ 0 ∧ (p.1.1 : ℕ) = 1 ∧
      (((p.1.2 : ℕ) % 2 = b) ↔ ((patchCell h w p.2).1.1 : ℕ) = 2) := by
  classical
  unfold boundaryPairs
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

lemma boundary_adj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : Finset V} {u v : V}
    (h1 : s(u, v) ∈ edgeBoundary G L) : G.Adj u v := by
  classical
  unfold edgeBoundary at h1
  exact (Finset.mem_filter.mp h1).2.1

/-- The boundary edges of a region are the edges of these pairs. -/
theorem boundary_pairs (hh : 0 < h) (b : ℕ) (e : Sym2 ((Fin h × Fin w) ⊕ Fin (patch h w σ).r)) :
    e ∈ edgeBoundary (tanner (patch h w σ)) (rowsRegion σ b) ↔ ∃ p ∈ boundaryPairs h w b, s(Sum.inl p.1, Sum.inr p.2) = e := by
  classical
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (tanner (patch h w σ)).Adj u v := boundary_adj he
      rcases u with d | a <;> rcases v with d' | a'
      · exact hadj.elim
      · have h0 := (patch_adj σ).mp hadj
        exact ⟨(d, a'), (mem_boundaryPairs _).mpr ⟨h0, (boundary_region σ hh d a' h0).mp he⟩, rfl⟩
      · have h0 := (patch_adj σ).mp hadj.symm
        rw [Sym2.eq_swap] at he
        exact ⟨(d', a), (mem_boundaryPairs _).mpr ⟨h0, (boundary_region σ hh d' a h0).mp he⟩, Sym2.eq_swap⟩
      · exact hadj.elim
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_boundaryPairs p).mp hp
    exact (boundary_region σ hh p.1 p.2 h1).mpr h2

include σ in
/-- A check that acts on both sides has exactly one boundary edge. -/
lemma card_boundaryPairs (hh : 3 ≤ h) (hw : 2 ≤ w) {b : ℕ} (hb : b < 2) : (boundaryPairs h w b).card = 2 * w - 1 := by
  classical
  rw [← card_bothSides (by omega : 0 < w) b]
  refine Finset.card_bij (fun p _ => (((patchCell h w p.2).1.1 : ℕ), ((patchCell h w p.2).1.2 : ℕ))) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_boundaryPairs p).mp hp
    have h4 := patchRow_ne_zero.mp h1
    refine (both_iff σ hh hw hb p.2).mp ⟨(acts_iff σ _ _).mpr ?_, (acts_iff σ _ _).mpr ?_⟩
    · by_cases h5 : (p.1.2 : ℕ) % 2 = b
      · exact ⟨p.1, Or.inr ⟨h2, h5⟩, h1⟩
      · have h6 : ((patchCell h w p.2).1.1 : ℕ) ≠ 2 := fun h => h5 (h3.mpr h)
        refine ⟨(⟨0, by omega⟩, p.1.2), Or.inl rfl, patchRow_ne_zero.mpr ⟨?_, h4.2⟩⟩
        change 0 = _ ∨ 0 + 1 = _
        omega
    · by_cases h5 : (p.1.2 : ℕ) % 2 = b
      · have h6 := h3.mp h5
        refine ⟨(⟨2, by omega⟩, p.1.2), ?_, patchRow_ne_zero.mpr ⟨Or.inl h6.symm, h4.2⟩⟩
        change ¬ (2 = 0 ∨ (2 = 1 ∧ _))
        omega
      · refine ⟨p.1, ?_, h1⟩
        change ¬ ((p.1.1 : ℕ) = 0 ∨ ((p.1.1 : ℕ) = 1 ∧ (p.1.2 : ℕ) % 2 = b))
        omega
  · intro p hp p' hp' e
    obtain ⟨h1, h2, h3⟩ := (mem_boundaryPairs p).mp hp
    obtain ⟨h1', h2', h3'⟩ := (mem_boundaryPairs p').mp hp'
    rw [Prod.mk.injEq] at e
    have e2 : p.2 = p'.2 := (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))
    have h4 := patchRow_ne_zero.mp h1
    have h4' := patchRow_ne_zero.mp h1'
    refine Prod.ext (Prod.ext (Fin.ext (h2.trans h2'.symm)) (Fin.ext ?_)) e2
    omega
  · rintro ⟨i, j⟩ hij
    -- the check of this square
    have hk : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j := by
      unfold bothSides at hij
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo, Finset.mem_singleton] at hij
      unfold Kept
      rcases hij with hij | hij
      · dsimp only at hij
        omega
      · split_ifs at hij with h1 h2 <;> rw [Prod.mk.injEq] at hij <;> omega
    let a : Fin (Fintype.card (Cell h w)) := (patchCell h w).symm ⟨(⟨i, hk.1⟩, ⟨j, hk.2.1⟩), hk.2.2⟩
    have ha : (((patchCell h w a).1.1 : ℕ), ((patchCell h w a).1.2 : ℕ)) = (i, j) := by
      change (((patchCell h w ((patchCell h w).symm _)).1.1 : ℕ), ((patchCell h w ((patchCell h w).symm _)).1.2 : ℕ)) = (i, j)
      rw [Equiv.apply_symm_apply]
    have ha1 : ((patchCell h w a).1.1 : ℕ) = i := congrArg Prod.fst ha
    have ha2 : ((patchCell h w a).1.2 : ℕ) = j := congrArg Prod.snd ha
    -- its data qubit in the second row with the right parity
    have hc : (i = 1 ∨ i = 2) ∧ ∃ c < w, (c = j ∨ c + 1 = j) ∧ (c % 2 = b ↔ i = 2) := by
      unfold bothSides at hij
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo, Finset.mem_singleton] at hij
      rcases hij with hij | hij
      · dsimp only at hij
        refine ⟨hij.1, ?_⟩
        by_cases h1 : j % 2 = b ↔ i = 2
        · exact ⟨j, hij.2.2, Or.inl rfl, h1⟩
        · refine ⟨j - 1, by omega, Or.inr (by omega), ?_⟩
          rcases hij.1 with rfl | rfl <;> omega
      · split_ifs at hij with h1 h2 <;> rw [Prod.mk.injEq] at hij
        · exact ⟨by omega, 0, by omega, by omega, by omega⟩
        · exact ⟨by omega, w - 1, by omega, by omega, by omega⟩
        · exact ⟨by omega, w - 1, by omega, by omega, by omega⟩
    obtain ⟨hi, c, hcw, hcj, hcb⟩ := hc
    refine ⟨((⟨1, by omega⟩, ⟨c, hcw⟩), a), (mem_boundaryPairs _).mpr ⟨patchRow_ne_zero.mpr ⟨?_, ?_⟩, rfl, ?_⟩, ha⟩
    · change 1 = ((patchCell h w a).1.1 : ℕ) ∨ 1 + 1 = ((patchCell h w a).1.1 : ℕ)
      rw [ha1]
      omega
    · change c = ((patchCell h w a).1.2 : ℕ) ∨ c + 1 = ((patchCell h w a).1.2 : ℕ)
      rw [ha2]
      exact hcj
    · change c % 2 = b ↔ ((patchCell h w a).1.1 : ℕ) = 2
      rw [ha1]
      exact hcb

/-- **Each of the two regions has exactly `2 w - 1` boundary edges**, which equals its intrinsic cost (`chi_rows`). -/
theorem boundary_edges (hh : 3 ≤ h) (hw : 2 ≤ w) {b : ℕ} (hb : b < 2) :
    (edgeBoundary (tanner (patch h w σ)) (rowsRegion σ b)).card = 2 * w - 1 := by
  classical
  rw [← card_boundaryPairs σ hh hw hb]
  have h1 : edgeBoundary (tanner (patch h w σ)) (rowsRegion σ b) =
      (boundaryPairs h w b).image fun p => (s(Sum.inl p.1, Sum.inr p.2) : Sym2 ((Fin h × Fin w) ⊕ Fin (patch h w σ).r)) := by
    ext e
    exact (boundary_pairs σ (by omega) b e).trans Finset.mem_image.symm
  rw [h1]
  refine Finset.card_image_of_injective _ fun p p' e => ?_
  rcases Sym2.eq_iff.mp e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Prod.ext (Sum.inl_injective e1) (Sum.inr_injective e2)
  · exact absurd e1 Sum.inl_ne_inr

/-- **The two boundaries have no edge in common.** -/
theorem boundaries_disjoint (hh : 0 < h) :
    Disjoint (edgeBoundary (tanner (patch h w σ)) (rowsRegion σ 0)) (edgeBoundary (tanner (patch h w σ)) (rowsRegion σ 1)) := by
  classical
  rw [Finset.disjoint_left]
  intro e h1 h2
  obtain ⟨p, hp, rfl⟩ := (boundary_pairs σ hh 0 e).mp h1
  obtain ⟨h3, h4, h5⟩ := (mem_boundaryPairs p).mp hp
  have h6 := ((boundary_region σ hh p.1 p.2 h3).mp h2).2
  omega

/-- **Every boundary edge of either region ends at a data qubit of the second row.** -/
theorem boundary_second_row (hh : 0 < h) (b : ℕ) (e : Sym2 ((Fin h × Fin w) ⊕ Fin (patch h w σ).r))
    (he : e ∈ edgeBoundary (tanner (patch h w σ)) (rowsRegion σ b)) : ∃ (d : Fin h × Fin w) (a : Fin (patch h w σ).r),
      e = s(Sum.inl d, Sum.inr a) ∧ (d.1 : ℕ) = 1 := by
  obtain ⟨p, hp, rfl⟩ := (boundary_pairs σ hh b e).mp he
  exact ⟨p.1, p.2, rfl, ((mem_boundaryPairs p).mp hp).2.1⟩

end Boundaries

/-- **The numbers of the introductory figure.**  On the patch with nine data qubits, numbered along the rows, the first region (`b = 0`)
contains the data qubits `0, 1, 2, 3, 5` and the second (`b = 1`) the data qubits `0, 1, 2, 4`.  Each has five boundary edges and
intrinsic cost five.  The boundaries are disjoint, and each of the ten edges ends at one of the data qubits `3, 4, 5`. -/
theorem patch3_boundaries (σ : Fin (Fintype.card (Cell 3 3)) → ZMod 2) :
    (∀ b < 2, (edgeBoundary (tanner (patch 3 3 σ)) (rowsRegion σ b)).card = 5 ∧
      chi (patch 3 3 σ).space (dataIn (tannerPos (patch 3 3 σ)) (rowsRegion σ b) : Set (Fin 3 × Fin 3)) = 5) ∧
    Disjoint (edgeBoundary (tanner (patch 3 3 σ)) (rowsRegion σ 0)) (edgeBoundary (tanner (patch 3 3 σ)) (rowsRegion σ 1)) ∧
    (∀ b, ∀ e ∈ edgeBoundary (tanner (patch 3 3 σ)) (rowsRegion σ b), ∃ (d : Fin 3 × Fin 3) (a : Fin (patch 3 3 σ).r),
      e = s(Sum.inl d, Sum.inr a) ∧ 3 * (d.1 : ℕ) + d.2 ∈ ({3, 4, 5} : Finset ℕ)) ∧
    (∀ d : Fin 3 × Fin 3, (Sum.inl d : (Fin 3 × Fin 3) ⊕ Fin (patch 3 3 σ).r) ∈ rowsRegion σ 0 ↔
      3 * (d.1 : ℕ) + d.2 ∈ ({0, 1, 2, 3, 5} : Finset ℕ)) ∧
    ∀ d : Fin 3 × Fin 3, (Sum.inl d : (Fin 3 × Fin 3) ⊕ Fin (patch 3 3 σ).r) ∈ rowsRegion σ 1 ↔
      3 * (d.1 : ℕ) + d.2 ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  refine ⟨fun b hb => ⟨boundary_edges σ (le_refl 3) (by norm_num) hb, ?_⟩, boundaries_disjoint σ (by norm_num), fun b e he => ?_,
    fun d => (data_mem_region σ).trans ?_, fun d => (data_mem_region σ).trans ?_⟩
  · rw [data_region]
    exact chi_rows σ (le_refl 3) (by norm_num) hb
  · obtain ⟨d, a, h1, h2⟩ := boundary_second_row σ (by norm_num) b e he
    refine ⟨d, a, h1, ?_⟩
    have := d.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have := d.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have := d.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- **The ratios in the caption of the table with three circuits for four codes.**  The entries are the numbers of Bell pairs for
teleported gates, for the given checks, and the minimum.  The given checks need at most twice the minimum and teleported gates at most
six times the minimum, and the last code attains both ratios. -/
theorem table_ratios : (∀ r ∈ ([(22, 11, 11), (144, 72, 60), (288, 144, 132), (360, 120, 60)] : List (ℕ × ℕ × ℕ)),
    r.2.1 ≤ 2 * r.2.2 ∧ r.1 ≤ 6 * r.2.2) ∧ 120 = 2 * 60 ∧ 360 = 6 * 60 := by
  decide

end C3
