import C3.New.AnnulusCuts

/-!
# Remark 24 for every fixed window

The half-patch witness in `C3.Annulus.converse_fails` is enough to contrast
graph expansion with the cost of a bisection. To also rule out *any* fixed
small-set window, pick a vertical prefix near ηn/2. One column contains at
most 6L+1 qubits, and the original local checks still bound the intrinsic
cost of every vertical prefix after the checks are recombined.

This extension uses the ideal annulus model of checkpoint 17. Its first
lemma adapts the column count of `BlockCode.Layout.middle` in AnnulusCuts.
No Tanner-family existence result enters the proof.
-/

namespace C3.BlockCode

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype W] [Fintype F] {C : BlockCode D B W F} {a b : ℕ}

/-- Some vertical prefix undershoots the requested size by at most one column. -/
theorem Layout.prefix_target (Λ : C.Layout a b) (x : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ Fintype.card D) :
    ∃ l : ℕ, ((Λ.half l).card : ℝ) ≤ x ∧ x ≤ ((Λ.half l).card : ℝ) + b := by
  classical
  have h0 : (Λ.half 0).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q _ h => ?_)
    exact Nat.not_lt_zero _ h
  have hstep : ∀ l, (Λ.half (l + 1)).card ≤ (Λ.half l).card + b := by
    intro l
    have h1 : Λ.half (l + 1) ⊆ Λ.half l ∪ Finset.univ.filter fun q => (Λ.pq q).1 = l := by
      intro q hq
      have h2 : (Λ.pq q).1 < l + 1 := (Finset.mem_filter.mp hq).2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    calc _ ≤ (Finset.range b).card := by
          refine Finset.card_le_card_of_injOn (fun q => (Λ.pq q).2) (fun q _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Λ.pq_lt q).2))
            fun q hq q' hq' h => Λ.pq_inj (Prod.ext ?_ h)
          exact (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq').2.symm
      _ = b := Finset.card_range b
  by_contra hcon
  push Not at hcon
  have key : ∀ l : ℕ, ((Λ.half l).card : ℝ) ≤ x := by
    intro l
    induction l with
    | zero => simpa only [h0, Nat.cast_zero] using hx
    | succ l ih =>
      have hs : ((Λ.half (l + 1)).card : ℝ) ≤ ((Λ.half l).card : ℝ) + b := by
        exact_mod_cast hstep l
      exact hs.trans (hcon l ih).le
  have ha : (Λ.half a).card = Fintype.card D := by
    unfold Layout.half
    rw [Finset.filter_true_of_mem fun q _ => (Λ.pq_lt q).1, Finset.card_univ]
  have hbad := hcon a (key a)
  rw [ha] at hbad
  exact (not_lt_of_ge (hx'.trans (le_add_of_nonneg_right (Nat.cast_nonneg b)))) hbad

end C3.BlockCode

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

/-- A column costs at most 7L. The target quarter window grows quadratically. -/
private theorem large_prefix_bound (η κ : ℝ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, 1 ≤ L → L₀ ≤ L →
      (6 * (L : ℝ) + 1) < η * Fintype.card (AnnQ L) / 4 ∧
      2 * (6 * (L : ℝ) + 1) < κ * (η * Fintype.card (AnnQ L) / 4) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (7 / (4 * η)) (14 / (4 * κ * η)))
  refine ⟨N, fun L hL hNL => ?_⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  have hNr : (N : ℝ) ≤ L := by exact_mod_cast hNL
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (hN.trans_le hNr)
  have h₃ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp h₁) hLp
  have h₄ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp h₂) hLp
  have h₅ : 0 < η * L := mul_pos hη hLp
  have h₆ : 0 < κ * (η * L) := mul_pos hκ h₅
  rw [card_annQ hL]
  push_cast
  constructor
  · linarith only [hLr, h₃, h₅]
  · linarith only [hLr, h₄, h₆]

/-- Arbitrary fixed window and putative positive linear lower bound.
Every sufficiently large recombined patch has a subset in the window
ηn/4 < |U| ≤ ηn/2 whose intrinsic cost is below κ|U|, although every
set up to n/2 has at least |A|/18 outgoing edges. -/
theorem prefix_converse_fails (η κ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 0 < κ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, 1 ≤ L → L₀ ≤ L → ∀ E : SimpleGraph (AnnBlack L), IsC1Expander E →
      (∀ A : Finset (AnnQ L), 0 < A.card → (A.card : ℝ) ≤ (Fintype.card (AnnQ L) : ℝ) / 2 →
        (A.card : ℝ) / 18 ≤ edgeBdryCard (annList L E).tannerGraph A) ∧
      ∃ U : Finset (AnnQ L), η * Fintype.card (AnnQ L) / 4 < (U.card : ℝ) ∧
        (U.card : ℝ) ≤ η * Fintype.card (AnnQ L) / 2 ∧
        (chi (annList L E).space (U : Set (AnnQ L)) : ℝ) < κ * U.card := by
  obtain ⟨L₀, h₀⟩ := large_prefix_bound η κ hη hκ
  refine ⟨L₀, fun L hL hNL E hE => ?_⟩
  obtain ⟨hcol, hcost⟩ := h₀ L hL hNL
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -, hexp, -⟩ := theorem_5_1 L hL E hE
  have hn : (0 : ℝ) ≤ Fintype.card (AnnQ L) := Nat.cast_nonneg _
  have htarget : η * Fintype.card (AnnQ L) / 2 ≤ (Fintype.card (AnnQ L) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hη1 hn]
  obtain ⟨l, hlo, hhi⟩ := (layout L hL).prefix_target _ (by positivity) htarget
  set U := (layout L hL).half l
  have hsize : η * Fintype.card (AnnQ L) / 4 < (U.card : ℝ) := by
    push_cast at hhi
    linarith only [hcol, hhi]
  have hχ : chi (annList L E).space (U : Set (AnnQ L)) ≤ 2 * (6 * L + 1) := by
    rw [hs, (annOrig_facts hL).2.2.2.1]
    exact (layout L hL).chi_line l
  have hχr : (chi (annList L E).space (U : Set (AnnQ L)) : ℝ) ≤ 2 * (6 * (L : ℝ) + 1) := by
    exact_mod_cast hχ
  exact ⟨hexp, U, hsize, hlo, hχr.trans_lt (hcost.trans (mul_lt_mul_of_pos_left hsize hκ))⟩

/-- Definition 34 fails eventually for every fixed pair of valid parameters.
The quantifiers allow the choice of expander to vary with patch size. -/
theorem eventually_not_hasParams (α η : ℝ) (hα : 0 < α) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, 1 ≤ L → L₀ ≤ L → ∀ E : SimpleGraph (AnnBlack L), IsC1Expander E →
      ¬ HasParams (annList L E).space α η := by
  obtain ⟨N, hN⟩ := prefix_converse_fails η α hη hη1 hα
  refine ⟨N, fun L hL hNL E hE hp => ?_⟩
  obtain ⟨U, hlo, hhi, hχ⟩ := (hN L hL hNL E hE).2
  have hnonneg : (0 : ℝ) ≤ η * Fintype.card (AnnQ L) := by positivity
  exact (not_le_of_gt hχ) (hp.2.2.2 U (by linarith only [hlo, hnonneg]) hhi)

/-- A single family works for every fixed positive fraction and slope.
The graph expansion and incidence bounds are independent of both choices. -/
theorem expanding_family_without_window :
    ∃ E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1)),
      (∀ L : ℕ, IsC1Expander (E L) ∧ (annList (L + 1) (E L)).WeightLE 132 ∧
        (annList (L + 1) (E L)).IncidenceLE 36 ∧
        ∀ A : Finset (AnnQ (L + 1)), 0 < A.card →
          (A.card : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / 2 →
          (A.card : ℝ) / 18 ≤ edgeBdryCard (annList (L + 1) (E L)).tannerGraph A) ∧
      ∀ η κ : ℝ, 0 < η → η ≤ 1 → 0 < κ → ∃ N : ℕ, ∀ L : ℕ, N ≤ L →
        ∃ U : Finset (AnnQ (L + 1)), η * Fintype.card (AnnQ (L + 1)) / 4 < (U.card : ℝ) ∧
          (U.card : ℝ) ≤ η * Fintype.card (AnnQ (L + 1)) / 2 ∧
          (chi (annList (L + 1) (E L)).space (U : Set (AnnQ (L + 1))) : ℝ) < κ * U.card := by
  obtain ⟨E, hE⟩ := annulus_family
  refine ⟨E, ?_, ?_⟩
  · intro L
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hw, hi, hexp, -⟩ :=
      theorem_5_1 (L + 1) (Nat.succ_pos L) (E L) (hE L)
    exact ⟨hE L, hw, hi, hexp⟩
  · intro η κ hη hη1 hκ
    obtain ⟨N, hN⟩ := prefix_converse_fails η κ hη hη1 hκ
    exact ⟨N, fun L hL =>
      (hN (L + 1) (Nat.succ_pos L) (Nat.le.step hL) (E L) (hE L)).2⟩

end C3.Annulus
