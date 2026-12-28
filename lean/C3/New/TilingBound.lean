import C3.New.SeparatedSets

/-!
# Partition of the data qubits into correctable sets

The data qubits have distinct integer coordinates `(row q, col q)`, and the commutant splits over sets of qubits whose coordinates differ
by more than `2 t` in some direction.  Then

* `square_corr`: the data qubits in every square of side at most `L = ⌊(d - 1) / (8 t)⌋` form a correctable set;
* `region_a`, `region_b`: for `L ≥ 6 t` and each shift, both regions `A` and `B` of the tiling are correctable;
* `tiling_bound`: `t > 0`, `d² ≤ 96 t² n` and `k d² ≤ 96² t⁴ n`.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Conventions C3.Symplectic

/-! ### Residues -/

section Residues

/-- Residues in the band of width `t` on either side of a line. -/
def Near (L t m : ℤ) : Prop := m < t ∨ L - t ≤ m

instance (L t m : ℤ) : Decidable (Near L t m) := inferInstanceAs (Decidable (_ ∨ _))

lemma split_div (L u : ℤ) : L * (u / L) + u % L = u := Int.mul_ediv_add_emod u L

lemma mul_step {L : ℤ} (hL : 0 < L) {i j : ℤ} (h : i < j) : L * i + L ≤ L * j := by
  have h1 : L * (i + 1) ≤ L * j := mul_le_mul_of_nonneg_left (by omega) hL.le
  linarith

/-- Two numbers away from the lines in different tiles. -/
lemma gap_tiles {L t : ℤ} (hL : 0 < L) (u u' : ℤ) (h : ¬ Near L t (u % L)) (h' : ¬ Near L t (u' % L)) (hne : u / L ≠ u' / L) : 2 * t < |u - u'| := by
  unfold Near at h h'
  have h1 := split_div L u
  have h2 := split_div L u'
  rcases lt_or_gt_of_ne hne with h3 | h3
  · have h4 := mul_step hL h3
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by omega) (le_abs_self _)
  · have h4 := mul_step hL h3
    exact lt_of_lt_of_le (by omega) (le_abs_self _)

/-- Near a line, the residue after the shift by `t` is less than `2 t`. -/
lemma near_shift {L t : ℤ} (hL : 0 < L) (_ht : 0 ≤ t) (htL : 2 * t ≤ L) (u : ℤ) (h : Near L t (u % L)) : (u + t) % L < 2 * t := by
  have h1 := split_div L u
  have h2 := Int.emod_nonneg u hL.ne'
  have h3 := Int.emod_lt_of_pos u hL
  rcases h with h | h
  · have h4 : (u + t) % L = u % L + t := by
      have h5 : u + t = (u % L + t) + L * (u / L) := by linarith
      rw [h5, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have h4 : (u + t) % L = u % L + t - L := by
      have h5 : u + t = (u % L + t - L) + L * (u / L + 1) := by linarith
      rw [h5, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- Two numbers near different lines. -/
lemma gap_lines {L t : ℤ} (hL : 0 < L) (ht : 0 < t) (htL : 6 * t ≤ L) (u u' : ℤ) (h : Near L t (u % L)) (h' : Near L t (u' % L))
    (hne : (u + t) / L ≠ (u' + t) / L) : 2 * t < |u - u'| := by
  have h1 := split_div L (u + t)
  have h2 := split_div L (u' + t)
  have h3 := near_shift hL ht.le (by omega) u h
  have h4 := near_shift hL ht.le (by omega) u' h'
  have h5 := Int.emod_nonneg (u + t) hL.ne'
  have h6 := Int.emod_nonneg (u' + t) hL.ne'
  rcases lt_or_gt_of_ne hne with h7 | h7
  · have h8 := mul_step hL h7
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by omega) (le_abs_self _)
  · have h8 := mul_step hL h7
    exact lt_of_lt_of_le (by omega) (le_abs_self _)

/-- A number near a line and a number at distance at least `3 t` from all lines. -/
lemma gap_cross {L t : ℤ} (hL : 0 < L) (ht : 0 < t) (htL : 6 * t ≤ L) (u u' : ℤ) (h : Near L t (u % L)) (h' : ¬ Near L (3 * t) (u' % L)) :
    2 * t < |u - u'| := by
  have h1 := split_div L (u + t)
  have h2 := split_div L u'
  have h3 := near_shift hL ht.le (by omega) u h
  have h5 := Int.emod_nonneg (u + t) hL.ne'
  unfold Near at h'
  rcases lt_or_ge (u' / L) ((u + t) / L) with h7 | h7
  · have h8 := mul_step hL h7
    exact lt_of_lt_of_le (by omega) (le_abs_self _)
  · have h8 : L * ((u + t) / L) ≤ L * (u' / L) := mul_le_mul_of_nonneg_left h7 hL.le
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by omega) (le_abs_self _)

lemma near_mono {L t s m : ℤ} (h : t ≤ s) (hn : Near L t m) : Near L s m := by
  unfold Near at *
  omega

/-- Shifting permutes the residues. -/
lemma card_shift (L : ℕ) (hL : 0 < L) (m : ℤ) (P : ℤ → Prop) [DecidablePred P] :
    ((range L).filter fun a : ℕ => P ((m + a) % L)).card = ((range L).filter fun r : ℕ => P r).card := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hn : ∀ x : ℤ, 0 ≤ x % (L : ℤ) := fun x => Int.emod_nonneg x hL'.ne'
  have hl : ∀ x : ℤ, x % (L : ℤ) < L := fun x => Int.emod_lt_of_pos x hL'
  refine Finset.card_nbij' (fun a => ((m + a) % L).toNat) (fun r => (((r : ℤ) - m) % L).toNat) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha ⊢
    refine ⟨by have := hl (m + a); have := hn (m + a); omega, ?_⟩
    rw [Int.toNat_of_nonneg (hn _)]
    exact ha.2
  · intro r hr
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hr ⊢
    refine ⟨by have := hl ((r : ℤ) - m); have := hn ((r : ℤ) - m); omega, ?_⟩
    rw [Int.toNat_of_nonneg (hn _)]
    have h1 : (m + ((r : ℤ) - m) % L) % L = r := by
      rw [Int.add_emod_emod, add_sub_cancel]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]
    exact hr.2
  · intro a ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ha
    change ((((((m + a) % L).toNat : ℕ) : ℤ) - m) % L).toNat = a
    rw [Int.toNat_of_nonneg (hn _), Int.emod_sub_emod, add_sub_cancel_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  · intro r hr
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hr
    change (((m + (((((r : ℤ) - m) % L).toNat : ℕ) : ℤ)) % L).toNat) = r
    rw [Int.toNat_of_nonneg (hn _), Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

lemma card_near (L t : ℕ) (h : 2 * t ≤ L) : ((range L).filter fun r : ℕ => Near L t r).card = 2 * t := by
  have h1 : ((range L).filter fun r : ℕ => Near L t r) = range t ∪ Finset.Ico (L - t) L := by
    ext r
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_range, Finset.mem_Ico]
    unfold Near
    omega
  rw [h1, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro r hr hr'
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Ico] at hr'
    omega

lemma card_not_near (L t : ℕ) (h : 2 * t ≤ L) : ((range L).filter fun r : ℕ => ¬ Near L t r).card = L - 2 * t := by
  have h1 := Finset.card_filter_add_card_filter_not (s := range L) (p := fun r : ℕ => Near L t r)
  rw [card_near L t h, Finset.card_range] at h1
  omega

end Residues

/-! ### Squares -/

variable {D : Type} [Fintype D] [DecidableEq D] {S : Submodule (ZMod 2) (BinVec D)}

/-- The coordinates of the two qubits differ by more than `r` in some direction. -/
def FarBy (row col : D → ℤ) (r : ℕ) (q q' : D) : Prop := (r : ℤ) < |row q - row q'| ∨ (r : ℤ) < |col q - col q'|

/-- The data qubits in a square of side `s`. -/
def box (row col : D → ℤ) (x y : ℤ) (s : ℕ) : Finset D :=
  univ.filter fun q => (x ≤ row q ∧ row q < x + s) ∧ y ≤ col q ∧ col q < y + s

lemma mem_box {row col : D → ℤ} {x y : ℤ} {s : ℕ} {q : D} :
    q ∈ box row col x y s ↔ (x ≤ row q ∧ row q < x + s) ∧ y ≤ col q ∧ col q < y + s := by
  unfold box
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable {row col : D → ℤ} (hinj : Function.Injective fun q => (row q, col q))

include hinj in
lemma card_box (x y : ℤ) (s : ℕ) : (box row col x y s).card ≤ s * s := by
  have h1 : (box row col x y s).card ≤ (Finset.Ico x (x + s) ×ˢ Finset.Ico y (y + s)).card := by
    refine Finset.card_le_card_of_injOn (fun q => (row q, col q)) (fun q hq => ?_) fun q _ q' _ h => hinj h
    rw [Finset.mem_coe] at hq
    have hq' := mem_box.mp hq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
    exact hq'
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico] at h1
  simpa using h1

include hinj in
/-- The qubits in a square that are not in the concentric square of side `s - 2 b`. -/
lemma card_band (x y : ℤ) (s b : ℕ) (h : 2 * b ≤ s) :
    (box row col x y s \ box row col (x + b) (y + b) (s - 2 * b)).card ≤ s * s - (s - 2 * b) * (s - 2 * b) := by
  have h1 : (box row col x y s \ box row col (x + b) (y + b) (s - 2 * b)).card ≤
      ((Finset.Ico x (x + s) ×ˢ Finset.Ico y (y + s)) \ (Finset.Ico (x + b) (x + b + (s - 2 * b : ℕ)) ×ˢ
        Finset.Ico (y + b) (y + b + (s - 2 * b : ℕ)))).card := by
    refine Finset.card_le_card_of_injOn (fun q => (row q, col q)) (fun q hq => ?_) fun q _ q' _ h => hinj h
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_box, mem_box] at hq
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_product, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico, Finset.mem_Ico,
      Finset.mem_Ico]
    exact hq
  refine h1.trans (le_of_eq ?_)
  rw [Finset.card_sdiff_of_subset (Finset.product_subset_product (Finset.Ico_subset_Ico (by omega) (by omega))
    (Finset.Ico_subset_Ico (by omega) (by omega))), Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico, Int.card_Ico,
    Int.card_Ico]
  simp

include hinj in
/-- **Squares are correctable.**  An outer band of width `2 t` has fewer than `d` sites, and the rest of the square is far from the
exterior. -/
theorem square_corr (hSN : S ≤ normalizer S) {t L d : ℕ} (ht : 0 < t) (hS : Splits S (FarBy row col (2 * t)))
    (hd : ∀ U : Finset D, U.card < d → Corr S U) (hL : 8 * t * L < d) : ∀ s : ℕ, s ≤ L → ∀ x y : ℤ, Corr S (box row col x y s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs x y
    rcases Nat.lt_or_ge (4 * t) s with h4 | h4
    · have h1 := ih (s - 2 * (2 * t)) (by omega) (by omega) (x + (2 * t : ℕ)) (y + (2 * t : ℕ))
      have h2 : Corr S (box row col x y s \ box row col (x + (2 * t : ℕ)) (y + (2 * t : ℕ)) (s - 2 * (2 * t))) := by
        refine hd _ (lt_of_le_of_lt (card_band hinj x y s (2 * t) (by omega)) (lt_of_le_of_lt ?_ hL))
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h4.le
        rw [show 4 * t + m - 2 * (2 * t) = m by omega]
        have h3 : (4 * t + m) * (4 * t + m) ≤ 8 * t * L + m * m := by nlinarith
        omega
      have h3 : box row col x y s = box row col (x + (2 * t : ℕ)) (y + (2 * t : ℕ)) (s - 2 * (2 * t)) ∪
          (box row col x y s \ box row col (x + (2 * t : ℕ)) (y + (2 * t : ℕ)) (s - 2 * (2 * t))) := by
        rw [Finset.union_sdiff_of_subset]
        intro q hq
        rw [mem_box] at hq ⊢
        omega
      rw [h3]
      refine corr_expand hSN hS h1 h2 fun q hq q' hq1 hq2 => ?_
      have h5 : q' ∉ box row col x y s := fun h => hq2 (Finset.mem_sdiff.mpr ⟨h, hq1⟩)
      rw [mem_box] at hq h5
      unfold FarBy
      by_contra hcon
      rw [not_or, not_lt, not_lt, abs_le, abs_le] at hcon
      omega
    · refine hd _ (lt_of_le_of_lt (card_box hinj x y s) (lt_of_le_of_lt ?_ hL))
      calc s * s ≤ (4 * t) * L := Nat.mul_le_mul h4 hs
        _ ≤ 8 * t * L := Nat.mul_le_mul_right _ (by omega)

/-! ### The tiling -/

/-- The part of a finite set of qubits in one piece of the tiling lies in a square of side `L`. -/
lemma fiber_box {L : ℕ} (hL : 0 < L) (i j a b : ℤ) (q : D) (h1 : (row q + a) / L = i) (h2 : (col q + b) / L = j) :
    q ∈ box row col (L * i - a) (L * j - b) L := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  rw [mem_box, ← h1, ← h2]
  have h3 := split_div L (row q + a)
  have h4 := split_div L (col q + b)
  have h5 := Int.emod_nonneg (row q + a) hL'.ne'
  have h6 := Int.emod_nonneg (col q + b) hL'.ne'
  have h7 := Int.emod_lt_of_pos (row q + a) hL'
  have h8 := Int.emod_lt_of_pos (col q + b) hL'
  omega

variable (row col) in
/-- The qubits close to an intersection of two lines. -/
def regC (L t : ℕ) (a b : ℤ) : Finset D :=
  univ.filter fun q => Near L (3 * t) ((row q + a) % L) ∧ Near L (3 * t) ((col q + b) % L)

variable (row col) in
/-- The other qubits in the bands around the lines. -/
def regB (L t : ℕ) (a b : ℤ) : Finset D :=
  univ.filter fun q => ¬ (Near L (3 * t) ((row q + a) % L) ∧ Near L (3 * t) ((col q + b) % L)) ∧
    (Near L t ((row q + a) % L) ∨ Near L t ((col q + b) % L))

variable (row col) in
/-- The qubits inside the tiles. -/
def regA (L t : ℕ) (a b : ℤ) : Finset D :=
  univ.filter fun q => ¬ (Near L (3 * t) ((row q + a) % L) ∧ Near L (3 * t) ((col q + b) % L)) ∧
    ¬ Near L t ((row q + a) % L) ∧ ¬ Near L t ((col q + b) % L)

lemma regions (L t : ℕ) (a b : ℤ) : (regA row col L t a b ∪ regB row col L t a b)ᶜ = regC row col L t a b := by
  ext q
  rw [Finset.mem_compl, Finset.mem_union]
  unfold regA regB regC
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases h1 : Near L (3 * t) ((row q + a) % L) ∧ Near L (3 * t) ((col q + b) % L)
  · exact ⟨fun _ => h1, fun h h' => h'.elim (fun h2 => h2.1 h) fun h2 => h2.1 h⟩
  · refine ⟨fun h => absurd ?_ h, fun h => absurd h h1⟩
    by_cases h2 : Near L t ((row q + a) % L) ∨ Near L t ((col q + b) % L)
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, not_or.mp h2⟩

variable {t L d : ℕ} (ht : 0 < t) (hS : Splits S (FarBy row col (2 * t))) (hbox : ∀ x y : ℤ, Corr S (box row col x y L)) (h6 : 6 * t ≤ L)

include ht hS hbox h6

/-- **The region `A` is correctable**: its pieces lie in squares of side `L - 2 t` that are more than `2 t` apart. -/
theorem region_a (a b : ℤ) : Corr S (regA row col L t a b) := by
  have hL : (0 : ℤ) < L := by omega
  refine corr_union hS (fun q => ((row q + a) / L, (col q + b) / L)) _ (fun i => ?_) fun q hq q' hq' hne => ?_
  · refine (hbox (L * i.1 - a) (L * i.2 - b)).mono fun q hq => ?_
    have h1 := (Finset.mem_filter.mp hq).2
    exact fiber_box (by omega) i.1 i.2 a b q (congrArg Prod.fst h1) (congrArg Prod.snd h1)
  · have h1 := (Finset.mem_filter.mp hq).2.2
    have h2 := (Finset.mem_filter.mp hq').2.2
    unfold FarBy
    push_cast
    by_cases h3 : (row q + a) / L = (row q' + a) / L
    · right
      have h4 : (col q + b) / (L : ℤ) ≠ (col q' + b) / L := fun h => hne (Prod.ext h3 h)
      have h5 := gap_tiles hL _ _ h1.2 h2.2 h4
      rwa [add_sub_add_right_eq_sub] at h5
    · left
      have h5 := gap_tiles hL _ _ h1.1 h2.1 h3
      rwa [add_sub_add_right_eq_sub] at h5

/-- **The region `B` is correctable**: its pieces are rectangles around the segments between two intersections. -/
theorem region_b (a b : ℤ) : Corr S (regB row col L t a b) := by
  have hL : (0 : ℤ) < L := by omega
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have h6' : 6 * (t : ℤ) ≤ L := by exact_mod_cast h6
  refine corr_union hS (fun q => if Near L t ((row q + a) % L) then ((0 : Fin 2), (row q + a + t) / (L : ℤ), (col q + b) / (L : ℤ)) else
    ((1 : Fin 2), (row q + a) / (L : ℤ), (col q + b + t) / (L : ℤ))) _ (fun i => ?_) fun q hq q' hq' hne => ?_
  · obtain ⟨e, i, j⟩ := i
    by_cases he : e = 0
    · refine (hbox (L * i - (a + t)) (L * j - b)).mono fun q hq => ?_
      have h1 := (Finset.mem_filter.mp hq).2
      beta_reduce at h1
      split_ifs at h1 with h2
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h1
        exact fiber_box (by omega) i j (a + t) b q (by rw [← add_assoc]; exact h1.2.1) h1.2.2
      · rw [Prod.mk.injEq] at h1
        exact absurd (h1.1.trans he) one_ne_zero
    · refine (hbox (L * i - a) (L * j - (b + t))).mono fun q hq => ?_
      have h1 := (Finset.mem_filter.mp hq).2
      beta_reduce at h1
      split_ifs at h1 with h2
      · rw [Prod.mk.injEq] at h1
        exact absurd h1.1.symm he
      · rw [Prod.mk.injEq, Prod.mk.injEq] at h1
        exact fiber_box (by omega) i j a (b + t) q h1.2.1 (by rw [← add_assoc]; exact h1.2.2)
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨-, h1', h2'⟩ := Finset.mem_filter.mp hq'
    have h3 : ∀ m : ℤ, Near L t m → Near L (3 * t) m := fun m => near_mono (by omega)
    beta_reduce at hne
    unfold FarBy
    push_cast
    by_cases hr : Near L t ((row q + a) % L)
    · have hc : ¬ Near L (3 * t) ((col q + b) % L) := fun h => h1 ⟨h3 _ hr, h⟩
      by_cases hr' : Near L t ((row q' + a) % L)
      · have hc' : ¬ Near L (3 * t) ((col q' + b) % L) := fun h => h1' ⟨h3 _ hr', h⟩
        rw [if_pos hr, if_pos hr'] at hne
        by_cases h4 : (row q + a + t) / (L : ℤ) = (row q' + a + t) / L
        · right
          have h5 : (col q + b) / (L : ℤ) ≠ (col q' + b) / L := fun h => hne (by rw [h4, h])
          have h7 := gap_tiles hL _ _ hc hc' h5
          rw [add_sub_add_right_eq_sub] at h7
          omega
        · left
          have h7 := gap_lines hL ht' h6' _ _ hr hr' h4
          rwa [add_sub_add_right_eq_sub] at h7
      · left
        have hc' := h2'.resolve_left hr'
        have h4 : ¬ Near L (3 * t) ((row q' + a) % L) := fun h => h1' ⟨h, h3 _ hc'⟩
        have h7 := gap_cross hL ht' h6' _ _ hr h4
        rwa [add_sub_add_right_eq_sub] at h7
    · have hc := h2.resolve_left hr
      have h4 : ¬ Near L (3 * t) ((row q + a) % L) := fun h => h1 ⟨h, h3 _ hc⟩
      by_cases hr' : Near L t ((row q' + a) % L)
      · left
        have h7 := gap_cross hL ht' h6' _ _ hr' h4
        rw [add_sub_add_right_eq_sub, abs_sub_comm] at h7
        exact h7
      · have hc' := h2'.resolve_left hr'
        have h4' : ¬ Near L (3 * t) ((row q' + a) % L) := fun h => h1' ⟨h, h3 _ hc'⟩
        rw [if_neg hr, if_neg hr'] at hne
        by_cases h5 : (row q + a) / (L : ℤ) = (row q' + a) / L
        · right
          have h8 : (col q + b + t) / (L : ℤ) ≠ (col q' + b + t) / L := fun h => hne (by rw [h5, h])
          have h7 := gap_lines hL ht' h6' _ _ hc hc' h8
          rwa [add_sub_add_right_eq_sub] at h7
        · left
          have h7 := gap_tiles hL _ _ h4 h4' h5
          rw [add_sub_add_right_eq_sub] at h7
          omega

omit ht hS hbox h6

/-! ### The average over all shifts -/

/-- The number of shifts for which the residues of a qubit satisfy two conditions. -/
lemma card_shifts {L : ℕ} (hL : 0 < L) (m m' : ℤ) (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((range L ×ˢ range L).filter fun p : ℕ × ℕ => P ((m + p.1) % L) ∧ Q ((m' + p.2) % L)).card =
      ((range L).filter fun r : ℕ => P r).card * ((range L).filter fun r : ℕ => Q r).card := by
  rw [Finset.filter_product (fun a : ℕ => P ((m + a) % L)) (fun b : ℕ => Q ((m' + b) % L)), Finset.card_product, card_shift L hL m P,
    card_shift L hL m' Q]

lemma sum_regions {L : ℕ} (F : ℕ × ℕ → Finset D) (M : ℕ) (h : ∀ q, ((range L ×ˢ range L).filter fun p => q ∈ F p).card ≤ M) :
    ∑ p ∈ range L ×ˢ range L, (F p).card ≤ Fintype.card D * M := by
  have h1 : ∀ p, (F p).card = ∑ q : D, if q ∈ F p then 1 else 0 := fun p => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm]
  refine (Finset.sum_le_sum fun q _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]))
  rw [← Finset.card_filter]
  exact h q

/-- **The bounds for one length `L ≥ 6 t`.** -/
theorem tile_count (C : PauliList D) (hC : C.Commuting) (hk : 0 < C.k) {t L d : ℕ} (ht : 0 < t)
    (hS : Splits C.space (FarBy row col (2 * t))) (hbox : ∀ x y : ℤ, Corr C.space (box row col x y L)) (h6 : 6 * t ≤ L)
    (hd : ∀ U : Finset D, U.card < d → Corr C.space U) :
    L * L * C.k ≤ Fintype.card D * (6 * t * (6 * t)) ∧
      L * L * d ≤ Fintype.card D * (6 * t * (6 * t) + 2 * t * (L - 6 * t) + (L - 6 * t) * (2 * t)) := by
  have hL : 0 < L := by omega
  have hT : (range L ×ˢ range L).card = L * L := by rw [Finset.card_product, Finset.card_range]
  have h3 : ((range L).filter fun r : ℕ => Near L (3 * t) r).card = 6 * t := by
    have h := card_near L (3 * t) (by omega)
    push_cast at h
    rw [h]
    ring
  have h3' : ((range L).filter fun r : ℕ => ¬ Near L (3 * t) r).card = L - 6 * t := by
    have h := card_not_near L (3 * t) (by omega)
    push_cast at h
    rw [h]
    omega
  have h2 := card_near L t (by omega)
  constructor
  · calc L * L * C.k = ∑ _p ∈ range L ×ˢ range L, C.k := by rw [Finset.sum_const, hT, smul_eq_mul]
      _ ≤ ∑ p ∈ range L ×ˢ range L, (regC row col L t p.1 p.2).card := Finset.sum_le_sum fun p _ => by
          have h := k_bound C hC (region_a ht hS hbox h6 p.1 p.2) (region_b ht hS hbox h6 p.1 p.2)
          rwa [regions] at h
      _ ≤ Fintype.card D * (6 * t * (6 * t)) := sum_regions _ _ fun q => by
          have h : ((range L ×ˢ range L).filter fun p : ℕ × ℕ => q ∈ regC row col L t p.1 p.2) =
              (range L ×ˢ range L).filter fun p : ℕ × ℕ => Near L (3 * t) ((row q + p.1) % L) ∧ Near L (3 * t) ((col q + p.2) % L) :=
            Finset.filter_congr fun p _ => by
              unfold regC
              rw [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
          rw [h, card_shifts hL _ _ (fun m => Near L (3 * t) m) (fun m => Near L (3 * t) m), h3]
  · calc L * L * d = ∑ _p ∈ range L ×ˢ range L, d := by rw [Finset.sum_const, hT, smul_eq_mul]
      _ ≤ ∑ p ∈ range L ×ˢ range L, (regA row col L t p.1 p.2)ᶜ.card := Finset.sum_le_sum fun p _ => by
          by_contra hcon
          have h := k_bound C hC (region_a ht hS hbox h6 p.1 p.2) (hd _ (not_le.mp hcon))
          rw [Finset.union_compl, Finset.compl_univ, Finset.card_empty] at h
          omega
      _ ≤ _ := sum_regions _ _ fun q => by
          have h : ((range L ×ˢ range L).filter fun p : ℕ × ℕ => q ∈ (regA row col L t p.1 p.2)ᶜ) ⊆
              ((range L ×ˢ range L).filter fun p : ℕ × ℕ => Near L (3 * t) ((row q + p.1) % L) ∧ Near L (3 * t) ((col q + p.2) % L)) ∪
              ((range L ×ˢ range L).filter fun p : ℕ × ℕ => Near L t ((row q + p.1) % L) ∧ ¬ Near L (3 * t) ((col q + p.2) % L)) ∪
              ((range L ×ˢ range L).filter fun p : ℕ × ℕ => ¬ Near L (3 * t) ((row q + p.1) % L) ∧ Near L t ((col q + p.2) % L)) := by
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hp1, hp2⟩ := hp
            unfold regA at hp2
            rw [Finset.mem_compl, Finset.mem_filter] at hp2
            rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
            have h4 : ∀ m : ℤ, Near L t m → Near L (3 * t) m := fun m => near_mono (by omega)
            by_cases hc : Near L (3 * t) ((row q + p.1) % L) ∧ Near L (3 * t) ((col q + p.2) % L)
            · exact Or.inl (Or.inl ⟨hp1, hc⟩)
            · by_cases hr : Near L t ((row q + p.1) % L)
              · exact Or.inl (Or.inr ⟨hp1, hr, fun h => hc ⟨h4 _ hr, h⟩⟩)
              · by_cases hs : Near L t ((col q + p.2) % L)
                · exact Or.inr ⟨hp1, fun h => hc ⟨h, h4 _ hs⟩, hs⟩
                · exact absurd ⟨Finset.mem_univ q, hc, hr, hs⟩ hp2
          refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ?_ ?_)) ?_))
          · rw [card_shifts hL _ _ (fun m => Near L (3 * t) m) (fun m => Near L (3 * t) m), h3]
          · rw [card_shifts hL _ _ (fun m => Near L t m) (fun m => ¬ Near L (3 * t) m), h2, h3']
          · rw [card_shifts hL _ _ (fun m => ¬ Near L (3 * t) m) (fun m => Near L t m), h2, h3']

include hinj in
/-- **The tiling bound.**  If the commutant splits over sets of qubits whose coordinates differ by more than `2 t` in some direction, then a
code with `k > 0` and `d > 1` has `t > 0`, `d² ≤ 96 t² n` and `k d² ≤ 96² t⁴ n`. -/
theorem tiling_bound (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hk : 0 < C.k) {t d : ℕ}
    (hS : Splits C.space (FarBy row col (2 * t))) (hd : C.distance = d) (h1 : 1 < d) :
    0 < t ∧ d ^ 2 ≤ 96 * t ^ 2 * Fintype.card D ∧ C.k * d ^ 2 ≤ 96 ^ 2 * t ^ 4 * Fintype.card D := by
  have hcard : ∀ U : Finset D, U.card < d → Corr C.space U := fun U hU => corr_of_card C hC hI U (by rw [hd]; exact_mod_cast hU)
  have hdn : d ≤ Fintype.card D := by
    have h := Audit.distance_le_card hC hI hk
    rw [hd] at h
    exact_mod_cast h
  have hkn : C.k ≤ Fintype.card D := Nat.sub_le _ _
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso
      subst h0
      have h2 : Corr C.space (univ : Finset D) := by
        refine corr_union hS (fun q => q) _ (fun q => hcard _ (lt_of_le_of_lt ?_ h1)) fun q _ q' _ hne => ?_
        · exact Finset.card_le_one.mpr fun a ha b hb => (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        · unfold FarBy
          by_contra hcon
          rw [not_or, not_lt, not_lt, abs_le, abs_le] at hcon
          refine hne (hinj (Prod.ext ?_ ?_))
          · change row q = row q'
            omega
          · change col q = col q'
            omega
      have h3 := k_zero C hC h2
      omega
    · exact h0
  refine ⟨ht, ?_⟩
  set n := Fintype.card D with hn
  set L := (d - 1) / (8 * t) with hL
  have hL1 : 8 * t * L < d := by
    have h := Nat.div_mul_le_self (d - 1) (8 * t)
    rw [← hL, mul_comm] at h
    omega
  have hL2 : d ≤ 8 * t * (L + 1) := by
    have h := Nat.lt_mul_div_succ (d - 1) (show 0 < 8 * t by omega)
    rw [← hL] at h
    omega
  rcases Nat.lt_or_ge L (6 * t) with h6 | h6
  · -- the distance is at most `48 t²`
    have h2 : d ≤ 48 * t ^ 2 := by
      calc d ≤ 8 * t * (L + 1) := hL2
        _ ≤ 8 * t * (6 * t) := Nat.mul_le_mul_left _ (by omega)
        _ = 48 * t ^ 2 := by ring
    constructor
    · calc d ^ 2 = d * d := by ring
        _ ≤ (48 * t ^ 2) * n := Nat.mul_le_mul h2 hdn
        _ ≤ 96 * t ^ 2 * n := Nat.mul_le_mul_right _ (by omega)
    · calc C.k * d ^ 2 ≤ n * (48 * t ^ 2) ^ 2 := Nat.mul_le_mul hkn (Nat.pow_le_pow_left h2 2)
        _ = 48 ^ 2 * t ^ 4 * n := by ring
        _ ≤ 96 ^ 2 * t ^ 4 * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  · have hbox : ∀ x y : ℤ, Corr C.space (box row col x y L) :=
      square_corr hinj (isotropic C hC) ht hS hcard hL1 L le_rfl
    obtain ⟨h7, h8⟩ := tile_count C hC hk ht hS hbox h6 hcard
    have hLpos : 0 < L := by omega
    have h9 : d ≤ 16 * t * L := by nlinarith
    have h10 : L * d ≤ 6 * t * n := by
      have h11 : 6 * t * (6 * t) + 2 * t * (L - 6 * t) + (L - 6 * t) * (2 * t) ≤ 6 * t * L := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h6
        rw [hm, Nat.add_sub_cancel_left]
        nlinarith
      have h12 : L * (L * d) ≤ L * (6 * t * n) := by
        calc L * (L * d) = L * L * d := by ring
          _ ≤ n * (6 * t * L) := h8.trans (Nat.mul_le_mul_left _ h11)
          _ = L * (6 * t * n) := by ring
      exact Nat.le_of_mul_le_mul_left h12 hLpos
    constructor
    · calc d ^ 2 = d * d := by ring
        _ ≤ (16 * t * L) * d := Nat.mul_le_mul_right _ h9
        _ = 16 * t * (L * d) := by ring
        _ ≤ 16 * t * (6 * t * n) := Nat.mul_le_mul_left _ h10
        _ = 96 * t ^ 2 * n := by ring
    · calc C.k * d ^ 2 ≤ C.k * (16 * t * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9 2)
        _ = 256 * t ^ 2 * (L * L * C.k) := by ring
        _ ≤ 256 * t ^ 2 * (n * (6 * t * (6 * t))) := Nat.mul_le_mul_left _ h7
        _ = 96 ^ 2 * t ^ 4 * n := by ring

end C3.Fixed
