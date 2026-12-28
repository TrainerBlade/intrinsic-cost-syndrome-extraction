import C3.New.TilePaths

/-!
# One batch on the grid

The paths of a batch of Appendix E, with all their routing qubits.  Data qubit `d` has its own tile `loc d`, and the pairs `(c i, t i)` of the
batch use disjoint sets of rows of tiles.  The column of a pair whose data qubits lie in different rows is the column with the number of the row
of its first data qubit, so that different pairs have different columns.  In each tile the path uses the routing qubits on the sides where it
enters and leaves, and `T` where it ends.

* `tile_batch`: the CNOT gates of the batch, in `1 + 40 + 3 + 1 + 6 = 51` layers.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic

section Batch

variable {a b q : ℕ} {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]

/-- The tile of a data qubit, as a pair of natural numbers. -/
def tl (loc : D ↪ Fin q × Fin q) (d : D) : ℕ × ℕ := ((loc d).1.val, (loc d).2.val)

lemma tl_injective (loc : D ↪ Fin q × Fin q) : Function.Injective (tl loc) := by
  intro d d' h
  unfold tl at h
  rw [Prod.mk.injEq] at h
  exact loc.injective (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

variable (loc : D ↪ Fin q × Fin q) (c t : ι → D)

/-- The column of a pair: that of its first data qubit if both lie in one row, and otherwise the one with the number of the row of the first
data qubit. -/
def colOf (i : ι) : ℕ := if (tl loc (c i)).1 = (tl loc (t i)).1 then (tl loc (c i)).2 else (tl loc (c i)).1

/-- The number of steps of the path of a pair. -/
def steps (i : ι) : ℕ := len (tl loc (c i)).1 (tl loc (c i)).2 (tl loc (t i)).1 (tl loc (t i)).2 (colOf loc c t i)

/-- The tiles on the path of a pair. -/
def onPath (i : ι) (k : ℕ) : ℕ × ℕ := tileAt (tl loc (c i)).1 (tl loc (c i)).2 (tl loc (t i)).1 (tl loc (t i)).2 (colOf loc c t i) k

/-- The routing qubit where the path enters the tile. -/
def portIn (j : Visit (steps loc c t)) : Port := if j.2.val = 0 then .T else side (onPath loc c t j.1 j.2.val) (onPath loc c t j.1 (j.2.val - 1))

/-- The routing qubit where the path leaves the tile. -/
def portOut (j : Visit (steps loc c t)) : Port :=
  if j.2.val = steps loc c t j.1 then .T else side (onPath loc c t j.1 j.2.val) (onPath loc c t j.1 (j.2.val + 1))

/-- The visits in the two rows of the pair. -/
def InRow (j : Visit (steps loc c t)) : Prop :=
  (onPath loc c t j.1 j.2.val).1 = (tl loc (c j.1)).1 ∨ (onPath loc c t j.1 j.2.val).1 = (tl loc (t j.1)).1

instance : DecidablePred (InRow loc c t) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

variable {loc c t}

lemma colOf_row {i : ι} (h : (tl loc (c i)).1 = (tl loc (t i)).1) : colOf loc c t i = (tl loc (c i)).2 := if_pos h

lemma colOf_ne {i : ι} (h : (tl loc (c i)).1 ≠ (tl loc (t i)).1) : colOf loc c t i = (tl loc (c i)).1 := if_neg h

lemma colOf_lt (i : ι) : colOf loc c t i < q := by
  unfold colOf
  split_ifs
  · exact (loc (c i)).2.isLt
  · exact (loc (c i)).1.isLt

lemma onPath_lt (i : ι) (k : ℕ) : (onPath loc c t i k).1 < q ∧ (onPath loc c t i k).2 < q :=
  tileAt_lt (loc (c i)).1.isLt (loc (c i)).2.isLt (loc (t i)).1.isLt (loc (t i)).2.isLt (colOf_lt i)

/-- The tile of a visit. -/
def tileOf (j : Visit (steps loc c t)) : Fin q × Fin q :=
  (⟨(onPath loc c t j.1 j.2.val).1, (onPath_lt _ _).1⟩, ⟨(onPath loc c t j.1 j.2.val).2, (onPath_lt _ _).2⟩)

lemma tileOf_eq (j : Visit (steps loc c t)) : ((tileOf j).1.val, (tileOf j).2.val) = onPath loc c t j.1 j.2.val := rfl

lemma onPath_zero (i : ι) : onPath loc c t i 0 = tl loc (c i) := tileAt_zero

lemma onPath_steps (i : ι) : onPath loc c t i (steps loc c t i) = tl loc (t i) := tileAt_len

lemma onPath_inj {i : ι} {k k' : ℕ} (hk : k ≤ steps loc c t i) (hk' : k' ≤ steps loc c t i) (h : onPath loc c t i k = onPath loc c t i k') : k = k' :=
  tileAt_inj (fun hr => colOf_row hr) hk hk' h

lemma onPath_next {i : ι} {k : ℕ} (hk : k < steps loc c t i) : Next (onPath loc c t i k) (onPath loc c t i (k + 1)) := tileAt_next hk

variable (hct : ∀ i, c i ≠ t i)

include hct in
lemma steps_pos (i : ι) : 0 < steps loc c t i := by
  rcases Nat.eq_zero_or_pos (steps loc c t i) with h | h
  · exfalso
    have h1 := onPath_steps (loc := loc) (c := c) (t := t) i
    rw [h, onPath_zero] at h1
    exact hct i (tl_injective loc h1)
  · exact h

include hct in
lemma port_ne (j : Visit (steps loc c t)) : portIn loc c t j ≠ portOut loc c t j := by
  obtain ⟨i, k⟩ := j
  have hk : k.val ≤ steps loc c t i := Nat.lt_succ_iff.mp k.isLt
  have hm := steps_pos (loc := loc) hct i
  unfold portIn portOut
  dsimp only
  by_cases h0 : k.val = 0
  · rw [if_pos h0, if_neg (by omega)]
    exact (side_ne_T _ _).symm
  · rw [if_neg h0]
    by_cases h1 : k.val = steps loc c t i
    · rw [if_pos h1]
      exact side_ne_T _ _
    · rw [if_neg h1]
      intro h
      have n1 : Next (onPath loc c t i k.val) (onPath loc c t i (k.val - 1)) := by
        have h2 := onPath_next (loc := loc) (c := c) (t := t) (i := i) (k := k.val - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h2
        exact h2.symm
      have h3 := onPath_inj (by omega) (by omega) (side_inj n1 (onPath_next (by omega)) h)
      omega

/-- A visit outside the two rows of the pair is a vertical passage in the column of the pair, whose two rows are different. -/
lemma vertical {j : Visit (steps loc c t)} (h : ¬ InRow loc c t j) :
    (tl loc (c j.1)).1 ≠ (tl loc (t j.1)).1 ∧ (onPath loc c t j.1 j.2.val).2 = (tl loc (c j.1)).1 ∧
      (portIn loc c t j = .N ∨ portIn loc c t j = .S) ∧ (portOut loc c t j = .N ∨ portOut loc c t j = .S) := by
  unfold InRow at h
  push Not at h
  have hk : j.2.val ≤ steps loc c t j.1 := Nat.lt_succ_iff.mp j.2.isLt
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ : 0 < j.2.val ∧ j.2.val < steps loc c t j.1 ∧ (tl loc (c j.1)).1 ≠ (tl loc (t j.1)).1 ∧
      (onPath loc c t j.1 j.2.val).2 = colOf loc c t j.1 ∧ (onPath loc c t j.1 (j.2.val - 1)).2 = colOf loc c t j.1 ∧
      (onPath loc c t j.1 (j.2.val + 1)).2 = colOf loc c t j.1 := tileAt_col hk h.1 h.2
  refine ⟨h2, h3.trans (colOf_ne h2), ?_, ?_⟩
  · unfold portIn
    rw [if_neg (by omega)]
    exact side_vert (h4.trans h3.symm)
  · unfold portOut
    rw [if_neg (Nat.ne_of_lt h1)]
    exact side_vert (h5.trans h3.symm)

/-- A visit in one of the two rows, away from the column of the pair, is horizontal. -/
lemma horizontal {j : Visit (steps loc c t)} (h : InRow loc c t j)
    (h2 : (tl loc (c j.1)).1 ≠ (tl loc (t j.1)).1 → (onPath loc c t j.1 j.2.val).2 ≠ (tl loc (c j.1)).1) :
    (portIn loc c t j = .T ∨ portIn loc c t j = .E ∨ portIn loc c t j = .W) ∧
      (portOut loc c t j = .T ∨ portOut loc c t j = .E ∨ portOut loc c t j = .W) := by
  have hk : j.2.val ≤ steps loc c t j.1 := Nat.lt_succ_iff.mp j.2.isLt
  have h3 := tileAt_row (fun hr => colOf_row hr) hk h (by
    by_cases hr : (tl loc (c j.1)).1 = (tl loc (t j.1)).1
    · exact Or.inr hr
    · exact Or.inl fun h4 => h2 hr (h4.trans (colOf_ne hr)))
  constructor
  · unfold portIn
    split_ifs with h0
    · exact Or.inl rfl
    · exact Or.inr (side_hor (h3.2 (by omega)))
  · unfold portOut
    split_ifs with h0
    · exact Or.inl rfl
    · exact Or.inr (side_hor (h3.1 (lt_of_le_of_ne hk h0)))

/-- The pairs of the batch use disjoint sets of rows of tiles. -/
def RowsApart (loc : D ↪ Fin q × Fin q) (c t : ι → D) : Prop :=
  ∀ i i', i ≠ i' → (loc (c i)).1 ≠ (loc (c i')).1 ∧ (loc (c i)).1 ≠ (loc (t i')).1 ∧ (loc (t i)).1 ≠ (loc (c i')).1 ∧ (loc (t i)).1 ≠ (loc (t i')).1

variable (hrow : RowsApart loc c t)

include hrow in
/-- **Each row of tiles has at most one horizontal segment.** -/
lemma row_visit {j j' : Visit (steps loc c t)} (h : InRow loc c t j) (h' : InRow loc c t j') (hj : tileOf j = tileOf j') : j = j' := by
  have h1 : onPath loc c t j.1 j.2.val = onPath loc c t j'.1 j'.2.val := by rw [← tileOf_eq, ← tileOf_eq, hj]
  obtain ⟨i, k⟩ := j
  obtain ⟨i', k'⟩ := j'
  by_cases hi : i = i'
  · subst hi
    have h2 : k = k' := Fin.ext (onPath_inj (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp k'.isLt) h1)
    rw [h2]
  · exfalso
    obtain ⟨r1, r2, r3, r4⟩ := hrow i i' hi
    have h2 := congrArg Prod.fst h1
    unfold InRow at h h'
    dsimp only at h h' h2
    rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] at h2
    · exact r1 (Fin.ext h2)
    · exact r2 (Fin.ext h2)
    · exact r3 (Fin.ext h2)
    · exact r4 (Fin.ext h2)

include hrow in
/-- **Each column of tiles has at most one vertical segment.** -/
lemma col_visit {j j' : Visit (steps loc c t)} (h : ¬ InRow loc c t j) (h' : ¬ InRow loc c t j') (hj : tileOf j = tileOf j') : j = j' := by
  have h1 : onPath loc c t j.1 j.2.val = onPath loc c t j'.1 j'.2.val := by rw [← tileOf_eq, ← tileOf_eq, hj]
  obtain ⟨-, h2, -, -⟩ := vertical h
  obtain ⟨-, h3, -, -⟩ := vertical h'
  rw [h1, h3] at h2
  obtain ⟨i, k⟩ := j
  obtain ⟨i', k'⟩ := j'
  by_cases hi : i = i'
  · subst hi
    have h4 : k = k' := Fin.ext (onPath_inj (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp k'.isLt) h1)
    rw [h4]
  · exact absurd (Fin.ext h2).symm (hrow i i' hi).1

include hrow in
/-- **Two paths in the same tile use disjoint routing qubits.** -/
lemma ports_apart {j j' : Visit (steps loc c t)} (h : InRow loc c t j) (h' : ¬ InRow loc c t j') (hj : tileOf j = tileOf j') :
    portIn loc c t j ≠ portIn loc c t j' ∧ portIn loc c t j ≠ portOut loc c t j' ∧ portOut loc c t j ≠ portIn loc c t j' ∧
      portOut loc c t j ≠ portOut loc c t j' := by
  have h1 : onPath loc c t j.1 j.2.val = onPath loc c t j'.1 j'.2.val := by rw [← tileOf_eq, ← tileOf_eq, hj]
  obtain ⟨-, h2, p1, p2⟩ := vertical h'
  have h3 : j.1 ≠ j'.1 := by
    intro hi
    obtain ⟨i, k⟩ := j
    obtain ⟨i', k'⟩ := j'
    dsimp only at hi
    subst hi
    have h4 : k = k' := Fin.ext (onPath_inj (Nat.lt_succ_iff.mp k.isLt) (Nat.lt_succ_iff.mp k'.isLt) h1)
    subst h4
    exact h' h
  obtain ⟨q1, q2⟩ := horizontal h fun _ h4 => (hrow _ _ h3).1 (Fin.ext (by
    rw [h1, h2] at h4
    exact h4.symm))
  rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;> rw [p1, p2] <;> rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2 <;>
    rw [q1, q2] <;> decide

/-- The sites of the data qubits and of the routing qubits, by tile and cell. -/
def cellOf : Chain D (steps loc c t) → (Fin q × Fin q) × Cell
  | Sum.inl d => (loc d, (0, 0))
  | Sum.inr (Sum.inl j) => (tileOf j, (portIn loc c t j).cell)
  | Sum.inr (Sum.inr j) => (tileOf j, (portOut loc c t j).cell)

include hrow hct in
lemma cellOf_injective : Function.Injective (cellOf (loc := loc) (c := c) (t := t)) := by
  have hin : ∀ j j' : Visit (steps loc c t), tileOf j = tileOf j' → (j ≠ j' → ((InRow loc c t j ∧ ¬ InRow loc c t j') ∨ (¬ InRow loc c t j ∧ InRow loc c t j'))) := by
    intro j j' h hne
    by_cases h1 : InRow loc c t j <;> by_cases h2 : InRow loc c t j'
    · exact absurd (row_visit hrow h1 h2 h) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (col_visit hrow h1 h2 h) hne
  rintro (d | j | j) (d' | j' | j') h
  · exact congrArg Sum.inl (loc.injective (congrArg Prod.fst h))
  · exact absurd (congrArg Prod.snd h).symm (cell_ne_data _)
  · exact absurd (congrArg Prod.snd h).symm (cell_ne_data _)
  · exact absurd (congrArg Prod.snd h) (cell_ne_data _)
  · by_cases hj : j = j'
    · rw [hj]
    · exfalso
      have h1 : tileOf j = tileOf j' := congrArg Prod.fst h
      have h2 : portIn loc c t j = portIn loc c t j' := cell_injective (congrArg Prod.snd h)
      rcases hin j j' h1 hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (ports_apart hrow h3 h4 h1).1 h2
      · exact (ports_apart hrow h4 h3 h1.symm).1 h2.symm
  · exfalso
    have h1 : tileOf j = tileOf j' := congrArg Prod.fst h
    have h2 : portIn loc c t j = portOut loc c t j' := cell_injective (congrArg Prod.snd h)
    by_cases hj : j = j'
    · subst hj
      exact port_ne hct j h2
    · rcases hin j j' h1 hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (ports_apart hrow h3 h4 h1).2.1 h2
      · exact (ports_apart hrow h4 h3 h1.symm).2.2.1 h2.symm
  · exact absurd (congrArg Prod.snd h) (cell_ne_data _)
  · exfalso
    have h1 : tileOf j = tileOf j' := congrArg Prod.fst h
    have h2 : portOut loc c t j = portIn loc c t j' := cell_injective (congrArg Prod.snd h)
    by_cases hj : j = j'
    · subst hj
      exact port_ne hct j h2.symm
    · rcases hin j j' h1 hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (ports_apart hrow h3 h4 h1).2.2.1 h2
      · exact (ports_apart hrow h4 h3 h1.symm).2.1 h2.symm
  · by_cases hj : j = j'
    · rw [hj]
    · exfalso
      have h1 : tileOf j = tileOf j' := congrArg Prod.fst h
      have h2 : portOut loc c t j = portOut loc c t j' := cell_injective (congrArg Prod.snd h)
      rcases hin j j' h1 hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (ports_apart hrow h3 h4 h1).2.2.2 h2
      · exact (ports_apart hrow h4 h3 h1.symm).2.2.2 h2.symm

include hct hrow in
/-- **One batch.**  Every data qubit has its own `4 × 4` tile and occupies the site `(0, 0)` of it.  If the pairs of the batch use disjoint sets of
rows of tiles, their CNOT gates take at most `51` layers. -/
theorem tile_batch (hqa : 4 * q ≤ a) (hqb : 4 * q ≤ b) (pos : D ↪ Fin a × Fin b) (hpos : ∀ d, pos d = tileSite hqa hqb (loc d, (0, 0))) :
    Block (gridGraph a b) pos (fun _ : Unit => detM (addF c t)) 51 := by
  classical
  have hσ := tileSite_near hqa hqb
  have hcc : Function.Injective c := by
    intro i i' h
    by_contra hi
    exact (hrow i i' hi).1 (by rw [h])
  have htt : Function.Injective t := by
    intro i i' h
    by_contra hi
    exact (hrow i i' hi).2.2.2 (by rw [h])
  have hct' : ∀ i i', c i ≠ t i' := by
    intro i i' h
    by_cases hi : i = i'
    · subst hi
      exact hct i h
    · exact (hrow i i' hi).2.1 (by rw [h])
  let e : Chain D (steps loc c t) ↪ Fin a × Fin b := ⟨fun k => tileSite hqa hqb (cellOf k), (tileSite hqa hqb).injective.comp (cellOf_injective hct hrow)⟩
  have hrnd := tile_round (G := gridGraph a b) (fun j : {j : Visit (steps loc c t) // InRow loc c t j} => tileOf j.1)
    (fun j j' h => Subtype.ext (row_visit hrow j.2 j'.2 h)) (fun j => portIn loc c t j.1) (fun j => portOut loc c t j.1) (fun j => port_ne hct j.1)
    (tileSite hqa hqb) hσ
  have hrnd' := tile_round (G := gridGraph a b) (fun j : {j : Visit (steps loc c t) // ¬ InRow loc c t j} => tileOf j.1)
    (fun j j' h => Subtype.ext (col_visit hrow j.2 j'.2 h)) (fun j => portIn loc c t j.1) (fun j => portOut loc c t j.1) (fun j => port_ne hct j.1)
    (tileSite hqa hqb) hσ
  refine (bell_batch e (fun d => (hpos d).symm) hcc htt hct' ?_ ?_ ?_ (InRow loc c t) hrnd hrnd').mono (by omega)
  · -- `T` is next to the first data qubit
    intro i
    rw [hpos]
    have h1 : tileOf (first i : Visit (steps loc c t)) = loc (c i) := by
      have h2 := tileOf_eq (first i : Visit (steps loc c t))
      have h3 : onPath loc c t (first i : Visit (steps loc c t)).1 (first i : Visit (steps loc c t)).2.val = tl loc (c i) := onPath_zero i
      rw [h3] at h2
      exact Prod.ext (Fin.ext (congrArg Prod.fst h2)) (Fin.ext (congrArg Prod.snd h2))
    have h4 : portIn loc c t (first i) = .T := if_pos rfl
    change (gridGraph a b).Adj _ (tileSite hqa hqb (tileOf (first i), (portIn loc c t (first i)).cell))
    rw [h1, h4]
    exact hσ _ _ _ (by decide)
  · -- `T` is next to the second data qubit
    intro i
    rw [hpos]
    have h1 : tileOf (last i : Visit (steps loc c t)) = loc (t i) := by
      have h2 := tileOf_eq (last i : Visit (steps loc c t))
      have h3 : onPath loc c t (last i : Visit (steps loc c t)).1 (last i : Visit (steps loc c t)).2.val = tl loc (t i) := onPath_steps i
      rw [h3] at h2
      exact Prod.ext (Fin.ext (congrArg Prod.fst h2)) (Fin.ext (congrArg Prod.snd h2))
    have h4 : portOut loc c t (last i) = .T := if_pos rfl
    change (gridGraph a b).Adj (tileSite hqa hqb (tileOf (last i), (portOut loc c t (last i)).cell)) _
    rw [h1, h4]
    exact hσ _ _ _ (by decide)
  · -- the routing qubits of consecutive visits face each other
    intro x
    have hk : x.2.val < steps loc c t x.1 := x.2.isLt
    have h1 : portOut loc c t (src x) = side (onPath loc c t x.1 x.2.val) (onPath loc c t x.1 (x.2.val + 1)) := if_neg (Nat.ne_of_lt hk)
    have h2 : portIn loc c t (tgt x) = side (onPath loc c t x.1 (x.2.val + 1)) (onPath loc c t x.1 x.2.val) :=
      (if_neg (Nat.succ_ne_zero _)).trans rfl
    change (gridGraph a b).Adj (tileSite hqa hqb (tileOf (src x), (portOut loc c t (src x)).cell))
      (tileSite hqa hqb (tileOf (tgt x), (portIn loc c t (tgt x)).cell))
    rw [h1, h2]
    exact tileSite_face hqa hqb (tileOf (src x)) (tileOf (tgt x)) (onPath_next hk)

end Batch

end C3.Slots
