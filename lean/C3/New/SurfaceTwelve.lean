import C3.New.PatchDistance
import C3.New.TorusCodes

/-!
# The surface code with 144 data qubits

The rotated surface code on a `12 × 12` array in the two conventions of the paper: the article has `Z` checks at the squares with even
`i + j` and divides the array between two columns, and the Supplemental Material has `X` checks there and divides it between two rows.
For both, `surface_circuits` and `surface_circuits_rows` give the 22, 11 and 11 Bell pairs of the three circuits, and the distance is 12.
`quarter_turn` is the map between the conventions.
-/

set_option linter.unusedSectionVars false

namespace C3.Surface

open IntrinsicCutCost Matrix IntrinsicCost Finset C3.CutTable

/-! ### The checks as lists of data qubits -/

/-- The rows or columns next to a line, inside the array. -/
def near (i : ℕ) : List ℕ := (bif Nat.ble 1 i then [i - 1] else []) ++ bif Nat.ble i 11 then [i] else []

/-- The numbers `12 r + c` of the data qubits of a square. -/
def squareRow (p : ℕ × ℕ) : List ℕ := (near p.1).flatMap fun r => (near p.2).map fun c => 12 * r + c

/-- The centers of the `X` checks, which are the squares with `i + j ≡ e`, followed by the centers of the `Z` checks. -/
def centers (e : ℕ) : List (ℕ × ℕ) :=
  ((List.range 13).flatMap fun i => (List.range' 1 11).filterMap fun j => bif Nat.beq ((i + j) % 2) e then some (i, j) else none) ++
    (List.range' 1 11).flatMap fun i => (List.range 13).filterMap fun j => bif Nat.beq ((i + j) % 2) e then none else some (i, j)

/-- The checks of the code. -/
def surfRows (e : ℕ) : List (List ℕ) := (centers e).map squareRow

/-- The numbering `12 r + c` of the data qubits. -/
abbrev arrayCoding : Coding (Fin 12 × Fin 12) (12 * 12) := prodCoding (finCoding 12) (finCoding 12)

lemma array_enc (d : Fin 12 × Fin 12) : arrayCoding.enc d = 12 * d.1.1 + d.2.1 := by
  change d.1.1 * 12 + d.2.1 = _
  omega

lemma mem_near {i r : ℕ} (hr : r < 12) : r ∈ near i ↔ r = i ∨ r + 1 = i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have h1 : near 0 = [0] := rfl
    rw [h1, List.mem_singleton]
    omega
  · unfold near
    have h1 : Nat.ble 1 i = true := Nat.ble_eq_true_of_le h0
    rw [h1, cond_true]
    by_cases h2 : i ≤ 11
    · rw [Nat.ble_eq_true_of_le h2, cond_true, List.mem_append, List.mem_singleton, List.mem_singleton]
      omega
    · have h3 : Nat.ble i 11 = false := Bool.eq_false_iff.mpr fun h => h2 (Nat.le_of_ble_eq_true h)
      rw [h3, cond_false, List.append_nil, List.mem_singleton]
      omega

lemma near_lt {i r : ℕ} (h : r ∈ near i) (hi : i < 13) : r < 12 := by
  unfold near at h
  rcases List.mem_append.mp h with h | h
  · cases h1 : Nat.ble 1 i
    · rw [h1] at h
      simp at h
    · rw [h1, cond_true, List.mem_singleton] at h
      have := Nat.le_of_ble_eq_true h1
      omega
  · cases h1 : Nat.ble i 11
    · rw [h1] at h
      simp at h
    · rw [h1, cond_true, List.mem_singleton] at h
      have := Nat.le_of_ble_eq_true h1
      omega

/-- The data qubits of a square are its corners. -/
lemma mem_squareRow {i j : ℕ} (hj : j < 13) (d : Fin 12 × Fin 12) : arrayCoding.enc d ∈ squareRow (i, j) ↔ square 12 12 i j d ≠ 0 := by
  unfold squareRow square
  rw [array_enc, List.mem_flatMap, mul_ne_zero_iff, corner_ne_zero, corner_ne_zero, ← mem_near d.1.2, ← mem_near d.2.2]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨c, hc, h1⟩ := List.mem_map.mp h
    have h2 := near_lt hc hj
    have h3 := d.2.2
    have h4 : r = d.1.1 := by omega
    have h5 : c = d.2.1 := by omega
    exact ⟨h4 ▸ hr, h5 ▸ hc⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, List.mem_map.mpr ⟨_, h2, rfl⟩⟩

lemma row_square {e n : ℕ} (hn : n < (centers e).length) (h13 : ((centers e).getD n (0, 0)).2 < 13) (r : ℕ) (hr : n < r) :
    rowsOf arrayCoding (surfRows e) r ⟨n, hr⟩ = square 12 12 ((centers e).getD n (0, 0)).1 ((centers e).getD n (0, 0)).2 := by
  have h1 : (surfRows e).getD n [] = squareRow ((centers e).getD n (0, 0)) := by
    unfold surfRows
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    rfl
  funext d
  change (if arrayCoding.enc d ∈ (surfRows e).getD n [] then (1 : ZMod 2) else 0) = _
  rw [h1]
  have h2 := mem_squareRow (i := ((centers e).getD n (0, 0)).1) h13 d
  have h3 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases h : arrayCoding.enc d ∈ squareRow ((centers e).getD n (0, 0))
  · rw [if_pos h]
    exact (h3 _ (h2.mp h)).symm
  · rw [if_neg h]
    by_contra h4
    exact h (h2.mpr fun h5 => h4 h5.symm)

/-! ### Evaluations for both conventions -/

/-- The number of `X` checks. -/
abbrev xCount (e : ℕ) : ℕ := 71 + e

/-- The code in the convention of the Supplemental Material (`e = 0`) or of the article (`e = 1`). -/
abbrev surfKind (e : ℕ) : Fin 143 → Bool := kindOf (xCount e) 143

abbrev surfRow (e : ℕ) : Fin 143 → Fin 12 × Fin 12 → ZMod 2 := rowsOf arrayCoding (surfRows e) 143

/-- The half of the array: the rows `r < 6` for `e = 0`, the columns `c < 6` for `e = 1`. -/
def halfTest (e q : ℕ) : Bool := bif Nat.beq e 0 then Nat.blt (Nat.div q 12) 6 else Nat.blt (Nat.mod q 12) 6

lemma surf_length (e : Fin 2) : (surfRows e).length = 143 := by revert e; decide +kernel

lemma centers_length (e : Fin 2) : (centers e).length = 143 := by revert e; decide +kernel

lemma surf_ok (e : Fin 2) : rowsOk (12 * 12) (xCount e) (columns (xCount e) (xCount e) 0 (surfRows e)) 0 (surfRows e) = true := by
  revert e; decide +kernel

lemma surf_rank (e : Fin 2) : rankN (12 * 12 + 12 * 12) (joint (12 * 12) (xCount e) 0 (surfRows e)) = 143 := by revert e; decide +kernel

lemma surf_counts (e : Fin 2) : sumMin (halfTest e) (surfRows e) 0 = 22 ∧ sumBoth (halfTest e) (surfRows e) 0 = 11 ∧
    cutOf (12 * 12) (xCount e) 143 (surfRows e) (halfTest e) = 11 := by revert e; decide +kernel

lemma surf_lt (e : Fin 2) : ∀ i < (surfRows e).length, ∀ q ∈ (surfRows e).getD i [], q < 12 * 12 := fun i hi =>
  (rowsOk_iff _ _ _ _ 0 (surf_ok e) i hi).1.1

/-- The centers in the list are the squares of the rotated patch with the color of their Pauli type. -/
lemma centers_form (e : Fin 2) : ∀ n < 143, let p := (centers e).getD n (0, 0)
    p.1 ≤ 12 ∧ p.2 ≤ 12 ∧ if xCount e ≤ n then 0 < p.1 ∧ p.1 < 12 ∧ (p.1 + p.2) % 2 ≠ e.1 else 0 < p.2 ∧ p.2 < 12 ∧ (p.1 + p.2) % 2 = e.1 := by
  revert e; decide +kernel

lemma centers_mem : (∀ (e : Fin 2) (i j : Fin 13), (0 < j.1 ∧ j.1 < 12 ∧ (i.1 + j.1) % 2 = e.1) → (i.1, j.1) ∈ (centers e).take (xCount e)) ∧
    ∀ (e : Fin 2) (i j : Fin 13), (0 < i.1 ∧ i.1 < 12 ∧ (i.1 + j.1) % 2 ≠ e.1) → (i.1, j.1) ∈ (centers e).drop (xCount e) := by
  constructor <;> decide +kernel

lemma centers_all (e : Fin 2) : ∀ i ≤ 12, ∀ j ≤ 12,
    (0 < j ∧ j < 12 ∧ (i + j) % 2 = e.1 → ∃ n < xCount e, (centers e).getD n (0, 0) = (i, j)) ∧
      (0 < i ∧ i < 12 ∧ (i + j) % 2 ≠ e.1 → ∃ n < 143, xCount e ≤ n ∧ (centers e).getD n (0, 0) = (i, j)) := by
  intro i hi j hj
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := centers_mem.1 e ⟨i, Nat.lt_succ_iff.mpr hi⟩ ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨h1, h2, h3⟩
    obtain ⟨n, hn, h5⟩ := List.mem_iff_getElem.mp h4
    have h6 : n < xCount e := lt_of_lt_of_le hn (List.length_take_le _ _)
    have h7 : n < (centers e).length := lt_of_lt_of_le hn (List.length_take_le' _ _)
    refine ⟨n, h6, ?_⟩
    rw [List.getD_eq_getElem _ _ h7, ← h5, List.getElem_take]
  · rintro ⟨h1, h2, h3⟩
    have h4 := centers_mem.2 e ⟨i, Nat.lt_succ_iff.mpr hi⟩ ⟨j, Nat.lt_succ_iff.mpr hj⟩ ⟨h1, h2, h3⟩
    obtain ⟨n, hn, h5⟩ := List.mem_iff_getElem.mp h4
    have h7 : xCount e + n < (centers e).length := by
      rw [List.length_drop] at hn
      omega
    refine ⟨xCount e + n, by rw [centers_length] at h7; exact h7, Nat.le_add_right _ _, ?_⟩
    rw [List.getD_eq_getElem _ _ h7, ← h5, List.getElem_drop]

/-- **Both conventions are rotated patches.** -/
theorem surf_squares (e : Fin 2) : Squares 12 12 (1 - e.1) (surfKind e) (surfRow e) where
  color := by omega
  commuting := lists_commuting arrayCoding (surf_length e) (by revert e; decide) (surf_ok e)
  indep := fun σ => (lists_rank arrayCoding (by decide) (surf_length e) (surf_lt e) (surf_rank e) σ).2.2 rfl
  count := rfl
  z_all := fun i j h0 h1 h2 h3 => by
    obtain ⟨n, h4, h5, h6⟩ := (centers_all e i h1.le j h2).2 ⟨h0, h1, by omega⟩
    refine ⟨⟨n, h4⟩, Nat.ble_eq_true_of_le h5, ?_⟩
    refine (row_square (e := e.1) (n := n) (by rw [centers_length]; exact h4) (by rw [h6]; exact Nat.lt_succ_iff.mpr h2) 143 h4).trans ?_
    rw [h6]
  x_all := fun i j h0 h1 h2 h3 => by
    obtain ⟨n, h4, h6⟩ := (centers_all e i h2 j h1.le).1 ⟨h0, h1, by omega⟩
    have h5 : n < 143 := by unfold xCount at h4; omega
    refine ⟨⟨n, h5⟩, Bool.eq_false_iff.mpr fun h => absurd (Nat.le_of_ble_eq_true h) (not_le.mpr h4), ?_⟩
    refine (row_square (e := e.1) (n := n) (by rw [centers_length]; exact h5) (by rw [h6]; exact h1.trans (by decide)) 143 h5).trans ?_
    rw [h6]
  z_form := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := centers_form e a.1 a.2
    rw [if_pos (Nat.le_of_ble_eq_true ha)] at h3
    exact ⟨_, _, h3.1, h3.2.1, row_square (by rw [centers_length]; exact a.2) (Nat.lt_succ_iff.mpr h2) 143 a.2⟩
  x_form := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := centers_form e a.1 a.2
    rw [if_neg fun h => absurd (Nat.ble_eq_true_of_le h) (Bool.eq_false_iff.mp ha)] at h3
    exact ⟨_, _, h3.1, h3.2.1, row_square (by rw [centers_length]; exact a.2) (Nat.lt_succ_iff.mpr h2) 143 a.2⟩

/-- The distance is 12 in both conventions. -/
theorem surf_distance (e : Fin 2) (σ : Fin 143 → ZMod 2) : (cssCode (surfKind e) (surfRow e) σ).distance = 12 :=
  (surf_squares e).distance (by decide) (by decide) σ

/-- The number of independent stabilizers is 143, so there is one logical qubit. -/
theorem surf_dim (e : Fin 2) (σ : Fin 143 → ZMod 2) : Module.finrank (ZMod 2) (cssCode (surfKind e) (surfRow e) σ).space = 143 ∧
    (cssCode (surfKind e) (surfRow e) σ).k = 1 := by
  obtain ⟨h1, h2, -⟩ := lists_rank arrayCoding (by decide) (surf_length e) (surf_lt e) (surf_rank e) σ
  exact ⟨h1, h2⟩

/-- **The three circuits in both conventions** need 22, 11 and 11 Bell pairs. -/
theorem surf_circuits (e : Fin 2) : ThreeCircuits (surfKind e) (surfRow e) (region arrayCoding (halfTest e)) 22 11 11 :=
  three_circuits arrayCoding (by decide) (surf_length e) (by revert e; decide) (surf_ok e) (surf_rank e) (halfTest e) (surf_counts e).1 (surf_counts e).2.1
    (surf_counts e).2.2

lemma half_region : region arrayCoding (halfTest 0) = (univ.filter fun d : Fin 12 × Fin 12 => d.1.1 < 6) ∧
    region arrayCoding (halfTest 1) = univ.filter fun d : Fin 12 × Fin 12 => d.2.1 < 6 := by
  constructor <;> decide +kernel

/-- **The ranks in the convention of the Supplemental Material**: `71` and `72` for the two types, and `38 + 39 = 77` on either half. -/
theorem surf_ranks : Ranks (surfKind 0) (surfRow 0) (region arrayCoding (halfTest 0)) 71 38 38 72 39 39 :=
  ranks_of_lists arrayCoding (by decide) (surf_length 0) (halfTest 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **The checks on both sides** in the convention of the Supplemental Material: exactly the checks whose center is on the line `i = 6`.
They are five `X` checks and six `Z` checks, and each has two data qubits on each side. -/
theorem surf_crossing : (∀ j : Fin 143, ((suppOf (surfRow 0) j ∩ univ.filter fun d => d.1.1 < 6).Nonempty ∧
      (suppOf (surfRow 0) j \ univ.filter fun d => d.1.1 < 6).Nonempty) ↔ ((centers 0).getD j.1 (0, 0)).1 = 6) ∧
    (∀ j : Fin 143, ((centers 0).getD j.1 (0, 0)).1 = 6 → (suppOf (surfRow 0) j ∩ univ.filter fun d => d.1.1 < 6).card = 2 ∧
      (suppOf (surfRow 0) j \ univ.filter fun d => d.1.1 < 6).card = 2) ∧
    (univ.filter fun j : Fin 143 => surfKind 0 j = false ∧ ((centers 0).getD j.1 (0, 0)).1 = 6).card = 5 ∧
    (univ.filter fun j : Fin 143 => surfKind 0 j = true ∧ ((centers 0).getD j.1 (0, 0)).1 = 6).card = 6 := by
  have hok : ∀ j : Fin 143, (∀ q ∈ (surfRows 0).getD j.1 [], q < 12 * 12) ∧ ((surfRows 0).getD j.1 []).Nodup := fun j =>
    (rowsOk_iff _ _ _ _ 0 (surf_ok 0) j.1 (lt_of_lt_of_eq j.2 (surf_length 0).symm)).1
  have hin : ∀ j : Fin 143, (suppOf (surfRow 0) j ∩ univ.filter fun d => d.1.1 < 6).card = cnt (halfTest 0) ((surfRows 0).getD j.1 []) := fun j => by
    rw [← half_region.1]
    exact card_in arrayCoding (hok j) _
  have hout : ∀ j : Fin 143, (suppOf (surfRow 0) j \ univ.filter fun d => d.1.1 < 6).card =
      ((surfRows 0).getD j.1 []).length - cnt (halfTest 0) ((surfRows 0).getD j.1 []) := fun j => by
    rw [← half_region.1]
    exact card_out arrayCoding (hok j) _
  have key : ∀ j : Fin 143, let l := (surfRows 0).getD j.1 []
      ((0 < cnt (halfTest 0) l ∧ 0 < l.length - cnt (halfTest 0) l) ↔ ((centers 0).getD j.1 (0, 0)).1 = 6) ∧
        (((centers 0).getD j.1 (0, 0)).1 = 6 → cnt (halfTest 0) l = 2 ∧ l.length - cnt (halfTest 0) l = 2) := by decide +kernel
  refine ⟨fun j => ?_, fun j hj => ?_, by decide +kernel, by decide +kernel⟩
  · rw [← card_pos, ← card_pos, hin, hout]
    exact (key j).1
  · rw [hin, hout]
    exact (key j).2 hj

/-! ### The patch of the article -/

/-- The three circuits do not depend on the order of the checks. -/
theorem three_reindex {D : Type} [Fintype D] [DecidableEq D] {r r' : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {U : Finset D} {a b c : ℕ}
    (hC : ∀ σ, (cssCode kind H σ).Commuting) (hne : ∀ j, (suppOf H j).Nonempty)
    (ha : ∑ j, min (suppOf H j ∩ U).card (suppOf H j \ U).card = a)
    (hb : (univ.filter fun j => (suppOf H j ∩ U).Nonempty ∧ (suppOf H j \ U).Nonempty).card = b)
    (hc : ∀ σ, chi (cssCode kind H σ).space (U : Set D) = c) (e : Fin r' ≃ Fin r) {kind' : Fin r' → Bool} {H' : Fin r' → D → ZMod 2}
    (hk : ∀ j, kind' j = kind (e j)) (hH : ∀ j, H' j = H (e j)) : ThreeCircuits kind' H' U a b c := by
  obtain rfl : kind' = fun j => kind (e j) := funext hk
  obtain rfl : H' = fun j => H (e j) := funext hH
  refine three_of_counts (fun σ i j => hC (fun j => σ (e.symm j)) (e i) (e j)) (fun j => hne (e j)) ?_ ?_ fun σ => ?_
  · rw [← ha]
    exact Equiv.sum_comp e fun j => min (suppOf H j ∩ U).card (suppOf H j \ U).card
  · rw [← hb]
    refine card_bij (fun j _ => e j) (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩) (fun i _ j _ h => e.injective h) fun j hj => ?_
    refine ⟨e.symm j, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply j⟩
    have h1 := (mem_filter.mp hj).2
    change (suppOf H (e (e.symm j)) ∩ U).Nonempty ∧ (suppOf H (e (e.symm j)) \ U).Nonempty
    rwa [e.apply_symm_apply]
  · rw [← hc 0]
    have key : ∀ i : Fin r, (cssCode (fun j => kind (e j)) (fun j => H (e j)) σ).bin (e.symm i) = (cssCode kind H 0).bin i := fun i => by
      funext c
      change (if c.2 = (bif kind (e (e.symm i)) then 1 else 0) then H (e (e.symm i)) c.1 else 0) = _
      rw [e.apply_symm_apply]
      rfl
    congr 1
    unfold PauliList.space
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, key j⟩

/-- The numbers of data qubits on both sides from the lists. -/
lemma list_counts {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} (cd : Coding D n) {L : List (List ℕ)} {r : ℕ} (hr : L.length = r)
    (hL : ∀ i < L.length, (∀ q ∈ L.getD i [], q < n) ∧ (L.getD i []).Nodup) (f : ℕ → Bool) :
    ∑ j, min (suppOf (rowsOf cd L r) j ∩ region cd f).card (suppOf (rowsOf cd L r) j \ region cd f).card = sumMin f L 0 := by
  rw [sumMin_eq, zero_add, hr, ← Fin.sum_univ_eq_sum_range fun i => min (cnt f (L.getD i [])) ((L.getD i []).length - cnt f (L.getD i []))]
  refine sum_congr rfl fun j _ => ?_
  rw [card_in cd (hL j.1 (hr ▸ j.2)), card_out cd (hL j.1 (hr ▸ j.2))]

/-- The squares of the list for the article as squares of the patch. -/
def cellAt (n : Fin 143) : Cell 12 12 :=
  ⟨(Fin.ofNat 13 ((centers 1).getD n.1 (0, 0)).1, Fin.ofNat 13 ((centers 1).getD n.1 (0, 0)).2), by
    have h : ∀ n : Fin 143, Kept 12 12 (Fin.ofNat 13 ((centers 1).getD n.1 (0, 0)).1).1 (Fin.ofNat 13 ((centers 1).getD n.1 (0, 0)).2).1 := by decide +kernel
    exact h n⟩

lemma centers_injective (e : Fin 2) : ∀ n m : Fin 143, (centers e).getD n.1 (0, 0) = (centers e).getD m.1 (0, 0) → n = m := by
  revert e
  decide +kernel

lemma cellAt_fst (n : Fin 143) : (cellAt n).1.1.1 = ((centers 1).getD n.1 (0, 0)).1 := by
  have h := (centers_form 1 n.1 n.2).1
  exact Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr h)

lemma cellAt_snd (n : Fin 143) : (cellAt n).1.2.1 = ((centers 1).getD n.1 (0, 0)).2 := by
  have h := (centers_form 1 n.1 n.2).2.1
  exact Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr h)

lemma cellAt_bijective : Function.Bijective cellAt := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun n m h => centers_injective 1 n m ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · exact (cellAt_fst n).symm.trans ((congrArg (fun p : Cell 12 12 => p.1.1.1) h).trans (cellAt_fst m))
    · exact (cellAt_snd n).symm.trans ((congrArg (fun p : Cell 12 12 => p.1.2.1) h).trans (cellAt_snd m))
  · have h := card_cell (h := 12) (w := 12) (by decide) (by decide)
    rw [Fintype.card_fin]
    omega

/-- The order of the checks of the patch of the article in the list. -/
noncomputable def patchOrder : Fin (Fintype.card (Cell 12 12)) ≃ Fin 143 := (patchCell 12 12).trans (Equiv.ofBijective cellAt cellAt_bijective).symm

lemma patchOrder_cell (a : Fin (Fintype.card (Cell 12 12))) : cellAt (patchOrder a) = patchCell 12 12 a :=
  (Equiv.ofBijective cellAt cellAt_bijective).apply_symm_apply (patchCell 12 12 a)

lemma patchOrder_kind (a : Fin (Fintype.card (Cell 12 12))) : patchKind 12 12 a = surfKind 1 (patchOrder a) := by
  unfold patchKind
  rw [← patchOrder_cell a]
  have h : ∀ n : Fin 143, decide (((cellAt n).1.1 + (cellAt n).1.2 : ℕ) % 2 = 0) = surfKind 1 n := by
    intro n
    rw [cellAt_fst, cellAt_snd]
    revert n
    decide +kernel
  exact h _

lemma patchOrder_row (a : Fin (Fintype.card (Cell 12 12))) : patchRow 12 12 a = surfRow 1 (patchOrder a) := by
  have h1 := row_square (e := 1) (n := (patchOrder a).1) (by rw [show (centers 1).length = 143 from centers_length 1]; exact (patchOrder a).2)
    (Nat.lt_succ_iff.mpr (centers_form 1 _ (patchOrder a).2).2.1) 143 (patchOrder a).2
  refine Eq.trans ?_ h1.symm
  funext d
  unfold patchRow square
  rw [← patchOrder_cell a, cellAt_fst, cellAt_snd]

/-- **The surface-code row of the table**: the rotated surface code of the article on a `12 × 12` array, divided into the columns `c < 6` and
`c ≥ 6` with 72 data qubits each, has 144 data qubits, one logical qubit and distance 12, and its three circuits need 22, 11 and 11 Bell
pairs. -/
theorem surface_circuits : ThreeCircuits (patchKind 12 12) (patchRow 12 12) (univ.filter fun d => d.2.1 < 6) 22 11 11 ∧
    (univ.filter fun d : Fin 12 × Fin 12 => d.2.1 < 6).card = 72 ∧ (univ.filter fun d : Fin 12 × Fin 12 => d.2.1 < 6)ᶜ.card = 72 ∧
    Fintype.card (Fin 12 × Fin 12) = 144 ∧ ∀ σ, (patch 12 12 σ).Indep ∧ (patch 12 12 σ).k = 1 ∧ (patch 12 12 σ).distance = 12 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by simp, fun σ => ⟨patch_indep (by decide) (by decide) σ, patch_logical (by decide) (by decide) σ,
    patch_distance (by decide) (by decide) σ⟩⟩
  have h := surf_circuits 1
  have hr : region arrayCoding (halfTest (1 : Fin 2)) = univ.filter fun d : Fin 12 × Fin 12 => d.2.1 < 6 := half_region.2
  rw [hr] at h
  refine three_reindex h.commuting (fun j => ?_) ?_ (h.given 0).2.1 h.minimum patchOrder patchOrder_kind patchOrder_row
  · by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h1 := (surf_squares 1).indep 0
    refine h1.ne_zero j ?_
    funext c
    change (if c.2 = _ then surfRow 1 j c.1 else 0) = 0
    have h2 : surfRow 1 j c.1 = 0 := by
      by_contra h3
      exact eq_empty_iff_forall_notMem.mp hcon c.1 (mem_filter.mpr ⟨mem_univ _, h3⟩)
    rw [h2, ite_self]
  · rw [← hr]
    exact (list_counts arrayCoding (surf_length 1) (fun i hi => (rowsOk_iff _ _ _ _ 0 (surf_ok 1) i hi).1) _).trans (surf_counts 1).1

/-! ### The quarter turn -/

/-- The quarter turn of the array. -/
def turn (d : Fin 12 × Fin 12) : Fin 12 × Fin 12 := (d.2, d.1.rev)

/-- **The two conventions differ by a quarter turn and the exchange of `X` and `Z`.**  The turn maps the support of every check of the article
to that of a check of the other type in the Supplemental Material, every check there occurs exactly once, and the columns `c < 6` become the
rows `r < 6`. -/
theorem quarter_turn : (∃ e : Fin 143 ≃ Fin 143, ∀ j, surfKind 0 (e j) = !surfKind 1 j ∧ ∀ d, surfRow 0 (e j) (turn d) = surfRow 1 j d) ∧
    ∀ d : Fin 12 × Fin 12, (turn d).1.1 < 6 ↔ d.2.1 < 6 := by
  refine ⟨?_, fun d => Iff.rfl⟩
  have h1 : ∀ j : Fin 143, ∃ k : Fin 143, (centers 0).getD k.1 (0, 0) = (((centers 1).getD j.1 (0, 0)).2, 12 - ((centers 1).getD j.1 (0, 0)).1) ∧
      surfKind 0 k = !surfKind 1 j := by decide +kernel
  choose f hf1 hf2 using h1
  have hinj : Function.Injective f := by
    intro j j' h
    have h2 := hf1 j
    rw [h, hf1 j'] at h2
    have h3 : ((centers 1).getD j.1 (0, 0)).1 ≤ 12 := (centers_form 1 j.1 j.2).1
    have h4 : ((centers 1).getD j'.1 (0, 0)).1 ≤ 12 := (centers_form 1 j'.1 j'.2).1
    have h5 := congrArg Prod.fst h2
    have h6 := congrArg Prod.snd h2
    dsimp only at h5 h6
    refine centers_injective 1 j j' (Prod.ext ?_ h5.symm)
    change ((centers 1).getD j.1 (0, 0)).1 = ((centers 1).getD j'.1 (0, 0)).1
    omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun j => ⟨hf2 j, fun d => ?_⟩⟩
  have h2 := row_square (e := 0) (n := (f j).1) (by rw [show (centers 0).length = 143 from centers_length 0]; exact (f j).2)
    (Nat.lt_succ_iff.mpr (centers_form 0 _ (f j).2).2.1) 143 (f j).2
  have h3 := row_square (e := 1) (n := j.1) (by rw [show (centers 1).length = 143 from centers_length 1]; exact j.2)
    (Nat.lt_succ_iff.mpr (centers_form 1 _ j.2).2.1) 143 j.2
  refine (congrFun h2 (turn d)).trans (Eq.trans ?_ (congrFun h3 d).symm)
  rw [hf1 j]
  have h4 : ((centers 1).getD j.1 (0, 0)).1 ≤ 12 := (centers_form 1 j.1 j.2).1
  unfold square corner turn
  change (if d.2.1 = _ ∨ d.2.1 + 1 = _ then (1 : ZMod 2) else 0) * (if (d.1.rev).1 = 12 - _ ∨ (d.1.rev).1 + 1 = 12 - _ then 1 else 0) = _
  rw [mul_comm]
  refine congrArg₂ (· * ·) (if_congr ?_ rfl rfl) rfl
  rw [Fin.val_rev]
  have h5 := d.1.2
  omega

end C3.Surface
