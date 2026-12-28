import C3.New.CssCut
import C3.New.TableCodes

/-!
# The gross and the two-gross code in Table I

The data qubits of a bivariate bicycle code form two blocks, each arranged on an `l × m` torus, and the qubit `(s, i, j)` has the number
`l m s + m i + j`.  With polynomials `A` and `B` in the shifts `x`, `y` of the two coordinates, the check matrices are
`H_X = (A | B)` and `H_Z = (Bᵀ | Aᵀ)`, and the check in the cell `(i, j)` has the row index `m i + j`.

* `torus_matrix`: the lists of supports are these matrices.
* `gross_circuits`, `two_gross_circuits`: the rows of Table I for the halves `i < 6` and `i ≥ 6` of the two tori.
* `gross_ranks`, `two_gross_ranks`: the ranks of the check matrices and of their restrictions.
* `first_coordinate`: a check qubit on the side given by the first coordinate of its row is at a side with at least half of the support.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

/-! ### Bivariate bicycle codes with row index `m i + j` -/

/-- The numbers of the data qubits of the check in the cell `g = m i + j`: positive shifts for an `X` check, negative shifts for a `Z`
check. -/
def cellRow (l m : ℕ) (A B : List (ℕ × ℕ)) (z : Bool) (g : ℕ) : List ℕ :=
  bif z then
    (B.map fun t => (g / m + (l - t.1)) % l * m + (g % m + (m - t.2)) % m) ++
      A.map fun t => l * m + ((g / m + (l - t.1)) % l * m + (g % m + (m - t.2)) % m)
  else
    (A.map fun t => (g / m + t.1) % l * m + (g % m + t.2) % m) ++ B.map fun t => l * m + ((g / m + t.1) % l * m + (g % m + t.2) % m)

/-- All checks, first the `X` checks and then the `Z` checks, in the order of the row index. -/
def torusRows (l m : ℕ) (A B : List (ℕ × ℕ)) : List (List ℕ) :=
  ((List.range (l * m)).map (cellRow l m A B false)) ++ (List.range (l * m)).map (cellRow l m A B true)

/-- The data qubits: the block and the cell of the torus. -/
abbrev TorusD (l m : ℕ) := Fin 2 × Fin l × Fin m

/-- The numbering of the data qubits. -/
def torusCoding (l m : ℕ) [NeZero l] [NeZero m] : Coding (TorusD l m) (2 * (l * m)) :=
  prodCoding (finCoding 2) (prodCoding (finCoding l) (finCoding m))

lemma torus_enc (l m : ℕ) [NeZero l] [NeZero m] (s : Fin 2) (i : Fin l) (j : Fin m) :
    (torusCoding l m).enc (s, i, j) = s.1 * (l * m) + (i.1 * m + j.1) := rfl

section Polynomials

variable {l m : ℕ} [NeZero l] [NeZero m]

/-- The cell that the monomial `x^a y^b` assigns to a cell. -/
def shiftBy (t : ℕ × ℕ) (g : Fin l × Fin m) : Fin l × Fin m := (Fin.ofNat l (g.1.1 + t.1), Fin.ofNat m (g.2.1 + t.2))

/-- The matrix of a polynomial in the shifts `x` and `y`. -/
def polyMatrix (A : List (ℕ × ℕ)) : Matrix (Fin l × Fin m) (Fin l × Fin m) (ZMod 2) :=
  Matrix.of fun g q => (A.map fun t => if q = shiftBy t g then 1 else 0).sum

/-- The row index of the check of type `z` in the cell `g`. -/
def rowIndex (z : Bool) (g : Fin l × Fin m) : Fin (2 * (l * m)) :=
  ⟨(bif z then l * m else 0) + (g.1.1 * m + g.2.1), by
    have h1 := (prodCoding (finCoding l) (finCoding m)).enc_lt g
    change g.1.1 * m + g.2.1 < l * m at h1
    cases z
    · change 0 + (g.1.1 * m + g.2.1) < 2 * (l * m)
      omega
    · change l * m + (g.1.1 * m + g.2.1) < 2 * (l * m)
      omega⟩

lemma torusRows_length (A B : List (ℕ × ℕ)) : (torusRows l m A B).length = 2 * (l * m) := by
  unfold torusRows
  rw [List.length_append, List.length_map, List.length_map, List.length_range]
  ring

lemma torusRows_at (A B : List (ℕ × ℕ)) (z : Bool) (g : Fin l × Fin m) :
    (torusRows l m A B).getD (rowIndex z g).1 [] = cellRow l m A B z (g.1.1 * m + g.2.1) := by
  have h1 := (prodCoding (finCoding l) (finCoding m)).enc_lt g
  change g.1.1 * m + g.2.1 < l * m at h1
  have hk : ∀ y : Bool, ((List.range (l * m)).map (cellRow l m A B y)).getD (g.1.1 * m + g.2.1) [] =
      cellRow l m A B y (g.1.1 * m + g.2.1) := fun y => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact h1), Option.getD_some,
      List.getElem_map, List.getElem_range]
  unfold torusRows rowIndex
  cases z
  · simp only [cond_false, zero_add]
    rw [List.getD_append _ _ _ _ (by rw [List.length_map, List.length_range]; exact h1), hk]
  · simp only [cond_true]
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, List.length_range]; omega), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, hk]

lemma cell_div (g : Fin l × Fin m) : (g.1.1 * m + g.2.1) / m = g.1.1 ∧ (g.1.1 * m + g.2.1) % m = g.2.1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt g.2.2, Nat.add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt g.2.2]

lemma cell_inj {i j i' j' : ℕ} (hj : j < m) (hj' : j' < m) (h : i * m + j = i' * m + j') : i = i' ∧ j = j' := by
  have hm : 0 < m := by omega
  have h1 := congrArg (· / m) h
  have h2 := congrArg (· % m) h
  simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj,
    Nat.mod_eq_of_lt hj'] at h1 h2
  exact ⟨h1, h2⟩

/-- The sum over the monomials is one exactly if one of them takes `g` to `q`, since different monomials give different cells. -/
lemma poly_entry {A : List (ℕ × ℕ)} (hA : A.Nodup) (hlt : ∀ t ∈ A, t.1 < l ∧ t.2 < m) (g q : Fin l × Fin m) :
    polyMatrix A g q = if ∃ t ∈ A, q = shiftBy t g then 1 else 0 := by
  have hinj : ∀ t ∈ A, ∀ t' ∈ A, shiftBy t g = shiftBy t' g → t = t' := by
    intro t ht t' ht' h
    have h1 := congrArg (fun q : Fin l × Fin m => q.1.1) h
    have h2 := congrArg (fun q : Fin l × Fin m => q.2.1) h
    change (g.1.1 + t.1) % l = (g.1.1 + t'.1) % l at h1
    change (g.2.1 + t.2) % m = (g.2.1 + t'.2) % m at h2
    have h3 : t.1 ≡ t'.1 [MOD l] := Nat.ModEq.add_left_cancel' _ h1
    have h4 : t.2 ≡ t'.2 [MOD m] := Nat.ModEq.add_left_cancel' _ h2
    exact Prod.ext (Nat.ModEq.eq_of_lt_of_lt h3 (hlt t ht).1 (hlt t' ht').1) (Nat.ModEq.eq_of_lt_of_lt h4 (hlt t ht).2 (hlt t' ht').2)
  change (A.map fun t => if q = shiftBy t g then (1 : ZMod 2) else 0).sum = _
  rw [← List.sum_toFinset _ hA]
  by_cases h : ∃ t ∈ A, q = shiftBy t g
  · obtain ⟨t, ht, hq⟩ := h
    rw [if_pos ⟨t, ht, hq⟩, Finset.sum_eq_single t]
    · rw [if_pos hq]
    · intro t' ht' hne
      rw [if_neg fun h1 => hne (hinj t' (List.mem_toFinset.mp ht') t ht (h1.symm.trans hq))]
    · exact fun h1 => absurd (List.mem_toFinset.mpr ht) h1
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t ht => if_neg fun h1 => h ⟨t, List.mem_toFinset.mp ht, h1⟩

/-- A shift by `x^a y^b` in the numbering of the cells. -/
lemma shift_number (t : ℕ × ℕ) (g q : Fin l × Fin m) :
    q.1.1 * m + q.2.1 = (g.1.1 + t.1) % l * m + (g.2.1 + t.2) % m ↔ q = shiftBy t g := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := cell_inj q.2.2 (Nat.mod_lt _ hm) h
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · rintro rfl
    rfl

lemma shift_back (t : ℕ × ℕ) (ht : t.1 < l ∧ t.2 < m) (g q : Fin l × Fin m) :
    q.1.1 * m + q.2.1 = (g.1.1 + (l - t.1)) % l * m + (g.2.1 + (m - t.2)) % m ↔ g = shiftBy t q := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have key : ∀ (l a i i' : ℕ), a < l → i < l → i' < l → (i' = (i + (l - a)) % l ↔ i = (i' + a) % l) := by
    intro l a i i' ha hi hi'
    rcases Nat.lt_or_ge (i + (l - a)) l with h1 | h1 <;> rcases Nat.lt_or_ge (i' + a) l with h2 | h2
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : i + (l - a) - l < l), Nat.mod_eq_of_lt h2]
      omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : i + (l - a) - l < l), Nat.mod_eq_sub_mod h2,
        Nat.mod_eq_of_lt (by omega : i' + a - l < l)]
      omega
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := cell_inj q.2.2 (Nat.mod_lt _ hm) h
    exact Prod.ext (Fin.ext ((key l t.1 _ _ ht.1 g.1.2 q.1.2).mp h1)) (Fin.ext ((key m t.2 _ _ ht.2 g.2.2 q.2.2).mp h2))
  · intro h
    have h1 := congrArg (fun q : Fin l × Fin m => q.1.1) h
    have h2 := congrArg (fun q : Fin l × Fin m => q.2.1) h
    rw [(key l t.1 _ _ ht.1 g.1.2 q.1.2).mpr h1, (key m t.2 _ _ ht.2 g.2.2 q.2.2).mpr h2]

/-- **The lists are the check matrices `H_X = (A | B)` and `H_Z = (Bᵀ | Aᵀ)`.** -/
theorem torus_matrix {A B : List (ℕ × ℕ)} (hA : A.Nodup) (hA' : ∀ t ∈ A, t.1 < l ∧ t.2 < m) (hB : B.Nodup)
    (hB' : ∀ t ∈ B, t.1 < l ∧ t.2 < m) (g q : Fin l × Fin m) :
    rowsOf (torusCoding l m) (torusRows l m A B) (2 * (l * m)) (rowIndex false g) (0, q) = polyMatrix A g q ∧
    rowsOf (torusCoding l m) (torusRows l m A B) (2 * (l * m)) (rowIndex false g) (1, q) = polyMatrix B g q ∧
    rowsOf (torusCoding l m) (torusRows l m A B) (2 * (l * m)) (rowIndex true g) (0, q) = (polyMatrix B)ᵀ g q ∧
    rowsOf (torusCoding l m) (torusRows l m A B) (2 * (l * m)) (rowIndex true g) (1, q) = (polyMatrix A)ᵀ g q := by
  have hlt := (prodCoding (finCoding l) (finCoding m)).enc_lt q
  change q.1.1 * m + q.2.1 < l * m at hlt
  have e0 : (torusCoding l m).enc (0, q) = q.1.1 * m + q.2.1 := by
    change 0 * (l * m) + (q.1.1 * m + q.2.1) = _
    omega
  have e1 : (torusCoding l m).enc (1, q) = l * m + (q.1.1 * m + q.2.1) := by
    change 1 * (l * m) + (q.1.1 * m + q.2.1) = _
    omega
  obtain ⟨d1, d2⟩ := cell_div g
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hsm : ∀ a b : ℕ, a % l * m + b % m < l * m := fun a b => by
    have h1 : (a % l + 1) * m ≤ l * m := Nat.mul_le_mul_right _ (Nat.mod_lt _ hl)
    have h2 := Nat.mod_lt b hm
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  unfold rowsOf
  simp only [torusRows_at, e0, e1]
  rw [poly_entry hA hA', poly_entry hB hB', Matrix.transpose_apply, Matrix.transpose_apply, poly_entry hB hB', poly_entry hA hA']
  unfold cellRow
  rw [d1, d2]
  simp only [cond_false, cond_true, List.mem_append, List.mem_map]
  refine ⟨if_congr ?_ rfl rfl, if_congr ?_ rfl rfl, if_congr ?_ rfl rfl, if_congr ?_ rfl rfl⟩
  · constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, ht, (shift_number t g q).mp h.symm⟩
      · have := hsm (g.1.1 + t.1) (g.2.1 + t.2)
        omega
    · rintro ⟨t, ht, h⟩
      exact Or.inl ⟨t, ht, ((shift_number t g q).mpr h).symm⟩
  · constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · have := hsm (g.1.1 + t.1) (g.2.1 + t.2)
        omega
      · exact ⟨t, ht, (shift_number t g q).mp (Nat.add_left_cancel h).symm⟩
    · rintro ⟨t, ht, h⟩
      exact Or.inr ⟨t, ht, congrArg (l * m + ·) ((shift_number t g q).mpr h).symm⟩
  · constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, ht, (shift_back t (hB' t ht) g q).mp h.symm⟩
      · have := hsm (g.1.1 + (l - t.1)) (g.2.1 + (m - t.2))
        omega
    · rintro ⟨t, ht, h⟩
      exact Or.inl ⟨t, ht, ((shift_back t (hB' t ht) g q).mpr h).symm⟩
  · constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · have := hsm (g.1.1 + (l - t.1)) (g.2.1 + (m - t.2))
        omega
      · exact ⟨t, ht, (shift_back t (hA' t ht) g q).mp (Nat.add_left_cancel h).symm⟩
    · rintro ⟨t, ht, h⟩
      exact Or.inr ⟨t, ht, congrArg (l * m + ·) ((shift_back t (hA' t ht) g q).mpr h).symm⟩

/-- The data qubits of both blocks with `i < h`, in terms of the numbers. -/
def leftHalf (l m h : ℕ) : ℕ → Bool := fun q => Nat.blt (Nat.div (Nat.mod q (Nat.mul l m)) m) h

lemma mem_leftHalf {h : ℕ} (s : Fin 2) (i : Fin l) (j : Fin m) :
    (s, i, j) ∈ region (torusCoding l m) (leftHalf l m h) ↔ i.1 < h := by
  have hlt := (prodCoding (finCoding l) (finCoding m)).enc_lt (i, j)
  change i.1 * m + j.1 < l * m at hlt
  unfold region
  rw [mem_filter, and_iff_right (mem_univ _), torus_enc]
  unfold leftHalf
  change Nat.blt ((s.1 * (l * m) + (i.1 * m + j.1)) % (l * m) / m) h = true ↔ _
  rw [mul_comm s.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, (cell_div (i, j)).1]
  exact ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩

end Polynomials

/-! ### The two codes -/

/-- The exponents of `A = x³ + y² + y⁷` for the two-gross code. -/
def polyA2 : List (ℕ × ℕ) := [(3, 0), (0, 2), (0, 7)]

/-- The checks of the gross code, with `A = x³ + y + y²` and `B = y³ + x + x²` on the `12 × 6` torus. -/
def grossRows : List (List ℕ) := torusRows 12 6 polyA polyB

/-- The checks of the two-gross code, with `A = x³ + y² + y⁷` and `B = y³ + x + x²` on the `12 × 12` torus. -/
def twoGrossRows : List (List ℕ) := torusRows 12 12 polyA2 polyB

/-- The numbers of data qubits and of checks of the gross code. -/
abbrev grossC := torusCoding 12 6

/-- The numbers of data qubits and of checks of the two-gross code. -/
abbrev twoGrossC := torusCoding 12 12

/-- The check matrix of the gross code. -/
abbrev grossH : Fin 144 → TorusD 12 6 → ZMod 2 := rowsOf grossC grossRows 144

/-- The check matrix of the two-gross code. -/
abbrev twoGrossH : Fin 288 → TorusD 12 12 → ZMod 2 := rowsOf twoGrossC twoGrossRows 288

/-- The half `i < 6` of the gross code. -/
abbrev grossU : Finset (TorusD 12 6) := region grossC (leftHalf 12 6 6)

/-- The half `i < 6` of the two-gross code. -/
abbrev twoGrossU : Finset (TorusD 12 12) := region twoGrossC (leftHalf 12 12 6)

theorem gross_rank_all : rankN (144 + 144) (joint 144 72 0 grossRows) = 132 := by decide +kernel

theorem two_gross_rank_all : rankN (288 + 288) (joint 288 144 0 twoGrossRows) = 276 := by decide +kernel

/-- **Table I, second row**: the gross code and the two halves of the torus need 144, 72, and 60 Bell pairs in the three circuits. -/
theorem gross_circuits : ThreeCircuits (kindOf 72 144) grossH grossU 144 72 60 :=
  three_circuits grossC (by decide) (by decide +kernel) (by decide) (by decide +kernel) gross_rank_all (leftHalf 12 6 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Table I, third row**: the two-gross code and the two halves of the torus need 288, 144, and 132 Bell pairs. -/
theorem two_gross_circuits : ThreeCircuits (kindOf 144 288) twoGrossH twoGrossU 288 144 132 :=
  three_circuits twoGrossC (by decide) (by decide +kernel) (by decide) (by decide +kernel) two_gross_rank_all (leftHalf 12 12 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The dimension of the stabilizer group of the gross code and the number of logical qubits. -/
theorem gross_dim (σ : Fin 144 → ZMod 2) : Module.finrank (ZMod 2) (cssCode (kindOf 72 144) grossH σ).space = 132 ∧
    (cssCode (kindOf 72 144) grossH σ).k = 12 := by
  have h := lists_rank grossC (r := 144) (by decide) (by decide +kernel)
    (fun i hi => ((rowsOk_iff 144 72 _ grossRows 0 (by decide +kernel : rowsOk 144 72 (columns 72 72 0 grossRows) 0 grossRows = true) i hi).1).1)
    gross_rank_all σ
  exact ⟨h.1, h.2.1⟩

/-- The dimension of the stabilizer group of the two-gross code and the number of logical qubits. -/
theorem two_gross_dim (σ : Fin 288 → ZMod 2) : Module.finrank (ZMod 2) (cssCode (kindOf 144 288) twoGrossH σ).space = 276 ∧
    (cssCode (kindOf 144 288) twoGrossH σ).k = 12 := by
  have h := lists_rank twoGrossC (r := 288) (by decide) (by decide +kernel)
    (fun i hi => ((rowsOk_iff 288 144 _ twoGrossRows 0
      (by decide +kernel : rowsOk 288 144 (columns 144 144 0 twoGrossRows) 0 twoGrossRows = true) i hi).1).1)
    two_gross_rank_all σ
  exact ⟨h.1, h.2.1⟩

/-- **The ranks for the gross code**: 66 for each check matrix and 48 for each restriction to one half. -/
theorem gross_ranks : Ranks (kindOf 72 144) grossH grossU 66 48 48 66 48 48 :=
  ranks_of_lists grossC (by decide) (by decide +kernel) (leftHalf 12 6 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The ranks for the two-gross code**: 138 for each check matrix and 102 for each restriction to one half. -/
theorem two_gross_ranks : Ranks (kindOf 144 288) twoGrossH twoGrossU 138 102 102 138 102 102 :=
  ranks_of_lists twoGrossC (by decide) (by decide +kernel) (leftHalf 12 12 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two halves of the gross code have 72 data qubits each. -/
theorem gross_sizes : grossU.card = 72 ∧ grossUᶜ.card = 72 := by decide +kernel

/-- The two halves of the two-gross code have 144 data qubits each. -/
theorem two_gross_sizes : twoGrossU.card = 144 ∧ twoGrossUᶜ.card = 144 := by decide +kernel

/-! ### The side of a check qubit -/

/-- The side of a row with index `m i + j`: the half `i < h` of the torus. -/
def rowSide (l m h : ℕ) (j : ℕ) : Bool := Nat.blt (Nat.div (Nat.mod j (Nat.mul l m)) m) h

/-- The test that the side has at least half of the support. -/
def sideOk (f : ℕ → Bool) (t : ℕ → Bool) (j : ℕ) (l : List ℕ) : Bool :=
  cond (t j) (Nat.ble (Nat.sub l.length (cnt f l)) (cnt f l)) (Nat.ble (cnt f l) (Nat.sub l.length (cnt f l)))

/-- The test that the support is divided equally, for the checks of one type. -/
def tieOk (x : ℕ) (z : Bool) (f : ℕ → Bool) (j : ℕ) (l : List ℕ) : Bool :=
  Nat.ble x j == z && Nat.beq (cnt f l) (Nat.sub l.length (cnt f l))

section Sides

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} (cd : Coding D n) {L : List (List ℕ)} {x r : ℕ}

theorem side_of_test (hr : L.length = r) (hL : ∀ i < L.length, (∀ q ∈ L.getD i [], q < n) ∧ (L.getD i []).Nodup) (f t : ℕ → Bool)
    (h : allIf (sideOk f t) 0 L = true) (j : Fin r) :
    if t j.1 then (suppOf (rowsOf cd L r) j \ region cd f).card ≤ (suppOf (rowsOf cd L r) j ∩ region cd f).card
      else (suppOf (rowsOf cd L r) j ∩ region cd f).card ≤ (suppOf (rowsOf cd L r) j \ region cd f).card := by
  rw [card_in cd (hL j.1 (hr ▸ j.2)), card_out cd (hL j.1 (hr ▸ j.2))]
  have h1 := forall_allIf hr _ h j
  unfold sideOk at h1
  cases h2 : t j.1
  · rw [h2, cond_false] at h1
    rw [if_neg (by simp)]
    exact Nat.le_of_ble_eq_true h1
  · rw [h2, cond_true] at h1
    rw [if_pos rfl]
    exact Nat.le_of_ble_eq_true h1

theorem ties_of_test (hr : L.length = r) (hL : ∀ i < L.length, (∀ q ∈ L.getD i [], q < n) ∧ (L.getD i []).Nodup) (f : ℕ → Bool) (z : Bool) :
    (univ.filter fun j : Fin r => kindOf x r j = z ∧ (suppOf (rowsOf cd L r) j ∩ region cd f).card =
      (suppOf (rowsOf cd L r) j \ region cd f).card).card = countIf (tieOk x z f) 0 L := by
  refine card_countIf hr _ _ fun j => ?_
  rw [card_in cd (hL j.1 (hr ▸ j.2)), card_out cd (hL j.1 (hr ▸ j.2))]
  unfold tieOk kindOf
  rw [Bool.and_eq_true, beq_iff_eq]
  exact and_congr Iff.rfl ⟨fun h => (congrArg (Nat.beq (cnt f (L.getD j.1 []))) h).symm.trans (Nat.beq_refl _), fun h => Nat.eq_of_beq_eq_true h⟩

end Sides

lemma gross_ok : ∀ i < grossRows.length, (∀ q ∈ grossRows.getD i [], q < 2 * (12 * 6)) ∧ (grossRows.getD i []).Nodup := fun i hi =>
  (rowsOk_iff 144 72 _ grossRows 0 (by decide +kernel : rowsOk 144 72 (columns 72 72 0 grossRows) 0 grossRows = true) i hi).1

lemma two_gross_ok : ∀ i < twoGrossRows.length, (∀ q ∈ twoGrossRows.getD i [], q < 2 * (12 * 12)) ∧ (twoGrossRows.getD i []).Nodup :=
  fun i hi => (rowsOk_iff 288 144 _ twoGrossRows 0
    (by decide +kernel : rowsOk 288 144 (columns 144 144 0 twoGrossRows) 0 twoGrossRows = true) i hi).1

/-- **The check qubits of the gross code** on the side selected by the first coordinate of the row: every one is at a side with at least
half of the support, so that 144 gates are teleported.  The support is divided equally for 12 rows of each type. -/
theorem gross_first_coordinate :
    (∀ j : Fin 144, if rowSide 12 6 6 j.1 then (suppOf grossH j \ grossU).card ≤ (suppOf grossH j ∩ grossU).card
      else (suppOf grossH j ∩ grossU).card ≤ (suppOf grossH j \ grossU).card) ∧
    ∀ z, (univ.filter fun j : Fin 144 => kindOf 72 144 j = z ∧ (suppOf grossH j ∩ grossU).card = (suppOf grossH j \ grossU).card).card = 12 :=
  ⟨side_of_test grossC (by decide +kernel) gross_ok _ _ (by decide +kernel), fun z =>
    (ties_of_test grossC (x := 72) (r := 144) (by decide +kernel) gross_ok (leftHalf 12 6 6) z).trans (by cases z <;> decide +kernel)⟩

/-- **The check qubits of the two-gross code**: 288 gates are teleported, and the support is divided equally for 24 rows of each type. -/
theorem two_gross_first_coordinate :
    (∀ j : Fin 288, if rowSide 12 12 6 j.1 then (suppOf twoGrossH j \ twoGrossU).card ≤ (suppOf twoGrossH j ∩ twoGrossU).card
      else (suppOf twoGrossH j ∩ twoGrossU).card ≤ (suppOf twoGrossH j \ twoGrossU).card) ∧
    ∀ z, (univ.filter fun j : Fin 288 => kindOf 144 288 j = z ∧
      (suppOf twoGrossH j ∩ twoGrossU).card = (suppOf twoGrossH j \ twoGrossU).card).card = 24 :=
  ⟨side_of_test twoGrossC (by decide +kernel) two_gross_ok _ _ (by decide +kernel), fun z =>
    (ties_of_test twoGrossC (x := 144) (r := 288) (by decide +kernel) two_gross_ok (leftHalf 12 12 6) z).trans (by cases z <;> decide +kernel)⟩

end C3.CutTable
