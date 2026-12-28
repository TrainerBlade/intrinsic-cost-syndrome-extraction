import C3.New.PatchLegs
import C3.New.LegsSquare
import C3.New.LegsThree
import C3.New.LegsFour
import C3.New.LegsFourT

/-!
# Patches with a side of length three or four

Appendix F, "Exhaustive search" and "Patches with a side of length three or four".  For the patches with a side of length
three or four, and for every length of the other side, every schedule with three layers fails a rank test with subsets
of a strip at one end of the patch.

* `square_schedules`: on the `3 × 3` patch, one of the tests with `|A| = 4` and `B = A ∪ {q}` fails.
* `three_rows` and `three_columns`: on the `3 × w` and the `w × 3` patch with `w ≥ 4`, a test with `|A △ B| ≤ 2` in the
  first three columns or rows fails.
* `four_rows` and `four_columns`: on the `4 × w` and the `w × 4` patch with `w ≥ 4`, a test with `|A △ B| ≤ 1` in the
  first two columns or rows fails.
* `four_layers_of_tests`: a circuit all of whose schedules fail a test has at least four layers of two-qubit operations.

The two patches of each pair differ by exchange of rows and columns and of the two types of checks, which reverses the
coloring of the strip.  The statements are about the whole patch, so no choice of operations outside the strip repairs a
failed test.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

/-! ### From masks to sets -/

section General

variable {D : Type} [Fintype D] [DecidableEq D] {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

/-- An evaluated search as a statement about sets of data qubits. -/
lemma strip_excluded (hS : Strip C n q wide dq cq) (hq : 0 < q) {m T : ℕ}
    (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) =
      rankAt n m T (ones (4 * n) m) A B)
    {ok : ℕ → ℕ → Bool} {tests : List ℕ} {steps : List (ℕ × ℕ × ℕ)} (e : noSchedule n q wide m T ok tests steps = true)
    {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) (P : D → Prop) (hP : ∀ i < n, P (dq i)) (s : ℕ)
    (hok : ∀ A < 2 ^ n, ∀ B < 2 ^ n, ok A B = true → pc n (A ^^^ B) 0 ≤ s) :
    ∃ A B : Finset D, (∀ x ∈ A ∪ B, P x) ∧ (A ∆ B).card ≤ s ∧ count (p 0) (p 1) (p 2) A B < demand C.space A B := by
  obtain ⟨A, hA, B, hB, h1, h2⟩ := noSchedule_sound hS hq hrank e hp
  refine ⟨_, _, fun x hx => ?_, ?_, h2⟩
  · rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, -, rfl⟩ := (mem_dSet n dq).mp h
      exact hP i hi
    · obtain ⟨i, hi, -, rfl⟩ := (mem_dSet n dq).mp h
      exact hP i hi
  · rw [symmDiff_data hS, card_data hS]
    exact hok A hA B hB h1

/-- **A circuit all of whose schedules fail a test needs four layers.**  The schedule can be a different one in every
branch, and so can the failed test. -/
theorem four_layers_of_tests (hC : C.Commuting)
    (h : ∀ p : ℕ → Fin C.r → Option D, (∀ l, IsLayer C (p l)) → ∃ A B : Finset D, count (p 0) (p 1) (p 2) A B < demand C.space A B)
    (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2)) (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 := by
  by_contra hN
  obtain ⟨p, hp, -⟩ := exists_follows c.tree β.2.1
  obtain ⟨A, B, h1⟩ := h p hp.layer
  exact absurd (leg_bound C hC c hex β hβ (by omega) hp A B) (not_le.mpr h1)

end General

/-! ### The five strips -/

section Patch

variable {h w : ℕ} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- The data qubits of the `3 × 3` patch in row order. -/
def squareData (hh : 0 < h) (hw : 0 < w) (i : ℕ) : Fin h × Fin w := patchData hh hw (wr i) (wc i)

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **The numbers of the `3 × 3` patch.** -/
theorem square_numbers (hh : h = 3) (hw : w = 3) :
    (∀ a < 8, Kept h w (squareI a) (squareJ a)) ∧
    Window (patchRow h w) 9 8 0 LegsSquare.sup (squareData (by omega) (by omega))
      (fun a => patchIndex (by omega) (by omega) (squareI a) (squareJ a)) ∧
    Strip (patch h w σ) 9 8 LegsSquare.wide (squareData (by omega) (by omega))
      (fun a => patchIndex (by omega) (by omega) (squareI a) (squareJ a)) ∧
    ∀ A < 2 ^ 9, ∀ B < 2 ^ 9, demand (patch h w σ).space (dSet 9 (squareData (by omega) (by omega)) A)
        (dSet 9 (squareData (by omega) (by omega)) B) + (pc 9 A 0 + pc 9 B 0) =
      rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) A B := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  obtain ⟨hk, W⟩ := patch_window' h1 h2 (h0 := 3) (w0 := 3) (n := 9) (q := 8) (outs := 0) (sup := LegsSquare.sup) wr wc squareI squareJ
    (Or.inl hh.symm) (Or.inl hw.symm) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := strip_numbers σ h1 h2 hk W (by norm_num) 0 90 (by decide +kernel)
    (patch_normalizer σ (by omega) (by omega) (x := 0) (z := 0) (by omega) (by omega)) 73 7 (by norm_num)
    (fun i hi => ?_) (by norm_num) (fun i hi => ?_) LegsSquare.rows_eq LegsSquare.length_eq
  · rw [LegsSquare.wide_eq] at h3
    exact ⟨hk, W, h3⟩
  · have key : ∀ i < 9, wc i < 3 ∧ (if wc i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 73 i) := by decide +kernel
    change (if (wc i % w : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2
  · have key : ∀ i < 9, wr i < 3 ∧ (if wr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 7 i) := by decide +kernel
    change (if (wr i % h : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Exhaustive search on the `3 × 3` patch**: every schedule with three layers fails one of the `630` tests with
`|A| = 4` and one more output. -/
theorem square_schedules (hh : h = 3) (hw : w = 3) {p : ℕ → Fin (patch h w σ).r → Option (Fin h × Fin w)}
    (hp : ∀ l, IsLayer (patch h w σ) (p l)) :
    ∃ (A : Finset (Fin h × Fin w)) (q : Fin h × Fin w), A.card = 4 ∧ q ∉ A ∧
      count (p 0) (p 1) (p 2) A (insert q A) < demand (patch h w σ).space A (insert q A) := by
  obtain ⟨-, -, hS, hrank⟩ := square_numbers σ hh hw
  obtain ⟨A, hA, B, hB, h1, h2⟩ := noSchedule_sound hS (by norm_num) hrank LegsSquare.excluded hp
  unfold LegsSquare.ok at h1
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨h3, h4⟩, h5⟩ := h1
  have h3' : pc 9 A 0 = 4 := Nat.eq_of_beq_eq_true h3
  have h4' : pc 9 B 0 = 5 := Nat.eq_of_beq_eq_true h4
  have h5' : A &&& B = A := Nat.eq_of_beq_eq_true h5
  have c1 := (card_data hS A).trans h3'
  have c2 := (card_data hS B).trans h4'
  have hsub : dSet 9 (squareData (h := h) (w := w) (by omega) (by omega)) A ⊆ dSet 9 (squareData (by omega) (by omega)) B := by
    intro d hd
    obtain ⟨i, hi, hi', rfl⟩ := (mem_dSet 9 _).mp hd
    refine (mem_dSet 9 _).mpr ⟨i, hi, ?_, rfl⟩
    rw [← h5', Nat.testBit_and, Bool.and_eq_true] at hi'
    exact hi'.2
  obtain ⟨q, hq, h6⟩ := (Finset.covBy_iff_exists_insert.mp (Finset.covBy_iff_card_sdiff_eq_one.mpr
    ⟨hsub, by rw [Finset.card_sdiff_of_subset hsub, c1, c2]⟩))
  rw [← h6] at h2
  exact ⟨_, q, c1, hq, h2⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **The numbers of the strip at the end of a patch with three rows**, for every length. -/
theorem three_rows_numbers (hh : h = 3) (hw : 4 ≤ w) :
    Strip (patch h w σ) 9 10 LegsThree.wide (fun i => patchData (by omega) (by omega) (wr i) (wc i))
      (fun a => patchIndex (by omega) (by omega) (stripI a) (stripJ a)) ∧
    ∀ A < 2 ^ 9, ∀ B < 2 ^ 9, demand (patch h w σ).space (dSet 9 (fun i => patchData (by omega) (by omega) (wr i) (wc i)) A)
        (dSet 9 (fun i => patchData (by omega) (by omega) (wr i) (wc i)) B) + (pc 9 A 0 + pc 9 B 0) =
      rankAt 9 22 LegsThree.rows (ones (4 * 9) 22) A B := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  obtain ⟨hk, W⟩ := patch_window' h1 h2 (h0 := 3) (w0 := 4) (n := 9) (q := 10) (outs := 274) (sup := LegsThree.sup) wr wc stripI stripJ
    (Or.inl hh.symm) (Or.inr ⟨by decide +kernel, by decide +kernel, hw⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := strip_numbers σ h1 h2 hk W (by norm_num) 0 180 (by decide +kernel)
    (patch_normalizer σ (by omega) (by omega) (x := w - 1) (z := 0) (by omega) (by omega)) 0 7 (by norm_num)
    (fun i hi => ?_) (by norm_num) (fun i hi => ?_) LegsThree.rows_eq LegsThree.length_eq
  · rw [LegsThree.wide_eq] at h3
    exact h3
  · have key : ∀ i < 9, wc i < 3 := by decide +kernel
    have := key i hi
    change (if (wc i % w : ℕ) = w - 1 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.zero_testBit]
    rfl
  · have key : ∀ i < 9, wr i < 3 ∧ (if wr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 7 i) := by decide +kernel
    change (if (wr i % h : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Three rows**: every schedule with three layers on the `3 × w` patch with `w ≥ 4` fails a test with subsets of the
first three columns. -/
theorem three_rows (hh : h = 3) (hw : 4 ≤ w) {p : ℕ → Fin (patch h w σ).r → Option (Fin h × Fin w)}
    (hp : ∀ l, IsLayer (patch h w σ) (p l)) :
    ∃ A B : Finset (Fin h × Fin w), (∀ d ∈ A ∪ B, (d.2 : ℕ) < 3) ∧ (A ∆ B).card ≤ 2 ∧
      count (p 0) (p 1) (p 2) A B < demand (patch h w σ).space A B := by
  obtain ⟨hS, hrank⟩ := three_rows_numbers σ hh hw
  refine strip_excluded hS (by norm_num) hrank LegsThree.excluded hp (fun d => (d.2 : ℕ) < 3) (fun i hi => ?_) 2
    fun A _ B _ h1 => Nat.le_of_ble_eq_true h1
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **The numbers of the strip at the end of a patch with three columns**: the previous strip after a quarter turn, which
exchanges the two types of checks. -/
theorem three_columns_numbers (hh : 4 ≤ h) (hw : w = 3) :
    Strip (patch h w σ) 9 10 LegsThree.wide (fun i => patchData (by omega) (by omega) (wc i) (2 - wr i))
      (fun a => patchIndex (by omega) (by omega) (stripJ a) (3 - stripI a)) ∧
    ∀ A < 2 ^ 9, ∀ B < 2 ^ 9, demand (patch h w σ).space (dSet 9 (fun i => patchData (by omega) (by omega) (wc i) (2 - wr i)) A)
        (dSet 9 (fun i => patchData (by omega) (by omega) (wc i) (2 - wr i)) B) + (pc 9 A 0 + pc 9 B 0) =
      rankAt 9 22 LegsThree.rows (ones (4 * 9) 22) A B := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  obtain ⟨hk, W⟩ := patch_window' h1 h2 (h0 := 4) (w0 := 3) (n := 9) (q := 10) (outs := 274) (sup := LegsThree.sup) wc (fun i => 2 - wr i)
    stripJ (fun a => 3 - stripI a)
    (Or.inr ⟨by decide +kernel, by decide +kernel, hh⟩) (Or.inl hw.symm) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := strip_numbers σ h1 h2 hk W (by norm_num) 1 180 (by decide +kernel)
    (patch_normalizer' σ (by omega) (by omega) (x := 2) (z := h - 1) (by omega) (by omega)) 0 7 (by norm_num)
    (fun i hi => ?_) (by norm_num) (fun i hi => ?_) LegsThree.rows_eq LegsThree.length_eq
  · rw [LegsThree.wide_eq] at h3
    exact h3
  · have key : ∀ i < 9, wc i < 3 := by decide +kernel
    have := key i hi
    change (if (wc i % h : ℕ) = h - 1 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.zero_testBit]
    rfl
  · have key : ∀ i < 9, 2 - wr i < 3 ∧ (if 2 - wr i = 2 then (1 : ZMod 2) else 0) = bz (Nat.testBit 7 i) := by decide +kernel
    change (if ((2 - wr i) % w : ℕ) = 2 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Three columns**: every schedule with three layers on the `h × 3` patch with `h ≥ 4` fails a test with subsets of the
first three rows. -/
theorem three_columns (hh : 4 ≤ h) (hw : w = 3) {p : ℕ → Fin (patch h w σ).r → Option (Fin h × Fin w)}
    (hp : ∀ l, IsLayer (patch h w σ) (p l)) :
    ∃ A B : Finset (Fin h × Fin w), (∀ d ∈ A ∪ B, (d.1 : ℕ) < 3) ∧ (A ∆ B).card ≤ 2 ∧
      count (p 0) (p 1) (p 2) A B < demand (patch h w σ).space A B := by
  obtain ⟨hS, hrank⟩ := three_columns_numbers σ hh hw
  refine strip_excluded hS (by norm_num) hrank LegsThree.excluded hp (fun d => (d.1 : ℕ) < 3) (fun i hi => ?_) 2
    fun A _ B _ h1 => Nat.le_of_ble_eq_true h1
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

/-- The row of a data qubit in a strip with two columns. -/
def tr (i : ℕ) : ℕ := i / 2
/-- The column. -/
def tc (i : ℕ) : ℕ := i % 2

/-- The squares of the strip at the end of a patch with four rows. -/
def fourI (a : ℕ) : ℕ := [0, 1, 1, 2, 2, 2, 3, 3, 4].getD a 0
/-- The second index. -/
def fourJ (a : ℕ) : ℕ := [1, 1, 2, 0, 1, 2, 1, 2, 1].getD a 0

/-- The squares of the strip at the end of a patch with four columns: the column of the square. -/
def fourTI (a : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 3, 3, 3, 4].getD a 0
/-- The row of the square. -/
def fourTJ (a : ℕ) : ℕ := [2, 0, 1, 2, 1, 2, 0, 1, 2, 2].getD a 0

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **The numbers of the strip at the end of a patch with four rows**, for every length. -/
theorem four_rows_numbers (hh : h = 4) (hw : 4 ≤ w) :
    Strip (patch h w σ) 8 9 LegsFour.wide (fun i => patchData (by omega) (by omega) (tr i) (tc i))
      (fun a => patchIndex (by omega) (by omega) (fourI a) (fourJ a)) ∧
    ∀ A < 2 ^ 8, ∀ B < 2 ^ 8, demand (patch h w σ).space (dSet 8 (fun i => patchData (by omega) (by omega) (tr i) (tc i)) A)
        (dSet 8 (fun i => patchData (by omega) (by omega) (tr i) (tc i)) B) + (pc 8 A 0 + pc 8 B 0) =
      rankAt 8 20 LegsFour.rows (ones (4 * 8) 20) A B := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  obtain ⟨hk, W⟩ := patch_window' h1 h2 (h0 := 4) (w0 := 4) (n := 8) (q := 9) (outs := 164) (sup := LegsFour.sup) tr tc fourI fourJ
    (Or.inl hh.symm) (Or.inr ⟨by decide +kernel, by decide +kernel, hw⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := strip_numbers σ h1 h2 hk W (by norm_num) 0 106 (by decide +kernel)
    (patch_normalizer σ (by omega) (by omega) (x := w - 1) (z := 0) (by omega) (by omega)) 0 3 (by norm_num)
    (fun i hi => ?_) (by norm_num) (fun i hi => ?_) LegsFour.rows_eq LegsFour.length_eq
  · rw [LegsFour.wide_eq] at h3
    exact h3
  · have key : ∀ i < 8, tc i < 2 := by decide +kernel
    have := key i hi
    change (if (tc i % w : ℕ) = w - 1 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.zero_testBit]
    rfl
  · have key : ∀ i < 8, tr i < 4 ∧ (if tr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 3 i) := by decide +kernel
    change (if (tr i % h : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Four rows**: every schedule with three layers on the `4 × w` patch with `w ≥ 4` fails a test with subsets of the
first two columns. -/
theorem four_rows (hh : h = 4) (hw : 4 ≤ w) {p : ℕ → Fin (patch h w σ).r → Option (Fin h × Fin w)}
    (hp : ∀ l, IsLayer (patch h w σ) (p l)) :
    ∃ A B : Finset (Fin h × Fin w), (∀ d ∈ A ∪ B, (d.2 : ℕ) < 2) ∧ (A ∆ B).card ≤ 1 ∧
      count (p 0) (p 1) (p 2) A B < demand (patch h w σ).space A B := by
  obtain ⟨hS, hrank⟩ := four_rows_numbers σ hh hw
  refine strip_excluded hS (by norm_num) hrank LegsFour.excluded hp (fun d => (d.2 : ℕ) < 2) (fun i hi => ?_) 1
    fun A _ B _ h1 => Nat.le_of_ble_eq_true h1
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- **The numbers of the strip at the end of a patch with four columns**, for every length. -/
theorem four_columns_numbers (hh : 4 ≤ h) (hw : w = 4) :
    Strip (patch h w σ) 8 10 LegsFourT.wide (fun i => patchData (by omega) (by omega) (tc i) (tr i))
      (fun a => patchIndex (by omega) (by omega) (fourTJ a) (fourTI a)) ∧
    ∀ A < 2 ^ 8, ∀ B < 2 ^ 8, demand (patch h w σ).space (dSet 8 (fun i => patchData (by omega) (by omega) (tc i) (tr i)) A)
        (dSet 8 (fun i => patchData (by omega) (by omega) (tc i) (tr i)) B) + (pc 8 A 0 + pc 8 B 0) =
      rankAt 8 22 LegsFourT.rows (ones (4 * 8) 22) A B := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  obtain ⟨hk, W⟩ := patch_window' h1 h2 (h0 := 4) (w0 := 4) (n := 8) (q := 10) (outs := 809) (sup := LegsFourT.sup) tc tr fourTJ fourTI
    (Or.inr ⟨by decide +kernel, by decide +kernel, hh⟩) (Or.inl hw.symm) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := strip_numbers σ h1 h2 hk W (by norm_num) 1 346 (by decide +kernel)
    (patch_normalizer' σ (by omega) (by omega) (x := 0) (z := h - 1) (by omega) (by omega)) 0 3 (by norm_num)
    (fun i hi => ?_) (by norm_num) (fun i hi => ?_) LegsFourT.rows_eq LegsFourT.length_eq
  · rw [LegsFourT.wide_eq] at h3
    exact h3
  · have key : ∀ i < 8, tc i < 2 := by decide +kernel
    have := key i hi
    change (if (tc i % h : ℕ) = h - 1 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega), Nat.zero_testBit]
    rfl
  · have key : ∀ i < 8, tr i < 4 ∧ (if tr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 3 i) := by decide +kernel
    change (if (tr i % w : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Four columns**: every schedule with three layers on the `h × 4` patch with `h ≥ 4` fails a test with subsets of the
first two rows. -/
theorem four_columns (hh : 4 ≤ h) (hw : w = 4) {p : ℕ → Fin (patch h w σ).r → Option (Fin h × Fin w)}
    (hp : ∀ l, IsLayer (patch h w σ) (p l)) :
    ∃ A B : Finset (Fin h × Fin w), (∀ d ∈ A ∪ B, (d.1 : ℕ) < 2) ∧ (A ∆ B).card ≤ 1 ∧
      count (p 0) (p 1) (p 2) A B < demand (patch h w σ).space A B := by
  obtain ⟨hS, hrank⟩ := four_columns_numbers σ hh hw
  refine strip_excluded hS (by norm_num) hrank LegsFourT.excluded hp (fun d => (d.1 : ℕ) < 2) (fun i hi => ?_) 1
    fun A _ B _ h1 => Nat.le_of_ble_eq_true h1
  exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

/-- **Appendix F for the short sides**: if a side has length three or four and both sides are at least three, every
branch that occurs in an exact circuit has at least four layers with two-qubit operations. -/
theorem short_side_four_le (hh : 3 ≤ h) (hw : 3 ≤ w) (hs : h ≤ 4 ∨ w ≤ 4)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2)) (hex : c.IsExact (patch h w σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) : 4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 := by
  refine four_layers_of_tests (patch_commuting σ) (fun p hp => ?_) c hex β hβ
  have h1 : (h = 3 ∧ w = 3) ∨ (h = 3 ∧ 4 ≤ w) ∨ (4 ≤ h ∧ w = 3) ∨ (h = 4 ∧ 4 ≤ w) ∨ (4 ≤ h ∧ w = 4) := by omega
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨A, q, -, -, h2⟩ := square_schedules σ e1 e2 hp
    exact ⟨_, _, h2⟩
  · obtain ⟨A, B, -, -, h2⟩ := three_rows σ e1 e2 hp
    exact ⟨_, _, h2⟩
  · obtain ⟨A, B, -, -, h2⟩ := three_columns σ e1 e2 hp
    exact ⟨_, _, h2⟩
  · obtain ⟨A, B, -, -, h2⟩ := four_rows σ e1 e2 hp
    exact ⟨_, _, h2⟩
  · obtain ⟨A, B, -, -, h2⟩ := four_columns σ e1 e2 hp
    exact ⟨_, _, h2⟩

end Patch

end C3.Legs
