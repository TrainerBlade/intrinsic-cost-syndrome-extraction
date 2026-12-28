import C3.New.PatchCode
import C3.New.WindowCorner
import C3.New.WindowStrip
import C3.New.WindowSquare

/-!
# Four layers on the rotated surface code

Theorem 16: on the Tanner graph of the checks of the rotated `h × w` patch with `h, w ≥ 3`, the minimum of
`T₂` over all exact circuits is four, and four layers of CNOT gates attain it.  The two-qubit operations are
arbitrary, and the circuits can be adaptive and randomized.

The lower bound differs from the proof in the paper.  The paper treats `h, w ≥ 5` by a counting argument and
the patches with a side of length three or four by a search over the end of the strip.  Here the cut tests of
Appendix F for time-dependent cuts are applied to a window of three rows and three columns at one corner,
which already excludes three layers for all `h, w ≥ 4` at once.  Two more windows with three rows cover the
patches with a side of length three.  Each window contains all checks that act on its data qubits, so the
result does not depend on the rest of the patch.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Windows of the patch -/

/-- The square `(i, j)` has a corner at the data qubit `(r, c)`. -/
def Touch (i j r c : ℕ) : Prop := (r = i ∨ r + 1 = i) ∧ (c = j ∨ c + 1 = j)

instance (i j r c : ℕ) : Decidable (Touch i j r c) := by unfold Touch; infer_instance

section Patch

variable {h w : ℕ}

/-- The data qubit in row `r` and column `c`. -/
def patchData (hh : 0 < h) (hw : 0 < w) (r c : ℕ) : Fin h × Fin w :=
  (⟨r % h, Nat.mod_lt _ hh⟩, ⟨c % w, Nat.mod_lt _ hw⟩)

/-- The number of the square `(i, j)`. -/
noncomputable def patchIndex (hh : 1 < h) (hw : 1 < w) (i j : ℕ) : Fin (Fintype.card (Cell h w)) :=
  if hk : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j then
    (patchCell h w).symm ⟨(⟨i, hk.1⟩, ⟨j, hk.2.1⟩), hk.2.2⟩ else
    (patchCell h w).symm ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), Or.inl ⟨one_pos, hh, one_pos, hw⟩⟩

lemma patchCell_index (hh : 1 < h) (hw : 1 < w) {i j : ℕ} (hk : Kept h w i j) :
    ((patchCell h w (patchIndex hh hw i j)).1.1 : ℕ) = i ∧
      ((patchCell h w (patchIndex hh hw i j)).1.2 : ℕ) = j := by
  have hk' : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j := by
    refine ⟨?_, ?_, hk⟩ <;> (unfold Kept at hk; omega)
  unfold patchIndex
  rw [dif_pos hk', Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

lemma kind_index (hh : 1 < h) (hw : 1 < w) {i j : ℕ} (hk : Kept h w i j) :
    patchKind h w (patchIndex hh hw i j) = decide ((i + j) % 2 = 0) := by
  unfold patchKind
  obtain ⟨h1, h2⟩ := patchCell_index hh hw hk
  rw [h1, h2]

/-- Near the upper left corner only the lengths up to four matter. -/
lemma kept_small {h0 w0 i j : ℕ} (hh : h0 = h ∧ h < 4 ∨ h0 = 4 ∧ 4 ≤ h)
    (hw : w0 = w ∧ w < 4 ∨ w0 = 4 ∧ 4 ≤ w) (hi : i < 4) (hj : j < 4) :
    Kept h0 w0 i j ↔ Kept h w i j := by
  unfold Kept
  omega

/-- **A window at the upper left corner of the patch.**  All conditions are about numbers less than four and
do not depend on `h` and `w` beyond `min h 4` and `min w 4`. -/
lemma patch_window (hh1 : 1 < h) (hw1 : 1 < w) {h0 w0 n q outs : ℕ} {sup : List ℕ} (dr dc ci cj : ℕ → ℕ)
    (hh : h0 = h ∧ h < 4 ∨ h0 = 4 ∧ 4 ≤ h) (hw : w0 = w ∧ w < 4 ∨ w0 = 4 ∧ 4 ≤ w)
    (hsize : sup.length = q) (hsmall : ∀ a < q, sup.getD a 0 < 2 ^ n)
    (hd : ∀ i < n, dr i < h0 ∧ dc i < w0 ∧ dr i < 3 ∧ dc i < 3)
    (hc : ∀ a < q, Kept h0 w0 (ci a) (cj a) ∧ ci a < 4 ∧ cj a < 4)
    (h1 : ∀ i < n, ∀ i' < n, dr i = dr i' → dc i = dc i' → i = i')
    (h2 : ∀ a < q, ∀ a' < q, ci a = ci a' → cj a = cj a' → a = a')
    (h3 : ∀ a < q, ∀ i < n, decide (Touch (ci a) (cj a) (dr i) (dc i)) = (sup.getD a 0).testBit i)
    (h4 : ∀ i < n, ∀ x < 4, ∀ y < 4, Kept h0 w0 x y → Touch x y (dr i) (dc i) →
      ∃ a ∈ List.range q, ci a = x ∧ cj a = y)
    (h5 : ∀ a < q, outs.testBit a = false → ∀ r < h0, ∀ c < w0, Touch (ci a) (cj a) r c →
      ∃ i ∈ List.range n, dr i = r ∧ dc i = c) :
    Window (patchRow h w) n q outs sup (fun i => patchData (by omega) (by omega) (dr i) (dc i))
      (fun a => patchIndex hh1 hw1 (ci a) (cj a)) := by
  have hdat : ∀ i < n, dr i % h = dr i ∧ dc i % w = dc i := fun i hi => by
    obtain ⟨e1, e2, -, -⟩ := hd i hi
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  have hkept : ∀ a < q, Kept h w (ci a) (cj a) := fun a ha =>
    (kept_small hh hw (hc a ha).2.1 (hc a ha).2.2).mp (hc a ha).1
  have hval : ∀ a < q, ∀ d : Fin h × Fin w, patchRow h w (patchIndex hh1 hw1 (ci a) (cj a)) d ≠ 0 ↔
      Touch (ci a) (cj a) d.1 d.2 := fun a ha d => by
    rw [patchRow_ne_zero, (patchCell_index hh1 hw1 (hkept a ha)).1,
      (patchCell_index hh1 hw1 (hkept a ha)).2]
    rfl
  refine ⟨hsize, hsmall, fun i hi i' hi' e => ?_, fun a ha a' ha' e => ?_, fun a ha i hi => ?_,
    fun i hi j hj => ?_, fun a ha h0' d hd' => ?_⟩
  · have e1 := congrArg (fun d : Fin h × Fin w => (d.1 : ℕ)) e
    have e2 := congrArg (fun d : Fin h × Fin w => (d.2 : ℕ)) e
    change dr i % h = dr i' % h at e1
    change dc i % w = dc i' % w at e2
    rw [(hdat i hi).1, (hdat i' hi').1] at e1
    rw [(hdat i hi).2, (hdat i' hi').2] at e2
    exact h1 i hi i' hi' e1 e2
  · have e1 := patchCell_index hh1 hw1 (hkept a ha)
    have e2 := patchCell_index hh1 hw1 (hkept a' ha')
    change patchIndex hh1 hw1 (ci a) (cj a) = patchIndex hh1 hw1 (ci a') (cj a') at e
    rw [e] at e1
    exact h2 a ha a' ha' (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)
  · have e1 := hval a ha (patchData (by omega) (by omega) (dr i) (dc i))
    have e2 : Touch (ci a) (cj a) (patchData (h := h) (w := w) (by omega) (by omega) (dr i) (dc i)).1
        (patchData (h := h) (w := w) (by omega) (by omega) (dr i) (dc i)).2 ↔
          Touch (ci a) (cj a) (dr i) (dc i) := by
      change Touch _ _ (dr i % h) (dc i % w) ↔ _
      rw [(hdat i hi).1, (hdat i hi).2]
    rw [e2] at e1
    rw [← h3 a ha i hi]
    by_cases e3 : Touch (ci a) (cj a) (dr i) (dc i)
    · rw [decide_eq_true e3]
      exact (zmod2_cases _).resolve_left (e1.mpr e3)
    · rw [decide_eq_false e3]
      by_contra e4
      exact e3 (e1.mp e4)
  · rw [patchRow_ne_zero] at hj
    change ((dr i % h : ℕ) = _ ∨ (dr i % h : ℕ) + 1 = _) ∧ ((dc i % w : ℕ) = _ ∨ (dc i % w : ℕ) + 1 = _)
      at hj
    rw [(hdat i hi).1, (hdat i hi).2] at hj
    obtain ⟨-, -, e1, e2⟩ := hd i hi
    have hk := (patchCell h w j).2
    obtain ⟨a, ha, e3, e4⟩ := h4 i hi ((patchCell h w j).1.1 : ℕ) (by omega) ((patchCell h w j).1.2 : ℕ)
      (by omega) ((kept_small hh hw (by omega) (by omega)).mpr hk) hj
    rw [List.mem_range] at ha
    refine ⟨a, ha, (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
    · rw [(patchCell_index hh1 hw1 (hkept a ha)).1, e3]
    · rw [(patchCell_index hh1 hw1 (hkept a ha)).2, e4]
  · have e1 := (hval a ha d).mp hd'
    obtain ⟨-, e2, e3⟩ := hc a ha
    have e4 : (d.1 : ℕ) < h0 ∧ (d.2 : ℕ) < w0 := by
      have := d.1.2
      have := d.2.2
      unfold Touch at e1
      omega
    obtain ⟨i, hi, e5, e6⟩ := h5 a ha h0' d.1 e4.1 d.2 e4.2 e1
    rw [List.mem_range] at hi
    refine ⟨i, hi, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (d.1 : ℕ) = dr i % h
      rw [(hdat i hi).1, e5]
    · change (d.2 : ℕ) = dc i % w
      rw [(hdat i hi).2, e6]

/-! ### Logical operators -/

/-- A row of the patch meets every `X` check in an even number of data qubits. -/
lemma row_even (t : ℕ) (a : Fin (Fintype.card (Cell h w))) (ha : patchKind h w a = false) :
    ∑ d, patchRow h w a d * (if (d.1 : ℕ) = t then 1 else 0) = 0 := by
  have h1 := sum_patch (h := h) (w := w) (patchCell h w a).1.1 (patchCell h w a).1.2
    (fun r => if r = t then 1 else 0) fun _ => 1
  simp only [mul_one] at h1
  refine Eq.trans h1 ?_
  have h2 := sum_corner w (patchCell h w a).1.2 fun _ => 1
  simp only [mul_one] at h2
  have hk := (patchCell h w a).2
  unfold patchKind at ha
  have ha' := of_decide_eq_false ha
  unfold Kept at hk
  rw [h2, if_pos (by omega), if_pos (by omega)]
  exact mul_eq_zero_of_right _ rfl

/-- A column of the patch meets every `Z` check in an even number of data qubits. -/
lemma column_even (t : ℕ) (a : Fin (Fintype.card (Cell h w))) (ha : patchKind h w a = true) :
    ∑ d, patchRow h w a d * (if (d.2 : ℕ) = t then 1 else 0) = 0 := by
  have h1 := sum_patch (h := h) (w := w) (patchCell h w a).1.1 (patchCell h w a).1.2
    (fun _ => 1) fun c => if c = t then 1 else 0
  simp only [mul_one, one_mul] at h1
  refine Eq.trans h1 ?_
  have h2 := sum_corner h (patchCell h w a).1.1 fun _ => 1
  simp only [mul_one] at h2
  have hk := (patchCell h w a).2
  unfold patchKind at ha
  have ha' := of_decide_eq_true ha
  unfold Kept at hk
  rw [h2, if_pos (by omega), if_pos (by omega)]
  exact mul_eq_zero_of_left rfl _

/-! ### The lower bound -/

/-- Rows and columns of the first three by three data qubits. -/
def wr (i : ℕ) : ℕ := i / 3
/-- The column of a data qubit of the window. -/
def wc (i : ℕ) : ℕ := i % 3

/-- The squares of the window at the corner of a large patch. -/
def cornerI (a : ℕ) : ℕ := [0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3].getD a 0
/-- The second index. -/
def cornerJ (a : ℕ) : ℕ := [1, 3, 1, 2, 3, 0, 1, 2, 3, 1, 2, 3].getD a 0

/-- The squares of the window at the end of a strip with three rows. -/
def stripI (a : ℕ) : ℕ := [0, 0, 1, 1, 1, 2, 2, 2, 2, 3].getD a 0
/-- The second index. -/
def stripJ (a : ℕ) : ℕ := [1, 3, 1, 2, 3, 0, 1, 2, 3, 2].getD a 0

/-- The squares of the smallest patch. -/
def squareI (a : ℕ) : ℕ := [0, 1, 1, 1, 2, 2, 2, 3].getD a 0
/-- The second index. -/
def squareJ (a : ℕ) : ℕ := [1, 1, 2, 3, 0, 1, 2, 2].getD a 0

variable (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)
  (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2))

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- Patches with both sides at least four. -/
lemma four_le_corner (hh : 4 ≤ h) (hw : 4 ≤ w) (hex : c.IsExact (patch h w σ)) : 4 ≤ c.T2 := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  have hc : ∀ a < 12, Kept 4 4 (cornerI a) (cornerJ a) ∧ cornerI a < 4 ∧ cornerJ a < 4 := by decide +kernel
  have hkept : ∀ a < 12, Kept h w (cornerI a) (cornerJ a) := fun a ha =>
    (kept_small (Or.inr ⟨rfl, hh⟩) (Or.inr ⟨rfl, hw⟩) (hc a ha).2.1 (hc a ha).2.2).mp (hc a ha).1
  have W := patch_window h1 h2 (h0 := 4) (w0 := 4) (n := 9) (q := 12) (outs := 3858) (sup := WindowCorner.sup)
    wr wc cornerI cornerJ (Or.inr ⟨rfl, hh⟩) (Or.inr ⟨rfl, hw⟩) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine W.four_le (patch_commuting σ) (xs := WindowCorner.xs) (zs := WindowCorner.zs)
    (gx := WindowCorner.gx) (gz := WindowCorner.gz) (fun a ha => ?_) (fun a ha => ?_)
    (fun g hg => absurd hg List.not_mem_nil) (fun g hg => absurd hg List.not_mem_nil) (by decide +kernel)
    WindowCorner.excluded c hex
  · have key : ∀ a ∈ WindowCorner.xs, a < 12 ∧ ¬ (cornerI a + cornerJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_false (key a ha).2⟩
  · have key : ∀ a ∈ WindowCorner.zs, a < 12 ∧ (cornerI a + cornerJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_true (key a ha).2⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- Patches with three rows and at least four columns. -/
lemma four_le_strip (hh : h = 3) (hw : 4 ≤ w) (hex : c.IsExact (patch h w σ)) : 4 ≤ c.T2 := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  have hh' : 3 = h ∧ h < 4 ∨ 3 = 4 ∧ 4 ≤ h := Or.inl ⟨hh.symm, by omega⟩
  have hw' : 4 = w ∧ w < 4 ∨ 4 = 4 ∧ 4 ≤ w := Or.inr ⟨rfl, hw⟩
  have hc : ∀ a < 10, Kept 3 4 (stripI a) (stripJ a) ∧ stripI a < 4 ∧ stripJ a < 4 := by decide +kernel
  have hkept : ∀ a < 10, Kept h w (stripI a) (stripJ a) := fun a ha =>
    (kept_small hh' hw' (hc a ha).2.1 (hc a ha).2.2).mp (hc a ha).1
  have W := patch_window h1 h2 (h0 := 3) (w0 := 4) (n := 9) (q := 10) (outs := 274) (sup := WindowStrip.sup)
    wr wc stripI stripJ hh' hw' (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine W.four_le (patch_commuting σ) (xs := WindowStrip.xs) (zs := WindowStrip.zs)
    (gx := WindowStrip.gx) (gz := WindowStrip.gz) (fun a ha => ?_) (fun a ha => ?_)
    (fun g hg => absurd hg List.not_mem_nil) (fun g hg => ?_) (by decide +kernel)
    WindowStrip.excluded c hex
  · have key : ∀ a ∈ WindowStrip.xs, a < 10 ∧ ¬ (stripI a + stripJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_false (key a ha).2⟩
  · have key : ∀ a ∈ WindowStrip.zs, a < 10 ∧ (stripI a + stripJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_true (key a ha).2⟩
  · rw [List.mem_singleton.mp hg]
    refine ⟨by norm_num, _, row_even 0, fun i hi => ?_⟩
    have key : ∀ i < 9, wr i < 3 ∧ (if wr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 7 i) := by
      decide +kernel
    change (if (wr i % h : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- Patches with three columns and at least four rows.  This is the previous case after a quarter turn,
which exchanges the two types of checks. -/
lemma four_le_strip' (hh : 4 ≤ h) (hw : w = 3) (hex : c.IsExact (patch h w σ)) : 4 ≤ c.T2 := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  have hh' : 4 = h ∧ h < 4 ∨ 4 = 4 ∧ 4 ≤ h := Or.inr ⟨rfl, hh⟩
  have hw' : 3 = w ∧ w < 4 ∨ 3 = 4 ∧ 4 ≤ w := Or.inl ⟨hw.symm, by omega⟩
  have hc : ∀ a < 10, Kept 4 3 (stripJ a) (3 - stripI a) ∧ stripJ a < 4 ∧ 3 - stripI a < 4 := by
    decide +kernel
  have hkept : ∀ a < 10, Kept h w (stripJ a) (3 - stripI a) := fun a ha =>
    (kept_small hh' hw' (hc a ha).2.1 (hc a ha).2.2).mp (hc a ha).1
  have W := patch_window h1 h2 (h0 := 4) (w0 := 3) (n := 9) (q := 10) (outs := 274) (sup := WindowStrip.sup)
    wc (fun i => 2 - wr i) stripJ (fun a => 3 - stripI a) hh' hw' (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine W.four_le (patch_commuting σ) (xs := WindowStrip.zs) (zs := WindowStrip.xs)
    (gx := WindowStrip.gz) (gz := WindowStrip.gx) (fun a ha => ?_) (fun a ha => ?_)
    (fun g hg => ?_) (fun g hg => absurd hg List.not_mem_nil) (by decide +kernel)
    WindowStrip.excluded' c hex
  · have key : ∀ a ∈ WindowStrip.zs, a < 10 ∧ ¬ (stripJ a + (3 - stripI a)) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_false (key a ha).2⟩
  · have key : ∀ a ∈ WindowStrip.xs, a < 10 ∧ (stripJ a + (3 - stripI a)) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_true (key a ha).2⟩
  · rw [List.mem_singleton.mp hg]
    refine ⟨by norm_num, _, column_even 2, fun i hi => ?_⟩
    have key : ∀ i < 9, 2 - wr i < 3 ∧ (if 2 - wr i = 2 then (1 : ZMod 2) else 0) =
        bz (Nat.testBit 7 i) := by
      decide +kernel
    change (if ((2 - wr i) % w : ℕ) = 2 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1024 in
/-- The patch with three rows and three columns. -/
lemma four_le_square (hh : h = 3) (hw : w = 3) (hex : c.IsExact (patch h w σ)) : 4 ≤ c.T2 := by
  have h1 : 1 < h := by omega
  have h2 : 1 < w := by omega
  have hh' : 3 = h ∧ h < 4 ∨ 3 = 4 ∧ 4 ≤ h := Or.inl ⟨hh.symm, by omega⟩
  have hw' : 3 = w ∧ w < 4 ∨ 3 = 4 ∧ 4 ≤ w := Or.inl ⟨hw.symm, by omega⟩
  have hc : ∀ a < 8, Kept 3 3 (squareI a) (squareJ a) ∧ squareI a < 4 ∧ squareJ a < 4 := by decide +kernel
  have hkept : ∀ a < 8, Kept h w (squareI a) (squareJ a) := fun a ha =>
    (kept_small hh' hw' (hc a ha).2.1 (hc a ha).2.2).mp (hc a ha).1
  have W := patch_window h1 h2 (h0 := 3) (w0 := 3) (n := 9) (q := 8) (outs := 0) (sup := WindowSquare.sup)
    wr wc squareI squareJ hh' hw' (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine W.four_le (patch_commuting σ) (xs := WindowSquare.xs) (zs := WindowSquare.zs)
    (gx := WindowSquare.gx) (gz := WindowSquare.gz) (fun a ha => ?_) (fun a ha => ?_)
    (fun g hg => ?_) (fun g hg => ?_) (by decide +kernel)
    WindowSquare.excluded c hex
  · have key : ∀ a ∈ WindowSquare.xs, a < 8 ∧ ¬ (squareI a + squareJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_false (key a ha).2⟩
  · have key : ∀ a ∈ WindowSquare.zs, a < 8 ∧ (squareI a + squareJ a) % 2 = 0 := by decide +kernel
    exact ⟨(key a ha).1, by
      rw [kind_index h1 h2 (hkept a (key a ha).1)]
      exact decide_eq_true (key a ha).2⟩
  · rw [List.mem_singleton.mp hg]
    refine ⟨by norm_num, _, column_even 0, fun i hi => ?_⟩
    have key : ∀ i < 9, wc i < 3 ∧ (if wc i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 73 i) := by
      decide +kernel
    change (if (wc i % w : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2
  · rw [List.mem_singleton.mp hg]
    refine ⟨by norm_num, _, row_even 0, fun i hi => ?_⟩
    have key : ∀ i < 9, wr i < 3 ∧ (if wr i = 0 then (1 : ZMod 2) else 0) = bz (Nat.testBit 7 i) := by
      decide +kernel
    change (if (wr i % h : ℕ) = 0 then (1 : ZMod 2) else 0) = _
    rw [Nat.mod_eq_of_lt (by have := (key i hi).1; omega)]
    exact (key i hi).2

/-- **Three layers of two-qubit operations do not suffice** on any patch with both sides at least three. -/
theorem patch_four_le (hh : 3 ≤ h) (hw : 3 ≤ w) (hex : c.IsExact (patch h w σ)) : 4 ≤ c.T2 := by
  rcases Nat.lt_or_ge h 4 with h1 | h1 <;> rcases Nat.lt_or_ge w 4 with h2 | h2
  · exact four_le_square σ c (by omega) (by omega) hex
  · exact four_le_strip σ c (by omega) h2 hex
  · exact four_le_strip' σ c h1 (by omega) hex
  · exact four_le_corner σ c h1 h2 hex

/-- **Theorem 16 (Four layers on the rotated surface code).**  Let `h, w ≥ 3`, and let the connectivity
graph be the Tanner graph of the given checks of the `h × w` patch, with arbitrary signs.  Among all exact
circuits with arbitrary two-qubit operations, the minimum of `T₂` is four.  Four layers of CNOT gates attain
it, in a circuit with named primitives that prepares every check qubit in a counted layer and has depth
six. -/
theorem theorem_16 (hh : 3 ≤ h) (hw : 3 ≤ w) :
    IsLeast {t | ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ))
      (Fin (patch h w σ).r → ZMod 2), c.IsExact (patch h w σ) ∧ c.T2 = t} 4 ∧
    ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2),
      c.IsExact (patch h w σ) ∧ c.AllPrims ProgramGate ∧ CountsPreparation c ∧
        c.worstLayersWith QOp.IsCNOT = 4 ∧ c.T2 = 4 ∧ c.depth = 6 := by
  have h1 := patch_circuit (by omega) (by omega) σ
  refine ⟨⟨?_, ?_⟩, h1⟩
  · obtain ⟨c, h2, -, -, -, h3, -⟩ := h1
    exact ⟨c, h2, h3⟩
  · rintro t ⟨c, h2, rfl⟩
    exact patch_four_le σ c hh hw h2

end Patch

end C3
