import C3.New.LegStrip
import C3.New.Theorem16

/-!
# Strips of the rotated patch

Appendix F uses three facts about the stabilizers of the `h × w` patch.

* `patch_normalizer`: the Pauli operators that commute with all checks are the products of checks, one `X` operator on a
  column and one `Z` operator on a row.  The column and the row can be chosen freely.
* `patch_window'`: a strip at one end of the patch meets a fixed list of checks, for every length of the patch.
* `strip_numbers`: the numbers `λ(A,B)` for subsets `A`, `B` of the strip follow from a fixed binary matrix, for every
  length of the patch.

The five strips at the end are the first three columns of a patch with three rows, the first two columns of a patch with
four rows, the same two after exchange of rows and columns, and the whole `3 × 3` patch.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

/-! ### Operators of one type -/

section Typed

variable {D : Type} [Fintype D] [DecidableEq D]

lemma symp_typed_self (b : Fin 2) (f g : D → ZMod 2) : symp (typed b f) (typed b g) = 0 := by
  unfold symp typed
  refine Finset.sum_eq_zero fun q _ => ?_
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl <;> simp

lemma symp_typed (b : Fin 2) (f g : D → ZMod 2) : symp (typed b f) (typed (b + 1) g) = ∑ d, f d * g d := by
  unfold symp typed
  refine Finset.sum_congr rfl fun q _ => ?_
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl <;> simp

/-- An operator of one type commutes with all checks if it meets every check of the other type evenly. -/
lemma typed_mem {r : ℕ} {kind : Fin r → Bool} {H : Fin r → D → ZMod 2} {σ : Fin r → ZMod 2} (b : Fin 2) (f : D → ZMod 2)
    (h : ∀ a, (bif kind a then (1 : Fin 2) else 0) ≠ b → ∑ d, H a d * f d = 0) :
    typed b f ∈ normalizer (cssCode kind H σ).space := by
  rw [mem_normalizer]
  intro w hw
  refine Submodule.span_induction (p := fun w _ => symp w (typed b f) = 0) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, rfl⟩
    change symp (typed (bif kind a then 1 else 0) (H a)) (typed b f) = 0
    by_cases hb : (bif kind a then (1 : Fin 2) else 0) = b
    · rw [hb]
      exact symp_typed_self _ _ _
    · have key : ∀ x b : Fin 2, x ≠ b → b = x + 1 := by decide
      rw [key _ _ hb, symp_typed]
      exact h a hb
  · unfold symp
    exact Finset.sum_eq_zero fun q _ => by simp
  · intro x y _ _ hx hy
    rw [Upstream.Lemma33.l33_symp_add_left, hx, hy, add_zero]
  · intro c x _ hx
    rw [Upstream.Lemma33.l33_symp_smul_left, hx, smul_zero]

end Typed

/-! ### The logical operators of the patch -/

section Patch

variable {h w : ℕ}

/-- The data qubits in column `x`. -/
def colOp (h w x : ℕ) : Fin h × Fin w → ZMod 2 := fun d => if (d.2 : ℕ) = x then 1 else 0

/-- The data qubits in row `z`. -/
def rowOp (h w z : ℕ) : Fin h × Fin w → ZMod 2 := fun d => if (d.1 : ℕ) = z then 1 else 0

lemma col_row {x z : ℕ} (hx : x < w) (hz : z < h) : ∑ d : Fin h × Fin w, colOp h w x d * rowOp h w z d = 1 := by
  rw [Finset.sum_eq_single (⟨⟨z, hz⟩, ⟨x, hx⟩⟩ : Fin h × Fin w)]
  · unfold colOp rowOp
    rw [if_pos rfl, if_pos rfl, one_mul]
  · intro d _ hd
    unfold colOp rowOp
    by_cases h1 : (d.2 : ℕ) = x
    · by_cases h2 : (d.1 : ℕ) = z
      · exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hd
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h1
    exact absurd (Finset.mem_univ _) h1

variable (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- The `X` operator on a column commutes with all checks. -/
lemma col_mem (x : ℕ) : typed 0 (colOp h w x) ∈ normalizer (patch h w σ).space := by
  refine typed_mem 0 _ fun a ha => column_even x a ?_
  cases h1 : patchKind h w a
  · rw [h1] at ha
    exact absurd rfl ha
  · rfl

/-- The `Z` operator on a row commutes with all checks. -/
lemma row_mem (z : ℕ) : typed 1 (rowOp h w z) ∈ normalizer (patch h w σ).space := by
  refine typed_mem 1 _ fun a ha => row_even z a ?_
  cases h1 : patchKind h w a
  · rfl
  · rw [h1] at ha
    exact absurd rfl ha

lemma patch_isotropic : (patch h w σ).space ≤ normalizer (patch h w σ).space := isotropic_space (patch_commuting σ)

/-- The checks and two independent logical operators generate all Pauli operators that commute with the checks. -/
lemma patch_finrank (hh : 0 < h) (hw : 0 < w) :
    Module.finrank (ZMod 2) (normalizer (patch h w σ).space) = Module.finrank (ZMod 2) (patch h w σ).space + 2 := by
  have h1 : Module.finrank (ZMod 2) (patch h w σ).space = Fintype.card (Cell h w) := by
    have h2 := finrank_span_eq_card (patch_indep hh hw σ)
    rw [Fintype.card_fin] at h2
    exact h2
  have h2 := finrank_normalizer (patch h w σ).space
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← card_cell hh hw] at h2
  omega

/-- **The Pauli operators that commute with all checks of the patch**: products of checks, the `X` operator on a
column and the `Z` operator on a row. -/
theorem patch_normalizer (hh : 0 < h) (hw : 0 < w) {x z : ℕ} (hx : x < w) (hz : z < h) :
    normalizer (patch h w σ).space = (patch h w σ).space ⊔
      Submodule.span (ZMod 2) (Set.range ![typed 0 (colOp h w x), typed (0 + 1) (rowOp h w z)]) :=
  normalizer_two (patch_isotropic σ) (col_mem σ x) (row_mem σ z) ((symp_typed 0 _ _).trans (col_row hx hz)) (patch_finrank σ hh hw)

/-- The same with the two operators in the other order. -/
theorem patch_normalizer' (hh : 0 < h) (hw : 0 < w) {x z : ℕ} (hx : x < w) (hz : z < h) :
    normalizer (patch h w σ).space = (patch h w σ).space ⊔
      Submodule.span (ZMod 2) (Set.range ![typed 1 (rowOp h w z), typed (1 + 1) (colOp h w x)]) := by
  refine normalizer_two (patch_isotropic σ) (row_mem σ z) (col_mem σ x) ?_ (patch_finrank σ hh hw)
  refine (symp_typed 1 _ _).trans (Eq.trans (Finset.sum_congr rfl fun d _ => mul_comm _ _) (col_row hx hz))

/-! ### Windows -/

/-- Near one corner the squares do not depend on the lengths. -/
lemma kept_small' {h0 w0 i j : ℕ} (hh : h0 = h ∨ i < h0 ∧ h0 ≤ h) (hw : w0 = w ∨ j < w0 ∧ w0 ≤ w) :
    Kept h0 w0 i j ↔ Kept h w i j := by
  unfold Kept
  omega

/-- **A window at a corner of the patch.**  In each direction either the length is known, or the window and its checks
stay away from the other end. -/
lemma patch_window' (hh1 : 1 < h) (hw1 : 1 < w) {h0 w0 n q outs : ℕ} {sup : List ℕ} (dr dc ci cj : ℕ → ℕ)
    (hh : h0 = h ∨ (∀ i < n, dr i + 1 < h0) ∧ (∀ a < q, ci a < h0) ∧ h0 ≤ h)
    (hw : w0 = w ∨ (∀ i < n, dc i + 1 < w0) ∧ (∀ a < q, cj a < w0) ∧ w0 ≤ w)
    (hsize : sup.length = q) (hsmall : ∀ a < q, sup.getD a 0 < 2 ^ n)
    (hd : ∀ i < n, dr i < h0 ∧ dc i < w0)
    (hc : ∀ a < q, Kept h0 w0 (ci a) (cj a))
    (h1 : ∀ i < n, ∀ i' < n, dr i = dr i' → dc i = dc i' → i = i')
    (h2 : ∀ a < q, ∀ a' < q, ci a = ci a' → cj a = cj a' → a = a')
    (h3 : ∀ a < q, ∀ i < n, decide (Touch (ci a) (cj a) (dr i) (dc i)) = (sup.getD a 0).testBit i)
    (h4 : ∀ i < n, ∀ x < h0 + 1, ∀ y < w0 + 1, Kept h0 w0 x y → Touch x y (dr i) (dc i) →
      ∃ a ∈ List.range q, ci a = x ∧ cj a = y)
    (h5 : ∀ a < q, outs.testBit a = false → ∀ r < h0, ∀ c < w0, Touch (ci a) (cj a) r c →
      ∃ i ∈ List.range n, dr i = r ∧ dc i = c) :
    (∀ a < q, Kept h w (ci a) (cj a)) ∧ Window (patchRow h w) n q outs sup (fun i => patchData (by omega) (by omega) (dr i) (dc i))
      (fun a => patchIndex hh1 hw1 (ci a) (cj a)) := by
  have hh' : h0 ≤ h := by rcases hh with rfl | ⟨-, -, h⟩ <;> omega
  have hw' : w0 ≤ w := by rcases hw with rfl | ⟨-, -, h⟩ <;> omega
  have hdat : ∀ i < n, dr i % h = dr i ∧ dc i % w = dc i := fun i hi => by
    obtain ⟨e1, e2⟩ := hd i hi
    exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  have hkept : ∀ a < q, Kept h w (ci a) (cj a) := fun a ha =>
    (kept_small' (hh.imp id fun e => ⟨e.2.1 a ha, e.2.2⟩) (hw.imp id fun e => ⟨e.2.1 a ha, e.2.2⟩)).mp (hc a ha)
  have hval : ∀ a < q, ∀ d : Fin h × Fin w, patchRow h w (patchIndex hh1 hw1 (ci a) (cj a)) d ≠ 0 ↔
      Touch (ci a) (cj a) d.1 d.2 := fun a ha d => by
    rw [patchRow_ne_zero, (patchCell_index hh1 hw1 (hkept a ha)).1,
      (patchCell_index hh1 hw1 (hkept a ha)).2]
    rfl
  refine ⟨hkept, hsize, hsmall, fun i hi i' hi' e => ?_, fun a ha a' ha' e => ?_, fun a ha i hi => ?_,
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
    obtain ⟨e1, e2⟩ := hd i hi
    have hk := (patchCell h w j).2
    have hk' : Kept h0 w0 ((patchCell h w j).1.1 : ℕ) ((patchCell h w j).1.2 : ℕ) :=
      (kept_small' (hh.imp id fun e => ⟨by have := e.1 i hi; omega, e.2.2⟩)
        (hw.imp id fun e => ⟨by have := e.1 i hi; omega, e.2.2⟩)).mpr hk
    obtain ⟨a, ha, e3, e4⟩ := h4 i hi ((patchCell h w j).1.1 : ℕ) (by omega) ((patchCell h w j).1.2 : ℕ)
      (by omega) hk' hj
    rw [List.mem_range] at ha
    refine ⟨a, ha, (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))⟩
    · rw [(patchCell_index hh1 hw1 (hkept a ha)).1, e3]
    · rw [(patchCell_index hh1 hw1 (hkept a ha)).2, e4]
  · have e1 := (hval a ha d).mp hd'
    have e4 : (d.1 : ℕ) < h0 ∧ (d.2 : ℕ) < w0 := by
      have h6 := d.1.2
      have h7 := d.2.2
      unfold Touch at e1
      constructor
      · rcases hh with rfl | ⟨-, e, -⟩
        · exact h6
        · have := e a ha
          omega
      · rcases hw with rfl | ⟨-, e, -⟩
        · exact h7
        · have := e a ha
          omega
    obtain ⟨i, hi, e5, e6⟩ := h5 a ha h0' d.1 e4.1 d.2 e4.2 e1
    rw [List.mem_range] at hi
    refine ⟨i, hi, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change (d.1 : ℕ) = dr i % h
      rw [(hdat i hi).1, e5]
    · change (d.2 : ℕ) = dc i % w
      rw [(hdat i hi).2, e6]

/-- **The numbers `λ(A,B)` on a strip of the patch** follow from the packed rows `T`. -/
theorem strip_numbers (hh1 : 1 < h) (hw1 : 1 < w) {n q outs m T : ℕ} {sup : List ℕ} {dq : ℕ → Fin h × Fin w} {ci cj : ℕ → ℕ}
    (hkept : ∀ a < q, Kept h w (ci a) (cj a)) (W : Window (patchRow h w) n q outs sup dq (fun a => patchIndex hh1 hw1 (ci a) (cj a)))
    (hn : 0 < n) (t : Fin 2) (ty : ℕ)
    (hty : ∀ a < q, ty.testBit a = decide (¬ (bif decide ((ci a + cj a) % 2 = 0) then (1 : Fin 2) else 0) = t))
    {fx fz : Fin h × Fin w → ZMod 2}
    (hN : normalizer (patch h w σ).space =
      (patch h w σ).space ⊔ Submodule.span (ZMod 2) (Set.range ![typed t fx, typed (t + 1) fz])) (gx gz : ℕ)
    (hgx : gx < 2 ^ n) (hfx : ∀ i < n, fx (dq i) = bz (gx.testBit i)) (hgz : gz < 2 ^ n)
    (hfz : ∀ i < n, fz (dq i) = bz (gz.testBit i)) (hT : packR (4 * n) (legRows n ty sup gx gz) = T)
    (hm : (legRows n ty sup gx gz).length = m) :
    Strip (patch h w σ) n q (widen n outs sup) dq (fun a => patchIndex hh1 hw1 (ci a) (cj a)) ∧
      ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand (patch h w σ).space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) =
        rankAt n m T (ones (4 * n) m) A B := by
  have hS : Strip (patch h w σ) n q (widen n outs sup) dq (fun a => patchIndex hh1 hw1 (ci a) (cj a)) := window_strip W
  refine ⟨hS, strip_rank (patch_commuting σ) hS hn (window_rows W (patch_commuting σ) t (fun a ha => ?_) hN hgx hfx hgz hfz) hT hm⟩
  rw [hty a ha, kind_index hh1 hw1 (hkept a ha)]

end Patch

end C3.Legs
