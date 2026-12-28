import C3.New.PatchCode
import C3.New.Conventions

/-!
# The distance of the rotated surface code

The distance of the rotated `h × w` patch is `min h w` (`patch_distance`).  An operator of type `X` that commutes with the `Z` checks has
the same parity in every row, because the checks next to one line between two rows cover every column exactly once.  This parity vanishes on
stabilizers.  Since the code has one logical qubit, a nontrivial logical operator has an odd `X` part in every row or an odd `Z` part in
every column.  The statement `Squares.distance` applies to both conventions for the two Pauli types.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost Finset
open IntrinsicCost.Upstream.Lemma33 C3.Conventions

/-! ### A code with one logical qubit -/

section Pair

variable {D : Type} [Fintype D] [DecidableEq D]

/-- With one logical qubit, an operator that commutes with all checks and with two logical operators that anticommute with each other
is a stabilizer. -/
theorem mem_of_pair (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (hr : C.r + 1 = Fintype.card D) (a b : BinVec D)
    (ha : ∀ j, symp (C.bin j) a = 0) (hb : ∀ j, symp (C.bin j) b = 0) (hab : symp a b = 1) (v : BinVec D)
    (hv : ∀ j, symp (C.bin j) v = 0) (hva : symp v a = 0) (hvb : symp v b = 0) : v ∈ C.space := by
  have hmem : ∀ x : BinVec D, (∀ j, symp (C.bin j) x = 0) → x ∈ normalizer C.space := by
    intro x hx
    refine (mem_normalizer _ _).mpr fun y hy => ?_
    unfold PauliList.space at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hx j
    | zero => simp [symp]
    | add y z _ _ hy hz => rw [l33_symp_add_left, hy, hz, add_zero]
    | smul c y _ hy => rw [l33_symp_smul_left, hy, smul_zero]
  have hdim : Module.finrank (ZMod 2) (normalizer C.space) = C.r + 2 := by
    have hnd : (l33_B D).Nondegenerate := (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot).mpr (l33_B_ker D)
    have h1 := LinearMap.BilinForm.finrank_orthogonal hnd C.space
    have h2 : Module.finrank (ZMod 2) (BinVec D) = 2 * Fintype.card D := l33_finrank_bin D
    have h3 := l33_finrank_space C hI
    unfold normalizer
    rw [h1, h2, h3]
    omega
  let V : Submodule (ZMod 2) (BinVec D) := normalizer C.space ⊓ (LinearMap.ker ((l33_B D).flip a) ⊓ LinearMap.ker ((l33_B D).flip b))
  have hV : ∀ x, x ∈ V ↔ x ∈ normalizer C.space ∧ symp x a = 0 ∧ symp x b = 0 := fun x => Iff.rfl
  let P : Submodule (ZMod 2) (BinVec D) := Submodule.span (ZMod 2) (Set.range ![a, b])
  have hba : symp b a = 1 := by rw [l33_symp_comm, hab]
  have hself : ∀ x : BinVec D, symp x x = 0 := fun x => by
    unfold symp
    refine sum_eq_zero fun q _ => ?_
    rw [mul_comm (x (q, 1))]
    exact CharTwo.add_self_eq_zero _
  have haa : symp a a = 0 := hself a
  have hbb : symp b b = 0 := hself b
  have hval : ∀ c : Fin 2 → ZMod 2, symp (∑ i, c i • ![a, b] i) a = c 1 ∧ symp (∑ i, c i • ![a, b] i) b = c 0 := by
    intro c
    rw [Fin.sum_univ_two]
    change symp (c 0 • a + c 1 • b) a = c 1 ∧ symp (c 0 • a + c 1 • b) b = c 0
    rw [l33_symp_add_left, l33_symp_add_left, l33_symp_smul_left, l33_symp_smul_left, l33_symp_smul_left, l33_symp_smul_left, haa, hba, hab, hbb]
    simp
  have hPind : LinearIndependent (ZMod 2) ![a, b] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    obtain ⟨h1, h2⟩ := hval c
    rw [hc] at h1 h2
    have h0 : ∀ y : BinVec D, symp 0 y = 0 := fun y => by simp [symp]
    rw [h0] at h1 h2
    rcases fin2_cases i with rfl | rfl
    · exact h2.symm
    · exact h1.symm
  have hP : Module.finrank (ZMod 2) P = 2 := finrank_span_eq_card hPind
  have hinf : V ⊓ P = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨-, h3, h4⟩ := (hV x).mp h1
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h2
    obtain ⟨h5, h6⟩ := hval c
    rw [h3] at h5
    rw [h4] at h6
    rw [Fin.sum_univ_two, ← h5, ← h6, zero_smul, zero_smul, add_zero]
  have hle : V ⊔ P ≤ normalizer C.space := by
    refine sup_le inf_le_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rcases fin2_cases i with rfl | rfl
    · exact hmem a ha
    · exact hmem b hb
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V P
  have h2 := Submodule.finrank_mono hle
  rw [hinf, finrank_bot, hP] at h1
  rw [hdim] at h2
  have h3 : C.space ≤ V := by
    intro x hx
    have h4 : ∀ y : BinVec D, (∀ j, symp (C.bin j) y = 0) → symp x y = 0 := fun y hy => (mem_normalizer _ _).mp (hmem y hy) x hx
    refine (hV x).mpr ⟨hmem x fun j => ?_, h4 a ha, h4 b hb⟩
    exact l33_iso C hC (Submodule.subset_span ⟨j, rfl⟩) hx
  have h4 : C.space = V := by
    refine Submodule.eq_of_le_of_finrank_le h3 ?_
    rw [l33_finrank_space C hI]
    omega
  rw [h4]
  exact (hV v).mpr ⟨hmem v hv, hva, hvb⟩

end Pair

/-! ### Parities of rows and columns -/

/-- **All rows have the same parity** if the vector has an even number of ones on every square next to a line between two rows, where the
squares of one color are taken along each line. -/
theorem rows_equal {h w p : ℕ} (hp : p < 2) (x : Fin h × Fin w → ZMod 2)
    (hx : ∀ i j, 0 < i → i < h → j ≤ w → (i + j) % 2 = p → ∑ d, corner i d.1 * corner j d.2 * x d = 0) (r r' : Fin h) :
    ∑ c, x (r, c) = ∑ c, x (r', c) := by
  let R : ℕ → ZMod 2 := fun r => if hr : r < h then ∑ c, x (⟨r, hr⟩, c) else 0
  have hR : ∀ r : Fin h, R r.1 = ∑ c, x (r, c) := fun r => dif_pos r.2
  have step : ∀ i, 0 < i → i < h → R i = R (i - 1) := by
    intro i h0 h1
    let f : ℕ → ZMod 2 := fun j => if (i + j) % 2 = p then 1 else 0
    have h2 : ∑ j : Fin (w + 1), f j * ∑ d, corner i d.1 * corner j d.2 * x d = 0 := by
      refine sum_eq_zero fun j _ => ?_
      by_cases h3 : (i + (j : ℕ)) % 2 = p
      · rw [hx i j h0 h1 (Nat.lt_succ_iff.mp j.2) h3, mul_zero]
      · rw [show f j = 0 from if_neg h3, zero_mul]
    have h3 : ∑ j : Fin (w + 1), f j * ∑ d, corner i d.1 * corner j d.2 * x d = ∑ d : Fin h × Fin w, corner i d.1 * x d := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have h4 : ∑ j : Fin (w + 1), corner j d.2 * f j = 1 := by
        rw [sum_corner' d.2.2]
        change (if (i + (d.2 : ℕ)) % 2 = p then (1 : ZMod 2) else 0) + (if (i + ((d.2 : ℕ) + 1)) % 2 = p then 1 else 0) = 1
        by_cases h5 : (i + (d.2 : ℕ)) % 2 = p
        · rw [if_pos h5, if_neg (by omega), add_zero]
        · rw [if_neg h5, if_pos (by omega), zero_add]
      calc ∑ j : Fin (w + 1), f j * (corner i d.1 * corner j d.2 * x d) = ∑ j : Fin (w + 1), corner i d.1 * x d * (corner j d.2 * f j) :=
            sum_congr rfl fun j _ => by ring
        _ = corner i d.1 * x d := by rw [← mul_sum, h4, mul_one]
    have h4 : ∑ d : Fin h × Fin w, corner i d.1 * x d = ∑ r : Fin h, corner i r * R r := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun r _ => ?_
      rw [hR, mul_sum]
    rw [h3, h4, sum_corner, if_pos h1, if_pos ⟨h0, h1.le⟩] at h2
    have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact key _ _ h2
  have all : ∀ r : ℕ, r < h → R r = R 0 := by
    intro r
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih => exact fun h1 => (step (r + 1) (Nat.succ_pos r) h1).trans (ih (Nat.lt_of_succ_lt h1))
  rw [← hR, ← hR, all r r.2, all r' r'.2]

/-! ### Codes with squares as checks -/

variable {h w r : ℕ}

/-- The corners of a square that lie in the rectangle. -/
def square (h w i j : ℕ) (d : Fin h × Fin w) : ZMod 2 := corner i d.1 * corner j d.2

/-- A code whose checks are the squares of the rotated patch: `Z` checks at the squares with `i + j ≡ p` between two rows, including the half
squares on the left and right, and `X` checks at the squares of the other color between two columns, including the half squares at the top and
bottom. -/
structure Squares (h w p : ℕ) {r : ℕ} (kind : Fin r → Bool) (H : Fin r → Fin h × Fin w → ZMod 2) : Prop where
  color : p < 2
  commuting : ∀ σ, (cssCode kind H σ).Commuting
  indep : ∀ σ, (cssCode kind H σ).Indep
  count : r + 1 = h * w
  z_all : ∀ i j, 0 < i → i < h → j ≤ w → (i + j) % 2 = p → ∃ a, kind a = true ∧ H a = square h w i j
  x_all : ∀ i j, 0 < j → j < w → i ≤ h → (i + j) % 2 ≠ p → ∃ a, kind a = false ∧ H a = square h w i j
  z_form : ∀ a, kind a = true → ∃ i j, 0 < i ∧ i < h ∧ H a = square h w i j
  x_form : ∀ a, kind a = false → ∃ i j, 0 < j ∧ j < w ∧ H a = square h w i j

namespace Squares

variable {p : ℕ} {kind : Fin r → Bool} {H : Fin r → Fin h × Fin w → ZMod 2}

/-- `X` on the first column. -/
def colOp (hw : 0 < w) (d : Fin h × Fin w) : ZMod 2 := if d.2 = ⟨0, hw⟩ then 1 else 0

/-- `Z` on the first row. -/
def rowOp (hh : 0 < h) (d : Fin h × Fin w) : ZMod 2 := if d.1 = ⟨0, hh⟩ then 1 else 0

lemma sum_colOp (hw : 0 < w) (f : Fin h × Fin w → ZMod 2) : ∑ d, f d * colOp hw d = ∑ a, f (a, ⟨0, hw⟩) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (⟨0, hw⟩ : Fin w)]
  · unfold colOp
    rw [if_pos rfl, mul_one]
  · intro c _ hc
    unfold colOp
    rw [if_neg hc, mul_zero]
  · exact fun h => absurd (mem_univ _) h

lemma sum_rowOp (hh : 0 < h) (f : Fin h × Fin w → ZMod 2) : ∑ d, f d * rowOp hh d = ∑ c, f (⟨0, hh⟩, c) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (⟨0, hh⟩ : Fin h)]
  · unfold rowOp
    rw [if_pos rfl, mul_one]
  · intro a _ ha
    unfold rowOp
    rw [if_neg ha, mul_zero]
  · exact fun h => absurd (mem_univ _) h

/-- A square between two rows has an even number of corners in every column. -/
lemma even_corner {n i : ℕ} (h0 : 0 < i) (h1 : i < n) : ∑ a : Fin n, corner i a = 0 := by
  have h2 := sum_corner n i fun _ => 1
  simp only [mul_one] at h2
  rw [h2, if_pos h1, if_pos ⟨h0, h1.le⟩]
  decide

lemma symp_type (σ : Fin r → ZMod 2) (z : Bool) (g : Fin h × Fin w → ZMod 2) (a : Fin r) :
    symp ((cssCode kind H σ).bin a) (tvec z g) = if kind a = z then 0 else ∑ d, H a d * g d := by
  unfold symp
  cases hk : kind a <;> cases z <;> simp [cssCode, tvec, hk]

variable (S : Squares h w p kind H)
include S

lemma col_commutes (hw : 0 < w) (σ : Fin r → ZMod 2) (a : Fin r) : symp ((cssCode kind H σ).bin a) (tvec false (colOp (h := h) hw)) = 0 := by
  rw [symp_type]
  split_ifs with hk
  · rfl
  · obtain ⟨i, j, h0, h1, h2⟩ := S.z_form a (by simpa using hk)
    rw [sum_colOp, h2]
    change ∑ a : Fin h, corner i a * corner j 0 = 0
    rw [← sum_mul, even_corner h0 h1, zero_mul]

lemma row_commutes (hh : 0 < h) (σ : Fin r → ZMod 2) (a : Fin r) : symp ((cssCode kind H σ).bin a) (tvec true (rowOp (w := w) hh)) = 0 := by
  rw [symp_type]
  split_ifs with hk
  · rfl
  · obtain ⟨i, j, h0, h1, h2⟩ := S.x_form a (by simpa using hk)
    rw [sum_rowOp, h2]
    change ∑ c : Fin w, corner i 0 * corner j c = 0
    rw [← mul_sum, even_corner h0 h1, mul_zero]

omit S in
lemma anticommute (hh : 0 < h) (hw : 0 < w) : symp (tvec false (colOp (h := h) hw)) (tvec true (rowOp (w := w) hh)) = 1 := by
  have h1 : symp (tvec false (colOp (h := h) hw)) (tvec true (rowOp (w := w) hh)) = ∑ d, colOp hw d * rowOp hh d := by
    unfold symp
    simp [tvec]
  rw [h1, sum_rowOp, Finset.sum_eq_single (⟨0, hw⟩ : Fin w)]
  · exact if_pos rfl
  · exact fun c _ hc => if_neg hc
  · exact fun h => absurd (mem_univ _) h

/-- **The two alternatives for a nontrivial logical operator**: an odd `X` part in every row, or an odd `Z` part in every column. -/
theorem odd (hh : 0 < h) (hw : 0 < w) (σ : Fin r → ZMod 2) (v : BinVec (Fin h × Fin w)) (hv : ∀ j, symp ((cssCode kind H σ).bin j) v = 0)
    (hS : v ∉ (cssCode kind H σ).space) : (∀ a, ∑ c, v ((a, c), 0) = 1) ∨ ∀ c, ∑ a, v ((a, c), 1) = 1 := by
  have hsym : ∀ a : Fin r, symp ((cssCode kind H σ).bin a) v = ∑ d, H a d * v (d, bif kind a then 0 else 1) := by
    intro a
    rw [l33_symp_comm, symp_css_left]
    exact sum_congr rfl fun d _ => mul_comm _ _
  have hrow : ∀ a a' : Fin h, ∑ c, v ((a, c), 0) = ∑ c, v ((a', c), 0) := by
    refine rows_equal S.color (fun d => v (d, 0)) fun i j h0 h1 h2 h3 => ?_
    obtain ⟨a, ha, he⟩ := S.z_all i j h0 h1 h2 h3
    have h4 := hsym a
    rw [hv a, ha, he] at h4
    exact h4.symm
  have hcol : ∀ c c' : Fin w, ∑ a, v ((a, c), 1) = ∑ a, v ((a, c'), 1) := by
    refine rows_equal (p := 1 - p) (by omega) (fun d => v ((d.2, d.1), 1)) fun i j h0 h1 h2 h3 => ?_
    obtain ⟨a, ha, he⟩ := S.x_all j i h0 h1 h2 (by have := S.color; omega)
    have h4 := hsym a
    rw [hv a, ha, he] at h4
    rw [Fintype.sum_prod_type_right]
    rw [Fintype.sum_prod_type] at h4
    refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_) h4.symm
    unfold square
    rw [mul_comm (corner i _)]
    rfl
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have h10 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  refine hS (mem_of_pair _ (S.commuting σ) (S.indep σ) ?_ (tvec false (colOp (h := h) hw)) (tvec true (rowOp (w := w) hh))
    (S.col_commutes hw σ) (S.row_commutes hh σ) (anticommute hh hw) v hv ?_ ?_)
  · change r + 1 = _
    rw [S.count, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · have h3 : symp v (tvec false (colOp (h := h) hw)) = ∑ d, v (d, 1) * colOp hw d := by
      unfold symp
      simp [tvec]
    rw [h3, sum_colOp, hcol _ c]
    exact h10 _ hc
  · have h3 : symp v (tvec true (rowOp (w := w) hh)) = ∑ d, v (d, 0) * rowOp hh d := by
      unfold symp
      simp [tvec]
    rw [h3, sum_rowOp, hrow _ a]
    exact h10 _ ha

/-- **The distance of the rotated patch is `min h w`.** -/
theorem distance (hh : 0 < h) (hw : 0 < w) (σ : Fin r → ZMod 2) : (cssCode kind H σ).distance = (min h w : ℕ) := by
  have hC := S.commuting σ
  have hI := S.indep σ
  have hbs : ∀ (z : Bool) (g : Fin h × Fin w → ZMod 2), bsupp (tvec z g) = univ.filter fun d => g d ≠ 0 := by
    intro z g
    unfold bsupp
    refine filter_congr fun d _ => ?_
    cases z <;> simp [tvec]
  apply le_antisymm
  · have h1 := distance_le hC hI (tvec false (colOp (h := h) hw)) (tvec true (rowOp (w := w) hh))
      (fun j => by rw [l33_symp_comm]; exact S.col_commutes hw σ j) (S.row_commutes hh σ) (by rw [anticommute hh hw]; exact one_ne_zero)
    have h2 := distance_le hC hI (tvec true (rowOp (w := w) hh)) (tvec false (colOp (h := h) hw))
      (fun j => by rw [l33_symp_comm]; exact S.row_commutes hh σ j) (S.col_commutes hw σ)
      (by rw [l33_symp_comm, anticommute hh hw]; exact one_ne_zero)
    have h3 : (bsupp (tvec false (colOp (h := h) hw))).card = h := by
      rw [hbs]
      refine Eq.trans ?_ (Finset.card_fin h)
      refine (card_bij (fun a _ => (a, (⟨0, hw⟩ : Fin w))) (fun a _ => ?_) (fun a _ b _ hab => congrArg Prod.fst hab) fun d hd => ?_).symm
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [colOp, if_pos rfl]
        exact one_ne_zero
      · obtain ⟨-, h4⟩ := mem_filter.mp hd
        refine ⟨d.1, mem_univ _, Prod.ext rfl ?_⟩
        by_contra h5
        exact h4 (if_neg fun h6 => h5 h6.symm)
    have h4 : (bsupp (tvec true (rowOp (w := w) hh))).card = w := by
      rw [hbs]
      refine Eq.trans ?_ (Finset.card_fin w)
      refine (card_bij (fun c _ => ((⟨0, hh⟩ : Fin h), c)) (fun c _ => ?_) (fun a _ b _ hab => congrArg Prod.snd hab) fun d hd => ?_).symm
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [rowOp, if_pos rfl]
        exact one_ne_zero
      · obtain ⟨-, h4⟩ := mem_filter.mp hd
        refine ⟨d.2, mem_univ _, Prod.ext ?_ rfl⟩
        by_contra h5
        exact h4 (if_neg fun h6 => h5 h6.symm)
    rw [h3] at h1
    rw [h4] at h2
    rcases min_choice h w with h5 | h5 <;> rw [h5]
    · exact h1
    · exact h2
  · rw [IntrinsicCost.Audit.distance_eq_symplectic hC hI]
    refine le_iInf₂ fun v hv => ?_
    refine Nat.cast_le.mpr ?_
    have hne : ∀ {ι : Type} [Fintype ι] (f : ι → ZMod 2), ∑ i, f i = 1 → ∃ i, f i ≠ 0 := by
      intro ι _ f hf
      by_contra hcon
      push Not at hcon
      rw [sum_eq_zero fun i _ => hcon i] at hf
      exact absurd hf (by decide)
    rcases S.odd hh hw σ v (fun j => by rw [l33_symp_comm]; exact hv.1 j) hv.2 with h1 | h1
    · refine (min_le_left h w).trans ?_
      choose c hc using fun a => hne _ (h1 a)
      calc h = (univ : Finset (Fin h)).card := (Finset.card_fin h).symm
        _ ≤ (bsupp v).card := by
          refine card_le_card_of_injOn (fun a => (a, c a)) (fun a _ => ?_) fun a _ b _ hab => congrArg Prod.fst hab
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, Or.inl (hc a)⟩)
    · refine (min_le_right h w).trans ?_
      choose a ha using fun c => hne _ (h1 c)
      calc w = (univ : Finset (Fin w)).card := (Finset.card_fin w).symm
        _ ≤ (bsupp v).card := by
          refine card_le_card_of_injOn (fun c => (a c, c)) (fun c _ => ?_) fun a _ b _ hab => congrArg Prod.snd hab
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, Or.inr (ha c)⟩)

end Squares

/-- The patch of the article has its `Z` checks at the squares with even `i + j`. -/
theorem patch_squares (hh : 0 < h) (hw : 0 < w) : Squares h w 0 (patchKind h w) (patchRow h w) where
  color := by decide
  commuting := patch_commuting
  indep := patch_indep hh hw
  count := card_cell hh hw
  z_all := fun i j h0 h1 h2 h3 => by
    have hk : Kept h w i j := by
      unfold Kept
      omega
    refine ⟨(patchCell h w).symm ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hk⟩, ?_, ?_⟩
    · unfold patchKind
      rw [Equiv.apply_symm_apply]
      exact decide_eq_true h3
    · funext d
      unfold patchRow
      rw [Equiv.apply_symm_apply]
      rfl
  x_all := fun i j h0 h1 h2 h3 => by
    have hk : Kept h w i j := by
      unfold Kept
      omega
    refine ⟨(patchCell h w).symm ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), hk⟩, ?_, ?_⟩
    · unfold patchKind
      rw [Equiv.apply_symm_apply]
      exact decide_eq_false h3
    · funext d
      unfold patchRow
      rw [Equiv.apply_symm_apply]
      rfl
  z_form := fun a ha => by
    have h1 := of_decide_eq_true ha
    have h2 := (patchCell h w a).2
    refine ⟨(patchCell h w a).1.1, (patchCell h w a).1.2, ?_, ?_, rfl⟩ <;>
    · unfold Kept at h2
      omega
  x_form := fun a ha => by
    have h1 := of_decide_eq_false ha
    have h2 := (patchCell h w a).2
    refine ⟨(patchCell h w a).1.1, (patchCell h w a).1.2, ?_, ?_, rfl⟩ <;>
    · unfold Kept at h2
      omega

/-- **The rotated `h × w` patch has distance `min h w`.** -/
theorem patch_distance (hh : 0 < h) (hw : 0 < w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) : (patch h w σ).distance = (min h w : ℕ) :=
  (patch_squares hh hw).distance hh hw σ

end C3
