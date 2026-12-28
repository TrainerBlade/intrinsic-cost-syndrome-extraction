import C3.New.CutCount
import C3.New.PatchCode
import C3.New.RankBounds
import C3.New.Window

/-!
# Two cuts of the rotated surface code

The proof of Theorem 16 for two-qubit operations of operator Schmidt rank at most two, as in the paper.
The region `rowsRegion b` contains the top row of data qubits, all check qubits adjacent to that row and the data
qubits of the second row whose column has parity `b`.  Every edge at a data qubit of the second row is a
boundary edge of exactly one of the two regions, and no other edge is a boundary edge of either region.  Each
region has intrinsic cost `2 w - 1`, so `w T₂ ≥ 4 w - 2`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Coefficients

variable {h w : ℕ}

/-- A coefficient for every square, zero for the squares that are not retained or have the other type. -/
noncomputable def coef (h w : ℕ) (p : ℕ) (g : Fin (Fintype.card (Cell h w)) → ZMod 2) (i j : ℕ) : ZMod 2 :=
  if hk : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j ∧ (i + j) % 2 = p then
    g ((patchCell h w).symm ⟨(⟨i, hk.1⟩, ⟨j, hk.2.1⟩), hk.2.2.1⟩) else 0

lemma coef_eq_zero {p : ℕ} {g : Fin (Fintype.card (Cell h w)) → ZMod 2} {i j : ℕ}
    (hk : ¬ (Kept h w i j ∧ (i + j) % 2 = p)) : coef h w p g i j = 0 :=
  dif_neg fun h' => hk h'.2.2

lemma coef_cell (p : ℕ) (g : Fin (Fintype.card (Cell h w)) → ZMod 2) (a : Fin (Fintype.card (Cell h w)))
    (ha : ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 = p) :
    coef h w p g (patchCell h w a).1.1 (patchCell h w a).1.2 = g a := by
  unfold coef
  rw [dif_pos ⟨(patchCell h w a).1.1.2, (patchCell h w a).1.2.2, (patchCell h w a).2, ha⟩]
  exact congrArg g ((patchCell h w).symm_apply_apply a)

/-- The value of a product of checks at one data qubit, for the `X` part (`p = 1`) and the `Z` part
(`p = 0`). -/
lemma sum_coef (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) (g : Fin (Fintype.card (Cell h w)) → ZMod 2)
    {p : ℕ} (hp : p < 2) {r c : ℕ} (hr : r < h) (hc : c < w) :
    ∑ a, g a * (patch h w σ).bin a ((⟨r, hr⟩, ⟨c, hc⟩), if p = 1 then 0 else 1) =
      coef h w p g r c + coef h w p g r (c + 1) +
        (coef h w p g (r + 1) c + coef h w p g (r + 1) (c + 1)) := by
  classical
  have h2 : ∀ a : Fin (Fintype.card (Cell h w)),
      g a * (patch h w σ).bin a ((⟨r, hr⟩, ⟨c, hc⟩), if p = 1 then 0 else 1) =
        (fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * coef h w p g q.1 q.2))
          (patchCell h w a).1 := by
    intro a
    change g a * (if (if p = 1 then (0 : Fin 2) else 1) = (bif patchKind h w a then 1 else 0)
      then patchRow h w a (⟨r, hr⟩, ⟨c, hc⟩) else 0) =
        corner _ r * (corner _ c * coef h w p g _ _)
    unfold patchKind patchRow
    by_cases e : ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 = 0
    · rw [decide_eq_true e, cond_true]
      by_cases e' : p = 1
      · rw [if_pos e', if_neg (by decide), coef_eq_zero fun h' => by have := h'.2; omega]
        ring
      · rw [if_neg e', if_pos rfl, coef_cell p g a (by omega)]
        ring
    · rw [decide_eq_false e, cond_false]
      by_cases e' : p = 1
      · rw [if_pos e', if_pos rfl, coef_cell p g a (by omega)]
        ring
      · rw [if_neg e', if_neg (by decide), coef_eq_zero fun h' => by have := h'.2; omega]
        ring
  refine (Finset.sum_congr rfl fun a _ => h2 a).trans ?_
  refine ((patchCell h w).sum_comp fun q : Cell h w =>
    (fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * coef h w p g q.1 q.2)) q.1).trans ?_
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin (h + 1) × Fin (w + 1) => Kept h w q.1 q.2)
      (fun q => by rw [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨Finset.mem_univ _, h'⟩⟩)
      fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * coef h w p g q.1 q.2)]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin (h + 1) × Fin (w + 1) => Kept h w q.1 q.2),
      corner q.1 r * (corner q.2 c * coef h w p g q.1 q.2) =
        ∑ q : Fin (h + 1) × Fin (w + 1), corner q.1 r * (corner q.2 c * coef h w p g q.1 q.2) := by
    refine Finset.sum_filter_of_ne fun q _ hq => ?_
    by_contra hk
    refine hq ?_
    rw [coef_eq_zero fun h' => hk h'.1, mul_zero, mul_zero]
  rw [h3, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [sum_corner' hr fun i => ∑ j : Fin (w + 1), corner j c * coef h w p g i j,
    sum_corner' hc fun j => coef h w p g r j, sum_corner' hc fun j => coef h w p g (r + 1) j]

lemma coef_top (g : Fin (Fintype.card (Cell h w)) → ZMod 2) (j : ℕ) : coef h w 0 g 0 j = 0 :=
  coef_eq_zero fun h' => by
    have h1 := h'.1
    have h2 := h'.2
    unfold Kept at h1
    omega

lemma coef_bottom (g : Fin (Fintype.card (Cell h w)) → ZMod 2) (j : ℕ) : coef h w 0 g h j = 0 :=
  coef_eq_zero fun h' => by
    have h1 := h'.1
    have h2 := h'.2
    unfold Kept at h1
    omega

lemma coef_left (g : Fin (Fintype.card (Cell h w)) → ZMod 2) (i : ℕ) : coef h w 1 g i 0 = 0 :=
  coef_eq_zero fun h' => by
    have h1 := h'.1
    have h2 := h'.2
    unfold Kept at h1
    omega

/-- Of two neighboring squares only one has the given type. -/
lemma coef_pair {p : ℕ} (g : Fin (Fintype.card (Cell h w)) → ZMod 2) {i c : ℕ}
    (e : coef h w p g i c + coef h w p g i (c + 1) = 0) :
    coef h w p g i c = 0 ∧ coef h w p g i (c + 1) = 0 := by
  by_cases h1 : (i + c) % 2 = p
  · have h2 : coef h w p g i (c + 1) = 0 := coef_eq_zero fun h' => by have := h'.2; omega
    rw [h2, add_zero] at e
    exact ⟨e, h2⟩
  · have h2 : coef h w p g i c = 0 := coef_eq_zero fun h' => h1 h'.2
    rw [h2, zero_add] at e
    exact ⟨h2, e⟩

/-- If the squares below a complete row of data qubits have coefficient zero, so have those above it, and
conversely. -/
lemma coef_row {p : ℕ} (hw : 0 < w) (g : Fin (Fintype.card (Cell h w)) → ZMod 2) {i i' : ℕ}
    (e : ∀ c < w, coef h w p g i c + coef h w p g i (c + 1) +
      (coef h w p g i' c + coef h w p g i' (c + 1)) = 0) (h0 : ∀ j ≤ w, coef h w p g i' j = 0) :
    ∀ j ≤ w, coef h w p g i j = 0 := by
  have h1 : ∀ c < w, coef h w p g i c = 0 ∧ coef h w p g i (c + 1) = 0 := fun c hc => by
    have h2 := e c hc
    rw [h0 c hc.le, h0 (c + 1) hc, add_zero, add_zero] at h2
    exact coef_pair g h2
  intro j hj
  by_cases hj' : j < w
  · exact (h1 j hj').1
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by omega⟩
    exact (h1 c (by omega)).2

/-- The `X` checks restrict to the successive edges of a path on a complete row. -/
lemma coef_path (g : Fin (Fintype.card (Cell h w)) → ZMod 2) {r : ℕ}
    (e : ∀ c < w, coef h w 1 g r c + coef h w 1 g r (c + 1) +
      (coef h w 1 g (r + 1) c + coef h w 1 g (r + 1) (c + 1)) = 0) :
    ∀ j ≤ w, coef h w 1 g r j = 0 ∧ coef h w 1 g (r + 1) j = 0 := by
  have h2 : ∀ j ≤ w, coef h w 1 g r j + coef h w 1 g (r + 1) j = 0 := by
    intro j
    induction j with
    | zero => intro _; rw [coef_left, coef_left, add_zero]
    | succ c ih =>
      intro hc
      have e1 := e c hc
      have e2 := ih (by omega)
      calc coef h w 1 g r (c + 1) + coef h w 1 g (r + 1) (c + 1) =
          (coef h w 1 g r c + coef h w 1 g r (c + 1) +
            (coef h w 1 g (r + 1) c + coef h w 1 g (r + 1) (c + 1))) -
              (coef h w 1 g r c + coef h w 1 g (r + 1) c) := by ring
        _ = 0 := by rw [e1, e2, sub_zero]
  intro j hj
  have e1 := h2 j hj
  by_cases h1 : (r + j) % 2 = 1
  · have h3 : coef h w 1 g (r + 1) j = 0 := coef_eq_zero fun h' => by have := h'.2; omega
    rw [h3, add_zero] at e1
    exact ⟨e1, h3⟩
  · have h3 : coef h w 1 g r j = 0 := coef_eq_zero fun h' => h1 h'.2
    rw [h3, zero_add] at e1
    exact ⟨h3, e1⟩

end Coefficients

/-! ### The two regions -/

section Regions

variable (h w : ℕ)

/-- The data qubits of the region with parity `b`: the top row and the data qubits of the second row whose
column has this parity. -/
def rowsData (b : ℕ) : Set (Fin h × Fin w) := {d | (d.1 : ℕ) = 0 ∨ ((d.1 : ℕ) = 1 ∧ (d.2 : ℕ) % 2 = b)}

/-- The squares whose checks act on both sides. -/
def bothSides (w b : ℕ) : Finset (ℕ × ℕ) :=
  (({1, 2} : Finset ℕ) ×ˢ Finset.Ioo 0 w) ∪ {if b = 0 then (2, 0) else (if w % 2 = 1 then 1 else 2, w)}

lemma card_bothSides {w : ℕ} (hw : 0 < w) (b : ℕ) : (bothSides w b).card = 2 * w - 1 := by
  unfold bothSides
  rw [Finset.card_union_of_disjoint, Finset.card_product, Nat.card_Ioo, Finset.card_singleton,
    Finset.card_pair (by norm_num)]
  · omega
  · rw [Finset.disjoint_singleton_right, Finset.mem_product, Finset.mem_Ioo]
    split_ifs <;> simp

variable {h w} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

lemma acts_iff (U : Set (Fin h × Fin w)) (a : Fin (Fintype.card (Cell h w))) :
    ActsOn (patch h w σ) U a ↔ ∃ d ∈ U, patchRow h w a d ≠ 0 := by
  constructor
  · rintro ⟨d, hd, b, hb⟩
    refine ⟨d, hd, fun h0 => hb ?_⟩
    change (if b = _ then patchRow h w a d else 0) = 0
    rw [h0, ite_self]
  · rintro ⟨d, hd, h0⟩
    refine ⟨d, hd, bif patchKind h w a then 1 else 0, ?_⟩
    change (if _ = _ then patchRow h w a d else 0) ≠ 0
    rwa [if_pos rfl]

lemma patch_bin_ne_zero (hh : 0 < h) (hw : 0 < w) (a : Fin (Fintype.card (Cell h w))) :
    (patch h w σ).bin a ≠ 0 := (patch_indep hh hw σ).ne_zero a

/-- On the side of the top row the checks that act on it have independent restrictions. -/
lemma indep_top (hh : 3 ≤ h) (hw : 0 < w) (b : ℕ) : IndepOn (patch h w σ) (rowsData h w b) := by
  intro g hg a ha
  change Fin (Fintype.card (Cell h w)) → ZMod 2 at g
  have eq : ∀ p < 2, ∀ r (hr : r < h), ∀ c < w, (r = 0 ∨ (r = 1 ∧ c % 2 = b)) →
      coef h w p g r c + coef h w p g r (c + 1) +
        (coef h w p g (r + 1) c + coef h w p g (r + 1) (c + 1)) = 0 := fun p hp r hr c hc h1 => by
    rw [← sum_coef σ g hp hr hc]
    exact hg _ h1 _
  have top : ∀ p < 2, ∀ j ≤ w, coef h w p g 0 j = 0 := by
    intro p hp j hj
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact coef_top g j
    · exact (coef_path g (fun c hc => eq 1 hp 0 (by omega) c hc (Or.inl rfl)) j hj).1
  have one : ∀ p < 2, ∀ j ≤ w, coef h w p g 1 j = 0 := fun p hp =>
    coef_row hw g (i' := 0) (fun c hc => by
      rw [add_comm]
      exact eq p hp 0 (by omega) c hc (Or.inl rfl)) (top p hp)
  have two : ∀ p < 2, ∀ c < w, c % 2 = b → coef h w p g 2 c = 0 ∧ coef h w p g 2 (c + 1) = 0 := by
    intro p hp c hc hb
    have e1 := eq p hp 1 (by omega) c hc (Or.inr ⟨rfl, hb⟩)
    rw [one p hp c hc.le, one p hp (c + 1) hc, add_zero, zero_add] at e1
    exact coef_pair g e1
  obtain ⟨d, hd, h1⟩ := (acts_iff σ _ a).mp ha
  have hp : ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [← coef_cell _ g a rfl]
  replace h1 := patchRow_ne_zero.mp h1
  have hc := d.2.2
  generalize ((patchCell h w a).1.1 : ℕ) = i at *
  generalize ((patchCell h w a).1.2 : ℕ) = j at *
  generalize (i + j) % 2 = p at *
  obtain ⟨h2, h3⟩ := h1
  have hj : j ≤ w := by omega
  rcases hd with hd | ⟨hd, hb⟩
  · rcases h2 with h2 | h2
    · rw [show i = 0 by omega]
      exact top p hp j hj
    · rw [show i = 1 by omega]
      exact one p hp j hj
  · rcases h2 with h2 | h2
    · rw [show i = 1 by omega]
      exact one p hp j hj
    · rw [show i = 2 by omega]
      rcases h3 with h3 | h3
      · rw [← h3]
        exact (two p hp _ hc hb).1
      · rw [← h3]
        exact (two p hp _ hc hb).2

/-- On the other side the checks that act on it have independent restrictions. -/
lemma indep_bottom (hh : 3 ≤ h) (hw : 0 < w) (b : ℕ) : IndepOn (patch h w σ) (rowsData h w b)ᶜ := by
  intro g hg a ha
  change Fin (Fintype.card (Cell h w)) → ZMod 2 at g
  have eq : ∀ p < 2, ∀ r (hr : r < h), ∀ c < w, ¬ (r = 0 ∨ (r = 1 ∧ c % 2 = b)) →
      coef h w p g r c + coef h w p g r (c + 1) +
        (coef h w p g (r + 1) c + coef h w p g (r + 1) (c + 1)) = 0 := fun p hp r hr c hc h1 => by
    rw [← sum_coef σ g hp hr hc]
    exact hg _ h1 _
  have low : ∀ p < 2, ∀ k, k + 2 ≤ h → ∀ j ≤ w, coef h w p g (h - k) j = 0 := by
    intro p hp k
    induction k with
    | zero =>
      intro _ j hj
      rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · exact coef_bottom g j
      · have e1 := (coef_path g (r := h - 1) (fun c hc => eq 1 hp (h - 1) (by omega) c hc (by omega)) j
          hj).2
        rwa [show h - 1 + 1 = h - 0 by omega] at e1
    | succ k ih =>
      intro hk
      refine coef_row hw g (i' := h - k) (fun c hc => ?_) (ih (by omega))
      have e1 := eq p hp (h - (k + 1)) (by omega) c hc (by omega)
      rwa [show h - (k + 1) + 1 = h - k by omega] at e1
  have low' : ∀ p < 2, ∀ i, 2 ≤ i → i ≤ h → ∀ j ≤ w, coef h w p g i j = 0 := fun p hp i h1 h2 j hj => by
    have e1 := low p hp (h - i) (by omega) j hj
    rwa [show h - (h - i) = i by omega] at e1
  have one : ∀ p < 2, ∀ c < w, ¬ c % 2 = b → coef h w p g 1 c = 0 ∧ coef h w p g 1 (c + 1) = 0 := by
    intro p hp c hc hb
    have e1 := eq p hp 1 (by omega) c hc (by omega)
    rw [low' p hp (1 + 1) (by omega) (by omega) c hc.le, low' p hp (1 + 1) (by omega) (by omega) (c + 1) hc,
      add_zero, add_zero] at e1
    exact coef_pair g e1
  obtain ⟨d, hd, h1⟩ := (acts_iff σ _ a).mp ha
  have hp : ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [← coef_cell _ g a rfl]
  replace h1 := patchRow_ne_zero.mp h1
  have hc := d.2.2
  have hi := (patchCell h w a).1.1.2
  change ¬ ((d.1 : ℕ) = 0 ∨ ((d.1 : ℕ) = 1 ∧ (d.2 : ℕ) % 2 = b)) at hd
  generalize ((patchCell h w a).1.1 : ℕ) = i at *
  generalize ((patchCell h w a).1.2 : ℕ) = j at *
  generalize (i + j) % 2 = p at *
  obtain ⟨h2, h3⟩ := h1
  have hj : j ≤ w := by omega
  by_cases hi2 : 2 ≤ i
  · exact low' p hp i hi2 (by omega) j hj
  · rw [show i = 1 by omega]
    rcases h3 with h3 | h3
    · rw [← h3]
      exact (one p hp _ hc (by omega)).1
    · rw [← h3]
      exact (one p hp _ hc (by omega)).2

/-- The checks that act on both sides are the full squares directly above and below the second row and one
half square at an end of that row. -/
lemma both_iff (hh : 3 ≤ h) (hw : 2 ≤ w) {b : ℕ} (hb : b < 2) (a : Fin (Fintype.card (Cell h w))) :
    (ActsOn (patch h w σ) (rowsData h w b) a ∧ ActsOn (patch h w σ) (rowsData h w b)ᶜ a) ↔
      (((patchCell h w a).1.1 : ℕ), ((patchCell h w a).1.2 : ℕ)) ∈ bothSides w b := by
  have hk := (patchCell h w a).2
  have mem : ∀ i j : ℕ, (i, j) ∈ bothSides w b ↔ ((i = 1 ∨ i = 2) ∧ 0 < j ∧ j < w) ∨
      ((b = 0 ∧ i = 2 ∧ j = 0) ∨ (b = 1 ∧ (w % 2 = 1 ∧ i = 1 ∨ w % 2 = 0 ∧ i = 2) ∧ j = w)) := by
    intro i j
    unfold bothSides
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo,
      Finset.mem_singleton]
    refine or_congr Iff.rfl ?_
    split_ifs with h1 h2 <;> rw [Prod.mk.injEq] <;> omega
  rw [mem, acts_iff, acts_iff]
  have key : ∀ (U : Set (Fin h × Fin w)), (∃ d ∈ U, patchRow h w a d ≠ 0) ↔
      ∃ r c : ℕ, ∃ (hr : r < h) (hc : c < w), ((⟨r, hr⟩, ⟨c, hc⟩) : Fin h × Fin w) ∈ U ∧
        ((r = (patchCell h w a).1.1 ∨ r + 1 = (patchCell h w a).1.1) ∧
          (c = (patchCell h w a).1.2 ∨ c + 1 = (patchCell h w a).1.2)) := fun U =>
    ⟨fun ⟨d, hd, h1⟩ => ⟨d.1, d.2, d.1.2, d.2.2, hd, patchRow_ne_zero.mp h1⟩,
      fun ⟨r, c, hr, hc, hd, h1⟩ => ⟨_, hd, patchRow_ne_zero.mpr h1⟩⟩
  rw [key, key]
  generalize ((patchCell h w a).1.1 : ℕ) = i at *
  generalize ((patchCell h w a).1.2 : ℕ) = j at *
  unfold Kept at hk
  constructor
  · rintro ⟨⟨r, c, hr, hc, hd, h1⟩, ⟨r', c', hr', hc', hd', h1'⟩⟩
    change r = 0 ∨ (r = 1 ∧ c % 2 = b) at hd
    change ¬ (r' = 0 ∨ (r' = 1 ∧ c' % 2 = b)) at hd'
    omega
  · intro hT
    -- the column of the second row with the given parity
    have col : ∀ q < 2, 0 < j → j < w → ∃ c < w, c % 2 = q ∧ (c = j ∨ c + 1 = j) := by
      intro q hq h1 h2
      by_cases h3 : j % 2 = q
      · exact ⟨j, h2, h3, Or.inl rfl⟩
      · exact ⟨j - 1, by omega, by omega, Or.inr (by omega)⟩
    rcases hT with ⟨rfl | rfl, h1, h2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, ⟨h3, rfl⟩ | ⟨h3, rfl⟩, rfl⟩
    · obtain ⟨c, hc, h3, h4⟩ := col (1 - b) (by omega) h1 h2
      refine ⟨⟨0, j, by omega, h2, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩,
        ⟨1, c, by omega, hc, ?_, Or.inl rfl, h4⟩⟩
      change ¬ (1 = 0 ∨ (1 = 1 ∧ c % 2 = b))
      omega
    · obtain ⟨c, hc, h3, h4⟩ := col b hb h1 h2
      refine ⟨⟨1, c, by omega, hc, Or.inr ⟨rfl, h3⟩, Or.inr rfl, h4⟩,
        ⟨2, j, by omega, h2, ?_, Or.inl rfl, Or.inl rfl⟩⟩
      change ¬ (2 = 0 ∨ (2 = 1 ∧ j % 2 = b))
      omega
    · refine ⟨⟨1, 0, by omega, by omega, Or.inr ⟨rfl, rfl⟩, Or.inr rfl, Or.inl rfl⟩,
        ⟨2, 0, by omega, by omega, ?_, Or.inl rfl, Or.inl rfl⟩⟩
      change ¬ (2 = 0 ∨ (2 = 1 ∧ 0 % 2 = 0))
      omega
    · refine ⟨⟨0, j - 1, by omega, by omega, Or.inl rfl, Or.inr rfl, Or.inr (by omega)⟩,
        ⟨1, j - 1, by omega, by omega, ?_, Or.inl rfl, Or.inr (by omega)⟩⟩
      change ¬ (1 = 0 ∨ (1 = 1 ∧ (j - 1) % 2 = 1))
      omega
    · refine ⟨⟨1, j - 1, by omega, by omega, Or.inr ⟨rfl, (by omega : (j - 1) % 2 = 1)⟩, Or.inr rfl,
          Or.inr (by omega)⟩,
        ⟨2, j - 1, by omega, by omega, ?_, Or.inl rfl, Or.inr (by omega)⟩⟩
      change ¬ (2 = 0 ∨ (2 = 1 ∧ (j - 1) % 2 = 1))
      omega

/-- **Each region has intrinsic cost `2 w - 1`.** -/
theorem chi_rows (hh : 3 ≤ h) (hw : 2 ≤ w) {b : ℕ} (hb : b < 2) :
    chi (patch h w σ).space (rowsData h w b) = 2 * w - 1 := by
  classical
  rw [(chi_eq_card _ _ (indep_top σ hh (by omega) b) (indep_bottom σ hh (by omega) b)
    (patch_bin_ne_zero σ (by omega) (by omega))).2, ← card_bothSides (by omega : 0 < w) b,
    ← Fintype.card_coe (bothSides w b), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun a => ⟨(((patchCell h w a.1).1.1 : ℕ),
    ((patchCell h w a.1).1.2 : ℕ)), (both_iff σ hh hw hb a.1).mp a.2⟩) ⟨?_, ?_⟩)
  · intro a a' e
    have e1 := congrArg Subtype.val e
    rw [Prod.mk.injEq] at e1
    exact Subtype.ext ((patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext e1.1) (Fin.ext e1.2))))
  · rintro ⟨⟨i, j⟩, hij⟩
    have hk : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j := by
      unfold bothSides at hij
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioo,
        Finset.mem_singleton] at hij
      unfold Kept
      rcases hij with hij | hij
      · dsimp only at hij
        omega
      · split_ifs at hij with h1 h2 <;> rw [Prod.mk.injEq] at hij <;> omega
    let a : Fin (Fintype.card (Cell h w)) := (patchCell h w).symm ⟨(⟨i, hk.1⟩, ⟨j, hk.2.1⟩), hk.2.2⟩
    have ha : (((patchCell h w a).1.1 : ℕ), ((patchCell h w a).1.2 : ℕ)) = (i, j) := by
      change (((patchCell h w ((patchCell h w).symm _)).1.1 : ℕ),
        ((patchCell h w ((patchCell h w).symm _)).1.2 : ℕ)) = (i, j)
      rw [Equiv.apply_symm_apply]
    exact ⟨⟨a, (both_iff σ hh hw hb a).mpr (ha ▸ hij)⟩, Subtype.ext ha⟩

/-! ### The two hardware regions and the bound for operator Schmidt rank at most two -/

/-- The region of the proof: the top row of data qubits, all check qubits adjacent to that row, and the data
qubits of the second row whose column has the parity `b`. -/
noncomputable def rowsRegion (b : ℕ) : Finset ((Fin h × Fin w) ⊕ Fin (patch h w σ).r) := by
  classical
  exact Finset.univ.filter fun v => match v with
    | Sum.inl d => d ∈ rowsData h w b
    | Sum.inr a => ∃ d : Fin h × Fin w, (d.1 : ℕ) = 0 ∧ patchRow h w a d ≠ 0

lemma data_mem_region {b : ℕ} {d : Fin h × Fin w} :
    (Sum.inl d : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) ∈ rowsRegion σ b ↔
      (d.1 : ℕ) = 0 ∨ ((d.1 : ℕ) = 1 ∧ (d.2 : ℕ) % 2 = b) := by
  classical
  unfold rowsRegion
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

lemma check_mem_region (hh : 0 < h) {b : ℕ} {a : Fin (Fintype.card (Cell h w))} :
    (Sum.inr a : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) ∈ rowsRegion σ b ↔
      ((patchCell h w a).1.1 : ℕ) ≤ 1 := by
  classical
  have hk := (patchCell h w a).2
  have h1 : (Sum.inr a : (Fin h × Fin w) ⊕ Fin (patch h w σ).r) ∈ rowsRegion σ b ↔
      ∃ d : Fin h × Fin w, (d.1 : ℕ) = 0 ∧ patchRow h w a d ≠ 0 := by
    unfold rowsRegion
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rw [h1]
  constructor
  · rintro ⟨d, h2, h3⟩
    have h4 := patchRow_ne_zero.mp h3
    omega
  · intro h2
    have h3 : ∃ c < w, c = ((patchCell h w a).1.2 : ℕ) ∨ c + 1 = ((patchCell h w a).1.2 : ℕ) := by
      unfold Kept at hk
      by_cases h4 : ((patchCell h w a).1.2 : ℕ) < w
      · exact ⟨_, h4, Or.inl rfl⟩
      · exact ⟨((patchCell h w a).1.2 : ℕ) - 1, by omega, Or.inr (by omega)⟩
    obtain ⟨c, hc, h4⟩ := h3
    refine ⟨(⟨0, hh⟩, ⟨c, hc⟩), rfl, patchRow_ne_zero.mpr ⟨?_, h4⟩⟩
    change 0 = _ ∨ 0 + 1 = _
    omega

/-- An edge of the Tanner graph joins a data qubit to a check that acts on it. -/
lemma patch_adj {d : Fin h × Fin w} {a : Fin (Fintype.card (Cell h w))} :
    (tanner (patch h w σ)).Adj (Sum.inl d) (Sum.inr a) ↔ patchRow h w a d ≠ 0 :=
  (SimpleGraph.adj_comm _ _ _).trans tanner_css_adj

lemma mem_boundary {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {L : Finset V} {u v : V}
    (huv : G.Adj u v) : s(u, v) ∈ edgeBoundary G L ↔ ((u ∈ L ∧ v ∉ L) ∨ (v ∈ L ∧ u ∉ L)) := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, -, x, y, e, hx, hy⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · intro h1
    refine ⟨Finset.mem_univ _, huv, ?_⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u, v, rfl, h1, h2⟩
    · exact ⟨v, u, Sym2.eq_swap, h1, h2⟩

/-- **Every edge at a data qubit of the second row is a boundary edge of exactly one of the two regions, and
no other edge is a boundary edge of either region.** -/
theorem boundary_region (hh : 0 < h) {b : ℕ} (d : Fin h × Fin w) (a : Fin (patch h w σ).r)
    (hd : patchRow h w a d ≠ 0) :
    s(Sum.inl d, Sum.inr a) ∈ edgeBoundary (tanner (patch h w σ)) (rowsRegion σ b) ↔
      (d.1 : ℕ) = 1 ∧ (((d.2 : ℕ) % 2 = b) ↔ ((patchCell h w a).1.1 : ℕ) = 2) := by
  refine (mem_boundary ((patch_adj σ).mpr hd)).trans ((or_congr (and_congr (data_mem_region σ)
    (not_congr (check_mem_region σ hh))) (and_congr (check_mem_region σ hh)
      (not_congr (data_mem_region σ)))).trans ?_)
  have h1 := patchRow_ne_zero.mp hd
  omega

lemma data_region (b : ℕ) : (dataIn (tannerPos (patch h w σ)) (rowsRegion σ b) : Set (Fin h × Fin w)) =
    rowsData h w b := by
  classical
  ext d
  unfold dataIn
  rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact data_mem_region σ

/-- The weights of the averaging lemma: one at each data qubit of the second row. -/
def secondRow : (Fin h × Fin w) ⊕ Fin (patch h w σ).r → ℝ :=
  Sum.elim (fun d => if (d.1 : ℕ) = 1 then 1 else 0) fun _ => 0

lemma sum_secondRow (hh : 1 < h) : ∑ v, secondRow σ v = w := by
  rw [Fintype.sum_sum_type]
  change ∑ d : Fin h × Fin w, (if (d.1 : ℕ) = 1 then (1 : ℝ) else 0) + ∑ _a, (0 : ℝ) = w
  rw [Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single (⟨1, hh⟩ : Fin h)]
  · refine (Finset.sum_congr rfl fun c _ => if_pos rfl).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => if_neg fun h1 => hr (Fin.ext h1)
  · intro h1
    exact absurd (Finset.mem_univ _) h1

lemma region_edge (hh : 0 < h) (d : Fin h × Fin w) (a : Fin (patch h w σ).r) (hd : patchRow h w a d ≠ 0) :
    ∑ i ∈ Finset.univ.filter (fun k : Fin 2 => s(Sum.inl d, Sum.inr a) ∈
      edgeBoundary (tanner (patch h w σ)) (rowsRegion σ (k : ℕ))), (1 : ℝ) ≤
        secondRow σ (Sum.inl d) + secondRow σ (Sum.inr a) := by
  have h1 : ∀ i : Fin 2, i ∈ Finset.univ.filter (fun k : Fin 2 => s(Sum.inl d, Sum.inr a) ∈
      edgeBoundary (tanner (patch h w σ)) (rowsRegion σ (k : ℕ))) →
        (d.1 : ℕ) = 1 ∧ (((d.2 : ℕ) % 2 = i) ↔ ((patchCell h w a).1.1 : ℕ) = 2) := fun i hi =>
    (boundary_region σ hh d a hd).mp (Finset.mem_filter.mp hi).2
  generalize Finset.univ.filter (fun k : Fin 2 => s(Sum.inl d, Sum.inr a) ∈
      edgeBoundary (tanner (patch h w σ)) (rowsRegion σ (k : ℕ))) = S at h1 ⊢
  change _ ≤ (if (d.1 : ℕ) = 1 then (1 : ℝ) else 0) + 0
  rw [add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  split_ifs with h2
  · rw [Nat.cast_le_one, Finset.card_le_one]
    intro i hi i' hi'
    have h3 := (h1 i hi).2
    have h4 := (h1 i' hi').2
    have := i.2
    have := i'.2
    exact Fin.ext (by omega)
  · rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun i hi => h2 (h1 i hi).1

/-- In each layer the edges at one data qubit of the second row carry at most one operation, and each edge is
a boundary edge of at most one of the two regions. -/
lemma region_feasible (hh : 0 < h) (u v : (Fin h × Fin w) ⊕ Fin (patch h w σ).r)
    (huv : (tanner (patch h w σ)).Adj u v) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 2 =>
      s(u, v) ∈ edgeBoundary (tanner (patch h w σ)) (rowsRegion σ (i : ℕ))), (1 : ℝ) ≤
        secondRow σ u + secondRow σ v := by
  rcases u with d | a <;> rcases v with d' | a'
  · exact huv.elim
  · exact region_edge σ hh d a' ((patch_adj σ).mp huv)
  · rw [Sym2.eq_swap, add_comm]
    exact region_edge σ hh d' a ((patch_adj σ).mp huv.symm)
  · exact huv.elim

/-- **Two cuts of the rotated surface code** (the proof for operator Schmidt rank at most two).  Each of the
two regions has intrinsic cost `2 w - 1`.  All boundary edges end at the `w` data qubits of the second row, and
each such edge belongs to one of the two boundaries.  Hence `w T₂ ≥ 4 w - 2`, and three layers do not suffice
for `w ≥ 3`. -/
theorem patch_two_cuts (hh : 3 ≤ h) (hw : 3 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2))
    (hex : c.IsExact (patch h w σ)) (hr : c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) :
    (∀ b < 2, chi (patch h w σ).space (dataIn (tannerPos (patch h w σ)) (rowsRegion σ b) :
      Set (Fin h × Fin w)) = 2 * w - 1) ∧ 4 * w - 2 ≤ w * c.T2 ∧ 4 ≤ c.T2 := by
  have h1 : ∀ b < 2, chi (patch h w σ).space (dataIn (tannerPos (patch h w σ)) (rowsRegion σ b) :
      Set (Fin h × Fin w)) = 2 * w - 1 := fun b hb => by
    rw [data_region]
    exact chi_rows σ hh (by omega) hb
  have hpos : 0 < ∑ v, secondRow σ v := by
    rw [sum_secondRow σ (by omega)]
    exact_mod_cast (by omega : 0 < w)
  have h2 := lemma_S1_rank_two (tanner (patch h w σ)) (tannerPos (patch h w σ)) (patch h w σ)
    (patch_commuting σ) (patch_indep (by omega) (by omega) σ) (fun i : Fin 2 => rowsRegion σ (i : ℕ))
    (fun _ => 1) (secondRow σ) (fun _ => zero_le_one) (fun v => by
      rcases v with d | a
      · change (0 : ℝ) ≤ if (d.1 : ℕ) = 1 then 1 else 0
        split_ifs <;> norm_num
      · exact le_refl _) (region_feasible σ (by omega)) hpos c hex hr
  rw [div_le_iff₀ hpos, sum_secondRow σ (by omega), Fin.sum_univ_two, one_mul, one_mul] at h2
  have h3 : 4 * w - 2 ≤ w * c.T2 := by
    have h4 : (((2 * w - 1 : ℕ) : ℝ)) + ((2 * w - 1 : ℕ) : ℝ) ≤ c.T2 * w := by
      have e0 := h1 0 (by norm_num)
      have e1 := h1 1 (by norm_num)
      calc (((2 * w - 1 : ℕ) : ℝ)) + ((2 * w - 1 : ℕ) : ℝ) = _ := congrArg₂ (· + ·)
            (congrArg Nat.cast e0.symm) (congrArg Nat.cast e1.symm)
        _ ≤ _ := h2
    have h5 : (2 * w - 1) + (2 * w - 1) ≤ c.T2 * w := by exact_mod_cast h4
    rw [mul_comm w]
    omega
  refine ⟨h1, h3, ?_⟩
  by_contra h4
  have h5 : w * c.T2 ≤ w * 3 := Nat.mul_le_mul_left w (by omega)
  omega

/-- The introductory example: on the patch with three rows of three data qubits each region needs five
operations, together they need ten, and three layers allow nine. -/
theorem patch3_two_cuts (σ : Fin (Fintype.card (Cell 3 3)) → ZMod 2) :
    (∀ b < 2, chi (patch 3 3 σ).space (dataIn (tannerPos (patch 3 3 σ)) (rowsRegion σ b) :
      Set (Fin 3 × Fin 3)) = 5) ∧ 3 * 3 < 5 + 5 := by
  refine ⟨fun b hb => ?_, by norm_num⟩
  rw [data_region]
  exact chi_rows σ (le_refl 3) (by norm_num) hb

end Regions

end C3
