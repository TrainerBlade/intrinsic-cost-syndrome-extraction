import C3.New.InterleavedCounts

/-!
# The rotated surface code on a rectangle

The checks of the rotated `h × w` patch of Theorem 16.  Data qubits are the cells of the rectangle
`Fin h × Fin w`, with rows and columns numbered from zero.  The pair `(i, j)` with `i ≤ h` and `j ≤ w`
stands for the square with corners in the rows `i - 1, i` and the columns `j - 1, j`, so its upper left
corner is `(i - 1, j - 1)`.  It carries an `X` check if `i + j` is odd and a `Z` check otherwise, which is
the rule of the paper because the shift by one in both directions does not change the parity.  All full
squares are retained, half squares at the top and bottom for `X` checks, and half squares on the left and
right for `Z` checks.

The checks commute, they are independent and there are `h w - 1` of them, so the code has one logical
qubit.  `patch_circuit` is the circuit with four layers of CNOT gates: each check qubit visits the upper
left, upper right, lower left and lower right corner of its square.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Squares -/

/-- **The retained squares.** -/
def Kept (h w i j : ℕ) : Prop :=
  (0 < i ∧ i < h ∧ 0 < j ∧ j < w) ∨ ((i = 0 ∨ i = h) ∧ 0 < j ∧ j < w ∧ (i + j) % 2 = 1) ∨
    ((j = 0 ∨ j = w) ∧ 0 < i ∧ i < h ∧ (i + j) % 2 = 0)

instance (h w i j : ℕ) : Decidable (Kept h w i j) := by unfold Kept; infer_instance

/-- One check for every retained square. -/
abbrev Cell (h w : ℕ) := {p : Fin (h + 1) × Fin (w + 1) // Kept h w p.1 p.2}

/-- A square with index `i` in one direction has corners at `i` and `i - 1`. -/
def corner (i r : ℕ) : ZMod 2 := if r = i ∨ r + 1 = i then 1 else 0

lemma corner_ne_zero {i r : ℕ} : corner i r ≠ 0 ↔ r = i ∨ r + 1 = i := by
  unfold corner
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

lemma sum_at (h i : ℕ) (f : ℕ → ZMod 2) :
    ∑ r : Fin h, (if (r : ℕ) = i then f r else 0) = if i < h then f i else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin h)]
    · simp
    · intro r _ hr
      exact if_neg fun h' => hr (Fin.ext h')
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · exact Finset.sum_eq_zero fun r _ => if_neg fun h' => hi (by rw [← h']; exact r.2)

/-- The sum over the corners of a square in one direction. -/
lemma sum_corner (h i : ℕ) (f : ℕ → ZMod 2) : ∑ r : Fin h, corner i r * f r =
    (if i < h then f i else 0) + if 0 < i ∧ i ≤ h then f (i - 1) else 0 := by
  have h1 : ∀ r : Fin h, corner i r * f r =
      (if (r : ℕ) = i then f r else 0) + if (r : ℕ) = i - 1 then (if 0 < i then f r else 0) else 0 := by
    intro r
    unfold corner
    by_cases e1 : (r : ℕ) = i
    · by_cases e2 : (r : ℕ) = i - 1
      · have : ¬ 0 < i := by omega
        simp [e1, this]
      · rw [if_pos (Or.inl e1), if_pos e1, if_neg e2]
        ring
    · by_cases e2 : (r : ℕ) = i - 1
      · have : 0 < i := by omega
        rw [if_pos (Or.inr (by omega)), if_neg e1, if_pos e2, if_pos this]
        ring
      · rw [if_neg (by omega), if_neg e1, if_neg e2]
        ring
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, sum_at,
    sum_at h (i - 1) fun r => if 0 < i then f r else 0]
  congr 1
  by_cases e : 0 < i
  · by_cases e' : i ≤ h
    · rw [if_pos (by omega), if_pos e, if_pos ⟨e, e'⟩]
    · rw [if_neg (by omega), if_neg fun h' => e' h'.2]
  · rw [if_neg fun h' : 0 < i ∧ i ≤ h => e h'.1, if_neg e]
    exact ite_self _

/-- The sum over the squares at one row or column. -/
lemma sum_corner' {h r : ℕ} (hr : r < h) (f : ℕ → ZMod 2) :
    ∑ i : Fin (h + 1), corner i r * f i = f r + f (r + 1) := by
  have h1 : ∀ i : Fin (h + 1), corner i r * f i =
      (if (i : ℕ) = r then f i else 0) + if (i : ℕ) = r + 1 then f i else 0 := by
    intro i
    unfold corner
    by_cases e1 : (i : ℕ) = r
    · rw [if_pos (Or.inl e1.symm), if_pos e1, if_neg (by omega)]
      ring
    · by_cases e2 : (i : ℕ) = r + 1
      · rw [if_pos (Or.inr e2.symm), if_neg e1, if_pos e2]
        ring
      · rw [if_neg (by omega), if_neg e1, if_neg e2]
        ring
  rw [Finset.sum_congr rfl fun r _ => h1 r, Finset.sum_add_distrib, sum_at, sum_at, if_pos (by omega),
    if_pos (by omega)]

/-- Two squares share an even number of corners in one direction if they have the same interior position
or are not neighbors. -/
lemma sum_corner_corner (h : ℕ) {i i' : ℕ} (hi : (i = i' ∧ 0 < i ∧ i < h) ∨ i + 1 < i' ∨ i' + 1 < i) :
    ∑ r : Fin h, corner i r * corner i' r = 0 := by
  rw [sum_corner]
  unfold corner
  rcases hi with ⟨rfl, h1, h2⟩ | h1 | h1
  · rw [if_pos h2, if_pos (Or.inl rfl), if_pos ⟨h1, h2.le⟩, if_pos (Or.inr (by omega))]
    rfl
  · rw [if_neg (by omega : ¬ (i = i' ∨ i + 1 = i')), if_neg (by omega : ¬ (i - 1 = i' ∨ i - 1 + 1 = i')),
      ite_self, ite_self, add_zero]
  · rw [if_neg (by omega : ¬ (i = i' ∨ i + 1 = i')), if_neg (by omega : ¬ (i - 1 = i' ∨ i - 1 + 1 = i')),
      ite_self, ite_self, add_zero]

/-! ### The code -/

section Code

variable (h w : ℕ)

/-- The numbering of the checks. -/
noncomputable def patchCell : Fin (Fintype.card (Cell h w)) ≃ Cell h w := (Fintype.equivFin _).symm

/-- `X` checks (`false`) have odd `i + j` and `Z` checks (`true`) have even `i + j`. -/
noncomputable def patchKind (a : Fin (Fintype.card (Cell h w))) : Bool :=
  decide (((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 = 0)

/-- A check acts on the corners of its square that lie in the rectangle. -/
noncomputable def patchRow (a : Fin (Fintype.card (Cell h w))) (d : Fin h × Fin w) : ZMod 2 :=
  corner (patchCell h w a).1.1 d.1 * corner (patchCell h w a).1.2 d.2

/-- **The checks of the rotated surface code on the `h × w` patch**, with arbitrary signs. -/
noncomputable def patch (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) : PauliList (Fin h × Fin w) :=
  cssCode (patchKind h w) (patchRow h w) σ

variable {h w}

lemma patchRow_ne_zero {a : Fin (Fintype.card (Cell h w))} {d : Fin h × Fin w} :
    patchRow h w a d ≠ 0 ↔ ((d.1 : ℕ) = (patchCell h w a).1.1 ∨ (d.1 : ℕ) + 1 = (patchCell h w a).1.1) ∧
      ((d.2 : ℕ) = (patchCell h w a).1.2 ∨ (d.2 : ℕ) + 1 = (patchCell h w a).1.2) := by
  unfold patchRow
  rw [mul_ne_zero_iff, corner_ne_zero, corner_ne_zero]

lemma sum_patch (a b : ℕ) (f g : ℕ → ZMod 2) :
    ∑ d : Fin h × Fin w, (corner a d.1 * corner b d.2) * (f d.1 * g d.2) =
      (∑ r : Fin h, corner a r * f r) * ∑ c : Fin w, corner b c * g c := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

/-- `X` and `Z` checks share an even number of data qubits. -/
lemma patch_even (a b : Fin (Fintype.card (Cell h w))) (ha : patchKind h w a = false)
    (hb : patchKind h w b = true) : ∑ d, patchRow h w a d * patchRow h w b d = 0 := by
  unfold patchKind at ha hb
  have ha' := of_decide_eq_false ha
  have hb' := of_decide_eq_true hb
  have ka := (patchCell h w a).2
  have kb := (patchCell h w b).2
  unfold patchRow
  rw [sum_patch _ _ (fun r => corner _ r) fun c => corner _ c]
  have key : (((patchCell h w a).1.1 : ℕ) = (patchCell h w b).1.1 ∧ 0 < ((patchCell h w a).1.1 : ℕ) ∧
        ((patchCell h w a).1.1 : ℕ) < h ∨ ((patchCell h w a).1.1 : ℕ) + 1 < (patchCell h w b).1.1 ∨
        ((patchCell h w b).1.1 : ℕ) + 1 < (patchCell h w a).1.1) ∨
      (((patchCell h w a).1.2 : ℕ) = (patchCell h w b).1.2 ∧ 0 < ((patchCell h w a).1.2 : ℕ) ∧
        ((patchCell h w a).1.2 : ℕ) < w ∨ ((patchCell h w a).1.2 : ℕ) + 1 < (patchCell h w b).1.2 ∨
        ((patchCell h w b).1.2 : ℕ) + 1 < (patchCell h w a).1.2) := by
    unfold Kept at ka kb
    generalize ((patchCell h w a).1.1 : ℕ) = i at *
    generalize ((patchCell h w a).1.2 : ℕ) = j at *
    generalize ((patchCell h w b).1.1 : ℕ) = i' at *
    generalize ((patchCell h w b).1.2 : ℕ) = j' at *
    omega
  rcases key with key | key
  · rw [sum_corner_corner h key, zero_mul]
  · rw [sum_corner_corner w key, mul_zero]

/-- The checks of the patch commute. -/
theorem patch_commuting (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) : (patch h w σ).Commuting :=
  css_commuting _ _ σ patch_even

/-! ### Independence -/

/-- A coefficient function on the squares that vanishes on one color and in the first column, and whose
sum over the four squares at every data qubit is zero, vanishes. -/
lemma chain {h w p : ℕ} (hh : 0 < h) (A : ℕ → ℕ → ZMod 2)
    (h1 : ∀ r < h, ∀ c < w, A r c + A r (c + 1) + (A (r + 1) c + A (r + 1) (c + 1)) = 0)
    (h0 : ∀ i ≤ h, A i 0 = 0) (hp : ∀ i j, (i + j) % 2 = p → A i j = 0) (hp2 : p < 2) :
    ∀ i ≤ h, ∀ j ≤ w, A i j = 0 := by
  have h2 : ∀ j ≤ w, ∀ r < h, A r j + A (r + 1) j = 0 := by
    intro j
    induction j with
    | zero => intro _ r hr; rw [h0 r hr.le, h0 (r + 1) hr, add_zero]
    | succ c ih =>
      intro hc r hr
      have e1 := h1 r hr c hc
      have e2 := ih (by omega) r hr
      calc A r (c + 1) + A (r + 1) (c + 1) =
          (A r c + A r (c + 1) + (A (r + 1) c + A (r + 1) (c + 1))) - (A r c + A (r + 1) c) := by ring
        _ = 0 := by rw [e1, e2, sub_zero]
  intro i hi j hj
  by_cases e : (i + j) % 2 = p
  · exact hp i j e
  · by_cases hi' : i < h
    · have e1 := h2 j hj i hi'
      rwa [hp (i + 1) j (by omega), add_zero] at e1
    · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
      have e1 := h2 j hj r (by omega)
      rwa [hp r j (by omega), zero_add] at e1

/-- **The checks of the patch are independent.** -/
theorem patch_indep (hh : 0 < h) (hw : 0 < w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) :
    (patch h w σ).Indep := by
  classical
  unfold PauliList.Indep
  refine Fintype.linearIndependent_iff.mpr fun g hg a => ?_
  change Fin (Fintype.card (Cell h w)) → ZMod 2 at g
  -- the coefficient as a function of the square
  let F : ℕ → ℕ → ZMod 2 := fun i j => if hk : i < h + 1 ∧ j < w + 1 ∧ Kept h w i j then
    g ((patchCell h w).symm ⟨(⟨i, hk.1⟩, ⟨j, hk.2.1⟩), hk.2.2⟩) else 0
  have hF : ∀ a, F (patchCell h w a).1.1 (patchCell h w a).1.2 = g a := fun a => by
    change (if hk : _ then _ else _) = _
    rw [dif_pos ⟨(patchCell h w a).1.1.2, (patchCell h w a).1.2.2, (patchCell h w a).2⟩]
    exact congrArg g ((patchCell h w).symm_apply_apply a)
  have hF0 : ∀ i j, ¬ Kept h w i j → F i j = 0 := fun i j hk => dif_neg fun h' => hk h'.2.2
  let A : ℕ → ℕ → ℕ → ZMod 2 := fun p i j => if (i + j) % 2 = p then 0 else F i j
  have hsum : ∀ p < 2, ∀ r < h, ∀ c < w,
      A p r c + A p r (c + 1) + (A p (r + 1) c + A p (r + 1) (c + 1)) = 0 := by
    intro p hp r hr c hc
    have h1 := congrFun hg ((⟨r, hr⟩, ⟨c, hc⟩), if p = 1 then 1 else 0)
    rw [Finset.sum_apply] at h1
    have h2 : ∀ a : Fin (Fintype.card (Cell h w)),
        (g a • (patch h w σ).bin a) ((⟨r, hr⟩, ⟨c, hc⟩), if p = 1 then 1 else 0) =
          (fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * A p q.1 q.2))
            (patchCell h w a).1 := by
      intro a
      change g a * (if (if p = 1 then (1 : Fin 2) else 0) = (bif patchKind h w a then 1 else 0)
        then patchRow h w a (⟨r, hr⟩, ⟨c, hc⟩) else 0) = _
      change _ = corner _ r * (corner _ c * (if _ = p then 0 else F _ _))
      rw [hF]
      unfold patchKind patchRow
      by_cases e : ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) % 2 = 0
      · rw [decide_eq_true e, cond_true]
        by_cases e' : p = 1
        · rw [if_pos e', if_pos rfl, if_neg (by omega)]
          ring
        · rw [if_neg e', if_neg (by decide), if_pos (by omega)]
          ring
      · rw [decide_eq_false e, cond_false]
        by_cases e' : p = 1
        · rw [if_pos e', if_neg (by decide), if_pos (by omega)]
          ring
        · rw [if_neg e', if_pos rfl, if_neg (by omega)]
          ring
    have h3 : ∑ q : Fin (h + 1) × Fin (w + 1), corner q.1 r * (corner q.2 c * A p q.1 q.2) = 0 := by
      refine Eq.trans ?_ h1
      refine Eq.trans ?_ (Finset.sum_congr rfl fun a _ => (h2 a).symm)
      refine Eq.trans ?_ ((patchCell h w).sum_comp fun q : Cell h w =>
          (fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * A p q.1 q.2)) q.1).symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin (h + 1) × Fin (w + 1) => Kept h w q.1 q.2)
          (fun q => by rw [Finset.mem_filter]; exact ⟨fun h' => h'.2, fun h' => ⟨Finset.mem_univ _, h'⟩⟩)
          fun q : Fin (h + 1) × Fin (w + 1) => corner q.1 r * (corner q.2 c * A p q.1 q.2)]
      symm
      refine Finset.sum_filter_of_ne fun q _ hq => ?_
      by_contra hk
      refine hq ?_
      change _ * (_ * (if _ = p then 0 else F _ _)) = 0
      rw [hF0 _ _ hk, ite_self, mul_zero, mul_zero]
    rw [Fintype.sum_prod_type] at h3
    simp only [← Finset.mul_sum] at h3
    rw [sum_corner' hr fun i => ∑ j : Fin (w + 1), corner j c * A p i j, sum_corner' hc fun j => A p r j,
      sum_corner' hc fun j => A p (r + 1) j] at h3
    exact h3
  have hz : ∀ p < 2, ∀ i ≤ h, ∀ j ≤ w, A p i j = 0 := by
    intro p hp
    have hpar : ∀ i j, (i + j) % 2 = p → A p i j = 0 := fun i j h' => if_pos h'
    have hk : ∀ i j, ¬ Kept h w i j → A p i j = 0 := fun i j h' => by
      change (if _ = p then 0 else F _ _) = 0
      rw [hF0 _ _ h', ite_self]
    by_cases e : p = 0
    · -- the `X` checks
      refine chain hh (A p) (hsum p hp) (fun i _ => ?_) hpar hp
      by_cases e' : (i + 0) % 2 = p
      · exact hpar _ _ e'
      · refine hk _ _ fun h' => ?_
        unfold Kept at h'
        omega
    · -- the `Z` checks
      have h4 := chain (h := w) (w := h) (p := p) hw (fun i j => A p j i)
        (fun r hr c hc => by rw [← hsum p hp c hc r hr]; ring) (fun i _ => by
          by_cases e' : (0 + i) % 2 = p
          · exact hpar _ _ e'
          · refine hk _ _ fun h' => ?_
            unfold Kept at h'
            omega) (fun i j h' => hpar j i (by rw [add_comm]; exact h')) hp
      exact fun i hi j hj => h4 j hj i hi
  have h5 : ∀ p < 2, A p (patchCell h w a).1.1 (patchCell h w a).1.2 = 0 := fun p hp =>
    hz p hp _ (Nat.lt_succ_iff.mp (patchCell h w a).1.1.2) _ (Nat.lt_succ_iff.mp (patchCell h w a).1.2.2)
  rw [← hF a]
  rcases Nat.mod_two_eq_zero_or_one ((patchCell h w a).1.1 + (patchCell h w a).1.2 : ℕ) with e | e
  · have := h5 1 (by norm_num)
    rwa [show A 1 _ _ = F _ _ from if_neg (by omega)] at this
  · have := h5 0 (by norm_num)
    rwa [show A 0 _ _ = F _ _ from if_neg (by omega)] at this

/-! ### The number of checks -/

lemma count_odd (n : ℕ) : ((Finset.range n).filter fun j => 0 < j ∧ j % 2 = 1).card = n / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h'
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

lemma count_even (n : ℕ) : ((Finset.range n).filter fun j => 0 < j ∧ j % 2 = 0).card = (n - 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h'
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

/-- The number of `j` with `0 < j < n` and given parity of `b + j`. -/
lemma count_parity (n b : ℕ) (p : ℕ) (hp : p < 2) :
    ((Finset.range n).filter fun j => 0 < j ∧ (b + j) % 2 = p).card =
      if b % 2 = p then (n - 1) / 2 else n / 2 := by
  split_ifs with e
  · rw [← count_even]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => and_congr_right fun _ => by omega)
  · rw [← count_odd]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => and_congr_right fun _ => by omega)

/-- **There are `h w - 1` checks.** -/
theorem card_cell (hh : 0 < h) (hw : 0 < w) : Fintype.card (Cell h w) + 1 = h * w := by
  classical
  have h1 : Fintype.card (Cell h w) = ∑ i ∈ Finset.range (h + 1), ∑ j ∈ Finset.range (w + 1),
      if Kept h w i j then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (w + 1), if Kept h w i j then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => if Kept h w i j then 1 else 0)]
  -- the number in one row of squares
  have row : ∀ i, 0 < i → i < h → ∑ j ∈ Finset.range (w + 1), (if Kept h w i j then 1 else 0) =
      (w - 1) + ((if i % 2 = 0 then 1 else 0) + if (i + w) % 2 = 0 then 1 else 0) := by
    intro i h2 h3
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h4 : ∀ j ∈ Finset.range v, (if Kept h (v + 1) i (j + 1) then 1 else 0) = 1 := fun j hj => by
      rw [Finset.mem_range] at hj
      exact if_pos (Or.inl ⟨h2, h3, by omega, by omega⟩)
    rw [Finset.sum_congr rfl h4, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have h5 : Kept h (v + 1) i 0 ↔ i % 2 = 0 := by unfold Kept; omega
    have h6 : Kept h (v + 1) i (v + 1) ↔ (i + (v + 1)) % 2 = 0 := by unfold Kept; omega
    simp only [h5, h6]
    omega
  have edge : ∀ i, i = 0 ∨ i = h → ∑ j ∈ Finset.range (w + 1), (if Kept h w i j then 1 else 0) =
      if i % 2 = 1 then (w - 1) / 2 else w / 2 := by
    intro i hi
    rw [Finset.sum_range_succ, if_neg (by unfold Kept; omega), add_zero, ← Finset.card_filter,
      ← count_parity w i 1 (by norm_num)]
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    rw [Finset.mem_range] at hj
    unfold Kept
    omega
  obtain ⟨u, rfl⟩ : ∃ u, h = u + 1 := ⟨h - 1, by omega⟩
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ', edge 0 (Or.inl rfl), edge (u + 1) (Or.inr rfl),
    Finset.sum_congr rfl fun i hi => row (i + 1) (Nat.succ_pos i) (by
      rw [Finset.mem_range] at hi; omega),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have shift : ∀ b p, p < 2 → ∑ i ∈ Finset.range u, (if (b + (i + 1)) % 2 = p then 1 else 0) =
      if b % 2 = p then u / 2 else (u + 1) / 2 := by
    intro b p hp
    have h2 := count_parity (u + 1) b p hp
    rw [Finset.card_filter, Finset.sum_range_succ', if_neg (by simp), add_zero, Nat.add_sub_cancel] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases e : (b + (i + 1)) % 2 = p
    · rw [if_pos e, if_pos ⟨Nat.succ_pos i, e⟩]
    · rw [if_neg e, if_neg fun h' => e h'.2]
  have s1 : ∑ i ∈ Finset.range u, (if (i + 1) % 2 = 0 then 1 else 0) = u / 2 := by
    have h2 := shift 0 0 (by norm_num)
    rw [if_pos rfl] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [zero_add]
  have s2 := shift w 0 (by norm_num)
  have s2' : ∑ i ∈ Finset.range u, (if (i + 1 + w) % 2 = 0 then 1 else 0) =
      if w % 2 = 0 then u / 2 else (u + 1) / 2 := by
    rw [← s2]
    exact Finset.sum_congr rfl fun i _ => by rw [add_comm (i + 1) w]
  rw [s1, s2']
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have e : (u + 1) * (v + 1) = u * v + u + v + 1 := by ring
  rw [e, Nat.add_sub_cancel]
  generalize u * v = m
  rw [if_neg (by norm_num : ¬ 0 % 2 = 1)]
  split_ifs <;> omega

/-- The patch has one logical qubit. -/
theorem patch_logical (hh : 0 < h) (hw : 0 < w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) :
    (patch h w σ).k = 1 := by
  have h1 : Module.finrank (ZMod 2) (patch h w σ).space = Fintype.card (Cell h w) := by
    have h2 := finrank_span_eq_card (patch_indep hh hw σ)
    rw [Fintype.card_fin] at h2
    exact h2
  unfold PauliList.k
  rw [h1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← card_cell hh hw]
  omega

/-! ### Four layers -/

/-- The layer of the gate at a corner: upper left, upper right, lower left, lower right. -/
noncomputable def patchTime (a : Fin (Fintype.card (Cell h w))) (d : Fin h × Fin w) : Fin 4 :=
  Fin.ofNat 4 (2 * ((d.1 : ℕ) + 1 - (patchCell h w a).1.1) + ((d.2 : ℕ) + 1 - (patchCell h w a).1.2))

lemma patchTime_val {a : Fin (Fintype.card (Cell h w))} {d : Fin h × Fin w} (hd : patchRow h w a d ≠ 0) :
    (patchTime a d : ℕ) =
      2 * ((d.1 : ℕ) + 1 - (patchCell h w a).1.1) + ((d.2 : ℕ) + 1 - (patchCell h w a).1.2) := by
  have h1 := patchRow_ne_zero.mp hd
  unfold patchTime
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

/-- **The schedule of the standard circuit.** -/
noncomputable def patchSchedule (h w : ℕ) : Schedule (patchRow h w) 4 where
  time := patchTime
  check_inj a d d' h1 h2 e := by
    have e' := congrArg Fin.val e
    rw [patchTime_val h1, patchTime_val h2] at e'
    rw [patchRow_ne_zero] at h1 h2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
  data_inj d a a' h1 h2 e := by
    have e' := congrArg Fin.val e
    rw [patchTime_val h1, patchTime_val h2] at e'
    rw [patchRow_ne_zero] at h1 h2
    refine (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> omega

/-- For two neighboring checks the same one comes first on all common data qubits. -/
lemma patch_balanced (h w : ℕ) : (patchSchedule h w).Balanced (patchKind h w) := by
  classical
  intro a b ha hb
  -- which of the two comes first
  let P : Prop := ((patchCell h w b).1.1 : ℕ) < (patchCell h w a).1.1 ∨
    ((patchCell h w b).1.1 : ℕ) = (patchCell h w a).1.1 ∧
      ((patchCell h w b).1.2 : ℕ) < (patchCell h w a).1.2
  have h1 : ∀ d, (patchRow h w a d ≠ 0 ∧ patchRow h w b d ≠ 0 ∧
      (patchSchedule h w).time a d < (patchSchedule h w).time b d) ↔
        ((patchRow h w a d ≠ 0 ∧ patchRow h w b d ≠ 0) ∧ P) := by
    intro d
    rw [and_assoc]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [Fin.lt_def]
    change (patchTime a d : ℕ) < (patchTime b d : ℕ) ↔ _
    rw [patchTime_val h1, patchTime_val h2]
    rw [patchRow_ne_zero] at h1 h2
    change _ ↔ _ ∨ _ ∧ _
    omega
  unfold Schedule.early
  rw [Finset.filter_congr fun d _ => h1 d]
  by_cases hP : P
  · have h2 : ((Finset.univ.filter fun d => (patchRow h w a d ≠ 0 ∧ patchRow h w b d ≠ 0) ∧ P).card :
        ZMod 2) = 0 := by
      refine Eq.trans ?_ (patch_even a b ha hb)
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases e1 : patchRow h w a d = 0
      · rw [if_neg fun h' => h'.1.1 e1, e1, zero_mul]
      by_cases e2 : patchRow h w b d = 0
      · rw [if_neg fun h' => h'.1.2 e2, e2, mul_zero]
      rw [if_pos ⟨⟨e1, e2⟩, hP⟩, (zmod2_cases _).resolve_left e1, (zmod2_cases _).resolve_left e2]
      rfl
    exact (ZMod.natCast_eq_zero_iff_even).mp h2
  · rw [Finset.filter_false_of_mem fun d _ h' => hP h'.2]
    exact ⟨0, rfl⟩

/-- **The circuit with four layers of CNOT gates**, for all signs and on the Tanner graph of the checks.
It has only named primitives, prepares every check qubit in a counted layer and has depth six. -/
theorem patch_circuit (hh : 1 < h) (hw : 1 < w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) :
    ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2),
      c.IsExact (patch h w σ) ∧ c.AllPrims ProgramGate ∧ CountsPreparation c ∧
        c.worstLayersWith QOp.IsCNOT = 4 ∧ c.T2 = 4 ∧ c.depth = 6 := by
  have h0 : Kept h w 1 1 := Or.inl ⟨one_pos, hh, one_pos, hw⟩
  let a : Fin (Fintype.card (Cell h w)) :=
    (patchCell h w).symm ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), h0⟩
  have ha : (patchCell h w a).1 = (⟨1, by omega⟩, ⟨1, by omega⟩) :=
    congrArg Subtype.val ((patchCell h w).apply_symm_apply _)
  have hr : 0 < Fintype.card (Cell h w) := lt_of_le_of_lt (Nat.zero_le _) a.2
  have hne : Nonempty (Fin h × Fin w) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hT : ∀ t : Fin 4, ∃ j q, patchRow h w j q ≠ 0 ∧ (patchSchedule h w).time j q = t := by
    intro t
    have ht := t.2
    have hd : patchRow h w a (⟨(t : ℕ) / 2, by omega⟩, ⟨(t : ℕ) % 2, by omega⟩) ≠ 0 := by
      rw [patchRow_ne_zero, ha]
      dsimp only
      omega
    refine ⟨a, _, hd, Fin.ext ?_⟩
    change (patchTime _ _ : ℕ) = _
    rw [patchTime_val hd, ha]
    dsimp only
    omega
  let E := tannerSites (patchKind h w) (patchRow h w) σ
  obtain ⟨h3, h4, -⟩ := (patchSchedule h w).counts (patchKind h w) E (codingOf _) σ hr
  obtain ⟨h5, h6, h7⟩ := (patchSchedule h w).counts_eq (patchKind h w) E (codingOf _) σ hr hT
  exact ⟨_, (patchSchedule h w).exact_of_balanced _ E (codingOf _) σ (patch_commuting σ)
    (patch_balanced h w), h3, h4, h5, h6, h7⟩

end Code

end C3
