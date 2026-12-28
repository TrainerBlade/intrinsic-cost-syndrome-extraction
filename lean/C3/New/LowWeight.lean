import C3.New.CircuitCertificate

/-!
# A certified enumeration of sums of few generators

For a list of binary words `gs`, all sums of `w` words are enumerated at once: for every coordinate `q` the number `tab q gs w` contains in
its bits the values at `q` of all sums of `w` words.  Vertical counters add these tables over the coordinates.  `few_weight` states the
result of the evaluation `tally`: every sum of `w` words has at least `28` ones.  With four disjoint information sets this gives the
minimum weight of a space, because a word of weight at most `27` has at most six ones on one of the sets (`min_weight`).
-/

set_option linter.unusedSectionVars false

namespace C3.LowWeight

open Finset

/-! ### The tables -/

/-- The value of a word at a coordinate. -/
def at' (g q : ℕ) : Bool := Nat.testBit g q

/-- The values at `q` of all sums of `w` words of a list. -/
def tab (q : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: gs, 0 => tab q gs 0
  | g :: gs, w + 1 => tab q gs (w + 1) ||| ((tab q gs w ^^^ bif at' g q then 2 ^ gs.length.choose w - 1 else 0) <<< gs.length.choose (w + 1))

/-- The number of the sum of a set of words, which is given by a list of bits. -/
def idx : List Bool → ℕ
  | [] => 0
  | true :: a => a.length.choose (a.count true + 1) + idx a
  | false :: a => idx a

/-- The value at `q` of the sum of a set of words. -/
def par (q : ℕ) : List ℕ → List Bool → Bool
  | g :: gs, b :: a => xor (b && at' g q) (par q gs a)
  | _, _ => false

lemma idx_lt : ∀ a : List Bool, idx a < a.length.choose (a.count true)
  | [] => by decide
  | true :: a => by
    rw [idx, List.count_cons_self, List.length_cons, Nat.choose_succ_succ', add_comm (a.length.choose (a.count true))]
    exact Nat.add_lt_add_left (idx_lt a) _
  | false :: a => by
    have h : (false :: a).count true = a.count true := by simp
    rw [idx, h, List.length_cons]
    exact (idx_lt a).trans_le (Nat.choose_le_succ _ _)

lemma tab_lt (q : ℕ) : ∀ (gs : List ℕ) (w : ℕ), tab q gs w < 2 ^ gs.length.choose w
  | [], w => Nat.pos_of_ne_zero (by positivity)
  | _ :: gs, 0 => by
    rw [tab, List.length_cons, Nat.choose_zero_right]
    have h := tab_lt q gs 0
    rwa [Nat.choose_zero_right] at h
  | g :: gs, w + 1 => by
    rw [tab, List.length_cons, Nat.choose_succ_succ']
    refine Nat.or_lt_two_pow ((tab_lt q gs (w + 1)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))) ?_
    rw [Nat.shiftLeft_eq, pow_add]
    refine Nat.mul_lt_mul_of_pos_right (Nat.xor_lt_two_pow (tab_lt q gs w) ?_) (by positivity)
    cases at' g q
    · exact Nat.pos_of_ne_zero (by positivity)
    · exact Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) one_pos

/-- The table contains the value of every sum. -/
lemma tab_bit (q : ℕ) : ∀ (gs : List ℕ) (a : List Bool), a.length = gs.length → (tab q gs (a.count true)).testBit (idx a) = par q gs a
  | [], [], _ => by simp [tab, par]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | g :: gs, true :: a, h => by
    have hl : a.length = gs.length := by simpa using h
    have h1 := tab_bit q gs a hl
    have h2 := idx_lt a
    have h3 := tab_lt q gs (a.count true + 1)
    rw [List.count_cons_self, idx, par, tab, Nat.testBit_or, hl, Nat.testBit_lt_two_pow
      (h3.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))), Bool.false_or, Nat.testBit_shiftLeft,
      Nat.add_sub_cancel_left, Nat.testBit_xor, h1, Bool.true_and]
    rw [hl] at h2
    have h4 : decide (gs.length.choose (a.count true + 1) + idx a ≥ gs.length.choose (a.count true + 1)) = true := decide_eq_true (Nat.le_add_right _ _)
    rw [h4, Bool.true_and, Bool.xor_comm]
    congr 1
    cases at' g q
    · exact Nat.zero_testBit _
    · rw [cond_true, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h2
  | g :: gs, false :: a, h => by
    have hl : a.length = gs.length := by simpa using h
    have h1 := tab_bit q gs a hl
    have h2 := idx_lt a
    have hc : (false :: a).count true = a.count true := by simp
    rw [hc, idx, par, Bool.false_and, Bool.false_xor, ← h1]
    cases hw : a.count true with
    | zero => rfl
    | succ w =>
      rw [tab, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [hw, hl] at h2
      have h4 : decide (idx a ≥ gs.length.choose (w + 1)) = false := decide_eq_false (Nat.not_le.mpr h2)
      rw [h4, Bool.false_and, Bool.or_false]

/-! ### Vertical counters -/

/-- The number in one slot of a list of bit planes. -/
def val (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => (c.testBit s).toNat + 2 * val s cs

/-- Add one bit to every slot. -/
def inc : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, a => (c ^^^ a) :: inc cs (c &&& a)

lemma inc_length : ∀ (cs : List ℕ) (a : ℕ), (inc cs a).length = cs.length
  | [], _ => rfl
  | c :: cs, a => by rw [inc, List.length_cons, inc_length cs, List.length_cons]

lemma val_inc (s : ℕ) : ∀ (cs : List ℕ) (a : ℕ), val s (inc cs a) % 2 ^ cs.length = (val s cs + (a.testBit s).toNat) % 2 ^ cs.length
  | [], a => by simp [Nat.mod_one]
  | c :: cs, a => by
    have h := val_inc s cs (c &&& a)
    rw [inc, val, val, List.length_cons, pow_succ', Nat.testBit_xor]
    rw [Nat.testBit_and] at h
    have h1 : ((c.testBit s) ^^ (a.testBit s)).toNat + 2 * val s (inc cs (c &&& a)) ≡
        ((c.testBit s) ^^ (a.testBit s)).toNat + 2 * (val s cs + (c.testBit s && a.testBit s).toNat) [MOD 2 * 2 ^ cs.length] :=
      Nat.ModEq.add_left _ (Nat.ModEq.mul_left' 2 h)
    refine h1.trans ?_
    have h2 : ∀ x y : Bool, (x ^^ y).toNat + 2 * (x && y).toNat = x.toNat + y.toNat := by decide
    have h3 := h2 (c.testBit s) (a.testBit s)
    refine congrArg (· % (2 * 2 ^ cs.length)) ?_
    omega

/-- Add the tables of a list of coordinates. -/
def tallyOf (gs : List ℕ) (w : ℕ) (cs : List ℕ) : List ℕ → List ℕ
  | [] => cs
  | q :: qs => tallyOf gs w (inc cs (tab q gs w)) qs

lemma val_tally (gs : List ℕ) (a : List Bool) (ha : a.length = gs.length) : ∀ (qs cs : List ℕ),
    val (idx a) (tallyOf gs (a.count true) cs qs) % 2 ^ cs.length =
      (val (idx a) cs + (qs.map fun q => (par q gs a).toNat).sum) % 2 ^ cs.length
  | [], cs => by simp [tallyOf]
  | q :: qs, cs => by
    have h := val_tally gs a ha qs (inc cs (tab q gs (a.count true)))
    rw [inc_length] at h
    rw [tallyOf, h, List.map_cons, List.sum_cons, Nat.add_mod, val_inc, tab_bit q gs a ha, ← Nat.add_mod, add_assoc]

/-! ### The evaluation in the kernel -/

/-- Evaluate a number and continue with it.  The kernel stores the value of `n`, so later uses do not evaluate it again, and the number is
stored only once. -/
def see {α : Type} (n : ℕ) (f : ℕ → α) : α := cond (Nat.beq n n) (f n) (f n)

lemma see_eq {α : Type} (n : ℕ) (f : ℕ → α) : see n f = f n := by
  unfold see
  cases Nat.beq n n <;> rfl

/-- The sizes `n choose 0, …, n choose 6`. -/
def sizes (n : ℕ) : List ℕ := (List.range 7).map n.choose

/-- One row of Pascal's triangle from the previous one. -/
def pascal {α : Type} : ℕ → List ℕ → (List ℕ → α) → α
  | _, [], k => k []
  | p, s :: ss, k => see (Nat.add p s) fun t => pascal s ss fun r => k (t :: r)

/-- The tables for one more word. -/
def grow {α : Type} (b : Bool) : ℕ → ℕ → List ℕ → List ℕ → (List ℕ → α) → α
  | _, _, [], _, k => k []
  | _, _, _ :: _, [], k => k []
  | t0, s0, t :: ts, s :: ss, k =>
    see (Nat.lor t (Nat.shiftLeft (Nat.xor t0 (cond b (Nat.sub (Nat.pow 2 s0) 1) 0)) s)) fun t' => grow b t s ts ss fun r => k (t' :: r)

/-- The tables of all sums of at most six words, with the sizes. -/
def tables {α : Type} (q : ℕ) : List ℕ → (List ℕ → List ℕ → α) → α
  | [], k => k [0, 0, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0, 0]
  | g :: gs, k => tables q gs fun ts ss => match ts, ss with
    | t0 :: ts, s0 :: ss => grow (Nat.testBit g q) t0 s0 ts ss fun r => pascal s0 ss fun s => k (t0 :: r) (s0 :: s)
    | _, _ => k [] []

lemma pascal_eq {α : Type} (n : ℕ) (k : List ℕ → α) : ∀ (l w : ℕ), pascal (n.choose w) ((List.range' (w + 1) l).map n.choose) k =
    k ((List.range' (w + 1) l).map (n + 1).choose) := by
  intro l
  induction l generalizing k with
  | zero => intro w; rfl
  | succ l ih =>
    intro w
    rw [List.range'_succ, List.map_cons, List.map_cons, pascal, see_eq, ih, Nat.choose_succ_succ']
    rfl

lemma grow_eq {α : Type} (g q : ℕ) (gs : List ℕ) (k : List ℕ → α) : ∀ (l w : ℕ),
    grow (Nat.testBit g q) (tab q gs w) (gs.length.choose w) ((List.range' (w + 1) l).map (tab q gs)) ((List.range' (w + 1) l).map gs.length.choose) k =
      k ((List.range' (w + 1) l).map (tab q (g :: gs))) := by
  intro l
  induction l generalizing k with
  | zero => intro w; rfl
  | succ l ih =>
    intro w
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons, grow, see_eq, ih]
    rfl

lemma tables_eq {α : Type} (q : ℕ) : ∀ (gs : List ℕ) (k : List ℕ → List ℕ → α),
    tables q gs k = k ((List.range 7).map (tab q gs)) ((List.range 7).map gs.length.choose)
  | [], k => rfl
  | g :: gs, k => by
    have h : ∀ f : ℕ → ℕ, (List.range 7).map f = f 0 :: (List.range' (0 + 1) 6).map f := fun f => by
      rw [List.range_eq_range', List.range'_succ, List.map_cons]
    rw [tables, tables_eq q gs, h, h]
    change grow (Nat.testBit g q) (tab q gs 0) (gs.length.choose 0) _ _ _ = _
    rw [grow_eq, pascal_eq, h, h]
    simp only [tab, List.length_cons, Nat.choose_zero_right]

/-- Add one bit to every slot of a counter. -/
def incK {α : Type} : List ℕ → ℕ → (List ℕ → α) → α
  | [], _, k => k []
  | c :: cs, a, k => see (Nat.xor c a) fun c' => see (Nat.land c a) fun a' => incK cs a' fun r => k (c' :: r)

lemma incK_eq {α : Type} : ∀ (cs : List ℕ) (a : ℕ) (k : List ℕ → α), incK cs a k = k (inc cs a)
  | [], _, _ => rfl
  | c :: cs, a, k => by
    rw [incK, see_eq, see_eq, incK_eq cs]
    rfl

/-- Add the tables to the counters for all numbers of words. -/
def addAll {α : Type} : List (List ℕ) → List ℕ → (List (List ℕ) → α) → α
  | cs :: css, t :: ts, k => incK cs t fun cs' => addAll css ts fun r => k (cs' :: r)
  | _, _, k => k []

lemma addAll_eq {α : Type} : ∀ (css : List (List ℕ)) (ts : List ℕ) (k : List (List ℕ) → α), addAll css ts k = k (List.zipWith inc css ts)
  | [], _, _ => by simp [addAll]
  | _ :: _, [], _ => by simp [addAll]
  | cs :: css, t :: ts, k => by
    rw [addAll, incK_eq, addAll_eq css ts]
    rfl

/-- Add the tables of the coordinates `0, …, m - 1` to the counters. -/
def run (gs : List ℕ) (test : List (List ℕ) → Bool) : ℕ → List (List ℕ) → Bool
  | 0, css => test css
  | m + 1, css => tables m gs fun ts _ => addAll css ts fun css' => run gs test m css'

/-- The coordinates in the order of the evaluation. -/
def down : ℕ → List ℕ
  | 0 => []
  | m + 1 => m :: down m

lemma run_eq (gs : List ℕ) (test : List (List ℕ) → Bool) : ∀ (m : ℕ) (f : ℕ → List ℕ),
    run gs test m ((List.range 7).map f) = test ((List.range 7).map fun w => tallyOf gs w (f w) (down m))
  | 0, f => rfl
  | m + 1, f => by
    have h : List.zipWith inc ((List.range 7).map f) ((List.range 7).map (tab m gs)) = (List.range 7).map fun w => inc (f w) (tab m gs w) := rfl
    rw [run, tables_eq, addAll_eq, h, run_eq gs test m]
    rfl

/-- The start value `100` in every one of `2^i` slots, as eight bit planes. -/
def start (S : ℕ) : List ℕ := let o := 2 ^ S - 1; [0, 0, o, 0, 0, o, o, 0]

/-- The last bit plane is full for one to six words. -/
def full (sz : List ℕ) (css : List (List ℕ)) : Bool := (List.zipWith (fun S cs => Nat.beq (cs.getD 7 0) (Nat.sub (Nat.pow 2 S) 1)) sz css).tail.all id

/-- **The evaluation**: all sums of one to six words of the list have at least 28 ones among the first `m` coordinates. -/
def tally (gs : List ℕ) (m : ℕ) : Bool := let sz := sizes gs.length; run gs (full sz) m (sz.map start)

lemma val_lt (s : ℕ) : ∀ cs : List ℕ, val s cs < 2 ^ cs.length
  | [] => by simp [val]
  | c :: cs => by
    have h := val_lt s cs
    have h1 := Bool.toNat_lt (c.testBit s)
    rw [val, List.length_cons, pow_succ']
    omega

lemma tallyOf_length (gs : List ℕ) (w : ℕ) : ∀ (qs cs : List ℕ), (tallyOf gs w cs qs).length = cs.length
  | [], _ => rfl
  | q :: qs, cs => by rw [tallyOf, tallyOf_length gs w qs, inc_length]

lemma val_start {S s : ℕ} (h : s < S) : val s (start S) = 100 := by
  unfold start
  simp only [val, Nat.testBit_two_pow_sub_one, h, decide_true, Nat.zero_testBit, Bool.toNat_true, Bool.toNat_false]

lemma val_full {S s : ℕ} (h : s < S) (cs : List ℕ) (hl : cs.length = 8) (h7 : cs.getD 7 0 = 2 ^ S - 1) : 128 ≤ val s cs := by
  match cs, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7], _ =>
    have h1 : c7 = 2 ^ S - 1 := h7
    simp only [val, h1, Nat.testBit_two_pow_sub_one, h, decide_true, Bool.toNat_true]
    omega

/-- **Every sum of one to six words has at least 28 ones** among the first `m` coordinates, `m < 156`. -/
theorem few_weight (gs : List ℕ) {m : ℕ} (hm : m < 156) (h : tally gs m = true) (a : List Bool) (ha : a.length = gs.length)
    (h1 : 1 ≤ a.count true) (h6 : a.count true ≤ 6) : 28 ≤ ((down m).map fun q => (par q gs a).toNat).sum := by
  set w := a.count true with hw
  have h2 : (sizes gs.length).map start = (List.range 7).map fun w => start (gs.length.choose w) := by
    unfold sizes
    rw [List.map_map]
    rfl
  change run gs (full (sizes gs.length)) m ((sizes gs.length).map start) = true at h
  rw [h2] at h
  have h3 := (run_eq gs (full (sizes gs.length)) m fun w => start (gs.length.choose w)).symm.trans h
  have h4 : (tallyOf gs w (start (gs.length.choose w)) (down m)).getD 7 0 = 2 ^ gs.length.choose w - 1 := by
    unfold full sizes at h3
    have h5 : ∀ v ∈ List.range' 1 6, Nat.beq ((tallyOf gs v (start (gs.length.choose v)) (down m)).getD 7 0) (2 ^ gs.length.choose v - 1) = true := by
      intro v hv
      have h7 := List.all_eq_true.mp h3
      refine h7 _ ?_
      rw [List.range_eq_range', List.range'_succ, List.map_cons, List.map_cons, List.zipWith_cons_cons, List.tail_cons, List.zipWith_map]
      rw [List.zipWith_self]
      exact List.mem_map.mpr ⟨v, hv, rfl⟩
    exact Nat.eq_of_beq_eq_true (h5 w (List.mem_range'_1.mpr ⟨h1, by omega⟩))
  have h5 : idx a < gs.length.choose w := by
    rw [← ha]
    exact idx_lt a
  have h6' := val_tally gs a ha (down m) (start (gs.length.choose w))
  have hl : (start (gs.length.choose w)).length = 8 := rfl
  rw [← hw, hl, val_start h5] at h6'
  have h7 := val_full h5 _ ((tallyOf_length gs w (down m) _).trans hl) h4
  have h8 := val_lt (idx a) (tallyOf gs w (start (gs.length.choose w)) (down m))
  rw [tallyOf_length, hl] at h8
  rw [Nat.mod_eq_of_lt h8] at h6'
  have h9 : ((down m).map fun q => (par q gs a).toNat).sum ≤ m := by
    have h10 : ∀ m : ℕ, ((down m).map fun q => (par q gs a).toNat).sum ≤ m := by
      intro m
      induction m with
      | zero => exact le_refl _
      | succ m ih =>
        rw [down, List.map_cons, List.sum_cons]
        have := Bool.toNat_le (par m gs a)
        omega
    exact h10 m
  rw [Nat.mod_eq_of_lt (by omega)] at h6'
  omega

/-! ### The minimum weight of a space -/

/-- The value of a sum of words. -/
lemma bz_par (q : ℕ) : ∀ (gs : List ℕ) (c : ℕ → ZMod 2), bz (par q gs ((List.range gs.length).map fun j => decide (c j = 1))) =
    ∑ j ∈ range gs.length, c j * bz ((gs.getD j 0).testBit q)
  | [], c => by simp [par, bz]
  | g :: gs, c => by
    have h := bz_par q gs fun j => c (j + 1)
    have h1 : ∀ x : ZMod 2, bz (decide (x = 1)) = x := by decide
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, par, bz_xor, bz_and, h1, sum_range_succ']
    rw [add_comm]
    exact congrArg₂ (· + ·) h rfl

lemma count_range (f : ℕ → Bool) : ∀ k : ℕ, ((List.range k).map f).count true = ((range k).filter fun j => f j = true).card
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.count_append, count_range f k, Finset.range_add_one, filter_insert]
    cases h : f k
    · simp [h]
    · rw [if_pos rfl, card_insert_of_notMem (by simp)]
      simp [h]

lemma sum_down (f : ℕ → ℕ) : ∀ m : ℕ, ((down m).map f).sum = ∑ q ∈ range m, f q
  | 0 => rfl
  | m + 1 => by rw [down, List.map_cons, List.sum_cons, sum_down f m, sum_range_succ, add_comm]

/-- **The minimum weight from four information sets.**  A space of dimension `k` has four systematic lists of generators, the four sets of
information coordinates are disjoint, and every sum of one to six words of a list has weight at least 28.  Then every nonzero word has
weight at least 28: a word of weight at most 27 has at most six ones on one of the four sets, and is the sum of the corresponding words. -/
theorem min_weight {n k m : ℕ} (hmn : m ≤ n) (hm : m < 156) (S : Submodule (ZMod 2) (Fin n → ZMod 2)) (hS : Module.finrank (ZMod 2) S = k)
    (gs : Fin 4 → List ℕ) (I : Fin 4 → Fin k → Fin n) (hlen : ∀ t, (gs t).length = k)
    (hmem : ∀ t (j : Fin k), vecOf (Fin.val : Fin n → ℕ) ((gs t).getD j.1 0) ∈ S)
    (hsys : ∀ t (i j : Fin k), ((gs t).getD j.1 0).testBit (I t i).1 = decide (j = i))
    (hI : Function.Injective fun p : Fin 4 × Fin k => I p.1 p.2) (ht : ∀ t, tally (gs t) m = true)
    (v : Fin n → ZMod 2) (hv : v ∈ S) (h0 : v ≠ 0) : 28 ≤ (univ.filter fun q => v q ≠ 0).card := by
  classical
  by_contra hlow
  -- one information set with at most six ones
  obtain ⟨t, h6⟩ : ∃ t, (univ.filter fun i => v (I t i) ≠ 0).card ≤ 6 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ t, (univ.filter fun i => v (I t i) ≠ 0).card ≤ (univ.filter fun q => v q ≠ 0).card := by
      have h2 : ∑ t, (univ.filter fun i => v (I t i) ≠ 0).card = (univ.filter fun p : Fin 4 × Fin k => v (I p.1 p.2) ≠ 0).card := by
        rw [card_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun t _ => by rw [card_filter]
      rw [h2]
      refine card_le_card_of_injOn (fun p => I p.1 p.2) (fun p hp => ?_) hI.injOn
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hp)).2⟩)
    have h3 := hcon 0
    have h4 := hcon 1
    have h5 := hcon 2
    have h6 := hcon 3
    rw [Fin.sum_univ_four] at h1
    omega
  -- the systematic list spans the space
  let g : Fin k → Fin n → ZMod 2 := fun j => vecOf (Fin.val : Fin n → ℕ) ((gs t).getD j.1 0)
  have hg : ∀ i j, g j (I t i) = if j = i then 1 else 0 := fun i j => by
    change (if ((gs t).getD j.1 0).testBit (I t i).1 = true then (1 : ZMod 2) else 0) = _
    rw [hsys]
    exact if_congr decide_eq_true_iff rfl rfl
  have hval : ∀ (c : Fin k → ZMod 2) (i : Fin k), (∑ j, c j • g j) (I t i) = c i := fun c i => by
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, hg, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  have hind : LinearIndependent (ZMod 2) g := Fintype.linearIndependent_iff.mpr fun c hc i => by
    rw [← hval c i, hc]
    rfl
  have hspan : Submodule.span (ZMod 2) (Set.range g) = S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact hmem t j
    · rw [finrank_span_eq_card hind, hS, Fintype.card_fin]
  rw [← hspan] at hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  have hci : ∀ i, c i = v (I t i) := fun i => by rw [← hc, hval]
  -- the sum as a list of bits
  let c' : ℕ → ZMod 2 := fun j => if h : j < k then c ⟨j, h⟩ else 0
  let a : List Bool := (List.range (gs t).length).map fun j => decide (c' j = 1)
  have ha : a.length = (gs t).length := by simp [a]
  have h01 : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1 := by decide
  have hcount : a.count true = (univ.filter fun i => v (I t i) ≠ 0).card := by
    change ((List.range (gs t).length).map fun j => decide (c' j = 1)).count true = _
    rw [count_range, hlen t]
    symm
    refine card_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h) fun j hj => ?_
    · have h1 : c' i.1 = c i := dif_pos i.2
      refine mem_filter.mpr ⟨mem_range.mpr i.2, decide_eq_true ?_⟩
      rw [h1, hci i]
      exact (h01 _).mp (mem_filter.mp hi).2
    · obtain ⟨h1, h2⟩ := mem_filter.mp hj
      have h3 := mem_range.mp h1
      have h4 : c' j = c ⟨j, h3⟩ := dif_pos h3
      refine ⟨⟨j, h3⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [← hci, ← h4]
      exact (h01 _).mpr (of_decide_eq_true h2)
  have hpar : ∀ q : Fin n, bz (par q.1 (gs t) a) = v q := fun q => by
    refine (bz_par q.1 (gs t) c').trans ?_
    rw [hlen t, ← hc, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun j => c' j * bz (((gs t).getD j 0).testBit q.1)) k]
    refine sum_congr rfl fun j _ => ?_
    have h1 : c' j.1 = c j := dif_pos j.2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    congr 1
    change _ = if ((gs t).getD j.1 0).testBit q.1 = true then (1 : ZMod 2) else 0
    cases ((gs t).getD j.1 0).testBit q.1 <;> rfl
  have h1 : 1 ≤ a.count true := by
    rw [hcount]
    refine card_pos.mpr ?_
    by_contra hcon
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
    refine h0 ?_
    rw [← hc]
    refine sum_eq_zero fun j _ => ?_
    rw [hci j, not_not.mp (hcon (mem_univ j)), zero_smul]
  have h2 := few_weight (gs t) hm (ht t) a ha h1 (hcount ▸ h6)
  rw [sum_down] at h2
  have h3 : ∑ q ∈ range m, (par q (gs t) a).toNat ≤ (univ.filter fun q => v q ≠ 0).card := by
    have h4 : ∑ q ∈ range m, (par q (gs t) a).toNat = ((range m).filter fun q => par q (gs t) a = true).card := by
      rw [card_filter]
      refine sum_congr rfl fun q _ => ?_
      cases par q (gs t) a <;> rfl
    rw [h4]
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      subst h
      exact h0 (funext fun q => q.elim0)
    let φ : ℕ → Fin n := fun q => if h : q < n then ⟨q, h⟩ else ⟨0, hn⟩
    have hφ : ∀ q (h : q < n), φ q = ⟨q, h⟩ := fun q h => dif_pos h
    refine card_le_card_of_injOn φ (fun q hq => ?_) fun q hq q' hq' h => ?_
    · obtain ⟨h5, h6⟩ := mem_filter.mp (mem_coe.mp hq)
      have h7 : q < n := (mem_range.mp h5).trans_le hmn
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [hφ q h7, ← hpar ⟨q, h7⟩]
      change bz (par q (gs t) a) ≠ 0
      rw [h6]
      decide
    · have h5 : q < n := (mem_range.mp (mem_filter.mp (mem_coe.mp hq)).1).trans_le hmn
      have h6 : q' < n := (mem_range.mp (mem_filter.mp (mem_coe.mp hq')).1).trans_le hmn
      rw [hφ q h5, hφ q' h6] at h
      exact congrArg Fin.val h
  omega

end C3.LowWeight
