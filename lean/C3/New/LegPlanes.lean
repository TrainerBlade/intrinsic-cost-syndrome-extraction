import C3.New.LegSurvivors

/-!
# The rule for all sets at once

For `A = B` the rule of Appendix F counts the pairs of data qubits, one for each leg along a check qubit, that the set
separates.  This file evaluates the count for all subsets of a small strip at the same time.  Bit `X` of a mask stands for the
subset with number `X`.  `levels` keeps the masks of the subsets with at least `1, 2, …` separated pairs, and
`passes_sound` says that a schedule passes all tests with `A = B` if these masks contain the masks of the subsets that need as
many legs.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

/-- The subsets that contain data qubit `i`. -/
def plane (n i : ℕ) : ℕ := maskOf (fun X => X.testBit i) (2 ^ n)

lemma testBit_plane {n i X : ℕ} (hX : X < 2 ^ n) : (plane n i).testBit X = X.testBit i := by
  unfold plane
  rw [testBit_maskOf, decide_eq_true hX, Bool.true_and]

/-- The subsets that separate the data qubits `u` and `v`. -/
def wave (n : ℕ) (pl : List ℕ) (u v : ℕ) : ℕ :=
  cond (Nat.ble (Nat.succ u) n) (cond (Nat.ble (Nat.succ v) n) (Nat.xor (pl.getD u 0) (pl.getD v 0)) 0) 0

/-- The pairs of data qubits for the legs along the check qubits. -/
def waves (n q : ℕ) (pl : List ℕ) (P : ℕ) : ℕ → List ℕ
  | 0 => []
  | a + 1 => cond (Nat.ble (Nat.succ (digit P (Nat.add q a))) n)
      (wave n pl (digit P a) (digit P (Nat.add q a)) :: wave n pl (digit P (Nat.add (Nat.mul 2 q) a)) (digit P (Nat.add q a)) :: waves n q pl P a)
      (wave n pl (digit P a) (digit P (Nat.add (Nat.mul 2 q) a)) :: waves n q pl P a)

/-- The number of masks that contain `X`. -/
def hits (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | W :: L => (if W.testBit X then 1 else 0) + hits X L

lemma extra_diag : ∀ (u v : Option Bool) (x : Bool),
    extra u (some (x, x)) v = (match u with | some s => if s = x then 0 else 1 | none => 0) + match v with | some s => if s = x then 0 else 1 | none => 0 := by
  decide

lemma testBit_wave {n : ℕ} {pl : List ℕ} (hpl : ∀ i < n, pl.getD i 0 = plane n i) {X : ℕ} (hX : X < 2 ^ n) (u v : ℕ) :
    (wave n pl u v).testBit X = (decide (u < n) && (decide (v < n) && (X.testBit u ^^ X.testBit v))) := by
  have key : ∀ x : ℕ, Nat.ble (Nat.succ x) n = decide (x < n) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  unfold wave
  rw [key, key]
  by_cases hu : u < n
  · by_cases hv : v < n
    · rw [decide_eq_true hu, decide_eq_true hv, cond_true, cond_true, Bool.true_and, Bool.true_and]
      change ((pl.getD u 0) ^^^ (pl.getD v 0)).testBit X = _
      rw [Nat.testBit_xor, hpl u hu, hpl v hv, testBit_plane hX, testBit_plane hX]
    · rw [decide_eq_true hu, decide_eq_false hv, cond_true, cond_false, Nat.zero_testBit]
      rfl
  · rw [decide_eq_false hu, cond_false, Nat.zero_testBit]
    rfl

/-- **The rule for `A = B`** counts the separated pairs. -/
lemma hits_waves {n q : ℕ} {pl : List ℕ} (hpl : ∀ i < n, pl.getD i 0 = plane n i) {X : ℕ} (hX : X < 2 ^ n) (P : ℕ) :
    ∀ k, hits X (waves n q pl P k) = ∑ a ∈ Finset.range k, extraN n q P X X a
  | 0 => rfl
  | a + 1 => by
    have key : ∀ x : ℕ, Nat.ble (Nat.succ x) n = decide (x < n) := fun x => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
    have hw : waves n q pl P (a + 1) = cond (Nat.ble (Nat.succ (digit P (Nat.add q a))) n)
      (wave n pl (digit P a) (digit P (Nat.add q a)) :: wave n pl (digit P (Nat.add (Nat.mul 2 q) a)) (digit P (Nat.add q a)) :: waves n q pl P a)
      (wave n pl (digit P a) (digit P (Nat.add (Nat.mul 2 q) a)) :: waves n q pl P a) := rfl
    rw [Finset.sum_range_succ, ← hits_waves hpl hX P a, hw, add_comm (hits X _)]
    unfold extraN sideN
    rw [key, key, key]
    by_cases hi : digit P (Nat.add q a) < n
    · rw [decide_eq_true hi, cond_true, cond_true, extra_diag]
      change (if _ then 1 else 0) + ((if _ then 1 else 0) + hits X _) = _ + hits X _
      rw [testBit_wave hpl hX, testBit_wave hpl hX, decide_eq_true hi, ← add_assoc]
      congr 1
      by_cases hj : digit P a < n <;> by_cases hk : digit P (Nat.add (Nat.mul 2 q) a) < n
      · rw [decide_eq_true hj, decide_eq_true hk]
        cases X.testBit (digit P a) <;> cases X.testBit (digit P (Nat.add (Nat.mul 2 q) a)) <;> cases X.testBit (digit P (Nat.add q a)) <;> rfl
      · rw [decide_eq_true hj, decide_eq_false hk]
        cases X.testBit (digit P a) <;> cases X.testBit (digit P (Nat.add q a)) <;> rfl
      · rw [decide_eq_false hj, decide_eq_true hk]
        cases X.testBit (digit P (Nat.add (Nat.mul 2 q) a)) <;> cases X.testBit (digit P (Nat.add q a)) <;> rfl
      · rw [decide_eq_false hj, decide_eq_false hk]
        rfl
    · rw [decide_eq_false hi, cond_false, cond_false]
      change (if _ then 1 else 0) + hits X _ = _ + hits X _
      rw [testBit_wave hpl hX]
      congr 1
      by_cases hj : digit P a < n <;> by_cases hk : digit P (Nat.add (Nat.mul 2 q) a) < n
      · rw [decide_eq_true hj, decide_eq_true hk]
        cases X.testBit (digit P a) <;> cases X.testBit (digit P (Nat.add (Nat.mul 2 q) a)) <;> rfl
      · rw [decide_eq_true hj, decide_eq_false hk]
        cases X.testBit (digit P a) <;> rfl
      · rw [decide_eq_false hj, decide_eq_true hk]
        rfl
      · rw [decide_eq_false hj, decide_eq_false hk]
        rfl

/-! ### Masks of the subsets with many separated pairs -/

/-- Add one pair.  `p` is the mask for the level below the first entry of the list. -/
def bump {α : Type} (W : ℕ) : ℕ → List ℕ → (List ℕ → α) → α
  | _, [], f => f []
  | p, t :: ts, f => force (Nat.lor t (Nat.land p W)) fun t' => bump W t ts fun ts' => f (t' :: ts')

/-- Add all pairs of a list. -/
def levels {α : Type} (full : ℕ) : List ℕ → List ℕ → (List ℕ → α) → α
  | [], ts, f => f ts
  | W :: L, ts, f => bump W full ts fun ts' => levels full L ts' f

/-- The masks `R` are contained in the masks `T`. -/
def covered : List ℕ → List ℕ → Bool
  | [], _ => true
  | r :: R, [] => cond (Nat.beq r 0) (covered R []) false
  | r :: R, t :: T => cond (Nat.beq (minus r t) 0) (covered R T) false

/-- Entry `i` of the list is the level `k + i + 1` for the subset `X` with `s` separated pairs. -/
def Lev (X s k : ℕ) (ts : List ℕ) : Prop := ∀ i < ts.length, (ts.getD i 0).testBit X = decide (k + i + 1 ≤ s)

lemma bump_sound {α : Type} {W X s : ℕ} : ∀ (ts : List ℕ) (p k : ℕ) (f : List ℕ → α), p.testBit X = decide (k ≤ s) → Lev X s k ts →
    ∃ ts', ts'.length = ts.length ∧ bump W p ts f = f ts' ∧ Lev X (s + if W.testBit X then 1 else 0) k ts'
  | [], p, k, f, _, _ => ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | t :: ts, p, k, f, hp, h => by
    have h0 := h 0 (Nat.succ_pos _)
    change t.testBit X = _ at h0
    obtain ⟨ts', h1, h2, h3⟩ := bump_sound (W := W) ts t (k + 1) (fun ts' => f ((t ||| (p &&& W)) :: ts')) h0 fun i hi => by
      have h4 := h (i + 1) (Nat.succ_lt_succ hi)
      rw [show k + (i + 1) + 1 = k + 1 + i + 1 by ring] at h4
      exact h4
    refine ⟨(t ||| (p &&& W)) :: ts', by rw [List.length_cons, List.length_cons, h1], ?_, fun i hi => ?_⟩
    · unfold bump
      rw [force_eq]
      exact h2
    · cases i with
      | zero =>
        change (t ||| (p &&& W)).testBit X = _
        rw [Nat.testBit_or, Nat.testBit_and, h0, hp, Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        split_ifs with h5
        · rw [h5]
          simp only [and_true]
          omega
        · rw [Bool.eq_false_iff.mpr h5]
          simp only [Bool.false_eq_true, and_false, or_false, add_zero]
      | succ i =>
        have h4 := h3 i (Nat.lt_of_succ_lt_succ hi)
        rw [show k + (i + 1) + 1 = k + 1 + i + 1 by ring]
        exact h4

lemma levels_sound {α : Type} {full X : ℕ} (hX : full.testBit X = true) : ∀ (L ts : List ℕ) (s : ℕ) (f : List ℕ → α), Lev X s 0 ts →
    ∃ ts', ts'.length = ts.length ∧ levels full L ts f = f ts' ∧ Lev X (s + hits X L) 0 ts'
  | [], ts, s, f, h => ⟨ts, rfl, rfl, h⟩
  | W :: L, ts, s, f, h => by
    obtain ⟨ts₁, h1, h2, h3⟩ := bump_sound (W := W) ts full 0 (fun ts' => levels full L ts' f) (by rw [hX]; rfl) h
    obtain ⟨ts₂, h4, h5, h6⟩ := levels_sound hX L ts₁ _ f h3
    refine ⟨ts₂, h4.trans h1, ?_, ?_⟩
    · unfold levels
      rw [h2, h5]
    · unfold hits
      rw [← add_assoc]
      exact h6

lemma covered_sound {X : ℕ} : ∀ (R T : List ℕ), covered R T = true → ∀ i, (R.getD i 0).testBit X = true → (T.getD i 0).testBit X = true
  | [], T, _, i, h => by
    rw [List.getD_nil, Nat.zero_testBit] at h
    cases h
  | r :: R, [], e, i, h => by
    unfold covered at e
    rw [cond_and] at e
    cases i with
    | zero =>
      change r.testBit X = true at h
      rw [Nat.eq_of_beq_eq_true e.1, Nat.zero_testBit] at h
      cases h
    | succ i => exact covered_sound R [] e.2 i h
  | r :: R, t :: T, e, i, h => by
    unfold covered at e
    rw [cond_and] at e
    cases i with
    | zero =>
      change r.testBit X = true at h
      have h1 := congrArg (fun x => Nat.testBit x X) (Nat.eq_of_beq_eq_true e.1)
      simp only [testBit_minus, h, Nat.zero_testBit, Bool.true_and, Bool.not_eq_false'] at h1
      exact h1
    | succ i => exact covered_sound R T e.2 i h

/-! ### The tests with equal sets -/

/-- The subsets with numbers below `k` need at most as many legs as the masks `R` say: a subset that needs `i + 1` legs is in
the mask with number `i`. -/
def needs (n m T O : ℕ) (R : List ℕ) : ℕ → Bool
  | 0 => true
  | X + 1 => force (Nat.sub (rankAt n m T O X X) (Nat.add (pc n X 0) (pc n X 0))) fun r =>
      cond (Nat.beq r 0) (needs n m T O R X) (cond (Nat.beq (Nat.land (Nat.shiftRight (R.getD (Nat.pred r) 0) X) 1) 1) (needs n m T O R X) false)

lemma needs_sound {n m T O : ℕ} {R : List ℕ} : ∀ {k : ℕ}, needs n m T O R k = true → ∀ X < k,
    rankAt n m T O X X - (pc n X 0 + pc n X 0) = 0 ∨
      (R.getD (rankAt n m T O X X - (pc n X 0 + pc n X 0) - 1) 0).testBit X = true
  | 0, _, X, hX => absurd hX (Nat.not_lt_zero _)
  | k + 1, h, X, hX => by
    unfold needs at h
    rw [force_eq] at h
    by_cases h1 : X = k
    · subst h1
      cases h2 : Nat.beq (Nat.sub (rankAt n m T O X X) (Nat.add (pc n X 0) (pc n X 0))) 0
      · rw [h2, cond_false, cond_and] at h
        refine Or.inr ?_
        have h3 : (R.getD (Nat.pred (Nat.sub (rankAt n m T O X X) (Nat.add (pc n X 0) (pc n X 0)))) 0 >>> X) &&& 1 = 1 := Nat.eq_of_beq_eq_true h.1
        change (R.getD (Nat.pred (Nat.sub (rankAt n m T O X X) (Nat.add (pc n X 0) (pc n X 0)))) 0).testBit X = true
        have h4 := Nat.testBit_shiftRight (R.getD (Nat.pred (Nat.sub (rankAt n m T O X X) (Nat.add (pc n X 0) (pc n X 0)))) 0) (i := X) (j := 0)
        rw [add_zero] at h4
        rw [← h4, Nat.testBit_zero, decide_eq_true_eq]
        rw [Nat.and_one_is_mod] at h3
        exact h3
      · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · refine needs_sound (k := k) ?_ X (by omega)
      cases h2 : Nat.beq (Nat.sub (rankAt n m T O k k) (Nat.add (pc n k 0) (pc n k 0))) 0
      · rw [h2, cond_false, cond_and] at h
        exact h.2
      · rw [h2, cond_true] at h
        exact h

/-- The schedule `P` has enough legs for all masks in `R`. -/
def passes (n q : ℕ) (pl : List ℕ) (full : ℕ) (R zeros : List ℕ) (P : ℕ) : Bool := levels full (waves n q pl P q) zeros (covered R)

/-- **All tests with `A = B` at once.** -/
theorem passes_sound {n q m T O : ℕ} {pl R zeros : List ℕ} (hpl : ∀ i < n, pl.getD i 0 = plane n i) (hz : ∀ i, zeros.getD i 0 = 0)
    (hR : needs n m T O R (2 ^ n) = true) {P : ℕ}
    (h : passes n q pl (2 ^ 2 ^ n - 1) R zeros P = true) (X : ℕ) (hX : X < 2 ^ n) :
    rankAt n m T O X X ≤ countN n q P X X q + (pc n X 0 + pc n X 0) := by
  have h1 : countN n q P X X q = hits X (waves n q pl P q) := by
    rw [countN_eq, hits_waves hpl hX P q, Nat.xor_self, pc_eq]
    have h2 : ∀ k, pc n 0 k = k := by
      intro k
      rw [pc_eq]
      simp [Nat.zero_testBit]
    have h3 := h2 0
    rw [pc_eq] at h3
    omega
  obtain ⟨ts, h2, h3, h4⟩ := levels_sound (full := 2 ^ 2 ^ n - 1) (X := X) (by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hX])
    (waves n q pl P q) zeros 0 (covered R) fun i _ => by rw [hz, Nat.zero_testBit, decide_eq_false (by omega)]
  unfold passes at h
  rw [h3] at h
  rw [h1]
  rcases needs_sound hR X hX with h5 | h5
  · omega
  · by_cases h6 : rankAt n m T O X X - (pc n X 0 + pc n X 0) = 0
    · omega
    · have h7 := covered_sound R ts h _ h5
      have h8 : rankAt n m T O X X - (pc n X 0 + pc n X 0) - 1 < ts.length := by
        by_contra h9
        rw [List.getD_eq_default _ _ (by omega), Nat.zero_testBit] at h7
        cases h7
      rw [h4 _ h8, decide_eq_true_eq] at h7
      omega

end C3.Legs
