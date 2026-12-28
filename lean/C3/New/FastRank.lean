import C3.New.CircuitCertificate

/-!
# Elimination on a packed matrix

A matrix over the field with two elements is one natural number, whose bit `S * i + b` is the entry
in row `i` and column `b`.  One step of the elimination takes the lowest row, its lowest nonzero
column, and adds the row to all rows with an entry in this column by one multiplication.  Hence a rank
costs a few operations on large numbers for each row, and the restriction of all rows to a set of
columns costs one operation.

`prank_eq` states that the value is the dimension of the span of the rows, and `chi_of_prank`
computes the cut cost of a region.
-/

namespace C3

open IntrinsicCutCost

/-! ### The evaluation -/

/-- The sum of `2 ^ (S * i)` for `i < m`. -/
def ones (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.lor (ones S m) (Nat.pow 2 (Nat.mul S m))

/-- The lowest bit of a number, as a power of two. -/
def lowBit (a : ℕ) : ℕ := Nat.land a (Nat.xor a (Nat.pred a))

/-- The rank of the first rows of a packed matrix, added to the last argument.  `O` is `ones S m`. -/
def prank (S O : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | m + 1, T, c => force (Nat.mod T (Nat.pow 2 S)) fun a =>
      cond (Nat.beq a 0) (force (Nat.shiftRight T S) fun T' => prank S O m T' c)
        (force (lowBit a) fun q => force (Nat.div (Nat.land T (Nat.mul O q)) q) fun M =>
          force (Nat.shiftRight (Nat.xor T (Nat.mul M a)) S) fun T' => prank S O m T' (Nat.succ c))

/-- Pack a list of rows with `S` columns. -/
def packR (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor (Nat.mod a (Nat.pow 2 S)) (Nat.shiftLeft (packR S l) S)

/-! ### Bits -/

/-- Row `i` of a packed matrix. -/
def rowOf (S T i : ℕ) : ℕ := (T >>> (S * i)) % 2 ^ S

lemma testBit_rowOf (S T i b : ℕ) :
    (rowOf S T i).testBit b = (decide (b < S) && T.testBit (S * i + b)) := by
  unfold rowOf
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma rowOf_lt (S T i : ℕ) : rowOf S T i < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)

lemma testBit_ones {S : ℕ} (hS : 0 < S) : ∀ (m i b : ℕ), b < S →
    (ones S m).testBit (S * i + b) = (decide (i < m) && decide (b = 0))
  | 0, i, b, _ => by simp [ones]
  | m + 1, i, b, hb => by
    unfold ones
    rw [lor_bit, testBit_ones hS m i b hb]
    change (_ || (2 ^ (S * m)).testBit _) = _
    rw [Nat.testBit_two_pow]
    have h1 : S * m = S * i + b ↔ m = i ∧ b = 0 := by
      have := idx_inj (W := S) (n := m) (u := i) (i := 0) (i' := b) hS hb
      rw [Nat.add_zero] at this
      exact this.trans (and_congr_right fun _ => eq_comm)
    have h1' : decide (S * m = S * i + b) = (decide (m = i) && decide (b = 0)) := by
      rw [← Bool.decide_and]
      exact decide_eq_decide.mpr h1
    rw [h1']
    by_cases h2 : b = 0
    · subst h2
      by_cases h3 : i < m
      · have : i < m + 1 := by omega
        simp [h3, this]
      · by_cases h4 : m = i
        · subst h4; simp
        · have : ¬ i < m + 1 := by omega
          simp [h3, h4, this]
    · simp [h2]

/-- The lowest bit is a power of two with an exponent among the bits of the number. -/
lemma lowBit_eq : ∀ a : ℕ, a ≠ 0 → ∃ p, a.testBit p = true ∧ lowBit a = 2 ^ p := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · have hk : k ≠ 0 := by omega
      obtain ⟨p, h1, h2⟩ := ih k (by omega) hk
      refine ⟨p + 1, ?_, ?_⟩
      · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)]
        exact h1
      · rw [pow_succ, ← h2]
        change (2 * k) &&& ((2 * k) ^^^ (2 * k - 1)) = (k &&& (k ^^^ (k - 1))) * 2
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ i =>
          have e1 : (2 * k - 1) / 2 = k - 1 := by omega
          have e2 : (k &&& (k ^^^ (k - 1))) * 2 / 2 = k &&& (k ^^^ (k - 1)) := by omega
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ,
            Nat.testBit_succ, e1, e2, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_and,
            Nat.testBit_xor]
    · refine ⟨0, by simp [Nat.testBit_zero], ?_⟩
      change (2 * k + 1) &&& ((2 * k + 1) ^^^ (2 * k)) = 1
      apply Nat.eq_of_testBit_eq
      intro i
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ i =>
        have e1 : (2 * k + 1) / 2 = k := by omega
        rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          e1, Nat.mul_div_cancel_left _ (by norm_num)]
        simp

/-- Multiplication of a row by a number whose bits are at multiples of `S`. -/
lemma testBit_sparse_mul {S : ℕ} (hS : 0 < S) {a : ℕ} (ha : a < 2 ^ S) : ∀ (m M : ℕ),
    (∀ x, M.testBit x = true → ∃ i < m, x = S * i) → ∀ i b, b < S →
      (M * a).testBit (S * i + b) = (M.testBit (S * i) && a.testBit b)
  | 0, M, hM, i, b, _ => by
    have h0 : M = 0 := Nat.eq_of_testBit_eq fun x => by
      rw [Nat.zero_testBit]
      by_contra h
      obtain ⟨i, hi, -⟩ := hM x (by simpa using h)
      exact absurd hi (Nat.not_lt_zero _)
    simp [h0]
  | m + 1, M, hM, i, b, hb => by
    have hlow : M % 2 ^ S = (M.testBit 0).toNat := by
      apply Nat.eq_of_testBit_eq
      intro x
      rw [Nat.testBit_mod_two_pow]
      by_cases h0 : x = 0
      · subst h0
        cases M.testBit 0 <;> simp [hS]
      · have h1 : (M.testBit 0).toNat.testBit x = false := by
          cases M.testBit 0
          · simp
          · obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
            simp [Nat.testBit_succ]
        rw [h1]
        by_cases h2 : x < S
        · cases h3 : M.testBit x
          · simp
          · obtain ⟨j, -, hj⟩ := hM x h3
            have : j = 0 := by
              by_contra hj0
              have : S * 1 ≤ S * j := Nat.mul_le_mul_left _ (by omega)
              omega
            subst this
            omega
        · simp [h2]
    have hsplit : M * a = (M / 2 ^ S * a) * 2 ^ S + (M.testBit 0).toNat * a := by
      conv_lhs => rw [← Nat.div_add_mod M (2 ^ S), hlow]
      ring
    have hsm : (M.testBit 0).toNat * a < 2 ^ S := by
      cases M.testBit 0
      · simp
      · simpa using ha
    rw [hsplit, mul_comm (M / 2 ^ S * a), Nat.testBit_two_pow_mul_add _ hsm]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, if_pos hb]
      cases M.testBit 0 <;> simp
    | succ i =>
      have h1 : ¬ S * (i + 1) + b < S := by
        have : S * 1 ≤ S * (i + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : S * (i + 1) + b - S = S * i + b := by
        rw [Nat.mul_add]
        omega
      rw [if_neg h1, h2, testBit_sparse_mul hS ha m (M / 2 ^ S) (fun x hx => ?_) i b hb]
      · rw [Nat.testBit_div_two_pow, Nat.mul_add, Nat.mul_one]
      · rw [Nat.testBit_div_two_pow] at hx
        obtain ⟨j, hj, hj'⟩ := hM _ hx
        cases j with
        | zero => omega
        | succ j =>
          refine ⟨j, by omega, ?_⟩
          rw [Nat.mul_add] at hj'
          omega

lemma rowOf_shift (S T i : ℕ) : rowOf S (T >>> S) i = rowOf S T (i + 1) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_rowOf, testBit_rowOf, Nat.testBit_shiftRight]
  congr 2
  ring

/-- The rows after one step. -/
lemma rowOf_step {S : ℕ} (hS : 0 < S) {T m p : ℕ} (hp : p < S) (i : ℕ) (hi : i < m) :
    rowOf S ((T ^^^ ((T &&& (ones S (m + 1) * 2 ^ p)) / 2 ^ p * rowOf S T 0)) >>> S) i =
      if (rowOf S T (i + 1)).testBit p then rowOf S T (i + 1) ^^^ rowOf S T 0
        else rowOf S T (i + 1) := by
  set M := (T &&& (ones S (m + 1) * 2 ^ p)) / 2 ^ p with hM
  have hbit : ∀ x, M.testBit x = (T.testBit (x + p) && (ones S (m + 1)).testBit x) := by
    intro x
    rw [hM, Nat.testBit_div_two_pow, Nat.testBit_and, Nat.testBit_mul_two_pow]
    simp
  have hsp : ∀ x, M.testBit x = true → ∃ i < m + 1, x = S * i := by
    intro x hx
    rw [hbit, Bool.and_eq_true] at hx
    have h1 := hx.2
    have h2 : x = S * (x / S) + x % S := (Nat.div_add_mod x S).symm
    rw [h2, testBit_ones hS _ _ _ (Nat.mod_lt _ hS), Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at h1
    exact ⟨x / S, h1.1, by omega⟩
  rw [rowOf_shift]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < S
  · have h1 : M.testBit (S * (i + 1)) = (rowOf S T (i + 1)).testBit p := by
      have h2 : (ones S (m + 1)).testBit (S * (i + 1)) =
          (decide (i + 1 < m + 1) && decide (0 = 0)) := testBit_ones hS (m + 1) (i + 1) 0 hS
      rw [hbit, h2, testBit_rowOf]
      have h3 : i + 1 < m + 1 := by omega
      simp [h3, hp]
    rw [testBit_rowOf, Nat.testBit_xor,
      testBit_sparse_mul hS (rowOf_lt S T 0) (m + 1) M hsp (i + 1) b hb, h1]
    cases (rowOf S T (i + 1)).testBit p
    · simp [testBit_rowOf, hb]
    · rw [if_pos rfl, Nat.testBit_xor, testBit_rowOf S T (i + 1)]
      simp [hb]
  · have hlt : ∀ y, y < 2 ^ S → y.testBit b = false := fun y hy =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hlt _ (rowOf_lt _ _ _)]
    split_ifs
    · rw [Nat.testBit_xor, hlt _ (rowOf_lt _ _ _), hlt _ (rowOf_lt _ _ _)]
      rfl
    · rw [hlt _ (rowOf_lt _ _ _)]

/-! ### The rank -/

section Rank

variable {κ : Type*} [Finite κ] (e : κ → ℕ)

/-- The span of the first `m` rows. -/
def rowSpan (S T m : ℕ) : Submodule (ZMod 2) (κ → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun i : Fin m => vecOf e (rowOf S T i))

omit [Finite κ] in
lemma rowSpan_succ (S T m : ℕ) : rowSpan e S T (m + 1) =
    Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)} ⊔ rowSpan e S (T >>> S) m := by
  unfold rowSpan
  rw [← Submodule.span_union]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, ?_⟩) i
    change vecOf e (rowOf S (T >>> S) i) = vecOf e (rowOf S T (i + 1))
    rw [rowOf_shift]
  · rintro (h | ⟨i, rfl⟩)
    · exact ⟨0, h.symm⟩
    · refine ⟨i.succ, ?_⟩
      change vecOf e (rowOf S T (i + 1)) = vecOf e (rowOf S (T >>> S) i)
      rw [rowOf_shift]

/-- **The evaluation is the rank.** -/
theorem prank_eq {S : ℕ} (he : ∀ q < S, ∃ k, e k = q) {O : ℕ} : ∀ (m T c : ℕ),
    (∀ m' < m, ∀ p < S, ∀ T : ℕ, ∀ i < m',
      rowOf S ((T ^^^ ((T &&& (O * 2 ^ p)) / 2 ^ p * rowOf S T 0)) >>> S) i =
        if (rowOf S T (i + 1)).testBit p then rowOf S T (i + 1) ^^^ rowOf S T 0
          else rowOf S T (i + 1)) →
      prank S O m T c = c + Module.finrank (ZMod 2) (rowSpan e S T m)
  | 0, T, c, _ => by
    have h : rowSpan e S T 0 = ⊥ := by
      unfold rowSpan
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [h, finrank_bot]
    rfl
  | m + 1, T, c, hO => by
    have hO' : ∀ m' < m, ∀ p < S, ∀ T : ℕ, ∀ i < m',
      rowOf S ((T ^^^ ((T &&& (O * 2 ^ p)) / 2 ^ p * rowOf S T 0)) >>> S) i =
        if (rowOf S T (i + 1)).testBit p then rowOf S T (i + 1) ^^^ rowOf S T 0
          else rowOf S T (i + 1) := fun m' hm => hO m' (by omega)
    have hrow : Nat.mod T (Nat.pow 2 S) = rowOf S T 0 := by
      change T % 2 ^ S = (T >>> (S * 0)) % 2 ^ S
      simp
    unfold prank
    rw [force_eq, hrow, rowSpan_succ]
    cases h0 : Nat.beq (rowOf S T 0) 0
    · -- a pivot
      rw [cond_false, force_eq, force_eq, force_eq]
      have hne : rowOf S T 0 ≠ 0 := Nat.ne_of_beq_eq_false h0
      obtain ⟨p, hp1, hp2⟩ := lowBit_eq _ hne
      have hpS : p < S := by
        by_contra hcon
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (rowOf_lt S T 0)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hp1
        exact absurd hp1 (by simp)
      rw [hp2]
      set T' := Nat.shiftRight (Nat.xor T (Nat.mul (Nat.div (Nat.land T (Nat.mul O (2 ^ p))) (2 ^ p))
        (rowOf S T 0))) S with hT'
      have hrows : ∀ i < m, rowOf S T' i = if (rowOf S T (i + 1)).testBit p then
          rowOf S T (i + 1) ^^^ rowOf S T 0 else rowOf S T (i + 1) :=
        fun i hi => hO m (by omega) p hpS T i hi
      rw [prank_eq he m T' _ hO']
      -- the span does not change
      have hspan : Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)} ⊔ rowSpan e S (T >>> S) m =
          Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)} ⊔ rowSpan e S T' m := by
        have hr0 : vecOf e (rowOf S T 0) ∈ Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)} :=
          Submodule.mem_span_singleton_self _
        apply le_antisymm
        · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, rfl⟩
          have h1 : vecOf e (rowOf S T' i) ∈ rowSpan e S T' m := Submodule.subset_span ⟨i, rfl⟩
          rw [hrows i i.2] at h1
          change vecOf e (rowOf S (T >>> S) i) ∈ _
          rw [rowOf_shift]
          split_ifs at h1
          · rw [vecOf_xor] at h1
            have h2 := Submodule.add_mem_sup hr0 h1
            have h3 : vecOf e (rowOf S T 0) + (vecOf e (rowOf S T (i + 1)) +
                vecOf e (rowOf S T 0)) = vecOf e (rowOf S T (i + 1)) := by
              funext k
              simp only [Pi.add_apply]
              rw [add_comm, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rwa [h3] at h2
          · exact Submodule.mem_sup_right h1
        · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
          rintro _ ⟨i, rfl⟩
          have h1 : vecOf e (rowOf S (T >>> S) i) ∈ rowSpan e S (T >>> S) m :=
            Submodule.subset_span ⟨i, rfl⟩
          rw [rowOf_shift] at h1
          change vecOf e (rowOf S T' i) ∈ _
          rw [hrows i i.2]
          split_ifs
          · rw [vecOf_xor, add_comm]
            exact Submodule.add_mem_sup hr0 h1
          · exact Submodule.mem_sup_right h1
      rw [hspan]
      -- the pivot row is independent of the others
      obtain ⟨k, hk⟩ := he p hpS
      have hzero : ∀ v ∈ rowSpan e S T' m, v k = 0 := by
        intro v hv
        refine Submodule.span_induction ?_ rfl (fun x y _ _ hx hy => ?_) (fun a x _ hx => ?_) hv
        · rintro _ ⟨i, rfl⟩
          change vecOf e (rowOf S T' i) k = 0
          rw [hrows i i.2]
          unfold vecOf
          rw [hk]
          by_cases h1 : (rowOf S T (i + 1)).testBit p = true
          · rw [if_pos h1, Nat.testBit_xor, h1, hp1]
            rfl
          · rw [if_neg h1, if_neg h1]
        · rw [Pi.add_apply, hx, hy, add_zero]
        · rw [Pi.smul_apply, hx, smul_zero]
      have hone : vecOf e (rowOf S T 0) k = 1 := by
        unfold vecOf
        rw [hk, hp1, if_pos rfl]
      have hinf : Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)} ⊓ rowSpan e S T' m = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv.1
        have h3 := hzero v hv.2
        rw [← ha, Pi.smul_apply, hone, smul_eq_mul, mul_one] at h3
        rw [← ha, h3, zero_smul]
        exact Submodule.zero_mem _
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) {vecOf e (rowOf S T 0)}) (rowSpan e S T' m)
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton (fun h => by
        rw [h] at hone
        exact zero_ne_one hone)] at hfin
      rw [hfin, Nat.succ_eq_add_one, add_assoc]
    · -- a zero row
      rw [cond_true, force_eq]
      change prank S O m (T >>> S) c = _
      rw [prank_eq he m _ _ hO', Nat.eq_of_beq_eq_true h0, vecOf_zero, Submodule.span_zero_singleton,
        bot_sup_eq]

end Rank

/-! ### Lists of rows and restriction to columns -/

lemma rowOf_packR (S : ℕ) : ∀ (l : List ℕ) (i : ℕ), rowOf S (packR S l) i = l.getD i 0 % 2 ^ S
  | [], i => by simp [packR, rowOf]
  | a :: l, i => by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_rowOf, Nat.testBit_mod_two_pow]
    by_cases hb : b < S
    · rw [decide_eq_true hb, Bool.true_and, Bool.true_and]
      unfold packR
      rw [lor_bit]
      change ((a % 2 ^ S).testBit _ || (packR S l <<< S).testBit _) = _
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      cases i with
      | zero =>
        have h1 : ¬ S ≤ b := by omega
        simp [hb, h1]
      | succ i =>
        have h1 : ¬ S * (i + 1) + b < S := by
          have : S * 1 ≤ S * (i + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        have h2 : S * (i + 1) + b - S = S * i + b := by
          rw [Nat.mul_add]
          omega
        have h3 : S ≤ S * (i + 1) + b := by omega
        have h4 := congrArg (fun m => m.testBit b) (rowOf_packR S l i)
        simp only [testBit_rowOf, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and] at h4
        rw [h2, h4, List.getD_cons_succ]
        simp [h1, h3]
    · simp [hb]

/-- The rows restricted to the columns in `U`. -/
lemma rowOf_restrict {S : ℕ} (hS : 0 < S) {m U : ℕ} (T i : ℕ) (hi : i < m) :
    rowOf S (T &&& (ones S m * (U % 2 ^ S))) i = rowOf S T i &&& U := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, testBit_rowOf, testBit_rowOf]
  by_cases hb : b < S
  · have hsp : ∀ x, (ones S m).testBit x = true → ∃ i < m, x = S * i := by
      intro x hx
      have h2 : x = S * (x / S) + x % S := (Nat.div_add_mod x S).symm
      rw [h2, testBit_ones hS _ _ _ (Nat.mod_lt _ hS), Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq] at hx
      exact ⟨x / S, hx.1, by omega⟩
    have h2 : (ones S m).testBit (S * i) = (decide (i < m) && decide (0 = 0)) :=
      testBit_ones hS m i 0 hS
    rw [Nat.testBit_and, testBit_sparse_mul hS (Nat.mod_lt _ (Nat.two_pow_pos S)) m _ hsp i b hb, h2,
      Nat.testBit_mod_two_pow]
    simp [hi, hb]
  · simp [hb]

/-- The rank of a list of rows with `S` columns. -/
def rankN (S : ℕ) (rows : List ℕ) : ℕ :=
  force (packR S rows) fun T => force (ones S rows.length) fun O => prank S O rows.length T 0

/-- The lower bound for `χ` on the columns in `U`, from the packed rows. -/
def costN (S m ρ T O U : ℕ) : ℕ :=
  force (Nat.mod U (Nat.pow 2 S)) fun U =>
  force (Nat.xor (Nat.pred (Nat.pow 2 S)) U) fun V =>
    Nat.sub (prank S O m (Nat.land T (Nat.mul O V)) (prank S O m (Nat.land T (Nat.mul O U)) 0)) ρ

section Sound

variable {κ : Type*} [Finite κ] {e : κ → ℕ}

omit [Finite κ] in
lemma vecOf_mod {S : ℕ} (hlt : ∀ k, e k < S) (a : ℕ) : vecOf e (a % 2 ^ S) = vecOf e a := by
  funext k
  unfold vecOf
  rw [Nat.testBit_mod_two_pow, decide_eq_true (hlt k), Bool.true_and]

/-- `ones S m` serves all shorter matrices. -/
lemma ones_step {S : ℕ} (hS : 0 < S) (m : ℕ) : ∀ m' < m, ∀ p < S, ∀ T : ℕ, ∀ i < m',
    rowOf S ((T ^^^ ((T &&& (ones S m * 2 ^ p)) / 2 ^ p * rowOf S T 0)) >>> S) i =
      if (rowOf S T (i + 1)).testBit p then rowOf S T (i + 1) ^^^ rowOf S T 0
        else rowOf S T (i + 1) := by
  intro m' hm p hp T i hi
  obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  exact rowOf_step hS hp i (by omega)

theorem finrank_of_rankN {S : ℕ} (hS : 0 < S) (hlt : ∀ k, e k < S) (he : ∀ q < S, ∃ k, e k = q)
    (rows : List ℕ) : Module.finrank (ZMod 2) (spanL e rows) = rankN S rows := by
  unfold rankN
  rw [force_eq, force_eq, prank_eq e he _ _ _ (ones_step hS _), zero_add, spanL_eq_range]
  unfold rowSpan
  have h : (fun i : Fin rows.length => vecOf e (rowOf S (packR S rows) i)) =
      fun i => vecOf e (rows.get i) := funext fun i => by
    rw [rowOf_packR, vecOf_mod hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    rfl
  rw [h]

/-- The rank of the rows restricted to a set of columns. -/
lemma prank_restrict {S : ℕ} (hS : 0 < S) (hlt : ∀ k, e k < S) (he : ∀ q < S, ∃ k, e k = q)
    (rows : List ℕ) (U c : ℕ) :
    prank S (ones S rows.length) rows.length
      (packR S rows &&& (ones S rows.length * (U % 2 ^ S))) c =
      c + Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
        (Set.range fun (i : Fin rows.length) (k : κ) =>
          if U.testBit (e k) then vecOf e (rows.get i) k else 0)) := by
  rw [prank_eq e he _ _ _ (ones_step hS _)]
  unfold rowSpan
  have h : (fun i : Fin rows.length => vecOf e (rowOf S
      (packR S rows &&& (ones S rows.length * (U % 2 ^ S))) i)) =
      fun i k => if U.testBit (e k) then vecOf e (rows.get i) k else 0 := funext fun i => by
    rw [rowOf_restrict hS _ _ i.2, rowOf_packR]
    funext k
    rw [vecOf_and, vecOf_mod hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    cases U.testBit (e k) <;> simp
  rw [h]

end Sound

/-- **The cut cost of a region from packed rows.** -/
theorem chi_of_prank {D : Type} [Fintype D] [DecidableEq D] {e : D × Fin 2 → ℕ} {S : ℕ} (hS : 0 < S)
    (hlt : ∀ k, e k < S) (he : ∀ q < S, ∃ k, e k = q) {m : ℕ} (H : Fin m → BinVec D) (rows : List ℕ)
    (hm : rows.length = m) (hH : ∀ i : Fin m, H i = vecOf e (rows.getD i 0)) (U : Finset D) (mU : ℕ)
    (hU : ∀ k, mU.testBit (e k) = decide (k.1 ∈ U)) {ρ : ℕ} (hr : rankN S rows = ρ) :
    costN S m ρ (packR S rows) (ones S m) mU = chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) := by
  classical
  subst hm
  have hH' : ∀ i : Fin rows.length, H i = vecOf e (rows.get i) := fun i => by
    rw [hH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    rfl
  unfold costN
  rw [force_eq, force_eq]
  set mU' := Nat.mod mU (Nat.pow 2 S) with hmU'
  have h1 : mU' = mU % 2 ^ S := rfl
  have hV : Nat.xor (Nat.pred (Nat.pow 2 S)) mU' = (Nat.xor (Nat.pred (Nat.pow 2 S)) mU') % 2 ^ S := by
    symm
    refine Nat.mod_eq_of_lt ?_
    refine Nat.xor_lt_two_pow ?_ (Nat.mod_lt _ (Nat.two_pow_pos S))
    change (2 ^ S).pred < 2 ^ S
    have := Nat.two_pow_pos S
    rw [Nat.pred_eq_sub_one]
    omega
  have bU : ∀ k, mU'.testBit (e k) = decide (k.1 ∈ U) := fun k => by
    rw [h1, Nat.testBit_mod_two_pow, decide_eq_true (hlt k), Bool.true_and, hU]
  have bV : ∀ k, (Nat.xor (Nat.pred (Nat.pow 2 S)) mU').testBit (e k) = decide (k.1 ∉ U) := by
    intro k
    change ((2 ^ S).pred ^^^ mU').testBit _ = _
    rw [Nat.testBit_xor, bU, Nat.pred_eq_sub_one, Nat.testBit_two_pow_sub_one,
      decide_eq_true (hlt k)]
    by_cases h : k.1 ∈ U <;> simp [h]
  have e1 := prank_restrict hS hlt he rows mU 0
  have e2 := fun c => prank_restrict hS hlt he rows (Nat.xor (Nat.pred (Nat.pow 2 S)) mU') c
  change prank S (ones S rows.length) rows.length (packR S rows &&& (ones S rows.length * _))
    (prank S (ones S rows.length) rows.length (packR S rows &&& (ones S rows.length * mU')) 0) - ρ = _
  rw [h1, e1, ← h1, hV, e2, zero_add, ← hr, ← finrank_of_rankN hS hlt he rows]
  have key : ∀ (M : ℕ) (P : D → Prop) [DecidablePred P], (∀ k, M.testBit (e k) = decide (P k.1)) →
      (Submodule.span (ZMod 2) (Set.range fun (i : Fin rows.length) (k : D × Fin 2) =>
        if M.testBit (e k) then vecOf e (rows.get i) k else 0)) =
      Submodule.span (ZMod 2) (Set.range fun (i : Fin rows.length) (c : D × Fin 2) =>
        if P c.1 then H i c else 0) := by
    intro M P _ hM
    congr 2
    funext i k
    rw [hM, hH']
    by_cases h : P k.1 <;> simp [h]
  rw [key mU (fun d => d ∈ U) hU, key _ (fun d => d ∉ U) bV]
  have h := lemma_3_2 (Matrix.of H) U
  rw [rank_side (Matrix.of H) (fun q => q ∈ U), rank_side (Matrix.of H) (fun q => q ∉ U),
    Matrix.rank_eq_finrank_span_row] at h
  have h4 : (Matrix.of H).row = fun i : Fin rows.length => vecOf e (rows.get i) := funext hH'
  rw [h4, ← spanL_eq_range] at h
  have h' : (chi (Submodule.span (ZMod 2) (Set.range H)) (U : Set D) : ℤ) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
        fun (i : Fin rows.length) (c : D × Fin 2) => if c.1 ∈ U then H i c else 0)) +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range
        fun (i : Fin rows.length) (c : D × Fin 2) => if c.1 ∉ U then H i c else 0)) -
      Module.finrank (ZMod 2) (spanL e rows) := h
  omega

end C3
