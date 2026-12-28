import C3.New.BitRank

/-!
# Refutations by unit propagation

A small checker for propositional refutations that the kernel evaluates.  A statement `h k` is attached
to every number `k`.  A clause is a pair of masks `(p, n)`: it says that `h k` holds for some bit `k` of
`p` or fails for some bit `k` of `n`.  A step adds a clause that follows from earlier ones by unit
propagation; the indices of the clauses that are used are packed into one number.  `refute_sound` says
that a list of steps that ends with the empty clause refutes the clauses in the store.  No property of
the program that found the steps is used.
-/

namespace C3

/-- The clause `(p, n)` holds for the statements `h`. -/
def Sat (h : ℕ → Prop) (p n : ℕ) : Prop :=
  (∃ k, p.testBit k = true ∧ h k) ∨ ∃ k, n.testBit k = true ∧ ¬ h k

/-! ### Clauses in a binary tree -/

/-- A list of clauses, stored as a tree.  The root has index zero, the odd indices are in the left
subtree. -/
inductive Store where
  | nil : Store
  | node (p n : ℕ) (l r : Store) : Store

/-- Read the clause with index `k` and continue. -/
def Store.get {α : Type} : Store → ℕ → (ℕ → ℕ → α) → α
  | .nil, _, f => f 1 1
  | .node p n l r, k, f => cond (Nat.beq k 0) (f p n)
      (cond (Nat.beq (Nat.land k 1) 1) (l.get (Nat.shiftRight k 1) f)
        (r.get (Nat.pred (Nat.shiftRight k 1)) f))

/-- Add a clause at a free index and continue with the evaluated tree. -/
def Store.put {α : Type} (p n : ℕ) : Store → ℕ → (Store → α) → α
  | .nil, _, f => f (.node p n .nil .nil)
  | .node p' n' l r, k, f => cond (Nat.beq (Nat.land k 1) 1)
      (l.put p n (Nat.shiftRight k 1) fun l' => f (.node p' n' l' r))
      (r.put p n (Nat.pred (Nat.shiftRight k 1)) fun r' => f (.node p' n' l r'))

/-- All clauses of the store hold. -/
def Store.Good (h : ℕ → Prop) : Store → Prop
  | .nil => True
  | .node p n l r => Sat h p n ∧ l.Good h ∧ r.Good h

lemma sat_default (h : ℕ → Prop) : Sat h 1 1 := by
  by_cases h0 : h 0
  · exact Or.inl ⟨0, rfl, h0⟩
  · exact Or.inr ⟨0, rfl, h0⟩

lemma Store.get_good {α : Type} {h : ℕ → Prop} (f : ℕ → ℕ → α) : ∀ (S : Store) (k : ℕ), S.Good h →
    ∃ p n, Sat h p n ∧ S.get k f = f p n
  | .nil, _, _ => ⟨1, 1, sat_default h, rfl⟩
  | .node p n l r, k, ⟨h0, hl, hr⟩ => by
    unfold Store.get
    cases Nat.beq k 0
    · rw [cond_false]
      cases Nat.beq (Nat.land k 1) 1
      · rw [cond_false]
        exact Store.get_good f r _ hr
      · rw [cond_true]
        exact Store.get_good f l _ hl
    · exact ⟨p, n, h0, rfl⟩

lemma Store.put_good {α : Type} {h : ℕ → Prop} {p n : ℕ} (hpn : Sat h p n) :
    ∀ (S : Store) (k : ℕ) (f : Store → α), S.Good h → ∃ S' : Store, S'.Good h ∧ S.put p n k f = f S'
  | .nil, _, _, _ => ⟨.node p n .nil .nil, ⟨hpn, trivial, trivial⟩, rfl⟩
  | .node p' n' l r, k, f, ⟨h0, hl, hr⟩ => by
    unfold Store.put
    cases Nat.beq (Nat.land k 1) 1
    · rw [cond_false]
      obtain ⟨r', h1, h2⟩ := Store.put_good hpn r (Nat.pred (Nat.shiftRight k 1))
        (fun r' => f (.node p' n' l r')) hr
      exact ⟨.node p' n' l r', ⟨h0, hl, h1⟩, h2⟩
    · rw [cond_true]
      obtain ⟨l', h1, h2⟩ := Store.put_good hpn l (Nat.shiftRight k 1)
        (fun l' => f (.node p' n' l' r)) hl
      exact ⟨.node p' n' l' r, ⟨h0, h1, hr⟩, h2⟩

/-! ### Unit propagation -/

/-- A nonzero number with this property is a power of two. -/
def single (x : ℕ) : Bool := Nat.beq (Nat.land x (Nat.pred x)) 0

lemma single_unique {x : ℕ} (h : single x = true) {i j : ℕ} (hi : x.testBit i = true)
    (hj : x.testBit j = true) : i = j := by
  have h0 : x &&& (x - 1) = 0 := Nat.eq_of_beq_eq_true h
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this hj hi (Ne.symm hij) (by omega)
  have h1 : (x - 1).testBit j = true := by
    have h2 : 2 ^ j ≤ x := Nat.ge_two_pow_of_testBit hj
    have h3 : x ≠ 2 ^ j := fun h => by
      rw [h, Nat.testBit_two_pow] at hi
      exact hij (of_decide_eq_true hi).symm
    have h4 : x / 2 ^ j = (x - 1) / 2 ^ j := by
      have h5 : x % 2 ^ j ≠ 0 := fun h6 => by
        have h7 := congrArg (Nat.testBit · i) h6
        simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit, hlt, decide_true, Bool.true_and] at h7
        rw [hi] at h7
        exact absurd h7 (by simp)
      have h6 := Nat.div_add_mod x (2 ^ j)
      have h7 := Nat.mod_lt x (Nat.two_pow_pos j)
      symm
      rw [Nat.div_eq_iff (Nat.two_pow_pos j)]
      constructor
      · have : x / 2 ^ j * 2 ^ j = 2 ^ j * (x / 2 ^ j) := mul_comm _ _
        omega
      · have : x / 2 ^ j * 2 ^ j = 2 ^ j * (x / 2 ^ j) := mul_comm _ _
        omega
    rw [Nat.testBit_eq_decide_div_mod_eq] at hj ⊢
    rwa [← h4]
  have h2 := congrArg (Nat.testBit · j) h0
  simp only [Nat.testBit_and, Nat.zero_testBit, hj, h1] at h2
  exact absurd h2 (by simp)

/-- The bits of `a` that are not in `b`. -/
def minus (a b : ℕ) : ℕ := Nat.xor a (Nat.land a b)

lemma testBit_minus (a b k : ℕ) : (minus a b).testBit k = (a.testBit k && !b.testBit k) := by
  change (a ^^^ (a &&& b)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit k <;> cases b.testBit k <;> rfl

/-- Unit propagation.  The statements with bits in `T` are assumed and those with bits in `F` are
excluded; the used clauses are the digits of `u` in base `4096`. -/
def propagate (S : Store) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m + 1, T, F, u => force (Nat.shiftRight u 12) fun u' =>
      S.get (Nat.land u 4095) fun p n => force (minus p F) fun p' => force (minus n T) fun n' =>
        cond (Nat.beq p' 0)
          (cond (Nat.beq n' 0) true
            (cond (single n') (force (Nat.lor F n') fun F' => propagate S m T F' u') false))
          (cond (Nat.beq n' 0)
            (cond (single p') (force (Nat.lor T p') fun T' => propagate S m T' F u') false) false)

lemma propagate_sound {h : ℕ → Prop} {S : Store} (hS : S.Good h) : ∀ (m T F u : ℕ),
    (∀ k, T.testBit k = true → h k) → (∀ k, F.testBit k = true → ¬ h k) →
    propagate S m T F u = true → False
  | 0, _, _, _, _, _, h0 => by simp [propagate] at h0
  | m + 1, T, F, u, hT, hF, h0 => by
    unfold propagate at h0
    rw [force_eq] at h0
    obtain ⟨p, n, hpn, h1⟩ := Store.get_good (h := h) (fun p n => force (minus p F) fun p' =>
      force (minus n T) fun n' => cond (Nat.beq p' 0)
          (cond (Nat.beq n' 0) true
            (cond (single n') (force (Nat.lor F n') fun F' =>
              propagate S m T F' (Nat.shiftRight u 12)) false))
          (cond (Nat.beq n' 0)
            (cond (single p') (force (Nat.lor T p') fun T' =>
              propagate S m T' F (Nat.shiftRight u 12)) false) false)) S (Nat.land u 4095) hS
    rw [h1, force_eq, force_eq, force_eq, force_eq] at h0
    have hsat : (∃ k, (minus p F).testBit k = true ∧ h k) ∨ ∃ k, (minus n T).testBit k = true ∧ ¬ h k := by
      rcases hpn with ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
      · refine Or.inl ⟨k, ?_, hk'⟩
        rw [testBit_minus, hk, Bool.true_and, Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr fun h2 => hF k h2 hk'
      · refine Or.inr ⟨k, ?_, hk'⟩
        rw [testBit_minus, hk, Bool.true_and, Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr fun h2 => hk' (hT k h2)
    have zero : ∀ x : ℕ, Nat.beq x 0 = true → ∀ k, x.testBit k = true → False := fun x hx k hk => by
      rw [Nat.eq_of_beq_eq_true hx, Nat.zero_testBit] at hk
      exact absurd hk (by simp)
    cases e1 : Nat.beq (minus p F) 0
    · rw [e1, cond_false] at h0
      cases e2 : Nat.beq (minus n T) 0
      · rw [e2, cond_false] at h0
        exact absurd h0 (by simp)
      · rw [e2, cond_true] at h0
        cases e3 : single (minus p F)
        · rw [e3, cond_false] at h0
          exact absurd h0 (by simp)
        · rw [e3, cond_true] at h0
          refine propagate_sound hS m _ F _ (fun k hk => ?_) hF h0
          change (T ||| minus p F).testBit k = true at hk
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact hT k hk
          · rcases hsat with ⟨k', hk', h2⟩ | ⟨k', hk', -⟩
            · rwa [single_unique e3 hk hk']
            · exact (zero _ e2 k' hk').elim
    · rw [e1, cond_true] at h0
      rcases hsat with ⟨k', hk', -⟩ | ⟨k', hk', h2⟩
      · exact zero _ e1 k' hk'
      · cases e2 : Nat.beq (minus n T) 0
        · rw [e2, cond_false] at h0
          cases e3 : single (minus n T)
          · rw [e3, cond_false] at h0
            exact absurd h0 (by simp)
          · rw [e3, cond_true] at h0
            refine propagate_sound hS m T _ _ hT (fun k hk => ?_) h0
            change (F ||| minus n T).testBit k = true at hk
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hF k hk
            · rwa [single_unique e3 hk hk']
        · exact zero _ e2 k' hk'

/-! ### Refutations -/

/-- A list of steps `(p, n, u)`.  Every clause `(p, n)` has to follow by unit propagation with the
clauses `u`, and the last one is empty.  `k` is the next free index. -/
def refute : List (ℕ × ℕ × ℕ) → Store → ℕ → Bool
  | [], _, _ => false
  | (p, n, u) :: l, S, k => cond (propagate S 1000 n p u)
      (cond (Nat.beq (Nat.lor p n) 0) true
        (S.put p n k fun S' => force (Nat.succ k) fun k' => refute l S' k')) false

theorem refute_sound {h : ℕ → Prop} : ∀ (l : List (ℕ × ℕ × ℕ)) (S : Store) (k : ℕ), S.Good h →
    refute l S k = true → False
  | [], _, _, _, h0 => by simp [refute] at h0
  | (p, n, u) :: l, S, k, hS, h0 => by
    unfold refute at h0
    cases e1 : propagate S 1000 n p u
    · rw [e1, cond_false] at h0
      exact absurd h0 (by simp)
    · rw [e1, cond_true] at h0
      have hpn : Sat h p n := by
        by_contra hc
        unfold Sat at hc
        push Not at hc
        exact propagate_sound hS 1000 n p u hc.2 hc.1 e1
      cases e2 : Nat.beq (Nat.lor p n) 0
      · rw [e2, cond_false] at h0
        obtain ⟨S', h1, h2⟩ := Store.put_good hpn S k
          (fun S' => force (Nat.succ k) fun k' => refute l S' k') hS
        rw [h2, force_eq] at h0
        exact refute_sound l S' _ h1 h0
      · have h3 : p ||| n = 0 := Nat.eq_of_beq_eq_true e2
        have h4 : p = 0 ∧ n = 0 := Nat.or_eq_zero_iff.mp h3
        rcases hpn with ⟨k', hk', -⟩ | ⟨k', hk', -⟩
        · rw [h4.1, Nat.zero_testBit] at hk'
          exact absurd hk' (by simp)
        · rw [h4.2, Nat.zero_testBit] at hk'
          exact absurd hk' (by simp)

end C3
