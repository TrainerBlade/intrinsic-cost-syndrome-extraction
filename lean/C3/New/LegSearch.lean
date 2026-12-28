import C3.New.LegCount

/-!
# Finite searches over schedules

The tests of Appendix F are finite calculations with sets of legs.  A `Strip` is a list of data qubits of a code with
all checks that act on one of them.  A schedule is described by the statements `stm k`: in a certain layer, a certain
check interacts with a certain data qubit of the strip, or with a data qubit outside the strip.

* Two statements exclude each other if they give two partners to a check in one layer, or one data qubit to two checks
  in one layer (`clash_sound`).
* Every placement of the tensors with fewer legs than `λ(A,B)` requires that one of the pairs that it separates
  interacts (`test_sound`), if the schedule passes the test for `(A,B)`.
* `refuteC` evaluates a refutation of such clauses by unit propagation in the kernel, and `refuteC_sound` shows that it
  excludes the schedule.

A separate program found the clauses and the refutations.  Nothing about this program is used.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

/-! ### Unit propagation with exclusive statements -/

section Proof

variable {h : ℕ → Prop} {conf : ℕ → ℕ}

/-- The position of the highest bit of `n < 2 ^ 2 ^ j`, added to `c`.  Nothing about the result is used without a test. -/
def top : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | j + 1, n, c => force (Nat.pow 2 j) fun s => force (Nat.shiftRight n s) fun m =>
      cond (Nat.beq m 0) (top j n c) (force (Nat.add c s) fun c' => top j m c')

/-- Exclude all statements that the statements in `n` exclude. -/
def close (conf : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, F => F
  | m + 1, n, F => cond (Nat.beq n 0) F (force (top 9 n 0) fun k => force (Nat.xor n (Nat.pow 2 k)) fun n' =>
      cond (Nat.ble n' n) (force (Nat.lor F (conf k)) fun F' => close conf m n' F') F)

/-- Changing a zero bit to one increases a number. -/
lemma testBit_of_xor_le {n k : ℕ} (h : n ^^^ 2 ^ k ≤ n) : n.testBit k = true := by
  by_contra h1
  have h1' : n.testBit k = false := Bool.eq_false_iff.mpr h1
  refine absurd h (not_le.mpr (Nat.lt_of_testBit k h1' ?_ fun j hj => ?_))
  · rw [Nat.testBit_xor, h1', Nat.testBit_two_pow_self]
    rfl
  · rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.xor_false]

lemma close_sound (hconf : ∀ k j, (conf k).testBit j = true → h k → ¬ h j) : ∀ (m n F : ℕ),
    (∀ k, n.testBit k = true → h k) → (∀ k, F.testBit k = true → ¬ h k) →
    ∀ k, (close conf m n F).testBit k = true → ¬ h k
  | 0, _, _, _, hF => hF
  | m + 1, n, F, hn, hF => by
    unfold close
    cases e : Nat.beq n 0
    · rw [cond_false, force_eq, force_eq, force_eq]
      cases e1 : Nat.ble (Nat.xor n (Nat.pow 2 (top 9 n 0))) n
      · exact hF
      · rw [cond_true]
        have h1 : n.testBit (top 9 n 0) = true := testBit_of_xor_le (Nat.le_of_ble_eq_true e1)
        refine close_sound hconf m _ _ (fun k hk => ?_) fun k hk => ?_
        · change (n ^^^ 2 ^ top 9 n 0).testBit k = true at hk
          rw [Nat.testBit_xor, Nat.testBit_two_pow] at hk
          by_cases h2 : top 9 n 0 = k
          · rw [← h2, h1] at hk
            simp at hk
          · rw [decide_eq_false h2, Bool.xor_false] at hk
            exact hn k hk
        · change (F ||| conf (top 9 n 0)).testBit k = true at hk
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact hF k hk
          · exact hconf _ k hk (hn _ h1)
    · rw [cond_true]
      exact hF

/-- `Store.get`, written with the recursor, which the kernel evaluates in fewer steps. -/
noncomputable def getR {α : Type} (S : Store) : ℕ → (ℕ → ℕ → α) → α :=
  Store.rec (motive := fun _ => ℕ → (ℕ → ℕ → α) → α) (fun _ f => f 1 1) (fun p n _ _ gl gr k f =>
    Nat.rec (motive := fun _ => α) (f p n) (fun _ _ => Bool.rec (motive := fun _ => α) (gr (Nat.pred (Nat.shiftRight k 1)) f)
      (gl (Nat.shiftRight k 1) f) (Nat.beq (Nat.land k 1) 1)) k) S

lemma getR_eq {α : Type} (f : ℕ → ℕ → α) : ∀ (S : Store) (k : ℕ), getR S k f = S.get k f
  | .nil, _ => rfl
  | .node p n l r, 0 => rfl
  | .node p n l r, k + 1 => by
    unfold Store.get
    rw [show Nat.beq (k + 1) 0 = false from rfl, cond_false, ← getR_eq f l, ← getR_eq f r]
    change Bool.rec (motive := fun _ => α) _ _ (Nat.beq (Nat.land (k + 1) 1) 1) = _
    cases Nat.beq (Nat.land (k + 1) 1) 1 <;> rfl

/-- One step of the unit propagation with the clause `(p, n)`.  The statements in `T` hold and those in `F` do not. -/
def stepC (conf : ℕ → ℕ) (T F : ℕ) (go : ℕ → ℕ → Bool) (p n : ℕ) : Bool :=
  force (minus p F) fun p' => force (minus n T) fun n' =>
    cond (Nat.beq p' 0)
      (cond (Nat.beq n' 0) true (cond (single n') (force (Nat.lor F n') fun F' => go T F') false))
      (cond (Nat.beq n' 0)
        (force (top 9 p' 0) fun k => cond (Nat.beq p' (Nat.pow 2 k))
          (force (Nat.lor T p') fun T' => force (Nat.lor F (conf k)) fun F' => go T' F') false) false)

/-- Unit propagation.  The statements in `T` hold and those in `F` do not.  A statement that is found to hold excludes
others at once.  The clauses are the digits of `u` in base `2 ^ 14`. -/
noncomputable def runC (conf : ℕ → ℕ) (S : Store) (m : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false) (fun _ go T F u =>
    getR S (Nat.land u 16383) (stepC conf T F fun T' F' => force (Nat.shiftRight u 14) fun u' => go T' F' u')) m

lemma runC_succ (conf : ℕ → ℕ) (S : Store) (m T F u : ℕ) : runC conf S (m + 1) T F u =
    S.get (Nat.land u 16383) (stepC conf T F fun T' F' => force (Nat.shiftRight u 14) fun u' => runC conf S m T' F' u') :=
  getR_eq _ _ _

lemma runC_sound (hconf : ∀ k j, (conf k).testBit j = true → h k → ¬ h j) {S : Store} (hS : S.Good h) : ∀ (m T F u : ℕ),
    (∀ k, T.testBit k = true → h k) → (∀ k, F.testBit k = true → ¬ h k) → runC conf S m T F u = true → False
  | 0, _, _, _, _, _, h0 => absurd h0 (by change ¬ false = true; simp)
  | m + 1, T, F, u, hT, hF, h0 => by
    rw [runC_succ] at h0
    obtain ⟨p, n, hpn, h1⟩ := Store.get_good (h := h)
      (stepC conf T F fun T' F' => force (Nat.shiftRight u 14) fun u' => runC conf S m T' F' u') S (Nat.land u 16383) hS
    rw [h1] at h0
    unfold stepC at h0
    simp only [force_eq] at h0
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
        cases e3 : Nat.beq (minus p F) (Nat.pow 2 (top 9 (minus p F) 0))
        · rw [e3, cond_false] at h0
          exact absurd h0 (by simp)
        · rw [e3, cond_true] at h0
          have e4 : minus p F = 2 ^ top 9 (minus p F) 0 := Nat.eq_of_beq_eq_true e3
          have h2 : ∀ k, (minus p F).testBit k = true → k = top 9 (minus p F) 0 := fun k hk => by
            rw [e4, Nat.testBit_two_pow, decide_eq_true_eq] at hk
            exact hk.symm
          have h3 : h (top 9 (minus p F) 0) := by
            rcases hsat with ⟨k', hk', h5⟩ | ⟨k', hk', -⟩
            · rwa [← h2 k' hk']
            · exact (zero _ e2 k' hk').elim
          refine runC_sound hconf hS m _ _ _ (fun k hk => ?_) (fun k hk => ?_) h0
          · change (T ||| minus p F).testBit k = true at hk
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hT k hk
            · rwa [h2 k hk]
          · change (F ||| conf _).testBit k = true at hk
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hF k hk
            · exact hconf _ k hk h3
    · rw [e1, cond_true] at h0
      rcases hsat with ⟨k', hk', -⟩ | ⟨k', hk', h2⟩
      · exact zero _ e1 k' hk'
      · cases e2 : Nat.beq (minus n T) 0
        · rw [e2, cond_false] at h0
          cases e3 : single (minus n T)
          · rw [e3, cond_false] at h0
            exact absurd h0 (by simp)
          · rw [e3, cond_true] at h0
            refine runC_sound hconf hS m T _ _ hT (fun k hk => ?_) h0
            change (F ||| minus n T).testBit k = true at hk
            rw [Nat.testBit_or, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · exact hF k hk
            · rwa [single_unique e3 hk hk']
        · exact zero _ e2 k' hk'

/-- A list of steps `(p, n, u)`.  Every clause `(p, n)` has to follow by unit propagation with the clauses `u`, and the
last one is empty.  `k` is the next free index. -/
noncomputable def refuteC (conf : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → Store → ℕ → Bool
  | [], _, _ => false
  | (p, n, u) :: l, S, k => cond (force (close conf 100 n p) fun F => runC conf S 1000 n F u)
      (cond (Nat.beq (Nat.lor p n) 0) true
        (S.put p n k fun S' => force (Nat.succ k) fun k' => refuteC conf l S' k')) false

theorem refuteC_sound (hconf : ∀ k j, (conf k).testBit j = true → h k → ¬ h j) : ∀ (l : List (ℕ × ℕ × ℕ)) (S : Store) (k : ℕ),
    S.Good h → refuteC conf l S k = true → False
  | [], _, _, _, h0 => by simp [refuteC] at h0
  | (p, n, u) :: l, S, k, hS, h0 => by
    unfold refuteC at h0
    rw [force_eq] at h0
    cases e1 : runC conf S 1000 n (close conf 100 n p) u
    · rw [e1, cond_false] at h0
      exact absurd h0 (by simp)
    · rw [e1, cond_true] at h0
      have hpn : Sat h p n := by
        by_contra hc
        unfold Sat at hc
        push Not at hc
        exact runC_sound hconf hS 1000 n _ u hc.2 (close_sound hconf 100 n p hc.2 hc.1) e1
      cases e2 : Nat.beq (Nat.lor p n) 0
      · rw [e2, cond_false] at h0
        obtain ⟨S', h1, h2⟩ := Store.put_good hpn S k
          (fun S' => force (Nat.succ k) fun k' => refuteC conf l S' k') hS
        rw [h2, force_eq] at h0
        exact refuteC_sound hconf l S' _ h1 h0
      · have h3 : p ||| n = 0 := Nat.eq_of_beq_eq_true e2
        have h4 : p = 0 ∧ n = 0 := Nat.or_eq_zero_iff.mp h3
        rcases hpn with ⟨k', hk', -⟩ | ⟨k', hk', -⟩
        · rw [h4.1, Nat.zero_testBit] at hk'
          exact absurd hk' (by simp)
        · rw [h4.2, Nat.zero_testBit] at hk'
          exact absurd hk' (by simp)

end Proof

/-! ### Strips -/

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A strip**: the data qubits `dq i` with `i < n` and the checks `cq a` with `a < q`, which are all checks that act on
one of them.  The mask `wide a` has bit `i < n` if the check acts on `dq i`, and bit `n` if it acts on a data qubit
outside the strip. -/
structure Strip (C : PauliList D) (n q : ℕ) (wide : List ℕ) (dq : ℕ → D) (cq : ℕ → Fin C.r) : Prop where
  size : wide.length = q
  small : ∀ a < q, wide.getD a 0 < 2 ^ (n + 1)
  data_inj : ∀ i < n, ∀ i' < n, dq i = dq i' → i = i'
  check_inj : ∀ a < q, ∀ a' < q, cq a = cq a' → a = a'
  inside : ∀ a < q, ∀ i < n, (tanner C).Adj (Sum.inr (cq a)) (Sum.inl (dq i)) → (wide.getD a 0).testBit i = true
  outside : ∀ a < q, ∀ d, (tanner C).Adj (Sum.inr (cq a)) (Sum.inl d) → (∀ i < n, d ≠ dq i) →
    (wide.getD a 0).testBit n = true
  listed : ∀ i < n, ∀ j, (tanner C).Adj (Sum.inr j) (Sum.inl (dq i)) → ∃ a < q, j = cq a

/-- The partner `x` is the data qubit with number `v`, where `v = n` stands for all data qubits outside the strip. -/
def Meets (n : ℕ) (dq : ℕ → D) (x : Option D) (v : ℕ) : Prop := ∃ d, x = some d ∧ if v < n then d = dq v else ∀ i < n, d ≠ dq i

/-- The statement with number `k`: in the layer `k / (n+1) / q` the check `k / (n+1) % q` interacts with the data qubit
`k % (n+1)`. -/
def stm {r : ℕ} (n q : ℕ) (dq : ℕ → D) (cq : ℕ → Fin r) (p : ℕ → Fin r → Option D) (k : ℕ) : Prop :=
  Meets n dq (p (k / (n + 1) / q) (cq (k / (n + 1) % q))) (k % (n + 1))

lemma stm_index {r n q : ℕ} (dq : ℕ → D) (cq : ℕ → Fin r) (p : ℕ → Fin r → Option D) (l : ℕ) {a v : ℕ} (ha : a < q) (hv : v ≤ n) :
    stm n q dq cq p ((l * q + a) * (n + 1) + v) ↔ Meets n dq (p l (cq a)) v := by
  unfold stm
  have h1 : ((l * q + a) * (n + 1) + v) / (n + 1) = l * q + a := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have h2 : ((l * q + a) * (n + 1) + v) % (n + 1) = v := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h3 : (l * q + a) / q = l := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero]
  have h4 : (l * q + a) % q = a := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  rw [h1, h2, h3, h4]

/-- The statements that the statement `k` excludes: other partners of the same check, and the same data qubit of the
strip for other checks of the layer.  `slot` has the bits below `n + 1` and `col` has the bits `a (n + 1)` with
`a < q`. -/
def clash (n q slot col k : ℕ) : ℕ :=
  force (Nat.div k (Nat.succ n)) fun s => force (Nat.mod k (Nat.succ n)) fun v =>
    Nat.xor (Nat.lor (Nat.shiftLeft slot (Nat.mul s (Nat.succ n)))
      (cond (Nat.ble (Nat.succ v) n) (Nat.shiftLeft col (Nat.add (Nat.mul (Nat.mul (Nat.div s q) q) (Nat.succ n)) v)) 0)) (Nat.pow 2 k)

lemma testBit_mul_sum {m : ℕ} (hm : 0 < m) (q j : ℕ) :
    (ones m q).testBit j = true → ∃ a < q, j = a * m := by
  intro h1
  have h2 : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
  rw [h2, testBit_ones hm q _ _ (Nat.mod_lt _ hm), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact ⟨j / m, h1.1, by rw [mul_comm]; omega⟩

/-- **Exclusive statements.** -/
lemma clash_sound {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r} (hS : Strip C n q wide dq cq)
    (hq : 0 < q) {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) (k j : ℕ)
    (h : (clash n q (2 ^ (n + 1) - 1) (ones (n + 1) q) k).testBit j = true) (hk : stm n q dq cq p k) : ¬ stm n q dq cq p j := by
  have key : ∀ x : ℕ, ∃ l a v, a < q ∧ v ≤ n ∧ x = (l * q + a) * (n + 1) + v ∧ x / (n + 1) = l * q + a ∧ x % (n + 1) = v ∧
      x / (n + 1) / q = l := fun x =>
    ⟨x / (n + 1) / q, x / (n + 1) % q, x % (n + 1), Nat.mod_lt _ hq, Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos n)), by
      rw [mul_comm (x / (n + 1) / q), Nat.div_add_mod, mul_comm, Nat.div_add_mod], by
      rw [mul_comm (x / (n + 1) / q), Nat.div_add_mod], rfl, rfl⟩
  obtain ⟨l, a, v, ha, hv, ek, e1, e2, e3⟩ := key k
  obtain ⟨l', a', v', ha', hv', ej, e1', e2', e3'⟩ := key j
  intro hj
  rw [ek, stm_index dq cq p l ha hv] at hk
  rw [ej, stm_index dq cq p l' ha' hv'] at hj
  unfold clash at h
  rw [force_eq, force_eq] at h
  change ((((2 ^ (n + 1) - 1) <<< (k / (n + 1) * (n + 1))) ||| (cond (Nat.ble (k % (n + 1) + 1) n)
    (ones (n + 1) q <<< (k / (n + 1) / q * q * (n + 1) + k % (n + 1))) 0)) ^^^ 2 ^ k).testBit j = true at h
  rw [e3, e1, e2, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow] at h
  have hcase : (((2 ^ (n + 1) - 1) <<< ((l * q + a) * (n + 1))).testBit j = true ∨
      (cond (Nat.ble (v + 1) n) (ones (n + 1) q <<< (l * q * (n + 1) + v)) 0).testBit j = true) ∧ k ≠ j := by
    by_cases h1 : k = j
    · subst h1
      rw [decide_eq_true rfl, Bool.xor_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      have h2 := h.1
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true (show k ≥ (l * q + a) * (n + 1) by omega),
        decide_eq_true (show k - (l * q + a) * (n + 1) < n + 1 by omega)] at h2
      exact absurd h2 (by simp)
    · rw [decide_eq_false h1, Bool.xor_false, Bool.or_eq_true] at h
      exact ⟨h, h1⟩
  obtain ⟨hcase, hne⟩ := hcase
  obtain ⟨d, hd, hd'⟩ := hk
  obtain ⟨d', he, he'⟩ := hj
  rcases hcase with h1 | h1
  · -- the same check in the same layer
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    have h2 : l * q + a = l' * q + a' := by
      have h3 : j / (n + 1) = l * q + a := by
        have h4 : j = (n + 1) * (l * q + a) + (j - (l * q + a) * (n + 1)) := by
          rw [mul_comm]
          omega
        rw [h4, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1.2, add_zero]
      omega
    have h3 : l = l' := by rw [← e3, ← e3', e1, e1', h2]
    have h4 : a = a' := by
      subst h3
      omega
    have h5 : v ≠ v' := by
      rintro rfl
      exact hne (by rw [ek, ej, h2])
    subst h3 h4
    rw [hd] at he
    have h6 := Option.some_injective _ he
    subst h6
    by_cases c1 : v < n <;> by_cases c2 : v' < n
    · rw [if_pos c1] at hd'
      rw [if_pos c2] at he'
      exact h5 (hS.data_inj v c1 v' c2 (hd'.symm.trans he'))
    · rw [if_pos c1] at hd'
      rw [if_neg c2] at he'
      exact he' v c1 hd'
    · rw [if_neg c1] at hd'
      rw [if_pos c2] at he'
      exact hd' v' c2 he'
    · omega
  · -- the same data qubit in the same layer
    cases c0 : Nat.ble (v + 1) n
    · rw [c0, cond_false, Nat.zero_testBit] at h1
      exact absurd h1 (by simp)
    · rw [c0, cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      have c1 : v < n := Nat.le_of_ble_eq_true c0
      obtain ⟨b, hb, h2⟩ := testBit_mul_sum (show 0 < n + 1 by omega) q _ h1.2
      have h3 : j = (n + 1) * (l * q + b) + v := by
        have h4 : (n + 1) * (l * q + b) = l * q * (n + 1) + b * (n + 1) := by ring
        rw [h4]
        omega
      have h4 : l * q + b = l' * q + a' := by
        rw [← e1', h3, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have h5 : v = v' := by
        rw [← e2', h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h6 : l = l' := by
        rw [← e3', e1', ← h4, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
      subst h5 h6
      have h7 : b = a' := by omega
      subst h7
      rw [if_pos c1] at hd' he'
      subst hd'
      subst he'
      have h8 := hS.check_inj a ha b ha' ((hp l).inj _ _ _ hd he)
      exact hne (by rw [ek, ej, h8])

/-! ### Pairs between two sides -/

/-- The pairs of a check and a data qubit that a placement separates in one layer, added to `c`.  `ws` are the masks of
the remaining checks.  The lowest bits of `M` and `G` say whether the middle tensor of the next check is on the first
side, and whether its pairs are left out.  `X` is the set of the data qubits with this tensor on the first side, `full`
has the bits up to `n`, and `s` is the number of the first statement about the next check. -/
def cross (n full X : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, c => c
  | w :: ws, M, G, s, c =>
    force (cond (Nat.beq (Nat.land G 1) 1) c (Nat.lor c (Nat.shiftLeft
      (Nat.land w (cond (Nat.beq (Nat.land M 1) 1) (Nat.xor X full) X)) s))) fun c' =>
    force (Nat.shiftRight M 1) fun M' => force (Nat.shiftRight G 1) fun G' => force (Nat.add s (Nat.succ n)) fun s' =>
      cross n full X ws M' G' s' c'

lemma low_bit (M : ℕ) : Nat.beq (Nat.land M 1) 1 = M.testBit 0 := by
  have h := tb_eq M 0
  unfold tb at h
  rwa [show Nat.shiftRight M 0 = M from rfl] at h

lemma cross_mono (n full X : ℕ) : ∀ (ws : List ℕ) (M G s c k : ℕ), c.testBit k = true →
    (cross n full X ws M G s c).testBit k = true
  | [], _, _, _, _, _, h => h
  | w :: ws, M, G, s, c, k, h => by
    unfold cross
    rw [force_eq, force_eq, force_eq, force_eq]
    refine cross_mono n full X ws _ _ _ _ k ?_
    cases Nat.beq (Nat.land G 1) 1
    · rw [cond_false]
      change (c ||| _).testBit k = true
      rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

/-- Every separated pair is in the mask. -/
lemma testBit_cross {n X : ℕ} (hX : X < 2 ^ n) : ∀ (ws : List ℕ) (M G s c a v : ℕ), a < ws.length → v ≤ n →
    G.testBit a = false → (ws.getD a 0).testBit v = true → M.testBit a ≠ X.testBit v →
    (cross n (2 ^ (n + 1) - 1) X ws M G s c).testBit (s + a * (n + 1) + v) = true
  | [], _, _, _, _, _, _, ha, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | w :: ws, M, G, s, c, a, v, ha, hv, hG, hw, hM => by
    unfold cross
    rw [force_eq, force_eq, force_eq, force_eq]
    have hsh : ∀ x i : ℕ, (Nat.shiftRight x 1).testBit i = x.testBit (i + 1) := fun x i => by
      change (x >>> 1).testBit i = _
      rw [Nat.testBit_shiftRight, add_comm]
    cases a with
    | zero =>
      refine cross_mono n _ X ws _ _ _ _ _ ?_
      rw [low_bit, low_bit, hG, cond_false]
      change (c ||| ((w &&& cond (M.testBit 0) (X ^^^ (2 ^ (n + 1) - 1)) X) <<< s)).testBit _ = true
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, decide_eq_true (show s + 0 * (n + 1) + v ≥ s by omega),
        show s + 0 * (n + 1) + v - s = v by omega]
      rw [List.getD_cons_zero] at hw
      rw [hw, Bool.true_and, Bool.true_and]
      cases hm : M.testBit 0
      · rw [hm] at hM
        rw [cond_false]
        cases hx : X.testBit v
        · exact absurd hx.symm hM
        · exact Bool.or_true _
      · rw [hm] at hM
        rw [cond_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (show v < n + 1 by omega)]
        cases hx : X.testBit v
        · exact Bool.or_true _
        · exact absurd hx.symm hM
    | succ a =>
      have h1 := testBit_cross hX ws (Nat.shiftRight M 1) (Nat.shiftRight G 1) (Nat.add s (Nat.succ n))
        (cond (Nat.beq (Nat.land G 1) 1) c (Nat.lor c (Nat.shiftLeft
          (Nat.land w (cond (Nat.beq (Nat.land M 1) 1) (Nat.xor X (2 ^ (n + 1) - 1)) X)) s))) a v
        (by rw [List.length_cons] at ha; omega) hv (by rw [hsh]; exact hG) (by rwa [List.getD_cons_succ] at hw)
        (by rw [hsh]; exact hM)
      have h2 : Nat.add s (Nat.succ n) + a * (n + 1) + v = s + (a + 1) * (n + 1) + v := by
        change s + (n + 1) + a * (n + 1) + v = _
        ring
      rwa [h2] at h1

/-! ### Placements on a strip -/

section Placement

variable {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

lemma mem_data (hS : Strip C n q wide dq cq) {X i : ℕ} (hi : i < n) : dq i ∈ dSet n dq X ↔ X.testBit i = true := by
  rw [mem_dSet]
  constructor
  · rintro ⟨i', h1, h2, h3⟩
    rwa [hS.data_inj i hi i' h1 h3]
  · exact fun h => ⟨i, hi, h, rfl⟩

lemma mem_checks (hS : Strip C n q wide dq cq) {M a : ℕ} (ha : a < q) : cq a ∈ dSet q cq M ↔ M.testBit a = true := by
  rw [mem_dSet]
  constructor
  · rintro ⟨a', h1, h2, h3⟩
    rwa [hS.check_inj a ha a' h1 h3]
  · exact fun h => ⟨a, ha, h, rfl⟩

lemma card_data (hS : Strip C n q wide dq cq) (X : ℕ) : (dSet n dq X).card = pc n X 0 := by
  rw [pc_eq, zero_add]
  unfold dSet
  refine Finset.card_image_of_injOn fun i hi i' hi' h => ?_
  exact hS.data_inj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) i' (Finset.mem_range.mp (Finset.mem_filter.mp hi').1) h

lemma card_checks (hS : Strip C n q wide dq cq) (M : ℕ) : (dSet q cq M).card = pc q M 0 := by
  rw [pc_eq, zero_add]
  unfold dSet
  refine Finset.card_image_of_injOn fun i hi i' hi' h => ?_
  exact hS.check_inj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) i' (Finset.mem_range.mp (Finset.mem_filter.mp hi').1) h

lemma symmDiff_data (hS : Strip C n q wide dq cq) (X Y : ℕ) : dSet n dq X ∆ dSet n dq Y = dSet n dq (X ^^^ Y) := by
  ext d
  rw [Finset.mem_symmDiff]
  by_cases h : ∃ i < n, d = dq i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [mem_data hS hi, mem_data hS hi, mem_data hS hi, Nat.testBit_xor]
    cases X.testBit i <;> cases Y.testBit i <;> simp
  · have h1 : ∀ Z, d ∉ dSet n dq Z := fun Z h2 => by
      obtain ⟨i, hi, -, h3⟩ := (mem_dSet n dq).mp h2
      exact h ⟨i, hi, h3⟩
    simp [h1]

/-- The two ends of an interaction are on the same side if the pair is not separated. -/
lemma same_side (hS : Strip C n q wide dq cq) {p : Fin C.r → Option D} (hp : IsLayer C p) {X M G : ℕ}
    (h : ∀ a < q, ∀ v ≤ n, G.testBit a = false → (wide.getD a 0).testBit v = true → M.testBit a ≠ (decide (v < n) && X.testBit v) →
      ¬ Meets n dq (p (cq a)) v) {j : Fin C.r} {d : D} (hj : p j = some d) (hG : j ∉ dSet q cq G) :
    j ∈ dSet q cq M ↔ d ∈ dSet n dq X := by
  have hadj := hp.adj j d hj
  by_cases h1 : ∃ a < q, j = cq a
  · obtain ⟨a, ha, rfl⟩ := h1
    rw [mem_checks hS ha] at hG ⊢
    have hG' : G.testBit a = false := by simpa using hG
    by_cases h2 : ∃ i < n, d = dq i
    · obtain ⟨i, hi, rfl⟩ := h2
      rw [mem_data hS hi]
      have h3 : M.testBit a = (decide (i < n) && X.testBit i) := by
        by_contra hne
        exact h a ha i hi.le hG' (hS.inside a ha i hi hadj) hne ⟨_, hj, by rw [if_pos hi]⟩
      rw [h3, decide_eq_true hi, Bool.true_and]
    · push Not at h2
      have h3 : M.testBit a = (decide (n < n) && X.testBit n) := by
        by_contra hne
        exact h a ha n le_rfl hG' (hS.outside a ha d hadj h2) hne ⟨_, hj, by rw [if_neg (lt_irrefl n)]; exact h2⟩
      rw [h3, decide_eq_false (lt_irrefl n), Bool.false_and]
      refine ⟨fun h4 => absurd h4 (by simp), fun h4 => ?_⟩
      obtain ⟨i, hi, -, h5⟩ := (mem_dSet n dq).mp h4
      exact absurd h5 (h2 i hi)
  · have h2 : ∀ i < n, d ≠ dq i := by
      rintro i hi rfl
      exact h1 (hS.listed i hi j hadj)
    constructor <;> intro h3
    · obtain ⟨a, ha, -, h4⟩ := (mem_dSet q cq).mp h3
      exact absurd ⟨a, ha, h4⟩ h1
    · obtain ⟨i, hi, -, h4⟩ := (mem_dSet n dq).mp h3
      exact absurd h4 (h2 i hi)

lemma sum_far_le (hS : Strip C n q wide dq cq) {p : Fin C.r → Option D} (hp : IsLayer C p) {X M G : ℕ}
    (h : ∀ a < q, ∀ v ≤ n, G.testBit a = false → (wide.getD a 0).testBit v = true → M.testBit a ≠ (decide (v < n) && X.testBit v) →
      ¬ Meets n dq (p (cq a)) v) :
    ∑ j, far (side (dSet n dq X) (p j)) (decide (j ∈ dSet q cq M)) ≤ pc q G 0 := by
  rw [← card_checks hS G, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ dSet q cq G),
    Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ j ∈ dSet q cq G), add_zero]
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (le_of_eq (Finset.sum_congr (by ext j; simp) fun _ _ => rfl))
    cases side (dSet n dq X) (p j) with
    | none => exact Nat.zero_le _
    | some u =>
      unfold far
      dsimp only
      split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    cases h1 : p j with
    | none => rfl
    | some d =>
      have h2 := same_side hS hp h h1 hj.2
      change (if decide (d ∈ dSet n dq X) = decide (j ∈ dSet q cq M) then 0 else 1) = 0
      exact if_pos (decide_eq_decide.mpr h2.symm)

/-- **A placement on the strip.**  If the pairs that it separates do not interact, except for the pairs of the checks in
`G₀` in the first layer and of those in `G₂` in the last layer, the rule counts at most `|A △ E| + |E △ B| + |G₀| + |G₂|`
legs. -/
lemma count_le_cost (hS : Strip C n q wide dq cq) {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) {A B E M G₀ G₂ : ℕ}
    (h₀ : ∀ a < q, ∀ v ≤ n, G₀.testBit a = false → (wide.getD a 0).testBit v = true →
      M.testBit a ≠ (decide (v < n) && A.testBit v) → ¬ Meets n dq (p 0 (cq a)) v)
    (h₁ : ∀ a < q, ∀ v ≤ n, (0 : ℕ).testBit a = false → (wide.getD a 0).testBit v = true →
      M.testBit a ≠ (decide (v < n) && E.testBit v) → ¬ Meets n dq (p 1 (cq a)) v)
    (h₂ : ∀ a < q, ∀ v ≤ n, G₂.testBit a = false → (wide.getD a 0).testBit v = true →
      M.testBit a ≠ (decide (v < n) && B.testBit v) → ¬ Meets n dq (p 2 (cq a)) v) :
    count (p 0) (p 1) (p 2) (dSet n dq A) (dSet n dq B) ≤ pc n (A ^^^ E) 0 + pc n (E ^^^ B) 0 + (pc q G₀ 0 + pc q G₂ 0) := by
  refine (count_le_legs (p 0) (p 1) (p 2) (hp 1).inj _ _ (dSet n dq E) (dSet q cq M) fun j d hj => ?_).trans ?_
  · refine same_side hS (hp 1) h₁ hj fun h => ?_
    obtain ⟨a, -, h1, -⟩ := (mem_dSet q cq).mp h
    rw [Nat.zero_testBit] at h1
    exact absurd h1 (by simp)
  · unfold legs
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← card_symmDiff_eq, ← card_symmDiff_eq,
      symmDiff_comm (dSet n dq E) (dSet n dq A), symmDiff_data hS, symmDiff_data hS, card_data hS, card_data hS]
    exact Nat.add_le_add_left (Nat.add_le_add (sum_far_le hS (hp 0) h₀) (sum_far_le hS (hp 2) h₂)) _

end Placement

/-! ### Tests -/

/-- The legs in `A` and `B` as columns of the matrix of the stabilizers: the bits `i` and `i + n` stand for the input leg
and the output leg of data qubit `i`, and the next `2 n` bits for the same legs and the other type. -/
def legMask (n A B : ℕ) : ℕ := force (Nat.lor A (Nat.shiftLeft B n)) fun u => Nat.lor u (Nat.shiftLeft u (Nat.mul 2 n))

/-- `λ(A,B) + |A| + |B|` for packed rows `T` of the stabilizers. -/
def rankAt (n m T O A B : ℕ) : ℕ :=
  force (legMask n A B) fun U => force (Nat.land T (Nat.mul O U)) fun T' => prank (Nat.mul 4 n) O m T' 0

/-- One test with a placement.  The digits of `K` in base `1024` are `A`, `B`, `E`, `M`, `G₀` and `G₂`.  If the number of
legs of the placement is less than `λ(A,B)`, the function continues with the clause that one of the separated pairs
interacts. -/
def testN {α : Type} (n q full : ℕ) (wide : List ℕ) (m T O : ℕ) (ok : ℕ → ℕ → Bool) (K : ℕ) (f : ℕ → α) (z : α) : α :=
  force (Nat.land K 1023) fun A => force (Nat.land (Nat.shiftRight K 10) 1023) fun B =>
  force (Nat.land (Nat.shiftRight K 20) 1023) fun E => force (Nat.land (Nat.shiftRight K 30) 1023) fun M =>
  force (Nat.land (Nat.shiftRight K 40) 1023) fun G₀ => force (Nat.shiftRight K 50) fun G₂ =>
  cond (ok A B) (cond (Nat.ble (Nat.succ (Nat.lor A (Nat.lor B E))) (Nat.pow 2 n))
    (force (pc n (Nat.xor A E) (pc n (Nat.xor E B) (pc q G₀ (pc q G₂ (pc n A (pc n B 0)))))) fun c =>
      cond (Nat.ble (Nat.succ c) (rankAt n m T O A B))
        (force (Nat.mul q (Nat.succ n)) fun L =>
          force (cross n full A wide M G₀ 0 0) fun c₀ => force (cross n full E wide M 0 L c₀) fun c₁ =>
            force (cross n full B wide M G₂ (Nat.mul 2 L) c₁) f) z) z) z

lemma pc_add (n x c : ℕ) : pc n x c = pc n x 0 + c := by
  rw [pc_eq, pc_eq, zero_add, add_comm]

/-- **A successful test gives a clause** that holds for every schedule whose number of legs is at least `λ(A,B)` for
all pairs in the list of tests. -/
lemma test_sound {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r} (hS : Strip C n q wide dq cq)
    {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) {m T O : ℕ}
    (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) = rankAt n m T O A B)
    {ok : ℕ → ℕ → Bool} (hok : ∀ A < 2 ^ n, ∀ B < 2 ^ n, ok A B = true →
      demand C.space (dSet n dq A) (dSet n dq B) ≤ count (p 0) (p 1) (p 2) (dSet n dq A) (dSet n dq B))
    (K : ℕ) (g : ℕ → Bool) (e : testN n q (2 ^ (n + 1) - 1) wide m T O ok K g false = true) :
    ∃ x, Sat (stm n q dq cq p) x 0 ∧ g x = true := by
  unfold testN at e
  simp only [force_eq] at e
  set A := Nat.land K 1023
  set B := Nat.land (Nat.shiftRight K 10) 1023
  set E := Nat.land (Nat.shiftRight K 20) 1023
  set M := Nat.land (Nat.shiftRight K 30) 1023
  set G₀ := Nat.land (Nat.shiftRight K 40) 1023
  set G₂ := Nat.shiftRight K 50
  rw [cond_and, cond_and, cond_and] at e
  obtain ⟨t₁, t₂, t₃, e⟩ := e
  refine ⟨_, ?_, e⟩
  by_contra hc
  unfold Sat at hc
  push Not at hc
  have hno := hc.1
  have hlt : A < 2 ^ n ∧ B < 2 ^ n ∧ E < 2 ^ n := by
    have h1 : A ||| (B ||| E) < 2 ^ n := Nat.le_of_ble_eq_true t₂
    exact ⟨lt_of_le_of_lt Nat.left_le_or h1, lt_of_le_of_lt (Nat.left_le_or.trans Nat.right_le_or) h1,
      lt_of_le_of_lt (Nat.right_le_or.trans Nat.right_le_or) h1⟩
  obtain ⟨hA, hB, hE⟩ := hlt
  have hdec : ∀ X < 2 ^ n, ∀ v, (decide (v < n) && X.testBit v) = X.testBit v := by
    intro X hX v
    by_cases hv : v < n
    · rw [decide_eq_true hv, Bool.true_and]
    · rw [decide_eq_false hv, Bool.false_and, Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hidx : ∀ l a v : ℕ, l * (q * (n + 1)) + a * (n + 1) + v = (l * q + a) * (n + 1) + v := fun l a v => by ring
  have hcount := count_le_cost hS hp (A := A) (B := B) (E := E) (M := M) (G₀ := G₀) (G₂ := G₂)
    (fun a ha v hv hG hw hM hmeet => by
      rw [hdec A hA] at hM
      have h1 := testBit_cross hA wide M G₀ 0 0 a v (hS.size ▸ ha) hv hG hw hM
      have h2 := cross_mono n (2 ^ (n + 1) - 1) B wide M G₂ (Nat.mul 2 (Nat.mul q (Nat.succ n))) _ _
        (cross_mono n (2 ^ (n + 1) - 1) E wide M 0 (Nat.mul q (Nat.succ n)) _ _ h1)
      refine hno _ h2 ?_
      have h3 := (stm_index dq cq p 0 ha hv).mpr hmeet
      rwa [← hidx, zero_mul] at h3)
    (fun a ha v hv hG hw hM hmeet => by
      rw [hdec E hE] at hM
      have h1 := testBit_cross hE wide M 0 (Nat.mul q (Nat.succ n)) (cross n (2 ^ (n + 1) - 1) A wide M G₀ 0 0) a v
        (hS.size ▸ ha) hv hG hw hM
      have h2 := cross_mono n (2 ^ (n + 1) - 1) B wide M G₂ (Nat.mul 2 (Nat.mul q (Nat.succ n))) _ _ h1
      refine hno _ h2 ?_
      have h3 := (stm_index dq cq p 1 ha hv).mpr hmeet
      rwa [← hidx, one_mul] at h3)
    (fun a ha v hv hG hw hM hmeet => by
      rw [hdec B hB] at hM
      have h1 := testBit_cross hB wide M G₂ (Nat.mul 2 (Nat.mul q (Nat.succ n)))
        (cross n (2 ^ (n + 1) - 1) E wide M 0 (Nat.mul q (Nat.succ n)) (cross n (2 ^ (n + 1) - 1) A wide M G₀ 0 0)) a v
        (hS.size ▸ ha) hv hG hw hM
      refine hno _ h1 ?_
      have h3 := (stm_index dq cq p 2 ha hv).mpr hmeet
      rwa [← hidx] at h3)
  have h1 := hok A hA B hB t₁
  have h2 := hrank A hA B hB
  have h3 : pc n (Nat.xor A E) (pc n (Nat.xor E B) (pc q G₀ (pc q G₂ (pc n A (pc n B 0))))) < rankAt n m T O A B :=
    Nat.le_of_ble_eq_true t₃
  rw [pc_add n (Nat.xor A E), pc_add n (Nat.xor E B), pc_add q G₀, pc_add q G₂, pc_add n A] at h3
  change pc n (A ^^^ E) 0 + (pc n (E ^^^ B) 0 + _) < _ at h3
  omega

/-! ### The evaluation -/

/-- Add the clauses of the tests. -/
def addTests (n q full : ℕ) (wide : List ℕ) (m T O : ℕ) (ok : ℕ → ℕ → Bool) (f : Store → ℕ → Bool) : List ℕ → Store → ℕ → Bool
  | [], S, k => f S k
  | K :: L, S, k => testN n q full wide m T O ok K (fun p => S.put p 0 k fun S' => force (Nat.succ k) fun k' =>
      addTests n q full wide m T O ok f L S' k') false

/-- **The evaluation for a strip**: the clauses of the listed tests are collected and refuted. -/
noncomputable def noSchedule (n q : ℕ) (wide : List ℕ) (m T : ℕ) (ok : ℕ → ℕ → Bool) (tests : List ℕ) (steps : List (ℕ × ℕ × ℕ)) : Bool :=
  force (Nat.pred (Nat.pow 2 (Nat.succ n))) fun full => force (ones (Nat.mul 4 n) m) fun O => force (ones (Nat.succ n) q) fun col =>
    addTests n q full wide m T O ok (fun S k => refuteC (clash n q full col) steps S k) tests .nil 0

lemma addTests_sound {h : ℕ → Prop} {n q full : ℕ} {wide : List ℕ} {m T O : ℕ} {ok : ℕ → ℕ → Bool}
    (h0 : ∀ K (g : ℕ → Bool), testN n q full wide m T O ok K g false = true → ∃ x, Sat h x 0 ∧ g x = true)
    {f : Store → ℕ → Bool} (hf : ∀ S k, S.Good h → f S k = true → False) :
    ∀ (L : List ℕ) (S : Store) (k : ℕ), S.Good h → addTests n q full wide m T O ok f L S k = true → False
  | [], S, k, hS, e => hf S k hS e
  | K :: L, S, k, hS, e => by
    unfold addTests at e
    obtain ⟨p, h1, h2⟩ := h0 K _ e
    obtain ⟨S', h3, h4⟩ := Store.put_good h1 S k
      (fun S' => force (Nat.succ k) fun k' => addTests n q full wide m T O ok f L S' k') hS
    have e2 := h4.symm.trans h2
    rw [force_eq] at e2
    exact addTests_sound h0 hf L S' _ h3 e2

/-- **No schedule passes the tests** if the evaluation succeeds: for every three layers there is a listed pair `(A,B)`
of subsets of the strip for which the rule counts fewer legs than `λ(A,B)`. -/
theorem noSchedule_sound {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}
    (hS : Strip C n q wide dq cq) (hq : 0 < q) {m T : ℕ}
    (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) =
      rankAt n m T (ones (4 * n) m) A B)
    {ok : ℕ → ℕ → Bool} {tests : List ℕ} {steps : List (ℕ × ℕ × ℕ)} (e : noSchedule n q wide m T ok tests steps = true)
    {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) :
    ∃ A < 2 ^ n, ∃ B < 2 ^ n, ok A B = true ∧
      count (p 0) (p 1) (p 2) (dSet n dq A) (dSet n dq B) < demand C.space (dSet n dq A) (dSet n dq B) := by
  by_contra hc
  push Not at hc
  unfold noSchedule at e
  simp only [force_eq] at e
  exact addTests_sound (h := stm n q dq cq p) (test_sound hS hp hrank hc)
    (fun S k hS' => refuteC_sound (clash_sound hS hq hp) steps S k hS') tests .nil 0 trivial e

end C3.Legs
