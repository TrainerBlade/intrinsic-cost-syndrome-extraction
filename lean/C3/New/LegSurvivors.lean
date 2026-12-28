import C3.New.LegStrip

/-!
# Schedules that pass a list of tests

The control calculation of Appendix F needs all schedules that pass the tests with `A = B`.  This file extends the
evaluation of `C3.New.LegSearch`: with a list of schedules, each given by its partners in the three layers, the
evaluation shows that every schedule that passes the tests is contained in one of them.

* `digit P s`: the partner with number `s` in the number `P`.
* `fewSchedules_sound`: every three layers that pass the tests are contained in a listed schedule.
* `read`: the layer with given partners, on a strip that is the whole code.
* `countN`: the rule for the number of legs, evaluated from the partners, and `count_read`.
* `matchings`: the enumeration of the maximal matchings by the program of the paper, and `mem_matchings`.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Partners as digits -/

/-- The digit `s` of `P` in base sixteen: the number of a data qubit, or `n + 1` for an idle check qubit. -/
def digit (P s : ℕ) : ℕ := Nat.land (Nat.shiftRight P (Nat.mul 4 s)) 15

lemma testBit_digit (P s i : ℕ) (hi : i < 4) : (digit P s).testBit i = P.testBit (4 * s + i) := by
  change (P >>> (4 * s) &&& 15).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true]

/-- A number is determined by its digits. -/
lemma digit_ext {P Q k : ℕ} (hP : P < 2 ^ (4 * k)) (hQ : Q < 2 ^ (4 * k)) (h : ∀ s < k, digit P s = digit Q s) : P = Q := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 4 * k
  · have h1 := h (i / 4) (by omega)
    have h2 := testBit_digit P (i / 4) (i % 4) (by omega)
    rw [h1, testBit_digit Q (i / 4) (i % 4) (by omega), Nat.div_add_mod] at h2
    exact h2.symm
  · rw [testBit_high hP (by omega), testBit_high hQ (by omega)]

/-! ### Clauses of listed schedules -/

/-- The partners of the three layers are among the digits of `P`. -/
def Within {r : ℕ} (n q : ℕ) (dq : ℕ → D) (cq : ℕ → Fin r) (P : ℕ) (p : ℕ → Fin r → Option D) : Prop :=
  ∀ l < 3, ∀ a < q, ∀ v ≤ n, Meets n dq (p l (cq a)) v → digit P (l * q + a) = v

/-- The clause that some pair is not in the schedule `P`. -/
def blockN (n q : ℕ) (wide : List ℕ) (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => force (blockN n q wide P s) fun c => force (minus (wide.getD (Nat.mod s q) 0) (Nat.pow 2 (digit P s))) fun w =>
      Nat.lor c (Nat.shiftLeft w (Nat.mul s (Nat.succ n)))

lemma testBit_blockN {n q : ℕ} {wide : List ℕ} {P : ℕ} : ∀ (S s v : ℕ), s < S → (wide.getD (s % q) 0).testBit v = true →
    digit P s ≠ v → (blockN n q wide P S).testBit (s * (n + 1) + v) = true
  | 0, s, v, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | S + 1, s, v, hs, hw, hd => by
    unfold blockN
    rw [force_eq, force_eq]
    change (blockN n q wide P S ||| (minus (wide.getD (S % q) 0) (2 ^ digit P S)) <<< (S * (n + 1))).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases h : s = S
    · subst h
      right
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left, testBit_minus, hw, Nat.testBit_two_pow,
        decide_eq_false hd]
      rfl
    · exact Or.inl (testBit_blockN S s v (by omega) hw hd)

section Blocks

variable {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

lemma block_sound (hS : Strip C n q wide dq cq) {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l)) {P : ℕ}
    (h : ¬ Within n q dq cq P p) : Sat (stm n q dq cq p) (blockN n q wide P (3 * q)) 0 := by
  unfold Within at h
  push Not at h
  obtain ⟨l, hl, a, ha, v, hv, hm, hd⟩ := h
  refine Or.inl ⟨(l * q + a) * (n + 1) + v, testBit_blockN _ _ _ ?_ ?_ hd, (stm_index dq cq p l ha hv).mpr hm⟩
  · calc l * q + a < l * q + q := by omega
      _ = (l + 1) * q := by ring
      _ ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
  · rw [show (l * q + a) % q = a by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]]
    obtain ⟨d, hd1, hd2⟩ := hm
    have hadj := (hp l).adj _ _ hd1
    by_cases h1 : v < n
    · rw [if_pos h1] at hd2
      subst hd2
      exact hS.inside a ha v h1 hadj
    · rw [if_neg h1] at hd2
      have h2 : v = n := by omega
      subst h2
      exact hS.outside a ha d hadj hd2

/-- Add the clauses of the listed schedules. -/
def addBlocks (n q : ℕ) (wide : List ℕ) (f : Store → ℕ → Bool) : List ℕ → Store → ℕ → Bool
  | [], S, k => f S k
  | P :: L, S, k => force (blockN n q wide P (Nat.mul 3 q)) fun p => S.put p 0 k fun S' => force (Nat.succ k) fun k' =>
      addBlocks n q wide f L S' k'

lemma addBlocks_sound {h : ℕ → Prop} {f : Store → ℕ → Bool} (hf : ∀ S k, S.Good h → f S k = true → False) :
    ∀ (L : List ℕ) (S : Store) (k : ℕ), (∀ P ∈ L, Sat h (blockN n q wide P (3 * q)) 0) → S.Good h → addBlocks n q wide f L S k = true → False
  | [], S, k, _, hS, e => hf S k hS e
  | P :: L, S, k, hL, hS, e => by
    unfold addBlocks at e
    rw [force_eq] at e
    obtain ⟨S', h3, h4⟩ := Store.put_good (hL P (List.mem_cons_self ..)) S k
      (fun S' => force (Nat.succ k) fun k' => addBlocks n q wide f L S' k') hS
    have e2 := h4.symm.trans e
    rw [force_eq] at e2
    exact addBlocks_sound hf L S' _ (fun P' hP' => hL P' (List.mem_cons_of_mem _ hP')) h3 e2

/-- **The evaluation with listed schedules.** -/
noncomputable def fewSchedules (n q : ℕ) (wide : List ℕ) (m T : ℕ) (ok : ℕ → ℕ → Bool) (tests listed : List ℕ) (steps : List (ℕ × ℕ × ℕ)) : Bool :=
  force (Nat.pred (Nat.pow 2 (Nat.succ n))) fun full => force (ones (Nat.mul 4 n) m) fun O => force (ones (Nat.succ n) q) fun col =>
    addTests n q full wide m T O ok (addBlocks n q wide (fun S k => refuteC (clash n q full col) steps S k) listed) tests .nil 0

/-- **Every schedule that passes the tests is contained in a listed one** if the evaluation succeeds. -/
theorem fewSchedules_sound (hS : Strip C n q wide dq cq) (hq : 0 < q) {m T : ℕ}
    (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) =
      rankAt n m T (ones (4 * n) m) A B)
    {ok : ℕ → ℕ → Bool} {tests listed : List ℕ} {steps : List (ℕ × ℕ × ℕ)}
    (e : fewSchedules n q wide m T ok tests listed steps = true) {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsLayer C (p l))
    (hc : ∀ A < 2 ^ n, ∀ B < 2 ^ n, ok A B = true →
      demand C.space (dSet n dq A) (dSet n dq B) ≤ count (p 0) (p 1) (p 2) (dSet n dq A) (dSet n dq B)) :
    ∃ P ∈ listed, Within n q dq cq P p := by
  by_contra hno
  push Not at hno
  unfold fewSchedules at e
  simp only [force_eq] at e
  refine addTests_sound (h := stm n q dq cq p) (test_sound hS hp hrank hc) (fun S k hS' e' => ?_) tests .nil 0 trivial e
  exact addBlocks_sound (fun S k hS'' => refuteC_sound (clash_sound hS hq hp) steps S k hS'') listed S k
    (fun P hP => block_sound hS hp (hno P hP)) hS' e'

end Blocks

/-! ### Layers from partners -/

/-- A strip that contains all data qubits and all checks. -/
structure Whole {r : ℕ} (n q : ℕ) (dq : ℕ → D) (cq : ℕ → Fin r) : Prop where
  data : ∀ d, ∃ i < n, d = dq i
  check : ∀ j, ∃ a < q, j = cq a

section Read

variable {r : ℕ} {n q : ℕ} {dq : ℕ → D} {cq : ℕ → Fin r}

/-- The number of a check. -/
noncomputable def checkNo (hW : Whole n q dq cq) (j : Fin r) : ℕ := (hW.check j).choose

lemma checkNo_lt (hW : Whole n q dq cq) (j : Fin r) : checkNo hW j < q := (hW.check j).choose_spec.1

lemma checkNo_eq (hW : Whole n q dq cq) (j : Fin r) : cq (checkNo hW j) = j := (hW.check j).choose_spec.2.symm

lemma checkNo_cq (hW : Whole n q dq cq) (hcq : ∀ a < q, ∀ a' < q, cq a = cq a' → a = a') {a : ℕ} (ha : a < q) : checkNo hW (cq a) = a :=
  hcq _ (checkNo_lt hW _) _ ha (checkNo_eq hW _)

/-- The partner with number `v`. -/
def partner (n : ℕ) (dq : ℕ → D) (v : ℕ) : Option D := if v < n then some (dq v) else none

/-- **The layer with the partners** given by the digits of `P` from the position `s` on. -/
noncomputable def read (hW : Whole n q dq cq) (P s : ℕ) : Fin r → Option D := fun j => partner n dq (digit P (s + checkNo hW j))

lemma read_cq (hW : Whole n q dq cq) (hcq : ∀ a < q, ∀ a' < q, cq a = cq a' → a = a') (P s : ℕ) {a : ℕ} (ha : a < q) :
    read hW P s (cq a) = partner n dq (digit P (s + a)) := by
  unfold read
  rw [checkNo_cq hW hcq ha]

lemma partner_some {v : ℕ} {d : D} : partner n dq v = some d ↔ v < n ∧ dq v = d := by
  unfold partner
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · constructor
    · intro h'
      cases h'
    · exact fun h' => absurd h'.1 h

/-- The digits of `P` from the position `s` on are the partners of a maximal matching, with `n + 1` for an idle check
qubit. -/
def Valid (n q : ℕ) (wide : List ℕ) (P s : ℕ) : Prop :=
  (∀ a < q, digit P (s + a) = n + 1 ∨ digit P (s + a) < n ∧ (wide.getD a 0).testBit (digit P (s + a)) = true) ∧
    (∀ a < q, ∀ a' < q, digit P (s + a) = digit P (s + a') → digit P (s + a) < n → a = a') ∧
      ∀ a < q, digit P (s + a) = n + 1 → ∀ v < n, (wide.getD a 0).testBit v = true → ∃ a' < q, digit P (s + a') = v

instance (n q : ℕ) (wide : List ℕ) (P s : ℕ) : Decidable (Valid n q wide P s) := by
  unfold Valid
  infer_instance

/-- Two maximal matchings are equal if one contains the other. -/
lemma maximal_eq {C : PauliList D} {p p' : Fin C.r → Option D} (hp : IsMaximal C p) (hp' : IsLayer C p') (h : Extends p p') : p = p' := by
  funext j
  cases h1 : p j with
  | some d => exact (h j d h1).symm
  | none =>
    cases h2 : p' j with
    | none => rfl
    | some d =>
      obtain ⟨j', h3⟩ := hp j d h1 (hp'.adj j d h2)
      rw [hp'.inj j j' d h2 (h j' d h3), h3] at h1
      cases h1

end Read

section Whole

variable {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

/-- On a strip that is the whole code the masks are exact. -/
lemma valid_layer (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq)
    (hexact : ∀ a < q, ∀ i < n, (wide.getD a 0).testBit i = true → (tanner C).Adj (Sum.inr (cq a)) (Sum.inl (dq i))) {P s : ℕ}
    (h : Valid n q wide P s) : IsLayer C (read hW P s) ∧ IsMaximal C (read hW P s) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨fun j d hd => ?_, fun j j' d hd hd' => ?_⟩, fun j d hj hadj => ?_⟩
  · obtain ⟨hv, rfl⟩ := partner_some.mp hd
    have h4 := (h1 _ (checkNo_lt hW j)).resolve_left (by omega)
    have h5 := hexact _ (checkNo_lt hW j) _ hv h4.2
    rwa [checkNo_eq hW j] at h5
  · obtain ⟨hv, h4⟩ := partner_some.mp hd
    obtain ⟨hv', h5⟩ := partner_some.mp hd'
    have h6 := h2 _ (checkNo_lt hW j) _ (checkNo_lt hW j') (hS.data_inj _ hv _ hv' (h4.trans h5.symm)) hv
    rw [← checkNo_eq hW j, h6, checkNo_eq hW j']
  · have h4 : ¬ digit P (s + checkNo hW j) < n := fun hv => by
      have h5 : read hW P s j = some (dq (digit P (s + checkNo hW j))) := partner_some.mpr ⟨hv, rfl⟩
      rw [hj] at h5
      cases h5
    have h5 := (h1 _ (checkNo_lt hW j)).resolve_right fun h6 => h4 h6.1
    obtain ⟨i, hi, rfl⟩ := hW.data d
    have h6 := hS.inside _ (checkNo_lt hW j) i hi (by rw [checkNo_eq hW j]; exact hadj)
    obtain ⟨a', ha', h7⟩ := h3 _ (checkNo_lt hW j) h5 i hi h6
    refine ⟨cq a', ?_⟩
    rw [read_cq hW hS.check_inj P s ha', h7]
    exact partner_some.mpr ⟨hi, rfl⟩

/-- Layers from different digits are different. -/
lemma read_inj (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq) {P Q s s' : ℕ} (hP : Valid n q wide P s) (hQ : Valid n q wide Q s')
    (h : read hW P s = read hW Q s') : ∀ a < q, digit P (s + a) = digit Q (s' + a) := by
  intro a ha
  have h1 := congrFun h (cq a)
  rw [read_cq hW hS.check_inj P s ha, read_cq hW hS.check_inj Q s' ha] at h1
  rcases hP.1 a ha with h2 | ⟨h2, -⟩
  · rcases hQ.1 a ha with h3 | ⟨h3, -⟩
    · rw [h2, h3]
    · rw [partner_some.mpr ⟨h3, rfl⟩] at h1
      have h4 := (partner_some.mp h1).1
      omega
  · rw [partner_some.mpr ⟨h2, rfl⟩] at h1
    obtain ⟨h3, h4⟩ := partner_some.mp h1.symm
    exact (hS.data_inj _ h3 _ h2 h4).symm

/-- A schedule of maximal matchings that is contained in a listed schedule is that schedule. -/
lemma within_read (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq)
    (hexact : ∀ a < q, ∀ i < n, (wide.getD a 0).testBit i = true → (tanner C).Adj (Sum.inr (cq a)) (Sum.inl (dq i))) {P : ℕ}
    (hP : ∀ l < 3, Valid n q wide P (l * q)) {p : ℕ → Fin C.r → Option D} (hp : ∀ l, IsMaximal C (p l)) (h : Within n q dq cq P p) :
    ∀ l < 3, p l = read hW P (l * q) := by
  intro l hl
  refine maximal_eq (hp l) (valid_layer hW hS hexact (hP l hl)).1 fun j d hd => ?_
  obtain ⟨i, hi, rfl⟩ := hW.data d
  have h1 := h l hl _ (checkNo_lt hW j) i hi.le ⟨dq i, by rw [checkNo_eq hW j]; exact hd, by rw [if_pos hi]⟩
  exact partner_some.mpr ⟨h1 ▸ hi, by rw [h1]⟩

end Whole

/-! ### The rule evaluated from the partners -/

/-- The side of the partner `v`. -/
def sideN (n A v : ℕ) : Option Bool := cond (Nat.ble (Nat.succ v) n) (some (A.testBit v)) none

/-- Steps 2 and 3 of the rule for the check `a` with partners given by `P`. -/
def extraN (n q P A B a : ℕ) : ℕ :=
  extra (sideN n A (digit P a)) (cond (Nat.ble (Nat.succ (digit P (Nat.add q a))) n)
    (some (A.testBit (digit P (Nat.add q a)), B.testBit (digit P (Nat.add q a)))) none) (sideN n B (digit P (Nat.add (Nat.mul 2 q) a)))

/-- **The rule** for the schedule with the partners `P`. -/
def countN (n q P A B : ℕ) : ℕ → ℕ
  | 0 => pc n (Nat.xor A B) 0
  | a + 1 => Nat.add (countN n q P A B a) (extraN n q P A B a)

lemma countN_eq (n q P A B : ℕ) : ∀ k, countN n q P A B k = pc n (A ^^^ B) 0 + ∑ a ∈ Finset.range k, extraN n q P A B a
  | 0 => rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, ← countN_eq n q P A B k]
    rfl

section Count

variable {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

lemma side_partner (hS : Strip C n q wide dq cq) (A v : ℕ) : side (dSet n dq A) (partner n dq v) = sideN n A v := by
  unfold partner sideN side
  by_cases h : v < n
  · rw [if_pos h, show Nat.ble (Nat.succ v) n = true from Nat.ble_eq_true_of_le h, cond_true, Option.map_some]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_data hS h]
  · rw [if_neg h, show Nat.ble (Nat.succ v) n = false from Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h'), cond_false]
    rfl

/-- The rule for a schedule that is given by its partners. -/
theorem count_read (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq) (P A B : ℕ) :
    count (read hW P 0) (read hW P q) (read hW P (2 * q)) (dSet n dq A) (dSet n dq B) = countN n q P A B q := by
  rw [countN_eq]
  unfold count
  rw [symmDiff_data hS, card_data hS]
  congr 1
  symm
  refine Finset.sum_bij (fun a _ => cq a) (fun _ _ => Finset.mem_univ _) (fun a ha a' ha' h => ?_) (fun j _ => ?_) fun a ha => ?_
  · exact hS.check_inj a (Finset.mem_range.mp ha) a' (Finset.mem_range.mp ha') h
  · exact ⟨checkNo hW j, Finset.mem_range.mpr (checkNo_lt hW j), checkNo_eq hW j⟩
  · have ha' := Finset.mem_range.mp ha
    rw [read_cq hW hS.check_inj P 0 ha', read_cq hW hS.check_inj P q ha', read_cq hW hS.check_inj P (2 * q) ha', side_partner hS,
      side_partner hS, zero_add]
    unfold extraN
    congr 1
    unfold partner
    by_cases h : digit P (q + a) < n
    · rw [if_pos h, show Nat.ble (Nat.succ (digit P (Nat.add q a))) n = true from Nat.ble_eq_true_of_le h, cond_true, Option.map_some]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_data hS h]
        rfl
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_data hS h]
        rfl
    · rw [if_neg h, show Nat.ble (Nat.succ (digit P (Nat.add q a))) n = false from
        Bool.eq_false_iff.mpr fun h' => h (Nat.le_of_ble_eq_true h'), cond_false]
      rfl

end Count

/-! ### The enumeration of the maximal matchings -/

/-- The lists `f v` for the bits `v < k` of `w`, one after the other. -/
def choices (f : ℕ → List ℕ) (w : ℕ) : ℕ → List ℕ
  | 0 => []
  | v + 1 => cond (w.testBit v) (f v ++ choices f w v) (choices f w v)

lemma mem_choices {f : ℕ → List ℕ} {w x : ℕ} : ∀ {k v : ℕ}, v < k → w.testBit v = true → x ∈ f v → x ∈ choices f w k
  | 0, v, hv, _, _ => absurd hv (Nat.not_lt_zero _)
  | k + 1, v, hv, hw, hx => by
    unfold choices
    by_cases h : v = k
    · subst h
      rw [hw, cond_true]
      exact List.mem_append_left _ hx
    · have h1 := mem_choices (k := k) (by omega) hw hx
      cases w.testBit k
      · exact h1
      · exact List.mem_append_right _ h1

/-- **The enumeration of the paper**: for each check qubit in turn, choose an unused adjacent data qubit or leave the
check qubit idle.  A matching is kept if no idle check qubit has an unused adjacent data qubit.  `ws` are the masks of
the remaining checks, `t` is the number of the next one, `used` contains the used data qubits, `idle` the neighbors of the
idle check qubits, and `P` has the partners so far. -/
def matchings (n : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, used, idle, P => cond (Nat.beq (minus idle used) 0) [P] []
  | w :: ws, t, used, idle, P =>
    choices (fun v => matchings n ws (t + 1) (Nat.lor used (2 ^ v)) idle (Nat.lor P (Nat.shiftLeft v (4 * t)))) (minus w used) n ++
      matchings n ws (t + 1) used (Nat.lor idle w) (Nat.lor P (Nat.shiftLeft (n + 1) (4 * t)))

lemma lor_digit {P v t : ℕ} (hP : P < 2 ^ (4 * t)) (hv : v < 16) :
    P ||| v <<< (4 * t) < 2 ^ (4 * (t + 1)) ∧ (∀ i < 4 * t, (P ||| v <<< (4 * t)).testBit i = P.testBit i) ∧
      ∀ i < 4, (P ||| v <<< (4 * t)).testBit (4 * t + i) = v.testBit i := by
  refine ⟨Nat.or_lt_two_pow (hP.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))) ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [Nat.shiftLeft_eq, show 4 * (t + 1) = 4 + 4 * t by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
  · rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left, testBit_high hP (by omega),
      Bool.false_or]

/-- The enumeration finds every maximal matching. -/
lemma exists_matching {n : ℕ} (hn : n < 15) : ∀ (ws : List ℕ) (t used idle P : ℕ) (f : ℕ → ℕ), P < 2 ^ (4 * t) →
    (∀ a < ws.length, f a = n + 1 ∨ f a < n ∧ (ws.getD a 0).testBit (f a) = true ∧ used.testBit (f a) = false) →
    (∀ a < ws.length, ∀ a' < ws.length, f a = f a' → f a < n → a = a') →
    (∀ v, (idle.testBit v = true ∨ ∃ a < ws.length, f a = n + 1 ∧ (ws.getD a 0).testBit v = true) →
      used.testBit v = true ∨ ∃ a < ws.length, f a = v ∧ v < n) →
    ∃ P' ∈ matchings n ws t used idle P, (∀ i < 4 * t, P'.testBit i = P.testBit i) ∧ ∀ a < ws.length, digit P' (t + a) = f a
  | [], t, used, idle, P, f, _, _, _, h3 => by
    refine ⟨P, ?_, fun _ _ => rfl, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    have h4 : minus idle used = 0 := by
      refine Nat.eq_of_testBit_eq fun v => ?_
      rw [testBit_minus, Nat.zero_testBit]
      cases h5 : idle.testBit v
      · rfl
      · rcases h3 v (Or.inl h5) with h6 | ⟨a, ha, -⟩
        · rw [h6]
          rfl
        · exact absurd ha (Nat.not_lt_zero _)
    unfold matchings
    rw [h4]
    exact List.mem_singleton.mpr rfl
  | w :: ws, t, used, idle, P, f, hP, h1, h2, h3 => by
    have hlen : ∀ {a}, a < ws.length → a + 1 < (w :: ws).length := fun ha => Nat.succ_lt_succ ha
    have h0 := h1 0 (Nat.succ_pos _)
    have hf0 : f 0 < 16 := by rcases h0 with h | ⟨h, -⟩ <;> omega
    obtain ⟨k1, k2, k3⟩ := lor_digit hP hf0
    -- the remaining checks
    have key : ∀ used' idle', (∀ a < ws.length, f (a + 1) < n → used'.testBit (f (a + 1)) = false) →
        (∀ v, (idle'.testBit v = true ∨ ∃ a < ws.length, f (a + 1) = n + 1 ∧ (ws.getD a 0).testBit v = true) →
          used'.testBit v = true ∨ ∃ a < ws.length, f (a + 1) = v ∧ v < n) →
        ∃ P' ∈ matchings n ws (t + 1) used' idle' (P ||| f 0 <<< (4 * t)), (∀ i < 4 * t, P'.testBit i = P.testBit i) ∧
          ∀ a < (w :: ws).length, digit P' (t + a) = f a := by
      intro used' idle' h4 h5
      obtain ⟨P', h6, h7, h8⟩ := exists_matching hn ws (t + 1) used' idle' (P ||| f 0 <<< (4 * t)) (fun a => f (a + 1)) k1
        (fun a ha => (h1 (a + 1) (hlen ha)).imp id fun h => ⟨h.1, h.2.1, h4 a ha h.1⟩)
        (fun a ha a' ha' h h' => Nat.succ_injective (h2 (a + 1) (hlen ha) (a' + 1) (hlen ha') h h')) h5
      refine ⟨P', h6, fun i hi => (h7 i (by omega)).trans (k2 i hi), fun a ha => ?_⟩
      cases a with
      | zero =>
        refine Nat.eq_of_testBit_eq fun i => ?_
        by_cases hi : i < 4
        · rw [testBit_digit _ _ _ hi, add_zero, h7 _ (by omega), k3 i hi]
        · have h9 : digit P' (t + 0) < 2 ^ 4 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
          rw [testBit_high h9 (by omega), testBit_high (show f 0 < 2 ^ 4 from hf0) (by omega)]
      | succ a =>
        have h9 := h8 a (Nat.lt_of_succ_lt_succ ha)
        rw [show t + (a + 1) = t + 1 + a by ring]
        exact h9
    unfold matchings
    rcases h0 with h0 | ⟨h0, h0', h0''⟩
    · -- the check is idle
      obtain ⟨P', h6, h7⟩ := key used (idle ||| w) (fun a ha h => ((h1 (a + 1) (hlen ha)).resolve_left (by omega)).2.2) (fun v hv => by
        have h4 : used.testBit v = true ∨ ∃ a < (w :: ws).length, f a = v ∧ v < n := by
          refine h3 v ?_
          rcases hv with hv | ⟨a, ha, h5, h6⟩
          · rw [Nat.testBit_or, Bool.or_eq_true] at hv
            exact hv.imp id fun h => ⟨0, Nat.succ_pos _, h0, h⟩
          · exact Or.inr ⟨a + 1, hlen ha, h5, h6⟩
        refine h4.imp id ?_
        rintro ⟨a, ha, h5, h6⟩
        cases a with
        | zero => omega
        | succ a => exact ⟨a, Nat.lt_of_succ_lt_succ ha, h5, h6⟩)
      refine ⟨P', List.mem_append_right _ ?_, h7⟩
      rw [h0] at h6
      exact h6
    · -- the check has a partner
      obtain ⟨P', h6, h7⟩ := key (used ||| 2 ^ f 0) idle (fun a ha h => by
        rw [Nat.testBit_or, ((h1 (a + 1) (hlen ha)).resolve_left (by omega)).2.2, Nat.testBit_two_pow, Bool.false_or]
        refine decide_eq_false fun h4 => ?_
        have h5 := h2 0 (Nat.succ_pos _) (a + 1) (hlen ha) h4 h0
        omega) (fun v hv => by
        have h4 : used.testBit v = true ∨ ∃ a < (w :: ws).length, f a = v ∧ v < n := by
          refine h3 v (hv.imp id ?_)
          rintro ⟨a, ha, h5, h6⟩
          exact ⟨a + 1, hlen ha, h5, h6⟩
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
        rcases h4 with h4 | ⟨a, ha, h5, h6⟩
        · exact Or.inl (Or.inl h4)
        · cases a with
          | zero => exact Or.inl (Or.inr h5)
          | succ a => exact Or.inr ⟨a, Nat.lt_of_succ_lt_succ ha, h5, h6⟩)
      refine ⟨P', List.mem_append_left _ (mem_choices h0 ?_ h6), h7⟩
      rw [testBit_minus, h0'', show w.testBit (f 0) = true from h0']
      rfl

section Maximal

variable {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

/-- The number of a partner, `n + 1` for an idle check qubit. -/
noncomputable def partnerNo (hW : Whole n q dq cq) (x : Option D) : ℕ := x.elim (n + 1) fun d => (hW.data d).choose

lemma partnerNo_some (hW : Whole n q dq cq) (d : D) : partnerNo hW (some d) < n ∧ dq (partnerNo hW (some d)) = d :=
  ⟨(hW.data d).choose_spec.1, (hW.data d).choose_spec.2.symm⟩

lemma partner_no (hW : Whole n q dq cq) (x : Option D) : partner n dq (partnerNo hW x) = x := by
  cases x with
  | none => exact if_neg (by change ¬ n + 1 < n; omega)
  | some d =>
    obtain ⟨h1, h2⟩ := partnerNo_some hW d
    exact partner_some.mpr ⟨h1, h2⟩

/-- **Every maximal matching is in the enumeration.** -/
theorem maximal_mem (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq) (hn : n < 15) (hsmall : ∀ a < q, wide.getD a 0 < 2 ^ n)
    {p : Fin C.r → Option D} (hp : IsLayer C p) (hmax : IsMaximal C p)
    (hexact : ∀ a < q, ∀ i < n, (wide.getD a 0).testBit i = true → (tanner C).Adj (Sum.inr (cq a)) (Sum.inl (dq i))) :
    ∃ P ∈ matchings n wide 0 0 0 0, p = read hW P 0 := by
  have hq := hS.size
  have hcase : ∀ a, partnerNo hW (p (cq a)) = n + 1 ∧ p (cq a) = none ∨
      ∃ d, p (cq a) = some d ∧ partnerNo hW (p (cq a)) < n ∧ dq (partnerNo hW (p (cq a))) = d := by
    intro a
    cases h : p (cq a) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some d => exact Or.inr ⟨d, rfl, partnerNo_some hW d⟩
  have main := exists_matching hn wide 0 0 0 0 (fun a => partnerNo hW (p (cq a))) (by norm_num) (fun a ha => ?_)
    (fun a ha a' ha' h h' => ?_) fun v hv => ?_
  · obtain ⟨P, h1, -, h2⟩ := main
    refine ⟨P, h1, funext fun j => ?_⟩
    unfold read
    rw [h2 _ (hq ▸ checkNo_lt hW j), checkNo_eq hW j, partner_no]
  · rcases hcase a with ⟨h1, -⟩ | ⟨d, h1, h2, h3⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h2, hS.inside a (hq ▸ ha) _ h2 ?_, Nat.zero_testBit _⟩
      rw [h3]
      exact hp.adj _ _ h1
  · rcases hcase a with ⟨h1, -⟩ | ⟨d, h1, h2, h3⟩
    · omega
    · rcases hcase a' with ⟨h4, -⟩ | ⟨d', h4, h5, h6⟩
      · omega
      · have h7 : d = d' := by rw [← h3, ← h6]; exact congrArg dq h
        subst h7
        exact hS.check_inj a (hq ▸ ha) a' (hq ▸ ha') (hp.inj _ _ d h1 h4)
  · rcases hv with hv | ⟨a, ha, h1, h2⟩
    · rw [Nat.zero_testBit] at hv
      cases hv
    · right
      have hvn : v < n := by
        by_contra h3
        rw [testBit_high (hsmall a (hq ▸ ha)) (by omega)] at h2
        cases h2
      rcases hcase a with ⟨-, h3⟩ | ⟨d, -, h3, -⟩
      · obtain ⟨j, hj⟩ := hmax _ _ h3 (hexact a (hq ▸ ha) v hvn h2)
        refine ⟨checkNo hW j, hq ▸ checkNo_lt hW j, ?_, hvn⟩
        rcases hcase (checkNo hW j) with ⟨-, h4⟩ | ⟨d, h4, h5, h6⟩
        · rw [checkNo_eq hW j, hj] at h4
          cases h4
        · rw [checkNo_eq hW j, hj] at h4
          refine hS.data_inj _ h5 _ hvn (h6.trans ?_)
          exact (Option.some_injective _ h4).symm
      · omega

/-- **The number of maximal matchings** is the length of the enumeration. -/
theorem maximal_card (hW : Whole n q dq cq) (hS : Strip C n q wide dq cq) (hn : n < 15) (hsmall : ∀ a < q, wide.getD a 0 < 2 ^ n)
    (hexact : ∀ a < q, ∀ i < n, (wide.getD a 0).testBit i = true → (tanner C).Adj (Sum.inr (cq a)) (Sum.inl (dq i))) {M : List ℕ}
    (hM : matchings n wide 0 0 0 0 = M) (hvalid : ∀ P ∈ M, Valid n q wide P 0 ∧ P < 2 ^ (4 * q)) (hnodup : M.Nodup) :
    {p : Fin C.r → Option D | IsLayer C p ∧ IsMaximal C p}.ncard = M.length := by
  classical
  have h1 : {p : Fin C.r → Option D | IsLayer C p ∧ IsMaximal C p} = ↑(M.toFinset.image fun P => read hW P 0) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hmax⟩
      obtain ⟨P, h2, h3⟩ := maximal_mem hW hS hn hsmall hp hmax hexact
      exact ⟨P, List.mem_toFinset.mpr (hM ▸ h2), h3.symm⟩
    · rintro ⟨P, h2, rfl⟩
      exact valid_layer hW hS hexact (hvalid P (List.mem_toFinset.mp h2)).1
  rw [h1, Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnodup]
  intro P hP Q hQ h
  have hP' := hvalid P (List.mem_toFinset.mp hP)
  have hQ' := hvalid Q (List.mem_toFinset.mp hQ)
  refine digit_ext hP'.2 hQ'.2 fun s hs => ?_
  have h2 := read_inj hW hS hP'.1 hQ'.1 h s hs
  rwa [zero_add] at h2

end Maximal

end C3.Legs
