import C3.New.CircuitCheck
import C3.New.ProgramCover

/-!
# Exact extraction circuits from a kernel evaluation

`runCheck` is the complete check of a syndrome extraction circuit for a CSS check list.  Its input
is the list of row masks, the hardware graph as a Boolean function of two sites, the register that
holds the outcome of each check, bases of the products of `X` and of `Z` that commute with the
checks, and the program.  It tests that the operations of a layer act on disjoint sites and on
edges, that every ancilla is prepared in an earlier layer than its first two-qubit operation, that
the listed products commute with the checks, and it runs the backward pass of
`C3.New.CircuitCheck`.

`circuit_of_check`: if the evaluation returns `true` and the ranks of the lists are complementary,
then for all signs of the checks there is an exact extraction circuit on the graph with the layer
counts of the program.  It reports the value of every check in the list, also for dependent lists.
Every trajectory applies every CNOT gate of the program.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Tables from rows -/

section Pack

/-- Bit `v` of `m`. -/
def bitB (m v : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m v) 2) 1

lemma bitB_eq (m v : ℕ) : bitB m v = m.testBit v := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bitB
  change Nat.beq ((m >>> v) % 2) 1 = _
  rw [Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff, decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩

lemma lor_bit (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

/-- The row `i` with the entries of `m` in the first `n` columns. -/
def spread (W m i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cond (bitB m n) (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul W n) i)) (spread W m i n))
      (spread W m i n)

/-- The table whose rows from `i` on are the masks in the list. -/
def pack (W n : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: ms, i => cond (Nat.beq m 0) (pack W n ms (Nat.succ i))
      (Nat.lor (spread W m i n) (pack W n ms (Nat.succ i)))

/-- The table of registers: row `i + j` contains the register of check `j` if the mask of the check
is not zero. -/
def regT (W : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | m :: ms, r :: rs, i => cond (Nat.beq m 0) (regT W ms rs (Nat.succ i))
      (Nat.lor (Nat.pow 2 (Nat.add (Nat.mul W r) i)) (regT W ms rs (Nat.succ i)))
  | _, _, _ => 0

variable {W : ℕ}

lemma idx_inj {n u i i' : ℕ} (hi : i < W) (hi' : i' < W) : W * n + i = W * u + i' ↔ n = u ∧ i = i' := by
  constructor
  · intro h
    rcases lt_trichotomy n u with h1 | h1 | h1
    · have : W * (n + 1) ≤ W * u := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_add] at this
      omega
    · subst h1
      exact ⟨rfl, by omega⟩
    · have : W * (u + 1) ≤ W * n := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_add] at this
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

lemma testBit_cell {n u i i' : ℕ} (hi : i < W) (hi' : i' < W) :
    (Nat.pow 2 (Nat.add (Nat.mul W n) i)).testBit (W * u + i') = (decide (u = n) && decide (i' = i)) := by
  change (2 ^ (W * n + i)).testBit _ = _
  rw [Nat.testBit_two_pow]
  rw [← Bool.decide_and]
  refine decide_eq_decide.mpr ?_
  rw [idx_inj hi hi']
  exact and_congr eq_comm eq_comm

lemma testBit_spread {m i i' u : ℕ} (hi : i < W) (hi' : i' < W) : ∀ n,
    (spread W m i n).testBit (W * u + i') = (decide (i' = i) && (decide (u < n) && m.testBit u))
  | 0 => by simp [spread]
  | n + 1 => by
    have ih := testBit_spread (m := m) (u := u) hi hi' n
    unfold spread
    rw [bitB_eq]
    cases h : m.testBit n
    · rw [cond_false, ih]
      by_cases hu : u = n
      · subst hu; simp [h]
      · have : (u < n + 1) ↔ u < n := by omega
        simp [this]
    · rw [cond_true]
      rw [lor_bit, testBit_cell hi hi', ih]
      by_cases hu : u = n
      · subst hu; simp [h]
      · have : (u < n + 1) ↔ u < n := by omega
        simp [this, hu]

lemma testBit_pack {n u i' : ℕ} (hi' : i' < W) : ∀ (ms : List ℕ) (i : ℕ), i + ms.length ≤ W →
    (pack W n ms i).testBit (W * u + i') =
      (decide (i ≤ i') && (decide (u < n) && (ms.getD (i' - i) 0).testBit u))
  | [], i, _ => by simp [pack]
  | m :: ms, i, h => by
    rw [List.length_cons] at h
    have ih := testBit_pack (n := n) (u := u) hi' ms (Nat.succ i) (by omega)
    have hrow : (spread W m i n).testBit (W * u + i') =
        (decide (i' = i) && (decide (u < n) && m.testBit u)) := testBit_spread (by omega) hi' n
    have key : (Nat.lor (spread W m i n) (pack W n ms (Nat.succ i))).testBit (W * u + i') =
        (decide (i ≤ i') && (decide (u < n) && ((m :: ms).getD (i' - i) 0).testBit u)) := by
      rw [lor_bit, hrow, ih]
      by_cases h1 : i' = i
      · subst h1
        have : ¬ Nat.succ i' ≤ i' := by omega
        simp [this]
      · by_cases h2 : i ≤ i'
        · obtain ⟨d, hd⟩ : ∃ d, i' - i = d + 1 := ⟨i' - i - 1, by omega⟩
          have h3 : i' - Nat.succ i = d := by omega
          have h4 : Nat.succ i ≤ i' := by omega
          rw [hd, h3, List.getD_cons_succ]
          simp [h1, h2, h4]
        · have h4 : ¬ Nat.succ i ≤ i' := by omega
          simp [h1, h2, h4]
    unfold pack
    cases h0 : Nat.beq m 0
    · rw [cond_false]; exact key
    · rw [cond_true, ← key]
      have hm : m = 0 := Nat.eq_of_beq_eq_true h0
      rw [lor_bit, hrow, hm]
      simp

lemma testBit_regT {u i' : ℕ} (hi' : i' < W) : ∀ (ms rs : List ℕ) (i : ℕ), ms.length = rs.length →
    i + ms.length ≤ W → (regT W ms rs i).testBit (W * u + i') =
      (decide (i ≤ i') && (decide (i' - i < ms.length) &&
        (!decide (ms.getD (i' - i) 0 = 0) && decide (u = rs.getD (i' - i) 0))))
  | [], [], i, _, _ => by simp [regT]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | m :: ms, r :: rs, i, hl, h => by
    rw [List.length_cons] at h
    have hl' : ms.length = rs.length := by simpa using hl
    have ih := testBit_regT (u := u) hi' ms rs (Nat.succ i) hl' (by omega)
    unfold regT
    have hstep : ∀ b : Bool, b = decide (m = 0) →
        ((!b && (decide (u = r) && decide (i' = i))) ||
          (decide (Nat.succ i ≤ i') && (decide (i' - Nat.succ i < ms.length) &&
            (!decide (ms.getD (i' - Nat.succ i) 0 = 0) && decide (u = rs.getD (i' - Nat.succ i) 0))))) =
        (decide (i ≤ i') && (decide (i' - i < (m :: ms).length) &&
          (!decide ((m :: ms).getD (i' - i) 0 = 0) && decide (u = (r :: rs).getD (i' - i) 0)))) := by
      intro b hb
      by_cases h1 : i' = i
      · subst h1
        have : ¬ Nat.succ i' ≤ i' := by omega
        simp [this, hb]
      · by_cases h2 : i ≤ i'
        · obtain ⟨d, hd⟩ : ∃ d, i' - i = d + 1 := ⟨i' - i - 1, by omega⟩
          have h3 : i' - Nat.succ i = d := by omega
          have h4 : Nat.succ i ≤ i' := by omega
          rw [hd, h3, List.getD_cons_succ, List.getD_cons_succ]
          simp [h1, h2, h4]
        · have h4 : ¬ Nat.succ i ≤ i' := by omega
          simp [h1, h2, h4]
    cases h0 : Nat.beq m 0
    · rw [cond_false]
      rw [lor_bit, testBit_cell (by omega) hi', ih, ← hstep false]
      · simp
      · symm
        rw [decide_eq_false_iff_not]
        rintro rfl
        simp at h0
    · rw [cond_true, ih, ← hstep true]
      · simp
      · symm
        rw [decide_eq_true_eq]
        exact Nat.eq_of_beq_eq_true h0

/-- The sum of the columns of `T` at the elements of `m` below `n`, added to `a`. -/
def colSum (W T m : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => cond (bitB m n) (force (Nat.xor a (col W T n)) fun a' => colSum W T m n a')
      (colSum W T m n a)

/-- All rows of `T` are orthogonal to the masks in the list. -/
def orth (W n T : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => cond (Nat.beq (colSum W T m n 0) 0) (orth W n T ms) false

/-- A Boolean value as an element of the field with two elements. -/
def bz (b : Bool) : ZMod 2 := bif b then 1 else 0

lemma bz_xor (a b : Bool) : bz (a ^^ b) = bz a + bz b := by revert a b; decide

lemma bz_and (a b : Bool) : bz (a && b) = bz a * bz b := by revert a b; decide

lemma bz_colSum {T m i : ℕ} (hi : i < W) : ∀ n a, bz ((colSum W T m n a).testBit i) =
    bz (a.testBit i) + ∑ v ∈ Finset.range n, bz (m.testBit v) * bz (T.testBit (W * v + i))
  | 0, a => by simp [colSum]
  | n + 1, a => by
    unfold colSum
    rw [Finset.sum_range_succ, bitB_eq]
    cases h : m.testBit n
    · rw [cond_false, bz_colSum hi n a]
      simp [bz]
    · rw [cond_true, force_eq, bz_colSum hi n]
      change bz ((a ^^^ col W T n).testBit i) + _ = _
      rw [Nat.testBit_xor, testBit_col hi, bz_xor]
      simp only [bz, cond_true, one_mul]
      ring

lemma orth_sound {T n : ℕ} : ∀ {l : List ℕ}, orth W n T l = true → ∀ m ∈ l, ∀ i < W,
    ∑ v ∈ Finset.range n, bz (m.testBit v) * bz (T.testBit (W * v + i)) = 0
  | [], _, m, hm, _, _ => by simp at hm
  | a :: l, h, m, hm, i, hi => by
    unfold orth at h
    cases h0 : Nat.beq (colSum W T a n 0) 0
    · rw [h0] at h; simp at h
    rw [h0, cond_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · have h1 := bz_colSum (T := T) (m := m) hi n 0
      rw [Nat.eq_of_beq_eq_true h0] at h1
      simpa [bz] using h1.symm
    · exact orth_sound h m hm i hi

end Pack

/-! ### Legality of a program -/

section Legality

/-- The mask of the sites of an operation. -/
def Gate.mask : Gate → ℕ
  | .prep _ v => Nat.pow 2 v
  | .cx c t => Nat.lor (Nat.pow 2 c) (Nat.pow 2 t)
  | .m1 _ v _ => Nat.pow 2 v
  | .m2 _ u v _ => Nat.lor (Nat.pow 2 u) (Nat.pow 2 v)
  | .fix _ v _ => Nat.pow 2 v

/-- Sites and registers are in range, two-site operations act on edges and on prepared sites. -/
def checkGate (E : ℕ → ℕ → Bool) (N R pm : ℕ) : Gate → Bool
  | .prep _ v => Nat.ble (Nat.succ v) N
  | .cx c t => cond (Nat.ble (Nat.succ c) N) (cond (Nat.ble (Nat.succ t) N) (cond (E c t)
      (cond (bitB pm c) (bitB pm t) false) false) false) false
  | .m1 _ v r => cond (Nat.ble (Nat.succ v) N) (Nat.ble (Nat.succ r) R) false
  | .m2 _ u v r => cond (Nat.ble (Nat.succ u) N) (cond (Nat.ble (Nat.succ v) N)
      (cond (Nat.ble (Nat.succ r) R) (cond (E u v) (cond (bitB pm u) (bitB pm v) false) false) false)
      false) false
  | .fix _ v m => cond (Nat.ble (Nat.succ v) N) (m.all fun r => Nat.ble (Nat.succ r) R) false

/-- The operations of a layer are legal and have disjoint sites; `u` is the mask of the sites used
so far. -/
def checkGates (E : ℕ → ℕ → Bool) (N R pm : ℕ) : List Gate → ℕ → Bool
  | [], _ => true
  | g :: l, u => cond (checkGate E N R pm g) (cond (Nat.beq (Nat.land u g.mask) 0)
      (force (Nat.lor u g.mask) fun u' => checkGates E N R pm l u') false) false

/-- Add the sites prepared in a layer to the mask of the prepared sites. -/
def prepAll : List Gate → ℕ → ℕ
  | [], pm => pm
  | g :: l, pm => match g with
    | .prep _ v => force (Nat.lor pm (Nat.pow 2 v)) fun p => prepAll l p
    | _ => prepAll l pm

/-- All layers are legal and not empty, and no layer has both measurements and conditioned gates. -/
def checkProg (E : ℕ → ℕ → Bool) (N R : ℕ) : List (List Gate) → ℕ → Bool
  | [], _ => true
  | l :: P, pm => cond (checkGates E N R pm l 0)
      (cond (cond (l.all fun g => !g.isMeas) true (l.all fun g => !g.isFix))
        (cond l.isEmpty false (force (prepAll l pm) fun p => checkProg E N R P p)) false) false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {N : ℕ} {cd : Coding V N}

omit [Fintype V] in
lemma mem_sites_iff {R : ℕ} {g : Gate} (hg : g.InRange N R) (v : V) :
    v ∈ g.sites cd.dec ↔ g.mask.testBit (cd.enc v) = true := by
  have h1 : ∀ a, a < N → ((Nat.pow 2 a).testBit (cd.enc v) = true ↔ v = cd.dec a) := by
    intro a ha
    change (2 ^ a).testBit _ = true ↔ _
    rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm, dec_eq_iff ha]
  cases g with
  | prep x a => rw [Gate.sites, Gate.mask, h1 a hg, Finset.mem_singleton]
  | cx c t =>
    change _ ↔ (Nat.pow 2 c ||| Nat.pow 2 t).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true, h1 c hg.1, h1 t hg.2, Gate.sites, Finset.mem_insert,
      Finset.mem_singleton]
  | m1 x a r => rw [Gate.sites, Gate.mask, h1 a hg.1, Finset.mem_singleton]
  | m2 x a b r =>
    change _ ↔ (Nat.pow 2 a ||| Nat.pow 2 b).testBit _ = true
    rw [Nat.testBit_or, Bool.or_eq_true, h1 a hg.1, h1 b hg.2.1, Gate.sites, Finset.mem_insert,
      Finset.mem_singleton]
  | fix x a m => rw [Gate.sites, Gate.mask, h1 a hg.1, Finset.mem_singleton]

lemma cond_and {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp

lemma ble_succ {a b : ℕ} : Nat.ble (Nat.succ a) b = true ↔ a < b :=
  ⟨fun h => Nat.le_of_ble_eq_true h, fun h => Nat.ble_eq_true_of_le h⟩

omit [Fintype V] in
lemma checkGate_sound {E : ℕ → ℕ → Bool} (hE : ∀ i j, i < N → j < N → E i j = true →
    G.Adj (cd.dec i) (cd.dec j)) {R pm : ℕ} {g : Gate} (h : checkGate E N R pm g = true) :
    g.Legal G cd.dec ∧ g.InRange N R ∧
      (g.isTwo = true → ∀ v ∈ g.sites cd.dec, pm.testBit (cd.enc v) = true) := by
  cases g with
  | prep x a => exact ⟨trivial, ble_succ.mp h, fun h => by simp [Gate.isTwo] at h⟩
  | cx c t =>
    unfold checkGate at h
    simp only [cond_and, ble_succ, bitB_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨hE c t h1 h2 h3, ⟨h1, h2⟩, fun _ v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rwa [cd.enc_dec c h1]
    · rw [Finset.mem_singleton.mp hv]
      rwa [cd.enc_dec t h2]
  | m1 x a r =>
    unfold checkGate at h
    simp only [cond_and, ble_succ] at h
    exact ⟨trivial, h, fun h => by simp [Gate.isTwo] at h⟩
  | m2 x a b r =>
    unfold checkGate at h
    simp only [cond_and, ble_succ, bitB_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨hE a b h1 h2 h4, ⟨h1, h2, h3⟩, fun _ v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rwa [cd.enc_dec a h1]
    · rw [Finset.mem_singleton.mp hv]
      rwa [cd.enc_dec b h2]
  | fix x a m =>
    unfold checkGate at h
    simp only [cond_and, ble_succ, List.all_eq_true] at h
    exact ⟨trivial, h, fun h => by simp [Gate.isTwo] at h⟩

omit [Fintype V] in
lemma checkGates_sound {E : ℕ → ℕ → Bool} (hE : ∀ i j, i < N → j < N → E i j = true →
    G.Adj (cd.dec i) (cd.dec j)) {R pm : ℕ} : ∀ {l : List Gate} {u : ℕ},
    checkGates E N R pm l u = true →
      (∀ g ∈ l, g.Legal G cd.dec ∧ g.InRange N R ∧
        (g.isTwo = true → ∀ v ∈ g.sites cd.dec, pm.testBit (cd.enc v) = true)) ∧
      l.Pairwise (fun g g' => Disjoint (g.sites cd.dec) (g'.sites cd.dec)) ∧
      ∀ g ∈ l, ∀ v ∈ g.sites cd.dec, u.testBit (cd.enc v) = false
  | [], u, _ => by simp
  | g :: l, u, h => by
    unfold checkGates at h
    simp only [cond_and, force_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := checkGate_sound hE h1
    obtain ⟨e2, e3, e4⟩ := checkGates_sound hE h3
    have hbit : ∀ v ∈ g.sites cd.dec, g.mask.testBit (cd.enc v) = true := fun v hv =>
      (mem_sites_iff e1.2.1 v).mp hv
    have hor : ∀ v, (Nat.lor u g.mask).testBit (cd.enc v) =
        (u.testBit (cd.enc v) || g.mask.testBit (cd.enc v)) := fun v => Nat.testBit_or _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g' hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact e1
      · exact e2 g' hg
    · refine List.pairwise_cons.mpr ⟨fun g' hg => ?_, e3⟩
      rw [Finset.disjoint_left]
      intro v hv hv'
      have := e4 g' hg v hv'
      rw [hor, hbit v hv] at this
      simp at this
    · intro g' hg v hv
      rcases List.mem_cons.mp hg with rfl | hg
      · have h4 := congrArg (fun m => m.testBit (cd.enc v)) (Nat.eq_of_beq_eq_true h2)
        change (u &&& g'.mask).testBit _ = Nat.testBit 0 _ at h4
        rw [Nat.testBit_and, hbit v hv, Bool.and_true, Nat.zero_testBit] at h4
        exact h4
      · have := e4 g' hg v hv
        rw [hor, Bool.or_eq_false_iff] at this
        exact this.1

omit [Fintype V] in
lemma prepared_mono {dec : ℕ → V} : ∀ {P : List (List Gate)} {S S' : Finset V}, S ⊆ S' →
    Prepared dec P S → Prepared dec P S'
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, hS, h => ⟨fun g hg hg2 => (h.1 g hg hg2).trans hS,
      prepared_mono (Finset.union_subset_union_left hS) h.2⟩

omit [Fintype V] in
lemma prepAll_bit {E : ℕ → ℕ → Bool} {R q : ℕ} (hr : ∀ {l : List Gate} {u : ℕ},
    checkGates E N R q l u = true → ∀ g ∈ l, g.InRange N R) :
    ∀ (l : List Gate) (pm : ℕ), (∀ g ∈ l, g.InRange N R) → ∀ v : V,
      (prepAll l pm).testBit (cd.enc v) = true →
        pm.testBit (cd.enc v) = true ∨ v ∈ prepSites cd.dec l
  | [], pm, _, v, h => Or.inl h
  | g :: l, pm, hl, v, h => by
    have hl' : ∀ g ∈ l, g.InRange N R := fun g' hg => hl g' (List.mem_cons_of_mem _ hg)
    cases g with
    | prep x a =>
      change (force (Nat.lor pm (Nat.pow 2 a)) fun p => prepAll l p).testBit _ = true at h
      rw [force_eq] at h
      have ha : a < N := hl _ List.mem_cons_self
      rcases prepAll_bit hr l _ hl' v h with h1 | h1
      · change (pm ||| 2 ^ a).testBit _ = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl ((dec_eq_iff ha v).mp h1.symm)))
      · exact Or.inr (Finset.mem_insert.mpr (Or.inr h1))
    | cx c t => exact prepAll_bit hr l pm hl' v h
    | m1 x a r => exact prepAll_bit hr l pm hl' v h
    | m2 x a b r => exact prepAll_bit hr l pm hl' v h
    | fix x a m => exact prepAll_bit hr l pm hl' v h

/-- **Soundness of the legality test.** -/
theorem checkProg_sound {E : ℕ → ℕ → Bool} (hE : ∀ i j, i < N → j < N → E i j = true →
    G.Adj (cd.dec i) (cd.dec j)) {R : ℕ} : ∀ {P : List (List Gate)} {pm : ℕ},
    checkProg E N R P pm = true →
      (∀ l ∈ P, LayerValid G cd.dec l) ∧ (∀ l ∈ P, ∀ g ∈ l, g.InRange N R) ∧
      (∀ l ∈ P, (∀ g ∈ l, g.isMeas = false) ∨ (∀ g ∈ l, g.isFix = false)) ∧
      (∀ l ∈ P, l.isEmpty = false) ∧
      Prepared cd.dec P (Finset.univ.filter fun v => pm.testBit (cd.enc v) = true)
  | [], _, _ => by
    refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> intro l hl <;> simp at hl
  | l :: P, pm, h => by
    unfold checkProg at h
    simp only [cond_and, force_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 : l.isEmpty = false ∧ checkProg E N R P (prepAll l pm) = true := by
      cases h5 : l.isEmpty
      · rw [h5, cond_false] at h3; exact ⟨rfl, h3⟩
      · rw [h5, cond_true] at h3; exact absurd h3 (by simp)
    obtain ⟨e1, e2, -⟩ := checkGates_sound hE h1
    obtain ⟨f1, f2, f3, f4, f5⟩ := checkProg_sound hE h4.2
    have hmix : (∀ g ∈ l, g.isMeas = false) ∨ (∀ g ∈ l, g.isFix = false) := by
      cases h5 : l.all fun g => !g.isMeas
      · rw [h5, cond_false] at h2
        exact Or.inr fun g hg => by simpa using List.all_eq_true.mp h2 g hg
      · exact Or.inl fun g hg => by simpa using List.all_eq_true.mp h5 g hg
    have hall : ∀ {p : List Gate → Prop}, p l → (∀ l' ∈ P, p l') → ∀ l' ∈ l :: P, p l' := by
      intro p hl hP l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact hl
      · exact hP l' hl'
    refine ⟨hall ⟨fun g hg => (e1 g hg).1, e2⟩ f1, hall (fun g hg => (e1 g hg).2.1) f2,
      hall hmix f3, hall h4.1 f4, fun g hg hg2 v hv => ?_, prepared_mono (fun v hv => ?_) f5⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e1 g hg).2.2 hg2 v hv⟩
    · have h6 := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_union]
      rcases prepAll_bit (E := E) (q := pm) (fun h g hg => ((checkGates_sound hE h).1 g hg).2.1)
        l pm (fun g hg => (e1 g hg).2.1) v h6 with h7 | h7
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7⟩)
      · exact Or.inr h7

end Legality

/-! ### Kernels and spans -/

section Kernel

variable {D : Type} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- If the rows of `A` and of `B` are orthogonal and their ranks add up to the length, then `B` spans
the vectors orthogonal to `A`. -/
theorem kernel_span (e : D → ℕ) {n : ℕ} (hcard : Fintype.card D = n) (A B : List ℕ)
    (hab : Module.finrank (ZMod 2) (spanL e A) + Module.finrank (ZMod 2) (spanL e B) = n)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ∑ q, vecOf e x q * vecOf e y q = 0) (g : D → ZMod 2)
    (hg : ∀ x ∈ A, ∑ q, vecOf e x q * g q = 0) : g ∈ spanL e B := by
  let M : Matrix (Fin A.length) D (ZMod 2) := fun i => vecOf e (A.get i)
  have hrank : M.rank = Module.finrank (ZMod 2) (spanL e A) := by
    rw [Matrix.rank_eq_finrank_span_row, spanL_eq_range]
    rfl
  have hker : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) =
      Module.finrank (ZMod 2) (spanL e B) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h2 : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) =
        Module.finrank (ZMod 2) (spanL e A) := hrank
    rw [h2, Module.finrank_fintype_fun_eq_card, hcard] at h1
    omega
  have hmem : ∀ v : D → ZMod 2, v ∈ LinearMap.ker M.mulVecLin ↔
      ∀ x ∈ A, ∑ q, vecOf e x q * v q = 0 := by
    intro v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h x hx
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact congrFun h i
    · intro h
      funext i
      exact h _ (List.get_mem A i)
  have hle : spanL e B ≤ LinearMap.ker M.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hmem _).mpr fun x hx => hAB x hx y hy
  have heq := Submodule.eq_of_le_of_finrank_eq hle hker.symm
  rw [heq]
  exact (hmem g).mpr hg

omit [DecidableEq D] in
/-- Sums over the data qubits as sums over their numbers. -/
lemma sum_range_eq {M : Type*} [AddCommMonoid M] (e : D → ℕ) {n : ℕ} (hinj : Function.Injective e)
    (hlt : ∀ q, e q < n) (he : ∀ i < n, ∃ q, e q = i) (f : ℕ → M) :
    ∑ q, f (e q) = ∑ i ∈ Finset.range n, f i := by
  refine Finset.sum_bij (fun q _ => e q) (fun q _ => Finset.mem_range.mpr (hlt q))
    (fun _ _ _ _ h => hinj h) (fun i hi => ?_) fun _ _ => rfl
  obtain ⟨q, hq⟩ := he i (Finset.mem_range.mp hi)
  exact ⟨q, Finset.mem_univ _, hq⟩

omit [Fintype D] [DecidableEq D] in
lemma bz_vecOf (e : D → ℕ) (m : ℕ) (q : D) : vecOf e m q = bz (m.testBit (e q)) := by
  unfold vecOf bz
  cases m.testBit (e q) <;> simp

end Kernel

/-! ### Data and ancillas -/

section Config

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {pos : D ↪ V}

omit [Fintype V] [DecidableEq D] in
lemma fl_fullCfg {b : V → Bool} (hb : ∀ v, (∀ q, pos q ≠ v) → b v = false) (x : D → Fin 2)
    (a : Anc pos → Fin 2) : fl b (fullCfg pos x a) = fullCfg pos (fl (fun q => b (pos q)) x) a := by
  funext v
  by_cases hv : ∃ q, pos q = v
  · obtain ⟨q, rfl⟩ := hv
    unfold fl
    rw [fullCfg_data, fullCfg_data]
  · push Not at hv
    unfold fl
    rw [hb v hv]
    have e1 := fullCfg_anc pos x a ⟨v, hv⟩
    have e2 := fullCfg_anc pos (fun q => bif b (pos q) then x q + 1 else x q) a ⟨v, hv⟩
    exact e1.trans e2.symm

omit [DecidableEq D] in
lemma dt_fullCfg {b : V → Bool} (x : D → Fin 2) (a : Anc pos → Fin 2)
    (hb : ∀ w : Anc pos, b w.1 = false ∨ a w = 0) :
    dt b (fullCfg pos x a) = dt (fun q => b (pos q)) x := by
  unfold dt
  have h1 : ∑ v ∈ Finset.univ.map pos, (bif b v then bt (fullCfg pos x a v) else 0) =
      ∑ v, bif b v then bt (fullCfg pos x a v) else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hv' : ∀ q, pos q ≠ v := fun q hq => hv (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
    have e1 := fullCfg_anc pos x a ⟨v, hv'⟩
    rcases hb ⟨v, hv'⟩ with h | h
    · change b v = false at h
      rw [h]; rfl
    · change fullCfg pos x a v = _ at e1
      rw [e1, h]
      cases b v <;> rfl
  rw [← h1, Finset.sum_map]
  exact Finset.sum_congr rfl fun q _ => by rw [fullCfg_data]

end Config

/-! ### The main theorem -/

/-- The complete check.  `N` sites, `n` data qubits with the numbers below `n`, `R` registers, `κ`
rows for the bases `gx` and `gz` of the products of `X` and of `Z` that commute with the checks.  The
masks of the `X` checks are in `hx`, with zero in the places of the `Z` checks, and conversely. -/
def runCheck (E : ℕ → ℕ → Bool) (N n R κ W : ℕ) (hx hz regs gx gz : List ℕ) (P : List (List Gate)) :
    Bool :=
  force (pack W n gx 0) fun ax =>
  force (pack W n gz 0) fun az =>
  force (Nat.lor ax (pack W n hx κ)) fun bx =>
  force (Nat.lor az (pack W n hz κ)) fun bz =>
  cond (regs.all fun q => Nat.ble (Nat.succ q) R) (cond (orth W n bx hz) (cond (orth W n bz hx)
    (cond (checkProg E N R P (Nat.pred (Nat.pow 2 n)))
    (force (regT W hx regs κ) fun sx => force (regT W hz regs κ) fun sz =>
      backProg W P bx bz sx sz fun tx tz sx' sz' =>
        cond (Nat.beq sx' 0) (cond (Nat.beq sz' 0) (cond (Nat.beq tx ax)
          (Nat.beq (Nat.mod tz (Nat.pow 2 (Nat.mul W n))) az) false) false) false)
    false) false) false) false

section Main

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The trajectory operators of a circuit do not all vanish. -/
lemma exists_K_ne_zero {G : SimpleGraph V} {pos : D ↪ V} {Rp : Type} (c : HwCircuit G pos Rp) :
    ∃ β, c.K β ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h := Upstream.Corollary39.c39_KK c
  rw [Finset.sum_eq_zero fun β _ => by rw [hcon β, Matrix.mul_zero]] at h
  have := congrFun (congrFun h 0) 0
  simp at this

/-- **Exact extraction circuits from a kernel evaluation.** -/
theorem circuit_of_check (G : SimpleGraph V) (pos : D ↪ V) {N n R κ r : ℕ} (cd : Coding V N)
    (hlt : ∀ q, cd.enc (pos q) < n) (he : ∀ i < n, ∃ q, cd.enc (pos q) = i)
    (E : ℕ → ℕ → Bool) (hE : ∀ i j, i < N → j < N → E i j = true → G.Adj (cd.dec i) (cd.dec j))
    (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (hx hz regs gx gz : List ℕ)
    (hlx : hx.length = r) (hlz : hz.length = r) (hlr : regs.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf (fun q => cd.enc (pos q)) (hx.getD j 0) ∧
      hx.getD j 0 ≠ 0 ∧ hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf (fun q => cd.enc (pos q)) (hz.getD j 0) ∧
      hz.getD j 0 ≠ 0 ∧ hx.getD j 0 = 0)
    (hgx : gx.length ≤ κ) (hgz : gz.length ≤ κ)
    (r12 : Module.finrank (ZMod 2) (spanL (fun q => cd.enc (pos q)) hz) +
      Module.finrank (ZMod 2) (spanL (fun q => cd.enc (pos q)) gx) = n)
    (r34 : Module.finrank (ZMod 2) (spanL (fun q => cd.enc (pos q)) hx) +
      Module.finrank (ZMod 2) (spanL (fun q => cd.enc (pos q)) gz) = n)
    (P : List (List Gate)) (h : runCheck E N n R κ (κ + r) hx hz regs gx gz P = true)
    (σ : Fin r → ZMod 2) :
    (cssCode kind H σ).Commuting ∧ ∃ c : HwCircuit G pos (Fin r → ZMod 2),
      HwCircuit.IsExact (cssCode kind H σ) c ∧ c.AllPrims ProgramGate ∧ CountsPreparation c ∧
      c.depth = P.length ∧ c.T2 = P.countP (fun l => l.any Gate.isTwo) ∧
      c.worstLayersWith QOp.IsCNOT = P.countP (fun l => l.any Gate.isCx) ∧
      ∀ (β : c.FTraj) (a b : ℕ), (∃ l ∈ P, Gate.cx a b ∈ l) →
        Applies {cd.dec a, cd.dec b} c.tree β.2.1 := by
  classical
  set e : D → ℕ := fun q => cd.enc (pos q) with hedef
  set W := κ + r with hW
  have hinj : Function.Injective e := fun q q' h => pos.injective (by
    have := congrArg cd.dec h
    rwa [cd.dec_enc, cd.dec_enc] at this)
  have hcard : Fintype.card D = n := by
    have h1 := sum_range_eq e hinj hlt he fun _ => 1
    simpa using h1
  unfold runCheck at h
  simp only [force_eq, cond_and] at h
  obtain ⟨o0, o1, o2, hprog, hrun⟩ := h
  obtain ⟨v1, v2, v3, v4, v5⟩ := checkProg_sound (cd := cd) hE hprog
  set ax := pack W n gx 0 with hax
  set az := pack W n gz 0 with haz
  -- the bits of the final tables
  have bax : ∀ i < W, ∀ u, ax.testBit (W * u + i) = (decide (u < n) && (gx.getD i 0).testBit u) := by
    intro i hi u
    rw [hax, testBit_pack hi gx 0 (by omega)]; simp
  have baz : ∀ i < W, ∀ u, az.testBit (W * u + i) = (decide (u < n) && (gz.getD i 0).testBit u) := by
    intro i hi u
    rw [haz, testBit_pack hi gz 0 (by omega)]; simp
  have bbx : ∀ i < W, ∀ u, (Nat.lor ax (pack W n hx κ)).testBit (W * u + i) =
      (decide (u < n) && ((gx.getD i 0).testBit u || (decide (κ ≤ i) && (hx.getD (i - κ) 0).testBit u))) := by
    intro i hi u
    rw [lor_bit, bax i hi u, testBit_pack hi hx κ (by omega)]
    cases decide (u < n) <;> simp
  have bbz : ∀ i < W, ∀ u, (Nat.lor az (pack W n hz κ)).testBit (W * u + i) =
      (decide (u < n) && ((gz.getD i 0).testBit u || (decide (κ ≤ i) && (hz.getD (i - κ) 0).testBit u))) := by
    intro i hi u
    rw [lor_bit, baz i hi u, testBit_pack hi hz κ (by omega)]
    cases decide (u < n) <;> simp
  have hgx0 : ∀ i, κ ≤ i → gx.getD i 0 = 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hgz0 : ∀ i, κ ≤ i → gz.getD i 0 = 0 := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  -- orthogonality in terms of vectors
  have horth : ∀ (T m m' : ℕ), (∑ v ∈ Finset.range n, bz (m.testBit v) * bz (T.testBit (W * v + m')) = 0) →
      ∀ y : ℕ, (∀ u, u < n → T.testBit (W * u + m') = y.testBit u) →
        ∑ q, vecOf e m q * vecOf e y q = 0 := by
    intro T m m' hs y hy
    rw [← hs, ← sum_range_eq e hinj hlt he fun v => bz (m.testBit v) * bz (T.testBit (W * v + m'))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [bz_vecOf, bz_vecOf, hy _ (hlt q)]
  have orth1 : ∀ m ∈ hz, ∀ i < W, i < κ → ∑ q, vecOf e m q * vecOf e (gx.getD i 0) q = 0 := by
    intro m hm i hi hik
    refine horth _ m i (orth_sound o1 m hm i hi) _ fun u hu => ?_
    rw [bbx i hi u]
    have : ¬ κ ≤ i := by omega
    simp [hu, this]
  have orth2 : ∀ m ∈ hx, ∀ i < W, i < κ → ∑ q, vecOf e m q * vecOf e (gz.getD i 0) q = 0 := by
    intro m hm i hi hik
    refine horth _ m i (orth_sound o2 m hm i hi) _ fun u hu => ?_
    rw [bbz i hi u]
    have : ¬ κ ≤ i := by omega
    simp [hu, this]
  have orth3 : ∀ m ∈ hz, ∀ j < r, ∑ q, vecOf e m q * vecOf e (hx.getD j 0) q = 0 := by
    intro m hm j hj
    refine horth _ m (κ + j) (orth_sound o1 m hm (κ + j) (by omega)) _ fun u hu => ?_
    rw [bbx (κ + j) (by omega) u, hgx0 _ (by omega)]
    simp [hu]
  have getD_mem : ∀ (l : List ℕ) (j : ℕ), j < l.length → l.getD j 0 ∈ l := by
    intro l j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  have mem_getD : ∀ (l : List ℕ) (m : ℕ), m ∈ l → ∃ j < l.length, l.getD j 0 = m := by
    intro l m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact ⟨j, hj, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have hC : (cssCode kind H σ).Commuting := by
    refine css_commuting _ _ _ fun i j hi hj => ?_
    rw [(hX i hi).1, (hZ j hj).1]
    have h1 := orth3 _ (getD_mem hz j (by omega)) i i.2
    rw [← h1]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  refine ⟨hC, ?_⟩
  -- spans
  have span1 : ∀ g : D → ZMod 2, (∀ j, kind j = true → ∑ q, H j q * g q = 0) → g ∈ spanL e gx := by
    intro g hg
    refine kernel_span e hcard hz gx r12 (fun x hx y hy => ?_) g fun x hx => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_getD gx y hy
      exact orth1 x hx i (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := mem_getD hz x hx
      by_cases h0 : hz.getD j 0 = 0
      · rw [h0, vecOf_zero]; simp
      · have hk : kind ⟨j, by omega⟩ = true := by
          cases hk : kind ⟨j, by omega⟩
          · exact absurd (hX ⟨j, by omega⟩ hk).2.2 h0
          · rfl
        have := hg ⟨j, by omega⟩ hk
        rwa [(hZ ⟨j, by omega⟩ hk).1] at this
  have span2 : ∀ g : D → ZMod 2, (∀ j, kind j = false → ∑ q, H j q * g q = 0) → g ∈ spanL e gz := by
    intro g hg
    refine kernel_span e hcard hx gz r34 (fun x hx y hy => ?_) g fun x hx' => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_getD gz y hy
      exact orth2 x hx i (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := mem_getD hx x hx'
      by_cases h0 : hx.getD j 0 = 0
      · rw [h0, vecOf_zero]; simp
      · have hk : kind ⟨j, by omega⟩ = false := by
          cases hk : kind ⟨j, by omega⟩
          · rfl
          · exact absurd (hZ ⟨j, by omega⟩ hk).2.2 h0
        have := hg ⟨j, by omega⟩ hk
        rwa [(hX ⟨j, by omega⟩ hk).1] at this
  -- the backward pass
  let rep : (ℕ → ZMod 2) → Fin r → ZMod 2 := fun ρ j => ρ (regs.getD j 0) + σ j
  let cx : ℕ → D → Bool := fun i q => ax.testBit (W * e q + i)
  let cz : ℕ → D → Bool := fun i q => az.testBit (W * e q + i)
  obtain ⟨tx, tz, sx, sz, hend, hsound⟩ := backProg_sound (cd := cd) (W := W) (R := R) (rep := rep)
    (ax := cx) (az := cz) P v1 v2 v3 hrun
  simp only [cond_and] at hend
  obtain ⟨w1, w2, w3, w4⟩ := hend
  replace w1 := Nat.eq_of_beq_eq_true w1
  replace w2 := Nat.eq_of_beq_eq_true w2
  replace w3 := Nat.eq_of_beq_eq_true w3
  replace w4 := Nat.eq_of_beq_eq_true w4
  subst w1 w2 w3
  have hanc : ∀ v : V, (∀ q, pos q ≠ v) → n ≤ cd.enc v := by
    intro v hv
    by_contra hlt'
    obtain ⟨q, hq⟩ := he (cd.enc v) (by omega)
    refine hv q ?_
    have := congrArg cd.dec hq
    rwa [cd.dec_enc, cd.dec_enc] at this
  have hsgn0 : ∀ i ρ, sgn W R 0 i ρ = 0 := fun i ρ => by
    unfold sgn
    exact Finset.sum_eq_zero fun r' _ => by simp
  -- the relations at the beginning
  have hinit : Holds cd W R cx cz ax tz 0 0 0 (emb pos) := by
    intro i hi
    constructor
    · rw [hsgn0]
      intro x y
      have h1 : zs 0 = 1 := by simp [zs]
      rw [h1, one_mul]
      unfold emb detM
      refine if_congr ?_ rfl rfl
      have hb : ∀ v, (∀ q, pos q ≠ v) → rowV cd W ax i v = false := by
        intro v hv
        unfold rowV
        rw [bax i hi]
        have := hanc v hv
        simp [show ¬ cd.enc v < n by omega]
      rw [← fl_inj (rowV cd W ax i) (y := fullCfg pos y 0), fl_fullCfg hb]
      rfl
    · rw [hsgn0]
      intro x y hxy
      have hx0 : x = fullCfg pos y 0 := by
        by_contra hne
        exact hxy (if_neg hne)
      rw [hx0, dt_fullCfg y 0 fun w => Or.inr rfl]
      have h1 : (fun q => rowV cd W tz i (pos q)) = cz i := by
        funext q
        change tz.testBit (W * e q + i) = az.testBit (W * e q + i)
        have h2 : W * e q + i < W * n := by
          have : W * (e q + 1) ≤ W * n := Nat.mul_le_mul_left _ (hlt q)
          rw [Nat.mul_add] at this
          omega
        have h3 := congrArg (fun m => m.testBit (W * e q + i)) w4
        change (tz % 2 ^ (W * n)).testBit _ = _ at h3
        rw [Nat.testBit_mod_two_pow, decide_eq_true h2, Bool.true_and] at h3
        exact h3
      rw [h1]
      exact CharTwo.add_self_eq_zero _
  -- the trajectory operators
  let T := progTree G cd.dec rep P v1 0
  have hK : ∀ β : (zeroStart pos T).FTraj, ∃ z : ℂ,
      (zeroStart pos T).K β = z • (cssCode kind H σ).proj ((zeroStart pos T).report β) := by
    intro β
    obtain ⟨ρ', hrep, hfin⟩ := hsound 0 (emb pos) hinit β.2.1
    have hrep' : (zeroStart pos T).report β = rep ρ' := hrep
    rw [hrep']
    -- a row without ancilla support is a relation on the data
    have hvan : ∀ {T' i : ℕ} (hi : i < W) {m : ℕ}, (∀ u, T'.testBit (W * u + i) =
        (decide (u < n) && m.testBit u)) → (∀ v, (∀ q, pos q ≠ v) → rowV cd W T' i v = false) ∧
        (fun q => rowV cd W T' i (pos q)) = mb (vecOf e m) := by
      intro T' i hi m hm
      constructor
      · intro v hv
        unfold rowV
        rw [hm]
        have := hanc v hv
        simp [show ¬ cd.enc v < n by omega]
      · funext q
        unfold rowV
        rw [hm]
        change (decide (e q < n) && m.testBit (e q)) = _
        rw [decide_eq_true (hlt q), Bool.true_and]
        unfold mb vecOf
        cases m.testBit (e q) <;> simp
    have relX : ∀ {i : ℕ} (hi : i < W) {m m' : ℕ} {s : ZMod 2},
        (∀ u, (Nat.lor ax (pack W n hx κ)).testBit (W * u + i) = (decide (u < n) && m.testBit u)) →
        (∀ u, ax.testBit (W * u + i) = (decide (u < n) && m'.testBit u)) →
        sgn W R (regT W hx regs κ) i ρ' = s → ∀ x y, (zeroStart pos T).K β (fl (mb (vecOf e m)) x)
          (fl (mb (vecOf e m')) y) = zs s * (zeroStart pos T).K β x y := by
      intro i hi m m' s h1 h2 h3 x y
      obtain ⟨e1, e2⟩ := hvan hi h1
      have e3 : cx i = mb (vecOf e m') := by
        have := (hvan hi h2).2
        exact this
      have h4 := (hfin i hi).1 (fullCfg pos x β.2.2) y
      rw [h3, fl_fullCfg e1, e2, e3] at h4
      rw [zeroStart_K, zeroStart_K]
      exact h4
    have relZ : ∀ {i : ℕ} (hi : i < W) {m m' : ℕ} {s : ZMod 2},
        (∀ u, (Nat.lor az (pack W n hz κ)).testBit (W * u + i) = (decide (u < n) && m.testBit u)) →
        (∀ u, az.testBit (W * u + i) = (decide (u < n) && m'.testBit u)) →
        sgn W R (regT W hz regs κ) i ρ' = s → ∀ x y, (zeroStart pos T).K β x y ≠ 0 →
          dt (mb (vecOf e m)) x + dt (mb (vecOf e m')) y = s := by
      intro i hi m m' s h1 h2 h3 x y hxy
      obtain ⟨e1, e2⟩ := hvan hi h1
      have e3 : cz i = mb (vecOf e m') := (hvan hi h2).2
      rw [zeroStart_K] at hxy
      have h4 := (hfin i hi).2 (fullCfg pos x β.2.2) y hxy
      rwa [h3, dt_fullCfg x β.2.2 fun w => Or.inl (e1 w.1 w.2), e2, e3] at h4
    have hsg1 : ∀ (hs : List ℕ), hs.length = r → ∀ i < κ, sgn W R (regT W hs regs κ) i ρ' = 0 := by
      intro hs hl i hi
      unfold sgn
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [testBit_regT (by omega) hs regs κ (by omega) (by omega)]
      have : ¬ κ ≤ i := by omega
      simp [this]
    have hsg2 : ∀ (hs : List ℕ), hs.length = r → ∀ j < r, hs.getD j 0 ≠ 0 → regs.getD j 0 < R →
        sgn W R (regT W hs regs κ) (κ + j) ρ' = ρ' (regs.getD j 0) := by
      intro hs hl j hj h0 hR
      unfold sgn
      have h1 : ∀ u, (regT W hs regs κ).testBit (W * u + (κ + j)) = decide (u = regs.getD j 0) := by
        intro u
        rw [testBit_regT (by omega) hs regs κ (by omega) (by omega)]
        have h2 : κ + j - κ = j := by omega
        rw [h2]
        simp only [Nat.le_add_right, decide_true, Bool.true_and, hl, hj, h0, decide_false,
          Bool.not_false]
      simp only [h1]
      rw [Finset.sum_eq_single (regs.getD j 0)]
      · simp
      · intro u _ hu
        rw [decide_eq_false hu, cond_false]
      · intro h
        exact absurd (Finset.mem_range.mpr hR) h
    have hregs : ∀ j < r, regs.getD j 0 < R := fun j hj =>
      ble_succ.mp (List.all_eq_true.mp o0 _ (getD_mem regs j (by omega)))
    have hflip0 : ∀ x : D → Fin 2, fl (mb (vecOf e 0)) x = x := fun x => by
      rw [vecOf_zero]; exact fl_false x
    have hdt0 : ∀ x : D → Fin 2, dt (mb (vecOf e 0)) x = 0 := fun x => by
      rw [vecOf_zero]; exact dt_false x
    refine eq_smul_proj kind H σ hC (rep ρ') _ (fun j hj x y => ?_) (fun j hj x y hxy => ?_)
      (fun g hg => ?_) fun g hg => ?_
    · have h1 := relX (i := κ + j) (by omega) (m := hx.getD j 0) (m' := 0)
        (s := ρ' (regs.getD j 0)) (fun u => by
          rw [bbx _ (by omega), hgx0 _ (by omega), show κ + (j : ℕ) - κ = j by omega]
          simp) (fun u => by rw [bax _ (by omega), hgx0 _ (by omega)])
        (hsg2 hx hlx j j.2 (hX j hj).2.1 (hregs j j.2)) x y
      rw [hflip0] at h1
      rw [(hX j hj).1, h1]
      congr 2
      change _ = ρ' (regs.getD j 0) + σ j + σ j
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · have h1 := relZ (i := κ + j) (by omega) (m := hz.getD j 0) (m' := 0)
        (s := ρ' (regs.getD j 0)) (fun u => by
          rw [bbz _ (by omega), hgz0 _ (by omega), show κ + (j : ℕ) - κ = j by omega]
          simp) (fun u => by rw [baz _ (by omega), hgz0 _ (by omega)])
        (hsg2 hz hlz j j.2 (hZ j hj).2.1 (hregs j j.2)) x y hxy
      rw [hdt0, add_zero] at h1
      rw [(hZ j hj).1, h1]
      change _ = ρ' (regs.getD j 0) + σ j + σ j
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ (span1 g hg)
      · rintro _ ⟨m, hm, rfl⟩ x y
        obtain ⟨i, hi, rfl⟩ := mem_getD gx m hm
        have h1 := relX (i := i) (by omega) (m := gx.getD i 0) (m' := gx.getD i 0) (s := 0)
          (fun u => by
            rw [bbx _ (by omega)]
            have : ¬ κ ≤ i := by omega
            simp [this]) (fun u => bax _ (by omega) u) (hsg1 hx hlx i (by omega)) x y
        rw [h1]
        simp [zs]
      · intro x y
        have h0 : ∀ x : D → Fin 2, fl (mb 0) x = x := fun x => fl_false x
        rw [h0, h0]
      · intro g g' _ _ ih ih' x y
        have h0 : ∀ x : D → Fin 2, fl (mb (g + g')) x = fl (mb g) (fl (mb g') x) := fun x => by
          rw [fl_fl]
          congr 1
          funext q
          exact mb_add g g' q
        rw [h0, h0, ih, ih']
      · intro a g _ ih x y
        rcases zmod2_cases a with rfl | rfl
        · have h0 : ∀ x : D → Fin 2, fl (mb ((0 : ZMod 2) • g)) x = x := fun x => by
            rw [zero_smul]; exact fl_false x
          rw [h0, h0]
        · rw [one_smul]
          exact ih x y
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ (span2 g hg)
      · rintro _ ⟨m, hm, rfl⟩ x y hxy
        obtain ⟨i, hi, rfl⟩ := mem_getD gz m hm
        have h1 := relZ (i := i) (by omega) (m := gz.getD i 0) (m' := gz.getD i 0) (s := 0)
          (fun u => by
            rw [bbz _ (by omega)]
            have : ¬ κ ≤ i := by omega
            simp [this]) (fun u => baz _ (by omega) u) (hsg1 hz hlz i (by omega)) x y hxy
        exact CharTwo.add_eq_zero.mp h1
      · intro x y _
        have h0 : ∀ x : D → Fin 2, dt (mb 0) x = 0 := fun x => dt_false x
        rw [h0, h0]
      · intro g g' _ _ ih ih' x y hxy
        have h0 : ∀ x : D → Fin 2, dt (mb (g + g')) x = dt (mb g) x + dt (mb g') x := fun x => by
          rw [← dt_xor]
          congr 1
          funext q
          exact mb_add g g' q
        rw [h0, h0, ih x y hxy, ih' x y hxy]
      · intro a g _ ih x y hxy
        rcases zmod2_cases a with rfl | rfl
        · have h0 : ∀ x : D → Fin 2, dt (mb ((0 : ZMod 2) • g)) x = 0 := fun x => by
            rw [zero_smul]; exact dt_false x
          rw [h0, h0]
        · rw [one_smul]
          exact ih x y hxy
  obtain ⟨β₀, hβ₀⟩ := exists_K_ne_zero (zeroStart pos T)
  have hsup : ∀ (f : (zeroStart pos T).FTraj → ℕ) (m : ℕ), (∀ β, f β = m) →
      (Finset.univ.filter fun β => (zeroStart pos T).K β ≠ 0).sup f = m := by
    intro f m hf
    refine le_antisymm (Finset.sup_le fun β _ => (hf β).le) ?_
    rw [← hf β₀]
    exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩)
  refine ⟨zeroStart pos T, exact_of_prop _ hC _ hK, ?_, ?_, ?_, ?_, ?_,
    fun (β : (zeroStart pos T).FTraj) a b h => progTree_applies P v1 0 β.2.1 a b h⟩
  · exact progTree_allPrims ProgramGate (fun g ρ hg => hg.programGate ρ) P v1 0
  · refine progTree_preparedFirst P v1 0 _ (prepared_mono (fun v hv => ?_) v5)
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 : cd.enc v < n := by
      by_contra hcon
      rw [Nat.testBit_lt_two_pow] at h1
      · simp at h1
      · change Nat.pred (2 ^ n) < _
        have h3 : 2 ^ n ≤ 2 ^ cd.enc v := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 0 < 2 ^ n := by positivity
        rw [Nat.pred_eq_sub_one]
        omega
    obtain ⟨q, hq⟩ := he _ h2
    refine Finset.mem_map.mpr ⟨q, Finset.mem_univ _, ?_⟩
    have := congrArg cd.dec hq
    rwa [cd.dec_enc, cd.dec_enc] at this
  · unfold HwCircuit.depth
    convert hsup (fun β => (zeroStart pos T).tree.layers β.2.1) _ fun β => ?_
    refine (progTree_layers P v1 0 β.2.1).trans ?_
    rw [List.countP_eq_length]
    intro l hl
    rw [v4 l hl]; rfl
  · unfold HwCircuit.T2 HwCircuit.worstLayersWith
    convert hsup (fun β => (zeroStart pos T).tree.layersWith QOp.IsTwoQubit β.2.1) _ fun β => ?_
    exact progTree_layersWith _ _ (fun g ρ hg => hg.isTwo_iff ρ) P v1 0 β.2.1
  · unfold HwCircuit.worstLayersWith
    convert hsup (fun β => (zeroStart pos T).tree.layersWith QOp.IsCNOT β.2.1) _ fun β => ?_
    exact progTree_layersWith _ _ (fun g ρ hg => hg.isCx_iff ρ) P v1 0 β.2.1

end Main

end C3
