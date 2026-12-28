import C3.New.CutPath
import C3.New.ClauseProof
import C3.New.FastRank
import C3.New.TannerRow

/-!
# Three layers of arbitrary two-qubit operations

The test of Appendix F for a set of data qubits ("window") and the check qubits that are adjacent to
them.  A schedule with three layers assigns to every layer a matching.  The statements `fact l r` say
that a check qubit and a data qubit interact in layer `l`, that a check qubit has no partner in the
window, or that a data qubit is idle.  A cut lemma is a set of such statements that cannot hold together:
for given sets `A` of inputs, `B` of outputs and a side of the tensors of the middle layer, fewer legs
join the two sides than the independent stabilizers require.  `cutLemma` evaluates one of them, and
`refute` combines them to a proof that no schedule is left.

`Window` collects what has to be known about the code and the graph, and `window_excludes` is the
result: every exact circuit has at least four layers with a two-qubit operation.  The window does not
have to be the whole code, so one evaluation serves all patches that contain it.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost
open scoped symmDiff

/-! ### Kernel functions -/

/-- The bit `i` of `m`. -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

lemma tb_eq (m i : ℕ) : tb m i = m.testBit i := by
  unfold tb
  change Nat.beq ((m >>> i) &&& 1) 1 = _
  rw [Nat.testBit, Nat.and_comm]
  have h : 1 &&& (m >>> i) = 0 ∨ 1 &&& (m >>> i) = 1 := by
    rw [Nat.one_and_eq_mod_two]
    omega
  rcases h with h | h <;> rw [h] <;> rfl

/-- The number of ones among the first `n` bits, added to `c`. -/
def pc : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | n + 1, x, c => force (Nat.shiftRight x 1) fun x' =>
      force (Nat.add c (Nat.land x 1)) fun c' => pc n x' c'

lemma pc_eq : ∀ n x c, pc n x c = c + ((Finset.range n).filter fun i => x.testBit i = true).card
  | 0, x, c => by simp [pc]
  | n + 1, x, c => by
    unfold pc
    rw [force_eq, force_eq, pc_eq n]
    have h1 : ((Finset.range (n + 1)).filter fun i => x.testBit i = true).card =
        (if x.testBit 0 = true then 1 else 0) +
          ((Finset.range n).filter fun i => (Nat.shiftRight x 1).testBit i = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Nat.shiftRight x 1).testBit i = x.testBit (i + 1) := by
        change (x >>> 1).testBit i = _
        rw [Nat.testBit_shiftRight, add_comm]
      rw [this]
    rw [h1]
    have h2 : Nat.land x 1 = if x.testBit 0 = true then 1 else 0 := by
      change x &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp
    change c + Nat.land x 1 + _ = _
    rw [h2]
    ring

/-- Read the statements about one layer.  The digits of `u` in base `512` are the numbers of the
statements plus one, and zero ends the list.  `X` is the set of data qubits on the first side and `M` the
set of check qubits on the first side in the middle layer.  The results are the mask of the statements,
the data qubits whose leg along a check qubit does not leave the first side and the check qubits of
which the leg to this layer does not leave the first side. -/
def pass {α : Type} (n q outs X M : ℕ) (f : ℕ → ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → ℕ → α
  | 0, _, m, g, h => f m g h
  | k + 1, u, m, g, h => force (Nat.land u 511) fun d => cond (Nat.beq d 0) (f m g h)
      (force (Nat.pred d) fun r => force (Nat.div r (Nat.succ n)) fun a =>
        force (Nat.mod r (Nat.succ n)) fun i => force (Nat.shiftRight u 9) fun u' =>
        force (Nat.lor m (Nat.pow 2 r)) fun m' =>
        cond (Nat.ble (Nat.succ a) q)
          (cond (Nat.ble (Nat.succ i) n)
            (force (cond (tb M a) (Nat.lor g (Nat.pow 2 i)) g) fun g' =>
              force (cond (tb X i) (Nat.lor h (Nat.pow 2 a)) h) fun h' => pass n q outs X M f k u' m' g' h')
            (force (cond (tb outs a) h (Nat.lor h (Nat.pow 2 a))) fun h' =>
              pass n q outs X M f k u' m' g h'))
          (force (Nat.lor g (Nat.pow 2 i)) fun g' => pass n q outs X M f k u' m' g' h))

/-- The sum of the entries of the list at the bits of `U`. -/
def pick : List ℕ → ℕ → ℕ → ℕ
  | [], _, c => c
  | K :: l, U, c => force (Nat.shiftRight U 1) fun U' =>
      cond (Nat.beq (Nat.land U 1) 1) (force (Nat.xor c K) fun c' => pick l U' c') (pick l U' c)

/-- One cut lemma.  `Ks` is the list of the matrices of overlaps at the single legs, `S` the number of
conditions, `m` the number of shifts and `O` is `ones S m`.  The number `K` contains the sets `A`, `D`, `Q`
and `B` in base `2 ^ 16`: the inputs, the data qubits and check qubits with middle tensor on the first
side, and the outputs.  If the test succeeds, the function continues with the mask of the
statements. -/
def cutLemma {α : Type} (n q outs : ℕ) (Ks : List ℕ) (S m O : ℕ) (u₀ u₁ u₂ K : ℕ) (f : ℕ → α)
    (z : α) : α :=
  force (Nat.land K 65535) fun A => force (Nat.land (Nat.shiftRight K 16) 65535) fun E =>
  force (Nat.land (Nat.shiftRight K 32) 65535) fun Q => force (Nat.shiftRight K 48) fun B =>
  pass n q outs A Q (fun m₀ g₀ h₀ =>
    pass n q outs E Q (fun m₁ g₁ h₁ =>
      pass n q outs B Q (fun m₂ g₂ h₂ =>
        cond (Nat.beq (minus E g₁) 0) (cond (Nat.beq (minus Q h₁) 0)
        (cond (Nat.ble (Nat.succ A) (Nat.pow 2 n))
        (force (pc n (Nat.xor E A) (pc n (minus A g₀) (pc q (minus Q h₀)
          (pc n (Nat.xor E B) (pc n (minus B g₂) (pc q (minus Q h₂) 0)))))) fun c =>
        force (pick Ks (Nat.lor A (Nat.shiftLeft B n)) 0) fun T =>
        cond (Nat.ble (Nat.succ c) (prank S O m T 0))
          (force (Nat.add (Nat.mul q (Nat.succ n)) n) fun L =>
            cond (Nat.ble (Nat.succ (Nat.lor m₀ (Nat.lor m₁ m₂))) (Nat.pow 2 L))
            (f (Nat.lor m₀ (Nat.lor (Nat.shiftLeft m₁ L) (Nat.shiftLeft m₂ (Nat.mul 2 L))))) z) z) z) z) z)
      40 u₂ 0 0 0) 40 u₁ 0 0 0) 40 u₀ 0 0 0

/-! ### One layer -/

section Layer

variable {V : Type} (n q outs : ℕ) (R : V → V → Prop) (ds cs : ℕ → V)

/-- The statement with number `r` about a layer in which the pairs of `R` interact. -/
def fact (r : ℕ) : Prop :=
  if r / (n + 1) < q then
    (if r % (n + 1) < n then R (cs (r / (n + 1))) (ds (r % (n + 1)))
      else ∀ i < n, ¬ R (cs (r / (n + 1))) (ds i))
  else ∀ a < q, ¬ R (cs a) (ds (r % (n + 1)))

/-- The leg of data qubit `i` along a check qubit is absent or ends at a check qubit in `M`. -/
def KnownD (M i : ℕ) : Prop :=
  (∀ a < q, ¬ R (cs a) (ds i)) ∨ ∃ a < q, M.testBit a = true ∧ R (cs a) (ds i)

/-- The leg of check qubit `a` to this layer is absent or ends at a data qubit in `X`. -/
def KnownQ (X a : ℕ) : Prop :=
  (outs.testBit a = false ∧ ∀ i < n, ¬ R (cs a) (ds i)) ∨
    ∃ i < n, X.testBit i = true ∧ R (cs a) (ds i)

lemma testBit_lor_pow (g i j : ℕ) :
    (Nat.lor g (Nat.pow 2 i)).testBit j = (g.testBit j || decide (i = j)) := by
  change (g ||| 2 ^ i).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

lemma pass_spec {α : Type} (X M : ℕ) (f : ℕ → ℕ → ℕ → α) : ∀ (k u m g h : ℕ),
    ((∀ r, m.testBit r = true → fact n q R ds cs r) →
      (∀ i, g.testBit i = true → KnownD q R ds cs M i) ∧
        ∀ a, h.testBit a = true → KnownQ n outs R ds cs X a) →
    ∃ m' g' h', pass n q outs X M f k u m g h = f m' g' h' ∧
      ((∀ r, m'.testBit r = true → fact n q R ds cs r) →
        (∀ i, g'.testBit i = true → KnownD q R ds cs M i) ∧
          ∀ a, h'.testBit a = true → KnownQ n outs R ds cs X a)
  | 0, _, m, g, h, H => ⟨m, g, h, rfl, H⟩
  | k + 1, u, m, g, h, H => by
    unfold pass
    rw [force_eq]
    cases h0 : Nat.beq (Nat.land u 511) 0
    · rw [cond_false]
      simp only [force_eq]
      set r := Nat.pred (Nat.land u 511) with hr
      have hm : (∀ x, (Nat.lor m (Nat.pow 2 r)).testBit x = true → fact n q R ds cs x) →
          (∀ x, m.testBit x = true → fact n q R ds cs x) ∧ fact n q R ds cs r := fun h1 =>
        ⟨fun x hx => h1 x (by rw [testBit_lor_pow, hx, Bool.true_or]),
          h1 r (by rw [testBit_lor_pow]; simp)⟩
      have hadd : ∀ (P : ℕ → Prop) (b : Bool) (g i : ℕ), (∀ j, g.testBit j = true → P j) →
          (b = true → P i) → ∀ j, (cond b (Nat.lor g (Nat.pow 2 i)) g).testBit j = true → P j := by
        intro P b g i h1 h2 j hj
        cases b
        · exact h1 j hj
        · rw [cond_true, testBit_lor_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
          rcases hj with hj | rfl
          · exact h1 j hj
          · exact h2 rfl
      have hble : ∀ a b : ℕ, Nat.ble (Nat.succ a) b = decide (a < b) := fun a b => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact (iff_of_eq Nat.ble_eq).trans Nat.succ_le_iff
      rw [hble, hble]
      change ∃ m' g' h', (cond (decide (r / (n + 1) < q)) _ _ : α) = _ ∧ _
      by_cases ha : r / (n + 1) < q
      · rw [decide_eq_true ha, cond_true]
        change ∃ m' g' h', (cond (decide (r % (n + 1) < n)) _ _ : α) = _ ∧ _
        by_cases hi : r % (n + 1) < n
        · rw [decide_eq_true hi, cond_true]
          refine pass_spec X M f k _ _ _ _ fun h1 => ?_
          obtain ⟨h2, h3⟩ := hm h1
          have h4 : R (cs (r / (n + 1))) (ds (r % (n + 1))) := by
            unfold fact at h3
            rwa [if_pos ha, if_pos hi] at h3
          refine ⟨hadd (KnownD q R ds cs M) _ g _ (H h2).1 fun h5 => ?_,
            hadd (KnownQ n outs R ds cs X) _ h _ (H h2).2 fun h5 => ?_⟩
          · rw [tb_eq] at h5
            exact Or.inr ⟨_, ha, h5, h4⟩
          · rw [tb_eq] at h5
            exact Or.inr ⟨_, hi, h5, h4⟩
        · rw [decide_eq_false hi, cond_false]
          refine pass_spec X M f k _ _ _ _ fun h1 => ?_
          obtain ⟨h2, h3⟩ := hm h1
          have h4 : ∀ i < n, ¬ R (cs (r / (n + 1))) (ds i) := by
            unfold fact at h3
            rwa [if_pos ha, if_neg hi] at h3
          refine ⟨(H h2).1, ?_⟩
          have h6 : (cond (tb outs (r / (n + 1))) h (Nat.lor h (Nat.pow 2 (r / (n + 1))))) =
              cond (!tb outs (r / (n + 1))) (Nat.lor h (Nat.pow 2 (r / (n + 1)))) h := by
            cases tb outs (r / (n + 1)) <;> rfl
          change ∀ a, (cond (tb outs (r / (n + 1))) h
            (Nat.lor h (Nat.pow 2 (r / (n + 1))))).testBit a = true → _
          rw [h6]
          refine hadd (KnownQ n outs R ds cs X) _ h _ (H h2).2 fun h5 => ?_
          rw [tb_eq, Bool.not_eq_true'] at h5
          exact Or.inl ⟨h5, h4⟩
      · rw [decide_eq_false ha, cond_false]
        refine pass_spec X M f k _ _ _ _ fun h1 => ?_
        obtain ⟨h2, h3⟩ := hm h1
        have h4 : ∀ a < q, ¬ R (cs a) (ds (r % (n + 1))) := by
          unfold fact at h3
          rwa [if_neg ha] at h3
        exact ⟨hadd (KnownD q R ds cs M) true g _ (H h2).1 fun _ => Or.inl h4, (H h2).2⟩
    · exact ⟨m, g, h, rfl, H⟩

end Layer

/-! ### The two sides of the network -/

section Sides

variable {V : Type} [DecidableEq V] (n q outs : ℕ) (R : V → V → Prop) (ds cs : ℕ → V)

/-- The data sites with a bit in `X`. -/
def dSet (X : ℕ) : Finset V := ((Finset.range n).filter fun i => X.testBit i = true).image ds

lemma mem_dSet {X : ℕ} {v : V} : v ∈ dSet n ds X ↔ ∃ i < n, X.testBit i = true ∧ v = ds i := by
  unfold dSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i, h1, h2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i, ⟨h1, h2⟩, rfl⟩

/-- The first side at a layer whose data legs in `X` are on this side.  A check qubit is on the side of
its partner, and on the side of its middle tensor if it has no partner. -/
noncomputable def sideAt (X M : ℕ) : Finset V := by
  classical
  exact dSet n ds X ∪ ((Finset.range q).filter fun a =>
    (∃ i < n, X.testBit i = true ∧ R (cs a) (ds i)) ∨ (M.testBit a = true ∧ ∀ w, ¬ R (cs a) w)).image cs

/-- The first side in the middle layer. -/
def sideMid (E M : ℕ) : Finset V := dSet n ds E ∪ dSet q cs M

lemma mem_sideAt {X M : ℕ} {v : V} : v ∈ sideAt n q R ds cs X M ↔
    (∃ i < n, X.testBit i = true ∧ v = ds i) ∨ ∃ a < q, v = cs a ∧
      ((∃ i < n, X.testBit i = true ∧ R (cs a) (ds i)) ∨ (M.testBit a = true ∧ ∀ w, ¬ R (cs a) w)) := by
  classical
  unfold sideAt
  rw [Finset.mem_union, mem_dSet]
  refine or_congr Iff.rfl ?_
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, h1, rfl, h2⟩
  · rintro ⟨a, h1, rfl, h2⟩
    exact ⟨a, ⟨h1, h2⟩, rfl⟩

/-- What the test uses about the pairs of one layer. -/
structure Matching (G : SimpleGraph V) (R : V → V → Prop) : Prop where
  symm : ∀ u v, R u v → R v u
  adj : ∀ u v, R u v → u ≠ v → G.Adj u v
  unique : ∀ u v w, R u v → R u w → u ≠ v → u ≠ w → v = w
  partner : ∀ u v, R u v → ∃ w, w ≠ u ∧ R u w

/-- The sites of the window in the graph.  All neighbors of the data qubits of the window are check
qubits of the window, and all neighbors of a check qubit that is not in `outs` are data qubits of the
window. -/
structure Sites (G : SimpleGraph V) (n q outs : ℕ) (sup : List ℕ) (ds cs : ℕ → V) : Prop where
  data_inj : ∀ i < n, ∀ i' < n, ds i = ds i' → i = i'
  check_inj : ∀ a < q, ∀ a' < q, cs a = cs a' → a = a'
  ne : ∀ i < n, ∀ a, ds i ≠ cs a
  data_adj : ∀ i < n, ∀ w, G.Adj (ds i) w → ∃ a < q, w = cs a
  check_adj : ∀ a < q, outs.testBit a = false → ∀ w, G.Adj (cs a) w → ∃ i < n, w = ds i
  support : ∀ a < q, ∀ i < n, G.Adj (cs a) (ds i) → (sup.getD a 0).testBit i = true

variable {n q outs R ds cs} {G : SimpleGraph V} {sup : List ℕ}

omit [DecidableEq V] in
lemma Matching.data_partner (hR : Matching G R) (hS : Sites G n q outs sup ds cs) {i : ℕ} (hi : i < n)
    {v : V} (h : R (ds i) v) (hne : ds i ≠ v) : ∃ a < q, v = cs a ∧ R (cs a) (ds i) := by
  obtain ⟨a, ha, rfl⟩ := hS.data_adj i hi v (hR.adj _ _ h hne)
  exact ⟨a, ha, rfl, hR.symm _ _ h⟩

/-- No operation of the layer joins the two sides. -/
lemma sideAt_closed (hR : Matching G R) (hS : Sites G n q outs sup ds cs) (X M : ℕ) {u v : V}
    (h : R u v) (hu : u ∈ sideAt n q R ds cs X M) : v ∈ sideAt n q R ds cs X M := by
  by_cases huv : u = v
  · exact huv ▸ hu
  rw [mem_sideAt] at hu ⊢
  rcases hu with ⟨i, hi, hX, rfl⟩ | ⟨a, ha, rfl, ⟨i, hi, hX, h1⟩ | ⟨-, h1⟩⟩
  · obtain ⟨a, ha, rfl, h1⟩ := hR.data_partner hS hi h huv
    exact Or.inr ⟨a, ha, rfl, Or.inl ⟨i, hi, hX, h1⟩⟩
  · exact Or.inl ⟨i, hi, hX, hR.unique _ _ _ h h1 huv (hS.ne i hi a).symm⟩
  · exact absurd h (h1 v)

lemma sideAt_iff (hR : Matching G R) (hS : Sites G n q outs sup ds cs) (X M : ℕ) {u v : V}
    (h : R u v) : u ∈ sideAt n q R ds cs X M ↔ v ∈ sideAt n q R ds cs X M :=
  ⟨sideAt_closed hR hS X M h, sideAt_closed hR hS X M (hR.symm _ _ h)⟩

/-- No operation of the middle layer joins the two sides if the partners are known. -/
lemma sideMid_closed (hR : Matching G R) (hS : Sites G n q outs sup ds cs) {E M : ℕ}
    (hE : ∀ i < n, E.testBit i = true → KnownD q R ds cs M i)
    (hM : ∀ a < q, M.testBit a = true → KnownQ n outs R ds cs E a) {u v : V}
    (h : R u v) (hu : u ∈ sideMid n q ds cs E M) : v ∈ sideMid n q ds cs E M := by
  by_cases huv : u = v
  · exact huv ▸ hu
  unfold sideMid at hu ⊢
  rw [Finset.mem_union, mem_dSet, mem_dSet] at hu ⊢
  rcases hu with ⟨i, hi, hX, rfl⟩ | ⟨a, ha, hX, rfl⟩
  · obtain ⟨a, ha, rfl, h1⟩ := hR.data_partner hS hi h huv
    rcases hE i hi hX with h2 | ⟨a', ha', h2, h3⟩
    · exact absurd h1 (h2 a ha)
    · have h4 := hR.unique _ _ _ (hR.symm _ _ h1) (hR.symm _ _ h3) (hS.ne i hi a) (hS.ne i hi a')
      exact Or.inr ⟨a', ha', h2, h4⟩
  · rcases hM a ha hX with ⟨h2, h3⟩ | ⟨i, hi, h2, h3⟩
    · obtain ⟨i, hi, rfl⟩ := hS.check_adj a ha h2 v (hR.adj _ _ h huv)
      exact absurd h (h3 i hi)
    · exact Or.inl ⟨i, hi, h2, hR.unique _ _ _ h h3 huv (hS.ne i hi a).symm⟩

lemma sideMid_iff (hR : Matching G R) (hS : Sites G n q outs sup ds cs) {E M : ℕ}
    (hE : ∀ i < n, E.testBit i = true → KnownD q R ds cs M i)
    (hM : ∀ a < q, M.testBit a = true → KnownQ n outs R ds cs E a) {u v : V} (h : R u v) :
    u ∈ sideMid n q ds cs E M ↔ v ∈ sideMid n q ds cs E M :=
  ⟨sideMid_closed hR hS hE hM h, sideMid_closed hR hS hE hM (hR.symm _ _ h)⟩

/-- **The number of legs between a layer and the middle layer.** -/
lemma card_sides (hR : Matching G R) (hS : Sites G n q outs sup ds cs) {X E M g h : ℕ}
    (hg : ∀ i, g.testBit i = true → KnownD q R ds cs M i)
    (hh : ∀ a, h.testBit a = true → KnownQ n outs R ds cs X a) (z : ℕ) :
    (sideMid n q ds cs E M ∆ sideAt n q R ds cs X M).card + z ≤
      pc n (Nat.xor E X) (pc n (minus X g) (pc q (minus M h) z)) := by
  classical
  rw [pc_eq, pc_eq, pc_eq]
  let p : ℕ → V := fun i => if h : ∃ a < q, R (cs a) (ds i) then cs h.choose else ds i
  have hsub : sideMid n q ds cs E M ∆ sideAt n q R ds cs X M ⊆
      dSet n ds (Nat.xor E X) ∪ (((Finset.range n).filter fun i => (minus X g).testBit i = true).image p ∪
        dSet q cs (minus M h)) := by
    intro v hv
    have hx : ∀ i, (Nat.xor E X).testBit i = (E.testBit i ^^ X.testBit i) := fun i =>
      Nat.testBit_xor E X i
    rw [Finset.mem_symmDiff, mem_sideAt] at hv
    unfold sideMid at hv
    rw [Finset.mem_union, mem_dSet, mem_dSet] at hv
    rw [Finset.mem_union, Finset.mem_union, mem_dSet, mem_dSet]
    rcases hv with ⟨⟨i, hi, hE, rfl⟩ | ⟨a, ha, hM, rfl⟩, h2⟩ | ⟨⟨i, hi, hX, rfl⟩ | ⟨a, ha, rfl, h1⟩, h2⟩
    · refine Or.inl ⟨i, hi, ?_, rfl⟩
      rw [hx, hE]
      cases h3 : X.testBit i
      · rfl
      · exact absurd (Or.inl ⟨i, hi, h3, rfl⟩) h2
    · refine Or.inr (Or.inr ⟨a, ha, ?_, rfl⟩)
      rw [testBit_minus, hM, Bool.true_and, Bool.not_eq_true']
      refine Bool.eq_false_iff.mpr fun h3 => h2 (Or.inr ⟨a, ha, rfl, ?_⟩)
      rcases hh a h3 with ⟨h4, h5⟩ | h4
      · refine Or.inr ⟨hM, fun w hw => ?_⟩
        obtain ⟨w', hw1, hw2⟩ := hR.partner _ _ hw
        obtain ⟨i, hi, rfl⟩ := hS.check_adj a ha h4 w' (hR.adj _ _ hw2 (Ne.symm hw1))
        exact h5 i hi hw2
      · exact Or.inl h4
    · refine Or.inl ⟨i, hi, ?_, rfl⟩
      rw [hx, hX]
      cases h3 : E.testBit i
      · rfl
      · exact absurd (Or.inl ⟨i, hi, h3, rfl⟩) h2
    · have hM : M.testBit a = false := Bool.eq_false_iff.mpr fun h3 => h2 (Or.inr ⟨a, ha, h3, rfl⟩)
      rcases h1 with ⟨i, hi, hX, h3⟩ | ⟨h3, -⟩
      · refine Or.inr (Or.inl ?_)
        have uniq : ∀ a' < q, R (cs a') (ds i) → cs a' = cs a := fun a' _ h4 =>
          hR.unique _ _ _ (hR.symm _ _ h4) (hR.symm _ _ h3) (hS.ne i hi a') (hS.ne i hi a)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, ?_⟩
        · rw [testBit_minus, hX, Bool.true_and, Bool.not_eq_true']
          refine Bool.eq_false_iff.mpr fun h4 => ?_
          rcases hg i h4 with h5 | ⟨a', ha', h5, h6⟩
          · exact h5 a ha h3
          · have h7 := hS.check_inj a' ha' a ha (uniq a' ha' h6)
            rw [h7, hM] at h5
            exact absurd h5 (by simp)
        · have h4 : ∃ a < q, R (cs a) (ds i) := ⟨a, ha, h3⟩
          change (if h : ∃ a < q, R (cs a) (ds i) then cs h.choose else ds i) = cs a
          rw [dif_pos h4]
          exact uniq _ h4.choose_spec.1 h4.choose_spec.2
      · rw [hM] at h3
        exact absurd h3 (by simp)
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 : (dSet n ds (Nat.xor E X)).card ≤ _ := Finset.card_image_le
  have h3 : (dSet q cs (minus M h)).card ≤ _ := Finset.card_image_le
  have h4 : (((Finset.range n).filter fun i => (minus X g).testBit i = true).image p).card ≤ _ :=
    Finset.card_image_le
  omega

end Sides

/-! ### Overlaps on the selected legs -/

section Overlaps

lemma testBit_pick (b : ℕ) : ∀ (l : List ℕ) (U c : ℕ), bz ((pick l U c).testBit b) =
    bz (c.testBit b) + ∑ x ∈ Finset.range l.length, bz (U.testBit x) * bz ((l.getD x 0).testBit b)
  | [], U, c => by simp [pick]
  | K :: l, U, c => by
    have hU : ∀ x, (Nat.shiftRight U 1).testBit x = U.testBit (x + 1) := fun x => by
      change (U >>> 1).testBit x = _
      rw [Nat.testBit_shiftRight, add_comm]
    have h0 : Nat.beq (Nat.land U 1) 1 = U.testBit 0 := by
      have := tb_eq U 0
      unfold tb at this
      rwa [show Nat.shiftRight U 0 = U from rfl] at this
    unfold pick
    rw [force_eq, h0, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    cases h1 : U.testBit 0
    · rw [cond_false, testBit_pick b l]
      simp only [hU]
      simp [bz]
    · rw [cond_true, force_eq, testBit_pick b l]
      have h2 : (Nat.xor c K).testBit b = (c.testBit b ^^ K.testBit b) := Nat.testBit_xor c K b
      rw [h2, bz_xor]
      simp only [hU]
      rw [show bz true = 1 from rfl, one_mul]
      ring

/-- The matrices of overlaps at the single legs: the entry at the shift `a` and the condition `b` is one
at leg `x` if both contain `x`. -/
def legTable (n : ℕ) (mx mz : List ℕ) : List ℕ :=
  (List.range (2 * n)).map fun x => packR mz.length (mx.map fun a =>
    cond (tb a x) (maskOf (fun j => tb (mz.getD j 0) x) mz.length) 0)

lemma testBit_legTable (n : ℕ) (mx mz : List ℕ) {x : ℕ} (hx : x < 2 * n) {i : ℕ} (hi : i < mx.length)
    {j : ℕ} (hj : j < mz.length) : ((legTable n mx mz).getD x 0).testBit (mz.length * i + j) =
      ((mx.getD i 0).testBit x && (mz.getD j 0).testBit x) := by
  have h1 : (legTable n mx mz).getD x 0 = packR mz.length (mx.map fun a =>
      cond (tb a x) (maskOf (fun j => tb (mz.getD j 0) x) mz.length) 0) := by
    unfold legTable
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
    rfl
  have h2 := testBit_rowOf mz.length ((legTable n mx mz).getD x 0) i j
  rw [decide_eq_true hj, Bool.true_and] at h2
  rw [← h2, h1, rowOf_packR, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  have h3 : (mx.map fun a => cond (tb a x) (maskOf (fun j => tb (mz.getD j 0) x) mz.length) 0).getD i 0 =
      cond (tb (mx.getD i 0) x) (maskOf (fun j => tb (mz.getD j 0) x) mz.length) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl
  rw [h3, tb_eq]
  cases (mx.getD i 0).testBit x
  · rw [cond_false, Nat.zero_testBit, Bool.false_and]
  · rw [cond_true, testBit_maskOf, decide_eq_true hj, Bool.true_and, tb_eq, Bool.true_and]

/-- **A family of shifts that the conditions detect.**  The rank that the kernel computes is the size of
such a family. -/
lemma exists_detected (n : ℕ) (mx mz : List ℕ) (hS : 0 < mz.length) (U : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → Fin mx.length),
      Fintype.card κ = prank mz.length (ones mz.length mx.length) mx.length
        (pick (legTable n mx mz) U 0) 0 ∧
      ∀ a : κ → ZMod 2, a ≠ 0 → ∃ j : Fin mz.length, ∑ k, a k *
        ∑ x ∈ Finset.range (2 * n), bz (U.testBit x) * (bz ((mx.getD (t k) 0).testBit x) *
          bz ((mz.getD j 0).testBit x)) ≠ 0 := by
  classical
  set T := pick (legTable n mx mz) U 0 with hT
  let e : Fin mz.length → ℕ := Fin.val
  have h1 : prank mz.length (ones mz.length mx.length) mx.length T 0 =
      Module.finrank (ZMod 2) (rowSpan e mz.length T mx.length) := by
    rw [prank_eq e (fun q hq => ⟨⟨q, hq⟩, rfl⟩) _ _ _ (ones_step hS _), zero_add]
  obtain ⟨κ, t, hinj, hspan, hind⟩ := exists_linearIndependent' (ZMod 2)
    (fun i : Fin mx.length => vecOf e (rowOf mz.length T i))
  have hfin : Finite κ := Finite.of_injective t hinj
  let _ : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, t, ?_, fun a ha => ?_⟩
  · rw [h1, ← finrank_span_eq_card hind, hspan]
    rfl
  by_contra hc
  push Not at hc
  refine ha (funext fun k => ?_)
  refine Fintype.linearIndependent_iff.mp hind a (funext fun j => ?_) k
  rw [Finset.sum_apply, Pi.zero_apply, ← hc j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  change (if (rowOf mz.length T (t k)).testBit j.1 = true then (1 : ZMod 2) else 0) = _
  rw [testBit_rowOf, decide_eq_true j.2, Bool.true_and]
  have h3 : (if T.testBit (mz.length * (t k).1 + j.1) = true then (1 : ZMod 2) else 0) =
      bz (T.testBit (mz.length * (t k).1 + j.1)) := by
    cases T.testBit (mz.length * (t k).1 + j.1) <;> rfl
  rw [h3, hT, testBit_pick, Nat.zero_testBit]
  have h2 : (legTable n mx mz).length = 2 * n := by simp [legTable]
  rw [h2]
  change (0 : ZMod 2) + _ = _
  rw [zero_add]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [testBit_legTable n mx mz (Finset.mem_range.mp hx) (t k).2 j.2, bz_and]

end Overlaps

/-! ### The pairs of a layer of a branch -/

section Pairs

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : Type}

omit [Fintype V] in
lemma layerPair_matching (L : GLayer V (HwLocal G)) : Matching G (LayerPair L) where
  symm := fun u v ⟨i, h1, h2, h3⟩ => ⟨i, h1, h3, h2⟩
  adj := by
    rintro u v ⟨i, h1, h2, h3⟩ huv
    rcases L.prim_ok i with h4 | ⟨a, b, hab, h4⟩
    · exact absurd (h4.symm.trans h1) (by norm_num)
    · rw [h4, Finset.mem_insert, Finset.mem_singleton] at h2 h3
      rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
      · exact absurd rfl huv
      · exact hab
      · exact hab.symm
      · exact absurd rfl huv
  unique := by
    rintro u v w ⟨i, h1, h2, h3⟩ ⟨j, h4, h5, h6⟩ huv huw
    have hij : i = j := by
      by_contra hij
      exact Finset.disjoint_left.mp (L.disj i j hij) h2 h5
    subst hij
    by_contra hvw
    have h7 : ({u, v, w} : Finset V) ⊆ (L.prim i).sites := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h2
      · exact h3
      · exact h6
    have h8 := Finset.card_le_card h7
    rw [Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩, h1] at h8
    omega
  partner := by
    rintro u v ⟨i, h1, h2, -⟩
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by rw [h1]; norm_num) u
    exact ⟨w, hne, i, h1, h2, hw⟩

/-- The two-qubit operations of one layer of a branch form a matching of the graph. -/
lemma pairAt_matching : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj) (l : ℕ),
    Matching G (pairAt t β l)
  | GTree.stop _, _, _ => ⟨fun _ _ h => h, fun _ _ h => h.elim, fun _ _ _ h => h.elim,
      fun _ _ h => h.elim⟩
  | GTree.step L next, ⟨o, a, β⟩, l => by
    by_cases h2 : ∃ i, (L.prim i).IsTwoQubit
    · cases l with
      | zero =>
        have h : pairAt (GTree.step L next) ⟨o, a, β⟩ 0 = LayerPair L := by
          funext u v
          simp only [pairAt]
          rw [if_pos h2]
        rw [h]
        exact layerPair_matching L
      | succ l =>
        have h : pairAt (GTree.step L next) ⟨o, a, β⟩ (l + 1) = pairAt (next o) β l := by
          funext u v
          simp only [pairAt]
          rw [if_pos h2]
        rw [h]
        exact pairAt_matching (next o) β l
    · have h : pairAt (GTree.step L next) ⟨o, a, β⟩ l = pairAt (next o) β l := by
        funext u v
        simp only [pairAt]
        rw [if_neg h2]
      rw [h]
      exact pairAt_matching (next o) β l
  | GTree.coin _ _ _ next, ⟨i, β⟩, l => pairAt_matching (next i) β l

end Pairs

/-! ### One cut lemma -/

section CutLemma

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)

/-- The masks in `mx` are shifts and those in `mz` are linear conditions, restricted to the `2 n` legs of
the data qubits `dq 0, …, dq (n-1)`.  The bits below `n` are input legs and the next `n` bits are output
legs. -/
structure Detects (n : ℕ) (mx mz : List ℕ) (dq : ℕ → D) : Prop where
  shift : ∀ i < mx.length, ∃ u v, Shift kind H σ u v ∧ ∀ x < n,
    v (dq x) = bz ((mx.getD i 0).testBit x) ∧ u (dq x) = bz ((mx.getD i 0).testBit (n + x))
  parity : ∀ j < mz.length, ∃ h h', Parity kind H σ h h' ∧ ∀ x < n,
    h' (dq x) = bz ((mz.getD j 0).testBit x) ∧ h (dq x) = bz ((mz.getD j 0).testBit (n + x))

variable {n q outs : ℕ} {sup : List ℕ} {dq : ℕ → D} {cs : ℕ → V}

omit [Fintype V] [DecidableEq D] in
lemma sum_dataIn (hS : Sites G n q outs sup (fun i => pos (dq i)) cs) (hcs : ∀ a d, pos d ≠ cs a)
    (R : V → V → Prop) (X M : ℕ) (F : D → ZMod 2) :
    ∑ d ∈ dataIn pos (sideAt n q R (fun i => pos (dq i)) cs X M), F d =
      ∑ x ∈ Finset.range n, bz (X.testBit x) * F (dq x) := by
  classical
  have h1 : dataIn pos (sideAt n q R (fun i => pos (dq i)) cs X M) =
      ((Finset.range n).filter fun i => X.testBit i = true).image dq := by
    ext d
    unfold dataIn
    rw [Finset.mem_filter, mem_sideAt, Finset.mem_image]
    constructor
    · rintro ⟨-, ⟨i, hi, hX, h⟩ | ⟨a, -, h, -⟩⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hX⟩, (pos.injective h).symm⟩
      · exact absurd h (hcs a d)
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨Finset.mem_univ _, Or.inl ⟨i, hi.1, hi.2, rfl⟩⟩
  rw [h1, Finset.sum_image, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun x _ => ?_
    cases X.testBit x <;> simp [bz]
  · intro i hi i' hi' h
    exact hS.data_inj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) i'
      (Finset.mem_range.mp (Finset.mem_filter.mp hi').1) (congrArg pos h)

/-- **A cut that three layers cannot serve.** -/
lemma cut_absurd (hC : (cssCode kind H σ).Commuting)
    (c : HwCircuit G pos (Fin (cssCode kind H σ).r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    (hS : Sites G n q outs sup (fun i => pos (dq i)) cs) (hcs : ∀ a d, pos d ≠ cs a) {mx mz : List ℕ}
    (hdet : Detects kind H σ n mx mz dq) (hmz : 0 < mz.length) {A E Q B g₀ h₀ g₁ h₁ g₂ h₂ : ℕ}
    (hg₀ : ∀ i, g₀.testBit i = true →
      KnownD q (pairAt c.tree β.2.1 0) (fun i => pos (dq i)) cs Q i)
    (hh₀ : ∀ a, h₀.testBit a = true →
      KnownQ n outs (pairAt c.tree β.2.1 0) (fun i => pos (dq i)) cs A a)
    (hg₁ : ∀ i, g₁.testBit i = true →
      KnownD q (pairAt c.tree β.2.1 1) (fun i => pos (dq i)) cs Q i)
    (hh₁ : ∀ a, h₁.testBit a = true →
      KnownQ n outs (pairAt c.tree β.2.1 1) (fun i => pos (dq i)) cs E a)
    (hg₂ : ∀ i, g₂.testBit i = true →
      KnownD q (pairAt c.tree β.2.1 2) (fun i => pos (dq i)) cs Q i)
    (hh₂ : ∀ a, h₂.testBit a = true →
      KnownQ n outs (pairAt c.tree β.2.1 2) (fun i => pos (dq i)) cs B a)
    (hE : minus E g₁ = 0) (hQ : minus Q h₁ = 0) (hA : A < 2 ^ n)
    (hlt : pc n (Nat.xor E A) (pc n (minus A g₀) (pc q (minus Q h₀)
      (pc n (Nat.xor E B) (pc n (minus B g₂) (pc q (minus Q h₂) 0))))) <
      prank mz.length (ones mz.length mx.length) mx.length
        (pick (legTable n mx mz) (Nat.lor A (Nat.shiftLeft B n)) 0) 0) : False := by
  classical
  set ds : ℕ → V := fun i => pos (dq i) with hds
  have hM : ∀ l, Matching G (pairAt c.tree β.2.1 l) := pairAt_matching c.tree β.2.1
  have hsub : ∀ {a b : ℕ}, minus a b = 0 → ∀ i, a.testBit i = true → b.testBit i = true := by
    intro a b h i hi
    have h1 := testBit_minus a b i
    rw [h, Nat.zero_testBit, hi, Bool.true_and] at h1
    simpa using h1.symm
  let U : ℕ → Finset V := fun l => match l with
    | 0 => sideAt n q (pairAt c.tree β.2.1 0) ds cs A Q
    | 1 => sideMid n q ds cs E Q
    | _ + 2 => sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q
  let U' : ℕ → Finset V := fun l => if l ≤ 2 then U l else U 2
  have hUU : ∀ l u v, pairAt c.tree β.2.1 l u v → l ≤ 2 → (u ∈ U l ↔ v ∈ U l) := by
    intro l u v h hl
    match l, hl with
    | 0, _ => exact sideAt_iff (hM 0) hS A Q h
    | 1, _ =>
      exact sideMid_iff (hM 1) hS (fun i _ hi => hg₁ i (hsub hE i hi))
        (fun a _ ha => hh₁ a (hsub hQ a ha)) h
    | 2, _ => exact sideAt_iff (hM 2) hS B Q h
  have hlay : ∀ l u v, pairAt c.tree β.2.1 l u v → l < 3 := by
    have key : ∀ (t : GTree V (HwLocal G) (Fin (cssCode kind H σ).r → ZMod 2)) (β : t.Traj) (l : ℕ)
        (u v : V), pairAt t β l u v → l < t.layersWith QOp.IsTwoQubit β := by
      intro t
      induction t with
      | stop r => intro _ _ _ _ h; exact h.elim
      | step L next ih =>
        rintro ⟨o, a, β⟩ l u v h
        simp only [pairAt] at h
        simp only [GTree.layersWith]
        by_cases h2 : ∃ i, (L.prim i).IsTwoQubit
        · rw [if_pos h2] at h
          rw [if_pos h2]
          cases l with
          | zero => omega
          | succ l =>
            have := ih o β l u v h
            omega
        · rw [if_neg h2] at h
          rw [if_neg h2, zero_add]
          exact ih o β l u v h
      | coin n p hp next ih =>
        rintro ⟨i, β⟩ l u v h
        exact ih i β l u v h
    intro l u v h
    exact (key c.tree β.2.1 l u v h).trans_le hN
  choose! u v hsh hbit using hdet.shift
  choose! h h' hpar hbit' using hdet.parity
  obtain ⟨κ, _, t, hcard, hd⟩ := exists_detected n mx mz hmz (Nat.lor A (Nat.shiftLeft B n))
  have hb := cut_path_bound kind H σ hC c hex β hβ U' 3 hN
    (fun l u v h => by
      have hl := hlay l u v h
      have : U' l = U l := if_pos (by omega)
      rw [this]
      exact hUU l u v h (by omega))
    (fun k : κ => u (t k)) (fun k => v (t k)) (fun j : Fin mz.length => h j) (fun j => h' j)
    (fun k => hsh _ (t k).2) (fun j => hpar _ j.2) (fun a ha => by
      obtain ⟨j, hj⟩ := hd a ha
      refine ⟨j, fun h0 => hj ?_⟩
      rw [← h0]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have e1 : U' 3 = sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q := if_neg (by omega)
      have e2 : U' 0 = sideAt n q (pairAt c.tree β.2.1 0) ds cs A Q := if_pos (by omega)
      rw [e1, e2, sum_dataIn hS hcs, sum_dataIn hS hcs, two_mul, Finset.sum_range_add, add_comm]
      have hbits : ∀ x < n, (Nat.lor A (Nat.shiftLeft B n)).testBit x = A.testBit x ∧
          (Nat.lor A (Nat.shiftLeft B n)).testBit (n + x) = B.testBit x := by
        intro x hx
        have e3 : ∀ y, (Nat.lor A (Nat.shiftLeft B n)).testBit y =
            (A.testBit y || (decide (y ≥ n) && B.testBit (y - n))) := fun y => by
          change (A ||| B <<< n).testBit y = _
          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        rw [e3, e3]
        constructor
        · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
        · rw [Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
            Bool.false_or, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [(hbits x hx').2, (hbit _ (t k).2 x hx').2, (hbit' _ j.2 x hx').2]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [(hbits x hx').1, (hbit _ (t k).2 x hx').1, (hbit' _ j.2 x hx').1])
  have h1 := card_sides (hM 2) hS (E := E) (X := B) hg₂ hh₂ 0
  have h2 := card_sides (hM 0) hS (E := E) (X := A) hg₀ hh₀
    (pc n (Nat.xor E B) (pc n (minus B g₂) (pc q (minus Q h₂) 0)))
  have h3 : ∑ l ∈ Finset.range 3, (U' (l + 1) ∆ U' l).card =
      (sideMid n q ds cs E Q ∆ sideAt n q (pairAt c.tree β.2.1 0) ds cs A Q).card +
      (sideMid n q ds cs E Q ∆ sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q).card := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have e0 : U' 0 = sideAt n q (pairAt c.tree β.2.1 0) ds cs A Q := if_pos (by omega)
    have e1 : U' (0 + 1) = sideMid n q ds cs E Q := if_pos (by omega)
    have e2 : U' (1 + 1) = sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q := if_pos (by omega)
    have e3 : U' (2 + 1) = sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q := if_neg (by omega)
    rw [e0, e1, e2, e3, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, add_zero,
      symmDiff_comm (sideAt n q (pairAt c.tree β.2.1 2) ds cs B Q)]
  rw [hcard, h3] at hb
  omega

end CutLemma

/-! ### The clauses of a window -/

section Clauses

variable {V : Type} (n q : ℕ) (R : ℕ → V → V → Prop) (ds cs : ℕ → V)

/-- The number of statements about one layer. -/
def layerSize (n q : ℕ) : ℕ := q * (n + 1) + n

/-- The statement with number `k`: the quotient by `layerSize` is the layer. -/
def stmt (k : ℕ) : Prop := fact n q (R (k / layerSize n q)) ds cs (k % layerSize n q)

lemma stmt_eq (l : ℕ) {r : ℕ} (hr : r < layerSize n q) :
    stmt n q R ds cs (layerSize n q * l + r) ↔ fact n q (R l) ds cs r := by
  unfold stmt
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, add_zero]

/-- Every check qubit has a partner in its support or no partner in the window. -/
def coverCheck' (n q : ℕ) (sup : List ℕ) (l a : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.lor (sup.getD a 0) (Nat.pow 2 n)) (Nat.add (Nat.mul (layerSize n q) l) (Nat.mul a (Nat.succ n)))

/-- The statements that say which check qubit acts on data qubit `i`, or that none does. -/
def dataMask (n i : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], p, m => Nat.lor m (Nat.pow 2 p)
  | s :: l, p, m => dataMask n i l (Nat.add p (Nat.succ n)) (cond (tb s i) (Nat.lor m (Nat.pow 2 p)) m)

lemma testBit_dataMask (i : ℕ) : ∀ (l : List ℕ) (p m : ℕ),
    (∀ k, m.testBit k = true → (dataMask n i l p m).testBit k = true) ∧
    (dataMask n i l p m).testBit (p + l.length * (n + 1)) = true ∧
    ∀ a < l.length, (l.getD a 0).testBit i = true →
      (dataMask n i l p m).testBit (p + a * (n + 1)) = true
  | [], p, m => by
    refine ⟨fun k hk => ?_, ?_, fun a ha => absurd ha (by simp)⟩
    · unfold dataMask
      rw [testBit_lor_pow, hk, Bool.true_or]
    · unfold dataMask
      rw [testBit_lor_pow]
      simp
  | s :: l, p, m => by
    obtain ⟨h1, h2, h3⟩ := testBit_dataMask i l (Nat.add p (Nat.succ n))
      (cond (tb s i) (Nat.lor m (Nat.pow 2 p)) m)
    unfold dataMask
    have h4 : ∀ a, Nat.add p (Nat.succ n) + a * (n + 1) = p + (a + 1) * (n + 1) := fun a => by
      change p + (n + 1) + a * (n + 1) = _
      ring
    refine ⟨fun k hk => h1 k ?_, ?_, fun a ha hs => ?_⟩
    · cases tb s i
      · exact hk
      · rw [cond_true, testBit_lor_pow, hk, Bool.true_or]
    · rw [List.length_cons, ← h4]
      exact h2
    · cases a with
      | zero =>
        refine h1 _ ?_
        rw [List.getD_cons_zero] at hs
        rw [tb_eq, hs, cond_true, testBit_lor_pow]
        simp
      | succ a =>
        rw [← h4]
        rw [List.length_cons] at ha
        rw [List.getD_cons_succ] at hs
        exact h3 a (by omega) hs

/-- Two statements about one layer that exclude each other: two partners of one site, or a partner of a
site without partner. -/
def conflict (n q k k' : ℕ) : Bool :=
  let L := layerSize n q
  let r := k % L
  let r' := k' % L
  Nat.beq (k / L) (k' / L) && !Nat.beq r r' &&
    ((Nat.beq (r / (n + 1)) (r' / (n + 1)) && Nat.ble (r / (n + 1) + 1) q) ||
      (Nat.beq (r % (n + 1)) (r' % (n + 1)) && Nat.ble (r % (n + 1) + 1) n))

variable {n q R ds cs} {G : SimpleGraph V} {outs : ℕ} {sup : List ℕ} (hR : ∀ l, Matching G (R l))
  (hS : Sites G n q outs sup ds cs)

include hR hS in
lemma sat_check {l a : ℕ} (ha : a < q) : Sat (stmt n q R ds cs) (coverCheck' n q sup l a) 0 := by
  have hbit : ∀ i, (coverCheck' n q sup l a).testBit (layerSize n q * l + (a * (n + 1) + i)) =
      ((sup.getD a 0).testBit i || decide (n = i)) := fun i => by
    have h1 : (coverCheck' n q sup l a) =
        (Nat.lor (sup.getD a 0) (Nat.pow 2 n)) <<< (layerSize n q * l + a * (n + 1)) := rfl
    rw [h1, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, ← testBit_lor_pow]
    congr 1
    omega
  have hlt : ∀ i ≤ n, a * (n + 1) + i < layerSize n q := fun i hi => by
    unfold layerSize
    have : (a + 1) * (n + 1) ≤ q * (n + 1) := Nat.mul_le_mul_right _ ha
    have h2 : (a + 1) * (n + 1) = a * (n + 1) + (n + 1) := by ring
    omega
  have hdiv : ∀ i ≤ n, (a * (n + 1) + i) / (n + 1) = a ∧ (a * (n + 1) + i) % (n + 1) = i := fun i hi => by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, rfl⟩
  by_cases h : ∃ i < n, R l (cs a) (ds i)
  · obtain ⟨i, hi, h1⟩ := h
    refine Or.inl ⟨_, ?_, (stmt_eq n q R ds cs l (hlt i hi.le)).mpr ?_⟩
    · rw [hbit, hS.support a ha i hi ((hR l).adj _ _ h1 (hS.ne i hi a).symm), Bool.true_or]
    · unfold fact
      rw [(hdiv i hi.le).1, (hdiv i hi.le).2, if_pos ha, if_pos hi]
      exact h1
  · push Not at h
    refine Or.inl ⟨_, ?_, (stmt_eq n q R ds cs l (hlt n le_rfl)).mpr ?_⟩
    · rw [hbit]
      simp
    · unfold fact
      rw [(hdiv n le_rfl).1, (hdiv n le_rfl).2, if_pos ha, if_neg (lt_irrefl n)]
      exact h

include hR hS in
lemma sat_data (hq : sup.length = q) {l i : ℕ} (hi : i < n) :
    Sat (stmt n q R ds cs) (Nat.shiftLeft (dataMask n i sup i 0) (Nat.mul (layerSize n q) l)) 0 := by
  obtain ⟨-, h2, h3⟩ := testBit_dataMask n i sup i 0
  have hbit : ∀ r, (Nat.shiftLeft (dataMask n i sup i 0) (Nat.mul (layerSize n q) l)).testBit
      (layerSize n q * l + r) = (dataMask n i sup i 0).testBit r := fun r => by
    change ((dataMask n i sup i 0) <<< (layerSize n q * l)).testBit _ = _
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]
  have hdiv : ∀ a, (i + a * (n + 1)) / (n + 1) = a ∧ (i + a * (n + 1)) % (n + 1) = i := fun a => by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega), zero_add]
    exact ⟨rfl, rfl⟩
  have hlt : ∀ a ≤ q, i + a * (n + 1) < layerSize n q := fun a ha => by
    unfold layerSize
    have := Nat.mul_le_mul_right (n + 1) ha
    omega
  by_cases h : ∃ a < q, R l (cs a) (ds i)
  · obtain ⟨a, ha, h1⟩ := h
    refine Or.inl ⟨_, (hbit _).trans (h3 a (hq ▸ ha) ?_), (stmt_eq n q R ds cs l (hlt a ha.le)).mpr ?_⟩
    · exact hS.support a ha i hi ((hR l).adj _ _ h1 (hS.ne i hi a).symm)
    · unfold fact
      rw [(hdiv a).1, (hdiv a).2, if_pos ha, if_pos hi]
      exact h1
  · push Not at h
    rw [hq] at h2
    refine Or.inl ⟨_, (hbit _).trans h2, (stmt_eq n q R ds cs l (hlt q le_rfl)).mpr ?_⟩
    unfold fact
    rw [(hdiv q).1, (hdiv q).2, if_neg (lt_irrefl q)]
    exact h

include hR hS in
lemma sat_conflict {k k' : ℕ} (h : conflict n q k k' = true) :
    Sat (stmt n q R ds cs) 0 (Nat.lor (Nat.pow 2 k) (Nat.pow 2 k')) := by
  have hbits : (Nat.lor (Nat.pow 2 k) (Nat.pow 2 k')).testBit k = true ∧
      (Nat.lor (Nat.pow 2 k) (Nat.pow 2 k')).testBit k' = true := by
    constructor <;> rw [testBit_lor_pow] <;> simp
  by_contra hc
  unfold Sat at hc
  push Not at hc
  have h1 := hc.2 k hbits.1
  have h2 := hc.2 k' hbits.2
  unfold conflict at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨h3, h4⟩, h5⟩ := h
  have h3' := Nat.eq_of_beq_eq_true h3
  have h4' : k % layerSize n q ≠ k' % layerSize n q := Nat.ne_of_beq_eq_false h4
  unfold stmt at h1 h2
  rw [← h3'] at h2
  set l := k / layerSize n q
  have hL : 0 < layerSize n q := by
    unfold layerSize
    rcases h5 with ⟨-, h6⟩ | ⟨-, h6⟩
    · have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_of_ble_eq_true h6)
      exact Nat.add_pos_left (Nat.mul_pos hq (Nat.succ_pos n)) n
    · have := Nat.le_of_ble_eq_true h6
      omega
  have hlt := Nat.mod_lt k hL
  have hlt' := Nat.mod_lt k' hL
  set r := k % layerSize n q
  set r' := k' % layerSize n q
  have e1 := Nat.div_add_mod r (n + 1)
  have e2 := Nat.div_add_mod r' (n + 1)
  have m1 : r % (n + 1) < n + 1 := Nat.mod_lt r (Nat.succ_pos n)
  have m2 : r' % (n + 1) < n + 1 := Nat.mod_lt r' (Nat.succ_pos n)
  unfold fact at h1 h2
  rcases h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
  · have h6' := Nat.eq_of_beq_eq_true h6
    have h7' : r / (n + 1) < q := Nat.le_of_ble_eq_true h7
    rw [if_pos h7'] at h1
    rw [← h6', if_pos h7'] at h2
    have hne : r % (n + 1) ≠ r' % (n + 1) := fun h8 => h4' (by rw [← e1, ← e2, h6', h8])
    by_cases hi : r % (n + 1) < n
    · rw [if_pos hi] at h1
      by_cases hi' : r' % (n + 1) < n
      · rw [if_pos hi'] at h2
        exact hne (hS.data_inj _ hi _ hi' ((hR l).unique _ _ _ h1 h2 (hS.ne _ hi _).symm
          (hS.ne _ hi' _).symm))
      · rw [if_neg hi'] at h2
        exact h2 _ hi h1
    · rw [if_neg hi] at h1
      by_cases hi' : r' % (n + 1) < n
      · rw [if_pos hi'] at h2
        exact h1 _ hi' h2
      · omega
  · have h6' := Nat.eq_of_beq_eq_true h6
    have h7' := Nat.le_of_ble_eq_true h7
    have hi : r % (n + 1) < n := by omega
    have hne : r / (n + 1) ≠ r' / (n + 1) := fun h8 => h4' (by rw [← e1, ← e2, h6', h8])
    rw [if_pos hi] at h1
    rw [← h6', if_pos hi] at h2
    by_cases ha : r / (n + 1) < q
    · rw [if_pos ha] at h1
      by_cases ha' : r' / (n + 1) < q
      · rw [if_pos ha'] at h2
        exact hne (hS.check_inj _ ha _ ha' ((hR l).unique _ _ _ ((hR l).symm _ _ h1)
          ((hR l).symm _ _ h2) (hS.ne _ hi _) (hS.ne _ hi _)))
      · rw [if_neg ha'] at h2
        exact h2 _ ha h1
    · by_cases ha' : r' / (n + 1) < q
      · rw [if_neg ha] at h1
        rw [if_pos ha'] at h2
        exact h1 _ ha' h2
      · have big : ∀ x, x < layerSize n q → x / (n + 1) ≤ q := fun x hx => by
          unfold layerSize at hx
          rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
          have : (q + 1) * (n + 1) = q * (n + 1) + (n + 1) := by ring
          change x < (q + 1) * (n + 1)
          omega
        have b1 := big r hlt
        have b2 := big r' hlt'
        omega

end Clauses

/-! ### The evaluation of a window -/

section Evaluation

/-- Add the clauses for check qubits (`t = 0`) and data qubits (`t = 1`) in layer `l`. -/
def addCovers (n q : ℕ) (sup : List ℕ) (f : Store → ℕ → Bool) : List (ℕ × ℕ × ℕ) → Store → ℕ → Bool
  | [], S, k => f S k
  | (t, l, a) :: L, S, k => cond (Nat.beq t 0)
      (cond (Nat.ble (Nat.succ a) q) (force (coverCheck' n q sup l a) fun p =>
        S.put p 0 k fun S' => force (Nat.succ k) fun k' => addCovers n q sup f L S' k') false)
      (cond (Nat.ble (Nat.succ a) n)
        (force (Nat.shiftLeft (dataMask n a sup a 0) (Nat.mul (layerSize n q) l)) fun p =>
          S.put p 0 k fun S' => force (Nat.succ k) fun k' => addCovers n q sup f L S' k') false)

/-- Add the clauses for pairs of statements that exclude each other. -/
def addConflicts (n q : ℕ) (f : Store → ℕ → Bool) : List (ℕ × ℕ) → Store → ℕ → Bool
  | [], S, k => f S k
  | (a, b) :: L, S, k => cond (conflict n q a b)
      (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun m =>
        S.put 0 m k fun S' => force (Nat.succ k) fun k' => addConflicts n q f L S' k') false

/-- Add the cut lemmas. -/
def addCuts (n q outs : ℕ) (Ks : List ℕ) (S m O : ℕ) (f : Store → ℕ → Bool) :
    List (ℕ × ℕ × ℕ × ℕ) → Store → ℕ → Bool
  | [], T, k => f T k
  | (u₀, u₁, u₂, K) :: L, T, k => cutLemma n q outs Ks S m O u₀ u₁ u₂ K (fun p =>
      T.put 0 p k fun T' => force (Nat.succ k) fun k' => addCuts n q outs Ks S m O f L T' k') false

/-- The evaluation: all clauses are collected and refuted. -/
def excludes (n q outs : ℕ) (sup mx mz Ks : List ℕ) (covers : List (ℕ × ℕ × ℕ))
    (conflicts : List (ℕ × ℕ)) (cuts : List (ℕ × ℕ × ℕ × ℕ)) (steps : List (ℕ × ℕ × ℕ)) : Bool :=
  addCovers n q sup (addConflicts n q (addCuts n q outs Ks mz.length mx.length
    (ones mz.length mx.length) (fun S k => refute steps S k) cuts) conflicts) covers .nil 0

section Generic

variable {h : ℕ → Prop} {n q : ℕ} {sup : List ℕ}

lemma addCovers_sound (h0 : ∀ l, ∀ a < q, Sat h (coverCheck' n q sup l a) 0)
    (h1 : ∀ l, ∀ i < n, Sat h (Nat.shiftLeft (dataMask n i sup i 0) (Nat.mul (layerSize n q) l)) 0)
    {f : Store → ℕ → Bool} (hf : ∀ S k, S.Good h → f S k = true → False) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (S : Store) (k : ℕ), S.Good h → addCovers n q sup f L S k = true → False
  | [], S, k, hS, e => hf S k hS e
  | (t, l, a) :: L, S, k, hS, e => by
    unfold addCovers at e
    cases e0 : Nat.beq t 0
    · rw [e0, cond_false, cond_and, force_eq] at e
      obtain ⟨S', h2, h3⟩ := Store.put_good (h1 l a (Nat.le_of_ble_eq_true e.1)) S k
        (fun S' => force (Nat.succ k) fun k' => addCovers n q sup f L S' k') hS
      have e2 := h3.symm.trans e.2
      rw [force_eq] at e2
      exact addCovers_sound h0 h1 hf L S' _ h2 e2
    · rw [e0, cond_true, cond_and, force_eq] at e
      obtain ⟨S', h2, h3⟩ := Store.put_good (h0 l a (Nat.le_of_ble_eq_true e.1)) S k
        (fun S' => force (Nat.succ k) fun k' => addCovers n q sup f L S' k') hS
      have e2 := h3.symm.trans e.2
      rw [force_eq] at e2
      exact addCovers_sound h0 h1 hf L S' _ h2 e2

lemma addConflicts_sound (h0 : ∀ a b, conflict n q a b = true →
      Sat h 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)))
    {f : Store → ℕ → Bool} (hf : ∀ S k, S.Good h → f S k = true → False) :
    ∀ (L : List (ℕ × ℕ)) (S : Store) (k : ℕ), S.Good h → addConflicts n q f L S k = true → False
  | [], S, k, hS, e => hf S k hS e
  | (a, b) :: L, S, k, hS, e => by
    unfold addConflicts at e
    rw [cond_and, force_eq] at e
    obtain ⟨S', h2, h3⟩ := Store.put_good (h0 a b e.1) S k
      (fun S' => force (Nat.succ k) fun k' => addConflicts n q f L S' k') hS
    have e2 := h3.symm.trans e.2
    rw [force_eq] at e2
    exact addConflicts_sound h0 hf L S' _ h2 e2

lemma addCuts_sound {outs : ℕ} {Ks : List ℕ} {s m O : ℕ}
    (h0 : ∀ u₀ u₁ u₂ K (g : ℕ → Bool), cutLemma n q outs Ks s m O u₀ u₁ u₂ K g false = true →
      ∃ p, Sat h 0 p ∧ g p = true)
    {f : Store → ℕ → Bool} (hf : ∀ S k, S.Good h → f S k = true → False) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (S : Store) (k : ℕ), S.Good h →
      addCuts n q outs Ks s m O f L S k = true → False
  | [], S, k, hS, e => hf S k hS e
  | (u₀, u₁, u₂, K) :: L, S, k, hS, e => by
    unfold addCuts at e
    obtain ⟨p, h1, h2⟩ := h0 u₀ u₁ u₂ K _ e
    obtain ⟨S', h3, h4⟩ := Store.put_good h1 S k
      (fun T' => force (Nat.succ k) fun k' => addCuts n q outs Ks s m O f L T' k') hS
    have e2 := h4.symm.trans h2
    rw [force_eq] at e2
    exact addCuts_sound h0 hf L S' _ h3 e2

end Generic

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2)
  {n q outs : ℕ} {sup : List ℕ} {dq : ℕ → D} {cs : ℕ → V}

/-- A successful evaluation of a cut lemma gives a clause that holds for every branch with at most three
layers of two-qubit operations. -/
lemma cutLemma_sound (hC : (cssCode kind H σ).Commuting)
    (c : HwCircuit G pos (Fin (cssCode kind H σ).r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    (hS : Sites G n q outs sup (fun i => pos (dq i)) cs) (hcs : ∀ a d, pos d ≠ cs a) {mx mz : List ℕ}
    (hdet : Detects kind H σ n mx mz dq) (hmz : 0 < mz.length) (u₀ u₁ u₂ K : ℕ) (g : ℕ → Bool)
    (e : cutLemma n q outs (legTable n mx mz) mz.length mx.length (ones mz.length mx.length)
      u₀ u₁ u₂ K g false = true) :
    ∃ p, Sat (stmt n q (pairAt c.tree β.2.1) (fun i => pos (dq i)) cs) 0 p ∧ g p = true := by
  have init : ∀ (l X M : ℕ), (∀ r, (0 : ℕ).testBit r = true →
      fact n q (pairAt c.tree β.2.1 l) (fun i => pos (dq i)) cs r) →
      (∀ i, (0 : ℕ).testBit i = true →
        KnownD q (pairAt c.tree β.2.1 l) (fun i => pos (dq i)) cs M i) ∧
      ∀ a, (0 : ℕ).testBit a = true →
        KnownQ n outs (pairAt c.tree β.2.1 l) (fun i => pos (dq i)) cs X a := by
    intro l X M _
    constructor <;> intro i hi <;> rw [Nat.zero_testBit] at hi <;> exact absurd hi (by simp)
  unfold cutLemma at e
  simp only [force_eq] at e
  set A := Nat.land K 65535
  set E := Nat.land (Nat.shiftRight K 16) 65535
  set Q := Nat.land (Nat.shiftRight K 32) 65535
  set B := Nat.shiftRight K 48
  obtain ⟨m₀, g₀, h₀, e₀, i₀⟩ := pass_spec n q outs (pairAt c.tree β.2.1 0) (fun i => pos (dq i)) cs
    A Q _ 40 u₀ 0 0 0 (init 0 A Q)
  rw [e₀] at e
  obtain ⟨m₁, g₁, h₁, e₁, i₁⟩ := pass_spec n q outs (pairAt c.tree β.2.1 1) (fun i => pos (dq i)) cs
    E Q _ 40 u₁ 0 0 0 (init 1 E Q)
  rw [e₁] at e
  obtain ⟨m₂, g₂, h₂, e₂, i₂⟩ := pass_spec n q outs (pairAt c.tree β.2.1 2) (fun i => pos (dq i)) cs
    B Q _ 40 u₂ 0 0 0 (init 2 B Q)
  rw [e₂] at e
  clear e₀ e₁ e₂
  rw [cond_and, cond_and, cond_and, cond_and, cond_and] at e
  obtain ⟨t₁, t₂, t₃, t₄, t₅, e⟩ := e
  refine ⟨_, ?_, e⟩
  by_contra hc
  unfold Sat at hc
  push Not at hc
  have hL : Nat.lor m₀ (Nat.lor m₁ m₂) < 2 ^ layerSize n q := Nat.le_of_ble_eq_true t₅
  have hor : ∀ x y r : ℕ, (Nat.lor x y).testBit r = (x.testBit r || y.testBit r) := fun x y r =>
    Nat.testBit_or x y r
  have hbig : ∀ r, layerSize n q ≤ r →
      m₀.testBit r = false ∧ m₁.testBit r = false ∧ m₂.testBit r = false := fun r hr => by
    have h1 := Nat.testBit_lt_two_pow (hL.trans_le (Nat.pow_le_pow_right (by norm_num) hr))
    rw [hor, hor, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h1
    exact h1
  have hshift : ∀ x s r : ℕ, (Nat.shiftLeft x s).testBit (s + r) = x.testBit r := fun x s r => by
    change (x <<< s).testBit _ = _
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]
  have hall := hc.2
  have hr : ∀ {r}, r < layerSize n q ∨ layerSize n q ≤ r := fun {r} => lt_or_ge _ _
  have f₀ : ∀ r, m₀.testBit r = true → fact n q (pairAt c.tree β.2.1 0) (fun i => pos (dq i)) cs r := by
    intro r h
    have h1 : r < layerSize n q := by
      by_contra h2
      rw [(hbig r (not_lt.mp h2)).1] at h
      exact absurd h (by simp)
    rw [← stmt_eq n q (pairAt c.tree β.2.1) (fun i => pos (dq i)) cs 0 h1, mul_zero, zero_add]
    refine hall r ?_
    rw [hor, h, Bool.true_or]
  have f₁ : ∀ r, m₁.testBit r = true → fact n q (pairAt c.tree β.2.1 1) (fun i => pos (dq i)) cs r := by
    intro r h
    have h1 : r < layerSize n q := by
      by_contra h2
      rw [(hbig r (not_lt.mp h2)).2.1] at h
      exact absurd h (by simp)
    rw [← stmt_eq n q (pairAt c.tree β.2.1) (fun i => pos (dq i)) cs 1 h1, mul_one]
    refine hall _ ?_
    rw [hor, hor]
    have : (Nat.shiftLeft m₁ (Nat.add (Nat.mul q (Nat.succ n)) n)).testBit (layerSize n q + r) = true :=
      (hshift m₁ _ r).trans h
    rw [this, Bool.true_or, Bool.or_true]
  have f₂ : ∀ r, m₂.testBit r = true → fact n q (pairAt c.tree β.2.1 2) (fun i => pos (dq i)) cs r := by
    intro r h
    have h1 : r < layerSize n q := by
      by_contra h2
      rw [(hbig r (not_lt.mp h2)).2.2] at h
      exact absurd h (by simp)
    rw [← stmt_eq n q (pairAt c.tree β.2.1) (fun i => pos (dq i)) cs 2 h1, mul_comm]
    refine hall _ ?_
    rw [hor, hor]
    have : (Nat.shiftLeft m₂ (Nat.mul 2 (Nat.add (Nat.mul q (Nat.succ n)) n))).testBit
        (2 * layerSize n q + r) = true := (hshift m₂ _ r).trans h
    rw [this, Bool.or_true, Bool.or_true]
  exact cut_absurd kind H σ hC c hex β hβ hN hS hcs hdet hmz (i₀ f₀).1 (i₀ f₀).2 (i₁ f₁).1 (i₁ f₁).2
    (i₂ f₂).1 (i₂ f₂).2 (Nat.eq_of_beq_eq_true t₁) (Nat.eq_of_beq_eq_true t₂)
    (Nat.le_of_ble_eq_true t₃) (Nat.le_of_ble_eq_true t₄)

/-- **Three layers are excluded.**  If the evaluation for a window succeeds, a branch of nonzero
operator has at least four layers with a two-qubit operation. -/
theorem four_le_layers (hC : (cssCode kind H σ).Commuting)
    (c : HwCircuit G pos (Fin (cssCode kind H σ).r → ZMod 2)) (hex : c.IsExact (cssCode kind H σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0)
    (hS : Sites G n q outs sup (fun i => pos (dq i)) cs) (hcs : ∀ a d, pos d ≠ cs a) {mx mz : List ℕ}
    (hdet : Detects kind H σ n mx mz dq) (hmz : 0 < mz.length) (hq : sup.length = q)
    {covers : List (ℕ × ℕ × ℕ)} {conflicts : List (ℕ × ℕ)} {cuts : List (ℕ × ℕ × ℕ × ℕ)}
    {steps : List (ℕ × ℕ × ℕ)}
    (e : excludes n q outs sup mx mz (legTable n mx mz) covers conflicts cuts steps = true) :
    4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 := by
  by_contra hN
  have hN' : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3 := by omega
  have hR := pairAt_matching (G := G) c.tree β.2.1
  exact addCovers_sound (h := stmt n q (pairAt c.tree β.2.1) (fun i => pos (dq i)) cs)
    (fun l a ha => sat_check hR hS ha) (fun l i hi => sat_data hR hS hq hi)
    (addConflicts_sound (fun a b => sat_conflict hR hS)
      (addCuts_sound (cutLemma_sound kind H σ hC c hex β hβ hN' hS hcs hdet hmz)
        (fun S k hS' => refute_sound steps S k hS') cuts) conflicts) covers .nil 0 trivial e

end Evaluation

end C3
