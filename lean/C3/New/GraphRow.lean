import C3.New.TannerRow

/-!
# Rows on other graphs and rows for codes with a formula

`graph_row` is the row theorem for a graph with any numbering of its sites, a Boolean edge function
and a routine that runs over the edges.  `tanner_row_of` is the row theorem on the Tanner graph for a
code whose checks are given by a formula, with one comparison of the formula and the masks.

`splitGraph` attaches two ancilla sites to every vertex of a graph and replaces each edge by an edge
between two of these ancilla sites.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section General

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- **A row on a general graph from kernel evaluations.** -/
theorem graph_row (G : SimpleGraph V) (pos : D ↪ V) {N n R κ r : ℕ} (cd : Coding V N) (hn : 0 < n)
    (hlt : ∀ q, cd.enc (pos q) < n) (he : ∀ i < n, ∃ q, cd.enc (pos q) = i)
    (hG : AncillaEdges G pos) (E : ℕ → ℕ → Bool)
    (hE : ∀ i j, i < N → j < N → E i j = true → G.Adj (cd.dec i) (cd.dec j))
    (kind : Fin r → Bool) (H : Fin r → D → ZMod 2) (hx hz regs gx gz : List ℕ)
    (hlx : hx.length = r) (hlz : hz.length = r) (hlr : regs.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf (fun q => cd.enc (pos q)) (hx.getD j 0) ∧
      hx.getD j 0 ≠ 0 ∧ hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf (fun q => cd.enc (pos q)) (hz.getD j 0) ∧
      hz.getD j 0 ≠ 0 ∧ hx.getD j 0 = 0)
    (hgx : gx.length ≤ κ) (hgz : gz.length ≤ κ) {ρ : ℕ}
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n ∧
      rankN (n + n) (joinRows n hx hz) = ρ)
    {P : List (List Gate)} (hrun : runCheck E N n R κ (κ + r) hx hz regs gx gz P = true)
    (all : (ℕ → ℕ → Bool) → Bool)
    (hall : ∀ f, all f = true → ∀ u v, G.Adj u v → f (cd.enc u) (cd.enc v) = true ∨
      f (cd.enc v) (cd.enc u) = true) {b Y t : ℕ} {L : List (ℕ × ℕ)}
    (hlow : lowCheck all N n ρ b Y t (joinRows n hx hz) L = true) (σ : Fin r → ZMod 2) :
    TableRow G pos (cssCode kind H σ) n (n - ρ) N ((t + 4) / 2) (t + 1)
      (P.countP fun l => l.any Gate.isCx) (P.countP fun l => l.any Gate.isTwo) P.length := by
  classical
  set C := cssCode kind H σ with hCdef
  let cq : Coding D n :=
    { enc := fun q => cd.enc (pos q)
      dec := fun i => if h : i < n then (he i h).choose else (he 0 hn).choose
      enc_lt := hlt
      dec_enc := fun q => by
        rw [dif_pos (hlt q)]
        have h1 := (he _ (hlt q)).choose_spec
        have h2 := congrArg cd.dec h1
        rw [cd.dec_enc, cd.dec_enc] at h2
        exact pos.injective h2
      enc_dec := fun i hi => by
        rw [dif_pos hi]
        exact (he i hi).choose_spec }
  have hfin := fun rows => finrank_of_rankN hn hlt he rows
  obtain ⟨hC, c, h1, h2, h3, h4, h5, h6, -⟩ := circuit_of_check G pos cd hlt he E hE kind H hx hz regs gx
    gz hlx hlz hlr hX hZ hgx hgz ((congrArg₂ (· + ·) (hfin hz) (hfin gx)).trans hr.1)
    ((congrArg₂ (· + ·) (hfin hx) (hfin gz)).trans hr.2.1) P hrun σ
  have hbin : ∀ j : Fin C.r, C.bin j =
      vecOf (pairCode n fun q => cd.enc (pos q)) ((joinRows n hx hz).getD j 0) :=
    css_bin hlt kind H σ hx hz hlx hlz hX hZ
  have hl : (joinRows n hx hz).length = C.r := (joinRows_length n hx hz (by omega)).trans hlx
  have low := fun c' hex => lower_of_check (G := G) (pos := pos) hn cd hlt he C hC
    (joinRows n hx hz) hl hbin hr.2.2 all hall hlow c' hex
  refine ⟨hC, coding_card cq, (css_k he (coding_card cq) C _ hl hbin hn hlt hr.2.2).2,
    coding_card cd, fun c' hex => ?_, fun c' hex => (low c' hex).1, c, h1, h2, h3, h6, h5, h4⟩
  have := (low c' hex).2 hG
  omega

/-- **A row on the Tanner graph for a code with a formula.**  The formula is compared with the masks
in one evaluation. -/
theorem tanner_row_of {n r κ : ℕ} [NeZero n] (cd : Coding D n) (kind : Fin r → Bool)
    (H : Fin r → D → ZMod 2) (hx hz gx gz : List ℕ) (hl : hx.length = r)
    (hok : okRows hx hz = true) (hkind : ∀ j : Fin r, kind j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ (j : Fin r) (q : D), H j q = vecOf cd.enc (hx.getD j 0 ||| hz.getD j 0) q)
    (hg : gx.length ≤ κ ∧ gz.length ≤ κ) {ρ : ℕ}
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n ∧
      rankN (n + n) (joinRows n hx hz) = ρ)
    {P : List (List Gate)} (hrun : tannerRun n r κ hx hz gx gz P = true)
    {b₀ Y t : ℕ} {L : List (ℕ × ℕ)}
    (hlow : tannerLow n r ρ b₀ Y t hx hz L = true) (σ : Fin r → ZMod 2) :
    TableRow (tanner (cssCode kind H σ)) (tannerPos (cssCode kind H σ)) (cssCode kind H σ)
      n (n - ρ) (n + r) ((t + 4) / 2) (t + 1) (P.countP fun l => l.any Gate.isCx)
      (P.countP fun l => l.any Gate.isTwo) P.length := by
  obtain ⟨h1, h2⟩ := okRows_sound hok
  refine tanner_row cd kind H hx hz gx gz hl (h1.symm.trans hl) (fun j hj => ?_)
    (fun j hj => ?_) hg.1 hg.2 (Nat.pos_of_neZero n) hr.1 hr.2.1 hrun hr.2.2 hlow σ
  · rw [hkind] at hj
    have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
    rcases h2 j (by omega) with h4 | h4
    · exact absurd h4.1 h3
    · refine ⟨funext fun q => ?_, h4⟩
      rw [hH, h4.2, Nat.or_zero]
  · rw [hkind] at hj
    have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
    rcases h2 j (by omega) with h4 | h4
    · refine ⟨funext fun q => ?_, h4.2, h4.1⟩
      rw [hH, h4.1, Nat.zero_or]
    · exact absurd h3 h4.1

end General

/-! ### Two ancilla sites for every vertex -/

section Split

variable {W : Type}

/-- **Two ancilla sites for every vertex.**  The site `inl v` is the vertex `v` of `T` and is adjacent
to its two ancilla sites `inr (v, false)` and `inr (v, true)`.  An edge `u v` of `T` becomes the edge
between the ancilla site `side u v` of `u` and the ancilla site `side v u` of `v`. -/
def splitGraph (T : SimpleGraph W) (side : W → W → Bool) : SimpleGraph (W ⊕ W × Bool) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inr p => p.1 = u
    | Sum.inr p, Sum.inl u => p.1 = u
    | Sum.inr p, Sum.inr p' => T.Adj p.1 p'.1 ∧ side p.1 p'.1 = p.2 ∧ side p'.1 p.1 = p'.2
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun a b h => by
    rcases a with u | p <;> rcases b with v | p'
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => by
    rcases a with u | p
    · exact h
    · exact T.loopless.irrefl _ h.1⟩

variable {D : Type}

/-- The data qubits stay on the vertices of the graph. -/
def splitPos (pos : D ↪ W) : D ↪ W ⊕ W × Bool := pos.trans ⟨Sum.inl, Sum.inl_injective⟩

lemma split_ancilla (T : SimpleGraph W) (side : W → W → Bool) (pos : D ↪ W) :
    AncillaEdges (splitGraph T side) (splitPos pos) := by
  intro a b h
  rcases a with u | p
  · rcases b with v | p'
    · exact h.elim
    · exact Or.inr fun q h' => by cases h'
  · exact Or.inl fun q h' => by cases h'

/-- The vertices first, then the ancilla sites of vertex `v` at `M + 2 v` and `M + 2 v + 1`. -/
def splitCoding {M : ℕ} (cd : Coding W M) : Coding (W ⊕ W × Bool) (M + 2 * M) where
  enc := Sum.elim cd.enc fun p => M + (2 * cd.enc p.1 + p.2.toNat)
  dec := fun i => if i < M then Sum.inl (cd.dec i) else
    Sum.inr (cd.dec ((i - M) / 2), decide ((i - M) % 2 = 1))
  enc_lt := fun a => by
    rcases a with u | ⟨u, b⟩
    · exact lt_of_lt_of_le (cd.enc_lt u) (Nat.le_add_right _ _)
    · have h1 := cd.enc_lt u
      have h2 : b.toNat ≤ 1 := by cases b <;> simp
      change M + (2 * cd.enc u + b.toNat) < M + 2 * M
      omega
  dec_enc := fun a => by
    rcases a with u | ⟨u, b⟩
    · change (if cd.enc u < M then Sum.inl (cd.dec (cd.enc u)) else _) = _
      rw [if_pos (cd.enc_lt u), cd.dec_enc]
    · change (if M + (2 * cd.enc u + b.toNat) < M then _ else
        Sum.inr (cd.dec ((M + (2 * cd.enc u + b.toNat) - M) / 2),
          decide ((M + (2 * cd.enc u + b.toNat) - M) % 2 = 1))) = _
      have h2 : b.toNat ≤ 1 := by cases b <;> simp
      have h3 : (M + (2 * cd.enc u + b.toNat) - M) / 2 = cd.enc u := by omega
      have h4 : (M + (2 * cd.enc u + b.toNat) - M) % 2 = b.toNat := by omega
      rw [if_neg (by omega), h3, h4, cd.dec_enc]
      cases b <;> rfl
  enc_dec := fun i hi => by
    by_cases h : i < M
    · rw [if_pos h]
      exact cd.enc_dec i h
    · rw [if_neg h]
      change M + (2 * cd.enc (cd.dec ((i - M) / 2)) + (decide ((i - M) % 2 = 1)).toNat) = i
      rw [cd.enc_dec _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one (i - M) with h1 | h1 <;> rw [h1] <;> simp <;> omega

lemma splitCoding_lt {M : ℕ} (cd : Coding W M) {i : ℕ} (h : i < M) :
    (splitCoding cd).dec i = Sum.inl (cd.dec i) := if_pos h

lemma splitCoding_ge {M : ℕ} (cd : Coding W M) {i : ℕ} (h : ¬ i < M) :
    (splitCoding cd).dec i = Sum.inr (cd.dec ((i - M) / 2), decide ((i - M) % 2 = 1)) := if_neg h

/-- Adjacency in the graph with two ancilla sites for every vertex. -/
def splitE (M : ℕ) (E s : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  cond (Nat.ble (Nat.succ i) M)
    (cond (Nat.ble (Nat.succ j) M) false (Nat.beq (Nat.div (Nat.sub j M) 2) i))
    (cond (Nat.ble (Nat.succ j) M) (Nat.beq (Nat.div (Nat.sub i M) 2) j)
      (force (Nat.div (Nat.sub i M) 2) fun u => force (Nat.div (Nat.sub j M) 2) fun v =>
        cond (E u v) (cond (Nat.beq (s u v).toNat (Nat.mod (Nat.sub i M) 2))
          (Nat.beq (s v u).toNat (Nat.mod (Nat.sub j M) 2)) false) false))

lemma toNat_beq {b : Bool} {x : ℕ} (h : Nat.beq b.toNat (x % 2) = true) : b = decide (x % 2 = 1) := by
  have h1 := Nat.eq_of_beq_eq_true h
  rw [← h1]
  cases b <;> rfl

lemma splitE_sound {T : SimpleGraph W} {side : W → W → Bool} {M : ℕ} (cd : Coding W M)
    {E s : ℕ → ℕ → Bool}
    (hE : ∀ i j, i < M → j < M → E i j = true → T.Adj (cd.dec i) (cd.dec j))
    (hs : ∀ u v, T.Adj u v → s (cd.enc u) (cd.enc v) = side u v) (i j : ℕ) (hi : i < M + 2 * M)
    (hj : j < M + 2 * M) (h : splitE M E s i j = true) :
    (splitGraph T side).Adj ((splitCoding cd).dec i) ((splitCoding cd).dec j) := by
  unfold splitE at h
  have hble : ∀ a, Nat.ble (Nat.succ a) M = decide (a < M) := fun a => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ble_succ
  rw [hble, hble] at h
  by_cases h1 : i < M
  · rw [decide_eq_true h1, cond_true] at h
    by_cases h2 : j < M
    · rw [decide_eq_true h2, cond_true] at h
      exact absurd h (by simp)
    · rw [decide_eq_false h2, cond_false] at h
      refine (congrArg₂ (splitGraph T side).Adj (splitCoding_lt cd h1)
        (splitCoding_ge cd h2)).mpr ?_
      exact congrArg cd.dec (Nat.eq_of_beq_eq_true h)
  · rw [decide_eq_false h1, cond_false] at h
    by_cases h2 : j < M
    · rw [decide_eq_true h2, cond_true] at h
      refine (congrArg₂ (splitGraph T side).Adj (splitCoding_ge cd h1)
        (splitCoding_lt cd h2)).mpr ?_
      exact congrArg cd.dec (Nat.eq_of_beq_eq_true h)
    · rw [decide_eq_false h2, cond_false, force_eq, force_eq, cond_and, cond_and] at h
      obtain ⟨h3, h4, h5⟩ := h
      have hu : (i - M) / 2 < M := by omega
      have hv : (j - M) / 2 < M := by omega
      have h6 := hE _ _ hu hv h3
      refine (congrArg₂ (splitGraph T side).Adj (splitCoding_ge cd h1)
        (splitCoding_ge cd h2)).mpr ⟨h6, ?_, ?_⟩
      · rw [← hs _ _ h6, cd.enc_dec _ hu, cd.enc_dec _ hv]
        exact toNat_beq h4
      · rw [← hs _ _ h6.symm, cd.enc_dec _ hu, cd.enc_dec _ hv]
        exact toNat_beq h5

/-- `f` holds for the edges from the vertices below the last argument to their ancilla sites. -/
def spokeAll (M : ℕ) (f : ℕ → ℕ → Bool) : ℕ → Bool
  | 0 => true
  | v + 1 => cond (f v (Nat.add M (Nat.mul 2 v))) (cond (f v (Nat.succ (Nat.add M (Nat.mul 2 v))))
      (spokeAll M f v) false) false

/-- `f` holds for all edges of the graph with two ancilla sites for every vertex. -/
def splitAll (M : ℕ) (all : (ℕ → ℕ → Bool) → Bool) (s : ℕ → ℕ → Bool) (f : ℕ → ℕ → Bool) : Bool :=
  cond (spokeAll M f M) (all fun u v => f (Nat.add M (Nat.add (Nat.mul 2 u) (s u v).toNat))
    (Nat.add M (Nat.add (Nat.mul 2 v) (s v u).toNat))) false

lemma spokeAll_sound {M : ℕ} {f : ℕ → ℕ → Bool} : ∀ {k : ℕ}, spokeAll M f k = true →
    ∀ v < k, ∀ b : Bool, f v (M + (2 * v + b.toNat)) = true
  | 0, _, v, hv, _ => absurd hv (Nat.not_lt_zero _)
  | k + 1, h, v, hv, b => by
    unfold spokeAll at h
    rw [cond_and, cond_and] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h1 | rfl
    · exact spokeAll_sound h.2.2 v h1 b
    · cases b
      · exact h.1
      · exact h.2.1

lemma splitAll_sound {T : SimpleGraph W} {side : W → W → Bool} {M : ℕ} (cd : Coding W M)
    {all : (ℕ → ℕ → Bool) → Bool} {s : ℕ → ℕ → Bool}
    (hall : ∀ f, all f = true → ∀ u v, T.Adj u v → f (cd.enc u) (cd.enc v) = true ∨
      f (cd.enc v) (cd.enc u) = true)
    (hs : ∀ u v, T.Adj u v → s (cd.enc u) (cd.enc v) = side u v) (f : ℕ → ℕ → Bool)
    (h : splitAll M all s f = true) (a b : W ⊕ W × Bool) (hab : (splitGraph T side).Adj a b) :
    f ((splitCoding cd).enc a) ((splitCoding cd).enc b) = true ∨
      f ((splitCoding cd).enc b) ((splitCoding cd).enc a) = true := by
  unfold splitAll at h
  rw [cond_and] at h
  rcases a with u | ⟨u, x⟩ <;> rcases b with v | ⟨v, y⟩
  · exact hab.elim
  · have h1 : v = u := hab
    subst h1
    exact Or.inl (spokeAll_sound h.1 _ (cd.enc_lt v) y)
  · have h1 : u = v := hab
    subst h1
    exact Or.inr (spokeAll_sound h.1 _ (cd.enc_lt u) x)
  · obtain ⟨h1, h2, h3⟩ := hab
    change side u v = x at h2
    change side v u = y at h3
    subst h2 h3
    rcases hall _ h.2 u v h1 with h4 | h4
    · rw [hs u v h1, hs v u h1.symm] at h4
      exact Or.inl h4
    · rw [hs u v h1, hs v u h1.symm] at h4
      exact Or.inr h4

end Split

section SplitRow

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The test of a circuit on the Tanner graph with two ancilla sites for every vertex. -/
def splitRun (n r κ : ℕ) (s : ℕ → ℕ → Bool) (hx hz gx gz : List ℕ) (P : List (List Gate)) : Bool :=
  force (Nat.lor (pack r n hx 0) (pack r n hz 0)) fun A =>
    runCheck (splitE (n + r) (tannerE n r A) s) ((n + r) + 2 * (n + r)) n r κ (κ + r) hx hz
      (List.range r) gx gz P

/-- The test of a lower bound on this graph. -/
def splitLow (n r ρ b Y t : ℕ) (s : ℕ → ℕ → Bool) (hx hz : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  lowCheck (splitAll (n + r) (fun f => tannerAll n f hx hz n) s) ((n + r) + 2 * (n + r)) n ρ b Y t
    (joinRows n hx hz) L

omit [Fintype D] [DecidableEq D] in
/-- The rows of a code with a formula in the form of the row theorems. -/
lemma rows_of_formula {r : ℕ} (e : D → ℕ) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (hx hz : List ℕ) (hl : hx.length = r) (hok : okRows hx hz = true)
    (hkind : ∀ j : Fin r, kind j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ (j : Fin r) (q : D), H j q = vecOf e (hx.getD j 0 ||| hz.getD j 0) q) :
    hz.length = r ∧ (∀ j : Fin r, kind j = false → H j = vecOf e (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0) ∧ ∀ j : Fin r, kind j = true → H j = vecOf e (hz.getD j 0) ∧
      hz.getD j 0 ≠ 0 ∧ hx.getD j 0 = 0 := by
  obtain ⟨h1, h2⟩ := okRows_sound hok
  refine ⟨h1.symm.trans hl, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hkind] at hj
    have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
    rcases h2 j (by omega) with h4 | h4
    · exact absurd h4.1 h3
    · refine ⟨funext fun q => ?_, h4⟩
      rw [hH, h4.2, Nat.or_zero]
  · rw [hkind] at hj
    have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
    rcases h2 j (by omega) with h4 | h4
    · refine ⟨funext fun q => ?_, h4.2, h4.1⟩
      rw [hH, h4.1, Nat.zero_or]
    · exact absurd h3 h4.1

omit [DecidableEq D] in
/-- The routine `s` on numbers agrees with `side` on the edges of the Tanner graph. -/
lemma side_agree {n r : ℕ} (cd : Coding D n) (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
    (σ : Fin r → ZMod 2) (side : D ⊕ Fin r → D ⊕ Fin r → Bool) (s : ℕ → ℕ → Bool)
    (hs : ∀ (q : D) (j : Fin r), s (cd.enc q) (n + j) = side (Sum.inl q) (Sum.inr j) ∧
      s (n + j) (cd.enc q) = side (Sum.inr j) (Sum.inl q)) (u v : D ⊕ Fin r)
    (h : (tanner (cssCode kind H σ)).Adj u v) :
    s ((sumCoding r cd).enc u) ((sumCoding r cd).enc v) = side u v := by
  rcases u with q | j <;> rcases v with q' | j'
  · exact h.elim
  · exact (hs q j').1
  · exact (hs q' j).2
  · exact h.elim

/-- **A row on the Tanner graph with two more ancilla sites for every vertex.** -/
theorem split_row {n r κ : ℕ} [NeZero n] (cd : Coding D n) (kind : Fin r → Bool)
    (H : Fin r → D → ZMod 2) (hx hz gx gz : List ℕ) (hl : hx.length = r)
    (hok : okRows hx hz = true) (hkind : ∀ j : Fin r, kind j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ (j : Fin r) (q : D), H j q = vecOf cd.enc (hx.getD j 0 ||| hz.getD j 0) q)
    (hg : gx.length ≤ κ ∧ gz.length ≤ κ) {ρ : ℕ}
    (hr : rankN n hz + rankN n gx = n ∧ rankN n hx + rankN n gz = n ∧
      rankN (n + n) (joinRows n hx hz) = ρ)
    (side : D ⊕ Fin r → D ⊕ Fin r → Bool) (s : ℕ → ℕ → Bool)
    (hs : ∀ (q : D) (j : Fin r), s (cd.enc q) (n + j) = side (Sum.inl q) (Sum.inr j) ∧
      s (n + j) (cd.enc q) = side (Sum.inr j) (Sum.inl q))
    {P : List (List Gate)} (hrun : splitRun n r κ s hx hz gx gz P = true)
    {b₀ Y t : ℕ} {L : List (ℕ × ℕ)}
    (hlow : splitLow n r ρ b₀ Y t s hx hz L = true) (σ : Fin r → ZMod 2) :
    TableRow (splitGraph (tanner (cssCode kind H σ)) side) (splitPos (tannerPos (cssCode kind H σ)))
      (cssCode kind H σ) n (n - ρ) ((n + r) + 2 * (n + r)) ((t + 4) / 2) (t + 1)
      (P.countP fun l => l.any Gate.isCx) (P.countP fun l => l.any Gate.isTwo) P.length := by
  obtain ⟨hlz, hX, hZ⟩ := rows_of_formula cd.enc kind H hx hz hl hok hkind hH
  have hside := side_agree cd kind H σ side s hs
  exact graph_row (splitGraph (tanner (cssCode kind H σ)) side)
    (splitPos (tannerPos (cssCode kind H σ))) (splitCoding (sumCoding r cd)) (Nat.pos_of_neZero n)
    cd.enc_lt (coding_surj cd) (split_ancilla _ side _)
    (splitE (n + r) (tannerE n r (Nat.lor (pack r n hx 0) (pack r n hz 0))) s)
    (splitE_sound (sumCoding r cd) (tannerE_sound cd kind H σ hx hz hl hlz hX hZ) hside)
    kind H hx hz (List.range r) gx gz hl hlz List.length_range hX hZ hg.1 hg.2 hr
    (by unfold splitRun at hrun; rwa [force_eq] at hrun)
    (splitAll (n + r) (fun f => tannerAll n f hx hz n) s)
    (splitAll_sound (sumCoding r cd) (tannerAll_edges cd kind H σ hx hz hl hlz hX hZ) hside) hlow σ

end SplitRow

/-! ### Bounds on the degrees -/

/-- Entry `i` of a list of lists. -/
def nth : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | l :: _, 0 => l
  | _ :: ls, i + 1 => nth ls i

/-- Membership in a list of numbers. -/
def memB (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: l => cond (Nat.beq a x) true (memB a l)

lemma mem_of_memB {a : ℕ} : ∀ {l : List ℕ}, memB a l = true → a ∈ l
  | [], h => by simp [memB] at h
  | x :: l, h => by
    unfold memB at h
    cases hx : Nat.beq a x
    · rw [hx, cond_false] at h
      exact List.mem_cons_of_mem _ (mem_of_memB h)
    · exact List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true hx))

lemma nth_length {Δ : ℕ} : ∀ {nb : List (List ℕ)}, (∀ l ∈ nb, l.length ≤ Δ) → ∀ i,
    (nth nb i).length ≤ Δ
  | [], _, _ => Nat.zero_le _
  | l :: _, h, 0 => h l List.mem_cons_self
  | _ :: _, h, i + 1 => nth_length (fun l hl => h l (List.mem_cons_of_mem _ hl)) i

/-- **Degrees from lists of neighbors.**  If the lists contain the neighbors of every site and have at
most `Δ` entries, then every site has at most `Δ` neighbors. -/
theorem degree_of_lists {V : Type} (G : SimpleGraph V) {N Δ : ℕ} (cd : Coding V N)
    (all : (ℕ → ℕ → Bool) → Bool)
    (hall : ∀ f, all f = true → ∀ u v, G.Adj u v → f (cd.enc u) (cd.enc v) = true ∨
      f (cd.enc v) (cd.enc u) = true) (nb : List (List ℕ)) (hl : ∀ l ∈ nb, l.length ≤ Δ)
    (h : all (fun i j => cond (memB j (nth nb i)) (memB i (nth nb j)) false) = true) (u : V) :
    (G.neighborSet u).ncard ≤ Δ := by
  classical
  have h1 : G.neighborSet u ⊆ ((nth nb (cd.enc u)).toFinset.image cd.dec : Finset V) := by
    intro v hv
    have h2 : cd.enc v ∈ nth nb (cd.enc u) := by
      rcases hall _ h u v hv with h3 | h3
      · rw [cond_and] at h3
        exact mem_of_memB h3.1
      · rw [cond_and] at h3
        exact mem_of_memB h3.2
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨cd.enc v, List.mem_toFinset.mpr h2, cd.dec_enc v⟩
  calc (G.neighborSet u).ncard ≤ ((nth nb (cd.enc u)).toFinset.image cd.dec).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ ≤ (nth nb (cd.enc u)).toFinset.card := Finset.card_image_le
    _ ≤ (nth nb (cd.enc u)).length := List.toFinset_card_le _
    _ ≤ Δ := nth_length hl _

end C3
