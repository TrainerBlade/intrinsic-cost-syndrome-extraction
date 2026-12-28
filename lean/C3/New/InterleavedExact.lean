import C3.New.Interleaved

/-!
# Exactness of interleaved schedules

`interleaved_exact_iff`: for commuting checks the circuit of a schedule is exact if and only if every
`X` check and every `Z` check have an even number of common data qubits on which the gate of the `X`
check comes first.  The theorem holds for all signs, for dependent checks and for every hardware graph
that contains the needed edges.

The proof computes the operator of a trajectory.  Going backwards through the layers of CNOT gates, a
data qubit collects the bits of its `X` check qubits, and a `Z` check qubit collects the data qubits of
its check together with one bit of an `X` check qubit for each common data qubit on which the `Z` check
comes first (`Pulled`).
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2}

/-- One check qubit for each check, adjacent to the data qubits of its check. -/
structure CheckSites (G : SimpleGraph V) (pos : D ↪ V) (H : Fin r → D → ZMod 2) where
  /-- The site of a check qubit. -/
  anc : Fin r ↪ V
  anc_ne : ∀ j q, pos q ≠ anc j
  adj : ∀ j q, H j q ≠ 0 → G.Adj (anc j) (pos q)

/-- Control and target of the gate of a check and a data qubit. -/
def ends (kind : Fin r → Bool) (pos : D ↪ V) (anc : Fin r ↪ V) (p : Fin r × D) : V × V :=
  bif kind p.1 then (pos p.2, anc p.1) else (anc p.1, pos p.2)

/-- The gates of layer `t`. -/
def Schedule.edgesAt (S : Schedule H T) (t : ℕ) : Finset (Fin r × D) :=
  Finset.univ.filter fun p => H p.1 p.2 ≠ 0 ∧ (S.time p.1 p.2 : ℕ) = t

/-- The controls and targets of layer `t`. -/
noncomputable def Schedule.pairs (S : Schedule H T) (kind : Fin r → Bool) (pos : D ↪ V)
    (anc : Fin r ↪ V) (t : ℕ) : List (V × V) := (S.edgesAt t).toList.map (ends kind pos anc)

variable (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H)

/-! ### The configuration before the CNOT gates -/

/-- The configuration `X` before the layers from `t` on in terms of the configuration `x` after them. -/
structure Pulled (t : ℕ) (x X : V → Fin 2) : Prop where
  data : ∀ q, bt (X (pos q)) = bt (x (pos q)) +
    ∑ g, if kind g = false ∧ H g q ≠ 0 ∧ t ≤ S.time g q then bt (x (E.anc g)) else 0
  xanc : ∀ g, kind g = false → X (E.anc g) = x (E.anc g)
  zanc : ∀ h, kind h = true → bt (X (E.anc h)) = bt (x (E.anc h)) +
    ∑ q, if H h q ≠ 0 ∧ t ≤ S.time h q then (bt (x (pos q)) +
      ∑ g, if kind g = false ∧ H g q ≠ 0 ∧ S.time h q < S.time g q then bt (x (E.anc g)) else 0) else 0
  rest : ∀ v, (∀ q, pos q ≠ v) → (∀ j, E.anc j ≠ v) → X v = x v

omit [Fintype V] [DecidableEq D] in
lemma bt_pull (t : ℕ) (x : V → Fin 2) (v : V) : bt (pull (S.pairs kind pos E.anc t) x v) =
    bt (x v) + ∑ g, ∑ q, if H g q ≠ 0 ∧ (S.time g q : ℕ) = t then
      (if (ends kind pos E.anc (g, q)).2 = v then bt (x (ends kind pos E.anc (g, q)).1) else 0)
      else 0 := by
  unfold pull Schedule.pairs
  rw [bt_add, List.map_map, Finset.sum_map_toList, bt_sum, Schedule.edgesAt, Finset.sum_filter,
    Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp_all [bt_zero]

omit [Fintype V] in
lemma pulled_step {t : ℕ} {x X : V → Fin 2} (h : Pulled S kind E (t + 1) x X) :
    Pulled S kind E t x (pull (S.pairs kind pos E.anc t) X) := by
  have hanc : ∀ g h, E.anc g = E.anc h ↔ g = h := fun g h => E.anc.injective.eq_iff
  have hpos : ∀ q q', pos q = pos q' ↔ q = q' := fun q q' => pos.injective.eq_iff
  constructor
  · intro q
    rw [bt_pull, h.data, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    cases hg : kind g
    · have e1 : ∀ q', (ends kind pos E.anc (g, q')) = (E.anc g, pos q') := fun q' => by
        unfold ends; rw [hg]; rfl
      simp only [e1, hpos]
      rw [Finset.sum_eq_single q]
      · rw [if_pos rfl, h.xanc g hg]
        by_cases e2 : H g q = 0
        · simp [e2]
        · rcases lt_trichotomy t (S.time g q : ℕ) with h1 | h1 | h1
          · rw [if_pos ⟨trivial, e2, h1⟩, if_neg fun h' => absurd h'.2 (by omega), if_pos ⟨trivial, e2, h1.le⟩,
              add_zero]
          · rw [if_neg fun h' => absurd h'.2.2 (by omega), if_pos ⟨e2, h1.symm⟩,
              if_pos ⟨trivial, e2, h1.le⟩, zero_add]
          · rw [if_neg fun h' => absurd h'.2.2 (by omega), if_neg fun h' => absurd h'.2 (by omega),
              if_neg fun h' => absurd h'.2.2 (by omega), add_zero]
      · intro q' _ hq'
        rw [if_neg hq']; simp
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · have e1 : ∀ q', (ends kind pos E.anc (g, q')).2 = E.anc g := fun q' => by
        unfold ends; rw [hg]; rfl
      simp only [e1]
      rw [Finset.sum_eq_zero fun q' _ => by rw [if_neg (E.anc_ne g q).symm]; simp]
      simp
  · intro g hg
    have h1 := bt_pull S kind E t X (E.anc g)
    rw [Finset.sum_eq_zero, add_zero, bt_inj] at h1
    · rw [h1, h.xanc g hg]
    · intro g' _
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [if_neg (c := (ends kind pos E.anc (g', q')).2 = E.anc g)]
      · simp
      · unfold ends
        cases hg' : kind g'
        · exact E.anc_ne g q'
        · intro h'
          have := (hanc g' g).mp h'
          rw [this, hg] at hg'
          exact absurd hg' (by simp)
  · intro h' hh
    rw [bt_pull, h.zanc h' hh, add_assoc]
    congr 1
    rw [Finset.sum_eq_single h', ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have e1 : (ends kind pos E.anc (h', q)) = (pos q, E.anc h') := by
        unfold ends; rw [hh]; rfl
      rw [e1, if_pos rfl]
      by_cases e2 : H h' q = 0
      · simp [e2]
      · rcases lt_trichotomy t (S.time h' q : ℕ) with h1 | h1 | h1
        · rw [if_pos ⟨e2, h1⟩, if_neg fun h' => absurd h'.2 (by omega), if_pos ⟨e2, h1.le⟩, add_zero]
        · rw [if_neg fun h' => absurd h'.2 (by omega), if_pos ⟨e2, h1.symm⟩,
            if_pos ⟨e2, h1.le⟩, zero_add]
          change bt (X (pos q)) = _
          rw [h.data]
          congr 1
          refine Finset.sum_congr rfl fun g _ => if_congr ?_ rfl rfl
          rw [Fin.lt_def]
          constructor
          · rintro ⟨a1, a2, a3⟩; exact ⟨a1, a2, by omega⟩
          · rintro ⟨a1, a2, a3⟩; exact ⟨a1, a2, by omega⟩
        · rw [if_neg fun h' => absurd h'.2 (by omega), if_neg fun h' => absurd h'.2 (by omega),
            if_neg fun h' => absurd h'.2 (by omega), add_zero]
    · intro g _ hg
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [if_neg (c := (ends kind pos E.anc (g, q')).2 = E.anc h')]
      · simp
      · unfold ends
        cases hg' : kind g
        · exact E.anc_ne h' q'
        · exact fun h2 => hg ((hanc g h').mp h2)
    · intro h2
      exact absurd (Finset.mem_univ _) h2
  · intro v hv hv'
    have h1 := bt_pull S kind E t X v
    rw [Finset.sum_eq_zero, add_zero, bt_inj] at h1
    · rw [h1, h.rest v hv hv']
    · intro g' _
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [if_neg (c := (ends kind pos E.anc (g', q')).2 = v)]
      · simp
      · unfold ends
        cases hg' : kind g'
        · exact hv q'
        · exact hv' g'

omit [Fintype V] in
/-- Going backwards through all layers. -/
lemma pulled_all (x : V → Fin 2) : ∀ k t, t + k = T →
    Pulled S kind E t x (pulls ((List.range' t k).map (S.pairs kind pos E.anc)) x)
  | 0, t, ht => by
    have h1 : ∀ g q, ¬ t ≤ (S.time g q : ℕ) := fun g q => by have := (S.time g q).2; omega
    constructor
    · intro q
      rw [Finset.sum_eq_zero fun g _ => if_neg fun h => h1 _ _ h.2.2, add_zero]; rfl
    · intro g _; rfl
    · intro h _
      rw [Finset.sum_eq_zero fun q _ => if_neg fun h' => h1 _ _ h'.2, add_zero]; rfl
    · intro v _ _; rfl
  | k + 1, t, ht => by
    rw [List.range'_succ, List.map_cons]
    exact pulled_step S kind E (pulled_all x k (t + 1) (by omega))

/-! ### The layer of preparations -/

variable {N : ℕ} (cd : Coding V N)

/-- The preparations of the check qubits in a list. -/
def prepL (js : List (Fin r)) : List Gate := js.map fun j => .prep (!kind j) (cd.enc (E.anc j))

/-- The support after the preparations: the data qubits have the bits `y`, and all other sites except
for the `X` check qubits in the list are zero. -/
def Src (js : List (Fin r)) (x : V → Fin 2) (y : D → Fin 2) : Prop :=
  (∀ q, x (pos q) = y q) ∧
    ∀ v, (∀ q, pos q ≠ v) → (∀ j ∈ js, kind j = false → E.anc j ≠ v) → x v = 0

omit [Fintype D] [DecidableEq D] in
lemma gate_prep {dec : ℕ → V} (ρ : ℕ → ZMod 2) (b : Bool) {n : ℕ} {v : V} (hv : dec n = v)
    (o : Fin (gateOp dec ρ (.prep b n)).nOut) (a : Fin (gateOp dec ρ (.prep b n)).nKr)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2) :
    (embedOp (gateOp dec ρ (.prep b n)).sites ((gateOp dec ρ (.prep b n)).kraus o a) * A) x y =
      stateOf b (x v) * A (Function.update x v (show Fin 2 from a)) y := by
  subst hv
  exact act_prep b (dec n) a A x y

omit [Fintype D] [DecidableEq D] in
lemma gate_mx {dec : ℕ → V} (ρ : ℕ → ZMod 2) {b : Bool} (hb : b = true) {n k : ℕ} {v : V}
    (hv : dec n = v) (o : Fin (gateOp dec ρ (.m1 b n k)).nOut)
    (a : Fin (gateOp dec ρ (.m1 b n k)).nKr) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2)
    (y : D → Fin 2) :
    (embedOp (gateOp dec ρ (.m1 b n k)).sites ((gateOp dec ρ (.m1 b n k)).kraus o a) * A) x y =
      1 / 2 * (A x y + zs ((o.val : ℕ) : ZMod 2) * A (fl (ind {v}) x) y) := by
  subst hb hv
  exact act_measX {dec n} _ A x y

omit [Fintype D] [DecidableEq D] in
lemma gate_mz {dec : ℕ → V} (ρ : ℕ → ZMod 2) {b : Bool} (hb : b = false) {n k : ℕ} {v : V}
    (hv : dec n = v) (o : Fin (gateOp dec ρ (.m1 b n k)).nOut)
    (a : Fin (gateOp dec ρ (.m1 b n k)).nKr) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2)
    (y : D → Fin 2) :
    (embedOp (gateOp dec ρ (.m1 b n k)).sites ((gateOp dec ρ (.m1 b n k)).kraus o a) * A) x y =
      if dt (ind {v}) x = ((o.val : ℕ) : ZMod 2) then A x y else 0 := by
  subst hb hv
  exact act_measZ {dec n} _ A x y

lemma rh_pos : ∃ t : ℝ, 0 < t ∧ rh = (t : ℂ) :=
  ⟨(Real.sqrt 2)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)), rfl⟩

omit [DecidableEq D] in
open Classical in
/-- **The operator of the preparations** on the data qubits and ancilla qubits in `|0⟩`. -/
lemma prep_layer : ∀ (js : List (Fin r)) (_ : js.Nodup) (h : LayerValid G cd.dec (prepL kind E cd js))
    (ρ : ℕ → ZMod 2)
    (o : (i : Fin (prepL kind E cd js).length) →
      Fin (gateOp cd.dec ρ ((prepL kind E cd js).get i)).nOut)
    (a : (i : Fin (prepL kind E cd js).length) →
      Fin (gateOp cd.dec ρ ((prepL kind E cd js).get i)).nKr),
    ∃ c : ℝ, (∀ x y, ((layerOf G cd.dec ρ (prepL kind E cd js) h).op o a * emb pos) x y =
      if Src kind E js x y then (c : ℂ) else 0) ∧ ((∀ i, (a i).val = 0) → 0 < c)
  | [], _, _, _, _, _ => ⟨1, fun x y => by
      change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * emb pos) x y = _
      rw [Matrix.one_mul]
      change (if x = fullCfg pos y 0 then (1 : ℂ) else 0) = _
      rw [Complex.ofReal_one]
      refine if_congr ((eq_fullCfg_zero_iff pos x y).trans ?_) rfl rfl
      unfold Src
      simp, fun _ => one_pos⟩
  | j :: js, hjs, h, ρ, o, a => by
    have h' : LayerValid G cd.dec (prepL kind E cd js) := validTail h
    obtain ⟨c, h1, h2⟩ := prep_layer js (List.nodup_cons.mp hjs).2 h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    let a0 : Fin 2 := a ⟨0, Nat.succ_pos _⟩
    have h3 : ∀ x y, ((layerOf G cd.dec ρ (prepL kind E cd (j :: js)) h).op o a * emb pos) x y =
        stateOf (!kind j) (x (E.anc j)) *
          if Src kind E js (Function.update x (E.anc j) a0) y then (c : ℂ) else 0 := by
      intro x y
      have e1 := congrFun (congrFun (layer_cons (g := .prep (!kind j) (cd.enc (E.anc j)))
        (l := prepL kind E cd js) h h' ρ o a (emb pos)) x) y
      refine (e1.trans (gate_prep ρ (!kind j) (cd.dec_enc (E.anc j)) _ _ _ x y)).trans ?_
      exact congrArg (stateOf (!kind j) (x (E.anc j)) * ·) (h1 _ _)
    have hdata : ∀ q, pos q ≠ E.anc j := E.anc_ne j
    have hfree : ∀ j' ∈ js, kind j' = false → E.anc j' ≠ E.anc j := fun j' hj' _ h4 =>
      hj (E.anc.injective h4 ▸ hj')
    -- the support after one more preparation
    have hsrc : ∀ x y, a0 = 0 → (Src kind E js (Function.update x (E.anc j) a0) y ↔
        (∀ q, x (pos q) = y q) ∧ ∀ v, (∀ q, pos q ≠ v) →
          (∀ j' ∈ js, kind j' = false → E.anc j' ≠ v) → v ≠ E.anc j → x v = 0) := by
      intro x y ha
      unfold Src
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨fun q => ?_, fun v hv hv' hne => ?_⟩
        · have := h4 q
          rwa [Function.update_of_ne (hdata q)] at this
        · have := h5 v hv hv'
          rwa [Function.update_of_ne hne] at this
      · rintro ⟨h4, h5⟩
        refine ⟨fun q => ?_, fun v hv hv' => ?_⟩
        · rw [Function.update_of_ne (hdata q)]
          exact h4 q
        · by_cases hne : v = E.anc j
          · rw [hne, Function.update_self, ha]
          · rw [Function.update_of_ne hne]
            exact h5 v hv hv' hne
    rcases fin2_cases a0 with ha | ha
    · cases hk : kind j
      · -- a check qubit in `|+⟩`
        obtain ⟨t, ht, hrh⟩ := rh_pos
        refine ⟨t * c, fun x y => ?_, fun h4 => mul_pos ht (h2 fun i => h4 _)⟩
        have h5 : Src kind E (j :: js) x y ↔ Src kind E js (Function.update x (E.anc j) a0) y := by
          rw [hsrc x y ha]
          unfold Src
          refine and_congr_right fun _ => ⟨fun h6 v hv hv' hne => h6 v hv fun j' hj' hk' => ?_,
            fun h6 v hv hv' => h6 v hv (fun j' hj' => hv' j' (List.mem_cons_of_mem _ hj')) fun h7 =>
              hv' j List.mem_cons_self hk h7.symm⟩
          rcases List.mem_cons.mp hj' with rfl | h7
          · exact Ne.symm hne
          · exact hv' j' h7 hk'
        rw [h3, hk]
        change stateOf true _ * _ = _
        rw [show stateOf true (x (E.anc j)) = rh from rfl, hrh]
        by_cases h6 : Src kind E js (Function.update x (E.anc j) a0) y
        · rw [if_pos h6, if_pos (h5.mpr h6), Complex.ofReal_mul]
        · rw [if_neg h6, if_neg fun h7 => h6 (h5.mp h7), mul_zero]
      · -- a check qubit in `|0⟩`
        refine ⟨c, fun x y => ?_, fun h4 => h2 fun i => h4 _⟩
        rw [h3, hk]
        change stateOf false _ * _ = _
        have h5 : Src kind E (j :: js) x y ↔ x (E.anc j) = 0 ∧
            Src kind E js (Function.update x (E.anc j) a0) y := by
          rw [hsrc x y ha]
          unfold Src
          constructor
          · rintro ⟨h6, h7⟩
            refine ⟨h7 _ hdata fun j' hj' hk' => ?_, h6, fun v hv hv' _ => h7 v hv fun j' hj' hk' => ?_⟩
            · rcases List.mem_cons.mp hj' with rfl | h8
              · rw [hk] at hk'; exact absurd hk' (by simp)
              · exact hfree j' h8 hk'
            · rcases List.mem_cons.mp hj' with rfl | h8
              · rw [hk] at hk'; exact absurd hk' (by simp)
              · exact hv' j' h8 hk'
          · rintro ⟨h6, h7, h8⟩
            refine ⟨h7, fun v hv hv' => ?_⟩
            by_cases hne : v = E.anc j
            · rw [hne, h6]
            · exact h8 v hv (fun j' hj' => hv' j' (List.mem_cons_of_mem _ hj')) hne
        rcases fin2_cases (x (E.anc j)) with h6 | h6
        · rw [h6, show stateOf false 0 = 1 by simp [stateOf, QOp.ket0], one_mul]
          exact if_congr (by rw [h5]; simp [h6]) rfl rfl
        · rw [h6, show stateOf false 1 = 0 by simp [stateOf, QOp.ket0], zero_mul,
            if_neg fun h7 => by rw [(h5.mp h7).1] at h6; exact absurd h6 (by decide)]
    · -- the Kraus operator with label one vanishes on `|0⟩`
      refine ⟨0, fun x y => ?_, fun h4 => ?_⟩
      · rw [h3, if_neg, mul_zero]
        · simp
        · rintro ⟨-, h4⟩
          have := h4 (E.anc j) hdata hfree
          rw [Function.update_self, ha] at this
          exact absurd this (by decide)
      · have := h4 ⟨0, Nat.succ_pos _⟩
        have h5 : a0.val = 0 := this
        rw [ha] at h5
        exact absurd h5 (by decide)

/-! ### The layer of measurements -/

/-- The measurements of the check qubits in a list.  The outcome of check `j` goes to register `j`. -/
def measL (js : List (Fin r)) : List Gate := js.map fun j => .m1 (!kind j) (cd.enc (E.anc j)) j.val

/-- All entries are nonnegative. -/
def NN {X Y : Type*} (A : Matrix X Y ℂ) : Prop := ∀ x y, ∃ t : ℝ, 0 ≤ t ∧ A x y = (t : ℂ)

/-- What the measurements of the check qubits in `js` with outcomes `u` do to the matrix `A`. -/
structure MeasFacts (js : List (Fin r)) (u : ℕ → ZMod 2)
    (A A' : Matrix (V → Fin 2) (D → Fin 2) ℂ) : Prop where
  flips : ∀ (b : V → Bool) (a : D → Bool) s, (∀ j ∈ js, kind j = true → b (E.anc j) = false) →
    RelX b a s A → RelX b a s A'
  eigen : ∀ j ∈ js, kind j = false → RelX (ind {E.anc j}) (fun _ => false) (u j) A'
  supp : ∀ x y, A' x y ≠ 0 → (∀ j ∈ js, kind j = true → bt (x (E.anc j)) = u j) ∧
    ∃ b : V → Bool, (∀ v, b v = true → ∃ j ∈ js, kind j = false ∧ E.anc j = v) ∧ A (fl b x) y ≠ 0
  pos : NN A → (∀ j ∈ js, kind j = false → u j = 0) → NN A' ∧ ∀ x y (b : V → Bool),
    (∀ j ∈ js, kind j = true → bt (x (E.anc j)) = u j) →
    (∀ v, b v = true → ∃ j ∈ js, kind j = false ∧ E.anc j = v) → A (fl b x) y ≠ 0 → A' x y ≠ 0

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma ind_anc {j j' : Fin r} (h : j' ≠ j) : ind {E.anc j} (E.anc j') = false := by
  unfold ind
  rw [decide_eq_false_iff_not, Finset.mem_singleton]
  exact fun h' => h (E.anc.injective h')

omit [Fintype D] [DecidableEq D] in
lemma meas_layer : ∀ (js : List (Fin r)) (_ : js.Nodup)
    (h : LayerValid G cd.dec (measL kind E cd js)) (ρ : ℕ → ZMod 2)
    (o : (i : Fin (measL kind E cd js).length) →
      Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nOut)
    (a : (i : Fin (measL kind E cd js).length) →
      Fin (gateOp cd.dec ρ ((measL kind E cd js).get i)).nKr)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ),
    MeasFacts kind E js (record (measL kind E cd js) (fun i => (o i).val) ρ) A
      ((layerOf G cd.dec ρ (measL kind E cd js) h).op o a * A)
  | [], _, _, ρ, _, _, A => by
    change MeasFacts kind E [] ρ A ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A)
    rw [Matrix.one_mul]
    refine ⟨fun b a s _ h => h, fun j hj => absurd hj (by simp), fun x y h => ⟨fun j hj => absurd hj
      (by simp), fun _ => false, fun v hv => absurd hv (by simp), h⟩, fun h _ => ⟨h, fun x y b _ hb h' => ?_⟩⟩
    have : b = fun _ => false := by
      funext v
      by_contra hv
      obtain ⟨j, hj, -⟩ := hb v (by simpa using hv)
      exact absurd hj (by simp)
    rw [this] at h'
    exact h'
  | j :: js, hjs, h, ρ, o, a, A => by
    have h' : LayerValid G cd.dec (measL kind E cd js) := validTail h
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    have IH := meas_layer js (List.nodup_cons.mp hjs).2 h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A
    set A1 := (layerOf G cd.dec ρ (measL kind E cd js) h').op
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) * A
      with hA1
    set u1 := record (measL kind E cd js)
      (fun i => (o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).val) ρ with hu1
    let o0 : ZMod 2 := (((o ⟨0, Nat.succ_pos _⟩).val : ℕ) : ZMod 2)
    have hu : record (measL kind E cd (j :: js)) (fun i => (o i).val) ρ =
        Function.update u1 j.val o0 := rfl
    have hu0 : Function.update u1 j.val o0 j.val = o0 := Function.update_self _ _ _
    have hu' : ∀ j' ∈ js, Function.update u1 j.val o0 j'.val = u1 j'.val := fun j' hj' =>
      Function.update_of_ne (fun h2 => hj ((Fin.ext h2 : j' = j) ▸ hj')) _ _
    have hne : ∀ j' ∈ js, j' ≠ j := fun j' hj' h2 => hj (h2 ▸ hj')
    rw [hu]
    have e1 := layer_cons (g := .m1 (!kind j) (cd.enc (E.anc j)) j.val) (l := measL kind E cd js)
      h h' ρ o a A
    set A' := (layerOf G cd.dec ρ (measL kind E cd (j :: js)) h).op o a * A with hA'
    cases hk : kind j
    · -- measurement of `X`
      have hA : ∀ x y, A' x y = 1 / 2 * (A1 x y + zs o0 * A1 (fl (ind {E.anc j}) x) y) := by
        intro x y
        exact (congrFun (congrFun e1 x) y).trans
          (gate_mx ρ (by rw [hk]; rfl) (cd.dec_enc (E.anc j)) _ _ _ x y)
      refine ⟨fun b a s hb hR => ?_, fun j' hj' hk' => ?_, fun x y hxy => ?_, fun hA0 hu2 => ?_⟩
      · refine RelX.measX (e := false) (b' := b) (s' := s) hA (fun w => by simp) (by simp) ?_
        exact IH.flips b a s (fun j' hj' => hb j' (List.mem_cons_of_mem _ hj')) hR
      · rcases List.mem_cons.mp hj' with rfl | h2
        · rw [hu0]
          refine RelX.measX (e := true) (b' := fun _ => false) (s' := 0) hA (fun w => by simp)
            (by simp) fun x y => ?_
          rw [fl_false, fl_false]
          simp [zs]
        · rw [hu' j' h2]
          refine RelX.measX (e := false) (b' := ind {E.anc j'}) (s' := u1 j'.val) hA
            (fun w => by simp) (by simp) ?_
          exact IH.eigen j' h2 hk'
      · rw [hA] at hxy
        by_cases h2 : A1 x y = 0
        · have h3 : A1 (fl (ind {E.anc j}) x) y ≠ 0 := by
            intro h3
            rw [h2, h3] at hxy
            simp at hxy
          obtain ⟨h4, b, h5, h6⟩ := IH.supp _ _ h3
          refine ⟨fun j' hj' hk' => ?_, fun v => b v ^^ ind {E.anc j} v, fun v hv => ?_, ?_⟩
          · rcases List.mem_cons.mp hj' with rfl | h7
            · rw [hk] at hk'; exact absurd hk' (by simp)
            · rw [hu' j' h7, ← h4 j' h7 hk']
              unfold fl
              rw [ind_anc E (hne j' h7)]
              rfl
          · replace hv : (b v ^^ ind {E.anc j} v) = true := hv
            cases hbv : b v
            · rw [hbv, Bool.false_xor] at hv
              have : v = E.anc j := by simpa [ind] using hv
              exact ⟨j, List.mem_cons_self, hk, this.symm⟩
            · obtain ⟨j', hj', h7⟩ := h5 v hbv
              exact ⟨j', List.mem_cons_of_mem _ hj', h7⟩
          · rwa [← fl_fl]
        · obtain ⟨h4, b, h5, h6⟩ := IH.supp _ _ h2
          refine ⟨fun j' hj' hk' => ?_, b, fun v hv => ?_, h6⟩
          · rcases List.mem_cons.mp hj' with rfl | h7
            · rw [hk] at hk'; exact absurd hk' (by simp)
            · rw [hu' j' h7, ← h4 j' h7 hk']
          · obtain ⟨j', hj', h7⟩ := h5 v hv
            exact ⟨j', List.mem_cons_of_mem _ hj', h7⟩
      · have h2 : o0 = 0 := by
          rw [← hu0]
          exact hu2 j List.mem_cons_self hk
        have hz : zs o0 = 1 := by rw [h2]; simp [zs]
        obtain ⟨h3, h4⟩ := IH.pos hA0 fun j' hj' hk' => by
          rw [← hu' j' hj']
          exact hu2 j' (List.mem_cons_of_mem _ hj') hk'
        have h5 : ∀ x y, ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ A1 x y = t1 ∧
            A1 (fl (ind {E.anc j}) x) y = t2 ∧ A' x y = (((t1 + t2) / 2 : ℝ) : ℂ) := by
          intro x y
          obtain ⟨t1, h6, h7⟩ := h3 x y
          obtain ⟨t2, h8, h9⟩ := h3 (fl (ind {E.anc j}) x) y
          refine ⟨t1, t2, h6, h8, h7, h9, ?_⟩
          have e3 : A1 x y = (t1 : ℂ) := h7
          have e4 : A1 (fl (ind {E.anc j}) x) y = (t2 : ℂ) := h9
          rw [hA, hz, e3, e4]
          push_cast
          ring
        refine ⟨fun x y => ?_, fun x y b hb1 hb2 hb3 => ?_⟩
        · obtain ⟨t1, t2, h6, h7, -, -, h8⟩ := h5 x y
          exact ⟨_, by positivity, h8⟩
        · have hpos : A1 x y ≠ 0 ∨ A1 (fl (ind {E.anc j}) x) y ≠ 0 := by
            cases hbv : b (E.anc j)
            · refine Or.inl (h4 x y b (fun j' hj' hk' => ?_) (fun v hv => ?_) hb3)
              · rw [← hu' j' hj']
                exact hb1 j' (List.mem_cons_of_mem _ hj') hk'
              · obtain ⟨j', hj', h6, h7⟩ := hb2 v hv
                rcases List.mem_cons.mp hj' with rfl | h8
                · rw [h7, hv] at hbv; exact absurd hbv (by simp)
                · exact ⟨j', h8, h6, h7⟩
            · refine Or.inr (h4 _ y (fun v => b v ^^ ind {E.anc j} v) (fun j' hj' hk' => ?_)
                (fun v hv => ?_) ?_)
              · rw [← hu' j' hj', ← hb1 j' (List.mem_cons_of_mem _ hj') hk']
                unfold fl
                rw [ind_anc E (hne j' hj')]
                rfl
              · replace hv : (b v ^^ ind {E.anc j} v) = true := hv
                by_cases hvj : v = E.anc j
                · rw [hvj, hbv] at hv
                  simp [ind] at hv
                · have h6 : ind {E.anc j} v = false := by simp [ind, hvj]
                  rw [h6, Bool.xor_false] at hv
                  obtain ⟨j', hj', h7, h8⟩ := hb2 v hv
                  rcases List.mem_cons.mp hj' with rfl | h9
                  · exact absurd h8.symm hvj
                  · exact ⟨j', h9, h7, h8⟩
              · rw [← fl_fl, fl_self]
                exact hb3
          obtain ⟨t1, t2, h6, h7, h8, h9, h10⟩ := h5 x y
          rw [h10]
          rw [h8, h9] at hpos
          have h11 : 0 < (t1 + t2) / 2 := by
            rcases hpos with h | h
            · have : t1 ≠ 0 := fun h' => h (by rw [h']; simp)
              have := lt_of_le_of_ne h6 (Ne.symm this)
              linarith
            · have : t2 ≠ 0 := fun h' => h (by rw [h']; simp)
              have := lt_of_le_of_ne h7 (Ne.symm this)
              linarith
          exact_mod_cast h11.ne'
    · -- measurement of `Z`
      have hA : ∀ x y, A' x y = if dt (ind {E.anc j}) x = o0 then A1 x y else 0 := by
        intro x y
        exact (congrFun (congrFun e1 x) y).trans
          (gate_mz ρ (by rw [hk]; rfl) (cd.dec_enc (E.anc j)) _ _ _ x y)
      have hdt : ∀ x, dt (ind {E.anc j}) x = bt (x (E.anc j)) := fun x => by
        rw [dt_ind, Finset.sum_singleton]
      refine ⟨fun b a s hb hR => ?_, fun j' hj' hk' => ?_, fun x y hxy => ?_, fun hA0 hu2 => ?_⟩
      · refine RelX.measZ hA (ov_ind_single _ _ (hb j List.mem_cons_self hk)) ?_
        exact IH.flips b a s (fun j' hj' => hb j' (List.mem_cons_of_mem _ hj')) hR
      · rcases List.mem_cons.mp hj' with rfl | h2
        · rw [hk] at hk'; exact absurd hk' (by simp)
        · rw [hu' j' h2]
          exact RelX.measZ hA (ov_ind_single _ _ (ind_anc E (hne j' h2).symm)) (IH.eigen j' h2 hk')
      · rw [hA] at hxy
        have h2 : dt (ind {E.anc j}) x = o0 := by
          by_contra h2
          exact hxy (if_neg h2)
        rw [if_pos h2] at hxy
        obtain ⟨h4, b, h5, h6⟩ := IH.supp _ _ hxy
        refine ⟨fun j' hj' hk' => ?_, b, fun v hv => ?_, h6⟩
        · rcases List.mem_cons.mp hj' with rfl | h7
          · rw [hu0, ← h2, hdt]
          · rw [hu' j' h7, ← h4 j' h7 hk']
        · obtain ⟨j', hj', h7⟩ := h5 v hv
          exact ⟨j', List.mem_cons_of_mem _ hj', h7⟩
      · obtain ⟨h3, h4⟩ := IH.pos hA0 fun j' hj' hk' => by
          rw [← hu' j' hj']
          exact hu2 j' (List.mem_cons_of_mem _ hj') hk'
        refine ⟨fun x y => ?_, fun x y b hb1 hb2 hb3 => ?_⟩
        · rw [hA]
          split_ifs
          · exact h3 x y
          · exact ⟨0, le_refl _, by simp⟩
        · have h5 := hb1 j List.mem_cons_self hk
          rw [hu0] at h5
          rw [hA, if_pos (by rw [hdt, h5])]
          refine h4 x y b (fun j' hj' hk' => ?_) (fun v hv => ?_) hb3
          · rw [← hu' j' hj']
            exact hb1 j' (List.mem_cons_of_mem _ hj') hk'
          · obtain ⟨j', hj', h6, h7⟩ := hb2 v hv
            rcases List.mem_cons.mp hj' with rfl | h8
            · rw [hk] at h6; exact absurd h6 (by simp)
            · exact ⟨j', h8, h6, h7⟩

omit [Fintype V] [Fintype D] [DecidableEq D] in
/-- Every outcome of the measurements occurs in a trajectory. -/
lemma meas_outcomes (ρ₀ ρ : ℕ → ZMod 2) (w : Fin r → Fin 2) : ∀ (js : List (Fin r)) (_ : js.Nodup),
    ∃ o : (i : Fin (measL kind E cd js).length) →
      Fin (gateOp cd.dec ρ₀ ((measL kind E cd js).get i)).nOut,
      ∀ j ∈ js, record (measL kind E cd js) (fun i => (o i).val) ρ j.val = bt (w j)
  | [], _ => ⟨fun i => ⟨0, (gateOp_pos _ _ _).1⟩, fun j hj => absurd hj (by simp)⟩
  | j :: js, hjs => by
    obtain ⟨o, ho⟩ := meas_outcomes ρ₀ ρ w js (List.nodup_cons.mp hjs).2
    have hj : j ∉ js := (List.nodup_cons.mp hjs).1
    let o' : (i : Fin (measL kind E cd (j :: js)).length) →
        Fin (gateOp cd.dec ρ₀ ((measL kind E cd (j :: js)).get i)).nOut := fun i =>
      match i with
      | ⟨0, _⟩ => (w j : Fin 2)
      | ⟨i + 1, h⟩ => o ⟨i, Nat.lt_of_succ_lt_succ h⟩
    refine ⟨o', fun j' hj' => ?_⟩
    have h1 : record (measL kind E cd (j :: js)) (fun i => (o' i).val) ρ =
        Function.update (record (measL kind E cd js) (fun i => (o i).val) ρ) j.val
          (((w j).val : ℕ) : ZMod 2) := rfl
    rw [h1]
    rcases List.mem_cons.mp hj' with rfl | h2
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne fun h3 => hj ((Fin.ext h3 : j' = j) ▸ h2)]
      exact ho j' h2

/-! ### The circuit of a schedule -/

/-- The program of a schedule: preparations, `T` layers of CNOT gates and measurements. -/
noncomputable def Schedule.prog : List (List Gate) :=
  prepL kind E cd (List.finRange r) ::
    (((List.range T).map (S.pairs kind pos E.anc)).map (List.map (cxg cd)) ++
      [measL kind E cd (List.finRange r)])

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma prepL_valid : LayerValid G cd.dec (prepL kind E cd (List.finRange r)) := by
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr ((List.nodup_finRange r).imp fun {j j'} h => ?_)⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact trivial
  · change Disjoint ({cd.dec (cd.enc (E.anc j))} : Finset V) {cd.dec (cd.enc (E.anc j'))}
    rw [cd.dec_enc, cd.dec_enc, Finset.disjoint_singleton]
    exact fun h' => h (E.anc.injective h')

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma measL_valid : LayerValid G cd.dec (measL kind E cd (List.finRange r)) := by
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr ((List.nodup_finRange r).imp fun {j j'} h => ?_)⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact trivial
  · change Disjoint ({cd.dec (cd.enc (E.anc j))} : Finset V) {cd.dec (cd.enc (E.anc j'))}
    rw [cd.dec_enc, cd.dec_enc, Finset.disjoint_singleton]
    exact fun h' => h (E.anc.injective h')

omit [Fintype V] [DecidableEq D] in
lemma cxL_valid (t : ℕ) : LayerValid G cd.dec ((S.pairs kind pos E.anc t).map (cxg cd)) := by
  have hsites : ∀ p : Fin r × D, (cxg cd (ends kind pos E.anc p)).sites cd.dec =
      {E.anc p.1, pos p.2} := by
    intro p
    change ({cd.dec (cd.enc (ends kind pos E.anc p).1), cd.dec (cd.enc (ends kind pos E.anc p).2)} :
      Finset V) = _
    rw [cd.dec_enc, cd.dec_enc]
    unfold ends
    cases kind p.1
    · rfl
    · exact Finset.pair_comm _ _
  unfold Schedule.pairs
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr (List.pairwise_map.mpr
    ((Finset.nodup_toList (S.edgesAt t)).imp_of_mem fun {p p'} hp hp' h => ?_))⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.1
    change G.Adj (cd.dec (cd.enc (ends kind pos E.anc p).1)) (cd.dec (cd.enc (ends kind pos E.anc p).2))
    rw [cd.dec_enc, cd.dec_enc]
    unfold ends
    cases kind p.1
    · exact E.adj _ _ h1
    · exact (E.adj _ _ h1).symm
  · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hp')).2
    rw [hsites, hsites]
    have h5 : p.1 ≠ p'.1 := fun h6 => h (Prod.ext h6 (S.check_inj p.1 p.2 p'.2 h1 (h6 ▸ h3)
      (Fin.ext (by rw [h2, ← h4, h6]))))
    have h6 : p.2 ≠ p'.2 := fun h7 => h (Prod.ext (S.data_inj p.2 p.1 p'.1 h1 (h7 ▸ h3)
      (Fin.ext (by rw [h2, ← h4, h7]))) h7)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl
    · rcases hv' with h7 | h7
      · exact h5 (E.anc.injective h7)
      · exact E.anc_ne _ _ h7.symm
    · rcases hv' with h7 | h7
      · exact E.anc_ne _ _ h7
      · exact h6 (pos.injective h7)

omit [Fintype V] [DecidableEq D] in
lemma Schedule.prog_valid : ∀ l ∈ S.prog kind E cd, LayerValid G cd.dec l := by
  intro l hl
  unfold Schedule.prog at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact prepL_valid kind E cd
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl'
      exact cxL_valid S kind E cd t
    · rw [List.mem_singleton.mp hl]
      exact measL_valid kind E cd

/-- **The circuit of a schedule** for the checks with signs `σ`. -/
noncomputable def Schedule.circuit (σ : Fin r → ZMod 2) : HwCircuit G pos (Fin r → ZMod 2) :=
  zeroStart pos (progTree G cd.dec (fun ρ (j : Fin r) => ρ j.val + σ j) (S.prog kind E cd)
    (S.prog_valid kind E cd) 0)

/-! ### The operator of a trajectory -/

/-- The support before the measurements. -/
def Good (x : V → Fin 2) (y : D → Fin 2) : Prop :=
  (∀ q, bt (x (pos q)) + ∑ g, (if kind g = false then H g q * bt (x (E.anc g)) else 0) = bt (y q)) ∧
  (∀ h, kind h = true → bt (x (E.anc h)) + ∑ q, H h q * bt (x (pos q)) +
    ∑ g, (if kind g = false then ((S.early h g : ℕ) : ZMod 2) * bt (x (E.anc g)) else 0) = 0) ∧
  ∀ v, (∀ q, pos q ≠ v) → (∀ j, E.anc j ≠ v) → x v = 0

lemma ite_ne_zero (a b : ZMod 2) : (if a ≠ 0 then b else 0) = a * b := by
  rcases zmod2_cases a with rfl | rfl <;> simp

omit [Fintype V] [DecidableEq D] in
lemma src_iff_good {x X : V → Fin 2} (h : Pulled S kind E 0 x X) (y : D → Fin 2) :
    Src kind E (List.finRange r) X y ↔ Good S kind E x y := by
  have hdata : ∀ q, bt (X (pos q)) = bt (x (pos q)) +
      ∑ g, (if kind g = false then H g q * bt (x (E.anc g)) else 0) := by
    intro q
    rw [h.data]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← ite_ne_zero]
    cases kind g <;> simp
  have hz : ∀ h', kind h' = true → bt (X (E.anc h')) = bt (x (E.anc h')) +
      ∑ q, H h' q * bt (x (pos q)) +
      ∑ g, (if kind g = false then ((S.early h' g : ℕ) : ZMod 2) * bt (x (E.anc g)) else 0) := by
    intro h' hh
    rw [h.zanc h' hh, add_assoc]
    congr 1
    have e1 : ∀ q, (if H h' q ≠ 0 ∧ 0 ≤ (S.time h' q : ℕ) then (bt (x (pos q)) +
        ∑ g, if kind g = false ∧ H g q ≠ 0 ∧ S.time h' q < S.time g q then bt (x (E.anc g)) else 0)
          else 0) = H h' q * bt (x (pos q)) + ∑ g, if kind g = false then
          (if H h' q ≠ 0 ∧ H g q ≠ 0 ∧ S.time h' q < S.time g q then 1 else 0) * bt (x (E.anc g))
            else 0 := by
      intro q
      by_cases h0 : H h' q = 0
      · simp [h0]
      · rw [if_pos ⟨h0, Nat.zero_le _⟩, (zmod2_cases (H h' q)).resolve_left h0, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        cases kind g <;> simp
    rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    cases kind g
    · simp only [if_true]
      rw [← Finset.sum_mul]
      congr 1
      unfold Schedule.early
      rw [Finset.card_filter]
      push_cast
      rfl
    · simp
  unfold Src Good
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => ?_, fun h' hh => ?_, fun v hv hv' => ?_⟩
    · rw [← hdata, h1]
    · rw [← hz h' hh, h2 (E.anc h') (E.anc_ne h') fun j _ hj h3 => ?_]
      · rfl
      · rw [E.anc.injective h3, hh] at hj
        exact absurd hj (by simp)
    · rw [← h.rest v hv hv']
      exact h2 v hv fun j _ _ => hv' j
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q => ?_, fun v hv hv' => ?_⟩
    · rw [← bt_inj, hdata, h1]
    · by_cases h4 : ∃ j, E.anc j = v
      · obtain ⟨j, rfl⟩ := h4
        cases hj : kind j
        · exact absurd rfl (hv' j (List.mem_finRange j) hj)
        · rw [← bt_inj, hz j hj, h2 j hj]
          rfl
      · push Not at h4
        rw [h.rest v hv h4]
        exact h3 v hv h4

omit [Fintype V] [DecidableEq D] in
open Classical in
/-- The operator before the measurements. -/
lemma before_meas {c : ℝ} {A1 : Matrix (V → Fin 2) (D → Fin 2) ℂ}
    (h1 : ∀ x y, A1 x y = if Src kind E (List.finRange r) x y then (c : ℂ) else 0) (x : V → Fin 2)
    (y : D → Fin 2) : (if Good S kind E x y then (c : ℂ) else 0) =
      A1 (pulls ((List.range T).map (S.pairs kind pos E.anc)) x) y := by
  classical
  rw [h1, List.range_eq_range']
  exact if_congr (src_iff_good S kind E (pulled_all S kind E x T 0 (by omega)) y).symm rfl rfl

/-- What is known about a trajectory: the report, the outcomes `u` and the operator, which is the
matrix `A3` of the measurements of a matrix with the support `Good`. -/
structure TrajFacts (σ : Fin r → ZMod 2) (β : (S.circuit kind E cd σ).FTraj) (c : ℝ) (u : ℕ → ZMod 2)
    (A2 A3 : Matrix (V → Fin 2) (D → Fin 2) ℂ) : Prop where
  report : ∀ j, (S.circuit kind E cd σ).report β j = u j.val + σ j
  op : ∀ x y, (S.circuit kind E cd σ).K β x y = A3 (fullCfg pos x β.2.2) y
  good : ∀ x y, (Good S kind E x y → A2 x y = (c : ℂ)) ∧ (¬ Good S kind E x y → A2 x y = 0)
  meas : MeasFacts kind E (List.finRange r) u A2 A3

/-- The operator of every trajectory. -/
lemma traj_facts (σ : Fin r → ZMod 2) (β : (S.circuit kind E cd σ).FTraj) :
    ∃ c u A2 A3, TrajFacts S kind E cd σ β c u A2 A3 := by
  classical
  obtain ⟨i, ⟨o, a, β1⟩, z⟩ := β
  have hrec : record (prepL kind E cd (List.finRange r)) (fun i => (o i).val) 0 = 0 :=
    record_of_noMeas _ _ _ fun g hg => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl
  obtain ⟨c, h1, -⟩ := prep_layer kind E cd (List.finRange r) (List.nodup_finRange r)
    (prepL_valid kind E cd) 0 o a
  obtain ⟨⟨o', a', β2⟩, h2, h3⟩ := (cx_layers (D := D) cd (fun ρ (j : Fin r) => ρ j.val + σ j)
    [measL kind E cd (List.finRange r)] (fun l hl => by
      rw [List.mem_singleton.mp hl]; exact measL_valid kind E cd)
    ((List.range T).map (S.pairs kind pos E.anc)) (fun l hl => S.prog_valid kind E cd l
      (List.mem_cons_of_mem _ hl)) _ 0 hrec).1 β1
  let A2 : Matrix (V → Fin 2) (D → Fin 2) ℂ := fun x y => if Good S kind E x y then (c : ℂ) else 0
  have hM := meas_layer kind E cd (List.finRange r) (List.nodup_finRange r) (measL_valid kind E cd) 0
    o' a' A2
  refine ⟨c, _, A2, _, ⟨fun j => congrFun h2 j,
    fun x y => ?_, fun x y => ⟨fun h => if_pos h, fun h => if_neg h⟩, hM⟩⟩
  refine (zeroStart_K _ _ x y).trans ?_
  have h4 := h3 _ _ fun x y => before_meas S kind E h1 x y
  refine congrFun (congrFun (Eq.trans ?_ (h4.trans ?_)) (fullCfg pos x z)) y
  · exact Matrix.mul_assoc _ _ _
  · change (1 * _) * _ = _
    rw [Matrix.one_mul]

/-- Every combination of outcomes and of labels of the discarded sites occurs in a trajectory whose
operator is not multiplied by zero. -/
lemma traj_exists (σ : Fin r → ZMod 2) (w : Fin r → Fin 2) (z : Anc pos → Fin 2) :
    ∃ β c u A2 A3, TrajFacts S kind E cd σ β c u A2 A3 ∧ β.2.2 = z ∧ 0 < c ∧
      ∀ j : Fin r, u j.val = bt (w j) := by
  classical
  let o : (i : Fin (prepL kind E cd (List.finRange r)).length) →
      Fin (gateOp cd.dec 0 ((prepL kind E cd (List.finRange r)).get i)).nOut :=
    fun i => ⟨0, (gateOp_pos _ _ _).1⟩
  let a : (i : Fin (prepL kind E cd (List.finRange r)).length) →
      Fin (gateOp cd.dec 0 ((prepL kind E cd (List.finRange r)).get i)).nKr :=
    fun i => ⟨0, (gateOp_pos _ _ _).2⟩
  have hrec : record (prepL kind E cd (List.finRange r)) (fun i => (o i).val) 0 = 0 :=
    record_of_noMeas _ _ _ fun g hg => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg; rfl
  obtain ⟨c, h1, hc⟩ := prep_layer kind E cd (List.finRange r) (List.nodup_finRange r)
    (prepL_valid kind E cd) 0 o a
  obtain ⟨o', ho'⟩ := meas_outcomes kind E cd 0 0 w (List.finRange r) (List.nodup_finRange r)
  let a' : (i : Fin (measL kind E cd (List.finRange r)).length) →
      Fin (gateOp cd.dec 0 ((measL kind E cd (List.finRange r)).get i)).nKr :=
    fun i => ⟨0, (gateOp_pos _ _ _).2⟩
  obtain ⟨β1, h2, h3⟩ := (cx_layers (D := D) cd (fun ρ (j : Fin r) => ρ j.val + σ j)
    [measL kind E cd (List.finRange r)] (fun l hl => by
      rw [List.mem_singleton.mp hl]; exact measL_valid kind E cd)
    ((List.range T).map (S.pairs kind pos E.anc)) (fun l hl => S.prog_valid kind E cd l
      (List.mem_cons_of_mem _ hl)) _ 0 hrec).2 ⟨o', a', PUnit.unit⟩
  let A2 : Matrix (V → Fin 2) (D → Fin 2) ℂ := fun x y => if Good S kind E x y then (c : ℂ) else 0
  have hM := meas_layer kind E cd (List.finRange r) (List.nodup_finRange r) (measL_valid kind E cd) 0
    o' a' A2
  refine ⟨⟨fun _ => (0 : Fin 1), ⟨o, a, β1⟩, z⟩, c, _, A2, _,
    ⟨fun j => congrFun h2 j, fun x y => ?_, fun x y => ⟨fun h => if_pos h, fun h => if_neg h⟩, hM⟩,
    rfl, hc fun _ => rfl, fun j => ho' j (List.mem_finRange j)⟩
  refine (zeroStart_K _ _ x y).trans ?_
  have h4 := h3 _ _ fun x y => before_meas S kind E h1 x y
  refine congrFun (congrFun (Eq.trans ?_ (h4.trans ?_)) (fullCfg pos x z)) y
  · exact Matrix.mul_assoc _ _ _
  · change (1 * _) * _ = _
    rw [Matrix.one_mul]

/-! ### The equivalence -/

/-- The data qubits and possibly one check qubit in a flip. -/
def flipD (g : D → ZMod 2) (e : V → Bool) : V → Bool := fun v =>
  e v ^^ decide (∃ q, pos q = v ∧ g q = 1)

omit [Fintype V] [DecidableEq D] in
lemma flipD_data (g : D → ZMod 2) {e : V → Bool} (he : ∀ q, e (pos q) = false) (q : D) :
    flipD (pos := pos) g e (pos q) = mb g q := by
  unfold flipD mb
  rw [he, Bool.false_xor]
  refine decide_eq_decide.mpr ⟨?_, fun h => ⟨q, rfl, h⟩⟩
  rintro ⟨q', h1, h2⟩
  rwa [← pos.injective h1]

omit [Fintype V] [DecidableEq D] in
lemma flipD_other (g : D → ZMod 2) (e : V → Bool) {v : V} (hv : ∀ q, pos q ≠ v) :
    flipD (pos := pos) g e v = e v := by
  unfold flipD
  rw [decide_eq_false fun h => hv h.choose h.choose_spec.1, Bool.xor_false]

omit [Fintype D] [DecidableEq D] in
lemma bt_fl {W : Type*} (b : W → Bool) (x : W → Fin 2) (v : W) :
    bt (fl b x v) = bt (x v) + bif b v then 1 else 0 := by
  unfold fl
  cases b v
  · simp
  · simp only [cond_true]
    rw [bt_add, bt_one]

lemma mb_bit (a : ZMod 2) : (bif decide (a = 1) then (1 : ZMod 2) else 0) = a := by
  rcases zmod2_cases a with rfl | rfl <;> rfl

omit [Fintype V] [DecidableEq D] in
/-- The support is invariant under `X` on the kernel of the `Z` checks. -/
lemma good_flip_kernel {g : D → ZMod 2} (hg : ∀ j, kind j = true → ∑ q, H j q * g q = 0)
    (x : V → Fin 2) (y : D → Fin 2) :
    Good S kind E (fl (flipD (pos := pos) g fun _ => false) x) (fl (mb g) y) ↔ Good S kind E x y := by
  have e1 : ∀ q, bt (fl (flipD (pos := pos) g fun _ => false) x (pos q)) = bt (x (pos q)) + g q :=
    fun q => by
      rw [bt_fl, flipD_data g (fun _ => rfl)]
      congr 1
      exact mb_bit _
  have e2 : ∀ v, (∀ q, pos q ≠ v) → fl (flipD (pos := pos) g fun _ => false) x v = x v := fun v hv => by
    unfold fl
    rw [flipD_other g _ hv]
    rfl
  have e3 : ∀ q, bt (fl (mb g) y q) = bt (y q) + g q := fun q => by
    rw [bt_fl]
    congr 1
    exact mb_bit _
  unfold Good
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun q => ?_
    rw [e1, e3]
    simp only [e2 _ (E.anc_ne _)]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · refine forall₂_congr fun h hh => ?_
    simp only [e1, e2 _ (E.anc_ne _), mul_add]
    rw [Finset.sum_add_distrib, hg h hh, add_zero]
  · refine forall_congr' fun v => forall₂_congr fun hv _ => ?_
    rw [e2 v hv]

omit [Fintype V] [DecidableEq D] in
/-- If the overlaps are even, the support is invariant under the product of `X` over an `X` check and
its check qubit. -/
lemma good_flip_check (hC : ∀ i j, kind i = false → kind j = true → ∑ q, H i q * H j q = 0)
    (hb : S.Balanced kind) {j : Fin r} (hj : kind j = false) (x : V → Fin 2) (y : D → Fin 2) :
    Good S kind E (fl (flipD (pos := pos) (H j) (ind {E.anc j})) x) y ↔ Good S kind E x y := by
  have hpos : ∀ q, ind {E.anc j} (pos q) = false := fun q => by
    unfold ind
    rw [decide_eq_false_iff_not, Finset.mem_singleton]
    exact E.anc_ne j q
  have e1 : ∀ q, bt (fl (flipD (pos := pos) (H j) (ind {E.anc j})) x (pos q)) =
      bt (x (pos q)) + H j q := fun q => by
    rw [bt_fl, flipD_data (H j) hpos]
    congr 1
    exact mb_bit _
  have e2 : ∀ g, bt (fl (flipD (pos := pos) (H j) (ind {E.anc j})) x (E.anc g)) =
      bt (x (E.anc g)) + if g = j then 1 else 0 := fun g => by
    rw [bt_fl, flipD_other _ _ (E.anc_ne g)]
    congr 1
    by_cases h : g = j
    · subst h; simp [ind]
    · rw [ind_anc E h, if_neg h]; rfl
  have e3 : ∀ f : Fin r → ZMod 2, ∑ g, (if kind g = false then
      f g * (bt (x (E.anc g)) + if g = j then 1 else 0) else 0) =
      ∑ g, (if kind g = false then f g * bt (x (E.anc g)) else 0) + f j := by
    intro f
    have h1 : ∀ g, (if kind g = false then f g * (bt (x (E.anc g)) + if g = j then 1 else 0) else 0) =
        (if kind g = false then f g * bt (x (E.anc g)) else 0) + if g = j then f g else 0 := by
      intro g
      by_cases h : g = j
      · subst h; simp [hj, mul_add]
      · simp [h]
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      if_pos (Finset.mem_univ j)]
  unfold Good
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun q => ?_
    simp only [e1, e2]
    rw [e3 fun g => H g q]
    have h2 := CharTwo.add_self_eq_zero (H j q)
    constructor
    · intro h; linear_combination h - h2
    · intro h; linear_combination h + h2
  · refine forall₂_congr fun h hh => ?_
    simp only [e1, e2, mul_add]
    have hne : h ≠ j := fun h' => by rw [h', hj] at hh; exact absurd hh (by simp)
    have h1 : ∀ g, (if kind g = false then ((S.early h g : ℕ) : ZMod 2) * bt (x (E.anc g)) +
        ((S.early h g : ℕ) : ZMod 2) * (if g = j then 1 else 0) else 0) =
        if kind g = false then ((S.early h g : ℕ) : ZMod 2) *
          (bt (x (E.anc g)) + if g = j then 1 else 0) else 0 := fun g => by rw [mul_add]
    rw [if_neg hne, add_zero, Finset.sum_add_distrib, Finset.sum_congr rfl fun g _ => h1 g,
      e3 fun g => ((S.early h g : ℕ) : ZMod 2)]
    have h2 : ∑ q, H h q * H j q = 0 := by
      rw [← hC j h hj hh]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    have h3 : ((S.early h j : ℕ) : ZMod 2) = 0 := by
      rw [← S.early_comm (Ne.symm hne) (hC j h hj hh), ZMod.natCast_eq_zero_iff_even]
      exact hb j h hj hh
    rw [h2, h3, add_zero, add_zero]
  · refine forall_congr' fun v => forall₂_congr fun hv hv' => ?_
    have h1 : fl (flipD (pos := pos) (H j) (ind {E.anc j})) x v = x v := by
      unfold fl
      rw [flipD_other _ _ hv]
      have : ind {E.anc j} v = false := by
        unfold ind
        rw [decide_eq_false_iff_not, Finset.mem_singleton]
        exact Ne.symm (hv' j)
      rw [this]; rfl
    rw [h1]

omit [Fintype V] [DecidableEq V] [DecidableEq D] in
lemma relX_of_good {c : ℝ} {A2 : Matrix (V → Fin 2) (D → Fin 2) ℂ}
    (h : ∀ x y, (Good S kind E x y → A2 x y = (c : ℂ)) ∧ (¬ Good S kind E x y → A2 x y = 0))
    {b : V → Bool} {a : D → Bool}
    (hg : ∀ x y, Good S kind E (fl b x) (fl a y) ↔ Good S kind E x y) : RelX b a 0 A2 := by
  intro x y
  have hz : zs 0 = 1 := by simp [zs]
  rw [hz, one_mul]
  by_cases h1 : Good S kind E x y
  · rw [(h x y).1 h1, (h _ _).1 ((hg x y).mpr h1)]
  · rw [(h x y).2 h1, (h _ _).2 fun h2 => h1 ((hg x y).mp h2)]

omit [Fintype V] [DecidableEq D] in
/-- A flip of data qubits in terms of the data at the output. -/
lemma fl_flipD (g : D → ZMod 2) (x : D → Fin 2) (z : Anc pos → Fin 2) :
    fl (flipD (pos := pos) g fun _ => false) (fullCfg pos x z) = fullCfg pos (fl (mb g) x) z := by
  funext v
  by_cases hv : ∃ q, pos q = v
  · obtain ⟨q, rfl⟩ := hv
    unfold fl
    rw [flipD_data g fun _ => rfl, fullCfg_data, fullCfg_data]
  · push Not at hv
    unfold fl
    rw [flipD_other g _ hv]
    exact (fullCfg_anc pos x z ⟨v, hv⟩).trans
      (fullCfg_anc pos (fun q => bif mb g q then x q + 1 else x q) z ⟨v, hv⟩).symm

/-- **A schedule with even overlaps is exact.** -/
theorem Schedule.exact_of_balanced (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting)
    (hb : S.Balanced kind) : (S.circuit kind E cd σ).IsExact (cssCode kind H σ) := by
  classical
  have hC' : ∀ i j, kind i = false → kind j = true → ∑ q, H i q * H j q = 0 := by
    intro i j hi hj
    have := hC i j
    rwa [symp_css, hi, hj, if_neg (by simp)] at this
  refine exact_of_prop _ hC _ fun β => ?_
  obtain ⟨c, u, A2, A3, hF⟩ := traj_facts S kind E cd σ β
  obtain ⟨K, hK⟩ : ∃ K : Matrix (D → Fin 2) (D → Fin 2) ℂ, K = (S.circuit kind E cd σ).K β := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ZMod 2, s = (S.circuit kind E cd σ).report β := ⟨_, rfl⟩
  have hop : ∀ x y, K x y = A3 (fullCfg pos x β.2.2) y := fun x y => by rw [hK]; exact hF.op x y
  have hu : ∀ j : Fin r, s j + σ j = u j.val := fun j => by
    rw [hs, hF.report]
    have := CharTwo.add_self_eq_zero (σ j)
    linear_combination this
  suffices h : ∃ z : ℂ, K = z • (cssCode kind H σ).proj s by
    obtain ⟨z, hz⟩ := h
    rw [hK, hs] at hz
    exact ⟨z, hz⟩
  refine eq_smul_proj kind H σ hC _ _ (fun j hj x y => ?_) (fun j hj x y hxy => ?_)
    (fun g hg x y => ?_) (fun g hg x y hxy => ?_)
  · -- the checks of type `X`
    have h1 := hF.meas.flips (flipD (pos := pos) (H j) (ind {E.anc j})) (fun _ => false) 0
      (fun j' _ hj' => by
        rw [flipD_other _ _ (E.anc_ne j')]
        exact ind_anc E fun h => by rw [h, hj] at hj'; exact absurd hj' (by simp))
      (relX_of_good S kind E hF.good fun x y => by
        rw [fl_false]; exact good_flip_check S kind E hC' hb hj x y)
    have h2 := hF.meas.eigen j (List.mem_finRange j) hj
    rw [hop, hop, hu, ← fl_flipD]
    have h3 : fl (flipD (pos := pos) (H j) fun _ => false) (fullCfg pos x β.2.2) =
        fl (ind {E.anc j}) (fl (flipD (pos := pos) (H j) (ind {E.anc j})) (fullCfg pos x β.2.2)) := by
      rw [fl_fl]
      congr 1
      funext v
      unfold flipD
      cases ind {E.anc j} v <;> simp
    have h4 := h2 (fl (flipD (pos := pos) (H j) (ind {E.anc j})) (fullCfg pos x β.2.2)) y
    have h5 := h1 (fullCfg pos x β.2.2) y
    rw [fl_false] at h4 h5
    rw [h3, h4, h5]
    simp [zs]
  · -- the checks of type `Z`
    rw [hop] at hxy
    obtain ⟨h1, b, h2, h3⟩ := hF.meas.supp _ _ hxy
    have hgood : Good S kind E (fl b (fullCfg pos x β.2.2)) y := by
      by_contra h4
      exact h3 ((hF.good _ _).2 h4)
    have h4 := hgood.2.1 j hj
    have hbdata : ∀ q, b (pos q) = false := fun q => by
      by_contra h5
      obtain ⟨j', -, -, h6⟩ := h2 (pos q) (by simpa using h5)
      exact E.anc_ne j' q h6.symm
    have hbj : b (E.anc j) = false := by
      by_contra h5
      obtain ⟨j', -, h6, h7⟩ := h2 (E.anc j) (by simpa using h5)
      rw [E.anc.injective h7, hj] at h6
      exact absurd h6 (by simp)
    have h5 : ∑ g, (if kind g = false then ((S.early j g : ℕ) : ZMod 2) *
        bt (fl b (fullCfg pos x β.2.2) (E.anc g)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hg
      · have hne : j ≠ g := fun h => by rw [h, hg] at hj; exact absurd hj (by simp)
        have h3 : ((S.early j g : ℕ) : ZMod 2) = 0 := by
          rw [← S.early_comm (Ne.symm hne) (hC' g j hg hj), ZMod.natCast_eq_zero_iff_even]
          exact hb g j hg hj
        rw [h3, zero_mul]
      · rfl
    rw [h5, add_zero, bt_fl, hbj] at h4
    have h6 : ∑ q, H j q * bt (fl b (fullCfg pos x β.2.2) (pos q)) = dt (mb (H j)) x := by
      rw [dt_mb]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [bt_fl, hbdata, fullCfg_data]
      simp
    rw [h6, h1 j (List.mem_finRange j) hj] at h4
    rw [hu]
    have h7 := CharTwo.add_self_eq_zero (u j.val)
    simp only [cond_false, add_zero] at h4
    linear_combination h4 - h7
  · -- products of `X` that commute with the checks
    have h1 := hF.meas.flips (flipD (pos := pos) g fun _ => false) (mb g) 0
      (fun j' _ _ => flipD_other _ _ (E.anc_ne j'))
      (relX_of_good S kind E hF.good fun x y => good_flip_kernel S kind E hg x y)
    rw [hop, hop, ← fl_flipD, h1]
    simp [zs]
  · -- products of `Z` that commute with the checks
    rw [hop] at hxy
    obtain ⟨-, b, h2, h3⟩ := hF.meas.supp _ _ hxy
    have hgood : Good S kind E (fl b (fullCfg pos x β.2.2)) y := by
      by_contra h4
      exact h3 ((hF.good _ _).2 h4)
    have hbdata : ∀ q, b (pos q) = false := fun q => by
      by_contra h5
      obtain ⟨j', -, -, h6⟩ := h2 (pos q) (by simpa using h5)
      exact E.anc_ne j' q h6.symm
    rw [dt_mb, dt_mb]
    have h4 : ∀ q, g q * bt (y q) = g q * bt (x q) + ∑ j, (if kind j = false then
        (H j q * g q) * bt (fl b (fullCfg pos x β.2.2) (E.anc j)) else 0) := by
      intro q
      rw [← hgood.1 q, bt_fl, hbdata, fullCfg_data, cond_false, add_zero, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · ring
      · ring
    rw [Finset.sum_congr rfl fun q _ => h4 q, Finset.sum_add_distrib, Finset.sum_comm]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin r))), add_zero]
    intro j _
    cases hj : kind j
    · simp only [if_true]
      rw [← Finset.sum_mul, hg j hj, zero_mul]
    · simp

/-- An exact circuit of a schedule has even overlaps. -/
theorem Schedule.balanced_of_exact (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting)
    (hex : (S.circuit kind E cd σ).IsExact (cssCode kind H σ)) : S.Balanced kind := by
  classical
  have hC' : ∀ i j, kind i = false → kind j = true → ∑ q, H i q * H j q = 0 := by
    intro i j hi hj
    have := hC i j
    rwa [symp_css, hi, hj, if_neg (by simp)] at this
  intro g h hg hh
  have hne : g ≠ h := fun h' => by rw [h', hh] at hg; exact absurd hg (by simp)
  -- the outcomes that the `X` check qubit `g` would leave on the `Z` check qubits
  let w : Fin r → Fin 2 := fun j => if kind j = true then (if ((S.early j g : ℕ) : ZMod 2) = 1 then 1 else 0)
    else 0
  have hw : ∀ j, kind j = true → bt (w j) = ((S.early j g : ℕ) : ZMod 2) := by
    intro j hj
    change bt (if kind j = true then _ else 0) = _
    rw [if_pos hj]
    rcases zmod2_cases ((S.early j g : ℕ) : ZMod 2) with h1 | h1 <;> rw [h1] <;> rfl
  let X : V → Fin 2 := fun v => if hv : ∃ j, E.anc j = v then w hv.choose else 0
  have hXanc : ∀ j, X (E.anc j) = w j := by
    intro j
    have h1 : ∃ j', E.anc j' = E.anc j := ⟨j, rfl⟩
    change (if hv : ∃ j', E.anc j' = E.anc j then w hv.choose else 0) = _
    rw [dif_pos h1]
    congr 1
    exact E.anc.injective h1.choose_spec
  have hXdata : ∀ q, X (pos q) = 0 := fun q => dif_neg fun ⟨j, hj⟩ => E.anc_ne j q hj.symm
  let z : Anc pos → Fin 2 := fun v => X v.1
  have hXfull : fullCfg pos 0 z = X := by
    funext v
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      rw [fullCfg_data, hXdata]; rfl
    · push Not at hv
      exact fullCfg_anc pos 0 z ⟨v, hv⟩
  let y : D → Fin 2 := fun q => if H g q = 1 then 1 else 0
  have hy : ∀ q, bt (y q) = H g q := fun q => by
    change bt (if H g q = 1 then 1 else 0) = _
    rcases zmod2_cases (H g q) with h1 | h1 <;> rw [h1] <;> rfl
  obtain ⟨β, c, u, A2, A3, hF, hz, hc, hu⟩ := traj_exists S kind E cd σ w z
  have hsum : ∀ f : Fin r → ZMod 2, ∑ j, (if kind j = false then
      f j * bt (fl (ind {E.anc g}) X (E.anc j)) else 0) = f g := by
    intro f
    rw [Finset.sum_eq_single g]
    · rw [if_pos hg, bt_fl, hXanc]
      have h1 : w g = 0 := if_neg (by rw [hg]; simp)
      rw [h1]
      simp [ind, bt_zero]
    · intro j _ hj
      split_ifs with hk
      · rw [bt_fl, hXanc, ind_anc E hj]
        have h1 : w j = 0 := if_neg (by rw [hk]; simp)
        rw [h1]
        simp [bt_zero]
      · rfl
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have hgood : Good S kind E (fl (ind {E.anc g}) X) y := by
    have hdata : ∀ q, bt (fl (ind {E.anc g}) X (pos q)) = 0 := fun q => by
      rw [bt_fl, hXdata]
      have : ind {E.anc g} (pos q) = false := by
        unfold ind
        rw [decide_eq_false_iff_not, Finset.mem_singleton]
        exact E.anc_ne g q
      rw [this]; rfl
    refine ⟨fun q => ?_, fun j hj => ?_, fun v hv hv' => ?_⟩
    · rw [hsum fun j => H j q, hdata, zero_add, hy]
    · rw [hsum fun j' => ((S.early j j' : ℕ) : ZMod 2), Finset.sum_eq_zero fun q _ => by
        rw [hdata, mul_zero], add_zero, bt_fl, hXanc, hw j hj,
        ind_anc E fun h' => by rw [h', hg] at hj; exact absurd hj (by simp)]
      simp only [cond_false, add_zero]
      exact CharTwo.add_self_eq_zero _
    · unfold fl
      have h1 : ind {E.anc g} v = false := by
        unfold ind
        rw [decide_eq_false_iff_not, Finset.mem_singleton]
        exact Ne.symm (hv' g)
      rw [h1]
      exact dif_neg fun ⟨j, hj⟩ => hv' j hj
  have hNN : NN A2 := fun x y' => by
    by_cases h1 : Good S kind E x y'
    · exact ⟨c, hc.le, (hF.good x y').1 h1⟩
    · exact ⟨0, le_refl _, by rw [(hF.good x y').2 h1]; simp⟩
  have hne3 : A3 X y ≠ 0 := by
    refine (hF.meas.pos hNN fun j _ hj => ?_).2 X y (ind {E.anc g}) (fun j _ hj => ?_)
      (fun v hv => ⟨g, List.mem_finRange g, hg, ?_⟩) ?_
    · rw [hu]
      have h1 : w j = 0 := if_neg (by rw [hj]; simp)
      rw [h1]; rfl
    · rw [hu, hXanc]
    · have : v = E.anc g := by simpa [ind] using hv
      exact this.symm
    · rw [(hF.good _ _).1 hgood]
      exact_mod_cast hc.ne'
  have hK : (S.circuit kind E cd σ).K β 0 y ≠ 0 := by
    rw [hF.op, hz, hXfull]
    exact hne3
  -- the reported projector vanishes on configurations with a wrong parity
  obtain ⟨t, ht⟩ := CheckP10.t35_K_prop (cssCode kind H σ) hC _ hex β
  have hP : (cssCode kind H σ).proj ((S.circuit kind E cd σ).report β) 0 y ≠ 0 := by
    intro h1
    exact hK ((congrFun (congrFun ht 0) y).trans
      ((congrArg (fun a : ℂ => t • a) h1).trans (smul_zero t)))
  have h1 := congrFun (congrFun (check_mul_proj (cssCode kind H σ) hC
    ((S.circuit kind E cd σ).report β) h) 0) y
  have e0 : (cssCode kind H σ).check h = zs (σ h) • pauliOp (tvec true (H h)) := by
    rw [← hh]; rfl
  rw [e0, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauli_z_mul, ← mul_assoc] at h1
  have h2 := mul_right_cancel₀ hP h1
  have h3 : dt (mb (H h)) (0 : D → Fin 2) = 0 := by
    rw [dt_mb]
    exact Finset.sum_eq_zero fun q _ => by
      rw [show bt ((0 : D → Fin 2) q) = 0 from rfl, mul_zero]
  rw [h3, ← zs_add] at h2
  have h4 := zs_inj h2
  rw [add_zero] at h4
  have h5 := hF.report h
  rw [← h4, hu, hw h hh] at h5
  have h6 : ((S.early h g : ℕ) : ZMod 2) = 0 := by linear_combination -h5
  rw [← S.early_comm hne (hC' g h hg hh), ZMod.natCast_eq_zero_iff_even] at h6
  exact h6

/-- **An interleaved schedule measures the given checks if and only if all overlaps are even.**  For
commuting checks, the circuit with one check qubit for each check, one CNOT gate for each pair of a
check and a data qubit in its support, and the outcome of each check qubit as the syndrome bit of its
own check is exact if and only if every `X` check and every `Z` check have an even number of common
data qubits on which the gate of the `X` check comes first. -/
theorem interleaved_exact_iff (σ : Fin r → ZMod 2) (hC : (cssCode kind H σ).Commuting) :
    (S.circuit kind E cd σ).IsExact (cssCode kind H σ) ↔ S.Balanced kind :=
  ⟨S.balanced_of_exact kind E cd σ hC, S.exact_of_balanced kind E cd σ hC⟩

end Circuit

end C3
