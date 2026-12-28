import C3.New.CircuitCertificate

/-!
# Interleaved syndrome extraction schedules

A schedule with `T` layers for a CSS check list uses one check qubit for each check and one CNOT gate
for each pair of a check and a data qubit in its support.  An `X` check qubit starts in `|+⟩`, is the
control of its gates and is measured in the `X` basis.  A `Z` check qubit starts in `|0⟩`, is the target
of its gates and is measured in the `Z` basis.  The outcome of a check qubit is the syndrome bit of its
own check.

This file has the parity condition (`Schedule.Balanced`) and the action of layers of CNOT gates.  The
theorem that the parity condition is equivalent to exactness is in `C3.New.InterleavedExact`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Schedules -/

/-- **A proper interleaved schedule with `T` layers.**  Every pair of a check and a data qubit in its
support has a layer, and neither a check qubit nor a data qubit takes part in two gates of one
layer. -/
structure Schedule {D : Type} {r : ℕ} (H : Fin r → D → ZMod 2) (T : ℕ) where
  /-- The layer of the gate of a check and a data qubit. -/
  time : Fin r → D → Fin T
  check_inj : ∀ j q q', H j q ≠ 0 → H j q' ≠ 0 → time j q = time j q' → q = q'
  data_inj : ∀ q j j', H j q ≠ 0 → H j' q ≠ 0 → time j q = time j' q → j = j'

section Parity

variable {D : Type} [Fintype D] {r T : ℕ} {H : Fin r → D → ZMod 2}

/-- The number of common data qubits of two checks on which the gate of the first comes first. -/
def Schedule.early (S : Schedule H T) (g h : Fin r) : ℕ :=
  (Finset.univ.filter fun q => H g q ≠ 0 ∧ H h q ≠ 0 ∧ S.time g q < S.time h q).card

/-- The parity condition: on an even number of common data qubits the `X` check comes first. -/
def Schedule.Balanced (S : Schedule H T) (kind : Fin r → Bool) : Prop :=
  ∀ g h, kind g = false → kind h = true → Even (S.early g h)

/-- For commuting checks the parity condition can also be read with the `Z` check first. -/
lemma Schedule.early_comm (S : Schedule H T) {g h : Fin r} (hgh : g ≠ h)
    (h0 : ∑ q, H g q * H h q = 0) : ((S.early g h : ℕ) : ZMod 2) = ((S.early h g : ℕ) : ZMod 2) := by
  classical
  unfold Schedule.early
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  have h1 : ∀ q, (if H g q ≠ 0 ∧ H h q ≠ 0 ∧ S.time g q < S.time h q then (1 : ZMod 2) else 0) =
      (if H h q ≠ 0 ∧ H g q ≠ 0 ∧ S.time h q < S.time g q then 1 else 0) + H g q * H h q := by
    intro q
    by_cases e1 : H g q = 0
    · simp [e1]
    by_cases e2 : H h q = 0
    · simp [e2]
    have e3 := (zmod2_cases (H g q)).resolve_left e1
    have e4 := (zmod2_cases (H h q)).resolve_left e2
    rcases lt_trichotomy (S.time g q) (S.time h q) with h2 | h2 | h2
    · simp [e3, e4, h2, not_lt.mpr h2.le]
    · exact absurd (S.data_inj q g h e1 e2 h2) hgh
    · rw [if_neg fun h' => absurd h'.2.2 (not_lt.mpr h2.le), if_pos ⟨e2, e1, h2⟩, e3, e4]
      rfl
  rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_add_distrib, h0, add_zero]

end Parity

/-! ### Layers of CNOT gates -/

/-- The bit as an additive map. -/
def btH : Fin 2 →+ ZMod 2 := ⟨⟨bt, bt_zero⟩, bt_add⟩

lemma bt_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 2) : bt (∑ i ∈ s, f i) = ∑ i ∈ s, bt (f i) :=
  map_sum btH f s

lemma bt_ite (p : Prop) [Decidable p] (a : Fin 2) : bt (if p then a else 0) = if p then bt a else 0 := by
  split_ifs <;> rfl

section Layers

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {N : ℕ} (cd : Coding V N)

omit [Fintype V] in
/-- The outcomes and Kraus labels of an operation of a program. -/
lemma gateOp_pos (dec : ℕ → V) (ρ : ℕ → ZMod 2) (g : Gate) :
    0 < (gateOp dec ρ g).nOut ∧ 0 < (gateOp dec ρ g).nKr := by
  cases g <;> exact ⟨by simp [gateOp, prepOp, cxOp, measP, fixOp], by
    simp [gateOp, prepOp, cxOp, measP, fixOp]⟩

omit [Fintype D] [DecidableEq D] in
lemma layer_cons {dec : ℕ → V} {g : Gate} {l : List Gate} (h : LayerValid G dec (g :: l))
    (h' : LayerValid G dec l) (ρ : ℕ → ZMod 2)
    (o : (i : Fin (g :: l).length) → Fin (gateOp dec ρ ((g :: l).get i)).nOut)
    (a : (i : Fin (g :: l).length) → Fin (gateOp dec ρ ((g :: l).get i)).nKr)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) :
    (layerOf G dec ρ (g :: l) h).op o a * A =
      embedOp (gateOp dec ρ g).sites ((gateOp dec ρ g).kraus (o 0) (a 0)) *
        ((layerOf G dec ρ l h').op (fun i => o i.succ) (fun i => a i.succ) * A) := by
  have e3 : (List.ofFn fun i : Fin (g :: l).length =>
      embedOp (gateOp dec ρ ((g :: l).get i)).sites
        ((gateOp dec ρ ((g :: l).get i)).kraus (o i) (a i))).prod =
      embedOp (gateOp dec ρ g).sites ((gateOp dec ρ g).kraus (o 0) (a 0)) *
        (List.ofFn fun i : Fin l.length => embedOp (gateOp dec ρ (l.get i)).sites
          ((gateOp dec ρ (l.get i)).kraus (o i.succ) (a i.succ))).prod := by
    change (List.ofFn fun i : Fin (l.length + 1) => _).prod = _
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  rw [← Matrix.mul_assoc]
  exact congrArg (· * A) e3

/-- The CNOT gate of a pair of a control and a target. -/
def cxg (p : V × V) : Gate := .cx (cd.enc p.1) (cd.enc p.2)

omit [Fintype V] in
/-- The configuration that a layer of CNOT gates turns into `x`. -/
def pull (l : List (V × V)) (x : V → Fin 2) : V → Fin 2 := fun v =>
  x v + (l.map fun p => if p.2 = v then x p.1 else 0).sum

/-- The same for a list of layers, the first one first in time. -/
def pulls : List (List (V × V)) → (V → Fin 2) → V → Fin 2
  | [], x => x
  | l :: Ls, x => pull l (pulls Ls x)

omit [Fintype V] in
lemma validTail {dec : ℕ → V} {g : Gate} {l : List Gate} (h : LayerValid G dec (g :: l)) :
    LayerValid G dec l :=
  ⟨fun g' hg => h.legal g' (List.mem_cons_of_mem _ hg), (List.pairwise_cons.mp h.disj).2⟩

omit [Fintype D] [DecidableEq D] in
/-- **The action of a layer of CNOT gates.** -/
lemma cx_layer : ∀ (l : List (V × V)) (h : LayerValid G cd.dec (l.map (cxg cd))) (ρ : ℕ → ZMod 2)
    (o : (i : Fin (l.map (cxg cd)).length) → Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nOut)
    (a : (i : Fin (l.map (cxg cd)).length) → Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nKr)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2),
    ((layerOf G cd.dec ρ (l.map (cxg cd)) h).op o a * A) x y = A (pull l x) y
  | [], _, _, _, _, A, x, y => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
    rw [Matrix.one_mul]
    congr 1
    funext v
    simp [pull]
  | p :: l, h, ρ, o, a, A, x, y => by
    have h' : LayerValid G cd.dec (l.map (cxg cd)) := validTail h
    have e1 := congrFun (congrFun (layer_cons (l := l.map (cxg cd)) (g := cxg cd p) h h' ρ o a A) x) y
    refine e1.trans ?_
    have hadj : G.Adj (cd.dec (cd.enc p.1)) (cd.dec (cd.enc p.2)) := h.legal _ List.mem_cons_self
    have hne : cd.dec (cd.enc p.1) ≠ cd.dec (cd.enc p.2) := G.ne_of_adj hadj
    have h1 : ∀ o' a', (gateOp cd.dec ρ (cxg cd p)).kraus o' a' =
        QOp.cnotOn ⟨cd.dec (cd.enc p.1), Finset.mem_insert_self _ _⟩
          ⟨cd.dec (cd.enc p.2), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :=
      fun _ _ => if_neg hne
    refine (congrFun (congrFun (congrArg (fun M => embedOp (gateOp cd.dec ρ (cxg cd p)).sites M *
      ((layerOf G cd.dec ρ (l.map (cxg cd)) h').op (fun i => o i.succ) (fun i => a i.succ) * A))
      (h1 (o ⟨0, Nat.succ_pos _⟩) (a ⟨0, Nat.succ_pos _⟩))) x) y).trans ?_
    refine (act_cx hne _ x y).trans ?_
    refine (cx_layer l h' ρ (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
      (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A _ y).trans ?_
    congr 1
    rw [cd.dec_enc] at hne ⊢
    rw [cd.dec_enc] at hne ⊢
    funext v
    unfold pull
    rw [List.map_cons, List.sum_cons]
    have h2 : (l.map fun p' => if p'.2 = v then
        Function.update x p.2 (x p.2 + x p.1) p'.1 else 0) =
        l.map fun p' => if p'.2 = v then x p'.1 else 0 := by
      refine List.map_congr_left fun p' hp' => ?_
      have h3 := (List.pairwise_cons.mp h.disj).1 (cxg cd p') (List.mem_map_of_mem hp')
      have h4 : p'.1 ≠ p.2 := by
        intro h5
        have h6 : p.2 ∈ (cxg cd p).sites cd.dec := by
          change p.2 ∈ ({cd.dec (cd.enc p.1), cd.dec (cd.enc p.2)} : Finset V)
          rw [cd.dec_enc, cd.dec_enc]; simp
        have h7 : p.2 ∈ (cxg cd p').sites cd.dec := by
          change p.2 ∈ ({cd.dec (cd.enc p'.1), cd.dec (cd.enc p'.2)} : Finset V)
          rw [cd.dec_enc, cd.dec_enc, h5]; simp
        exact Finset.disjoint_left.mp h3 h6 h7
      rw [Function.update_of_ne h4]
    rw [h2]
    by_cases hv : v = p.2
    · subst hv
      rw [Function.update_self, if_pos rfl, add_assoc]
    · rw [Function.update_of_ne hv, if_neg (Ne.symm hv), zero_add]

/-- Trajectories pass through layers of CNOT gates in a unique way. -/
lemma cx_layers {R : Type} (rep : (ℕ → ZMod 2) → R) (P' : List (List Gate))
    (hV' : ∀ l ∈ P', LayerValid G cd.dec l) : ∀ (Ls : List (List (V × V)))
    (hV : ∀ l ∈ Ls.map (List.map (cxg cd)) ++ P', LayerValid G cd.dec l) (ρ ρ' : ℕ → ZMod 2),
    ρ = ρ' →
    (∀ β : (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).Traj,
      ∃ β' : (progTree G cd.dec rep P' hV' ρ').Traj,
        (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).report β =
          (progTree G cd.dec rep P' hV' ρ').report β' ∧
        ∀ A A' : Matrix (V → Fin 2) (D → Fin 2) ℂ, (∀ x y, A' x y = A (pulls Ls x) y) →
          (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).op β * A =
            (progTree G cd.dec rep P' hV' ρ').op β' * A') ∧
    (∀ β' : (progTree G cd.dec rep P' hV' ρ').Traj,
      ∃ β : (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).Traj,
        (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).report β =
          (progTree G cd.dec rep P' hV' ρ').report β' ∧
        ∀ A A' : Matrix (V → Fin 2) (D → Fin 2) ℂ, (∀ x y, A' x y = A (pulls Ls x) y) →
          (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV ρ).op β * A =
            (progTree G cd.dec rep P' hV' ρ').op β' * A')
  | [], hV, ρ, _, rfl => ⟨fun β => ⟨β, rfl, fun A A' h => by
        have : A' = A := by ext x y; exact h x y
        rw [this]; rfl⟩, fun β => ⟨β, rfl, fun A A' h => by
        have : A' = A := by ext x y; exact h x y
        rw [this]; rfl⟩⟩
  | l :: Ls, hV, ρ, ρ', hρ => by
    have hl : LayerValid G cd.dec (l.map (cxg cd)) := hV _ List.mem_cons_self
    have hV1 : ∀ l' ∈ Ls.map (List.map (cxg cd)) ++ P', LayerValid G cd.dec l' :=
      fun l' h => hV l' (List.mem_cons_of_mem _ h)
    have hrec : ∀ o, record (l.map (cxg cd)) o ρ = ρ' := fun o => by
      rw [record_of_noMeas _ o ρ fun g hg => ?_, hρ]
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      rfl
    have key : ∀ (o : (i : Fin (l.map (cxg cd)).length) →
          Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nOut)
        (a : (i : Fin (l.map (cxg cd)).length) →
          Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nKr)
        (β1 : (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV1
          (record (l.map (cxg cd)) (fun i => (o i).val) ρ)).Traj)
        (β' : (progTree G cd.dec rep P' hV' ρ').Traj),
        (∀ A A' : Matrix (V → Fin 2) (D → Fin 2) ℂ, (∀ x y, A' x y = A (pulls Ls x) y) →
          (progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV1 _).op β1 * A =
            (progTree G cd.dec rep P' hV' ρ').op β' * A') →
        ∀ A A' : Matrix (V → Fin 2) (D → Fin 2) ℂ, (∀ x y, A' x y = A (pulls (l :: Ls) x) y) →
          ((progTree G cd.dec rep (Ls.map (List.map (cxg cd)) ++ P') hV1 _).op β1 *
            (layerOf G cd.dec ρ (l.map (cxg cd)) hl).op o a) * A =
            (progTree G cd.dec rep P' hV' ρ').op β' * A' := by
      intro o a β1 β' h A A' hA
      rw [Matrix.mul_assoc]
      refine h _ _ fun x y => ?_
      rw [cx_layer cd l hl ρ o a A, hA]
      rfl
    constructor
    · rintro ⟨o, a, β1⟩
      obtain ⟨β', h1, h2⟩ := (cx_layers rep P' hV' Ls hV1 _ ρ' (hrec fun i => (o i).val)).1 β1
      exact ⟨β', h1, key o a β1 β' h2⟩
    · intro β'
      let o : (i : Fin (l.map (cxg cd)).length) → Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nOut :=
        fun i => ⟨0, (gateOp_pos cd.dec ρ _).1⟩
      let a : (i : Fin (l.map (cxg cd)).length) → Fin (gateOp cd.dec ρ ((l.map (cxg cd)).get i)).nKr :=
        fun i => ⟨0, (gateOp_pos cd.dec ρ _).2⟩
      obtain ⟨β1, h1, h2⟩ := (cx_layers rep P' hV' Ls hV1 _ ρ' (hrec fun i => (o i).val)).2 β'
      exact ⟨⟨o, a, β1⟩, h1, key o a β1 β' h2⟩

end Layers

end C3
