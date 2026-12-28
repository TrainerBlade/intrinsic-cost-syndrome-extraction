import C3.New.SeparatedCircuit

/-!
# Check qubits together with direct measurements of `Z Z` on edges

The circuits of the small examples in Appendix C measure some products of `Z` with one check qubit each and others by a
single two-qubit measurement on an edge between two data qubits.  Here `r` checks with the rows `H` have check qubits,
and the layers `Ls` contain direct measurements of `Z_a Z_b`, each with its own register.  The circuit is exact for
every list of `Z` checks whose values are the reported functions of the measured parities (`direct_exact`).  It is a
circuit of the measurement model of Delfosse, Beverland and Tremblay (`direct_dbt`).
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Append

variable {V D : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {dec : ℕ → V} {R : Type}
  {rep : (ℕ → ZMod 2) → R}

/-- Two programs one after the other. -/
lemma triple_append {P' : List (List Gate)} (hP' : ∀ l ∈ P', LayerValid G dec l)
    {Θ : (ℕ → ZMod 2) → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop} {Ψ : R → Matrix (V → Fin 2) (D → Fin 2) ℂ → Prop}
    (h' : Triple dec rep P' hP' Θ Ψ) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (hPP : ∀ l ∈ P ++ P', LayerValid G dec l)
      (ρ : ℕ → ZMod 2) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ)
      (_ : ∀ β, Θ ((progTree G dec (fun ρ => ρ) P hP ρ).report β) ((progTree G dec (fun ρ => ρ) P hP ρ).op β * A))
      (β : (progTree G dec rep (P ++ P') hPP ρ).Traj),
      Ψ ((progTree G dec rep (P ++ P') hPP ρ).report β) ((progTree G dec rep (P ++ P') hPP ρ).op β * A)
  | [], _, _, ρ, A, h, β => by
    have h1 := h' ρ β A (by
      have := h PUnit.unit
      change Θ ρ ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) at this
      rwa [Matrix.one_mul] at this)
    exact h1
  | l :: P, hP, hPP, ρ, A, h, ⟨o, a, β⟩ => by
    have h1 := triple_append hP' h' P (fun l' hl => hP l' (List.mem_cons_of_mem _ hl))
      (fun l' hl => hPP l' (List.mem_cons_of_mem _ hl)) (record l (fun i => (o i).val) ρ)
      ((layerOf G dec ρ l (hP l List.mem_cons_self)).op o a * A) (fun β' => by
        have h2 := h ⟨o, a, β'⟩
        change Θ _ (((progTree G dec (fun ρ => ρ) P _ (record l (fun i => (o i).val) ρ)).op β' *
          (layerOf G dec ρ l _).op o a) * A) at h2
        rw [Matrix.mul_assoc] at h2
        exact h2) β
    rw [← Matrix.mul_assoc] at h1
    exact h1

end Append

section Direct

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {N : ℕ} (cd : Coding V N)

/-- The measurement of `Z_a Z_b` with the register `p.2.2`. -/
def dm (pos : D ↪ V) (cd : Coding V N) (p : D × D × ℕ) : Gate := .m2 false (cd.enc (pos p.1)) (cd.enc (pos p.2.1)) p.2.2

lemma dt_pair {S : Type*} [Fintype S] [DecidableEq S] {u v : S} (h : u ≠ v) (x : S → Fin 2) :
    dt (ind {u, v}) x = bt (x u) + bt (x v) := by
  rw [dt_ind, Finset.sum_pair h]

lemma gate_mzz {dec : ℕ → V} (ρ : ℕ → ZMod 2) {n m k : ℕ} {u v : V} (hu : dec n = u) (hv : dec m = v) (h : u ≠ v)
    (o : Fin (gateOp dec ρ (.m2 false n m k)).nOut) (a : Fin (gateOp dec ρ (.m2 false n m k)).nKr)
    (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2) :
    (embedOp (gateOp dec ρ (.m2 false n m k)).sites ((gateOp dec ρ (.m2 false n m k)).kraus o a) * A) x y =
      if bt (x u) + bt (x v) = ((o : ℕ) : ZMod 2) then A x y else 0 := by
  subst hu hv
  rw [← dt_pair h]
  exact act_measZ {dec n, dec m} ((o : ℕ) : ZMod 2) A x y

lemma record_dm_other {k : ℕ} {ρ : ℕ → ZMod 2} : ∀ (l : List (D × D × ℕ)) (_ : ∀ p ∈ l, p.2.2 ≠ k)
    (o : Fin (l.map (dm pos cd)).length → ℕ), record (l.map (dm pos cd)) o ρ k = ρ k
  | [], _, _ => rfl
  | p :: l, h, o => by
    change Function.update (record (l.map (dm pos cd)) (fun k => o k.succ) ρ) p.2.2 _ k = _
    rw [Function.update_of_ne fun h2 => h p List.mem_cons_self h2.symm]
    exact record_dm_other l (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

/-- **A layer of direct measurements** keeps the configurations with the recorded parities. -/
lemma dm_layer : ∀ (l : List (D × D × ℕ)) (_ : (l.map fun p => p.2.2).Nodup) (_ : ∀ p ∈ l, p.1 ≠ p.2.1)
      (h : LayerValid G cd.dec (l.map (dm pos cd))) (ρ : ℕ → ZMod 2)
      (o : (i : Fin (l.map (dm pos cd)).length) → Fin (gateOp cd.dec ρ ((l.map (dm pos cd)).get i)).nOut)
      (a : (i : Fin (l.map (dm pos cd)).length) → Fin (gateOp cd.dec ρ ((l.map (dm pos cd)).get i)).nKr)
      (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) (x : V → Fin 2) (y : D → Fin 2),
      ((layerOf G cd.dec ρ (l.map (dm pos cd)) h).op o a * A) x y =
        if ∀ p ∈ l, bt (x (pos p.1)) + bt (x (pos p.2.1)) = record (l.map (dm pos cd)) (fun i => (o i).val) ρ p.2.2
          then A x y else 0
  | [], _, _, _, ρ, _, _, A, x, y => by
    change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
    rw [Matrix.one_mul, if_pos (by simp)]
  | p :: l, hl, hne, h, ρ, o, a, A, x, y => by
    have h' : LayerValid G cd.dec (l.map (dm pos cd)) := validTail h
    have hl' : (l.map fun p => p.2.2).Nodup := (List.nodup_cons.mp hl).2
    have hp : ∀ q ∈ l, q.2.2 ≠ p.2.2 := fun q hq h2 =>
      (List.nodup_cons.mp hl).1 (List.mem_map.mpr ⟨q, hq, h2⟩)
    have IH := dm_layer l hl' (fun q hq => hne q (List.mem_cons_of_mem _ hq)) h' ρ
      (fun i => o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (fun i => a ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) A x y
    set u1 := record (l.map (dm pos cd)) (fun i => (o ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩).val) ρ with hu1
    let o0 : ZMod 2 := (((o ⟨0, Nat.succ_pos _⟩).val : ℕ) : ZMod 2)
    have hu : record ((p :: l).map (dm pos cd)) (fun i => (o i).val) ρ = Function.update u1 p.2.2 o0 := rfl
    have hu0 : Function.update u1 p.2.2 o0 p.2.2 = o0 := Function.update_self _ _ _
    have hu' : ∀ q ∈ l, Function.update u1 p.2.2 o0 q.2.2 = u1 q.2.2 := fun q hq =>
      Function.update_of_ne (hp q hq) _ _
    rw [hu]
    have e1 := congrFun (congrFun (layer_cons (g := dm pos cd p) (l := l.map (dm pos cd)) h h' ρ o a A) x) y
    refine (e1.trans (gate_mzz ρ (cd.dec_enc (pos p.1)) (cd.dec_enc (pos p.2.1))
      (fun h3 => hne p List.mem_cons_self (pos.injective h3)) _ _ _ x y)).trans ?_
    refine (congrArg (fun t => if bt (x (pos p.1)) + bt (x (pos p.2.1)) = o0 then t else 0) IH).trans ?_
    have h3 : (∀ q ∈ p :: l, bt (x (pos q.1)) + bt (x (pos q.2.1)) = Function.update u1 p.2.2 o0 q.2.2) ↔
        bt (x (pos p.1)) + bt (x (pos p.2.1)) = o0 ∧ ∀ q ∈ l, bt (x (pos q.1)) + bt (x (pos q.2.1)) = u1 q.2.2 := by
      rw [List.forall_mem_cons, hu0]
      exact and_congr_right fun _ => forall₂_congr fun q hq => by rw [hu' q hq]
    by_cases h4 : bt (x (pos p.1)) + bt (x (pos p.2.1)) = o0
    · rw [if_pos h4]
      exact if_congr ((h3.trans (and_iff_right h4)).symm) rfl rfl
    · rw [if_neg h4, if_neg fun h5 => h4 (h3.mp h5).1]

/-- **Layers of direct measurements.**  Each measurement acts on an edge between two data qubits, the edges of a layer
are disjoint, and every measurement has its own register. -/
structure Direct (G : SimpleGraph V) (pos : D ↪ V) (r : ℕ) (Ls : List (List (D × D × ℕ))) : Prop where
  adj : ∀ l ∈ Ls, ∀ p ∈ l, G.Adj (pos p.1) (pos p.2.1)
  disj : ∀ l ∈ Ls, l.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2.1 ∧ p.2.1 ≠ q.1 ∧ p.2.1 ≠ q.2.1
  reg : (Ls.flatten.map fun p => p.2.2).Nodup
  new : ∀ p ∈ Ls.flatten, r ≤ p.2.2

variable {r : ℕ} {Ls : List (List (D × D × ℕ))}

lemma Direct.valid (h : Direct G pos r Ls) : ∀ l ∈ Ls.map (List.map (dm pos cd)), LayerValid G cd.dec l := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  refine ⟨fun g hg => ?_, List.pairwise_map.mpr ((h.disj l' hl').imp fun {p q} hpq => ?_)⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    change G.Adj (cd.dec (cd.enc (pos p.1))) (cd.dec (cd.enc (pos p.2.1)))
    rw [cd.dec_enc, cd.dec_enc]
    exact h.adj l' hl' p hp
  · change Disjoint ({cd.dec (cd.enc (pos p.1)), cd.dec (cd.enc (pos p.2.1))} : Finset V)
      {cd.dec (cd.enc (pos q.1)), cd.dec (cd.enc (pos q.2.1))}
    rw [cd.dec_enc, cd.dec_enc, cd.dec_enc, cd.dec_enc]
    obtain ⟨h1, h2, h3, h4⟩ := hpq
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases Finset.mem_insert.mp hv with rfl | hv <;> rcases Finset.mem_insert.mp hv' with h5 | h5
    · exact h1 (pos.injective h5)
    · exact h2 (pos.injective (Finset.mem_singleton.mp h5))
    · exact h3 (pos.injective ((Finset.mem_singleton.mp hv).symm.trans h5))
    · exact h4 (pos.injective ((Finset.mem_singleton.mp hv).symm.trans (Finset.mem_singleton.mp h5)))

/-- **All layers of direct measurements** keep the configurations with the recorded parities. -/
lemma directs_spec {R : Type} (rep : (ℕ → ZMod 2) → R) : ∀ (Ls : List (List (D × D × ℕ)))
    (_ : (Ls.flatten.map fun p => p.2.2).Nodup) (_ : ∀ p ∈ Ls.flatten, p.1 ≠ p.2.1)
    (h : ∀ l ∈ Ls.map (List.map (dm pos cd)), LayerValid G cd.dec l) (ρ : ℕ → ZMod 2)
    (β : (progTree G cd.dec rep (Ls.map (List.map (dm pos cd))) h ρ).Traj) (A : Matrix (V → Fin 2) (D → Fin 2) ℂ),
    ∃ ρ' : ℕ → ZMod 2, (progTree G cd.dec rep (Ls.map (List.map (dm pos cd))) h ρ).report β = rep ρ' ∧
      (∀ k, (∀ p ∈ Ls.flatten, p.2.2 ≠ k) → ρ' k = ρ k) ∧ ∀ x y,
        ((progTree G cd.dec rep (Ls.map (List.map (dm pos cd))) h ρ).op β * A) x y =
          if ∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ' p.2.2 then A x y else 0
  | [], _, _, _, ρ, _, A => ⟨ρ, rfl, fun _ _ => rfl, fun x y => by
      change ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) * A) x y = _
      rw [Matrix.one_mul, if_pos (by simp)]⟩
  | l :: Ls, hreg, hne, h, ρ, ⟨o, a, β⟩, A => by
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hreg
    obtain ⟨h1, h2, h3⟩ := hreg
    have hv : LayerValid G cd.dec (l.map (dm pos cd)) := h _ List.mem_cons_self
    set ρ1 := record (l.map (dm pos cd)) (fun i => (o i).val) ρ with hρ1
    obtain ⟨ρ', e1, e2, e3⟩ := directs_spec rep Ls h2
      (fun p hp => hne p (by rw [List.flatten_cons]; exact List.mem_append_right _ hp))
      (fun l' hl => h l' (List.mem_cons_of_mem _ hl)) ρ1 β ((layerOf G cd.dec ρ (l.map (dm pos cd)) hv).op o a * A)
    have hl : ∀ p ∈ l, ρ' p.2.2 = ρ1 p.2.2 := fun p hp => e2 _ fun q hq h4 =>
      h3 _ (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (List.mem_map.mpr ⟨q, hq, rfl⟩) h4.symm
    refine ⟨ρ', e1, fun k hk => ?_, fun x y => ?_⟩
    · rw [e2 k fun p hp => hk p (by rw [List.flatten_cons]; exact List.mem_append_right _ hp), hρ1]
      exact record_dm_other cd l (fun p hp => hk p (by rw [List.flatten_cons]; exact List.mem_append_left _ hp)) _
    · have e4 := e3 x y
      rw [← Matrix.mul_assoc] at e4
      refine e4.trans ?_
      have e5 := dm_layer cd l h1 (fun p hp => hne p (by rw [List.flatten_cons]; exact List.mem_append_left _ hp))
        hv ρ o a A x y
      rw [← hρ1] at e5
      rw [e5]
      have e6 : (∀ p ∈ (l :: Ls).flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ' p.2.2) ↔
          (∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ' p.2.2) ∧
            ∀ p ∈ l, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ1 p.2.2 := by
        rw [List.flatten_cons]
        constructor
        · exact fun h5 => ⟨fun p hp => h5 p (List.mem_append_right _ hp), fun p hp =>
            (h5 p (List.mem_append_left _ hp)).trans (hl p hp)⟩
        · rintro ⟨h5, h6⟩ p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact (h6 p hp).trans (hl p hp).symm
          · exact h5 p hp
      by_cases h7 : ∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ' p.2.2
      · rw [if_pos h7]
        exact if_congr ((e6.trans (and_iff_right h7)).symm) rfl rfl
      · rw [if_neg h7, if_neg fun h8 => h7 (e6.mp h8).1]

end Direct

/-! ### The circuit -/

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {r T : ℕ} {H : Fin r → D → ZMod 2} (S : Schedule H T) (E : CheckSites G pos H) {N : ℕ}
  (cd : Coding V N) {Ls : List (List (D × D × ℕ))} (hL : Direct G pos r Ls)

/-- All checks are products of `Z`. -/
abbrev allZ (r : ℕ) : Fin r → Bool := fun _ => true

/-- The program: the checks with check qubits, and then the direct measurements. -/
noncomputable def pairProg (Ls : List (List (D × D × ℕ))) : List (List Gate) :=
  S.separated (allZ r) E cd ++ Ls.map (List.map (dm pos cd))

lemma pairProg_valid (hL : Direct G pos r Ls) : ∀ l ∈ pairProg S E cd Ls, LayerValid G cd.dec l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact S.separated_valid (allZ r) E cd l hl
  · exact hL.valid cd l hl

/-- **The circuit with check qubits and direct measurements.** -/
noncomputable def pairCircuit {R : Type} (rep : (ℕ → ZMod 2) → R) : HwCircuit G pos R :=
  suppliedStart (allZ r) E (progTree G cd.dec rep (pairProg S E cd Ls) (pairProg_valid S E cd hL) 0)

lemma dataOp_allZ (H : Fin r → D → ZMod 2) (u : Fin r → ZMod 2) (d y : D → Fin 2) :
    dataOp (allZ r) H u d y = if ∀ j, dt (mb (H j)) d = u j then atInput y d else 0 := by
  classical
  unfold dataOp
  have h1 : checksOf (allZ r) false = [] := by
    unfold checksOf
    rw [List.filter_eq_nil_iff]
    intro j _
    simp
  rw [h1]
  exact if_congr (by simp) rfl rfl

/-- **Every trajectory** keeps the configurations with the recorded parities and leaves the check qubits in their
initial states. -/
theorem direct_spec {R : Type} (rep : (ℕ → ZMod 2) → R) (β : (progTree G cd.dec rep (pairProg S E cd Ls)
      (pairProg_valid S E cd hL) 0).Traj) :
    ∃ (ρ : ℕ → ZMod 2) (c : ℂ), (progTree G cd.dec rep (pairProg S E cd Ls) (pairProg_valid S E cd hL) 0).report β =
        rep ρ ∧ ∀ x y, ((progTree G cd.dec rep (pairProg S E cd Ls) (pairProg_valid S E cd hL) 0).op β *
          startM (allZ r) E) x y = c * (if (∀ j : Fin r, dt (mb (H j)) (datBits pos x) = ρ j.val) ∧
            ∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ p.2.2 then atInput y (datBits pos x) else 0) *
              amp (allZ r) E x := by
  classical
  have hne : ∀ p ∈ Ls.flatten, p.1 ≠ p.2.1 := fun p hp h => by
    obtain ⟨l, hl, hp⟩ := List.mem_flatten.mp hp
    exact G.ne_of_adj (hL.adj l hl p hp) (congrArg pos h)
  refine triple_append (rep := rep) (hL.valid cd)
    (Θ := fun ρ A => ∃ c : ℂ, ∀ x y, A x y = c * dataOp (allZ r) H (fun j => ρ j.val) (datBits pos x) y * amp (allZ r) E x)
    (Ψ := fun s A => ∃ (ρ : ℕ → ZMod 2) (c : ℂ), s = rep ρ ∧ ∀ x y, A x y = c * (if (∀ j : Fin r,
      dt (mb (H j)) (datBits pos x) = ρ j.val) ∧ ∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ p.2.2 then
        atInput y (datBits pos x) else 0) * amp (allZ r) E x) ?_ (S.separated (allZ r) E cd)
    (S.separated_valid (allZ r) E cd) _ 0 (startM (allZ r) E) ?_ β
  · rintro ρ β A ⟨c, hA⟩
    obtain ⟨ρ', e1, e2, e3⟩ := directs_spec cd rep Ls hL.reg hne (hL.valid cd) ρ β A
    refine ⟨ρ', c, e1, fun x y => ?_⟩
    have h1 : ∀ j : Fin r, ρ' j.val = ρ j.val := fun j => e2 _ fun p hp h =>
      absurd (hL.new p hp) (by rw [h]; exact Nat.not_le.mpr j.2)
    rw [e3, hA, dataOp_allZ]
    by_cases h2 : ∀ p ∈ Ls.flatten, bt (x (pos p.1)) + bt (x (pos p.2.1)) = ρ' p.2.2
    · rw [if_pos h2]
      congr 2
      refine if_congr ?_ rfl rfl
      rw [and_iff_left h2]
      exact forall_congr' fun j => by rw [h1 j]
    · rw [if_neg h2, if_neg fun h3 => h2 h3.2, mul_zero, zero_mul]
  · intro β
    obtain ⟨ρ, c, e1, e2⟩ := S.separated_triple (allZ r) E cd (fun ρ => ρ) 0 β (startM (allZ r) E) rfl
    exact ⟨c, by rw [e1]; exact e2⟩

/-- **Exactness.**  The circuit is exact for every list of `Z` checks whose values are the reported functions of the
measured parities. -/
theorem direct_exact {r' : ℕ} (H' : Fin r' → D → ZMod 2) (rep : (ℕ → ZMod 2) → Fin r' → ZMod 2)
    (hrep : ∀ (ρ : ℕ → ZMod 2) (d : D → Fin 2), ((∀ j : Fin r, dt (mb (H j)) d = ρ j.val) ∧
      ∀ p ∈ Ls.flatten, bt (d p.1) + bt (d p.2.1) = ρ p.2.2) ↔ ∀ i, dt (mb (H' i)) d = rep ρ i) :
    (pairCircuit S E cd hL rep).IsExact (cssCode (allZ r') H' 0) := by
  classical
  have hC : (cssCode (allZ r') H' 0).Commuting := css_commuting _ _ _ fun i j hi _ => absurd hi (by simp)
  refine exact_of_prop _ hC _ fun β => ?_
  obtain ⟨k, t, b⟩ := β
  obtain ⟨ρ, c, h1, h2⟩ := direct_spec S E cd hL rep t
  obtain ⟨z, hz⟩ := dataOp_prop (allZ r') 0 hC (rep ρ)
  have h3 : (fun j : Fin r' => rep ρ j + (0 : Fin r' → ZMod 2) j) = rep ρ := funext fun j => add_zero _
  rw [h3] at hz
  have hz0 : ∀ x : D → Fin 2, amp (allZ r) E (fullCfg pos x b) = ∏ w : Anc pos, supplied (allZ r) E w.1 (b w) := fun x => by
    unfold amp
    exact Finset.prod_congr rfl fun w _ => by rw [fullCfg_anc]
  refine ⟨c * (∏ w : Anc pos, supplied (allZ r) E w.1 (b w)) * z, ?_⟩
  ext x y
  refine (sum_start (allZ r) E _ t (fullCfg pos x b) y).trans ((h2 _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun s => c * (∏ w : Anc pos, supplied (allZ r) E w.1 (b w)) * z *
    (cssCode (allZ r') H' 0).proj s x y) h1).symm
  have h4 : datBits pos (fullCfg pos x b) = x := funext fun q => fullCfg_data pos x b q
  have h5 := congrFun (congrFun hz x) y
  rw [dataOp_allZ, Matrix.smul_apply, smul_eq_mul] at h5
  have h6 : ((∀ j : Fin r, dt (mb (H j)) (datBits pos (fullCfg pos x b)) = ρ j.val) ∧
      ∀ p ∈ Ls.flatten, bt (fullCfg pos x b (pos p.1)) + bt (fullCfg pos x b (pos p.2.1)) = ρ p.2.2) ↔
        ∀ i, dt (mb (H' i)) x = rep ρ i := by
    rw [← hrep ρ x, h4]
    refine and_congr_right fun _ => forall₂_congr fun p _ => ?_
    rw [fullCfg_data, fullCfg_data]
  rw [hz0, if_congr h6 rfl rfl, h4, h5]
  ring

/-- **The check qubits return to their initial states.** -/
theorem direct_returns {R : Type} (rep : (ℕ → ZMod 2) → R) : (pairCircuit S E cd hL rep).ReturnsAncillas := by
  classical
  intro k t
  obtain ⟨ρ, c, -, h2⟩ := direct_spec S E cd hL rep t
  refine ⟨fun d y => c * if (∀ j : Fin r, dt (mb (H j)) d = ρ j.val) ∧
    ∀ p ∈ Ls.flatten, bt (d p.1) + bt (d p.2.1) = ρ p.2.2 then atInput y d else 0, fun X y => ?_⟩
  exact (sum_start (allZ r) E _ t X y).trans (h2 X y)

/-- Every bit that is linear in the registers is a parity of outcomes. -/
theorem parities_of_registers {kind : Fin r → Bool} {E : CheckSites G pos H} {r' m : ℕ} {dec : ℕ → V}
    (P : List (List Gate)) (h : ∀ l ∈ P, LayerValid G dec l) (M : Matrix (Fin r') (Fin m) (ZMod 2)) :
    (suppliedStart kind E (progTree G dec (fun ρ => M.mulVec fun j : Fin m => ρ j.val) P h 0)).ReportsParities := by
  obtain ⟨n, B, A, h1⟩ := progTree_linear (G := G) (dec := dec) (rep := fun ρ => M.mulVec fun j : Fin m => ρ j.val) P
  refine ⟨n, M * Matrix.of fun j : Fin m => A j.val, fun t => ⟨(h1 h 0 t).1, (h1 h 0 t).2.trans ?_⟩⟩
  rw [← Matrix.mulVec_mulVec]
  congr 1
  funext j
  change B j.val * 0 + ∑ i, _ = _
  rw [mul_zero, zero_add]
  rfl

/-- **The circuit is a circuit of the measurement model of Delfosse, Beverland and Tremblay.** -/
theorem direct_dbt {r' m : ℕ} (M : Matrix (Fin r') (Fin m) (ZMod 2)) :
    (pairCircuit S E cd hL fun ρ => M.mulVec fun j : Fin m => ρ j.val).IsDBTCircuit := by
  set rep : (ℕ → ZMod 2) → Fin r' → ZMod 2 := fun ρ => M.mulVec fun j : Fin m => ρ j.val with hrep
  obtain ⟨h1, h2, h3, h4⟩ := S.separated_clifford (allZ r) E cd rep
  have hall : ∀ (Q : QOp V → Prop), (S.separatedCircuit (allZ r) E cd rep).AllPrims Q →
      (∀ u v : D, u ≠ v → Q (measP false {pos u, pos v})) → (pairCircuit S E cd hL rep).AllPrims Q := by
    intro Q hQ hQ'
    have happ : ∀ (P P' : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G cd.dec l) (hPP : ∀ l ∈ P ++ P', LayerValid G cd.dec l)
        (hP' : ∀ l ∈ P', ∀ g ∈ l, ∀ ρ, Q (gateOp cd.dec ρ g)) (ρ : ℕ → ZMod 2),
        (progTree G cd.dec rep P hP ρ).AllPrims Q → (progTree G cd.dec rep (P ++ P') hPP ρ).AllPrims Q := by
      intro P
      induction P with
      | nil => exact fun P' _ hPP hP' ρ _ => progTree_allPrims' Q P' hPP hP' ρ
      | cons l P ih =>
        intro P' hP hPP hP' ρ h
        exact ⟨h.1, fun o => ih P' _ _ hP' _ (h.2 o)⟩
    refine happ _ _ (S.separated_valid (allZ r) E cd) (pairProg_valid S E cd hL) (fun l hl g hg ρ => ?_) 0 hQ
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    change Q (measP false {cd.dec (cd.enc (pos p.1)), cd.dec (cd.enc (pos p.2.1))})
    rw [cd.dec_enc, cd.dec_enc]
    exact hQ' _ _ fun h => G.ne_of_adj (hL.adj l' hl' p hp) (congrArg pos h)
  refine ⟨hall _ h1 fun u v _ => Or.inr (Or.inl (measP_isPauliMeas _ _)), h3, h4, direct_returns S E cd hL rep,
    hall _ h2 fun u v huv hc _ => ?_, parities_of_registers _ _ M⟩
  change ({pos u, pos v} : Finset V).card = 1 at hc
  rw [Finset.card_pair fun h => huv (pos.injective h)] at hc
  exact absurd hc (by norm_num)

/-- **The number of layers**: at most `2 T + 5` layers for the check qubits, none if there are no check qubits, and one
layer for each layer of direct measurements. -/
theorem direct_depth {R : Type} (rep : (ℕ → ZMod 2) → R) :
    (pairCircuit S E cd hL rep).depth ≤ (if r = 0 then 0 else 2 * T + 5) + Ls.length := by
  unfold HwCircuit.depth
  refine Finset.sup_le fun β _ => ?_
  refine (progTree_layers _ (pairProg_valid S E cd hL) 0 β.2.1).le.trans ?_
  unfold pairProg
  rw [List.countP_append]
  refine Nat.add_le_add ?_ ((List.countP_le_length).trans (List.length_map _).le)
  split_ifs with h
  · refine (List.countP_eq_zero.mpr fun l hl => ?_).le
    have h1 : l = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro g hg
      subst h
      rcases S.separated_gates (allZ 0) E cd hl hg with ⟨j, -⟩ | ⟨j, -⟩ | ⟨j, -⟩ | ⟨j, -⟩ <;> exact j.elim0
    rw [h1]
    simp
  · refine (List.countP_le_length).trans ?_
    unfold Schedule.separated Schedule.gates
    simp only [List.length_cons, List.length_append, List.length_map, List.length_range, List.length_nil]
    omega

/-- **The number of layers with check qubits**: a preparation, `T` layers of CNOT gates, a readout and a correction, and
the layers of direct measurements. -/
theorem direct_depth_le {R : Type} (rep : (ℕ → ZMod 2) → R) : (pairCircuit S E cd hL rep).depth ≤ T + 3 + Ls.length := by
  unfold HwCircuit.depth
  refine Finset.sup_le fun β _ => ?_
  refine (progTree_layers _ (pairProg_valid S E cd hL) 0 β.2.1).le.trans ?_
  unfold pairProg
  rw [List.countP_append]
  refine Nat.add_le_add ?_ ((List.countP_le_length).trans (List.length_map _).le)
  have h1 : checksOf (allZ r) false = [] := by
    unfold checksOf
    rw [List.filter_eq_nil_iff]
    intro j _
    simp
  have h2 : ((S.gates (allZ r) E false).map (List.map (cxg cd))).countP (fun l => !l.isEmpty) = 0 := by
    refine List.countP_eq_zero.mpr fun l hl => ?_
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl'
    have h3 : (S.only (allZ r) false).edgesAt t = ∅ := by
      unfold Schedule.edgesAt
      refine Finset.filter_eq_empty_iff.mpr fun p _ h => ?_
      exact absurd (rowsOf_ne.mp h.1).1 (by simp)
    unfold Schedule.pairs
    rw [h3]
    simp
  unfold Schedule.separated
  rw [h1, List.countP_cons, List.countP_append, h2, List.countP_cons, List.countP_cons, List.countP_append]
  have h4 : ((S.gates (allZ r) E true).map (List.map (cxg cd))).countP (fun l => !l.isEmpty) ≤ T := by
    refine List.countP_le_length.trans ?_
    unfold Schedule.gates
    rw [List.length_map, List.length_map, List.length_range]
  have h5 : ([measL (allZ r) E cd (checksOf (allZ r) true), fixL (allZ r) E cd (checksOf (allZ r) true)] :
      List (List Gate)).countP (fun l => !l.isEmpty) ≤ 2 := List.countP_le_length
  have h6 : (if (!(prepL (allZ r) E cd (List.finRange r)).isEmpty) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h7 : (if (!(measL (allZ r) E cd ([] : List (Fin r))).isEmpty) = true then 1 else 0) = 0 := by simp [measL]
  have h8 : (if (!(fixL (allZ r) E cd ([] : List (Fin r))).isEmpty) = true then 1 else 0) = 0 := by simp [fixL]
  rw [h7, h8]
  omega

/-- **The number of layers without check qubits** is the number of nonempty layers of measurements. -/
theorem direct_depth_eq {R : Type} (rep : (ℕ → ZMod 2) → R) (hr : r = 0) :
    (pairCircuit S E cd hL rep).depth = Ls.countP fun l => !l.isEmpty := by
  have h0 : ∀ β : (pairCircuit S E cd hL rep).FTraj, (pairCircuit S E cd hL rep).tree.layers β.2.1 =
      Ls.countP fun l => !l.isEmpty := by
    intro β
    refine (progTree_layers _ (pairProg_valid S E cd hL) 0 β.2.1).trans ?_
    unfold pairProg
    rw [List.countP_append, List.countP_eq_zero.mpr fun l hl => ?_, zero_add, List.countP_map]
    · refine List.countP_congr fun l _ => ?_
      cases l <;> simp
    · have h1 : l = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro g hg
        subst hr
        rcases S.separated_gates (allZ 0) E cd hl hg with ⟨j, -⟩ | ⟨j, -⟩ | ⟨j, -⟩ | ⟨j, -⟩ <;> exact j.elim0
      rw [h1]
      simp
  obtain ⟨β₀, hβ₀⟩ := exists_K_ne_zero (pairCircuit S E cd hL rep)
  unfold HwCircuit.depth
  refine le_antisymm (Finset.sup_le fun β _ => (h0 β).le) ?_
  rw [← h0 β₀]
  exact Finset.le_sup (f := fun β : (pairCircuit S E cd hL rep).FTraj => (pairCircuit S E cd hL rep).tree.layers β.2.1)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩)

end Circuit

end C3
