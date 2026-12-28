import C3.New.TwoParty

/-!
# Theorem 9: interaction required across a bipartition

* `permLayer`: every party permutes its qubits at the same time; no operation between parties.
* `relocate`: a circuit on the qubits of the parties is carried to other qubits.  The data qubits move to storage, the circuit runs,
  and the data qubits return.  Every branch is zero or acts as a branch of the first circuit, with the same operations.
* `interaction_required`: the four parts of Theorem 9 for every commuting list of signed checks, with the model `Proto`.
-/

set_option linter.unusedSectionVars false

namespace C3.TwoParty

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc CheckP10 C3.Reg

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {anc anc' : P → ℕ} {R : Type}

/-! ### Every party moves its qubits -/

section Perm

variable (σ : Equiv.Perm (NQ D P anc)) (hσ : ∀ x, nOwner own (σ x) = nOwner own x)

/-- A configuration that has the given values on the qubits of one party. -/
def lone (own : D → P) (anc : P → ℕ) (p : P) (v : Loc own anc p) : NQ D P anc → Fin 2 :=
  (parts own anc).symm (Function.update (fun _ => (fun _ => 0, fun _ => 0)) p v)

lemma part_lone (p : P) (v : Loc own anc p) : part own anc p (lone own anc p v) = v := by
  have h := congrFun ((parts own anc).apply_symm_apply (Function.update (fun _ => (fun _ => 0, fun _ => 0)) p v)) p
  rw [Function.update_self] at h
  exact h

lemma part_eq_iff (p : P) (z z' : NQ D P anc → Fin 2) :
    part own anc p z = part own anc p z' ↔ ∀ x, nOwner own x = p → z x = z' x := by
  constructor
  · intro h x hx
    rcases x with q | ⟨p', i⟩
    · exact congrFun (congrArg Prod.fst h) ⟨q, hx⟩
    · have h1 : p' = p := hx
      subst h1
      exact congrFun (congrArg Prod.snd h) i
  · intro h
    exact Prod.ext (funext fun q => h (Sum.inl q.1) q.2) (funext fun i => h (Sum.inr ⟨p, i⟩) rfl)

/-- The permutation of the qubits of one party. -/
noncomputable def permK (p : P) (_ : Unit) : LocOp own anc p :=
  open Classical in fun u v => if u = part own anc p (lone own anc p v ∘ σ) then 1 else 0

include hσ in
lemma part_comp (p : P) (z z' : NQ D P anc → Fin 2) :
    part own anc p (z ∘ σ) = part own anc p (z' ∘ σ) ↔ part own anc p z = part own anc p z' := by
  rw [part_eq_iff, part_eq_iff]
  constructor
  · intro h x hx
    have h1 := h (σ.symm x) (by rw [← hσ, σ.apply_symm_apply]; exact hx)
    simpa using h1
  · intro h x hx
    exact h (σ x) (by rw [hσ]; exact hx)

include hσ in
lemma permK_tp (p : P) : ∑ o, (permK (own := own) σ p o)ᴴ * permK (own := own) σ p o = 1 := by
  classical
  rw [Fintype.sum_unique]
  ext v v'
  rw [Matrix.mul_apply, Finset.sum_eq_single (part own anc p (lone own anc p v' ∘ σ))]
  · simp only [Matrix.conjTranspose_apply, permK, if_true, mul_one]
    rw [Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero]
    refine if_congr ?_ rfl rfl
    rw [part_comp σ hσ, part_lone, part_lone]
    exact eq_comm
  · intro u _ hu
    simp only [permK]
    rw [if_neg hu, mul_zero]
  · exact fun h => absurd (mem_univ _) h

variable {ok : QOp (NQ D P anc) → Prop}

/-- One operation of every party, for any set of allowed operations that contains the operations of one party. -/
noncomputable def permLayer (hok : ∀ p : QOp (NQ D P anc), NetOk own anc (some ∅) p → ok p) : GLayer (NQ D P anc) ok where
  m := (partyLayer (some ∅) (permK (own := own) σ) (permK_tp σ hσ)).m
  prim := (partyLayer (some ∅) (permK (own := own) σ) (permK_tp σ hσ)).prim
  prim_ok i := hok _ ((partyLayer (some ∅) (permK (own := own) σ) (permK_tp σ hσ)).prim_ok i)
  disj := (partyLayer (some ∅) (permK (own := own) σ) (permK_tp σ hσ)).disj

lemma permLayer_op (hok : ∀ p : QOp (NQ D P anc), NetOk own anc (some ∅) p → ok p) (o : (permLayer σ hσ hok).Out)
    (a : (permLayer σ hσ hok).KIdx) (x y : NQ D P anc → Fin 2) :
    (permLayer σ hσ hok).op o a x y = open Classical in if x = y ∘ σ then 1 else 0 := by
  classical
  have h1 : (permLayer σ hσ hok).op o a = prodOp fun p => permK σ p () :=
    partyLayer_op (some ∅) (permK (own := own) σ) (permK_tp σ hσ) o a
  rw [h1]
  unfold prodOp permK
  have h2 : ∀ p, (part own anc p x = part own anc p (lone own anc p (part own anc p y) ∘ σ)) ↔
      part own anc p x = part own anc p (y ∘ σ) := by
    intro p
    rw [(part_comp σ hσ p _ y).mpr (part_lone p _)]
  simp only [h2]
  by_cases h : x = y ∘ σ
  · rw [if_pos h]
    exact prod_eq_one fun p _ => if_pos (by rw [h])
  · rw [if_neg h]
    have h3 : ∃ p, ¬ part own anc p x = part own anc p (y ∘ σ) := by
      by_contra h4
      push Not at h4
      exact h ((parts own anc).injective (funext h4))
    obtain ⟨p, hp⟩ := h3
    exact prod_eq_zero (mem_univ p) (if_neg hp)

lemma permLayer_local (hok : ∀ p : QOp (NQ D P anc), NetOk own anc (some ∅) p → ok p) (i : Fin (permLayer σ hσ hok).m) :
    ¬ NCrossing own ((permLayer σ hσ hok).prim i) :=
  partyLayer_local (some ∅) (permK (own := own) σ) (permK_tp σ hσ) i

end Perm

/-! ### Trajectories of two circuits in a row -/

lemma bind_traj {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R R' : Type} (f : R → GTree X ok R') (Q : QOp X → Prop) :
    ∀ (T : GTree X ok R) (β : (tbind T f).Traj), ∃ (β₁ : T.Traj) (β₂ : (f (T.report β₁)).Traj),
      (tbind T f).op β = (f (T.report β₁)).op β₂ * T.op β₁ ∧ (tbind T f).report β = (f (T.report β₁)).report β₂ ∧
      (tbind T f).countWith Q β = T.countWith Q β₁ + (f (T.report β₁)).countWith Q β₂ ∧
      (tbind T f).layersWith Q β = T.layersWith Q β₁ + (f (T.report β₁)).layersWith Q β₂
  | GTree.stop r, β => ⟨(), β, (Matrix.mul_one _).symm, rfl, (Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
  | GTree.step L next, ⟨o, a, β⟩ => by
      classical
      obtain ⟨β₁, β₂, h1, h2, h3, h4⟩ := bind_traj f Q (next o) β
      refine ⟨⟨o, a, β₁⟩, β₂, ?_, h2, ?_, ?_⟩
      · change (tbind (next o) f).op β * L.op o a = _ * ((next o).op β₁ * L.op o a)
        rw [h1, Matrix.mul_assoc]
        rfl
      · change (univ.filter fun i => Q (L.prim i)).card + (tbind (next o) f).countWith Q β =
          (univ.filter fun i => Q (L.prim i)).card + (next o).countWith Q β₁ + _
        rw [h3, Nat.add_assoc]
        rfl
      · change (if ∃ i, Q (L.prim i) then 1 else 0) + (tbind (next o) f).layersWith Q β =
          (if ∃ i, Q (L.prim i) then 1 else 0) + (next o).layersWith Q β₁ + _
        rw [h4, Nat.add_assoc]
        rfl
  | GTree.coin n p hp next, ⟨i, β⟩ => by
      obtain ⟨β₁, β₂, h1, h2, h3, h4⟩ := bind_traj f Q (next i) β
      refine ⟨⟨i, β₁⟩, β₂, ?_, h2, h3, h4⟩
      change ((Real.sqrt (p i) : ℝ) : ℂ) • (tbind (next i) f).op β = _ * (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β₁)
      rw [h1, Matrix.mul_smul]
      rfl

/-! ### Moving a circuit to other qubits -/

/-- All ancilla qubits start in `|0⟩`. -/
noncomputable def zero (P : Type) [Fintype P] [DecidableEq P] (anc : P → ℕ) : (NAnc P anc → Fin 2) → ℂ :=
  open Classical in fun a => if a = 0 then 1 else 0

lemma zero_norm : ∑ a, star (zero P anc a) * zero P anc a = 1 := by
  classical
  unfold zero
  simp

lemma run_zero {ok : QOp (NQ D P anc) → Prop} (T : GTree (NQ D P anc) ok R) (β : T.Traj × (NAnc P anc → Fin 2)) (x y : D → Fin 2) :
    runK T (zero P anc) β x y = T.op β.1 (Sum.elim x β.2) (Sum.elim y 0) := by
  classical
  unfold runK zero
  rw [Finset.sum_eq_single 0]
  · rw [if_pos rfl, mul_one]
  · intro a _ ha
    rw [if_neg ha, mul_zero]
  · exact fun h => absurd (mem_univ _) h

section Move

variable (f : NQ D P anc ↪ NQ D P anc') (hf : ∀ x, nOwner own (f x) = nOwner own x) (hd : ∀ q, ∃ w, f (Sum.inl q) = Sum.inr w)

/-- Every data qubit changes places with the qubit that stores it. -/
noncomputable def store (x : NQ D P anc') : NQ D P anc' :=
  open Classical in
  match x with
  | Sum.inl q => f (Sum.inl q)
  | Sum.inr w => if h : ∃ q, f (Sum.inl q) = Sum.inr w then Sum.inl h.choose else Sum.inr w

lemma store_data (q : D) : store f (Sum.inl q) = f (Sum.inl q) := rfl

include hd in
lemma store_store (q : D) : store f (f (Sum.inl q)) = Sum.inl q := by
  classical
  obtain ⟨w, hw⟩ := hd q
  rw [hw]
  have h : ∃ q, f (Sum.inl q) = Sum.inr w := ⟨q, hw⟩
  change (if h : ∃ q, f (Sum.inl q) = Sum.inr w then (Sum.inl h.choose : NQ D P anc') else Sum.inr w) = _
  rw [dif_pos h]
  exact congrArg Sum.inl (Sum.inl_injective (f.injective (h.choose_spec.trans hw.symm)))

lemma store_other (w : NAnc P anc') (hw : ∀ q, f (Sum.inl q) ≠ Sum.inr w) : store f (Sum.inr w) = Sum.inr w := by
  classical
  change (if h : ∃ q, f (Sum.inl q) = Sum.inr w then (Sum.inl h.choose : NQ D P anc') else Sum.inr w) = _
  rw [dif_neg]
  rintro ⟨q, hq⟩
  exact hw q hq

include hd in
lemma store_invol : Function.Involutive (store f) := by
  intro x
  rcases x with q | w
  · exact store_store f hd q
  · by_cases h : ∃ q, f (Sum.inl q) = Sum.inr w
    · obtain ⟨q, hq⟩ := h
      rw [← hq, store_store f hd, store_data]
    · push Not at h
      rw [store_other f w h, store_other f w h]

include hf hd in
lemma store_owner (x : NQ D P anc') : nOwner own (store f x) = nOwner own x := by
  rcases x with q | w
  · rw [store_data, hf]
    rfl
  · by_cases h : ∃ q, f (Sum.inl q) = Sum.inr w
    · obtain ⟨q, hq⟩ := h
      rw [← hq, store_store f hd, hf]
      rfl
    · push Not at h
      rw [store_other f w h]

include hd in
/-- The qubits that do not store data are ancilla qubits after the move. -/
lemma store_anc (x : NQ D P anc') (hx : ∀ q, x ≠ f (Sum.inl q)) : ∃ w, store f x = Sum.inr w := by
  rcases x with q | w
  · obtain ⟨w, hw⟩ := hd q
    exact ⟨w, by rw [store_data, hw]⟩
  · exact ⟨w, store_other f w fun q h => hx q h.symm⟩

/-- The exchange as a permutation of the qubits. -/
noncomputable def storeP : Equiv.Perm (NQ D P anc') := (store_invol f hd).toPerm

lemma storeP_apply (x : NQ D P anc') : storeP f hd x = store f x := rfl

lemma storeP_invol (x : NQ D P anc') : storeP f hd (storeP f hd x) = x := store_invol f hd x

include hf in
lemma storeP_owner (x : NQ D P anc') : nOwner own (storeP f hd x) = nOwner own x := store_owner f hf hd x

variable {ok : QOp (NQ D P anc) → Prop} {ok' : QOp (NQ D P anc') → Prop} (hok : ∀ p, ok p → ok' (mapOp f p))
  (hloc : ∀ p : QOp (NQ D P anc'), NetOk own anc' (some ∅) p → ok' p)

/-- The layer in which every party exchanges its data qubits with their stores. -/
noncomputable def storeLayer : GLayer (NQ D P anc') ok' := permLayer (storeP f hd) (storeP_owner f hf hd) hloc

lemma storeLayer_op (o : (storeLayer f hf hd hloc).Out) (a : (storeLayer f hf hd hloc).KIdx) (x y : NQ D P anc' → Fin 2) :
    (storeLayer f hf hd hloc).op o a x y = open Classical in if x = y ∘ storeP f hd then 1 else 0 :=
  permLayer_op (storeP f hd) (storeP_owner f hf hd) hloc o a x y

lemma storeLayer_local (i : Fin (storeLayer f hf hd hloc).m) : ¬ NCrossing own ((storeLayer f hf hd hloc).prim i) :=
  permLayer_local (storeP f hd) (storeP_owner f hf hd) hloc i

/-- The circuit on the other qubits, with the data moved to storage before it and back after it. -/
noncomputable def moved (T : GTree (NQ D P anc) ok R) : GTree (NQ D P anc') ok' R :=
  GTree.step (storeLayer f hf hd hloc) fun _ =>
    tbind (mapTree f hok T) fun r => GTree.step (storeLayer f hf hd hloc) fun _ => GTree.stop r

lemma crossing_map (hf : ∀ x, nOwner own (f x) = nOwner own x) (p : QOp (NQ D P anc)) :
    NCrossing own (mapOp f p) ↔ NCrossing own p := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact ⟨x', hx', y', hy', by rwa [hf, hf] at h⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨f x, mem_map_of_mem f hx, f y, mem_map_of_mem f hy, by rwa [hf, hf]⟩

/-- **Free storage.**  Every branch of the moved circuit is zero or acts as a branch of the first circuit, with the same report and
the same operations between the parties. -/
theorem moved_run (T : GTree (NQ D P anc) ok R) (β : (moved f hf hd hok hloc T).Traj × (NAnc P anc' → Fin 2)) :
    ∃ β' : T.Traj × (NAnc P anc → Fin 2), (moved f hf hd hok hloc T).report β.1 = T.report β'.1 ∧
      (runK (moved f hf hd hok hloc T) (zero P anc') β = 0 ∨
        runK (moved f hf hd hok hloc T) (zero P anc') β = runK T (zero P anc) β') ∧
      (moved f hf hd hok hloc T).countWith (NCrossing own) β.1 = T.countWith (NCrossing own) β'.1 ∧
      (moved f hf hd hok hloc T).layersWith (NCrossing own) β.1 = T.layersWith (NCrossing own) β'.1 := by
  classical
  set σ : Equiv.Perm (NQ D P anc') := storeP f hd with hσ
  obtain ⟨⟨o, a, γ⟩, b⟩ := β
  obtain ⟨γ₁, γ₂, h1, h2, h3, h4⟩ := bind_traj (fun r =>
      (GTree.step (storeLayer f hf hd hloc) fun _ => GTree.stop r : GTree (NQ D P anc') ok' R)) (NCrossing own) (mapTree f hok T) γ
  obtain ⟨β', rfl⟩ := (mapTraj f hok T).surjective γ₁
  obtain ⟨o', a', u⟩ := γ₂
  have h0 := storeLayer_local f hf hd hloc
  let b' : NAnc P anc → Fin 2 := fun v => (Sum.elim (0 : D → Fin 2) b : NQ D P anc' → Fin 2) (σ (f (Sum.inr v)))
  refine ⟨(β', b'), ?_, ?_, ?_, ?_⟩
  · exact h2.trans (mapTree_report f hok T β')
  · have h5 : ∀ x y, runK (moved f hf hd hok hloc T) (zero P anc') (⟨o, a, γ⟩, b) x y =
        widen f (T.op β') ((Sum.elim x b : NQ D P anc' → Fin 2) ∘ σ) ((Sum.elim y 0 : NQ D P anc' → Fin 2) ∘ σ) := by
      intro x y
      rw [run_zero]
      change ((tbind _ _).op γ * (storeLayer f hf hd hloc).op o a : Matrix (NQ D P anc' → Fin 2) (NQ D P anc' → Fin 2) ℂ)
        (Sum.elim x b) (Sum.elim y 0) = _
      rw [h1, mapTree_op]
      change ((1 * (storeLayer f hf hd hloc).op o' a') * widen f (T.op β') * (storeLayer f hf hd hloc).op o a :
        Matrix (NQ D P anc' → Fin 2) (NQ D P anc' → Fin 2) ℂ) (Sum.elim x b) (Sum.elim y 0) = _
      rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single ((Sum.elim x b : NQ D P anc' → Fin 2) ∘ σ)]
      · rw [storeLayer_op, if_pos, one_mul, Matrix.mul_apply, Finset.sum_eq_single ((Sum.elim y 0 : NQ D P anc' → Fin 2) ∘ σ)]
        · rw [storeLayer_op, if_pos rfl, mul_one]
        · intro v _ hv
          rw [storeLayer_op, if_neg hv, mul_zero]
        · exact fun h => absurd (mem_univ _) h
        · funext w
          exact congrArg (Sum.elim x b) (storeP_invol f hd w).symm
      · intro v _ hv
        rw [storeLayer_op, if_neg, zero_mul]
        intro h
        refine hv ?_
        rw [h]
        funext w
        exact congrArg v (storeP_invol f hd w).symm
      · exact fun h => absurd (mem_univ _) h
    have h6 : ∀ (x : D → Fin 2) (w : NQ D P anc'), (∀ q, w ≠ f (Sum.inl q)) → ∀ c : NAnc P anc' → Fin 2,
        (Sum.elim x c : NQ D P anc' → Fin 2) (σ w) = (Sum.elim (0 : D → Fin 2) c : NQ D P anc' → Fin 2) (σ w) := by
      intro x w hw c
      obtain ⟨v, hv⟩ := store_anc f hd w hw
      change (Sum.elim x c : NQ D P anc' → Fin 2) (store f w) = (Sum.elim (0 : D → Fin 2) c : NQ D P anc' → Fin 2) (store f w)
      rw [hv]
      rfl
    have h7 : ∀ w : NQ D P anc', (Sum.elim (0 : D → Fin 2) 0 : NQ D P anc' → Fin 2) w = 0 := by
      rintro (q | v) <;> rfl
    have hdat : ∀ w, w ∉ Set.range f → ∀ q, w ≠ f (Sum.inl q) := fun w hw q h => hw ⟨_, h.symm⟩
    have hanc : ∀ v q, f (Sum.inr v) ≠ f (Sum.inl q) := fun v q h => Sum.inr_ne_inl (f.injective h)
    have h8 : ∀ (x : D → Fin 2) (c : NAnc P anc' → Fin 2) (q : D),
        (Sum.elim x c : NQ D P anc' → Fin 2) (σ (f (Sum.inl q))) = x q := by
      intro x c q
      exact congrArg (Sum.elim x c) (store_store f hd q)
    by_cases h9 : ∀ w, w ∉ Set.range f → (Sum.elim (0 : D → Fin 2) b : NQ D P anc' → Fin 2) (σ w) = 0
    · right
      ext x y
      rw [h5, run_zero, widen_apply]
      · congr 1
        · funext w
          rcases w with q | v
          · exact h8 x b q
          · exact h6 x _ (hanc v) b
        · funext w
          rcases w with q | v
          · exact h8 y 0 q
          · exact (h6 y _ (hanc v) 0).trans (h7 _)
      · intro w hw
        exact (h6 x w (hdat w hw) b).trans ((h9 w hw).trans ((h6 y w (hdat w hw) 0).trans (h7 _)).symm)
    · left
      ext x y
      rw [h5, Matrix.zero_apply, widen_off]
      intro h10
      refine h9 fun w hw => ?_
      rw [← h6 x w (hdat w hw) b]
      exact (h10 w hw).trans ((h6 y w (hdat w hw) 0).trans (h7 _))
  · change (univ.filter fun i => NCrossing own ((storeLayer f hf hd hloc).prim i)).card + (tbind _ _).countWith (NCrossing own) γ = _
    rw [h3, mapTree_countWith f hok (crossing_map f hf)]
    change _ + (_ + ((univ.filter fun i => NCrossing own ((storeLayer f hf hd hloc).prim i)).card + 0)) = _
    rw [filter_false_of_mem fun i _ => h0 i, card_empty]
    simp
  · change (if ∃ i, NCrossing own ((storeLayer f hf hd hloc).prim i) then 1 else 0) + (tbind _ _).layersWith (NCrossing own) γ = _
    rw [h4, mapTree_layersWith f hok (crossing_map f hf)]
    change _ + (_ + ((if ∃ i, NCrossing own ((storeLayer f hf hd hloc).prim i) then 1 else 0) + 0)) = _
    rw [if_neg fun ⟨i, hi⟩ => h0 i hi]
    simp

/-- The operations between the parties are of the same type. -/
theorem moved_allPrims {Q : QOp (NQ D P anc) → Prop} {Q' : QOp (NQ D P anc') → Prop} (hQ : ∀ p, Q p → Q' (mapOp f p))
    (T : GTree (NQ D P anc) ok R) (hT : T.AllPrims fun p => NCrossing own p → Q p) :
    (moved f hf hd hok hloc T).AllPrims fun p => NCrossing own p → Q' p := by
  have h0 := storeLayer_local f hf hd hloc
  refine ⟨fun i h => absurd h (h0 i), fun _ => ?_⟩
  have h1 : ∀ r : R, GTree.AllPrims (fun p => NCrossing own p → Q' p)
      (GTree.step (storeLayer f hf hd hloc) fun _ => GTree.stop r : GTree (NQ D P anc') ok' R) := fun r => ⟨fun i h => absurd h (h0 i), fun _ => trivial⟩
  refine C3.allPrims_tbind _ h1 _ ?_
  exact mapTree_allPrims f hok (fun p h h1 => hQ p (h ((crossing_map f hf p).mp h1))) T hT

end Move

/-! ### Types of gates in a larger register -/

section Kinds

variable {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y] (e : X ↪ Y)

lemma cnotOn_pos {S : Finset X} {c t : ↥S} {x y : ↥S → Fin 2} (h : (∀ w, w ≠ t → x w = y w) ∧ x t = y t + y c) :
    QOp.cnotOn c t x y = 1 := if_pos h

lemma cnotOn_neg {S : Finset X} {c t : ↥S} {x y : ↥S → Fin 2} (h : ¬ ((∀ w, w ≠ t → x w = y w) ∧ x t = y t + y c)) :
    QOp.cnotOn c t x y = 0 := if_neg h

lemma cnot_map {p : QOp X} (h : p.IsCNOT) : (mapOp e p).IsCNOT := by
  obtain ⟨h2, c, t, hct, hK⟩ := h
  refine ⟨(card_map e).trans h2, siteE e p.sites c, siteE e p.sites t, fun h => hct ((siteE e p.sites).injective h), fun o a => ?_⟩
  obtain ⟨z, hz⟩ := hK o a
  refine ⟨z, ?_⟩
  change (p.kraus o a).submatrix (cfgE e p.sites) (cfgE e p.sites) = _
  rw [hz]
  ext x y
  change z * QOp.cnotOn c t (cfgE e p.sites x) (cfgE e p.sites y) =
    z * QOp.cnotOn (S := p.sites.map e) (siteE e p.sites c) (siteE e p.sites t) x y
  congr 1
  by_cases h1 : (∀ w : ↥p.sites, w ≠ t → cfgE e p.sites x w = cfgE e p.sites y w) ∧
      cfgE e p.sites x t = cfgE e p.sites y t + cfgE e p.sites y c
  · rw [cnotOn_pos h1, cnotOn_pos]
    refine ⟨fun w hw => ?_, h1.2⟩
    obtain ⟨w', rfl⟩ := (siteE e p.sites).surjective w
    exact h1.1 w' fun h2 => hw (by rw [h2])
  · rw [cnotOn_neg h1, cnotOn_neg]
    exact fun h2 => h1 ⟨fun w hw => h2.1 _ fun h3 => hw ((siteE e p.sites).injective h3), h2.2⟩

lemma unitary_map {p : QOp X} (h : p.IsUnitary) : (mapOp e p).IsUnitary := by
  obtain ⟨W, hW, hK⟩ := h
  refine ⟨W.submatrix (cfgE e p.sites) (cfgE e p.sites), ?_, fun o a => ?_⟩
  · have h1 := Locc.submatrix_tp (cfgE e p.sites) (fun _ : Unit => W) (by
      rw [Fintype.sum_unique]
      exact Matrix.mem_unitaryGroup_iff'.mp hW)
    rw [Fintype.sum_unique] at h1
    exact Matrix.mem_unitaryGroup_iff'.mpr h1
  · obtain ⟨z, hz⟩ := hK o a
    refine ⟨z, ?_⟩
    change (p.kraus o a).submatrix (cfgE e p.sites) (cfgE e p.sites) = _
    rw [hz]
    rfl

lemma kind_map (two : Bool) {p : QOp X} (h : Cut38.kind two p) : Cut38.kind two (mapOp e p) := by
  cases two
  · exact cnot_map e h
  · exact unitary_map e h

end Kinds

/-! ### Protocols with other ancilla qubits in `|0⟩` -/

section Make

variable {E : Option (Set (Site D P × Site D P))} {n : ℕ} (bell : Fin n → NAnc P anc × NAnc P anc)
  (hi : Function.Injective fun x : Fin n × Bool => if x.2 then (bell x.1).1 else (bell x.1).2)
  (hx : ∀ j, (bell j).1.1 ≠ (bell j).2.1)

/-- The state with the given Bell pairs and `|0⟩` on the other ancilla qubits. -/
noncomputable def pairState (a : NAnc P anc → Fin 2) : ℂ :=
  open Classical in
  (∏ j, if a (bell j).1 = a (bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
    ∏ w : NAnc P anc, if ∃ j, (bell j).1 = w ∨ (bell j).2 = w then 1 else if a w = 0 then 1 else 0

lemma pairState_net {links : Locc.Links P} (π : NetProtocol own links R) : pairState π.bell = π.initAmp := rfl

lemma pairState_none (bell : Fin 0 → NAnc P anc × NAnc P anc) : pairState bell = zero P anc := by
  classical
  funext a
  unfold pairState zero
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  by_cases h : a = 0
  · rw [if_pos h, h]
    exact prod_eq_one fun w _ => by rw [if_neg (fun ⟨j, _⟩ => j.elim0)]; rfl
  · rw [if_neg h]
    obtain ⟨w, hw⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ w) ?_
    rw [if_neg (fun ⟨j, _⟩ => j.elim0), if_neg (show ¬ a w = 0 from hw)]

/-- The protocol with the given pairs, `|0⟩` on the other ancilla qubits, and the operations `T`. -/
noncomputable def make (T : GTree (NQ D P anc) (EdgeOk own anc E) R) : Proto own E R where
  anc := anc
  nBell := n
  bell := bell
  bell_inj := hi
  bell_cross := hx
  terms _ := 1
  vec _ _ b := if b = 0 then 1 else 0
  vec_norm _ := by simp
  tree := T

lemma make_start (T : GTree (NQ D P anc) (EdgeOk own anc E) R) (t : (make bell hi hx T).Term) :
    (make bell hi hx T).start t = pairState bell := by
  classical
  funext a
  unfold Proto.start pairState
  change (∏ j : Fin n, if a (bell j).1 = a (bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
    ∏ w : (make bell hi hx T).Rest, (if a w.1 = 0 then (1 : ℂ) else 0) = _
  congr 1
  have h1 : (∏ w : NAnc P anc, if ∃ j, (bell j).1 = w ∨ (bell j).2 = w then (1 : ℂ) else if a w = 0 then 1 else 0) =
      ∏ w ∈ univ.filter (fun w => ¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w), if a w = 0 then (1 : ℂ) else 0 := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  refine Eq.trans ?_ h1.symm
  refine (Finset.prod_subtype _ (fun w => ?_) fun w => if a w = 0 then (1 : ℂ) else 0).symm
  have h2 : ∀ w : NAnc P anc, w ∈ univ.filter (fun w => ¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w) ↔
      ¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w := by
    intro w
    simp only [mem_filter, mem_univ, true_and]
  exact h2 w

lemma make_exact {C : PauliList D} (T : GTree (NQ D P anc) (EdgeOk own anc E) (Fin C.r → ZMod 2)) (h : Extracts C T (pairState bell)) :
    (make bell hi hx T).IsExact C := by
  classical
  intro s ρ
  have : Unique (make bell hi hx T).Term := inferInstanceAs (Unique ((w : (make bell hi hx T).Rest) → Fin 1))
  rw [← h s ρ, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_unique, ← Finset.sum_filter]
  refine sum_congr rfl fun β _ => ?_
  unfold Proto.K
  rw [make_start]
  rfl

end Make

/-! ### The edges between two parties -/

section Two

variable (U : Finset D)

/-- The possible endpoints at the first party: its data qubits, and its ancilla qubits with a number. -/
abbrev EndA (U : Finset D) := ↥U ⊕ ℕ

/-- The possible endpoints at the second party. -/
abbrev EndB (U : Finset D) := {q : D // q ∉ U} ⊕ ℕ

/-- The name of an endpoint at the first party. -/
def endA : EndA U → Site D Bool
  | Sum.inl q => Sum.inl q.1
  | Sum.inr i => Sum.inr ⟨true, i⟩

/-- The name of an endpoint at the second party. -/
def endB : EndB U → Site D Bool
  | Sum.inl q => Sum.inl q.1
  | Sum.inr i => Sum.inr ⟨false, i⟩

/-- The given edges as pairs of names. -/
def edges (E : Finset (EndA U × EndB U)) : Set (Site D Bool × Site D Bool) := {e | ∃ x ∈ E, e = (endA U x.1, endB U x.2)}

/-- A set of edges without common endpoints. -/
def IsMatch {A B : Type} (M : Finset (A × B)) : Prop := Set.InjOn Prod.fst (M : Set (A × B)) ∧ Set.InjOn Prod.snd (M : Set (A × B))

/-- The size of a maximum matching. -/
noncomputable def matchNumber {A B : Type} (E : Finset (A × B)) : ℕ :=
  open Classical in (E.powerset.filter IsMatch).sup card

lemma le_matchNumber {A B : Type} {E M : Finset (A × B)} (h : M ⊆ E) (hM : IsMatch M) : M.card ≤ matchNumber E := by
  classical
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h, hM⟩)

/-- A maximum matching, with numbered edges. -/
lemma exists_matching {A B : Type} (E : Finset (A × B)) :
    ∃ (x : Fin (matchNumber E) ↪ A) (y : Fin (matchNumber E) ↪ B), ∀ i, (x i, y i) ∈ E := by
  classical
  have h0 : (E.powerset.filter (IsMatch : Finset (A × B) → Prop)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [IsMatch]⟩⟩
  obtain ⟨M, hM, h1⟩ := Finset.exists_mem_eq_sup _ h0 card
  obtain ⟨h2, h3, h4⟩ := mem_filter.mp hM
  have h5 : Fintype.card (Fin (matchNumber E)) = Fintype.card ↥M := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact h1
  let e := Fintype.equivOfCardEq h5
  exact ⟨⟨fun i => (e i).1.1, fun i j h => e.injective (Subtype.ext (h3 (e i).2 (e j).2 h))⟩,
    ⟨fun i => (e i).1.2, fun i j h => e.injective (Subtype.ext (h4 (e i).2 (e j).2 h))⟩, fun i => mem_powerset.mp h2 (e i).2⟩

lemma endA_injective : Function.Injective (endA U) := by
  rintro (q | i) (q' | i') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    rw [h1]

lemma endB_injective : Function.Injective (endB U) := by
  rintro (q | i) (q' | i') h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h))
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
    rw [h1]

end Two

lemma site_injective : Function.Injective (site : NQ D P anc → Site D P) := by
  rintro (q | ⟨p, i⟩) (q' | ⟨p', i'⟩) h
  · exact congrArg Sum.inl (Sum.inl_injective h)
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h1 := Sum.inr_injective h
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    have h2' : p = p' := h2
    subst h2'
    have h4 : i.val = i'.val := eq_of_heq h3
    rw [Fin.ext h4]

/-! ### Placing the qubits -/

section Place

/-- The party that holds a named qubit. -/
def siteOwner (own : D → P) : Site D P → P
  | Sum.inl q => own q
  | Sum.inr w => w.1

/-- The qubit with a given name. -/
def toNQ {b : P → ℕ} : (s : Site D P) → (∀ p i, s = Sum.inr ⟨p, i⟩ → i < b p) → NQ D P b
  | Sum.inl q, _ => Sum.inl q
  | Sum.inr ⟨p, i⟩, h => Sum.inr ⟨p, ⟨i, h p i rfl⟩⟩

lemma site_toNQ {b : P → ℕ} (s : Site D P) (h : ∀ p i, s = Sum.inr ⟨p, i⟩ → i < b p) : site (toNQ s h) = s := by
  rcases s with q | ⟨p, i⟩ <;> rfl

lemma owner_site (x : NQ D P anc) : siteOwner own (site x) = nOwner own x := by
  rcases x with q | w <;> rfl

variable {k : ℕ} (port : P → Fin k → Site D P) (N : ℕ) (hN : ∀ p j p' i, port p j = Sum.inr ⟨p', i⟩ → i < N)
  (hp : ∀ p j, siteOwner own (port p j) = p) (hi : ∀ p, Function.Injective (port p))

/-- The names of the places: ancilla qubit `j < k` of party `p` goes to the endpoint `port p j`, and all other qubits, among them the
data qubits, go to ancilla qubits with new numbers. -/
noncomputable def label (own : D → P) (anc : P → ℕ) : NQ D P anc → Site D P
  | Sum.inl q => Sum.inr ⟨own q, N + (Fintype.equivFin D q).val⟩
  | Sum.inr w => if h : w.2.val < k then port w.1 ⟨w.2.val, h⟩ else Sum.inr ⟨w.1, N + Fintype.card D + w.2.val⟩

/-- The number of ancilla qubits after the move. -/
def room (D : Type) [Fintype D] (N : ℕ) (anc : P → ℕ) (p : P) : ℕ := N + Fintype.card D + anc p

include hN in
lemma label_room (x : NQ D P anc) (p : P) (i : ℕ) (h : label port N own anc x = Sum.inr ⟨p, i⟩) : i < room D N anc p := by
  unfold room
  rcases x with q | w
  · have h1 := Sum.inr_injective h
    obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
    have h4 : N + (Fintype.equivFin D q).val = i := eq_of_heq h3
    have h5 := (Fintype.equivFin D q).2
    omega
  · unfold label at h
    dsimp only at h
    split at h
    · have h1 := hN _ _ _ _ h
      omega
    · have h1 := Sum.inr_injective h
      obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.mp h1
      have h4 : N + Fintype.card D + w.2.val = i := eq_of_heq h3
      have h2' : w.1 = p := h2
      subst h2'
      have h5 := w.2.2
      omega

include hp in
lemma label_owner (x : NQ D P anc) : siteOwner own (label port N own anc x) = nOwner own x := by
  rcases x with q | w
  · rfl
  · unfold label
    dsimp only
    split
    · exact hp _ _
    · rfl

include hN hp hi in
lemma label_injective : Function.Injective (label port N own anc) := by
  have aux : ∀ (p : P) (j : Fin k) (i : ℕ), N ≤ i → port p j ≠ Sum.inr ⟨p, i⟩ := fun p j i h h1 => absurd (hN p j p i h1) (not_lt.mpr h)
  intro x y h
  have h0 : nOwner own x = nOwner own y := by
    rw [← label_owner port N hp x, ← label_owner port N hp y, h]
  rcases x with q | ⟨p, i⟩ <;> rcases y with q' | ⟨p', i'⟩
  · obtain ⟨-, h3⟩ := Sigma.mk.inj_iff.mp (Sum.inr_injective h)
    have h4 : N + (Fintype.equivFin D q).val = N + (Fintype.equivFin D q').val := eq_of_heq h3
    exact congrArg Sum.inl ((Fintype.equivFin D).injective (Fin.ext (by omega)))
  · have h1 : own q = p' := h0
    subst h1
    unfold label at h
    dsimp only at h
    split at h
    · exact absurd h.symm (aux _ _ _ (by omega))
    · obtain ⟨-, h3⟩ := Sigma.mk.inj_iff.mp (Sum.inr_injective h)
      have h4 : N + (Fintype.equivFin D q).val = N + Fintype.card D + i'.val := eq_of_heq h3
      have h5 := (Fintype.equivFin D q).2
      omega
  · have h1 : p = own q' := h0
    subst h1
    unfold label at h
    dsimp only at h
    split at h
    · exact absurd h (aux _ _ _ (by omega))
    · obtain ⟨-, h3⟩ := Sigma.mk.inj_iff.mp (Sum.inr_injective h)
      have h4 : N + Fintype.card D + i.val = N + (Fintype.equivFin D q').val := eq_of_heq h3
      have h5 := (Fintype.equivFin D q').2
      omega
  · have h1 : p = p' := h0
    subst h1
    unfold label at h
    dsimp only at h
    split at h <;> split at h
    · have h2 := congrArg Fin.val (hi p h)
      have h3 : i = i' := Fin.ext h2
      rw [h3]
    · exact absurd h (aux _ _ _ (by omega))
    · exact absurd h.symm (aux _ _ _ (by omega))
    · obtain ⟨-, h3⟩ := Sigma.mk.inj_iff.mp (Sum.inr_injective h)
      have h4 : N + Fintype.card D + i.val = N + Fintype.card D + i'.val := eq_of_heq h3
      have h5 : i = i' := Fin.ext (by omega)
      rw [h5]

/-- The places of the qubits. -/
noncomputable def place (anc : P → ℕ) : NQ D P anc ↪ NQ D P (room D N anc) :=
  ⟨fun x => toNQ (label port N own anc x) (label_room port N hN x), fun _ _ h =>
    label_injective port N hN hp hi ((site_toNQ _ _).symm.trans ((congrArg site h).trans (site_toNQ _ _)))⟩

lemma site_place (x : NQ D P anc) : site (place port N hN hp hi anc x) = label port N own anc x := site_toNQ _ _

lemma place_owner (x : NQ D P anc) : nOwner own (place port N hN hp hi anc x) = nOwner own x := by
  rw [← owner_site, site_place, label_owner port N hp]

lemma place_data (q : D) : ∃ w, place port N hN hp hi anc (Sum.inl q) = Sum.inr w := ⟨_, rfl⟩

end Place

/-! ### Theorem 9 -/

section Main

variable {U : Finset D} {C : PauliList D} {E : Option (Set (Site D Bool × Site D Bool))} {a : Bool → ℕ}

lemma crosses_iff (p : QOp (NQ D Bool a)) : p.Crosses (zone (bipOwn U) a {true}) ↔ NCrossing (bipOwn U) p := by
  constructor
  · rintro ⟨u, hu, v, hv, h1, h2⟩
    refine ⟨u, hu, v, hv, fun h3 => h2 ?_⟩
    rw [mem_zone] at h1 ⊢
    rwa [← h3]
  · rintro ⟨u, hu, v, hv, h⟩
    have h1 : ∀ w : NQ D Bool a, w ∈ zone (bipOwn U) a {true} ↔ nOwner (bipOwn U) w = true := by
      intro w
      rw [mem_zone, mem_singleton]
    by_cases h2 : nOwner (bipOwn U) u = true
    · exact ⟨u, hu, v, hv, (h1 u).mpr h2, fun h3 => h (h2.trans ((h1 v).mp h3).symm)⟩
    · refine ⟨v, hv, u, hu, (h1 v).mpr ?_, fun h3 => h2 ((h1 u).mp h3)⟩
      by_contra h3
      exact h ((Bool.eq_false_iff.mpr h2).trans (Bool.eq_false_iff.mpr h3).symm)

lemma dataOf_true : dataOf (bipOwn U) {true} = U := by
  ext q
  rw [mem_dataOf, mem_singleton]
  exact decide_eq_true_iff

/-- **The bound for one bipartition**: Bell pairs and operations across the bipartition, on every branch that occurs. -/
theorem two_lower (hC : C.Commuting) (π : Proto (bipOwn U) E (Fin C.r → ZMod 2)) (hex : π.IsExact C) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hg : π.AllCross fun p => k = 1 → p.IsRankTwo) (β : π.Branch) (hβ : π.K β ≠ 0) :
    chi C.space (U : Set D) ≤ π.nBell + k * π.crossCount β := by
  have h0 : (fun p : QOp (NQ D Bool π.anc) => p.Crosses (zone (bipOwn U) π.anc {true})) = NCrossing (bipOwn U) :=
    funext fun p => propext (crosses_iff p)
  have h1 := π.lower hC hex {true} k hk (by
    have h2 : (fun p : QOp (NQ D Bool π.anc) => p.Crosses (zone (bipOwn U) π.anc {true}) → k = 1 → p.IsRankTwo) =
        fun p => NCrossing (bipOwn U) p → k = 1 → p.IsRankTwo := funext fun p => propext (imp_congr_left (crosses_iff p))
    rw [h2]
    exact hg) β hβ
  rw [dataOf_true, h0] at h1
  refine h1.trans (Nat.add_le_add_right ?_ _)
  exact (card_le_univ _).trans (by rw [Fintype.card_fin])

/-- In one layer, the operations across the bipartition form a matching. -/
lemma layer_match {E : Finset (EndA U × EndB U)} (L : GLayer (NQ D Bool a) (EdgeOk (bipOwn U) a (some (edges U E)))) :
    open Classical in (univ.filter fun i => NCrossing (bipOwn U) (L.prim i)).card ≤ matchNumber E := by
  classical
  set S := univ.filter fun i => NCrossing (bipOwn U) (L.prim i) with hS
  have h : ∀ i : ↥S, ∃ (x y : NQ D Bool a) (e : EndA U × EndB U), e ∈ E ∧ site x = endA U e.1 ∧ site y = endB U e.2 ∧
      x ∈ (L.prim i.1).sites ∧ y ∈ (L.prim i.1).sites := by
    rintro ⟨i, hi⟩
    have hi' : NCrossing (bipOwn U) (L.prim i) := (mem_filter.mp hi).2
    rcases L.prim_ok i with ⟨p, hp⟩ | ⟨-, -, h1⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hi'
      exact absurd ((hp x hx).trans (hp y hy).symm) hxy
    · obtain ⟨x, y, ⟨e, he, h2⟩, h3⟩ := h1 _ rfl
      obtain ⟨h4, h5⟩ := Prod.ext_iff.mp h2
      exact ⟨x, y, e, he, h4, h5, by rw [h3]; exact mem_insert_self _ _, by rw [h3]; exact mem_insert_of_mem (mem_singleton_self _)⟩
  choose x y e he hx hy hx' hy' using h
  have same : ∀ (i j : ↥S) (z : NQ D Bool a), z ∈ (L.prim i.1).sites → z ∈ (L.prim j.1).sites → i = j := by
    intro i j z hi hj
    by_contra hij
    exact disjoint_left.mp (L.disj _ _ fun h => hij (Subtype.ext h)) hi hj
  have h1 : ∀ i j, (e i).1 = (e j).1 → i = j := by
    intro i j hij
    have h2 : x i = x j := site_injective ((hx i).trans ((congrArg (endA U) hij).trans (hx j).symm))
    exact same i j (x i) (hx' i) (h2 ▸ hx' j)
  have h2 : ∀ i j, (e i).2 = (e j).2 → i = j := by
    intro i j hij
    have h2 : y i = y j := site_injective ((hy i).trans ((congrArg (endB U) hij).trans (hy j).symm))
    exact same i j (y i) (hy' i) (h2 ▸ hy' j)
  have h3 : Function.Injective e := fun i j h => h1 i j (congrArg Prod.fst h)
  have h4 : (univ.image e).card = S.card := by
    rw [card_image_of_injective _ h3, card_univ, Fintype.card_coe]
  rw [← h4]
  refine le_matchNumber (fun z hz => ?_) ⟨?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.mp hz
    exact he i
  · intro z hz z' hz' h
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hz')
    rw [h1 i j h]
  · intro z hz z' hz' h
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hz)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hz')
    rw [h2 i j h]

/-- A branch in which `B` layers contain operations across the bipartition applies at most `ν B` of them. -/
lemma count_le_layers {E : Finset (EndA U × EndB U)} :
    ∀ (T : GTree (NQ D Bool a) (EdgeOk (bipOwn U) a (some (edges U E))) R) (β : T.Traj),
      T.countWith (NCrossing (bipOwn U)) β ≤ matchNumber E * T.layersWith (NCrossing (bipOwn U)) β
  | GTree.stop _, _ => Nat.zero_le _
  | GTree.coin _ _ _ next, ⟨i, β⟩ => count_le_layers (next i) β
  | GTree.step L next, ⟨o, _, β⟩ => by
      classical
      change (univ.filter fun i => NCrossing (bipOwn U) (L.prim i)).card + (next o).countWith (NCrossing (bipOwn U)) β ≤
        matchNumber E * ((if ∃ i, NCrossing (bipOwn U) (L.prim i) then 1 else 0) + (next o).layersWith (NCrossing (bipOwn U)) β)
      rw [Nat.mul_add]
      refine Nat.add_le_add ?_ (count_le_layers (next o) β)
      by_cases h : ∃ i, NCrossing (bipOwn U) (L.prim i)
      · rw [if_pos h, mul_one]
        exact layer_match L
      · push Not at h
        rw [filter_false_of_mem fun i _ => h i, card_empty]
        exact Nat.zero_le _

/-- Without edges there is no operation across the bipartition. -/
lemma no_edges (T : GTree (NQ D P anc) (EdgeOk own anc (some ∅)) R) : T.AllPrims fun p => ¬ NCrossing own p := by
  induction T with
  | stop _ => trivial
  | coin _ _ _ next ih => exact fun i => ih i
  | step L next ih =>
    refine ⟨fun i h => ?_, fun o => ih o⟩
    rcases L.prim_ok i with ⟨p, hp⟩ | ⟨-, -, h1⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact hxy ((hp x hx).trans (hp y hy).symm)
    · obtain ⟨x, y, h2, -⟩ := h1 _ rfl
      exact h2

lemma count_none {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {Q : QOp X → Prop} :
    ∀ (T : GTree X ok R), (T.AllPrims fun p => ¬ Q p) → ∀ β : T.Traj, T.countWith Q β = 0
  | GTree.stop _, _, _ => rfl
  | GTree.coin _ _ _ next, h, ⟨i, β⟩ => count_none (next i) (h i) β
  | GTree.step L next, h, ⟨o, _, β⟩ => by
      classical
      change (univ.filter fun i => Q (L.prim i)).card + (next o).countWith Q β = 0
      rw [filter_false_of_mem fun i _ => h.1 i, card_empty, count_none (next o) (h.2 o) β]

/-- **Bell pairs are necessary**, for all initial states of the other ancilla qubits. -/
theorem bell_needed (hC : C.Commuting) (π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    chi C.space (U : Set D) ≤ π.nBell := by
  obtain ⟨β, hβ⟩ := exists_branch_mix hC π.tree π.start hex
  have h1 := two_lower hC π hex 2 (Or.inr rfl) ?_ β hβ
  · have h2 : π.crossCount β = 0 := count_none _ (no_edges π.tree) _
    rwa [h2, mul_zero, add_zero] at h1
  · have h3 : ∀ {R : Type} (T : GTree (NQ D Bool π.anc) (EdgeOk (bipOwn U) π.anc (some ∅)) R),
        T.AllPrims fun p => NCrossing (bipOwn U) p → 2 = 1 → p.IsRankTwo := by
      intro R T
      induction T with
      | stop _ => trivial
      | coin _ _ _ next ih => exact fun i => ih i
      | step L next ih => exact ⟨fun i _ h => absurd h (by decide), fun o => ih o⟩
    exact h3 _

/-- **Bell pairs are sufficient**, with any number of further pairs. -/
theorem bell_enough (hC : C.Commuting) {m : ℕ} (hm : chi C.space (U : Set D) ≤ m) :
    ∃ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell = m ∧ π.IsExact C := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨φ, -, h2⟩ := extracts_change hAc hA.symm
  obtain ⟨π, h3, h4⟩ := (Cut38.bell_iff A hAc hI U m).mpr (by rw [hA]; exact hm)
  have h5 := h2 Bool π.anc _ π.tree π.initAmp (init_norm π) h4
  have hok : ∀ p, NetOk (bipOwn U) π.anc (some ∅) p → EdgeOk (bipOwn U) π.anc (some ∅) (mapOp (Function.Embedding.refl _) p) := by
    rintro p (⟨q, hq⟩ | ⟨-, -, x, y, h, -⟩)
    · refine Or.inl ⟨q, fun x hx => ?_⟩
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      exact hq x' hx'
    · exact absurd h (Set.notMem_empty _)
  refine ⟨make π.bell π.bell_inj π.bell_cross (mapTree (Function.Embedding.refl _) hok (relabel φ π.tree)), h3,
    make_exact π.bell π.bell_inj π.bell_cross _ ?_⟩
  refine extracts_of_scalar hC _ _ (init_norm π) ?_
  rintro ⟨β, b⟩
  obtain ⟨β', rfl⟩ := (mapTraj (Function.Embedding.refl _) hok (relabel φ π.tree)).surjective β
  obtain ⟨c, hc⟩ := scalar_of_extracts hC _ _ h5 (β', b)
  refine ⟨c, ?_⟩
  dsimp only
  rw [mapTree_report, ← hc]
  ext x y
  unfold runK
  refine sum_congr rfl fun v _ => ?_
  congr 1
  dsimp only
  rw [mapTree_op, widen_apply]
  · rfl
  · exact fun w hw => absurd ⟨w, rfl⟩ hw

lemma relabel_layers_with {X : Type} [DecidableEq X] {ok : QOp X → Prop} {R R' : Type} (f : R → R') (Q : QOp X → Prop) :
    ∀ (T : GTree X ok R) (β : T.Traj), (relabel f T).layersWith Q (relabelTraj f T β) = T.layersWith Q β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, a, β⟩ => by
      classical
      exact congrArg ((if ∃ i, Q (L.prim i) then 1 else 0) + ·) (relabel_layers_with f Q (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => relabel_layers_with f Q (next i) β

/-- **The attaining protocols on given edges.**  For edges `(x i, y i)` without common endpoints, which may end at data qubits, `t`
layers with one gate on every edge measure all checks when their gates can create `χ` Bell pairs: one for a CNOT gate, two for a SWAP
gate.  Every party moves the qubits at its endpoints to storage, and all qubits return. -/
theorem attain (two : Bool) (hC : C.Commuting) {k : ℕ} (x : Fin k ↪ EndA U) (y : Fin k ↪ EndB U)
    (hE : ∀ E', E = some E' → ∀ i, (endA U (x i), endB U (y i)) ∈ E') (t : ℕ)
    (ht : chi C.space (U : Set D) ≤ t * (k + Cut38.extra two k)) :
    ∃ π : Proto (bipOwn U) E (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross (Cut38.kind two) ∧ π.IsExact C ∧
      ∀ β, π.crossCount β = t * k ∧ π.crossLayers β ≤ t := by
  classical
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨φ, -, h2⟩ := extracts_change hAc hA.symm
  set Lk : Finset (ℕ × ℕ) := univ.image fun i : Fin k => (i.val, i.val) with hLk
  obtain ⟨π, h3, h4, h5, h6⟩ := Cut38.upper (U := U) (ℓ := some (bipLinks Lk)) two ⟨Fin.val, Fin.val_injective⟩
    ⟨Fin.val, Fin.val_injective⟩ (fun i => ⟨rfl, rfl, mem_image_of_mem (fun i : Fin k => (i.val, i.val)) (mem_univ i)⟩) hAc hI t
    (by rw [hA]; exact ht)
  have h7 := h2 Bool π.anc _ π.tree π.initAmp (init_norm π) h5
  have h8 : π.initAmp = zero Bool π.anc := by
    rw [← pairState_net]
    have h9 : ∀ (n : ℕ) (bell : Fin n → NAnc Bool π.anc × NAnc Bool π.anc), n = 0 → pairState bell = zero Bool π.anc := by
      rintro n bell rfl
      exact pairState_none bell
    exact h9 _ π.bell h3
  rw [h8] at h7
  -- the endpoints
  let port : Bool → Fin k → Site D Bool := fun p i => if p then endA U (x i) else endB U (y i)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p j p' i, port p j = Sum.inr ⟨p', i⟩ → i < N := by
    let num : Site D Bool → ℕ := fun s => match s with
      | Sum.inl _ => 0
      | Sum.inr w => w.2
    refine ⟨univ.sup (fun z : Bool × Fin k => num (port z.1 z.2)) + 1, fun p j p' i h => Nat.lt_succ_of_le ?_⟩
    have h9 : num (port p j) = i := by rw [h]
    rw [← h9]
    exact le_sup (f := fun z : Bool × Fin k => num (port z.1 z.2)) (mem_univ (p, j))
  have hp : ∀ p j, siteOwner (bipOwn U) (port p j) = p := by
    intro p j
    cases p
    · change siteOwner (bipOwn U) (endB U (y j)) = false
      rcases y j with q | i
      · exact decide_eq_false q.2
      · rfl
    · change siteOwner (bipOwn U) (endA U (x j)) = true
      rcases x j with q | i
      · exact decide_eq_true q.2
      · rfl
  have hi : ∀ p, Function.Injective (port p) := by
    intro p
    cases p
    · exact (endB_injective U).comp y.injective
    · exact (endA_injective U).comp x.injective
  let f := place port N hN hp hi π.anc
  have hf : ∀ z, nOwner (bipOwn U) (f z) = nOwner (bipOwn U) z := place_owner port N hN hp hi
  have hd : ∀ q, ∃ w, f (Sum.inl q) = Sum.inr w := place_data port N hN hp hi
  have hok : ∀ p, NetOk (bipOwn U) π.anc (some (bipLinks Lk)) p → EdgeOk (bipOwn U) (room D N π.anc) E (mapOp f p) := by
    rintro p (⟨q, hq⟩ | ⟨hc, hn, u, v, ⟨hu, hv, huv⟩, hs⟩)
    · refine Or.inl ⟨q, fun z hz => ?_⟩
      obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
      rw [hf]
      exact hq z' hz'
    · refine Or.inr ⟨(card_map f).trans hc, (crossing_map f hf p).mpr hn, fun E' hE' => ⟨f (Sum.inr u), f (Sum.inr v), ?_, ?_⟩⟩
      · obtain ⟨j, -, hj⟩ := mem_image.mp huv
        have hj1 : j.val = u.2.val := congrArg Prod.fst hj
        have hj2 : j.val = v.2.val := congrArg Prod.snd hj
        have h9 : site (f (Sum.inr u)) = endA U (x j) := by
          refine (site_place port N hN hp hi _).trans ?_
          unfold label
          dsimp only
          rw [dif_pos (show u.2.val < k from hj1 ▸ j.2)]
          have h10 : (⟨u.2.val, hj1 ▸ j.2⟩ : Fin k) = j := Fin.ext hj1.symm
          rw [h10]
          change (if u.1 = true then _ else _) = _
          rw [if_pos hu]
        have h11 : site (f (Sum.inr v)) = endB U (y j) := by
          refine (site_place port N hN hp hi _).trans ?_
          unfold label
          dsimp only
          rw [dif_pos (show v.2.val < k from hj2 ▸ j.2)]
          have h10 : (⟨v.2.val, hj2 ▸ j.2⟩ : Fin k) = j := Fin.ext hj2.symm
          rw [h10]
          change (if v.1 = true then _ else _) = _
          rw [if_neg (by rw [hv]; decide)]
        rw [h9, h11]
        exact hE E' hE' j
      · change p.sites.map f = _
        rw [hs, map_insert, map_singleton]
  have hloc : ∀ p : QOp (NQ D Bool (room D N π.anc)), NetOk (bipOwn U) (room D N π.anc) (some ∅) p →
      EdgeOk (bipOwn U) (room D N π.anc) E p := by
    rintro p (h | ⟨-, -, u, v, h, -⟩)
    · exact Or.inl h
    · exact absurd h (Set.notMem_empty _)
  let T := moved f hf hd hok hloc (relabel φ π.tree)
  have hT : ∀ β, ∃ β' : π.tree.Traj, T.countWith (NCrossing (bipOwn U)) β = π.tree.countWith (NCrossing (bipOwn U)) β' ∧
      T.layersWith (NCrossing (bipOwn U)) β = π.tree.layersWith (NCrossing (bipOwn U)) β' := by
    intro β
    obtain ⟨⟨β', b⟩, -, -, h10, h11⟩ := moved_run f hf hd hok hloc (relabel φ π.tree) (β, 0)
    obtain ⟨β'', rfl⟩ := (relabelTraj φ π.tree).surjective β'
    exact ⟨β'', h10.trans (relabel_countWith φ _ π.tree β''), h11.trans (relabel_layers_with φ _ π.tree β'')⟩
  refine ⟨make (n := 0) (fun j => j.elim0) (fun z => z.1.elim0) (fun j => j.elim0) T, rfl, ?_, ?_, ?_⟩
  · exact moved_allPrims f hf hd hok hloc (fun p h => kind_map f two h) _ (relabel_allPrims φ _ h4)
  · refine make_exact _ _ _ T ?_
    rw [pairState_none]
    refine extracts_of_scalar hC T _ zero_norm fun β => ?_
    obtain ⟨β', h10, h11, -, -⟩ := moved_run f hf hd hok hloc (relabel φ π.tree) β
    obtain ⟨c, hc⟩ := scalar_of_extracts hC _ _ h7 β'
    rcases h11 with h11 | h11
    · exact ⟨0, by rw [zero_smul]; exact h11⟩
    · refine ⟨c, h11.trans (hc.trans ?_)⟩
      rw [← h10]
  · intro β
    obtain ⟨β', h10, h11⟩ := hT β.2.1
    exact ⟨h10.trans (h6 (β', 0)).1, h11.trans_le (h6 (β', 0)).2⟩

/-- **Theorem 9.**  Two parties hold the data qubits in `U` and the other data qubits, and measure the commuting signed checks `C`
exactly.  Let `χ` be the cost of the bipartition.

1. With `m` Bell pairs and no operation across the bipartition, this is possible if and only if `m ≥ χ`.
2. If all operations across it are CNOT gates and there are no Bell pairs, every branch that occurs has at least `χ` of them, and some
   protocol has exactly `χ` on every branch.
3. With arbitrary two-qubit operations, every branch that occurs has at least `⌈χ/2⌉` of them, and some protocol has exactly this
   number, all of them unitary.
4. If these operations act on given edges `E` with a maximum matching of size `ν ≥ 1`, every branch that occurs has at least `⌈χ/ν⌉`
   layers with CNOT gates across the bipartition, or `⌈χ/(2ν)⌉` layers with arbitrary two-qubit operations across it, and some
   protocols have exactly these numbers on every branch that occurs.

The lists may have relations and signs.  In the lower bounds, the ancilla qubits start in arbitrary states of their own; the attaining
protocols start in `|0⟩`.  An edge joins any qubit of one party, also a data qubit, to any qubit of the other party. -/
theorem interaction_required (C : PauliList D) (hC : C.Commuting) (U : Finset D) :
    (∀ m : ℕ, (∃ π : Proto (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell = m ∧ π.IsExact C) ↔ chi C.space (U : Set D) ≤ m) ∧
    ((∀ π : Proto (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 → π.AllCross QOp.IsCNOT → π.IsExact C →
        ∀ β, π.K β ≠ 0 → chi C.space (U : Set D) ≤ π.crossCount β) ∧
      ∃ π : Proto (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
        ∀ β, π.crossCount β = chi C.space (U : Set D)) ∧
    ((∀ π : Proto (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C →
        ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊ ≤ π.crossCount β) ∧
      ∃ π : Proto (bipOwn U) none (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
        ∀ β, π.crossCount β = ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊) ∧
    ∀ E : Finset (EndA U × EndB U), 1 ≤ matchNumber E →
      ((∀ π : Proto (bipOwn U) (some (edges U E)) (Fin C.r → ZMod 2), π.nBell = 0 → π.AllCross QOp.IsCNOT → π.IsExact C →
          ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / matchNumber E⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : Proto (bipOwn U) (some (edges U E)) (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsCNOT ∧ π.IsExact C ∧
          ∀ β, π.K β ≠ 0 → π.crossLayers β = ⌈(chi C.space (U : Set D) : ℝ) / matchNumber E⌉₊) ∧
      ((∀ π : Proto (bipOwn U) (some (edges U E)) (Fin C.r → ZMod 2), π.nBell = 0 → π.IsExact C →
          ∀ β, π.K β ≠ 0 → ⌈(chi C.space (U : Set D) : ℝ) / (2 * matchNumber E)⌉₊ ≤ π.crossLayers β) ∧
        ∃ π : Proto (bipOwn U) (some (edges U E)) (Fin C.r → ZMod 2), π.nBell = 0 ∧ π.AllCross QOp.IsUnitary ∧ π.IsExact C ∧
          ∀ β, π.K β ≠ 0 → π.crossLayers β = ⌈(chi C.space (U : Set D) : ℝ) / (2 * matchNumber E)⌉₊) := by
  classical
  have weak : ∀ {E : Option (Set (Site D Bool × Site D Bool))} (π : Proto (bipOwn U) E (Fin C.r → ZMod 2)),
      π.AllCross fun p => 2 = 1 → p.IsRankTwo := by
    intro E π
    have h : ∀ T : GTree (NQ D Bool π.anc) (EdgeOk (bipOwn U) π.anc E) (Fin C.r → ZMod 2),
        T.AllPrims fun p => NCrossing (bipOwn U) p → 2 = 1 → p.IsRankTwo := by
      intro T
      induction T with
      | stop _ => trivial
      | coin _ _ _ next ih => exact fun i => ih i
      | step L next ih => exact ⟨fun i _ h => absurd h (by decide), fun o => ih o⟩
    exact h π.tree
  have strong : ∀ {E : Option (Set (Site D Bool × Site D Bool))} (π : Proto (bipOwn U) E (Fin C.r → ZMod 2)),
      π.AllCross QOp.IsCNOT → π.AllCross fun p => 1 = 1 → p.IsRankTwo := by
    intro E π hπ
    have h : ∀ T : GTree (NQ D Bool π.anc) (EdgeOk (bipOwn U) π.anc E) (Fin C.r → ZMod 2),
        (T.AllPrims fun p => NCrossing (bipOwn U) p → p.IsCNOT) → T.AllPrims fun p => NCrossing (bipOwn U) p → 1 = 1 → p.IsRankTwo := by
      intro T
      induction T with
      | stop _ => exact fun _ => trivial
      | coin _ _ _ next ih => exact fun h i => ih i (h i)
      | step L next ih => exact fun h => ⟨fun i hc _ => Or.inl (h.1 i hc), fun o => ih o (h.2 o)⟩
    exact h π.tree hπ
  let one : Fin 1 ↪ EndA U := ⟨fun i => Sum.inr i.val, fun _ _ _ => Subsingleton.elim _ _⟩
  let one' : Fin 1 ↪ EndB U := ⟨fun i => Sum.inr i.val, fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨fun m => ⟨?_, fun hm => bell_enough hC hm⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun E hE => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨π, rfl, hex⟩
    exact bell_needed hC π hex
  · intro π h0 hg hex β hβ
    have h := two_lower hC π hex 1 (Or.inl rfl) (strong π hg) β hβ
    rwa [h0, zero_add, one_mul] at h
  · obtain ⟨π, h0, hg, hex, hb⟩ := attain (U := U) (E := none) false hC one one' (fun _ h => by simp at h) (chi C.space (U : Set D))
      (by simp [Cut38.extra])
    exact ⟨π, h0, hg, hex, fun β => by rw [(hb β).1, mul_one]⟩
  · intro π h0 hex β hβ
    have h := two_lower hC π hex 2 (Or.inr rfl) (weak π) β hβ
    rw [h0, zero_add, mul_comm] at h
    simpa only [Nat.cast_ofNat] using (Cut38.ceil_bound (b := 2) (by decide)).mpr h
  · obtain ⟨π, h0, hg, hex, hb⟩ := attain (U := U) (E := none) true hC one one' (fun _ h => by simp at h)
      ⌈(chi C.space (U : Set D) : ℝ) / 2⌉₊
      (by simpa [Cut38.extra] using Cut38.needed (chi C.space (U : Set D)) 2 (by decide))
    exact ⟨π, h0, hg, hex, fun β => by rw [(hb β).1, mul_one]⟩
  all_goals obtain ⟨x, y, hxy⟩ := exists_matching E
  · intro π h0 hg hex β hβ
    have h := two_lower hC π hex 1 (Or.inl rfl) (strong π hg) β hβ
    rw [h0, zero_add, one_mul] at h
    rw [Cut38.ceil_bound hE, mul_comm]
    exact h.trans (count_le_layers π.tree β.2.1)
  · obtain ⟨π, h0, hg, hex, hb⟩ := attain (U := U) (E := some (edges U E)) false hC x y
      (fun E' h i => by
        obtain rfl := Option.some_injective _ h
        exact ⟨_, hxy i, rfl⟩) ⌈(chi C.space (U : Set D) : ℝ) / matchNumber E⌉₊
      (by simpa only [Cut38.extra, Bool.false_eq_true, if_false, add_zero] using Cut38.needed (chi C.space (U : Set D)) _ hE)
    refine ⟨π, h0, hg, hex, fun β hβ => le_antisymm (hb β).2 ?_⟩
    have h := two_lower hC π hex 1 (Or.inl rfl) (strong π hg) β hβ
    rw [h0, zero_add, one_mul] at h
    rw [Cut38.ceil_bound hE, mul_comm]
    exact h.trans (count_le_layers π.tree β.2.1)
  · intro π h0 hex β hβ
    have h := two_lower hC π hex 2 (Or.inr rfl) (weak π) β hβ
    rw [h0, zero_add] at h
    have h1 := (Cut38.ceil_bound (b := 2 * matchNumber E) (n := chi C.space (U : Set D)) (r := π.crossLayers β) (by omega)).mpr
      (h.trans (by
        have h2 := count_le_layers π.tree β.2.1
        calc 2 * π.crossCount β ≤ 2 * (matchNumber E * π.crossLayers β) := Nat.mul_le_mul_left 2 h2
          _ = _ := by ring))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1
  · obtain ⟨π, h0, hg, hex, hb⟩ := attain (U := U) (E := some (edges U E)) true hC x y
      (fun E' h i => by
        obtain rfl := Option.some_injective _ h
        exact ⟨_, hxy i, rfl⟩) ⌈(chi C.space (U : Set D) : ℝ) / (2 * matchNumber E)⌉₊
      (by simpa only [Cut38.extra, if_true, Nat.cast_mul, Nat.cast_ofNat, ← two_mul] using
        Cut38.needed (chi C.space (U : Set D)) (2 * matchNumber E) (by omega))
    refine ⟨π, h0, hg, hex, fun β hβ => le_antisymm (hb β).2 ?_⟩
    have h := two_lower hC π hex 2 (Or.inr rfl) (weak π) β hβ
    rw [h0, zero_add] at h
    have h1 := (Cut38.ceil_bound (b := 2 * matchNumber E) (n := chi C.space (U : Set D)) (r := π.crossLayers β) (by omega)).mpr
      (h.trans (by
        have h2 := count_le_layers π.tree β.2.1
        calc 2 * π.crossCount β ≤ 2 * (matchNumber E * π.crossLayers β) := Nat.mul_le_mul_left 2 h2
          _ = _ := by ring))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h1

end Main

end C3.TwoParty
