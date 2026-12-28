import C3.New.SectorTests

/-!
# Circuits with a recorded Pauli frame

Remark 3 and Lemma 27 for circuits.  `StateTests` and `FrameTests` are the two conditions on every unit vector
of every joint eigenspace, stated with the state `outputState` after the physical process.
`state_tests_iff` and `frame_tests_iff` show that they are equivalent to exact extraction on all operators, and
`frame_kraus` gives `P† K_β = c_β Π_s` for every branch.

`corrected c` is the circuit `c` followed by one layer of single-qubit gates that removes the recorded Pauli
operator.  It has the same two-qubit operations in the same layers, and it is exact if and only if `c` is exact up
to the frame (`corrected_exact_iff`).  Hence every bound for exact circuits holds for circuits with a frame:
`framed_bounds` lists Theorem 13 and the bounds of Remark 14, `framed_S1` the weighted sum over regions.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Continuing a trajectory -/

section Up

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R R' : Type}
  (f : R → GTree X ok R') (g : ∀ r, (f r).Traj)

/-- A trajectory of the first circuit, continued by the trajectory `g` of the second one. -/
def up : (T : GTree X ok R) → T.Traj → (tbind T f).Traj
  | GTree.stop r, _ => g r
  | GTree.step _ next, ⟨o, a, β⟩ => ⟨o, a, up (next o) β⟩
  | GTree.coin _ _ _ next, ⟨i, β⟩ => ⟨i, up (next i) β⟩

lemma op_up : ∀ (T : GTree X ok R) (β : T.Traj),
    (tbind T f).op (up f g T β) = (f (T.report β)).op (g (T.report β)) * T.op β
  | GTree.stop _, _ => (Matrix.mul_one _).symm
  | GTree.step L next, ⟨o, a, β⟩ => by
    change (tbind (next o) f).op (up f g (next o) β) * L.op o a = _ * ((next o).op β * L.op o a)
    rw [op_up (next o) β, Matrix.mul_assoc]
    rfl
  | GTree.coin n p hp next, ⟨i, β⟩ => by
    change ((Real.sqrt (p i) : ℝ) : ℂ) • (tbind (next i) f).op (up f g (next i) β) =
      _ * (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β)
    rw [op_up (next i) β, Matrix.mul_smul]
    rfl

lemma report_up : ∀ (T : GTree X ok R) (β : T.Traj),
    (tbind T f).report (up f g T β) = (f (T.report β)).report (g (T.report β))
  | GTree.stop _, _ => rfl
  | GTree.step _ next, ⟨o, _, β⟩ => report_up (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => report_up (next i) β

lemma layers_up : ∀ (T : GTree X ok R) (β : T.Traj),
    (tbind T f).layers (up f g T β) = T.layers β + (f (T.report β)).layers (g (T.report β))
  | GTree.stop _, _ => (Nat.zero_add _).symm
  | GTree.step L next, ⟨o, _, β⟩ => by
    change (if 0 < L.m then 1 else 0) + (tbind (next o) f).layers (up f g (next o) β) =
      (if 0 < L.m then 1 else 0) + (next o).layers β + _
    rw [layers_up (next o) β, Nat.add_assoc]
    rfl
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layers_up (next i) β

lemma countWith_up (P : QOp X → Prop) : ∀ (T : GTree X ok R) (β : T.Traj),
    (tbind T f).countWith P (up f g T β) = T.countWith P β + (f (T.report β)).countWith P (g (T.report β))
  | GTree.stop _, _ => (Nat.zero_add _).symm
  | GTree.step L next, ⟨o, _, β⟩ => by
    classical
    change (Finset.univ.filter fun i => P (L.prim i)).card + (tbind (next o) f).countWith P (up f g (next o) β) =
      (Finset.univ.filter fun i => P (L.prim i)).card + (next o).countWith P β + _
    rw [countWith_up P (next o) β, Nat.add_assoc]
    rfl
  | GTree.coin _ _ _ next, ⟨i, β⟩ => countWith_up P (next i) β

lemma layersWith_up (P : QOp X → Prop) : ∀ (T : GTree X ok R) (β : T.Traj),
    (tbind T f).layersWith P (up f g T β) = T.layersWith P β + (f (T.report β)).layersWith P (g (T.report β))
  | GTree.stop _, _ => (Nat.zero_add _).symm
  | GTree.step L next, ⟨o, _, β⟩ => by
    classical
    change (if ∃ i, P (L.prim i) then 1 else 0) + (tbind (next o) f).layersWith P (up f g (next o) β) =
      (if ∃ i, P (L.prim i) then 1 else 0) + (next o).layersWith P β + _
    rw [layersWith_up P (next o) β, Nat.add_assoc]
    rfl
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layersWith_up P (next i) β

lemma logRank_up (L : Finset X) : ∀ (T : GTree X ok R) (β : T.Traj),
    logRank L (tbind T f) (up f g T β) = logRank L T β + logRank L (f (T.report β)) (g (T.report β))
  | GTree.stop _, _ => (zero_add _).symm
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    classical
    change ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim i).Crosses L),
        Real.logb 2 (opRank (side (Lr.prim i).sites L) ((Lr.prim i).kraus (o i) (a i))) +
          logRank L (tbind (next o) f) (up f g (next o) β) =
      ∑ i ∈ Finset.univ.filter (fun i => (Lr.prim i).Crosses L),
        Real.logb 2 (opRank (side (Lr.prim i).sites L) ((Lr.prim i).kraus (o i) (a i))) +
          logRank L (next o) β + _
    rw [logRank_up L (next o) β, add_assoc]
    rfl
  | GTree.coin _ _ _ next, ⟨i, β⟩ => logRank_up L (next i) β

lemma up_injective : ∀ T : GTree X ok R, Function.Injective (up f g T)
  | GTree.stop _ => fun _ _ _ => rfl
  | GTree.step _ next => by
    rintro ⟨o, a, β⟩ ⟨o', a', β'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1
    obtain ⟨h3, h4⟩ := Prod.ext_iff.mp (eq_of_heq h2)
    change a = a' at h3
    subst h3
    rw [up_injective (next o) h4]
  | GTree.coin _ _ _ next => by
    rintro ⟨i, β⟩ ⟨i', β'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    subst h1
    rw [up_injective (next i) (eq_of_heq h2)]

lemma up_surjective (hf : ∀ r, Subsingleton (f r).Traj) : ∀ T : GTree X ok R, Function.Surjective (up f g T)
  | GTree.stop r => fun β => ⟨(), (hf r).elim _ _⟩
  | GTree.step _ next => by
    rintro ⟨o, a, β⟩
    obtain ⟨β', h⟩ := up_surjective hf (next o) β
    exact ⟨⟨o, a, β'⟩, by rw [← h]; rfl⟩
  | GTree.coin _ _ _ next => by
    rintro ⟨i, β⟩
    obtain ⟨β', h⟩ := up_surjective hf (next i) β
    exact ⟨⟨i, β'⟩, by rw [← h]; rfl⟩

lemma allPrims_tbind {Q : QOp X → Prop} (hf : ∀ r, (f r).AllPrims Q) :
    ∀ T : GTree X ok R, T.AllPrims Q → (tbind T f).AllPrims Q
  | GTree.stop r, _ => hf r
  | GTree.step _ next, h => ⟨h.1, fun o => allPrims_tbind hf (next o) (h.2 o)⟩
  | GTree.coin _ _ _ next, h => fun i => allPrims_tbind hf (next i) (h i)

end Up

/-! ### The layer that removes a Pauli operator -/

section Frame

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}
  {S : Type}

/-- The layer with one single-qubit operation on every data qubit; `u q o` is the Kraus operator for the outcome `o`. -/
noncomputable def siteLayer (G : SimpleGraph V) (pos : D ↪ V) {nO : ℕ} (u : D → Fin nO → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ q, ∑ o, (u q o)ᴴ * u q o = 1) : GLayer V (HwLocal G) :=
  IntrinsicCost.uLayer (fun q : D => ({pos q} : Finset V)) (fun q o => lift1 (pos q) (u q o))
    (fun q => by
      simp only [lift1_conjTranspose, lift1_mul]
      rw [← lift1_sum, hu, lift1_one])
    (fun _ _ h => Finset.disjoint_singleton.mpr fun h' => h (pos.injective h'))
    (fun _ => Or.inl (Finset.card_singleton _))

/-- The layer acts as a product on the data qubits and trivially on the ancilla qubits. -/
lemma siteLayer_op {nO : ℕ} (u : D → Fin nO → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ q, ∑ o, (u q o)ᴴ * u q o = 1)
    (o : Fin (Fintype.card D) → Fin nO) (a : (siteLayer G pos u hu).KIdx) (x y : D → Fin 2) (b b' : Anc pos → Fin 2) :
    (siteLayer G pos u hu).op o a (fullCfg pos x b) (fullCfg pos y b') =
      if b = b' then locOp (fun q => u q (o (Fintype.equivFin D q))) x y else 0 := by
  classical
  unfold siteLayer
  refine (congrFun (congrFun (uLayer_op _ _ _ _ _ o a) _) _).trans ?_
  unfold uOp
  have e1 : (∀ w, (∀ q : D, w ∉ ({pos q} : Finset V)) → fullCfg pos x b w = fullCfg pos y b' w) ↔ b = b' := by
    constructor
    · intro h
      funext w
      have h1 := h w.1 fun q hq => w.2 q (Finset.mem_singleton.mp hq).symm
      rwa [cfg_anc, cfg_anc] at h1
    · rintro rfl w hw
      have h1 : ∀ q, pos q ≠ w := fun q hq => hw q (Finset.mem_singleton.mpr hq.symm)
      exact (cfg_anc pos x b ⟨w, h1⟩).trans (cfg_anc pos y b ⟨w, h1⟩).symm
  by_cases h : b = b'
  · rw [if_pos (e1.mpr h), if_pos h]
    unfold locOp
    refine Finset.prod_congr rfl fun q _ => ?_
    change u q _ (fullCfg pos x b (pos q)) (fullCfg pos y b' (pos q)) = _
    rw [cfg_data, cfg_data]
  · rw [if_neg fun h2 => h (e1.mp h2), if_neg h]

/-- The layer with one single-qubit Pauli gate on every data qubit. -/
noncomputable def frameLayer (G : SimpleGraph V) (pos : D ↪ V) (v : BinVec D) : GLayer V (HwLocal G) :=
  siteLayer G pos (fun q (_ : Fin 1) => pauli1 (v (q, 0)) (v (q, 1)))
    (fun q => sum_kraus_one (by rw [pauli1_herm, pauli1_sq]))

lemma frameLayer_op (v : BinVec D) (o : (frameLayer G pos v).Out) (a : (frameLayer G pos v).KIdx)
    (x y : D → Fin 2) (b b' : Anc pos → Fin 2) :
    (frameLayer G pos v).op o a (fullCfg pos x b) (fullCfg pos y b') = if b = b' then pauliOp v x y else 0 :=
  siteLayer_op (fun q (_ : Fin 1) => pauli1 (v (q, 0)) (v (q, 1))) _ o a x y b b'

/-- Every operation of the layer acts on one qubit. -/
lemma frameLayer_card (v : BinVec D) (i : Fin (frameLayer G pos v).m) :
    ((frameLayer G pos v).prim i).sites.card = 1 := Finset.card_singleton _

/-- The tree that removes the recorded Pauli operator and returns the syndrome. -/
noncomputable def frameTree (G : SimpleGraph V) (pos : D ↪ V) (r : S × BinVec D) : GTree V (HwLocal G) S :=
  GTree.step (frameLayer G pos r.2) fun _ => GTree.stop r.1

/-- Its unique trajectory. -/
noncomputable def frameTraj (r : S × BinVec D) : (frameTree G pos r).Traj := ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), ()⟩

lemma frameTree_subsingleton (r : S × BinVec D) : Subsingleton (frameTree G pos r).Traj := by
  constructor
  rintro ⟨o, a, u⟩ ⟨o', a', u'⟩
  have h1 : o = o' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
  subst h1
  have h2 : a = a' := funext fun i => Subsingleton.elim (α := Fin 1) _ _
  subst h2
  rfl

/-- **The circuit followed by one layer of single-qubit gates that removes the recorded Pauli operator.** -/
noncomputable def corrected (c : HwCircuit G pos (S × BinVec D)) : HwCircuit G pos S where
  ancK := c.ancK
  ancVec := c.ancVec
  anc_norm := c.anc_norm
  tree := tbind c.tree (frameTree G pos)

/-- The branch of the corrected circuit that continues a branch. -/
noncomputable def lift (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) : (corrected c).FTraj :=
  (β.1, up (frameTree G pos) frameTraj c.tree β.2.1, β.2.2)

lemma lift_bijective (c : HwCircuit G pos (S × BinVec D)) : Function.Bijective (lift c) := by
  constructor
  · rintro ⟨k, β, b⟩ ⟨k', β', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.mp h2
    have h5 := up_injective _ _ _ h3
    exact Prod.ext h1 (Prod.ext h5 h4)
  · rintro ⟨k, β, b⟩
    obtain ⟨β', h⟩ := up_surjective (frameTree G pos) frameTraj frameTree_subsingleton c.tree β
    exact ⟨(k, β', b), Prod.ext rfl (Prod.ext h rfl)⟩

lemma lift_report (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) :
    (corrected c).report (lift c β) = (c.report β).1 := report_up _ _ _ _

/-- The corrected branch applies the Pauli operator after the operator of the branch. -/
lemma lift_K (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) :
    (corrected c).K (lift c β) = pauliOp (c.report β).2 * c.K β := by
  classical
  ext x y
  have e0 : (corrected c).tree.op (lift c β).2.1 =
      (frameTree G pos (c.report β)).op (frameTraj (c.report β)) * c.tree.op β.2.1 := op_up _ _ _ _
  have e1 : ∀ z, (frameTree G pos (c.report β)).op (frameTraj (c.report β)) (fullCfg pos x β.2.2) z =
      (frameLayer G pos (c.report β).2).op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) (fullCfg pos x β.2.2) z :=
    fun z => congrFun (congrFun (Matrix.one_mul _) _) z
  change ∑ a, (corrected c).tree.op (lift c β).2.1 (fullCfg pos x β.2.2) (fullCfg pos y a) *
    ∏ w, c.ancVec w (β.1 w) (a w) = _
  rw [e0, Matrix.mul_apply]
  unfold HwCircuit.K
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, sum_cfg pos]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single β.2.2]
  · change _ * c.tree.op β.2.1 (fullCfg pos x' β.2.2) (fullCfg pos y a) * _ = _
    rw [mul_assoc]
    refine congrArg (· * _) ?_
    exact (e1 _).trans ((frameLayer_op _ _ _ _ _ _ _).trans (if_pos rfl))
  · intro b' _ hb
    have e2 : (frameTree G pos (c.report β)).op (frameTraj (c.report β)) (fullCfg pos x β.2.2) (fullCfg pos x' b') = 0 :=
      (e1 _).trans ((frameLayer_op _ _ _ _ _ _ _).trans (if_neg (Ne.symm hb)))
    exact (congrArg (· * _) ((congrArg (· * _) e2).trans (zero_mul _))).trans (zero_mul _)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliOp_isUnit (v : BinVec D) : pauliOp v * pauliOp v = 1 := CheckP10.l33_pauliOp_sq v

lemma pauliOp_herm (v : BinVec D) : (pauliOp v)ᴴ = pauliOp v := CheckP10.l33_pauliOp_herm v

lemma lift_K_ne (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) : (corrected c).K (lift c β) ≠ 0 ↔ c.K β ≠ 0 := by
  rw [lift_K, not_iff_not]
  constructor
  · intro h
    have h1 := congrArg (pauliOp (c.report β).2 * ·) h
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc, pauliOp_isUnit, Matrix.one_mul] at h1
    exact h1
  · intro h
    rw [h, Matrix.mul_zero]

/-- The corrected circuit is exact if and only if the circuit is exact up to the recorded frame. -/
theorem corrected_exact_iff (C : PauliList D) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) :
    (corrected c).IsExact C ↔ c.IsFramedExact C := by
  unfold HwCircuit.IsExact HwCircuit.IsFramedExact
  refine forall_congr' fun s => forall_congr' fun ρ => ?_
  have h : ∑ β ∈ Finset.univ.filter (fun β => (corrected c).report β = s),
      (corrected c).K β * ρ * ((corrected c).K β)ᴴ = ∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 = s),
        (pauliOp (c.report β).2)ᴴ * c.K β * ρ * (c.K β)ᴴ * pauliOp (c.report β).2 := by
    symm
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.ofBijective _ (lift_bijective c)) _ _ fun β => ?_
    rw [Equiv.ofBijective_apply, lift_report, lift_K, Matrix.conjTranspose_mul, pauliOp_herm]
    simp only [Matrix.mul_assoc]
  rw [h]

/-! #### Counts of the corrected circuit -/

lemma countWith_frame (P : QOp V → Prop) (hP : ∀ p, P p → p.IsTwoQubit) (r : S × BinVec D) (β : (frameTree G pos r).Traj) :
    (frameTree G pos r).countWith P β = 0 := by
  classical
  obtain ⟨o, a, u⟩ := β
  change (Finset.univ.filter fun i => P ((frameLayer G pos r.2).prim i)).card + 0 = 0
  rw [Nat.add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  have h1 := hP _ h
  unfold QOp.IsTwoQubit at h1
  rw [frameLayer_card] at h1
  exact absurd h1 (by decide)

lemma layersWith_frame (P : QOp V → Prop) (hP : ∀ p, P p → p.IsTwoQubit) (r : S × BinVec D)
    (β : (frameTree G pos r).Traj) : (frameTree G pos r).layersWith P β = 0 := by
  classical
  obtain ⟨o, a, u⟩ := β
  change (if ∃ i, P ((frameLayer G pos r.2).prim i) then 1 else 0) + 0 = 0
  rw [Nat.add_zero, if_neg]
  rintro ⟨i, h⟩
  have h1 := hP _ h
  unfold QOp.IsTwoQubit at h1
  rw [frameLayer_card] at h1
  exact absurd h1 (by decide)

lemma lift_layersWith (P : QOp V → Prop) (hP : ∀ p, P p → p.IsTwoQubit) (c : HwCircuit G pos (S × BinVec D))
    (β : c.FTraj) : (corrected c).tree.layersWith P (lift c β).2.1 = c.tree.layersWith P β.2.1 :=
  (layersWith_up _ _ P c.tree β.2.1).trans (by rw [layersWith_frame P hP, Nat.add_zero])

lemma lift_countWith (P : QOp V → Prop) (hP : ∀ p, P p → p.IsTwoQubit) (c : HwCircuit G pos (S × BinVec D))
    (β : c.FTraj) : (corrected c).tree.countWith P (lift c β).2.1 = c.tree.countWith P β.2.1 :=
  (countWith_up _ _ P c.tree β.2.1).trans (by rw [countWith_frame P hP, Nat.add_zero])

lemma one_not_crosses {p : QOp V} (h : p.sites.card = 1) (L : Finset V) : ¬ p.Crosses L := by
  rintro ⟨u, hu, w, hw, h1, h2⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  rw [hx, Finset.mem_singleton] at hu hw
  exact h2 (hw ▸ hu ▸ h1)

lemma countWith_congr' {R : Type} {P Q : QOp V → Prop} : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
    (∀ p, HwLocal G p → (P p ↔ Q p)) → t.countWith P β = t.countWith Q β
  | GTree.stop _, _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩, h => by
    classical
    change (Finset.univ.filter fun i => P (L.prim i)).card + (next o).countWith P β =
      (Finset.univ.filter fun i => Q (L.prim i)).card + (next o).countWith Q β
    rw [countWith_congr' (next o) β h]
    congr 2
    exact Finset.filter_congr fun i _ => h _ (L.prim_ok i)
  | GTree.coin _ _ _ next, ⟨i, β⟩, h => countWith_congr' (next i) β h

lemma lift_crossWith (L : Finset V) (P : QOp V → Prop) (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) :
    (corrected c).crossWith L P (lift c β) = c.crossWith L P β := by
  have e : ∀ {R : Type} (t : GTree V (HwLocal G) R) (γ : t.Traj), t.countWith (fun p => p.Crosses L ∧ P p) γ =
      t.countWith (fun p => p.IsTwoQubit ∧ p.Crosses L ∧ P p) γ := fun t γ =>
    countWith_congr' t γ fun p hp => ⟨fun h => ⟨CheckP10.f1_cross_twoQubit G L p hp h.1, h⟩, fun h => h.2⟩
  exact (e _ _).trans ((lift_countWith _ (fun p hp => hp.1) c β).trans (e _ _).symm)

lemma lift_cross (L : Finset V) (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) :
    (corrected c).cross L (lift c β) = c.cross L β := by
  have e : ∀ {R : Type} (t : GTree V (HwLocal G) R) (γ : t.Traj), t.countWith (fun p => p.Crosses L) γ =
      t.countWith (fun p => p.IsTwoQubit ∧ p.Crosses L) γ := fun t γ =>
    countWith_congr' t γ fun p hp => ⟨fun h => ⟨CheckP10.f1_cross_twoQubit G L p hp h, h⟩, fun h => h.2⟩
  exact (e _ _).trans ((lift_countWith _ (fun p hp => hp.1) c β).trans (e _ _).symm)

lemma lift_logRank (L : Finset V) (c : HwCircuit G pos (S × BinVec D)) (β : c.FTraj) :
    logRank L (corrected c).tree (lift c β).2.1 = logRank L c.tree β.2.1 := by
  classical
  refine (logRank_up _ _ L c.tree β.2.1).trans ?_
  have h : logRank L (frameTree G pos (c.report β)) (frameTraj (c.report β)) = 0 := by
    change ∑ i ∈ Finset.univ.filter (fun i => ((frameLayer G pos (c.report β).2).prim i).Crosses L), _ + (0 : ℝ) = 0
    rw [add_zero, Finset.filter_eq_empty_iff.mpr fun i _ => one_not_crosses (frameLayer_card _ i) L, Finset.sum_empty]
  exact (congrArg (_ + ·) h).trans (add_zero _)

/-- The numbers of layers with two-qubit operations of any kind agree. -/
theorem corrected_layersWith (P : QOp V → Prop) (hP : ∀ p, P p → p.IsTwoQubit) (c : HwCircuit G pos (S × BinVec D)) :
    (corrected c).worstLayersWith P = c.worstLayersWith P := by
  classical
  unfold HwCircuit.worstLayersWith
  refine le_antisymm (Finset.sup_le fun β' hβ' => ?_) (Finset.sup_le fun β hβ => ?_)
  · obtain ⟨β, rfl⟩ := (lift_bijective c).2 β'
    have h1 : c.K β ≠ 0 := (lift_K_ne c β).mp (by simpa using hβ')
    rw [lift_layersWith P hP]
    exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith P β.2.1) (by simp [h1])
  · have h1 : (corrected c).K (lift c β) ≠ 0 := (lift_K_ne c β).mpr (by simpa using hβ)
    rw [← lift_layersWith P hP]
    exact Finset.le_sup (f := fun β : (corrected c).FTraj => (corrected c).tree.layersWith P β.2.1) (by simp [h1])

theorem corrected_T2 (c : HwCircuit G pos (S × BinVec D)) : (corrected c).T2 = c.T2 :=
  corrected_layersWith _ (fun _ h => h) c

/-- One additional layer suffices. -/
theorem corrected_depth (c : HwCircuit G pos (S × BinVec D)) : (corrected c).depth ≤ c.depth + 1 := by
  classical
  unfold HwCircuit.depth
  refine Finset.sup_le fun β' hβ' => ?_
  obtain ⟨β, rfl⟩ := (lift_bijective c).2 β'
  have h1 : c.K β ≠ 0 := (lift_K_ne c β).mp (by simpa using hβ')
  have h2 : (corrected c).tree.layers (lift c β).2.1 = c.tree.layers β.2.1 +
      (frameTree G pos (c.report β)).layers (frameTraj (c.report β)) := layers_up _ _ _ _
  have h3 : (frameTree G pos (c.report β)).layers (frameTraj (c.report β)) ≤ 1 := by
    change (if 0 < (frameLayer G pos (c.report β).2).m then 1 else 0) + 0 ≤ 1
    split_ifs <;> decide
  rw [h2]
  have h4 : c.tree.layers β.2.1 ≤ (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).sup fun β => c.tree.layers β.2.1 :=
    Finset.le_sup (f := fun β : c.FTraj => c.tree.layers β.2.1) (by simp [h1])
  omega

/-- A condition on the two-qubit operations carries over. -/
lemma corrected_allPrims {Q : QOp V → Prop} (hQ : ∀ p : QOp V, p.sites.card = 1 → Q p) (c : HwCircuit G pos (S × BinVec D))
    (h : c.AllPrims Q) : (corrected c).AllPrims Q :=
  allPrims_tbind (frameTree G pos) (fun r => ⟨fun i => hQ _ (frameLayer_card r.2 i), fun _ => trivial⟩) c.tree h

end Frame

/-! ### Remark 3 and Lemma 27 for circuits -/

section Tests

open scoped Kronecker

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] in
lemma sum_fiber_dep {A B : Type} [Fintype A] [DecidableEq B] (g : A → B) (F : (b : B) → {a // g a = b} → ℝ) (b : B) :
    ∑ a, (if g a = b then F (g a) ⟨a, rfl⟩ else 0) = ∑ α : {a // g a = b}, F b α := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun a => g a = b) _ (fun a => by simp) fun a => F (g a) ⟨a, rfl⟩]
  refine Finset.sum_congr rfl fun α _ => ?_
  obtain ⟨a, rfl⟩ := α
  rfl

lemma sum_fiber_all {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (g : A → B) (p : B → Prop)
    [DecidablePred p] (F : (b : B) → {a // g a = b} → ℝ) :
    ∑ a ∈ Finset.univ.filter (fun a => p (g a)), F (g a) ⟨a, rfl⟩ = ∑ b ∈ Finset.univ.filter p, ∑ α, F b α := by
  rw [Finset.sum_filter, ← sum_fiber g p]
  exact Finset.sum_congr rfl fun b _ => sum_fiber_dep g F b

/-- The state after the process, as a sum over the branches with one returned label. -/
lemma outputState_krausMap {R : Type} [DecidableEq R] (c : HwCircuit G pos R) (r : R)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    outputState c r ρ = krausMap (fun β : {β : c.FTraj // c.report β = r} => c.K β.1) ρ := by
  rw [outputState_eq]
  unfold krausMap
  exact (Finset.sum_subtype (p := fun β : c.FTraj => c.report β = r) _ (fun β => by simp)
    fun β => c.K β * ρ * (c.K β)ᴴ)

/-- The test of Remark 3 without a frame: on every unit vector of every joint eigenspace the circuit returns the
syndrome of the eigenspace with probability one and does not change the state. -/
def StateTests (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) : Prop :=
  ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj t *ᵥ ψ = ψ →
    ∑ s ∈ Finset.univ.filter (fun s => s ≠ t), (outputState c s (Matrix.vecMulVec ψ (star ψ))).trace = 0 ∧
    outputState c t (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec ψ (star ψ)

/-- The test with a frame: the circuit returns the syndrome and a Pauli operator, both determined by the
observed outcomes, and the state is the input after this Pauli operator has been removed. -/
def FrameTests (C : PauliList D) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) : Prop :=
  ∀ (t : Fin C.r → ZMod 2) (ψ : (D → Fin 2) → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 → C.proj t *ᵥ ψ = ψ →
    ∑ s ∈ Finset.univ.filter (fun s => s ≠ t), ∑ v, (outputState c (s, v) (Matrix.vecMulVec ψ (star ψ))).trace = 0 ∧
    ∑ v, (pauliOp v)ᴴ * outputState c (t, v) (Matrix.vecMulVec ψ (star ψ)) * pauliOp v = Matrix.vecMulVec ψ (star ψ)

lemma pauliOp_unitary (v : BinVec D) : pauliOp v * (pauliOp v)ᴴ = 1 := by
  rw [pauliOp_herm, pauliOp_isUnit]

/-- The conditions for a circuit with a frame are the conditions of Lemma 27 for the measurement whose outcomes
are the returned pairs. -/
lemma frame_tests_eq (C : PauliList D) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) :
    FrameTests C c ↔ SectorTests C.proj (fun (o : (Fin C.r → ZMod 2) × BinVec D) (β : {β : c.FTraj // c.report β = o}) =>
      c.K β.1) Prod.fst (fun o => pauliOp o.2) := by
  unfold FrameTests SectorTests
  refine forall_congr' fun t => forall_congr' fun ψ => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl)
  · rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s ≠ t
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_pos h, outputState_krausMap]
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun v _ => ?_).symm
      rw [if_neg h]
  · rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_pos rfl, outputState_krausMap]
    · intro s _ h
      refine Finset.sum_eq_zero fun v _ => if_neg h
    · intro h
      exact absurd (Finset.mem_univ _) h

lemma framed_eq (C : PauliList D) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) :
    c.IsFramedExact C ↔ ∀ t M, ∑ o ∈ Finset.univ.filter (fun o : (Fin C.r → ZMod 2) × BinVec D => o.1 = t),
      (pauliOp o.2)ᴴ * krausMap (fun β : {β : c.FTraj // c.report β = o} => c.K β.1) M * pauliOp o.2 =
        C.proj t * M * C.proj t := by
  unfold HwCircuit.IsFramedExact
  refine forall_congr' fun t => forall_congr' fun M => Eq.congr ?_ rfl
  have h1 : ∀ o : (Fin C.r → ZMod 2) × BinVec D, (pauliOp o.2)ᴴ *
      krausMap (fun β : {β : c.FTraj // c.report β = o} => c.K β.1) M * pauliOp o.2 =
      ∑ β : c.FTraj, if c.report β = o then (pauliOp (c.report β).2)ᴴ * c.K β * M * (c.K β)ᴴ *
        pauliOp (c.report β).2 else 0 := by
    intro o
    rw [← outputState_krausMap, outputState_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : c.report β = o
    · rw [if_pos h, if_pos h, h]
      simp only [Matrix.mul_assoc]
    · rw [if_neg h, if_neg h]
  simp only [h1]
  rw [sum_fiber (fun β => c.report β) (fun o : (Fin C.r → ZMod 2) × BinVec D => o.1 = t), Finset.sum_filter]

/-- **Remark 3 and Lemma 27 with a recorded Pauli frame**: the tests on the joint eigenspaces hold if and only if
the circuit is exact up to the frame, on every operator. -/
theorem frame_tests_iff (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) : FrameTests C c ↔ c.IsFramedExact C := by
  rw [frame_tests_eq, framed_eq]
  exact sector_iff (resolution_proj C hC) fun o => pauliOp_unitary o.2

/-- Every branch of such a circuit satisfies `P† K_β = c_β Π_s`, and the weights of the branches with one syndrome
add up to one. -/
theorem frame_kraus (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D))
    (h : FrameTests C c) : ∃ z : c.FTraj → ℂ, (∀ β, (pauliOp (c.report β).2)ᴴ * c.K β = z β • C.proj (c.report β).1 ∧
      c.K β = z β • (pauliOp (c.report β).2 * C.proj (c.report β).1)) ∧
      ∀ s, C.proj s ≠ 0 → ∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 = s), ‖z β‖ ^ 2 = 1 := by
  have h0 : ∃ z : (o : (Fin C.r → ZMod 2) × BinVec D) → {β : c.FTraj // c.report β = o} → ℂ,
      (∀ o β, c.K β.1 = z o β • (pauliOp o.2 * C.proj o.1)) ∧
      ∀ t, C.proj t ≠ 0 → ∑ o ∈ Finset.univ.filter (fun o : (Fin C.r → ZMod 2) × BinVec D => o.1 = t),
        ∑ α, ‖z o α‖ ^ 2 = 1 :=
    sector_kraus (resolution_proj C hC) (fun o => pauliOp_unitary o.2) ((frame_tests_eq C c).mp h)
  obtain ⟨z, h1, h2⟩ := h0
  refine ⟨fun β => z (c.report β) ⟨β, rfl⟩, fun β => ⟨?_, h1 (c.report β) ⟨β, rfl⟩⟩, fun s hs => ?_⟩
  · have e := h1 (c.report β) ⟨β, rfl⟩
    change c.K β = _ at e
    rw [e, Matrix.mul_smul, ← Matrix.mul_assoc, pauliOp_herm, pauliOp_isUnit, Matrix.one_mul]
  · have h3 := sum_fiber_all c.report (fun o => o.1 = s) fun o α => ‖z o α‖ ^ 2
    exact h3.trans (h2 s hs)

/-- The circuit without a frame, seen as one that always returns the trivial Pauli operator. -/
lemma state_tests_eq (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    StateTests C c ↔ SectorTests C.proj (fun (o : Fin C.r → ZMod 2) (β : {β : c.FTraj // c.report β = o}) => c.K β.1)
      id (fun _ => 1) := by
  unfold StateTests SectorTests
  refine forall_congr' fun t => forall_congr' fun ψ => forall_congr' fun _ => forall_congr' fun _ => ?_
  refine and_congr (Eq.congr (Finset.sum_congr rfl fun s _ => by rw [outputState_krausMap]) rfl) (Eq.congr ?_ rfl)
  rw [Finset.sum_filter, Finset.sum_eq_single t]
  · rw [if_pos (show id t = t from rfl), outputState_krausMap, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · intro s _ h
    exact if_neg h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Remark 3**: a circuit that returns the correct syndrome with probability one and preserves every pure state in
every joint eigenspace is exact, on every operator; and conversely. -/
theorem state_tests_iff (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    StateTests C c ↔ c.IsExact C := by
  rw [state_tests_eq, sector_iff (resolution_proj C hC) fun o => by rw [Matrix.conjTranspose_one, Matrix.one_mul]]
  unfold HwCircuit.IsExact
  refine forall_congr' fun t => forall_congr' fun M => Eq.congr ?_ rfl
  rw [Finset.sum_filter, Finset.sum_eq_single t]
  · rw [if_pos (show id t = t from rfl), ← outputState_krausMap, outputState_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · intro s _ h
    exact if_neg h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every branch of such a circuit applies `c_β Π_s`. -/
theorem state_kraus (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (h : StateTests C c) (β : c.FTraj) : ∃ z : ℂ, c.K β = z • C.proj (c.report β) :=
  CheckP10.t35_K_prop C hC c ((state_tests_iff C hC c).mp h) β

/-- **The tests give the ideal measurement on inputs with a reference system.** -/
theorem frame_reference (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D))
    (h : FrameTests C c) {R : Type} [Fintype R] [DecidableEq R] (s : Fin C.r → ZMod 2)
    (ρ : Matrix ((D → Fin 2) × R) ((D → Fin 2) × R) ℂ) :
    ∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 = s),
      (((pauliOp (c.report β).2)ᴴ * c.K β) ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (((pauliOp (c.report β).2)ᴴ * c.K β) ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
      (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) := by
  have h1 := (frame_tests_iff C hC c).mp h s
  have h2 := kraus_with_reference (R := R) (Finset.univ.filter fun β => (c.report β).1 = s) {()}
    (fun β => (pauliOp (c.report β).2)ᴴ * c.K β) (fun _ => C.proj s) (fun ρ => by
      rw [Finset.sum_singleton, proj_herm C hC s, ← h1 ρ]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]) ρ
  rw [h2, Finset.sum_singleton, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, proj_herm C hC s]

/-! ### The bounds for circuits with a frame -/

/-- **Lemma 27, last part.**  A circuit that passes the tests with a recorded frame obeys Theorem 13 and the bounds
of Remark 14, although the frame is never removed by gates. -/
theorem framed_bounds (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (h : FrameTests C c) :
    c.T2 ≤ c.depth ∧ ∀ L : Finset V,
      (∀ β : c.FTraj, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β ∧
        (chi C.space (dataIn pos L : Set D) : ℝ) ≤ logRank L c.tree β.2.1) ∧
      (0 < (edgeBoundary G L).card →
        (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * (edgeBoundary G L).card) ≤ c.T2) ∧
      (edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0) ∧
      (0 < bdryMatching G L → (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.T2) ∧
      (c.AllPrims (fun p => p.Crosses L → RankAt L 2 p) →
        (∀ β : c.FTraj, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
        (0 < (edgeBoundary G L).card → (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤ c.T2) ∧
        (0 < bdryMatching G L → (chi C.space (dataIn pos L : Set D) : ℝ) / bdryMatching G L ≤ c.T2)) ∧
      (c.AllPrims (fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) →
        ∀ β : c.FTraj, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤
          2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β + c.crossWith L QOp.IsPauliMeas β) := by
  have hex : (corrected c).IsExact C := (corrected_exact_iff C c).mpr ((frame_tests_iff C hC c).mp h)
  refine ⟨two_le_depth c, fun L => ?_⟩
  have h1 := (theorem_13 G pos C hC hI (corrected c) hex).2 L
  rw [corrected_T2] at h1
  have h2 := matching_bound C hC hI (corrected c) hex L
  rw [corrected_T2] at h2
  refine ⟨fun β hβ => ⟨?_, ?_⟩, h1.2.1, h1.2.2, h2.2, fun hr => ?_, fun hr β hβ => ?_⟩
  · rw [← lift_cross]
    exact (h1.1 _ ((lift_K_ne c β).mpr hβ)).1
  · rw [← lift_logRank]
    exact chi_le_logRank C hC hI (corrected c) hex L _ ((lift_K_ne c β).mpr hβ)
  · have h3 := remark_14_rank_two C hC hI (corrected c) hex L
      (corrected_allPrims (fun p hp hc => absurd hc (one_not_crosses hp L)) c hr)
    rw [corrected_T2] at h3
    refine ⟨fun β hβ => ?_, h3.2.1, h3.2.2⟩
    rw [← lift_cross]
    exact h3.1 _ ((lift_K_ne c β).mpr hβ)
  · have h3 := chi_le_weighted C hC hI (corrected c) hex L
      (corrected_allPrims (fun p hp hc => absurd hc (one_not_crosses hp L)) c hr) _ ((lift_K_ne c β).mpr hβ)
    rw [lift_crossWith, lift_crossWith] at h3
    exact h3

/-- Lemma S1 for circuits with a frame. -/
theorem framed_S1 (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ)
    (y : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) (h : FrameTests C c) :
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (2 * ∑ v, y v) ≤ c.T2 ∧
    ((∀ i, c.AllPrims fun p => p.Crosses (W i) → RankAt (W i) 2 p) →
      (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2) := by
  have hex : (corrected c).IsExact C := (corrected_exact_iff C c).mpr ((frame_tests_iff C hC c).mp h)
  have h1 := lemma_S1 G pos C hC hI W w y hw hy hfeas hpos (corrected c) hex
  rw [corrected_T2] at h1
  exact ⟨h1.2.1, fun hr => h1.2.2 fun i =>
    corrected_allPrims (fun p hp hc => absurd hc (one_not_crosses hp (W i))) c (hr i)⟩

end Tests

end C3
