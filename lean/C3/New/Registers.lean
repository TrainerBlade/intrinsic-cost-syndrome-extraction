import C3.New.Locc

/-!
# Circuits in a larger register

An injection `e : X ↪ Y` of registers carries every operation, layer and circuit on `X` to one on `Y` that acts as the identity on
the qubits outside the range.  Outcomes, reports, layers and the number of operations of every type are unchanged.

* `widen e A`: the operator `A` with the identity on the other qubits.
* `mapTree e h T`: the circuit `T` in the register `Y`; `h` says that allowed operations are carried to allowed operations.
* `mapTree_op`, `mapTree_report`, `mapTree_countWith`, `mapTree_layersWith`, `mapTree_allPrims`: the properties of its branches.
-/

set_option linter.unusedSectionVars false

namespace C3.Reg

open IntrinsicCutCost IntrinsicCost Matrix Finset

variable {X Y : Type} [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y] (e : X ↪ Y)

/-! ### Operators -/

open Classical in
/-- An operator on `X`, with the identity on the other qubits of `Y`. -/
noncomputable def widen (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) : Matrix (Y → Fin 2) (Y → Fin 2) ℂ :=
  fun y y' => if ∀ w, w ∉ Set.range e → y w = y' w then A (y ∘ e) (y' ∘ e) else 0

lemma widen_apply (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) {y y' : Y → Fin 2} (h : ∀ w, w ∉ Set.range e → y w = y' w) :
    widen e A y y' = A (y ∘ e) (y' ∘ e) := by
  unfold widen
  rw [if_pos h]

lemma widen_off (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) {y y' : Y → Fin 2} (h : ¬ ∀ w, w ∉ Set.range e → y w = y' w) :
    widen e A y y' = 0 := by
  unfold widen
  rw [if_neg h]

/-- The configuration `u` on the range and `y` elsewhere. -/
noncomputable def fill (y : Y → Fin 2) (u : X → Fin 2) : Y → Fin 2 := Function.extend e u y

lemma fill_at (y : Y → Fin 2) (u : X → Fin 2) (x : X) : fill e y u (e x) = u x := e.injective.extend_apply _ _ _

lemma fill_comp (y : Y → Fin 2) (u : X → Fin 2) : fill e y u ∘ e = u := funext fun x => fill_at e y u x

lemma fill_off (y : Y → Fin 2) (u : X → Fin 2) {w : Y} (hw : w ∉ Set.range e) : fill e y u w = y w :=
  Function.extend_apply' _ _ _ hw

lemma fill_inj (y : Y → Fin 2) : Function.Injective (fill e y) := fun u u' h => by
  rw [← fill_comp e y u, h, fill_comp]

lemma fill_eq {y z : Y → Fin 2} (h : ∀ w, w ∉ Set.range e → y w = z w) : fill e y (z ∘ e) = z := by
  funext w
  by_cases hw : w ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hw
    exact fill_at e y _ x
  · rw [fill_off e y _ hw, h w hw]

/-- A sum over the configurations that agree with `y` outside the range. -/
lemma sum_fill {M : Type} [AddCommMonoid M] (y : Y → Fin 2) (F : (Y → Fin 2) → M)
    (h : ∀ z, (¬ ∀ w, w ∉ Set.range e → y w = z w) → F z = 0) : ∑ z, F z = ∑ u, F (fill e y u) := by
  symm
  refine Fintype.sum_of_injective (fill e y) (fill_inj e y) _ _ (fun z hz => h z fun h1 => hz ⟨z ∘ e, fill_eq e h1⟩) fun u => rfl

lemma widen_mul (A B : Matrix (X → Fin 2) (X → Fin 2) ℂ) : widen e A * widen e B = widen e (A * B) := by
  ext y y'
  rw [Matrix.mul_apply, sum_fill e y _ fun z hz => by rw [widen_off e A hz, zero_mul]]
  have h1 : ∀ u, widen e A y (fill e y u) = A (y ∘ e) u := by
    intro u
    rw [widen_apply e A fun w hw => (fill_off e y u hw).symm, fill_comp]
  by_cases h : ∀ w, w ∉ Set.range e → y w = y' w
  · rw [widen_apply e _ h, Matrix.mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [h1, widen_apply e B fun w hw => (fill_off e y u hw).trans (h w hw), fill_comp]
  · rw [widen_off e _ h]
    refine sum_eq_zero fun u _ => ?_
    rw [widen_off e B fun h2 => h fun w hw => (fill_off e y u hw).symm.trans (h2 w hw), mul_zero]

lemma widen_one : widen e (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ) = 1 := by
  ext y y'
  by_cases h : ∀ w, w ∉ Set.range e → y w = y' w
  · rw [widen_apply e _ h, Matrix.one_apply, Matrix.one_apply]
    refine if_congr ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩ rfl rfl
    rw [← fill_eq e h, ← h1]
    exact (fill_eq e fun w _ => rfl).symm
  · rw [widen_off e _ h, Matrix.one_apply, if_neg fun h1 => h fun w _ => by rw [h1]]

lemma widen_smul (c : ℂ) (A : Matrix (X → Fin 2) (X → Fin 2) ℂ) : widen e (c • A) = c • widen e A := by
  ext y y'
  rw [Matrix.smul_apply]
  by_cases h : ∀ w, w ∉ Set.range e → y w = y' w
  · rw [widen_apply e _ h, widen_apply e _ h, Matrix.smul_apply]
  · rw [widen_off e _ h, widen_off e _ h, smul_zero]

/-- `widen` as a homomorphism. -/
noncomputable def widenHom : Matrix (X → Fin 2) (X → Fin 2) ℂ →* Matrix (Y → Fin 2) (Y → Fin 2) ℂ where
  toFun := widen e
  map_one' := widen_one e
  map_mul' A B := (widen_mul e A B).symm

/-! ### Operations -/

/-- The register of an operation in `Y`. -/
noncomputable def siteE (S : Finset X) : ↥S ≃ ↥(S.map e) :=
  Equiv.ofBijective (fun x => ⟨e x.1, mem_map_of_mem e x.2⟩) ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)), by
    rintro ⟨w, hw⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hw
    exact ⟨⟨x, hx⟩, rfl⟩⟩

/-- The configurations of the register of an operation. -/
noncomputable def cfgE (S : Finset X) : (↥(S.map e) → Fin 2) ≃ (↥S → Fin 2) := (siteE e S).symm.arrowCongr (Equiv.refl _)

lemma cfgE_apply (S : Finset X) (z : ↥(S.map e) → Fin 2) (x : ↥S) : cfgE e S z x = z (siteE e S x) := rfl

lemma cfgE_restrict (S : Finset X) (y : Y → Fin 2) : cfgE e S (restrictCfg (S.map e) y) = restrictCfg S (y ∘ e) := rfl

lemma embedOp_map (S : Finset X) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) :
    embedOp (S.map e) (M.submatrix (cfgE e S) (cfgE e S)) = widen e (embedOp S M) := by
  ext y y'
  rw [embedOp_apply, Matrix.submatrix_apply, cfgE_restrict, cfgE_restrict]
  have h1 : (∀ w, w ∉ S.map e → y w = y' w) ↔
      (∀ w, w ∉ Set.range e → y w = y' w) ∧ ∀ x, x ∉ S → (y ∘ e) x = (y' ∘ e) x := by
    constructor
    · intro h
      refine ⟨fun w hw => h w fun h2 => hw ?_, fun x hx => h (e x) fun h2 => hx ?_⟩
      · obtain ⟨x, -, hx⟩ := mem_map.mp h2
        exact ⟨x, hx⟩
      · exact (mem_map' e).mp h2
    · rintro ⟨h2, h3⟩ w hw
      by_cases h4 : w ∈ Set.range e
      · obtain ⟨x, rfl⟩ := h4
        exact h3 x fun h5 => hw ((mem_map' e).mpr h5)
      · exact h2 w h4
  by_cases h : ∀ w, w ∉ Set.range e → y w = y' w
  · rw [widen_apply e _ h, embedOp_apply]
    exact if_congr (h1.trans ⟨fun h2 => h2.2, fun h2 => ⟨h, h2⟩⟩) rfl rfl
  · rw [widen_off e _ h, if_neg fun h2 => h (h1.mp h2).1]

/-- An operation in the register `Y`. -/
noncomputable def mapOp (p : QOp X) : QOp Y where
  sites := p.sites.map e
  nOut := p.nOut
  nKr := p.nKr
  kraus o a := (p.kraus o a).submatrix (cfgE e p.sites) (cfgE e p.sites)
  tp := by
    have h1 := Locc.submatrix_tp (cfgE e p.sites) (fun x : Fin p.nOut × Fin p.nKr => p.kraus x.1 x.2) (by
      rw [Fintype.sum_prod_type]
      exact p.tp)
    rw [Fintype.sum_prod_type] at h1
    exact h1

variable {ok : QOp X → Prop} {ok' : QOp Y → Prop} (h : ∀ p, ok p → ok' (mapOp e p)) {R : Type}

/-- A layer in the register `Y`. -/
noncomputable def mapLayer (L : GLayer X ok) : GLayer Y ok' where
  m := L.m
  prim i := mapOp e (L.prim i)
  prim_ok i := h _ (L.prim_ok i)
  disj i j hij := (disjoint_map e).mpr (L.disj i j hij)

lemma mapLayer_op (L : GLayer X ok) (o : L.Out) (a : L.KIdx) : (mapLayer e h L).op o a = widen e (L.op o a) := by
  change (List.ofFn fun i => embedOp ((L.prim i).sites.map e) (((L.prim i).kraus (o i) (a i)).submatrix _ _)).prod =
    widenHom e (List.ofFn fun i => embedOp (L.prim i).sites ((L.prim i).kraus (o i) (a i))).prod
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact embedOp_map e _ _

/-- A circuit in the register `Y`. -/
noncomputable def mapTree : GTree X ok R → GTree Y ok' R
  | GTree.stop r => GTree.stop r
  | GTree.step L next => GTree.step (mapLayer e h L) fun o => mapTree (next o)
  | GTree.coin n p hp next => GTree.coin n p hp fun i => mapTree (next i)

/-- The branches are the same. -/
noncomputable def mapTraj : (T : GTree X ok R) → T.Traj ≃ (mapTree e h T).Traj
  | GTree.stop _ => Equiv.refl Unit
  | GTree.step L next => Equiv.sigmaCongrRight fun o => Equiv.prodCongr (Equiv.refl L.KIdx) (mapTraj (next o))
  | GTree.coin n _ _ next => Equiv.sigmaCongrRight fun i : Fin n => mapTraj (next i)

theorem mapTree_op : ∀ (T : GTree X ok R) (β : T.Traj), (mapTree e h T).op (mapTraj e h T β) = widen e (T.op β)
  | GTree.stop _, _ => (widen_one e).symm
  | GTree.step L next, ⟨o, a, β⟩ => by
    change (mapTree e h (next o)).op (mapTraj e h (next o) β) * (mapLayer e h L).op o a = widen e ((next o).op β * L.op o a)
    rw [mapTree_op (next o) β, mapLayer_op, widen_mul]
  | GTree.coin _ p _ next, ⟨i, β⟩ => by
    change ((Real.sqrt (p i) : ℝ) : ℂ) • (mapTree e h (next i)).op (mapTraj e h (next i) β) =
      widen e (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β)
    rw [mapTree_op (next i) β, widen_smul]

theorem mapTree_report : ∀ (T : GTree X ok R) (β : T.Traj), (mapTree e h T).report (mapTraj e h T β) = T.report β
  | GTree.stop _, _ => rfl
  | GTree.step _ next, ⟨o, _, β⟩ => mapTree_report (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => mapTree_report (next i) β

theorem mapTree_layers : ∀ (T : GTree X ok R) (β : T.Traj), (mapTree e h T).layers (mapTraj e h T β) = T.layers β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩ => congrArg ((if 0 < L.m then 1 else 0) + ·) (mapTree_layers (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => mapTree_layers (next i) β

theorem mapTree_countWith {Q : QOp X → Prop} {Q' : QOp Y → Prop} (hQ : ∀ p, Q' (mapOp e p) ↔ Q p) :
    ∀ (T : GTree X ok R) (β : T.Traj), (mapTree e h T).countWith Q' (mapTraj e h T β) = T.countWith Q β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩ => by
    classical
    change (univ.filter fun i : Fin L.m => Q' (mapOp e (L.prim i))).card + (mapTree e h (next o)).countWith Q' (mapTraj e h (next o) β) =
      (univ.filter fun i => Q (L.prim i)).card + (next o).countWith Q β
    rw [mapTree_countWith hQ (next o) β]
    congr 2
    exact filter_congr fun i _ => hQ _
  | GTree.coin _ _ _ next, ⟨i, β⟩ => mapTree_countWith hQ (next i) β

theorem mapTree_layersWith {Q : QOp X → Prop} {Q' : QOp Y → Prop} (hQ : ∀ p, Q' (mapOp e p) ↔ Q p) :
    ∀ (T : GTree X ok R) (β : T.Traj), (mapTree e h T).layersWith Q' (mapTraj e h T β) = T.layersWith Q β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩ => by
    classical
    change (if ∃ i : Fin L.m, Q' (mapOp e (L.prim i)) then 1 else 0) + (mapTree e h (next o)).layersWith Q' (mapTraj e h (next o) β) =
      (if ∃ i, Q (L.prim i) then 1 else 0) + (next o).layersWith Q β
    rw [mapTree_layersWith hQ (next o) β]
    congr 1
    exact if_congr (exists_congr fun i => hQ _) rfl rfl
  | GTree.coin _ _ _ next, ⟨i, β⟩ => mapTree_layersWith hQ (next i) β

theorem mapTree_allPrims {Q : QOp X → Prop} {Q' : QOp Y → Prop} (hQ : ∀ p, Q p → Q' (mapOp e p)) :
    ∀ T : GTree X ok R, T.AllPrims Q → (mapTree e h T).AllPrims Q'
  | GTree.stop _, _ => trivial
  | GTree.step _ next, h1 => ⟨fun i => hQ _ (h1.1 i), fun o => mapTree_allPrims hQ (next o) (h1.2 o)⟩
  | GTree.coin _ _ _ next, h1 => fun i => mapTree_allPrims hQ (next i) (h1 i)

end C3.Reg
