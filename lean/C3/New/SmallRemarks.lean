import C3.New.EarlierBounds
import IntrinsicCost.Main.AnyGenerators
import C3.New.SeparableStates
import C3.New.FiveQubits
import C3.New.PatchCuts
import C3.New.CutGraph
import C3.New.CutTable
import C3.New.EdgeCover
import C3.New.Postprocess
import C3.New.SignedLists
import C3.New.GridComparison

/-!
# Short remarks in the main text

* `same_layers`, `least_same`: two lists of checks with the same binary space have the same least depth and the same least number of
  layers with two-qubit operations, for any set of allowed operations.
* `dbt_same_depths`, `dbt_same_depth`: the same for the restricted Clifford circuits of the reference on expansion, whose reports are parities of outcomes:
  independent generating sets of one signed group have the same least depth.
* `degree_le_pair_layers`: a circuit that applies a two-qubit operation on every edge of a graph has at least as many layers with
  two-qubit operations as every site has neighbors; `patch_every_pair`: on the surface-code patch, one operation for each pair of a check
  and one of its data qubits needs four layers.
* `chi_le_perimeter`: on the surface-code patch, `χ_U` is at most twice the number of pairs of neighboring data qubits that `U` separates.
* `classical_correlations`: for a set that is not correctable, the mutual information can consist of classical correlations alone, and
  a pure code state can have no entanglement across the bipartition.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Lists of checks with the same group -/

section SameGroup

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

lemma relabel_relabel {ok : QOp V → Prop} {R R' R'' : Type} (f : R' → R'') (g : R → R') :
    ∀ T : GTree V ok R, relabel f (relabel g T) = relabel (f ∘ g) T
  | GTree.stop _ => rfl
  | GTree.step L next => congrArg (GTree.step L) (funext fun o => relabel_relabel f g (next o))
  | GTree.coin n p hp next => congrArg (GTree.coin n p hp) (funext fun i => relabel_relabel f g (next i))

lemma recast_recast {R R' R'' : Type} (f : R' → R'') (g : R → R') (c : HwCircuit G pos R) :
    recast f (recast g c) = recast (f ∘ g) c := by
  unfold recast
  congr 1
  exact relabel_relabel f g c.tree

/-- **The same quantum circuit measures every other list with the same group.**  Let the lists `B` and `C` of commuting signed checks
span the same binary space; they may be dependent and have different numbers of checks.  Every exact circuit for `C` becomes an exact
circuit for `B` when a function of the reported syndrome replaces the report.  No layer and no operation changes. -/
theorem same_layers (C B : PauliList D) (hC : C.Commuting) (hB : B.space = C.space) (c : HwCircuit G pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) : ∃ φ : (Fin C.r → ZMod 2) → Fin B.r → ZMod 2,
      (recast φ c).IsExact B ∧ (recast φ c).depth = c.depth ∧ (recast φ c).T2 = c.T2 ∧
        (∀ P, (recast φ c).worstLayersWith P = c.worstLayersWith P) ∧ (∀ P, c.AllPrims P → (recast φ c).AllPrims P) ∧
        (CountsPreparation c → CountsPreparation (recast φ c)) := by
  obtain ⟨C', φ, hC', hI, hS, hex'⟩ := independent_recast C hC c hex
  obtain ⟨M, d, -, -, h1⟩ := exact_affine (G := G) (pos := pos) C' hC' hI B (hB.trans hS.symm)
  have h2 := (h1 _).mpr hex'
  rw [recast_recast] at h2
  exact ⟨_, h2, (recast_counts _ c).1, recast_worst _ c _, recast_worst _ c, (recast_ops _ c).1, (recast_ops _ c).2⟩

/-- **The least depth and the least number of layers with two-qubit operations depend only on the group**, for every set `P` of allowed
operations, with or without counted preparation. -/
theorem least_same (C B : PauliList D) (hC : C.Commuting) (hB : B.space = C.space) (P : QOp V → Prop) :
    leastDepth G pos B (fun c => c.AllPrims P) = leastDepth G pos C (fun c => c.AllPrims P) ∧
      leastT2 G pos B (fun c => c.AllPrims P) = leastT2 G pos C (fun c => c.AllPrims P) ∧
      leastDepth G pos B (fun c => c.AllPrims P ∧ CountsPreparation c) =
        leastDepth G pos C (fun c => c.AllPrims P ∧ CountsPreparation c) := by
  have hBC : B.Commuting := commuting_of_space hC hB
  have key : ∀ (B C : PauliList D), C.Commuting → B.space = C.space → ∀ t,
      ((∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.AllPrims P ∧ c.depth = t) →
        ∃ c : HwCircuit G pos (Fin B.r → ZMod 2), c.IsExact B ∧ c.AllPrims P ∧ c.depth = t) ∧
      ((∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.AllPrims P ∧ c.T2 = t) →
        ∃ c : HwCircuit G pos (Fin B.r → ZMod 2), c.IsExact B ∧ c.AllPrims P ∧ c.T2 = t) ∧
      ((∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ (c.AllPrims P ∧ CountsPreparation c) ∧ c.depth = t) →
        ∃ c : HwCircuit G pos (Fin B.r → ZMod 2), c.IsExact B ∧ (c.AllPrims P ∧ CountsPreparation c) ∧ c.depth = t) := by
    intro B C hC hB t
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨c, h1, h2, h3⟩
      obtain ⟨φ, h4, h5, -, -, h6, -⟩ := same_layers C B hC hB c h1
      exact ⟨_, h4, h6 P h2, h5.trans h3⟩
    · rintro ⟨c, h1, h2, h3⟩
      obtain ⟨φ, h4, -, h5, -, h6, -⟩ := same_layers C B hC hB c h1
      exact ⟨_, h4, h6 P h2, h5.trans h3⟩
    · rintro ⟨c, h1, h2, h3⟩
      obtain ⟨φ, h4, h5, -, -, h6, h7⟩ := same_layers C B hC hB c h1
      exact ⟨_, h4, ⟨h6 P h2.1, h7 h2.2⟩, h5.trans h3⟩
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg sInf (Set.ext fun t => ⟨(key C B hBC hB.symm t).1, (key B C hC hB t).1⟩)
  · exact congrArg sInf (Set.ext fun t => ⟨(key C B hBC hB.symm t).2.1, (key B C hC hB t).2.1⟩)
  · exact congrArg sInf (Set.ext fun t => ⟨(key C B hBC hB.symm t).2.2, (key B C hC hB t).2.2⟩)

end SameGroup

/-! ### The model of the reference on expansion -/

section Restricted

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

omit [Fintype V] in
lemma relabel_outcomeBits {ok : QOp V → Prop} {R R' : Type} (f : R → R') :
    ∀ (T : GTree V ok R) (β : T.Traj), (relabel f T).outcomeBits (relabelTraj f T β) = T.outcomeBits β
  | GTree.stop _, _ => rfl
  | GTree.step _ next, ⟨o, _, β⟩ => congrArg (_ ++ ·) (relabel_outcomeBits f (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => relabel_outcomeBits f (next i) β

/-- A linear map on the reported bits does not leave the model: one outcome may enter several parities. -/
theorem recast_dbt {r r' : ℕ} (M : Matrix (Fin r') (Fin r) (ZMod 2)) (c : HwCircuit G pos (Fin r → ZMod 2)) (h : c.IsDBTCircuit) :
    (recast M.mulVec c).IsDBTCircuit := by
  obtain ⟨h1, h2, h3, h4, h5, N, A, h6⟩ := h
  refine ⟨(recast_ops M.mulVec c).1 _ h1, h2, h3, fun k t => ?_, (recast_ops M.mulVec c).1 _ h5, N, M * A, fun t => ?_⟩
  · obtain ⟨t', rfl⟩ := (relabelTraj M.mulVec c.tree).surjective t
    obtain ⟨X, hX⟩ := h4 k t'
    refine ⟨X, fun x y => (hX x y).symm ▸ ?_⟩
    change ∑ a : Anc pos → Fin 2, (relabel M.mulVec c.tree).op (relabelTraj M.mulVec c.tree t') x (fullCfg pos y a) *
      ∏ w, c.ancVec w (k w) (a w) = _
    rw [relabel_op]
  · obtain ⟨t', rfl⟩ := (relabelTraj M.mulVec c.tree).surjective t
    change ((relabel M.mulVec c.tree).outcomeBits (relabelTraj M.mulVec c.tree t')).length = N ∧
      (relabel M.mulVec c.tree).report (relabelTraj M.mulVec c.tree t') =
        (M * A).mulVec fun i => ((relabel M.mulVec c.tree).outcomeBits (relabelTraj M.mulVec c.tree t')).getD i 0
    rw [relabel_outcomeBits, relabel_report, (h6 t').2, Matrix.mulVec_mulVec]
    exact ⟨(h6 t').1, rfl⟩

/-- **The same depths in the model of the reference.**  Let `B` and `C` be independent generating sets of the same signed group.  An exact circuit of
the restricted model for one of them exists with depth `t` if and only if one exists for the other, with the same quantum operations. -/
theorem dbt_same_depths {B C : PauliList D} (hB : B.Commuting) (hC : C.Commuting) (hBI : B.Indep) (hCI : C.Indep) (h : SameGroup B C) (t : ℕ) :
    (∃ c : HwCircuit G pos (Fin B.r → ZMod 2), c.IsExact B ∧ c.IsDBTCircuit ∧ c.depth = t) ↔
      ∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.IsDBTCircuit ∧ c.depth = t := by
  have key : ∀ {B C : PauliList D}, C.Commuting → C.Indep → SameGroup B C →
      (∃ c : HwCircuit G pos (Fin C.r → ZMod 2), c.IsExact C ∧ c.IsDBTCircuit ∧ c.depth = t) →
        ∃ c : HwCircuit G pos (Fin B.r → ZMod 2), c.IsExact B ∧ c.IsDBTCircuit ∧ c.depth = t := by
    rintro B C hC hCI h ⟨c, h1, h2, h3⟩
    obtain ⟨M, d, -, h4, h5⟩ := exact_affine (G := G) (pos := pos) C hC hCI B (IntrinsicCost.space_eq h)
    have hd : d = 0 := list_change_linear C hC (proj_rank C hC hCI 0).2.2 B M d h4 fun i => by
      have h6 : stabGroup B = stabGroup C := h
      rw [← h6]
      exact check_mem_stabGroup B i
    have h7 : affine M d = M.mulVec := by
      funext s i
      rw [hd]
      change (0 : ZMod 2) + ∑ j, M i j * s j = _
      rw [zero_add]
      rfl
    have h8 := (h5 c).mpr h1
    rw [h7] at h8
    exact ⟨_, h8, recast_dbt M c h2, (recast_counts M.mulVec c).1.trans h3⟩
  exact ⟨key hB hBI (Eq.symm h), key hC hCI h⟩

/-- **The same minimum depth in the model of the reference.** -/
theorem dbt_same_depth {B C : PauliList D} (hB : B.Commuting) (hC : C.Commuting) (hBI : B.Indep) (hCI : C.Indep) (h : SameGroup B C) :
    leastDepth G pos B (fun c => HwCircuit.IsDBTCircuit c) = leastDepth G pos C fun c => HwCircuit.IsDBTCircuit c :=
  congrArg sInf (Set.ext fun t => dbt_same_depths hB hC hBI hCI h t)

end Restricted

/-! ### One operation for every pair of a check and one of its data qubits -/

section Pairs

variable {V : Type} [DecidableEq V] {ok : QOp V → Prop} {R : Type}

/-- Some layer on the trajectory contains a two-qubit operation on the pair `e` of sites. -/
def Meets [Fintype V] (e : Finset V) : (T : GTree V ok R) → T.Traj → Prop
  | GTree.stop _, _ => False
  | GTree.step L next, ⟨o, _, β⟩ => (∃ i, (L.prim i).IsTwoQubit ∧ (L.prim i).sites = e) ∨ Meets e (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => Meets e (next i) β

/-- The operations between the site `v` and the sites in `N` lie in different layers. -/
theorem card_le_layers_two [Fintype V] (v : V) : ∀ (T : GTree V ok R) (β : T.Traj) (N : Finset V),
    v ∉ N → (∀ w ∈ N, Meets {v, w} T β) → N.card ≤ T.layersWith QOp.IsTwoQubit β
  | GTree.stop _, _, N, _, h => by
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw => h w hw)]
    exact Nat.zero_le _
  | GTree.step L next, ⟨o, a, β⟩, N, hv, h => by
    classical
    have ih := card_le_layers_two v (next o) β (N.filter fun w => Meets {v, w} (next o) β)
      (fun h' => hv (Finset.mem_filter.mp h').1) fun w hw => (Finset.mem_filter.mp hw).2
    have h1 : (N.filter fun w => ¬ Meets {v, w} (next o) β).card ≤
        if ∃ i, (L.prim i).IsTwoQubit then 1 else 0 := by
      have hw : ∀ w ∈ N.filter fun w => ¬ Meets {v, w} (next o) β,
          ∃ i, (L.prim i).IsTwoQubit ∧ (L.prim i).sites = {v, w} := fun w hw => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hw
        exact (h w h2).resolve_right h3
      split_ifs with hex
      · rw [Finset.card_le_one]
        intro w h2 w' h2'
        obtain ⟨i, -, h3⟩ := hw w h2
        obtain ⟨i', -, h3'⟩ := hw w' h2'
        have hii : i = i' := by
          by_contra hne
          have h4 := L.disj i i' hne
          rw [h3, h3', Finset.disjoint_left] at h4
          exact h4 (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        subst hii
        have h5 : w ∈ ({v, w'} : Finset V) := by
          rw [← h3', h3]; simp
        rcases Finset.mem_insert.mp h5 with h6 | h6
        · exact absurd (h6 ▸ (Finset.mem_filter.mp h2).1) hv
        · exact Finset.mem_singleton.mp h6
      · refine (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w h2 => ?_)).le
        obtain ⟨i, h3, -⟩ := hw w h2
        exact hex ⟨i, h3⟩
    have h2 : (GTree.step L next).layersWith QOp.IsTwoQubit ⟨o, a, β⟩ =
        (if ∃ i, (L.prim i).IsTwoQubit then 1 else 0) + (next o).layersWith QOp.IsTwoQubit β := rfl
    rw [h2, ← Finset.card_filter_add_card_filter_not (s := N) fun w => Meets {v, w} (next o) β]
    omega
  | GTree.coin _ _ _ next, ⟨i, β⟩, N, hv, h => card_le_layers_two v (next i) β N hv h

end Pairs

section PairCircuits

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-- **The circuit applies a two-qubit operation on every edge of the graph `F`** on some trajectory with a nonzero operator. -/
def EveryPair (F : SimpleGraph V) (c : HwCircuit G pos R) : Prop :=
  ∃ β, c.K β ≠ 0 ∧ ∀ u v, F.Adj u v → Meets {u, v} c.tree β.2.1

/-- **The degree bound**, for arbitrary two-qubit operations. -/
theorem degree_le_pair_layers (F : SimpleGraph V) (c : HwCircuit G pos R) (h : EveryPair F c) (v : V) (N : Finset V)
    (hN : ∀ w ∈ N, F.Adj v w) : N.card ≤ c.T2 := by
  classical
  obtain ⟨β, h1, h2⟩ := h
  refine (card_le_layers_two v c.tree β.2.1 N (fun h3 => F.loopless.irrefl v (hN v h3)) fun w hw => h2 v w (hN w hw)).trans ?_
  exact branch_two_le_T2 c β h1

end PairCircuits

section Patch

variable {h w : ℕ}

/-- **One operation for every pair of a check and one of its data qubits needs four layers.**  A check in the interior of the patch acts
on four data qubits.  The bound holds for every graph of allowed operations and does not use that the circuit is exact. -/
theorem patch_every_pair (hh : 2 ≤ h) (hw : 2 ≤ w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) {D R : Type} [Fintype D]
    [DecidableEq D] {G : SimpleGraph ((Fin h × Fin w) ⊕ Fin (patch h w σ).r)} {pos : D ↪ (Fin h × Fin w) ⊕ Fin (patch h w σ).r}
    (c : HwCircuit G pos R) (hc : EveryPair (tanner (patch h w σ)) c) : 4 ≤ c.T2 := by
  classical
  have h0 : Kept h w 1 1 := Or.inl ⟨one_pos, hh, one_pos, hw⟩
  let a : Fin (Fintype.card (Cell h w)) := (patchCell h w).symm ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), h0⟩
  have ha : (patchCell h w a).1 = (⟨1, by omega⟩, ⟨1, by omega⟩) := congrArg Subtype.val ((patchCell h w).apply_symm_apply _)
  let f : Fin 2 × Fin 2 → (Fin h × Fin w) ⊕ Fin (patch h w σ).r := fun p =>
    Sum.inl (⟨p.1, by have := p.1.2; omega⟩, ⟨p.2, by have := p.2.2; omega⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    have h1 := Sum.inl_injective hpq
    rw [Prod.mk.injEq] at h1
    exact Prod.ext (Fin.ext (Fin.mk.inj h1.1)) (Fin.ext (Fin.mk.inj h1.2))
  have h2 := degree_le_pair_layers (tanner (patch h w σ)) c hc (Sum.inr a) (Finset.univ.image f) fun x hx => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    refine ((tanner (patch h w σ)).adj_comm _ _).mp ((patch_adj σ).mpr (patchRow_ne_zero.mpr ?_))
    rw [ha]
    have h3 := p.1.2
    have h4 := p.2.2
    constructor
    · change (p.1 : ℕ) = 1 ∨ (p.1 : ℕ) + 1 = 1
      omega
    · change (p.2 : ℕ) = 1 ∨ (p.2 : ℕ) + 1 = 1
      omega
  rwa [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2

/-! ### The perimeter of a set of data qubits -/

lemma patch_support (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) (a : Fin (Fintype.card (Cell h w))) (d : Fin h × Fin w) :
    d ∈ bsupp ((patch h w σ).bin a) ↔ patchRow h w a d ≠ 0 := by
  have h1 := CutTable.bsupp_css (kind := patchKind h w) (H := patchRow h w) σ a
  change d ∈ bsupp ((cssCode (patchKind h w) (patchRow h w) σ).bin a) ↔ _
  rw [h1]
  unfold CutTable.suppOf
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **On the surface-code patch, `χ_U` is at most twice the number of neighboring pairs of data qubits that `U` separates**, so it grows
at most in proportion to the perimeter of `U`.  The bound holds for every set `U`. -/
theorem chi_le_perimeter (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) (U : Finset (Fin h × Fin w)) :
    chi (patch h w σ).space (U : Set (Fin h × Fin w)) ≤ 2 * edgeBdryCard (gridGraph h w) U := by
  classical
  refine (chi_le_crossCount _ _).trans ?_
  -- a separated pair of neighbors in the support of every crossing check
  have h1 : ∀ j ∈ Finset.univ.filter (fun j => Crosses (U : Set (Fin h × Fin w)) ((patch h w σ).bin j)),
      ∃ e : (Fin h × Fin w) × (Fin h × Fin w), patchRow h w j e.1 ≠ 0 ∧ patchRow h w j e.2 ≠ 0 ∧ e.1 ∈ U ∧ e.2 ∉ U ∧
        (gridGraph h w).Adj e.1 e.2 := by
    intro j hj
    obtain ⟨⟨p, hp, hpU⟩, q, hq, hqU⟩ := (Finset.mem_filter.mp hj).2
    have hpU' : p ∈ U := Finset.mem_coe.mp hpU
    have hqU' : q ∉ U := fun h => hqU (Finset.mem_coe.mpr h)
    have hp1 := patchRow_ne_zero.mp ((patch_support σ j p).mp hp)
    have hq1 := patchRow_ne_zero.mp ((patch_support σ j q).mp hq)
    have hm1 : patchRow h w j (p.1, q.2) ≠ 0 := patchRow_ne_zero.mpr ⟨hp1.1, hq1.2⟩
    by_cases hm : (p.1, q.2) ∈ U
    · have h2 : (p.1 : ℕ) ≠ q.1 := fun h3 => hqU' (by rwa [Fin.ext h3] at hm)
      refine ⟨((p.1, q.2), q), hm1, (patch_support σ j q).mp hq, hm, hqU', gridGraph_adj_iff.mpr (Or.inl ⟨?_, rfl⟩)⟩
      have h3 := hp1.1
      have h4 := hq1.1
      change (p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1
      omega
    · have h2 : (p.2 : ℕ) ≠ q.2 := fun h3 => hm (by rw [← Fin.ext h3]; exact hpU')
      refine ⟨(p, (p.1, q.2)), (patch_support σ j p).mp hp, hm1, hpU', hm, gridGraph_adj_iff.mpr (Or.inr ⟨?_, rfl⟩)⟩
      have h3 := hp1.2
      have h4 := hq1.2
      change (p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2
      omega
  rcases (Finset.univ.filter fun j => Crosses (U : Set (Fin h × Fin w)) ((patch h w σ).bin j)).eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
  · have h2 : crossCount (patch h w σ) U = 0 := by
      unfold crossCount
      rw [Finset.card_eq_zero, ← h0]
    rw [h2]
    exact Nat.zero_le _
  have : Nonempty ((Fin h × Fin w) × (Fin h × Fin w)) := ⟨(h1 j0 hj0).choose⟩
  choose! f hf using h1
  unfold crossCount edgeBdryCard
  refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun j hj => ?_) 2 fun e he => ?_
  · obtain ⟨-, -, h4, h5, h6⟩ := hf j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h5, h6⟩
  -- two neighbors are corners of at most two common squares
  · obtain ⟨-, -, -, hadj⟩ := Finset.mem_filter.mp he
    let g : Fin (patch h w σ).r → ℕ × ℕ := fun j => (((patchCell h w j).1.1 : ℕ), ((patchCell h w j).1.2 : ℕ))
    have hg : Function.Injective g := by
      intro j j' h2
      have h3 := Prod.mk.inj h2
      exact (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext h3.1) (Fin.ext h3.2)))
    rcases gridGraph_adj_iff.mp hadj with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine (Finset.card_le_card_of_injOn (t := {(max (e.1.1 : ℕ) e.2.1, (e.1.2 : ℕ)), (max (e.1.1 : ℕ) e.2.1, (e.1.2 : ℕ) + 1)}) g
        (fun j hj => ?_) fun j _ j' _ h4 => hg h4).trans Finset.card_le_two
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      obtain ⟨h7, h8, -⟩ := hf j h5
      rw [h6] at h7 h8
      have h7' := patchRow_ne_zero.mp h7
      have h8' := patchRow_ne_zero.mp h8
      have h9 : ((patchCell h w j).1.1 : ℕ) = max (e.1.1 : ℕ) e.2.1 := by omega
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rcases h7'.2 with h10 | h10
      · exact Or.inl (Prod.ext h9 h10.symm)
      · exact Or.inr (Prod.ext h9 h10.symm)
    · refine (Finset.card_le_card_of_injOn (t := {((e.1.1 : ℕ), max (e.1.2 : ℕ) e.2.2), ((e.1.1 : ℕ) + 1, max (e.1.2 : ℕ) e.2.2)}) g
        (fun j hj => ?_) fun j _ j' _ h4 => hg h4).trans Finset.card_le_two
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      obtain ⟨h7, h8, -⟩ := hf j h5
      rw [h6] at h7 h8
      have h7' := patchRow_ne_zero.mp h7
      have h8' := patchRow_ne_zero.mp h8
      have h9 : ((patchCell h w j).1.2 : ℕ) = max (e.1.2 : ℕ) e.2.2 := by omega
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rcases h7'.1 with h10 | h10
      · exact Or.inl (Prod.ext h10.symm h9)
      · exact Or.inr (Prod.ext h10.symm h9)

end Patch

/-! ### Classical correlations of a set that is not correctable -/

section Classical

open Generators
open scoped Kronecker

lemma ketbra_eq {E : Type} [Fintype E] [DecidableEq E] (z x y : E → Fin 2) : ketbra z x y = if x = z ∧ y = z then 1 else 0 := by
  unfold ketbra
  rw [Matrix.diagonal_apply]
  by_cases h1 : x = z
  · by_cases h2 : y = z
    · rw [if_pos (h1.trans h2.symm), if_pos h1, if_pos ⟨h1, h2⟩]
    · rw [if_neg fun h3 : x = y => h2 (h3.symm.trans h1), if_neg fun h3 => h2 h3.2]
  · rw [if_neg h1, ite_self, if_neg fun h3 => h1 h3.1]

lemma ketbra_density {E : Type} [Fintype E] [DecidableEq E] (z : E → Fin 2) : IsDensity (ketbra z) := by
  have h1 : ketbra z = Sep.ket (Pi.single z 1) := by
    ext x y
    rw [ketbra_eq, Sep.ket_apply, Pi.single_apply, Pi.single_apply]
    by_cases h2 : x = z <;> by_cases h3 : y = z <;> simp [h2, h3]
  rw [h1]
  exact Sep.density_single z

lemma glue_iff {E : Type} [Fintype E] [DecidableEq E] (U : Finset E) (z : E → Fin 2) (a : ↥U → Fin 2) (c : {q : E // q ∉ U} → Fin 2) :
    glueCfg U a c = z ↔ a = (fun q => z q.1) ∧ c = fun q => z q.1 := by
  constructor
  · rintro rfl
    refine ⟨funext fun q => ?_, funext fun q => ?_⟩
    · unfold glueCfg
      rw [dif_pos q.2]
    · unfold glueCfg
      rw [dif_neg q.2]
  · rintro ⟨rfl, rfl⟩
    funext q
    unfold glueCfg
    split <;> rfl

/-- A bit string is a product state for every bipartition. -/
lemma sides_ketbra {E : Type} [Fintype E] [DecidableEq E] (U : Finset E) (z : E → Fin 2) :
    Earlier.sides U (ketbra z) = ketbra (fun q : ↥U => z q.1) ⊗ₖ ketbra fun q : {q : E // q ∉ U} => z q.1 := by
  ext p q
  rw [Matrix.kronecker_apply, ketbra_eq, ketbra_eq]
  unfold Earlier.sides
  rw [ketbra_eq]
  simp only [glue_iff]
  by_cases h1 : p.1 = fun q => z q.1 <;> by_cases h2 : p.2 = fun q => z q.1 <;> by_cases h3 : q.1 = fun q => z q.1 <;>
    by_cases h4 : q.2 = fun q => z q.1 <;> simp [h1, h2, h3, h4]

lemma ptrace_ketbra {E : Type} [Fintype E] [DecidableEq E] (U : Finset E) (z : E → Fin 2) :
    ptrace U (ketbra z) = ketbra fun q : ↥U => z q.1 := by
  ext a b
  unfold ptrace
  rw [ketbra_eq, Finset.sum_eq_single fun q : {q : E // q ∉ U} => z q.1]
  · rw [ketbra_eq]
    simp only [glue_iff, and_true]
  · intro c _ hc
    rw [ketbra_eq, if_neg]
    exact fun h => hc ((glue_iff U z a c).mp h.1).2
  · exact fun h => absurd (Finset.mem_univ _) h

lemma ketbra_entropy {E : Type} [Fintype E] [DecidableEq E] (z : E → Fin 2) : vnEntropy (ketbra z) = 0 := by
  have h1 := IntrinsicCost.Upstream.Lemma33.l33_entropy (ketbra z) (ketbra_star z) 1 one_pos ?_ (Generators.ketbra_trace z)
  · rw [h1, Real.log_one, neg_zero, zero_div]
  · unfold ketbra
    rw [Matrix.diagonal_mul_diagonal, Complex.ofReal_one, one_smul]
    congr 1
    funext x
    split <;> simp

/-- The projector on the code space of the five-qubit example. -/
lemma given_proj (t : ℕ) : (zChecks (givenH t)).proj 0 = ketbra 0 + ketbra 1 := by
  have h1 := proj_sum (givenH t) 0
  rw [← Equiv.sum_comp (fibre (0 : Fin t → ZMod 2)) fun z => ketbra z.1, Fin.sum_univ_two] at h1
  refine h1.trans ?_
  have h2 := conf_trivial (t := t)
  exact congrArg₂ (· + ·) (congrArg ketbra h2.1) (congrArg ketbra h2.2)

/-- The maximally mixed code state of the example is the mixture of the bit strings `0…0` and `1…1`. -/
lemma given_omega (t : ℕ) : (zChecks (givenH t)).omega = (1 / 2 : ℂ) • ketbra 0 + (1 / 2 : ℂ) • ketbra 1 := by
  unfold PauliList.omega
  rw [(space_dim t 0).1, pow_one, given_proj, smul_add, one_div]

/-- **For a set that is not correctable, the mutual information can consist of classical correlations** and need not be twice the
entanglement entropy of a pure code state.  In the example of the introduction, let `U` be the data qubits on the left.  The mutual
information of the maximally mixed code state is `χ_U = 1`, but this state is a mixture of two product states, the bit strings `0…0` and
`1…1`.  The pure code state `|0…0⟩` has no entanglement across the bipartition, and the erasure of `U` is not correctable. -/
theorem classical_correlations {t : ℕ} (ht : 0 < t) :
    vnEntropy (ptrace (left t) (zChecks (givenH t)).omega) + vnEntropy (ptrace (left t)ᶜ (zChecks (givenH t)).omega) -
        vnEntropy (zChecks (givenH t)).omega = 1 ∧
      Sep.IsSeparable (Earlier.sides (left t) (zChecks (givenH t)).omega) ∧
      (∃ ψ : (Fin (t + 1) → Fin 2) → ℂ, ∑ x, ‖ψ x‖ ^ 2 = 1 ∧ (zChecks (givenH t)).proj 0 *ᵥ ψ = ψ ∧
        vnEntropy (ptrace (left t) (Matrix.vecMulVec ψ (star ψ))) = 0) ∧
      ¬ (zChecks (givenH t)).Correctable (left t) := by
  have h1 := mutual_information (zChecks (givenH t)) (zChecks_commuting _) (given_indep t) (left t)
  rw [given_chi ht] at h1
  let ψ : (Fin (t + 1) → Fin 2) → ℂ := Pi.single 0 1
  have h2 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [ψ]
    · intro x _ hx
      simp [ψ, hx]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h01 : (0 : Fin (t + 1) → Fin 2) ≠ 1 := fun h => zero_ne_one (congrFun h 0)
  have h3 : (zChecks (givenH t)).proj 0 *ᵥ ψ = ψ := by
    funext x
    rw [given_proj]
    change ((ketbra 0 + ketbra 1) *ᵥ (Pi.single 0 1 : (Fin (t + 1) → Fin 2) → ℂ)) x = _
    rw [Matrix.mulVec_single_one]
    change (ketbra 0 + ketbra 1 : Matrix _ _ ℂ) x 0 = (Pi.single 0 1 : (Fin (t + 1) → Fin 2) → ℂ) x
    rw [Matrix.add_apply, ketbra_eq, ketbra_eq, if_neg fun h : x = 1 ∧ (0 : Fin (t + 1) → Fin 2) = 1 => h01 h.2, add_zero, Pi.single_apply]
    simp
  have h4 : Matrix.vecMulVec ψ (star ψ) = ketbra 0 := by
    ext x y
    rw [ketbra_eq]
    change (Pi.single 0 1 : (Fin (t + 1) → Fin 2) → ℂ) x * star ((Pi.single 0 1 : (Fin (t + 1) → Fin 2) → ℂ) y) = _
    rw [Pi.single_apply, Pi.single_apply]
    by_cases h5 : x = 0 <;> by_cases h6 : y = 0 <;> simp [h5, h6]
  have h5 : vnEntropy (ptrace (left t) (Matrix.vecMulVec ψ (star ψ))) = 0 := by
    rw [h4, ptrace_ketbra]
    exact ketbra_entropy _
  refine ⟨by rw [h1.1]; norm_num, ?_, ⟨ψ, h2, h3, h5⟩, fun hcor => ?_⟩
  · refine ⟨Fin 2, inferInstance, fun _ => 1 / 2, fun b => ketbra fun _ => b, fun b => ketbra fun _ => b, fun _ => by norm_num, ?_,
      fun b => ketbra_density _, fun b => ketbra_density _, ?_⟩
    · rw [Fin.sum_univ_two]
      norm_num
    · rw [Fin.sum_univ_two, given_omega]
      have h6 : Earlier.sides (left t) ((1 / 2 : ℂ) • ketbra 0 + (1 / 2 : ℂ) • ketbra 1) =
          (1 / 2 : ℂ) • Earlier.sides (left t) (ketbra 0) + (1 / 2 : ℂ) • Earlier.sides (left t) (ketbra 1) := rfl
      rw [h6, sides_ketbra, sides_ketbra]
      push_cast
      rfl
  · have h7 := (h1.2.2.2 hcor).2.2 ψ h2 h3
    rw [h5] at h7
    norm_num at h7

end Classical

end C3
