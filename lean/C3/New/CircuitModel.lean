import C3.New.ReferenceSystem
import C3.New.TerminalLayer
import C3.AdaptiveCut
import IntrinsicCost.Upstream.Corollary39
import IntrinsicCost.Main.CountedPreparation

/-!
# The device and the circuit model

The definitions of the hardware graph and of the circuits are fixed inputs.  This file proves that they say
what Definitions 1 and 2 of the paper say.

*Device.*  `mem_boundary_iff`, `card_boundary` (each boundary edge is counted once; the count is a number of
edges and not of vertices, see `star_boundary`), `boundary_empty_iff` (the boundary is empty exactly for a
union of connected components, in particular for the empty and the full region), `card_sites` (the ancilla
sites are the complement of the fixed data sites), `layer_boundary` (one layer has at most `b_L` operations on
boundary edges).

*Circuit.*  `Obs` is the record of the observed outcomes and of the random choices.  `process` is the physical
process: the data next to a product of single-qubit states, the layers one after the other with the sum over
all Kraus indices that no outcome records, and at the end the partial trace over the ancilla qubits.
`branch_sum_eq` shows that the sum over the branches with a given record is this process.  The report and the
numbers of layers depend only on the record (`report_obs`, `layersWith_obs`).  `occurs_iff` says that a record has
nonzero probability on some input state exactly when it contains a branch with a nonzero operator, and
`depth_eq_outcomes` that the depth is the maximum of the number of layers over these records.
`exact_iff_states` compares exactness for all matrices, for all states, and for all states of the data with a
reference system.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### The device -/

section Device

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

lemma mem_boundary_iff (G : SimpleGraph V) (L : Finset V) (e : Sym2 V) :
    e ∈ edgeBoundary G L ↔ ∃ u v, G.Adj u v ∧ u ∈ L ∧ v ∉ L ∧ e = s(u, v) := by
  classical
  unfold edgeBoundary
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨h, u, v, rfl, hu, hv⟩
    exact ⟨u, v, h, hu, hv, rfl⟩
  · rintro ⟨u, v, h, hu, hv, rfl⟩
    exact ⟨h, u, v, rfl, hu, hv⟩

/-- **The size of the boundary is a number of edges**: every edge with one end in the region is counted once. -/
theorem card_boundary (G : SimpleGraph V) (L : Finset V) : (edgeBoundary G L).card = edgeBdryCard G L := by
  classical
  unfold edgeBdryCard
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    obtain ⟨-, hu, hv, huv⟩ := Finset.mem_filter.mp h
    exact (mem_boundary_iff G L _).mpr ⟨u, v, huv, hu, hv, rfl⟩
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' heq
    obtain ⟨-, hu, hv, -⟩ := Finset.mem_filter.mp h
    obtain ⟨-, hu', hv', -⟩ := Finset.mem_filter.mp h'
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · change u = v' at h1
      exact absurd (h1 ▸ hu) hv'
  · intro e he
    obtain ⟨u, v, huv, hu, hv, rfl⟩ := (mem_boundary_iff G L e).mp he
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, huv⟩, rfl⟩

/-- A region and its complement have the same boundary. -/
theorem boundary_compl (G : SimpleGraph V) (L : Finset V) : edgeBoundary G Lᶜ = edgeBoundary G L := by
  ext e
  rw [mem_boundary_iff, mem_boundary_iff]
  constructor
  · rintro ⟨u, v, h, hu, hv, rfl⟩
    rw [Finset.mem_compl] at hu hv
    exact ⟨v, u, h.symm, not_not.mp hv, hu, Sym2.eq_swap⟩
  · rintro ⟨u, v, h, hu, hv, rfl⟩
    exact ⟨v, u, h.symm, Finset.mem_compl.mpr hv, fun h2 => Finset.mem_compl.mp h2 hu, Sym2.eq_swap⟩

/-- **Regions without boundary** are the unions of connected components of the graph. -/
theorem boundary_empty_iff (G : SimpleGraph V) (L : Finset V) :
    edgeBoundary G L = ∅ ↔ ∀ u v, G.Reachable u v → (u ∈ L ↔ v ∈ L) := by
  constructor
  · intro h
    have h1 : ∀ u v, G.Adj u v → u ∈ L → v ∈ L := by
      intro u v huv hu
      by_contra hv
      have h2 := (mem_boundary_iff G L s(u, v)).mpr ⟨u, v, huv, hu, hv, rfl⟩
      rw [h] at h2
      exact absurd h2 (Finset.notMem_empty _)
    rintro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons huv _ ih => exact ⟨fun hu => ih.mp (h1 _ _ huv hu), fun hw => h1 _ _ huv.symm (ih.mpr hw)⟩
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨u, v, huv, hu, hv, -⟩ := (mem_boundary_iff G L e).mp he
    exact hv ((h u v huv.reachable).mp hu)

theorem boundary_empty (G : SimpleGraph V) : edgeBoundary G (∅ : Finset V) = ∅ :=
  (boundary_empty_iff G ∅).mpr fun _ _ _ => by simp

theorem boundary_univ (G : SimpleGraph V) : edgeBoundary G (Finset.univ : Finset V) = ∅ :=
  (boundary_empty_iff G Finset.univ).mpr fun _ _ _ => by simp

/-- The star with three leaves: a region with one vertex can have three boundary edges. -/
theorem star_boundary : (edgeBoundary (SimpleGraph.fromRel fun u _ : Fin 4 => u = 0) {0}).card = 3 := by
  classical
  rw [card_boundary]
  unfold edgeBdryCard
  refine (congrArg Finset.card (Finset.ext fun e => ?_ :
    _ = ({(0, 1), (0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)))).trans (by decide)
  obtain ⟨a, b⟩ := e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, SimpleGraph.fromRel_adj,
    Finset.mem_insert, Prod.mk.injEq]
  revert a b
  decide

omit [Fintype V] [DecidableEq D] in
/-- The data qubits of a region are those whose fixed site is in the region. -/
theorem mem_data_iff (pos : D ↪ V) (L : Finset V) (q : D) : q ∈ dataIn pos L ↔ pos q ∈ L := by
  classical
  unfold dataIn
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

omit [DecidableEq D] in
/-- The ancilla sites are the sites without a data qubit, so `N = n + #ancilla`. -/
theorem card_sites (pos : D ↪ V) : Fintype.card V = Fintype.card D + Nat.card (Anc pos) := by
  classical
  have h1 : Nat.card (Anc pos) = (Finset.univ.filter fun w : V => ∀ q, pos q ≠ w).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : (Finset.univ.filter fun w : V => ¬ ∀ q, pos q ≠ w) = Finset.univ.map pos := by
    ext w
    simp
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun w => ∀ q, pos q ≠ w)
  rw [h2, Finset.card_map, ← h1, Finset.card_univ, Finset.card_univ] at h3
  omega

open Classical in
/-- **One layer has at most `b_L` operations on boundary edges**, because its operations act on disjoint sets
of sites. -/
theorem layer_boundary (G : SimpleGraph V) (L : Finset V) (Lr : GLayer V (HwLocal G)) :
    (Finset.univ.filter fun i => (Lr.prim i).Crosses L).card ≤ (edgeBoundary G L).card :=
  CheckP10.t35_layer_cross_le G L Lr

end Device

/-! ### The record of a run -/

section Record

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

instance instFintypeObs : (t : GTree X ok R) → Fintype (Obs t)
  | GTree.stop _ => inferInstanceAs (Fintype Unit)
  | GTree.step L next => by
      letI := fun o => instFintypeObs (next o)
      exact inferInstanceAs (Fintype (Σ o : L.Out, Obs (next o)))
  | GTree.coin n _ _ next => by
      letI := fun i => instFintypeObs (next i)
      exact inferInstanceAs (Fintype (Σ i : Fin n, Obs (next i)))

/-- The report determined by the record. -/
def obsReport : (t : GTree X ok R) → Obs t → R
  | GTree.stop r, _ => r
  | GTree.step _ next, ⟨o, r⟩ => obsReport (next o) r
  | GTree.coin _ _ _ next, ⟨i, r⟩ => obsReport (next i) r

/-- The number of layers with an operation of the kind `P`, from the record. -/
noncomputable def obsLayersWith (P : QOp X → Prop) : (t : GTree X ok R) → Obs t → ℕ
  | GTree.stop _, _ => 0
  | GTree.step L next, ⟨o, r⟩ => by
      classical
      exact (if ∃ i, P (L.prim i) then 1 else 0) + obsLayersWith P (next o) r
  | GTree.coin _ _ _ next, ⟨i, r⟩ => obsLayersWith P (next i) r

omit [Fintype X] in
/-- **The returned label is determined by the observed outcomes and the random choices.** -/
theorem report_obs : ∀ (t : GTree X ok R) (β : t.Traj), t.report β = obsReport t (obs t β)
  | GTree.stop _, _ => rfl
  | GTree.step _ next, ⟨o, _, β⟩ => report_obs (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => report_obs (next i) β

omit [Fintype X] in
/-- **All branches with the same record have the same layers.** -/
theorem layersWith_obs (P : QOp X → Prop) :
    ∀ (t : GTree X ok R) (β : t.Traj), t.layersWith P β = obsLayersWith P t (obs t β)
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, _, β⟩ => by
      classical
      exact congrArg ((if ∃ i, P (L.prim i) then 1 else 0) + ·) (layersWith_obs P (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => layersWith_obs P (next i) β

/-- The physical process on all sites for a given record.  A layer applies its Kraus operators for the
observed outcomes, summed over the indices that no outcome records, and a random choice multiplies with its
probability. -/
noncomputable def process : (t : GTree X ok R) → Obs t → Matrix (X → Fin 2) (X → Fin 2) ℂ →
    Matrix (X → Fin 2) (X → Fin 2) ℂ
  | GTree.stop _, _, ρ => ρ
  | GTree.step L next, ⟨o, r⟩, ρ => process (next o) r (∑ a, L.op o a * ρ * (L.op o a)ᴴ)
  | GTree.coin _ p _ next, ⟨i, r⟩, ρ => process (next i) r ((p i : ℂ) • ρ)

open Classical in
/-- The process is the sum over the branches with the given record. -/
theorem process_eq : ∀ (t : GTree X ok R) (r : Obs t) (ρ : Matrix (X → Fin 2) (X → Fin 2) ℂ),
    process t r ρ = ∑ β, if obs t β = r then t.op β * ρ * (t.op β)ᴴ else 0
  | GTree.stop rep, r, ρ => by
      have h : ∀ β : (GTree.stop rep : GTree X ok R).Traj, (if obs (GTree.stop rep : GTree X ok R) β = r then
          (GTree.stop rep : GTree X ok R).op β * ρ * ((GTree.stop rep : GTree X ok R).op β)ᴴ else 0) = ρ := by
        intro β
        refine (if_pos (Subsingleton.elim (α := Unit) _ _)).trans ?_
        change (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ) * ρ * (1 : Matrix (X → Fin 2) (X → Fin 2) ℂ)ᴴ = ρ
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      symm
      refine (Finset.sum_congr rfl fun β _ => h β).trans ?_
      exact (Finset.sum_const _).trans (one_smul ℕ ρ)
  | GTree.step L next, ⟨o, r⟩, ρ => by
      change process (next o) r _ = ∑ β : Σ o : L.Out, L.KIdx × (next o).Traj, _
      rw [process_eq (next o) r, Fintype.sum_sigma, Finset.sum_eq_single o]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases h : obs (next o) β = r
        · rw [if_pos h, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [if_pos (show obs (GTree.step L next) ⟨o, a, β⟩ = ⟨o, r⟩ by rw [← h]; rfl)]
          change _ = ((next o).op β * L.op o a) * ρ * ((next o).op β * L.op o a)ᴴ
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        · rw [if_neg h]
          symm
          refine Finset.sum_eq_zero fun a _ => if_neg fun h2 => h ?_
          have h3 : (⟨o, obs (next o) β⟩ : Σ o : L.Out, Obs (next o)) = ⟨o, r⟩ := h2
          exact eq_of_heq (Sigma.mk.inj h3).2
      · intro o' _ hne
        refine Finset.sum_eq_zero fun x _ => if_neg fun h2 => hne ?_
        have h3 : (⟨o', obs (next o') x.2⟩ : Σ o : L.Out, Obs (next o)) = ⟨o, r⟩ := h2
        exact (Sigma.mk.inj h3).1
      · intro h
        exact absurd (Finset.mem_univ _) h
  | GTree.coin n p hp next, ⟨i, r⟩, ρ => by
      change process (next i) r _ = ∑ β : Σ i : Fin n, (next i).Traj, _
      rw [process_eq (next i) r, Fintype.sum_sigma, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun β _ => ?_
        by_cases h : obs (next i) β = r
        · rw [if_pos h, if_pos (show obs (GTree.coin n p hp next) ⟨i, β⟩ = ⟨i, r⟩ by rw [← h]; rfl)]
          change _ = (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β) * ρ *
            (((Real.sqrt (p i) : ℝ) : ℂ) • (next i).op β)ᴴ
          simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp.1 i)]
        · rw [if_neg h]
          symm
          refine if_neg fun h2 => h ?_
          have h3 : (⟨i, obs (next i) β⟩ : Σ i : Fin n, Obs (next i)) = ⟨i, r⟩ := h2
          exact eq_of_heq (Sigma.mk.inj h3).2
      · intro i' _ hne
        refine Finset.sum_eq_zero fun x _ => if_neg fun h2 => hne ?_
        have h3 : (⟨i', obs (next i') x⟩ : Σ i : Fin n, Obs (next i)) = ⟨i, r⟩ := h2
        exact (Sigma.mk.inj h3).1
      · intro h
        exact absurd (Finset.mem_univ _) h

end Record

/-! ### The circuit on the data qubits -/

section Circuit

open IntrinsicCost.Upstream.Corollary39

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {R : Type}

/-- The initial state of one ancilla qubit, possibly mixed. -/
def ancState (c : HwCircuit G pos R) (w : Anc pos) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, Matrix.vecMulVec (c.ancVec w k) (star (c.ancVec w k))

/-- The state of all sites before the first layer: the state of the data qubits next to the product of the
states of the ancilla qubits. -/
def initialState (c : HwCircuit G pos R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun x y => ρ (fun q => x (pos q)) (fun q => y (pos q)) * ∏ w : Anc pos, ancState c w (x w) (y w)

/-- The state of the data qubits at their sites: the partial trace over all ancilla sites. -/
noncomputable def dataState (pos : D ↪ V) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ b : Anc pos → Fin 2, M (fullCfg pos x b) (fullCfg pos y b)

omit [Fintype V] [DecidableEq D] in
lemma cfg_data (pos : D ↪ V) (x : D → Fin 2) (a : Anc pos → Fin 2) (q : D) : fullCfg pos x a (pos q) = x q := by
  classical
  have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
  unfold fullCfg
  rw [dif_pos h, pos.injective h.choose_spec]

omit [Fintype V] [DecidableEq D] in
lemma cfg_anc (pos : D ↪ V) (x : D → Fin 2) (a : Anc pos → Fin 2) (w : Anc pos) :
    fullCfg pos x a w = a w := by
  classical
  unfold fullCfg
  rw [dif_neg (fun h => w.2 h.choose h.choose_spec)]

omit [Fintype V] [DecidableEq D] in
lemma cfg_eta (pos : D ↪ V) (v : V → Fin 2) :
    fullCfg pos (fun q => v (pos q)) (fun w => v w) = v := by
  funext w
  by_cases h : ∃ q, pos q = w
  · obtain ⟨q, rfl⟩ := h
    exact cfg_data pos _ _ q
  · exact cfg_anc pos _ _ ⟨w, fun q hq => h ⟨q, hq⟩⟩

omit [DecidableEq D] in
/-- The ancilla preparation as a matrix. -/
lemma prep_apply (c : HwCircuit G pos R) (k : (w : Anc pos) → Fin (c.ancK w)) (v : V → Fin 2)
    (y : D → Fin 2) :
    c39_J c k v y = if (fun q => v (pos q)) = y then ∏ w : Anc pos, c.ancVec w (k w) (v w) else 0 := by
  unfold c39_J
  by_cases h : (fun q => v (pos q)) = y
  · rw [if_pos h, Finset.sum_eq_single (fun w : Anc pos => v w)]
    · rw [if_pos (by rw [← h]; exact (cfg_eta pos v).symm)]
    · intro a _ hne
      refine if_neg fun h2 => hne ?_
      funext w
      rw [h2, cfg_anc]
    · intro h2
      exact absurd (Finset.mem_univ _) h2
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a _ => if_neg fun h2 => h ?_
    funext q
    rw [h2, cfg_data]

/-- The sum over the decompositions of the ancilla states gives the initial state. -/
lemma sum_prep (c : HwCircuit G pos R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ k, c39_J c k * ρ * (c39_J c k)ᴴ = initialState c ρ := by
  ext x y
  rw [Matrix.sum_apply]
  have h1 : ∀ k, (c39_J c k * ρ * (c39_J c k)ᴴ) x y = ρ (fun q => x (pos q)) (fun q => y (pos q)) *
      ∏ w : Anc pos, (c.ancVec w (k w) (x w) * star (c.ancVec w (k w) (y w))) := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (fun q => y (pos q))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (fun q => x (pos q))]
      · rw [Matrix.conjTranspose_apply, prep_apply, prep_apply, if_pos rfl, if_pos rfl, Finset.prod_mul_distrib,
          star_prod]
        ring
      · intro z _ hz
        rw [prep_apply, if_neg (Ne.symm hz), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      rw [Matrix.conjTranspose_apply, prep_apply, if_neg (Ne.symm hz), star_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  rw [← Finset.mul_sum]
  unfold initialState
  congr 1
  have h2 : ∀ w : Anc pos, ancState c w (x w) (y w) =
      ∑ k, c.ancVec w k (x w) * star (c.ancVec w k (y w)) := by
    intro w
    unfold ancState
    rw [Matrix.sum_apply]
    rfl
  simp only [h2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq D] in
/-- The sum over the final basis states of the ancilla qubits is the partial trace. -/
lemma sum_bras (pos : D ↪ V) (M : Matrix (V → Fin 2) (V → Fin 2) ℂ) :
    ∑ b, c39_P pos b * M * (c39_P pos b)ᴴ = dataState pos M := by
  ext x y
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos y b)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos x b)]
    · rw [Matrix.conjTranspose_apply]
      unfold c39_P
      rw [if_pos rfl, if_pos rfl, star_one, one_mul, mul_one]
    · intro z _ hz
      unfold c39_P
      rw [if_neg hz, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    rw [Matrix.conjTranspose_apply]
    unfold c39_P
    rw [if_neg hz, star_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

open Classical in
/-- **The sum over the branches with a given record is the physical process**: the data qubits next to a
product of ancilla states, the operations of the layers with the hidden Kraus indices summed, and the partial
trace over the ancilla qubits.  The data qubits are read out at the sites where they started. -/
theorem branch_sum_eq (c : HwCircuit G pos R) (r : Obs c.tree) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ β, (if obs c.tree β.2.1 = r then c.K β * ρ * (c.K β)ᴴ else 0) =
      dataState pos (process c.tree r (initialState c ρ)) := by
  rw [process_eq, ← sum_prep, ← sum_bras]
  have h1 : ∀ β : c.FTraj, (if obs c.tree β.2.1 = r then c.K β * ρ * (c.K β)ᴴ else 0) =
      if obs c.tree β.2.1 = r then c39_P pos β.2.2 * (c.tree.op β.2.1 * (c39_J c β.1 * ρ * (c39_J c β.1)ᴴ) *
        (c.tree.op β.2.1)ᴴ) * (c39_P pos β.2.2)ᴴ else 0 := by
    intro β
    refine if_congr Iff.rfl ?_ rfl
    rw [c39_K_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h2 : ∀ b : Anc pos → Fin 2, c39_P pos b * (∑ β, if obs c.tree β = r then
      c.tree.op β * (∑ k, c39_J c k * ρ * (c39_J c k)ᴴ) * (c.tree.op β)ᴴ else 0) * (c39_P pos b)ᴴ =
      ∑ β, ∑ k, if obs c.tree β = r then c39_P pos b * (c.tree.op β * (c39_J c k * ρ * (c39_J c k)ᴴ) *
        (c.tree.op β)ᴴ) * (c39_P pos b)ᴴ else 0 := by
    intro b
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases h : obs c.tree β = r
    · simp only [if_pos h]
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    · simp only [if_neg h]
      rw [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero]
  simp only [h2]
  calc _ = ∑ β, ∑ k, ∑ b, _ := Finset.sum_comm
    _ = ∑ β, ∑ b, ∑ k, _ := Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The probability of a record on the input state `ρ` of the data qubits. -/
noncomputable def recordProb (c : HwCircuit G pos R) (r : Obs c.tree) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) : ℂ :=
  (dataState pos (process c.tree r (initialState c ρ))).trace

/-- The probabilities of all records add up to one on every state. -/
theorem recordProb_sum (c : HwCircuit G pos R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    ∑ r, recordProb c r ρ = ρ.trace := by
  classical
  unfold recordProb
  simp only [← branch_sum_eq]
  rw [← Matrix.trace_sum, Finset.sum_comm]
  have h1 : ∀ β : c.FTraj, ∑ r, (if obs c.tree β.2.1 = r then c.K β * ρ * (c.K β)ᴴ else 0) =
      c.K β * ρ * (c.K β)ᴴ := fun β => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp only [h1]
  rw [Matrix.trace_sum]
  have h2 : ∀ β : c.FTraj, (c.K β * ρ * (c.K β)ᴴ).trace = ((c.K β)ᴴ * c.K β * ρ).trace := by
    intro β
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [h2]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, c39_KK, Matrix.one_mul]

/-- The maximally mixed state of the data qubits. -/
noncomputable def mixed (D : Type) [Fintype D] [DecidableEq D] : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ((2 : ℂ) ^ Fintype.card D)⁻¹ • 1

open ComplexOrder in
lemma mixed_density : IsDensity (mixed D) := by
  constructor
  · have h : (0 : ℂ) ≤ ((2 : ℂ) ^ Fintype.card D)⁻¹ := by
      have : ((2 : ℂ) ^ Fintype.card D)⁻¹ = (((2 : ℝ) ^ Fintype.card D)⁻¹ : ℝ) := by push_cast; ring
      rw [this]
      exact Complex.zero_le_real.mpr (by positivity)
    exact Matrix.PosSemidef.one.smul h
  · unfold mixed
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by positivity)

/-- **A record occurs with nonzero probability on some input state exactly when it contains a branch with a
nonzero operator.** -/
theorem occurs_iff (c : HwCircuit G pos R) (r : Obs c.tree) :
    (∃ ρ, IsDensity ρ ∧ recordProb c r ρ ≠ 0) ↔ ∃ β : c.FTraj, obs c.tree β.2.1 = r ∧ c.K β ≠ 0 := by
  classical
  constructor
  · rintro ⟨ρ, -, h⟩
    by_contra hno
    push Not at hno
    refine h ?_
    unfold recordProb
    rw [← branch_sum_eq, Finset.sum_eq_zero, Matrix.trace_zero]
    intro β _
    by_cases h1 : obs c.tree β.2.1 = r
    · rw [if_pos h1, hno β h1, Matrix.zero_mul, Matrix.zero_mul]
    · rw [if_neg h1]
  · rintro ⟨β, hr, hβ⟩
    refine ⟨mixed D, mixed_density, ?_⟩
    unfold recordProb
    rw [← branch_sum_eq, Matrix.trace_sum]
    have h1 : ∀ γ : c.FTraj, (if obs c.tree γ.2.1 = r then c.K γ * mixed D * (c.K γ)ᴴ else 0).trace =
        ((((2 : ℝ) ^ Fintype.card D)⁻¹ * (if obs c.tree γ.2.1 = r then
          ∑ x, ∑ y, Complex.normSq (c.K γ x y) else 0) : ℝ) : ℂ) := by
      intro γ
      by_cases h2 : obs c.tree γ.2.1 = r
      · rw [if_pos h2, if_pos h2]
        unfold mixed
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
      · rw [if_neg h2, if_neg h2, Matrix.trace_zero, mul_zero, Complex.ofReal_zero]
    simp only [h1]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum]
    have h3 : 0 < ∑ γ : c.FTraj, (if obs c.tree γ.2.1 = r then
        ∑ x, ∑ y, Complex.normSq (c.K γ x y) else 0) := by
      have hnn : ∀ γ : c.FTraj, 0 ≤ ∑ x, ∑ y, Complex.normSq (c.K γ x y) := fun γ =>
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
      refine Finset.sum_pos' (fun γ _ => ?_) ⟨β, Finset.mem_univ _, ?_⟩
      · split_ifs
        · exact hnn γ
        · exact le_refl 0
      · rw [if_pos hr]
        obtain ⟨x, y, hxy⟩ : ∃ x y, c.K β x y ≠ 0 := by
          by_contra hno
          push Not at hno
          exact hβ (Matrix.ext hno)
        refine Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _)
          ⟨x, Finset.mem_univ _, ?_⟩
        exact Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _)
          ⟨y, Finset.mem_univ _, Complex.normSq_pos.mpr hxy⟩
    exact_mod_cast (mul_pos (by positivity) h3).ne'

open Classical in
/-- **The depth is the largest number of layers over all observed outcomes that occur with nonzero
probability on some input.** -/
theorem depth_eq_outcomes (c : HwCircuit G pos R) :
    c.depth = (Finset.univ.filter fun r => ∃ ρ, IsDensity ρ ∧ recordProb c r ρ ≠ 0).sup (obsLayers c.tree) := by
  unfold HwCircuit.depth
  apply le_antisymm
  · refine Finset.sup_le fun β hβ => ?_
    have h1 : c.K β ≠ 0 := by simpa using hβ
    rw [← obsLayers_obs]
    exact Finset.le_sup (f := obsLayers c.tree)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (occurs_iff c _).mpr ⟨β, rfl, h1⟩⟩)
  · refine Finset.sup_le fun r hr => ?_
    obtain ⟨β, rfl, hβ⟩ := (occurs_iff c r).mp (Finset.mem_filter.mp hr).2
    rw [obsLayers_obs]
    exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layers β.2.1) (by simp [hβ])

open Classical in
/-- The same for `T₂` and for every other kind of operation: the largest number of layers with an operation
of this kind over the outcomes that occur. -/
theorem layersWith_eq_outcomes (c : HwCircuit G pos R) (P : QOp V → Prop) :
    c.worstLayersWith P =
      (Finset.univ.filter fun r => ∃ ρ, IsDensity ρ ∧ recordProb c r ρ ≠ 0).sup (obsLayersWith P c.tree) := by
  unfold HwCircuit.worstLayersWith
  apply le_antisymm
  · refine Finset.sup_le fun β hβ => ?_
    have h1 : c.K β ≠ 0 := by simpa using hβ
    rw [layersWith_obs]
    exact Finset.le_sup (f := obsLayersWith P c.tree)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (occurs_iff c _).mpr ⟨β, rfl, h1⟩⟩)
  · refine Finset.sup_le fun r hr => ?_
    obtain ⟨β, rfl, hβ⟩ := (occurs_iff c r).mp (Finset.mem_filter.mp hr).2
    rw [← layersWith_obs]
    exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith P β.2.1) (by simp [hβ])

end Circuit

/-! ### Exactness on states -/

section States

variable {n m : Type} [Fintype n] [DecidableEq n]

open ComplexOrder in
/-- Two linear maps that agree on all states agree on all matrices. -/
theorem eq_of_states (f g : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (h : ∀ ρ, IsDensity ρ → f ρ = g ρ) : f = g := by
  set F := f - g with hF
  have h0 : ∀ ρ, IsDensity ρ → F ρ = 0 := fun ρ hρ => by rw [hF, LinearMap.sub_apply, h ρ hρ, sub_self]
  have h1 : ∀ ψ : n → ℂ, F (Matrix.vecMulVec ψ (star ψ)) = 0 := by
    intro ψ
    by_cases hψ : ψ = 0
    · rw [hψ, star_zero, Matrix.vecMulVec_zero, map_zero]
    set N : ℝ := ∑ x, Complex.normSq (ψ x) with hN
    have hNpos : 0 < N := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hψ
      exact Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _)
        ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hx⟩
    have htr : (Matrix.vecMulVec ψ (star ψ)).trace = (N : ℂ) := by
      rw [Matrix.trace_vecMulVec, hN]
      push_cast
      exact Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, Complex.star_def, Complex.mul_conj]
    have h2 : IsDensity ((N : ℂ)⁻¹ • Matrix.vecMulVec ψ (star ψ)) := by
      constructor
      · have h3 : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by
          rw [← Complex.ofReal_inv]
          exact Complex.zero_le_real.mpr (by positivity)
        exact (Matrix.posSemidef_vecMulVec_self_star ψ).smul h3
      · rw [Matrix.trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hNpos.ne')]
    have h4 := h0 _ h2
    rw [map_smul] at h4
    exact (smul_eq_zero.mp h4).resolve_left (inv_ne_zero (by exact_mod_cast hNpos.ne'))
  have h5 : ∀ x y : n → ℂ, F (Matrix.vecMulVec x (star y)) = 0 := by
    intro x y
    have e1 := h1 (x + y)
    have e2 := h1 (x + Complex.I • y)
    rw [star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add, map_add, map_add, map_add, h1,
      h1, zero_add, add_zero] at e1
    have hs : star (Complex.I • y) = (-Complex.I) • star y := by rw [star_smul]; simp
    rw [star_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add, map_add, map_add, map_add, h1,
      h1, zero_add, add_zero, hs, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, map_smul, map_smul] at e2
    have e3 : F (Matrix.vecMulVec y (star x)) = - F (Matrix.vecMulVec x (star y)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact e1
    rw [e3, smul_neg, ← neg_smul, ← add_smul] at e2
    exact (smul_eq_zero.mp e2).resolve_left (by
      intro h6
      have h7 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h6
      exact absurd h7 (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have h6 : F = 0 := by
    refine LinearMap.ext fun M => ?_
    rw [Matrix.matrix_eq_sum_single M, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h7 : Matrix.single i j (M i j) = Matrix.vecMulVec (Pi.single i (M i j)) (star (Pi.single j (1 : ℂ))) := by
      ext a b
      rw [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply]
      by_cases ha : i = a <;> by_cases hb : j = b
      · subst ha; subst hb; simp
      · rw [if_neg (fun h => hb h.2), Pi.single_eq_of_ne (Ne.symm hb)]; simp
      · rw [if_neg (fun h => ha h.1), Pi.single_eq_of_ne (Ne.symm ha)]; simp
      · rw [if_neg (fun h => ha h.1), Pi.single_eq_of_ne (Ne.symm ha)]; simp
    rw [h7]
    exact h5 _ _
  exact sub_eq_zero.mp h6

end States

section Exactness

open scoped Kronecker

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V}

open Classical in
/-- The state of the data qubits after the circuit has returned the label `s`, not normalized: its trace is
the probability of `s`. -/
noncomputable def outputState {R : Type} (c : HwCircuit G pos R) (s : R) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  ∑ r ∈ Finset.univ.filter (fun r => obsReport c.tree r = s), dataState pos (process c.tree r (initialState c ρ))

lemma sum_fiber {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M] (g : A → B) (p : B → Prop)
    [DecidablePred p] [∀ a b, Decidable (g a = b)] (F : A → M) :
    ∑ b ∈ Finset.univ.filter p, ∑ a, (if g a = b then F a else 0) = ∑ a, if p (g a) then F a else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : p (g a)
  · rw [if_pos h, Finset.sum_eq_single_of_mem (g a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun b _ hb => if_neg (Ne.symm hb)), if_pos rfl]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h2 => h ?_
    rw [h2]
    exact (Finset.mem_filter.mp hb).2

theorem outputState_eq {R : Type} [DecidableEq R] (c : HwCircuit G pos R) (s : R)
    (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ) :
    outputState c s ρ = ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), c.K β * ρ * (c.K β)ᴴ := by
  unfold outputState
  simp only [← branch_sum_eq]
  rw [sum_fiber (fun β : c.FTraj => obs c.tree β.2.1), Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h1 : obsReport c.tree (obs c.tree β.2.1) = c.report β := (report_obs _ _).symm
  by_cases h : c.report β = s
  · exact (if_pos (h1.trans h)).trans (if_pos h).symm
  · exact (if_neg fun h2 => h (h1.symm.trans h2)).trans (if_neg h).symm

/-- **Exactness on all input states.**  A circuit is exact if and only if, for every state of the data qubits
and every syndrome, the state after the physical process with this syndrome is `Π_s ρ Π_s`. -/
theorem exact_iff_states (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    c.IsExact C ↔ ∀ s ρ, IsDensity ρ → outputState c s ρ = C.proj s * ρ * C.proj s := by
  constructor
  · intro h s ρ _
    rw [outputState_eq]
    exact h s ρ
  · intro h s ρ
    let f : Matrix (D → Fin 2) (D → Fin 2) ℂ →ₗ[ℂ] Matrix (D → Fin 2) (D → Fin 2) ℂ :=
      { toFun := fun ρ => ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), c.K β * ρ * (c.K β)ᴴ
        map_add' := fun x y => by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := fun z x => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply] }
    let g : Matrix (D → Fin 2) (D → Fin 2) ℂ →ₗ[ℂ] Matrix (D → Fin 2) (D → Fin 2) ℂ :=
      { toFun := fun ρ => C.proj s * ρ * C.proj s
        map_add' := fun x y => by simp only [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun z x => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    exact LinearMap.congr_fun (eq_of_states f g fun ρ hρ => (outputState_eq c s ρ).symm.trans (h s ρ hρ)) ρ

open ComplexOrder in
/-- **Exactness with a reference system.**  A circuit is exact if and only if it acts as the ideal
measurement on every state of the data qubits and a finite reference system on which it does not act. -/
theorem exact_iff_reference (C : PauliList D) (hC : C.Commuting) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    c.IsExact C ↔ ∀ (R : Type) [Fintype R] [DecidableEq R] (s : Fin C.r → ZMod 2)
      (ρ : Matrix ((D → Fin 2) × R) ((D → Fin 2) × R) ℂ), IsDensity ρ →
        ∑ β ∈ Finset.univ.filter (fun β => c.report β = s),
          (c.K β ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (c.K β ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
        (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (C.proj s ⊗ₖ (1 : Matrix R R ℂ)) := by
  constructor
  · intro h R _ _ s ρ _
    exact exact_with_reference hC c h s ρ
  · intro h
    rw [exact_iff_states]
    intro s ρ hρ
    have h1 := h Unit s (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)) (by
      constructor
      · exact hρ.1.kronecker Matrix.PosSemidef.one
      · rw [Matrix.trace_kronecker, hρ.2, Matrix.trace_one, Fintype.card_unit, Nat.cast_one, mul_one])
    have h2 := congrArg (fun M => refBlock M () ()) h1
    simp only [refBlock_sum, refBlock_mul] at h2
    have h3 : refBlock (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)) () () = ρ := by
      ext x y
      unfold refBlock
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
    rw [h3] at h2
    rw [outputState_eq]
    exact h2

end Exactness

end C3
