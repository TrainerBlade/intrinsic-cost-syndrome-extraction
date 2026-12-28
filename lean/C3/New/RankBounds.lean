import C3.New.ObservedPath
import C3.V2.Remark36

/-!
# Cut bounds from operator Schmidt rank

The general form of Remark 14 and of the last sentence of Lemma S1.

`RankAt L r p` says that for each observed outcome of `p` the completely positive map of that
outcome has a finite Kraus family with operator Schmidt rank at most `r` across `L`.  This is the
paper's "the Kraus operators can be chosen with operator Schmidt rank at most `r`".  `RankLE r p`
asks for one family per outcome that works for every bipartition of the sites of `p`.

The replacement of Kraus families takes place inside one fixed sequence of observed outcomes, so
the circuit, its outcomes, its schedule and its counts do not change (`report_traj`,
`countWith_traj`, `layersWith_traj`, `layers_traj`).

Main results, for an exact circuit and a refined trajectory with nonzero operator:

* `pow_chi_le_prod` : `2 ^ χ ≤ ∏ r_p` over all operations of the trajectory,
* `chi_le_cross_of_rank_two` : `χ_{Q∩L} ≤ g_L(β)`,
* `cross_le_two_layers_matching`, `matching_bound` : `g_L(β) ≤ T₂ ν_L` and `T₂ ≥ χ / (2 ν_L)`,
* `lemma_S1` : the weighted sum over several regions.

The bound `χ_{Q∩L} ≤ ∑_j log₂ r_j` for the actual Kraus operators of a branch is `chi_le_logRank`
in `C3.New.BranchRank`.
-/

open IntrinsicCutCost Matrix
open CheckP10 (t35_SR t35_tens t35_rV t35_Phi)

namespace C3

section Defs

variable {X : Type} [DecidableEq X] [Fintype X]

/-- Each observed outcome of `p` has a finite Kraus family of operator Schmidt rank at most `r`
across `L`. -/
def RankAt (L : Finset X) (r : ℕ) (p : QOp X) : Prop :=
  ∀ o, ∃ (n : ℕ) (K : Fin n → Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ),
    SameMap (p.kraus o) K ∧ ∀ a, opRank (side p.sites L) (K a) ≤ r

/-- Each observed outcome of `p` has a finite Kraus family of operator Schmidt rank at most `r`
across every bipartition of the sites of `p`. -/
def RankLE (r : ℕ) (p : QOp X) : Prop :=
  ∀ o, ∃ (n : ℕ) (K : Fin n → Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ),
    SameMap (p.kraus o) K ∧ ∀ a A, opRank A (K a) ≤ r

omit [Fintype X] in
lemma RankLE.at {r : ℕ} {p : QOp X} (h : RankLE r p) (L : Finset X) : RankAt L r p := fun o =>
  let ⟨n, K, h1, h2⟩ := h o
  ⟨n, K, h1, fun a => h2 a _⟩

omit [Fintype X] in
lemma RankAt.mono {L : Finset X} {r r' : ℕ} {p : QOp X} (hr : r ≤ r') (h : RankAt L r p) :
    RankAt L r' p := fun o =>
  let ⟨n, K, h1, h2⟩ := h o
  ⟨n, K, h1, fun a => (h2 a).trans hr⟩

omit [Fintype X] in
/-- The given Kraus operators are one admissible choice. -/
lemma RankAt.of_kraus {L : Finset X} {r : ℕ} {p : QOp X}
    (h : ∀ o a, opRank (side p.sites L) (p.kraus o a) ≤ r) : RankAt L r p := fun o =>
  ⟨p.nKr, p.kraus o, SameMap.refl _, h o⟩

end Defs

/-! ### Replacing the Kraus families along an observed path -/

section Tree

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

/-- The product over the operations of an observed path of a weight of the operation. -/
def obsProd (b : QOp X → ℕ) : (t : GTree X ok R) → Obs t → ℕ
  | GTree.stop _, _ => 1
  | GTree.step Lr next, ⟨o, π⟩ => (∏ i, b (Lr.prim i)) * obsProd b (next o) π
  | GTree.coin _ _ _ next, ⟨i, π⟩ => obsProd b (next i) π

omit [Fintype X] in
lemma obsProd_obs (b : QOp X → ℕ) : ∀ (t : GTree X ok R) (β : t.Traj),
    obsProd b t (obs t β) = prodWith b t β
  | GTree.stop _, _ => rfl
  | GTree.step Lr next, ⟨o, a, β⟩ => by
    simp only [obs, obsProd, prodWith]
    rw [obsProd_obs b (next o) β]
  | GTree.coin _ _ _ next, ⟨i, β⟩ => obsProd_obs b (next i) β

/-- Along each observed path the map of the path has a finite Kraus family whose operator Schmidt
rank across `L` is at most the product of the bounds for the single operations. -/
theorem tree_family (L : Finset X) (b : QOp X → ℕ) : ∀ (t : GTree X ok R),
    t.AllPrims (fun p => RankAt L (b p) p) → ∀ π : Obs t,
      ∃ (κ : Type) (_ : Fintype κ) (T : κ → Matrix (X → Fin 2) (X → Fin 2) ℂ),
        SameMap (fun h => t.op (traj t π h)) T ∧ ∀ j, t35_SR L (obsProd b t π) (T j)
  | GTree.stop _, _, _ =>
    ⟨Unit, inferInstance, fun _ => 1, SameMap.refl _, fun _ => CheckP10.t35_SR_one L⟩
  | GTree.step Lr next, hall, ⟨o, π⟩ => by
    obtain ⟨h0, h1⟩ := hall
    obtain ⟨κ, _, T, hT, hTr⟩ := tree_family L b (next o) (h1 o) π
    choose n K hK hKr using fun i => h0 i (o i)
    refine ⟨κ × (∀ i, Fin (n i)), inferInstance, fun p => T p.1 *
      (List.ofFn fun i => embedOp (Lr.prim i).sites (K i (p.2 i))).prod, ?_, ?_⟩
    · have h2 := SameMap.list Lr.m (fun i a => embedOp (Lr.prim i).sites ((Lr.prim i).kraus (o i) a))
        (fun i a => embedOp (Lr.prim i).sites (K i a)) (fun i => (hK i).embed _)
      have h3 := hT.mul h2
      let _ : Fintype (Hid (GTree.step Lr next) ⟨o, π⟩) := instFintypeHid _ _
      refine SameMap.trans ?_ h3
      exact SameMap.reindex (fun p : Hid (next o) π × Lr.KIdx =>
        (next o).op (traj (next o) π p.1) * Lr.op o p.2) (Equiv.prodComm _ _)
    · rintro ⟨j, a⟩
      simp only [obsProd]
      rw [mul_comm]
      exact CheckP10.t35_SR_mul L (hTr j) (CheckP10.t35_SR_list L Lr.m _ _ fun i =>
        SR_embed L _ ((opRank_le_iff _ _ _).mp (hKr i (a i))))
  | GTree.coin _ p _ next, hall, ⟨i, π⟩ => by
    obtain ⟨κ, _, T, hT, hTr⟩ := tree_family L b (next i) (hall i) π
    exact ⟨κ, inferInstance, fun j => ((Real.sqrt (p i) : ℝ) : ℂ) • T j, hT.smul _,
      fun j => CheckP10.t35_SR_smul L _ (hTr j)⟩

end Tree

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V}

/-- The contraction with the ancilla qubits does not increase the operator Schmidt rank. -/
theorem opRank_Phi (L : Finset V) (b : Anc pos → Fin 2) (ψ : (w : Anc pos) → Fin 2 → ℂ) {m : ℕ}
    {T : Matrix (V → Fin 2) (V → Fin 2) ℂ} (h : t35_SR L m T) :
    opRank (dataIn pos L) (t35_Phi pos b (fun a => ∏ w, ψ w (a w)) T) ≤ m := by
  obtain ⟨P, Q, rfl⟩ := h
  unfold opRank
  rw [CheckP10.t35_Phi_sum, CheckP10.t35_cut_sum]
  have := CheckP10.t35_rank_sum_le Finset.univ
    (fun i => cutMatrix (dataIn pos L) (vecOp (t35_Phi pos b (fun a => ∏ w, ψ w (a w))
      (t35_tens L (P i) (Q i)))))
    (fun i => by
      rw [CheckP10.t35_cut_Phi_tens pos L b ψ]
      exact Matrix.rank_vecMulVec_le _ _)
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- `2 ^ χ` is at most the operator Schmidt rank of every nonzero operator in a Kraus family of
one observed path. -/
theorem pow_chi_le_of_family (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (β : c.FTraj) (hβ : c.K β ≠ 0) {κ : Type} [Fintype κ]
    (T : κ → Matrix (V → Fin 2) (V → Fin 2) ℂ)
    (hT : SameMap (fun h => c.tree.op (traj c.tree (obs c.tree β.2.1) h)) T) {m : ℕ}
    (hm : ∀ j, t35_SR L m (T j)) :
    2 ^ chi C.space (dataIn pos L : Set D) ≤ m := by
  let φ : (Anc pos → Fin 2) → ℂ := fun a => ∏ w, c.ancVec w (β.1 w) (a w)
  have h1 : SameMap (fun h => c.K (β.1, traj c.tree (obs c.tree β.2.1) h, β.2.2))
      (fun j => t35_Phi pos β.2.2 φ (T j)) :=
    hT.contract (fun x _ _ => fullCfg pos x β.2.2) (fun _ y a => fullCfg pos y a) φ
  have hβ' : c.K (β.1, traj c.tree (obs c.tree β.2.1) (hid c.tree β.2.1), β.2.2) = c.K β := by
    rw [traj_hid]
  have hrep : ∀ h, c.report (β.1, traj c.tree (obs c.tree β.2.1) h, β.2.2) = c.report β := by
    intro h
    have := report_traj c.tree (obs c.tree β.2.1) h (hid c.tree β.2.1)
    rw [traj_hid] at this
    exact this
  obtain ⟨h2, j, hj⟩ := h1.rigid (A := C.proj (c.report β))
    (fun h => by
      obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex (β.1, traj c.tree (obs c.tree β.2.1) h, β.2.2)
      exact ⟨z, by rw [hz, hrep h]⟩)
    ⟨hid c.tree β.2.1, by rw [hβ']; exact hβ⟩
  obtain ⟨z, hz⟩ := h2 j
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hj hz
  have h3 := opRank_Phi (pos := pos) L β.2.2 (fun w => c.ancVec w (β.1 w)) (hm j)
  have h4 : opRank (dataIn pos L) (t35_Phi pos β.2.2 φ (T j)) =
      2 ^ chi C.space (dataIn pos L : Set D) := by
    rw [hz, opRank_smul _ hz0]
    exact CheckP10.t35_rank_proj C hC hI _ _
  rw [← h4]
  exact h3

/-- The rank form of the bound for a single region: `2 ^ χ` is at most the product of the bounds on
the operator Schmidt ranks of all operations of the branch. -/
theorem pow_chi_le_prod (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (b : QOp V → ℕ) (hb : c.AllPrims fun p => RankAt L (b p) p)
    (β : c.FTraj) (hβ : c.K β ≠ 0) :
    2 ^ chi C.space (dataIn pos L : Set D) ≤ prodWith b c.tree β.2.1 := by
  obtain ⟨κ, _, T, hT, hTr⟩ := tree_family L b c.tree hb (obs c.tree β.2.1)
  rw [← obsProd_obs]
  exact pow_chi_le_of_family C hC hI c hex L β hβ T hT hTr

end Circuit

/-! ### Operations that do not cross the cut -/

section Local

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] in
lemma side_eq_empty {S L : Finset X} (h : ∀ s ∈ S, s ∉ L) : side S L = ∅ := by
  ext s
  simp only [mem_side, Finset.notMem_empty, iff_false]
  exact h s.1 s.2

omit [Fintype X] in
lemma side_eq_univ {S L : Finset X} (h : ∀ s ∈ S, s ∈ L) : side S L = Finset.univ := by
  ext s
  simp only [mem_side, Finset.mem_univ, iff_true]
  exact h s.1 s.2

lemma opRank_univ_le (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) : opRank Finset.univ M ≤ 1 := by
  refine (opRank_le_iff _ _ _).mpr ⟨fun _ a b => M (fun w => a ⟨w, Finset.mem_univ _⟩)
    (fun w => b ⟨w, Finset.mem_univ _⟩), fun _ _ _ => 1, ?_⟩
  ext x y
  simp [t35_tens, restrictCfg]

lemma opRank_empty_le (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) : opRank ∅ M ≤ 1 := by
  rw [← Finset.compl_univ, opRank_compl]
  exact opRank_univ_le M

omit [Fintype X] in
/-- An operation that does not cross the cut has operator Schmidt rank at most one, whatever its
Kraus operators are. -/
lemma opRank_side_le_one {L : Finset X} {p : QOp X} (h : ¬ p.Crosses L)
    (M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ) : opRank (side p.sites L) M ≤ 1 := by
  by_cases h1 : ∃ u ∈ p.sites, u ∈ L
  · obtain ⟨u, hu, huL⟩ := h1
    rw [side_eq_univ fun s hs => by_contra fun hsL => h ⟨u, hu, s, hs, huL, hsL⟩]
    exact opRank_univ_le M
  · push Not at h1
    rw [side_eq_empty h1]
    exact opRank_empty_le M

lemma RankAt.of_not_crosses {L : Finset X} {p : QOp X} (h : ¬ p.Crosses L) : RankAt L 1 p :=
  RankAt.of_kraus fun _ _ => opRank_side_le_one h _

omit [Fintype X] in
/-- Any operator on two sites has operator Schmidt rank at most four across the cut between
them. -/
lemma opRank_two_sites_le {S : Finset X} (hS : S.card = 2) (A : Finset ↥S)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : opRank A M ≤ 4 := by
  by_cases h1 : A = Finset.univ
  · rw [h1]; exact (opRank_univ_le M).trans (by norm_num)
  by_cases h0 : A = ∅
  · rw [h0]; exact (opRank_empty_le M).trans (by norm_num)
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.mpr h)
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  have huniv : (Finset.univ : Finset ↥S) = {u, v} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair huv, Fintype.card_coe, hS]
  let f : (↥(Finset.univ : Finset ↥S) → Fin 2) → (↥S → Fin 2) := fun a w => a ⟨w, Finset.mem_univ _⟩
  have h := CheckP10.t35_SR_cross A Finset.univ u v huniv hu hv (fun a b => M (f a) (f b))
  refine (opRank_le_iff _ _ _).mpr ?_
  convert h using 1
  ext x y
  simp [embedOp, f, restrictCfg]

end Local

/-! ### Predicates on all operations of a circuit -/

section AllPrims

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

omit [Fintype X] in
lemma allPrims_ok : ∀ t : GTree X ok R, t.AllPrims ok
  | GTree.stop _ => trivial
  | GTree.step Lr next => ⟨Lr.prim_ok, fun o => allPrims_ok (next o)⟩
  | GTree.coin _ _ _ next => fun i => allPrims_ok (next i)

omit [Fintype X] in
lemma allPrims_and {P Q : QOp X → Prop} : ∀ {t : GTree X ok R}, t.AllPrims P → t.AllPrims Q →
    t.AllPrims fun p => P p ∧ Q p
  | GTree.stop _, _, _ => trivial
  | GTree.step _ _, h, h' => ⟨fun i => ⟨h.1 i, h'.1 i⟩, fun o => allPrims_and (h.2 o) (h'.2 o)⟩
  | GTree.coin _ _ _ _, h, h' => fun i => allPrims_and (h i) (h' i)

omit [Fintype X] in
lemma allPrims_mono {P Q : QOp X → Prop} (hPQ : ∀ p, P p → Q p) : ∀ {t : GTree X ok R},
    t.AllPrims P → t.AllPrims Q
  | GTree.stop _, _ => trivial
  | GTree.step _ _, h => ⟨fun i => hPQ _ (h.1 i), fun o => allPrims_mono hPQ (h.2 o)⟩
  | GTree.coin _ _ _ _, h => fun i => allPrims_mono hPQ (h i)

end AllPrims

/-! ### Remark 14: the bounds for a single region -/

section Remark14

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V}

/-- If the Kraus operators of all operations on boundary edges of `L` can be chosen with operator
Schmidt rank at most `r`, then `2 ^ χ ≤ r ^ g_L(β)`. -/
theorem pow_chi_le_pow_cross (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V) {r : ℕ}
    (hr : c.AllPrims fun p => p.Crosses L → RankAt L r p) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    2 ^ chi C.space (dataIn pos L : Set D) ≤ r ^ c.cross L β := by
  classical
  have h := pow_chi_le_prod C hC hI c hex L (fun p => if p.Crosses L then r else 1)
    (allPrims_mono (fun p hp => by
      by_cases hc : p.Crosses L
      · simpa [hc] using hp hc
      · simpa [hc] using RankAt.of_not_crosses hc) hr) β hβ
  rw [prodWith_ite] at h
  exact h

/-- Remark 14, first inequality of Eq. (rank-two-cut-bound), for every circuit in which the Kraus
operators on boundary edges can be chosen with operator Schmidt rank at most two. -/
theorem chi_le_cross_of_rank_two (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (hr : c.AllPrims fun p => p.Crosses L → RankAt L 2 p) (β : c.FTraj) (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤ c.cross L β :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp (pow_chi_le_pow_cross C hC hI c hex L hr β hβ)

/-- `g_L(β) ≤ t₂(β) ν_L`, where `t₂(β)` counts the layers of the branch with a two-qubit operation
and `ν_L` is the largest matching of boundary edges. -/
theorem cross_le_two_layers_matching (L : Finset V) {R : Type} :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      t.countWith (fun p => p.Crosses L) β ≤
        t.layersWith QOp.IsTwoQubit β * bdryMatching G L
  | GTree.stop _, _ => by simp [GTree.countWith, GTree.layersWith]
  | GTree.step Lr next, ⟨o, _, β⟩ => by
    classical
    have ih := cross_le_two_layers_matching L (next o) β
    have hl := CheckP6.r36_layer_matching G L Lr
    simp only [GTree.countWith, GTree.layersWith]
    by_cases hc : ∃ i, (Lr.prim i).IsTwoQubit
    · rw [if_pos hc, add_mul, one_mul]
      convert Nat.add_le_add hl ih using 2
    · rw [if_neg hc, zero_add]
      have he : (Finset.univ.filter fun i => (Lr.prim i).Crosses L) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        exact hc ⟨i, CheckP10.f1_cross_twoQubit G L _ (Lr.prim_ok i) (Finset.mem_filter.mp hi).2⟩
      have he' := Finset.card_eq_zero.mpr he
      calc _ ≤ 0 + GTree.layersWith QOp.IsTwoQubit (next o) β * bdryMatching G L := by
              convert Nat.add_le_add (le_of_eq he') ih using 2
           _ = _ := by ring
  | GTree.coin _ _ _ next, ⟨i, β⟩ => by
    simp only [GTree.countWith, GTree.layersWith]
    exact cross_le_two_layers_matching L (next i) β

/-- Remark 14: both inequalities of Eq. (rank-two-cut-bound). -/
theorem remark_14_rank_two (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (hr : c.AllPrims fun p => p.Crosses L → RankAt L 2 p) :
    (∀ β : c.FTraj, c.K β ≠ 0 → chi C.space (dataIn pos L : Set D) ≤ c.cross L β) ∧
    (0 < (edgeBoundary G L).card →
      (chi C.space (dataIn pos L : Set D) : ℝ) / (edgeBoundary G L).card ≤ c.T2) ∧
    (0 < bdryMatching G L →
      (chi C.space (dataIn pos L : Set D) : ℝ) / bdryMatching G L ≤ c.T2) := by
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  have h1 := chi_le_cross_of_rank_two C hC hI c hex L hr
  refine ⟨h1, fun hb => ?_, fun hb => ?_⟩
  · rw [div_le_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast (h1 β hβ).trans ((cross_le_two_layers G L c.tree β.2.1).trans
      (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ)))
  · rw [div_le_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast (h1 β hβ).trans ((cross_le_two_layers_matching L c.tree β.2.1).trans
      (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ)))

/-- The matching bound after Remark 14: `g_L(β) ≤ T₂ ν_L`, hence `T₂ ≥ χ / (2 ν_L)`, for arbitrary
operations. -/
theorem matching_bound (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V) :
    (∀ β : c.FTraj, c.K β ≠ 0 → c.cross L β ≤ c.T2 * bdryMatching G L) ∧
    (0 < bdryMatching G L →
      (chi C.space (dataIn pos L : Set D) : ℝ) / (2 * bdryMatching G L) ≤ c.T2) := by
  have h1 : ∀ β : c.FTraj, c.K β ≠ 0 → c.cross L β ≤ c.T2 * bdryMatching G L := fun β hβ =>
    (cross_le_two_layers_matching L c.tree β.2.1).trans
      (Nat.mul_le_mul_right _ (branch_two_le_T2 c β hβ))
  refine ⟨h1, fun hb => ?_⟩
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  have h2 := (CheckP10.t35_part1 C hC hI c hex L β hβ).trans (Nat.mul_le_mul_left 2 (h1 β hβ))
  have hb' : (0 : ℝ) < bdryMatching G L := by exact_mod_cast hb
  rw [div_le_iff₀ (by positivity)]
  have h3 : (chi C.space (dataIn pos L : Set D) : ℝ) ≤ 2 * (c.T2 * bdryMatching G L) := by
    exact_mod_cast h2
  linarith

/-- For unitary operations and measurements of single Pauli operators on the boundary edges,
`χ ≤ 2 g_L^unitary(β) + g_L^Pauli(β)` (Eq. (weighted-crossing-primitives)).  An operation that is
both is counted in the second term. -/
theorem chi_le_weighted (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) (L : Finset V)
    (h : c.AllPrims fun p => p.Crosses L → p.IsUnitary ∨ p.IsPauliMeas) (β : c.FTraj)
    (hβ : c.K β ≠ 0) :
    chi C.space (dataIn pos L : Set D) ≤
      2 * c.crossWith L (fun p => p.IsUnitary ∧ ¬ p.IsPauliMeas) β +
        c.crossWith L QOp.IsPauliMeas β :=
  ((IntrinsicCutCost.remark_3_6.1 G pos C hC hI c hex L).2.2.1 h) β hβ

end Remark14

/-! ### Lemma S1 for the whole class of operator Schmidt rank at most two -/

section LemmaS1

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Lemma S1 of the supplement.  Regions `W_i` with weights `w_i ≥ 0` and site weights `y_v ≥ 0`
that satisfy the edge inequality give `D ≥ T₂ ≥ ∑ w_i χ_i / (2 ∑ y_v)`; the factor two drops as
soon as, for every region, the Kraus operators on its boundary edges can be chosen with operator
Schmidt rank at most two. -/
theorem lemma_S1 (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    c.T2 ≤ c.depth ∧
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (2 * ∑ v, y v) ≤ c.T2 ∧
    ((∀ i, c.AllPrims fun p => p.Crosses (W i) → RankAt (W i) 2 p) →
      (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2) := by
  classical
  obtain ⟨h1, h2, -⟩ := proposition_F_1 G pos C hC hI W w y hw hy hfeas hpos c hex
  refine ⟨h1, h2, fun hr => ?_⟩
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C hC hI c hex
  have h3 := CheckP10.f1_tree_weight G W w y hw hy hfeas c.tree β.2.1
  have h4 : (c.tree.layersWith QOp.IsTwoQubit β.2.1 : ℝ) ≤ c.T2 := by
    exact_mod_cast branch_two_le_T2 c β hβ
  rw [div_le_iff₀ hpos]
  calc ∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)
      ≤ ∑ i, w i * (c.cross (W i) β : ℝ) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (by exact_mod_cast chi_le_cross_of_rank_two C hC hI c hex (W i) (hr i) β hβ) (hw i)
    _ ≤ (c.tree.layersWith QOp.IsTwoQubit β.2.1 : ℝ) * ∑ v, y v := h3
    _ ≤ (c.T2 : ℝ) * ∑ v, y v := mul_le_mul_of_nonneg_right h4 hpos.le

/-- The hypothesis of the last sentence of Lemma S1 as the supplement states it: each two-qubit
operation has Kraus operators of operator Schmidt rank at most two. -/
theorem lemma_S1_rank_two (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting)
    (hI : C.Indep) {m : ℕ} (W : Fin m → Finset V) (w : Fin m → ℝ) (y : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ v, 0 ≤ y v)
    (hfeas : ∀ u v, G.Adj u v →
      ∑ i ∈ Finset.univ.filter (fun i => s(u, v) ∈ edgeBoundary G (W i)), w i ≤ y u + y v)
    (hpos : 0 < ∑ v, y v)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C)
    (hr : c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) :
    (∑ i, w i * (chi C.space (dataIn pos (W i) : Set D) : ℝ)) / (∑ v, y v) ≤ c.T2 :=
  (lemma_S1 G pos C hC hI W w y hw hy hfeas hpos c hex).2.2 fun i =>
    allPrims_mono (fun _ hp hc => (hp.2 (CheckP10.f1_cross_twoQubit G (W i) _ hp.1 hc)).at _)
      (allPrims_and (allPrims_ok c.tree) hr)

end LemmaS1

end C3
