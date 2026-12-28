import C3.New.TreePairs

/-!
# Lemma 12 on an arbitrary tree

The parties are the vertices of a tree `T : SimpleGraph P`.  A root is chosen, and the edges of the tree are the pairs of a vertex
and its parent.  The region `sideData T own e` of an edge consists of the data qubits below the edge or of the complement.

* `edge_need`: an exact protocol without operations between different vertices needs `χ` Bell pairs on every edge, when all pairs
  lie on edges of the tree.
* `tree_iff`: for all numbers `b e` of pairs on the edges, an exact protocol exists if and only if `b e ≥ χ` for every edge.
* `tree_total`: the least total number of pairs is `∑ χ`, and one protocol attains the minimum on all edges.
-/

set_option linter.unusedSectionVars false

namespace C3.Tree

open IntrinsicCutCost IntrinsicCost Finset Locc

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

/-! ### A root for a tree -/

section Graph

variable {T : SimpleGraph P} (hT : T.IsTree) (r : P)

include hT in
lemma exists_next (v : P) (h : v ≠ r) : ∃ u, T.Adj v u ∧ T.dist u r < T.dist v r := by
  obtain ⟨w, hw⟩ := (hT.connected.preconnected v r).exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl h
  | cons hadj p =>
    refine ⟨_, hadj, ?_⟩
    have h1 := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons] at hw
    omega

/-- The tree with the root `r`. -/
noncomputable def rooted : Rooted P where
  root := r
  parent v := if h : v = r then r else (exists_next hT r v h).choose
  depth v := T.dist v r
  parent_root := dif_pos rfl
  depth_lt v h := by
    rw [dif_neg h]
    exact (exists_next hT r v h).choose_spec.2

lemma rooted_adj (v : P) (h : v ≠ r) : T.Adj v ((rooted hT r).parent v) := by
  change T.Adj v (if h : v = r then r else (exists_next hT r v h).choose)
  rw [dif_neg h]
  exact (exists_next hT r v h).choose_spec.1

/-- The edge between a vertex and its parent. -/
noncomputable def up (v : P) : Sym2 P := s(v, (rooted hT r).parent v)

lemma up_mem (v : P) (h : v ≠ r) : up hT r v ∈ T.edgeSet := rooted_adj hT r v h

lemma up_inj {v w : P} (hv : v ≠ r) (hw : w ≠ r) (h : up hT r v = up hT r w) : v = w := by
  unfold up at h
  rw [Sym2.eq_iff] at h
  rcases h with h | h
  · exact h.1
  · have h1 := (rooted hT r).depth_lt v hv
    have h2 := (rooted hT r).depth_lt w hw
    rw [h.2] at h1
    rw [← h.1] at h2
    exact absurd h1 (by omega)

/-- Every edge joins a vertex to its parent. -/
lemma up_surj {e : Sym2 P} (he : e ∈ T.edgeSet) : ∃ v, v ≠ r ∧ up hT r v = e := by
  classical
  have h1 : (univ.erase r).image (up hT r) ⊆ T.edgeFinset := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact SimpleGraph.mem_edgeFinset.mpr (up_mem hT r v (ne_of_mem_erase hv))
  have h2 : ((univ.erase r).image (up hT r)).card = (univ.erase r).card :=
    card_image_of_injOn fun v hv w hw h => up_inj hT r (ne_of_mem_erase (mem_coe.mp hv)) (ne_of_mem_erase (mem_coe.mp hw)) h
  have h3 := hT.card_edgeFinset
  have h4 : (univ.erase r).image (up hT r) = T.edgeFinset := by
    refine eq_of_subset_of_card_le h1 ?_
    rw [h2, card_erase_of_mem (mem_univ _), card_univ]
    omega
  have h5 : e ∈ (univ.erase r).image (up hT r) := by
    rw [h4]
    exact SimpleGraph.mem_edgeFinset.mpr he
  obtain ⟨v, hv, h6⟩ := mem_image.mp h5
  exact ⟨v, ne_of_mem_erase hv, h6⟩

/-- An edge with exactly one end below `v` is the edge above `v`. -/
lemma divided_edge {u w v : P} (h : T.Adj u w) (hd : ¬ (u ∈ (rooted hT r).below v ↔ w ∈ (rooted hT r).below v)) :
    s(u, w) = up hT r v := by
  obtain ⟨c, hc, he⟩ := up_surj hT r (e := s(u, w)) h
  have h1 : ¬ (c ∈ (rooted hT r).below v ↔ (rooted hT r).parent c ∈ (rooted hT r).below v) := by
    unfold up at he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]
      exact hd
    · rw [h2, h1]
      exact fun h3 => hd h3.symm
  have h2 : c ∈ (rooted hT r).below v := by
    by_contra h3
    refine h1 ⟨fun h4 => absurd h4 h3, fun h4 => (rooted hT r).below_trans ((rooted hT r).child_mem rfl) h4⟩
  have h3 : c = v := by
    by_contra h4
    exact h1 ⟨fun _ => (rooted hT r).parent_mem h2 h4, fun _ => h2⟩
  rw [← he, h3]

/-! ### The two sides of an edge -/

lemma step_reach {v p : P} (hp : p ≠ r) (hne : p ≠ v) (hv : v ≠ r) :
    (T.deleteEdges {up hT r v}).Reachable p ((rooted hT r).parent p) := by
  refine SimpleGraph.Adj.reachable ?_
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨rooted_adj hT r p hp, fun h => hne (up_inj hT r hp hv ?_)⟩
  exact Set.mem_singleton_iff.mp h

lemma below_reach {v : P} (hv : v ≠ r) (p : P) (hp : p ∈ (rooted hT r).below v) :
    (T.deleteEdges {up hT r v}).Reachable p v := by
  induction h : (rooted hT r).depth p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hne : p = v
    · rw [hne]
    · have hpr : p ≠ r := by
        rintro rfl
        obtain ⟨k, hk⟩ := (rooted hT p).mem_below.mp hp
        rw [show (rooted hT p).parent^[k] p = p from (rooted hT p).iterate_root k] at hk
        exact hne hk
      exact (step_reach hT r hpr hne hv).trans
        (ih _ (h ▸ (rooted hT r).depth_lt p hpr) _ ((rooted hT r).parent_mem hp hne) rfl)

lemma above_reach {v : P} (hv : v ≠ r) (p : P) (hp : p ∉ (rooted hT r).below v) :
    (T.deleteEdges {up hT r v}).Reachable p r := by
  induction h : (rooted hT r).depth p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hpr : p = r
    · rw [hpr]
    · have hne : p ≠ v := fun h1 => hp (h1 ▸ (rooted hT r).self_mem v)
      refine (step_reach hT r hpr hne hv).trans (ih _ (h ▸ (rooted hT r).depth_lt p hpr) _ (fun h1 => hp ?_) rfl)
      exact (rooted hT r).below_trans ((rooted hT r).child_mem rfl) h1

lemma parent_reach {v : P} (hv : v ≠ r) : (T.deleteEdges {up hT r v}).Reachable ((rooted hT r).parent v) r :=
  above_reach hT r hv _ ((rooted hT r).not_below_child hv rfl)

lemma not_reach {v : P} (hv : v ≠ r) : ¬ (T.deleteEdges {up hT r v}).Reachable v ((rooted hT r).parent v) :=
  SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (rooted_adj hT r v hv))

/-- After the removal of the edge above `v`, the component of `v` consists of the vertices below `v`. -/
lemma reach_iff {v : P} (hv : v ≠ r) (p : P) : (T.deleteEdges {up hT r v}).Reachable v p ↔ p ∈ (rooted hT r).below v := by
  refine ⟨fun h => ?_, fun h => (below_reach hT r hv p h).symm⟩
  by_contra h1
  exact not_reach hT r hv (h.trans ((above_reach hT r hv p h1).trans (parent_reach hT r hv).symm))

lemma reach_iff' {v : P} (hv : v ≠ r) (p : P) :
    (T.deleteEdges {up hT r v}).Reachable ((rooted hT r).parent v) p ↔ p ∉ (rooted hT r).below v := by
  refine ⟨fun h h1 => not_reach hT r hv ((below_reach hT r hv p h1).symm.trans h.symm), fun h => ?_⟩
  exact (parent_reach hT r hv).trans (above_reach hT r hv p h).symm

/-- **The region of an edge** is the data below it or the complement, so both have the same cut cost. -/
theorem chi_side {S : Submodule (ZMod 2) (BinVec D)} (own : D → P) {v : P} (hv : v ≠ r) :
    chi S (sideData T own (up hT r v)) = chi S (dataOf own ((rooted hT r).below v) : Set D) := by
  have h1 : s((Quot.out (up hT r v)).1, (Quot.out (up hT r v)).2) = up hT r v := Quot.out_eq (up hT r v)
  have h2 : (Quot.out (up hT r v)).1 = v ∨ (Quot.out (up hT r v)).1 = (rooted hT r).parent v := by
    unfold up at h1 ⊢
    rw [Sym2.eq_iff] at h1
    rcases h1 with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  rcases h2 with h2 | h2
  · congr 1
    ext d
    change (T.deleteEdges {up hT r v}).Reachable (Quot.out (up hT r v)).1 (own d) ↔ _
    rw [h2, reach_iff hT r hv, mem_coe, mem_dataOf]
  · rw [← chi_compl]
    congr 1
    ext d
    rw [Set.mem_compl_iff]
    change ¬ (T.deleteEdges {up hT r v}).Reachable (Quot.out (up hT r v)).1 (own d) ↔ _
    rw [h2, reach_iff' hT r hv, mem_coe, mem_dataOf, not_not]

end Graph

/-! ### The lemma -/

/-- Every Bell pair is shared along an edge of the tree. -/
def OnTree (T : SimpleGraph P) {own : D → P} {links : Links P} {R : Type} (π : NetProtocol own links R) : Prop :=
  ∀ j, T.Adj (π.bell j).1.1 (π.bell j).2.1

/-- **Necessity.**  Every edge carries at least `χ` Bell pairs. -/
theorem edge_need {C : PauliList D} (hC : C.Commuting) {own : D → P} {T : SimpleGraph P} (hT : T.IsTree)
    (π : NetProtocol own (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) (hπ : OnTree T π) (e : Sym2 P) (he : e ∈ T.edgeSet) :
    chi C.space (sideData T own e) ≤ π.bellOn e := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨v, hv, rfl⟩ := up_surj hT r he
  rw [chi_side hT r own hv]
  refine (bell_lower hC π hex _).trans ?_
  unfold NetProtocol.bellOn
  refine card_le_card fun j hj => ?_
  rw [mem_filter, and_iff_right (mem_univ _)] at hj ⊢
  exact divided_edge hT r (hπ j) hj

/-- **Attainability** with the given numbers of pairs, for independent checks. -/
theorem tree_attained {C : PauliList D} (hC : C.Commuting) (hI : C.Indep) (own : D → P) {T : SimpleGraph P} (hT : T.IsTree)
    (b : Sym2 P → ℕ) (hb : ∀ e ∈ T.edgeSet, chi C.space (sideData T own e) ≤ b e) :
    ∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ π.NoCross ∧ OnTree T π ∧ ∀ e ∈ T.edgeSet, π.bellOn e = b e := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨π, h1, h2, h3, h4⟩ := rooted_protocol hC hI own (rooted hT r) (fun v => if v = r then 0 else b (up hT r v))
    (if_pos rfl) (fun v hv => by
      have hv' : v ≠ r := hv
      rw [if_neg hv', ← chi_side hT r own hv']
      exact hb _ (up_mem hT r v hv'))
  refine ⟨π, h1, h2, fun j => ?_, fun e he => ?_⟩
  · rw [(h3 j).2]
    exact rooted_adj hT r _ (h3 j).1
  · obtain ⟨v, hv, rfl⟩ := up_surj hT r he
    have h5 := h4 v
    rw [if_neg hv] at h5
    rw [← h5]
    unfold NetProtocol.bellOn
    congr 1
    ext j
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _), (h3 j).2]
    exact ⟨fun h6 => up_inj hT r (h3 j).1 hv h6, fun h6 => by rw [h6]; rfl⟩

/-- The same protocol for another list of checks of the same code. -/
lemma change_list {B C : PauliList D} (hB : B.Commuting) (hS : C.space = B.space) {own : D → P} {links : Links P}
    (π : NetProtocol own links (Fin B.r → ZMod 2)) (hex : π.IsExact B) :
    ∃ φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2, (relabelNet φ π).IsExact C := by
  obtain ⟨φ, -, h⟩ := extracts_change hB hS
  exact ⟨φ, h P π.anc _ π.tree π.initAmp (init_norm π) hex⟩

/-- **Lemma 12.**  The data qubits of a stabilizer code are assigned to the vertices of a tree, some of which may hold no data.
For all numbers `b e` of Bell pairs on the edges, exact extraction of the syndrome without operations between different vertices is
possible if and only if `b e ≥ χ` for every edge.  The checks may be any commuting list, independent or not. -/
theorem tree_iff {C : PauliList D} (hC : C.Commuting) (own : D → P) {T : SimpleGraph P} (hT : T.IsTree) (b : Sym2 P → ℕ) :
    (∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ π.NoCross ∧ OnTree T π ∧ ∀ e ∈ T.edgeSet, π.bellOn e = b e) ↔
      ∀ e ∈ T.edgeSet, chi C.space (sideData T own e) ≤ b e := by
  constructor
  · rintro ⟨π, h1, -, h2, h3⟩ e he
    rw [← h3 e he]
    exact edge_need hC hT π h1 h2 e he
  · intro hb
    obtain ⟨A, hI, hA⟩ := exists_indep_list C
    have hAc : A.Commuting := commuting_of_space hC hA
    obtain ⟨π, h1, h2, h3, h4⟩ := tree_attained hAc hI own hT b (fun e he => by rw [hA]; exact hb e he)
    obtain ⟨φ, h5⟩ := change_list hAc hA.symm π h1
    exact ⟨relabelNet φ π, h5, relabel_allPrims φ π.tree h2, h3, h4⟩

/-- The total number of pairs is the sum over the edges. -/
lemma total_pairs {own : D → P} {T : SimpleGraph P} [Fintype T.edgeSet] {links : Links P} {R : Type} (π : NetProtocol own links R)
    (hπ : OnTree T π) : π.nBell = ∑ e ∈ T.edgeFinset, π.bellOn e := by
  classical
  have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin π.nBell))) (t := T.edgeFinset)
    (f := fun j => s((π.bell j).1.1, (π.bell j).2.1)) (fun j _ => SimpleGraph.mem_edgeFinset.mpr (hπ j))
  rw [card_univ, Fintype.card_fin] at h1
  exact h1

/-- **The minimum total number of Bell pairs** on a tree is the sum of the cut costs of its edges, and one protocol attains the
minima on all edges simultaneously. -/
theorem tree_total {C : PauliList D} (hC : C.Commuting) (own : D → P) {T : SimpleGraph P} [Fintype T.edgeSet] (hT : T.IsTree) :
    IsLeast {m | ∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ π.NoCross ∧ OnTree T π ∧ π.nBell = m}
        (∑ e ∈ T.edgeFinset, chi C.space (sideData T own e)) ∧
      ∃ π : NetProtocol own (some ∅) (Fin C.r → ZMod 2), π.IsExact C ∧ π.NoCross ∧ OnTree T π ∧
        π.nBell = ∑ e ∈ T.edgeFinset, chi C.space (sideData T own e) ∧
        ∀ e ∈ T.edgeSet, π.bellOn e = chi C.space (sideData T own e) := by
  obtain ⟨π, h1, h2, h3, h4⟩ := (tree_iff hC own hT fun e => chi C.space (sideData T own e)).mpr fun e _ => le_rfl
  have h5 : π.nBell = ∑ e ∈ T.edgeFinset, chi C.space (sideData T own e) := by
    rw [total_pairs π h3]
    exact sum_congr rfl fun e he => h4 e (SimpleGraph.mem_edgeFinset.mp he)
  refine ⟨⟨⟨π, h1, h2, h3, h5⟩, ?_⟩, π, h1, h2, h3, h5, h4⟩
  rintro m ⟨π', h1', -, h3', rfl⟩
  rw [total_pairs π' h3']
  exact sum_le_sum fun e he => edge_need hC hT π' h1' h3' e (SimpleGraph.mem_edgeFinset.mp he)

end C3.Tree
