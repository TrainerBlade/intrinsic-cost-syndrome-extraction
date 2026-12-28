import C3.New.LayerWeights
import IntrinsicCost.Main.CountedPreparation

/-!
# How much one branch can do for many regions at once

The bounds of `LayerWeights` hold for all regions of one branch simultaneously, with the same
coefficients.  This file compares the operations on the boundaries of several regions with the
capacity of the layers.

* `wsum_edges_le`, `wsum_edges_eq`: linear relations between edge sets hold for the counts of a
  branch.
* `at_site_le`: a site takes part in at most one operation per layer.
* `weighted_cut`: the weighted cut bound of Lemma S1 for every list of coefficients.
* `kept_le`, `kept_le_prepared`: the capacity of the layers that remain after Lemma 17, without and
  with counted preparation.
-/

namespace C3

open IntrinsicCutCost

section Edges

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- The region given by a Boolean test. -/
def reg [Fintype V] (P : V → Bool) : Finset V := Finset.univ.filter fun v => P v = true

open Classical in
/-- One if the operation acts on the two ends of a pair selected by `E`. -/
noncomputable def val (E : V → V → Bool) (p : QOp V) : ℕ :=
  if ∃ u v, u ≠ v ∧ p.sites = {u, v} ∧ E u v = true then 1 else 0

/-- The number of operations of a layer on pairs selected by `E`. -/
noncomputable def tot {ok : QOp V → Prop} (E : V → V → Bool) (M : GLayer V ok) : ℕ :=
  ∑ i, val E (M.prim i)

/-- The pairs separated by a region. -/
def cutE (P : V → Bool) (u v : V) : Bool := P u ^^ P v

/-- The pairs that contain a site. -/
def atE (w : V) (u v : V) : Bool := decide (u = w) || decide (v = w)

omit [DecidableEq V] in
lemma cutE_symm (P : V → Bool) (u v : V) : cutE P u v = cutE P v u := Bool.xor_comm _ _

lemma atE_symm (w u v : V) : atE w u v = atE w v u := Bool.or_comm _ _

lemma pair_cases {u v a b : V} (h : ({u, v} : Finset V) = {a, b}) (hab : a ≠ b) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have ha : a ∈ ({u, v} : Finset V) := h ▸ Finset.mem_insert_self a _
  have hb : b ∈ ({u, v} : Finset V) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

lemma val_edge {E : V → V → Bool} (hE : ∀ u v, E u v = E v u) {p : QOp V} {u v : V}
    (huv : u ≠ v) (hS : p.sites = {u, v}) : val E p = (E u v).toNat := by
  classical
  unfold val
  cases h : E u v
  · rw [if_neg]
    · rfl
    · rintro ⟨a, b, hab, hS', h'⟩
      rcases pair_cases (hS.symm.trans hS') hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h] at h'
        exact absurd h' (by simp)
      · rw [hE, h] at h'
        exact absurd h' (by simp)
  · rw [if_pos ⟨u, v, huv, hS, h⟩]
    rfl

lemma val_single {E : V → V → Bool} {p : QOp V} (h : p.sites.card = 1) : val E p = 0 := by
  classical
  unfold val
  rw [if_neg]
  rintro ⟨u, v, huv, hS, -⟩
  rw [hS, Finset.card_pair huv] at h
  exact absurd h (by norm_num)

lemma crosses_edge [Fintype V] {P : V → Bool} {p : QOp V} {u v : V} (hS : p.sites = {u, v}) :
    p.Crosses (reg P) ↔ cutE P u v = true := by
  unfold QOp.Crosses cutE reg
  rw [hS]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd h1 h2
    · simp [h1, Bool.eq_false_iff.mpr h2]
    · simp [h1, Bool.eq_false_iff.mpr h2]
    · exact absurd h1 h2
  · intro h
    cases hu : P u <;> cases hv : P v
    · simp [hu, hv] at h
    · exact ⟨v, Or.inr rfl, u, Or.inl rfl, hv, by simp [hu]⟩
    · exact ⟨u, Or.inl rfl, v, Or.inr rfl, hu, by simp [hv]⟩
    · simp [hu, hv] at h

/-- The operations that cross a region are the operations on its boundary. -/
lemma crossIn_reg [Fintype V] (P : V → Bool) (M : GLayer V (HwLocal G)) :
    crossIn (reg P) M = tot (cutE P) M := by
  classical
  unfold crossIn tot
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases M.prim_ok i with h | ⟨u, v, huv, hS⟩
  · rw [val_single h, if_neg]
    exact fun hc => absurd (CheckP10.f1_cross_twoQubit G (reg P) _ (M.prim_ok i) hc)
      (by unfold QOp.IsTwoQubit; omega)
  · rw [val_edge (cutE_symm P) (G.ne_of_adj huv) hS]
    by_cases hc : (M.prim i).Crosses (reg P)
    · rw [if_pos hc, (crosses_edge hS).mp hc]
      rfl
    · rw [if_neg hc, Bool.eq_false_iff.mpr fun h => hc ((crosses_edge hS).mpr h)]
      rfl

/-- A site takes part in at most one two-qubit operation of a layer. -/
lemma at_site_le (w : V) (M : GLayer V (HwLocal G)) : tot (atE w) M ≤ twoIn M := by
  classical
  have hmem : ∀ i, val (atE w) (M.prim i) ≠ 0 → w ∈ (M.prim i).sites ∧ (M.prim i).IsTwoQubit := by
    intro i hi
    unfold val at hi
    split_ifs at hi with h
    · obtain ⟨u, v, huv, hS, h1⟩ := h
      constructor
      · rw [hS]
        unfold atE at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with rfl | rfl <;> simp
      · unfold QOp.IsTwoQubit
        rw [hS, Finset.card_pair huv]
    · exact absurd rfl hi
  by_cases h : ∃ i, val (atE w) (M.prim i) ≠ 0
  · obtain ⟨i, hi⟩ := h
    have h1 : tot (atE w) M = val (atE w) (M.prim i) := by
      unfold tot
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)
      by_contra hne
      exact Finset.disjoint_left.mp (M.disj j i hj) (hmem j hne).1 (hmem i hi).1
    have h2 : twoIn M = 1 := if_pos ⟨i, (hmem i hi).2⟩
    rw [h1, h2]
    unfold val
    split_ifs <;> norm_num
  · push Not at h
    unfold tot
    rw [Finset.sum_eq_zero fun i _ => h i]
    exact Nat.zero_le _

/-- A linear inequality between edge sets holds for the operations of a branch. -/
lemma wsum_edges_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (E : ι → V → V → Bool)
    (F : κ → V → V → Bool) (hE : ∀ i u v, E i u v = E i v u) (hF : ∀ i u v, F i u v = F i v u)
    (h : ∀ u v, G.Adj u v → ∑ i ∈ s, (E i u v).toNat ≤ ∑ k ∈ t, (F k u v).toNat)
    (l : List (GLayer V (HwLocal G))) (c : List ℕ) :
    ∑ i ∈ s, wsum (tot (E i)) l c ≤ ∑ k ∈ t, wsum (tot (F k)) l c := by
  rw [← wsum_sum s (fun i => tot (E i)), ← wsum_sum t (fun k => tot (F k))]
  refine wsum_mono (fun M => ?_) l c
  unfold tot
  rw [Finset.sum_comm, Finset.sum_comm (s := t)]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases M.prim_ok j with h1 | ⟨u, v, huv, hS⟩
  · rw [Finset.sum_eq_zero fun i _ => val_single h1]
    exact Nat.zero_le _
  · have hne := G.ne_of_adj huv
    rw [Finset.sum_congr rfl fun i _ => val_edge (hE i) hne hS,
      Finset.sum_congr rfl fun k _ => val_edge (hF k) hne hS]
    exact h u v huv

/-- A linear relation between edge sets holds for the operations of a branch. -/
lemma wsum_edges_eq {ι κ : Type*} (s : Finset ι) (t : Finset κ) (E : ι → V → V → Bool)
    (F : κ → V → V → Bool) (hE : ∀ i u v, E i u v = E i v u) (hF : ∀ i u v, F i u v = F i v u)
    (h : ∀ u v, G.Adj u v → ∑ i ∈ s, (E i u v).toNat = ∑ k ∈ t, (F k u v).toNat)
    (l : List (GLayer V (HwLocal G))) (c : List ℕ) :
    ∑ i ∈ s, wsum (tot (E i)) l c = ∑ k ∈ t, wsum (tot (F k)) l c :=
  le_antisymm (wsum_edges_le s t E F hE hF (fun u v huv => (h u v huv).le) l c)
    (wsum_edges_le t s F E hF hE (fun u v huv => (h u v huv).ge) l c)

lemma wsum_congr {ok : QOp V → Prop} {f g : GLayer V ok → ℕ} (h : ∀ M, f M = g M)
    (l : List (GLayer V ok)) (c : List ℕ) : wsum f l c = wsum g l c :=
  le_antisymm (wsum_mono (fun M => (h M).le) l c) (wsum_mono (fun M => (h M).ge) l c)

/-- **The weighted cut bound with coefficients.**  `cs` may be any of the coefficient lists of
`LayerWeights`, so the bound holds with all layers, with the last layer omitted, and with the
weights for arbitrary two-qubit operations. -/
theorem weighted_cut [Fintype V] {ι : Type*} [Fintype ι] (P : ι → V → Bool) (w : ι → ℕ)
    (y : V → ℕ) (hfeas : ∀ u v, G.Adj u v → ∑ i, w i * (cutE (P i) u v).toNat ≤ y u + y v)
    (l : List (GLayer V (HwLocal G))) (cs : List ℕ) (χ : ι → ℕ)
    (h : ∀ i, χ i ≤ wsum (crossIn (reg (P i))) l cs) :
    ∑ i, w i * χ i ≤ wsum twoIn l cs * ∑ v, y v := by
  classical
  have h1 : ∀ M : GLayer V (HwLocal G),
      ∑ i, w i * crossIn (reg (P i)) M ≤ (∑ v, y v) * twoIn M := by
    intro M
    by_cases h2 : HasTwo M
    · have e2 : twoIn M = 1 := if_pos h2
      rw [e2, mul_one]
      calc ∑ i, w i * crossIn (reg (P i)) M
          = ∑ j, ∑ i, w i * val (cutE (P i)) (M.prim j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [crossIn_reg, tot, Finset.mul_sum]
        _ ≤ ∑ j, ∑ v ∈ (M.prim j).sites, y v := by
            refine Finset.sum_le_sum fun j _ => ?_
            rcases M.prim_ok j with h3 | ⟨u, v, huv, hS⟩
            · rw [Finset.sum_eq_zero fun i _ => by rw [val_single h3, mul_zero]]
              exact Nat.zero_le _
            · rw [hS, Finset.sum_pair (G.ne_of_adj huv)]
              refine le_trans (le_of_eq ?_) (hfeas u v huv)
              exact Finset.sum_congr rfl fun i _ => by
                rw [val_edge (cutE_symm (P i)) (G.ne_of_adj huv) hS]
        _ = ∑ v ∈ Finset.univ.biUnion (fun j => (M.prim j).sites), y v := by
            rw [Finset.sum_biUnion]
            exact fun i _ j _ hij => M.disj i j hij
        _ ≤ ∑ v, y v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i _
        have : crossIn (reg (P i)) M = 0 := by
          unfold crossIn
          rw [Finset.card_eq_zero]
          exact Finset.filter_eq_empty_iff.mpr fun j _ hj =>
            h2 ⟨j, CheckP10.f1_cross_twoQubit G _ _ (M.prim_ok j) hj⟩
        rw [this, mul_zero]
  calc ∑ i, w i * χ i ≤ ∑ i, w i * wsum (crossIn (reg (P i))) l cs :=
        Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h i)
    _ = wsum (fun M => ∑ i, w i * crossIn (reg (P i)) M) l cs := by
        rw [wsum_sum]
        exact Finset.sum_congr rfl fun i _ => (wsum_const_mul _ _ _ _).symm
    _ ≤ wsum (fun M => (∑ v, y v) * twoIn M) l cs := wsum_mono h1 l cs
    _ = wsum twoIn l cs * ∑ v, y v := by rw [wsum_const_mul, mul_comm]

end Edges

section Capacity

variable {V D : Type} [Fintype V] [DecidableEq V] {pos : D ↪ V} {G : SimpleGraph V} {R : Type}

omit [Fintype V] in
lemma twoIn_le {ok : QOp V → Prop} (M : GLayer V ok) : twoIn M ≤ if 0 < M.m then 1 else 0 := by
  classical
  unfold twoIn
  split_ifs with h3 h4
  · exact le_refl _
  · obtain ⟨i, -⟩ := h3
    exact absurd (Fin.pos i) h4
  · exact Nat.zero_le _
  · exact le_refl _

omit [Fintype V] in
/-- The layers counted by Lemma 17: at most all but one of the nonempty ones. -/
lemma kept_le : ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
    wsum twoIn (layerList t β) (cKept (layerList t β)) ≤ t.layers β - 1
  | GTree.stop _, _ => le_refl _
  | GTree.step M next, ⟨o, _, β⟩ => by
    classical
    have ih := kept_le (next o) β
    have h0 := layers_eq_zero_iff (next o) β
    have h2 := twoIn_le M
    simp only [GTree.layers, layerList, cKept, wsum]
    by_cases h : ∃ M' ∈ layerList (next o) β, 0 < M'.m
    · rw [if_pos h, one_mul]
      have h3 : (next o).layers β ≠ 0 := fun h' => h0.mp h' h
      clear h h0
      omega
    · rw [if_neg h, zero_mul]
      clear h h0
      omega
  | GTree.coin _ _ _ next, ⟨i, β⟩ => kept_le (next i) β

omit [Fintype V] in
/-- An edge with an ancilla qubit cannot be used before that qubit is prepared. -/
lemma no_two_of_data [Fintype D] (hG : AncillaEdges G pos) (M : GLayer V (HwLocal G))
    (h : ∀ i, (M.prim i).IsTwoQubit → (M.prim i).sites ⊆ Finset.univ.map pos) : ¬ HasTwo M := by
  rintro ⟨i, hi⟩
  rcases M.prim_ok i with h1 | ⟨u, v, huv, hS⟩
  · unfold QOp.IsTwoQubit at hi
    omega
  · have h2 := h i hi
    have hu : u ∈ Finset.univ.map pos := h2 (by rw [hS]; simp)
    have hv : v ∈ Finset.univ.map pos := h2 (by rw [hS]; simp)
    obtain ⟨q, -, hq⟩ := Finset.mem_map.mp hu
    obtain ⟨q', -, hq'⟩ := Finset.mem_map.mp hv
    rcases hG u v huv with h3 | h3
    · exact h3 q hq
    · exact h3 q' hq'

/-- With counted preparation the first nonempty layer contains no two-qubit operation either. -/
lemma kept_le_prepared [Fintype D] (hG : AncillaEdges G pos) :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      IntrinsicCost.PreparedFirst t (Finset.univ.map pos) →
      wsum twoIn (layerList t β) (cKept (layerList t β)) ≤ t.layers β - 2
  | GTree.stop _, _, _ => le_refl _
  | GTree.step M next, ⟨o, _, β⟩, hp => by
    classical
    have h2 : twoIn M = 0 := if_neg (no_two_of_data hG M hp.1)
    by_cases hm : 0 < M.m
    · have ih := kept_le (next o) β
      simp only [GTree.layers, layerList, cKept, wsum]
      rw [h2, mul_zero, if_pos hm]
      omega
    · have hS : ∀ S : Finset V, (Finset.univ.map pos : Finset V) ∪ S = Finset.univ.map pos ↔
          S ⊆ Finset.univ.map pos := fun S => Finset.union_eq_left
      have h3 := hp.2 o
      have h4 : (Finset.univ.filter fun v => ∃ i, (M.prim i).sites = {v} ∧
          IntrinsicCost.IsPreparation (M.prim i)) = (∅ : Finset V) :=
        Finset.filter_eq_empty_iff.mpr fun v _ ⟨i, _⟩ => hm (Fin.pos i)
      have h5 : IntrinsicCost.PreparedFirst (next o) (Finset.univ.map pos) := by
        convert h3 using 1
        symm
        rw [hS]
        intro v hv
        obtain ⟨i, _⟩ := (Finset.mem_filter.mp hv).2
        exact absurd (Fin.pos i) hm
      have ih := kept_le_prepared hG (next o) β h5
      simp only [GTree.layers, layerList, cKept, wsum]
      rw [h2, mul_zero, if_neg hm]
      omega
  | GTree.coin _ _ _ next, ⟨i, β⟩, hp => kept_le_prepared hG (next i) β (hp i)

/-- With counted preparation there is one more nonempty layer than layers with a two-qubit
operation. -/
lemma two_lt_layers [Fintype D] (hG : AncillaEdges G pos) :
    ∀ (t : GTree V (HwLocal G) R) (β : t.Traj),
      IntrinsicCost.PreparedFirst t (Finset.univ.map pos) →
      t.layersWith QOp.IsTwoQubit β ≤ t.layers β - 1
  | GTree.stop _, _, _ => le_refl _
  | GTree.step M next, ⟨o, _, β⟩, hp => by
    classical
    have h2 : ¬ ∃ i, (M.prim i).IsTwoQubit := no_two_of_data hG M hp.1
    by_cases hm : 0 < M.m
    · have ih := CheckP10.f1_layersWith_le QOp.IsTwoQubit (next o) β
      simp only [GTree.layersWith, GTree.layers]
      rw [if_neg h2, if_pos hm]
      omega
    · have h3 := hp.2 o
      have h5 : IntrinsicCost.PreparedFirst (next o) (Finset.univ.map pos) := by
        convert h3 using 1
        symm
        rw [Finset.union_eq_left]
        intro v hv
        obtain ⟨i, _⟩ := (Finset.mem_filter.mp hv).2
        exact absurd (Fin.pos i) hm
      have ih := two_lt_layers hG (next o) β h5
      simp only [GTree.layersWith, GTree.layers]
      rw [if_neg h2, if_neg hm]
      omega
  | GTree.coin _ _ _ next, ⟨i, β⟩, hp => two_lt_layers hG (next i) β (hp i)

end Capacity

end C3
