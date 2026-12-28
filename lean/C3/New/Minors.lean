import Definitions.hex_ed.hex_d5.Def_IntrinsicCutCost_Separator

/-!
# The separator theorem of Alon, Seymour and Thomas

`N. Alon, P. Seymour, R. Thomas, A separator theorem for nonplanar graphs, J. Amer. Math. Soc. 3 (1990)`,
Proposition 1.3: a graph with `n` vertices, nonnegative weights and no `K_h` minor has a set `X` of at most
`h^{3/2} √n` vertices such that every connected component of the rest has at most half of the total weight.

The proof below follows the one in that paper.

* `connected_or_cut` (Lemma 2.1 there): for `k` sets of vertices, either a connected set of at most `r` vertices meets all
  of them, or the removal of at most `k n / r` vertices leaves no connected set that meets all of them.
* `Haven`: a choice of a component `β X` of the rest for every small `X`, monotone in `X`.
* `haven_minor`: a haven of order `h^{3/2} √n` forces a `K_h` minor.
* `separator_theorem`: the statement with weights.
* `separators_of_minor`: with the grouping of components (`balanced_split`), every induced subgraph has a separator with at
  most two thirds of the weight on each side, which is `HasWeightedSeparators G (h^{3/2} √N)`.
-/

namespace C3

open IntrinsicCutCost

section Connected

variable {V : Type} {G : SimpleGraph V}

/-- A connected set that meets a set closed under adjacency inside it is contained in that set. -/
lemma absorb {K B : Set V} (hK : (G.induce K).Connected) (hB : (K ∩ B).Nonempty)
    (h : ∀ a ∈ B, ∀ b ∈ K, G.Adj a b → b ∈ B) : K ⊆ B := by
  obtain ⟨u, huK, huB⟩ := hB
  intro v hv
  obtain ⟨p⟩ := hK.preconnected ⟨u, huK⟩ ⟨v, hv⟩
  suffices H : ∀ {x y : K}, (G.induce K).Walk x y → (x : V) ∈ B → (y : V) ∈ B from H p huB
  intro x y p
  induction p with
  | nil => exact id
  | cons h' _ ih => exact fun hx => ih (h _ hx _ (Subtype.prop _) h')

lemma connected_singleton (v : V) : (G.induce ({v} : Set V)).Connected := by
  have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
  exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

lemma connected_insert {K : Set V} (hK : (G.induce K).Connected) {a b : V} (ha : a ∈ K) (h : G.Adj a b) :
    (G.induce (K ∪ {b})).Connected :=
  SimpleGraph.connected_induce_union hK.preconnected (connected_singleton b).preconnected ha rfl h

/-- The connected component of `u` in the graph induced on `S`. -/
def comp (G : SimpleGraph V) (S : Set V) (u : V) : Set V := ⋃₀ {K | K ⊆ S ∧ u ∈ K ∧ (G.induce K).Connected}

lemma comp_subset (S : Set V) (u : V) : comp G S u ⊆ S := Set.sUnion_subset fun _ h => h.1

lemma self_mem_comp {S : Set V} {u : V} (hu : u ∈ S) : u ∈ comp G S u :=
  Set.mem_sUnion.mpr ⟨{u}, ⟨Set.singleton_subset_iff.mpr hu, rfl, connected_singleton u⟩, rfl⟩

lemma comp_connected {S : Set V} {u : V} (hu : u ∈ S) : (G.induce (comp G S u)).Connected :=
  SimpleGraph.induce_sUnion_connected_of_pairwise_not_disjoint
    ⟨{u}, Set.singleton_subset_iff.mpr hu, rfl, connected_singleton u⟩ (fun hs ht => ⟨u, hs.2.1, ht.2.1⟩) fun hs => hs.2.2

lemma subset_comp {S K : Set V} {u : V} (hu : u ∈ S) (hK : K ⊆ S) (hc : (G.induce K).Connected)
    (h : (K ∩ comp G S u).Nonempty) : K ⊆ comp G S u := by
  have h1 : (G.induce (K ∪ comp G S u)).Connected :=
    SimpleGraph.induce_union_connected hc.preconnected (comp_connected hu).preconnected h
  exact fun x hx => Set.mem_sUnion.mpr
    ⟨K ∪ comp G S u, ⟨Set.union_subset hK (comp_subset S u), Or.inr (self_mem_comp hu), h1⟩, Or.inl hx⟩

lemma comp_closed {S : Set V} {u a b : V} (hu : u ∈ S) (ha : a ∈ comp G S u) (hb : b ∈ S) (h : G.Adj a b) :
    b ∈ comp G S u :=
  Set.mem_sUnion.mpr ⟨comp G S u ∪ {b}, ⟨Set.union_subset (comp_subset S u) (Set.singleton_subset_iff.mpr hb),
    Or.inl (self_mem_comp hu), connected_insert (comp_connected hu) ha h⟩, Or.inr rfl⟩

/-! ### A connected set that meets all sets, or a small cut -/

/-- `Rch G S A n i v`: the vertex `v` is reached from `A 0` with at most `n` vertices of `S` after a visit of
`A 0, …, A i`. -/
inductive Rch (G : SimpleGraph V) (S : Set V) (A : ℕ → Set V) : ℕ → ℕ → V → Prop
  | start {v : V} : v ∈ S → v ∈ A 0 → Rch G S A 1 0 v
  | step {n i : ℕ} {u v : V} : Rch G S A n i u → G.Adj u v → v ∈ S → Rch G S A (n + 1) i v
  | up {n i : ℕ} {v : V} : Rch G S A n i v → v ∈ A (i + 1) → Rch G S A n (i + 1) v
  | mono {n i : ℕ} {v : V} : Rch G S A n i v → Rch G S A (n + 1) i v

lemma Rch.pos {S : Set V} {A : ℕ → Set V} {n i : ℕ} {v : V} (h : Rch G S A n i v) : 0 < n := by
  induction h with
  | start _ _ => exact Nat.one_pos
  | step _ _ _ _ => exact Nat.succ_pos _
  | up _ _ ih => exact ih
  | mono _ _ => exact Nat.succ_pos _

lemma Rch.mem {S : Set V} {A : ℕ → Set V} {n i : ℕ} {v : V} (h : Rch G S A n i v) : v ∈ S := by
  induction h with
  | start h _ => exact h
  | step _ _ h _ => exact h
  | up _ _ ih => exact ih
  | mono _ ih => exact ih

lemma Rch.le {S : Set V} {A : ℕ → Set V} {n m i : ℕ} {v : V} (h : Rch G S A n i v) (hm : n ≤ m) : Rch G S A m i v := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih.mono

lemma Rch.exists_set [DecidableEq V] {S : Set V} {A : ℕ → Set V} {n i : ℕ} {v : V} (h : Rch G S A n i v) :
    ∃ T : Finset V, (T : Set V) ⊆ S ∧ (G.induce (T : Set V)).Connected ∧ T.card ≤ n ∧ v ∈ T ∧
      ∀ j ≤ i, ∃ a ∈ T, a ∈ A j := by
  induction h with
  | @start v h1 h2 =>
    refine ⟨{v}, by simpa using h1, by rw [Finset.coe_singleton]; exact connected_singleton v, by simp,
      Finset.mem_singleton_self v, fun j hj => ⟨v, Finset.mem_singleton_self v, ?_⟩⟩
    rwa [Nat.le_zero.mp hj]
  | @step n i u v _ h1 h2 ih =>
    obtain ⟨T, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨insert v T, ?_, ?_, (Finset.card_insert_le v T).trans (by omega), Finset.mem_insert_self v T, fun j hj => ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset h2 h3
    · rw [Finset.coe_insert, ← Set.union_singleton]
      exact connected_insert h4 (Finset.mem_coe.mpr h6) h1
    · obtain ⟨a, h8, h9⟩ := h7 j hj
      exact ⟨a, Finset.mem_insert_of_mem h8, h9⟩
  | @up n i v _ h1 ih =>
    obtain ⟨T, h3, h4, h5, h6, h7⟩ := ih
    refine ⟨T, h3, h4, h5, h6, fun j hj => ?_⟩
    rcases Nat.lt_or_ge i j with h8 | h8
    · obtain rfl : j = i + 1 := by omega
      exact ⟨v, h6, h1⟩
    · exact h7 j h8
  | mono _ ih =>
    obtain ⟨T, h3, h4, h5, h6, h7⟩ := ih
    exact ⟨T, h3, h4, by omega, h6, h7⟩

end Connected

section Cut

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- The lemma for a sequence of `k + 1` sets. -/
lemma connected_or_cut_seq (S : Finset V) (A : ℕ → Set V) (k : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    (∃ T ⊆ S, (G.induce (T : Set V)).Connected ∧ (T.card : ℝ) ≤ r ∧ ∀ j ≤ k, ∃ a ∈ T, a ∈ A j) ∨
    ∃ Z ⊆ S, (Z.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * S.card / r ∧
      ∀ F ⊆ S \ Z, (G.induce (F : Set V)).Connected → ∃ j ≤ k, ∀ a ∈ F, a ∉ A j := by
  classical
  by_cases h : ∃ v, Rch G S A ⌊r⌋₊ k v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨T, h1, h2, h3, -, h5⟩ := hv.exists_set
    exact Or.inl ⟨T, Finset.coe_subset.mp h1, h2, (Nat.cast_le.mpr h3).trans (Nat.floor_le (by linarith)), h5⟩
  right
  have hr0 : (0 : ℝ) < r := by linarith
  let Z : ℕ → Finset (ℕ × V) := fun j => (Finset.range (k + 1) ×ˢ S).filter fun x =>
    Rch G S A (j + 1) x.1 x.2 ∧ ¬ Rch G S A j x.1 x.2
  have hdis : ((Finset.range ⌈r⌉₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint Z := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hy
    have hx := (Finset.mem_filter.mp hx).2
    have hy := (Finset.mem_filter.mp hy).2
    rcases Nat.lt_or_gt_of_ne hab with h1 | h1
    · exact hy.2 (hx.1.le h1)
    · exact hx.2 (hy.1.le h1)
  have hsum : ∑ j ∈ Finset.range ⌈r⌉₊, (Z j).card ≤ (k + 1) * S.card := by
    rw [← Finset.card_biUnion hdis]
    refine (Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ _)).trans ?_
    rw [Finset.card_product, Finset.card_range]
  have hne : (Finset.range ⌈r⌉₊).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ceil_pos.mpr hr0).ne'
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ Finset.range ⌈r⌉₊, ⌈r⌉₊ * (Z j).card ≤ (k + 1) * S.card := by
    by_contra h1
    push Not at h1
    have h2 := Finset.sum_lt_sum_of_nonempty hne h1
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at h2
    exact absurd (Nat.mul_le_mul_left ⌈r⌉₊ hsum) (not_le.mpr h2)
  refine ⟨(Z j).image Prod.snd, ?_, ?_, fun F hF hc => ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  · rw [le_div_iff₀ hr0]
    have h1 : (((Z j).image Prod.snd).card : ℝ) ≤ (Z j).card := Nat.cast_le.mpr Finset.card_image_le
    have h2 : ((⌈r⌉₊ * (Z j).card : ℕ) : ℝ) ≤ (((k + 1) * S.card : ℕ) : ℝ) := Nat.cast_le.mpr hj'
    push_cast at h2 ⊢
    have h3 : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have h4 : (0 : ℝ) ≤ (Z j).card := Nat.cast_nonneg _
    nlinarith
  · by_contra h1
    push Not at h1
    have hFS : ∀ v ∈ F, v ∈ S := fun v hv => (Finset.mem_sdiff.mp (hF hv)).1
    have hout : ∀ i ≤ k, ∀ v ∈ F, Rch G S A (j + 1) i v → Rch G S A j i v := by
      intro i hi v hv h2
      by_contra h3
      refine (Finset.mem_sdiff.mp (hF hv)).2 (Finset.mem_image.mpr ⟨(i, v), Finset.mem_filter.mpr ⟨?_, h2, h3⟩, rfl⟩)
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hFS v hv⟩
    have hall : ∀ i ≤ k, ∀ v ∈ F, Rch G S A j i v := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨a, ha, ha'⟩ := h1 0 (Nat.zero_le k)
        have h2 : Rch G S A j 0 a := hout 0 (Nat.zero_le k) a ha ((Rch.start (hFS a ha) ha').le (by omega))
        exact absorb (B := {v | Rch G S A j 0 v}) hc ⟨a, ha, h2⟩ fun x hx y hy hxy =>
          hout 0 (Nat.zero_le k) y hy (Rch.step (u := x) hx hxy (hFS y hy))
      | succ i ih =>
        intro hi
        obtain ⟨a, ha, ha'⟩ := h1 (i + 1) hi
        have h2 : Rch G S A j (i + 1) a := (ih (by omega) a ha).up ha'
        exact absorb (B := {v | Rch G S A j (i + 1) v}) hc ⟨a, ha, h2⟩ fun x hx y hy hxy =>
          hout (i + 1) hi y hy (Rch.step (u := x) hx hxy (hFS y hy))
    obtain ⟨a, ha, -⟩ := h1 k le_rfl
    refine h ⟨a, (hall k le_rfl a ha).le ?_⟩
    rw [Nat.le_floor_iff hr0.le]
    have h5 : (j : ℝ) < r := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
    exact h5.le

/-- **Lemma 2.1 of Alon, Seymour and Thomas** for a finite family of sets. -/
theorem connected_or_cut {ι : Type} (S : Finset V) (hS : S.Nonempty) (I : Finset ι) (A : ι → Set V) (r : ℝ) (hr : 1 ≤ r) :
    (∃ T ⊆ S, (G.induce (T : Set V)).Connected ∧ (T.card : ℝ) ≤ r ∧ ∀ i ∈ I, ∃ a ∈ T, a ∈ A i) ∨
    ∃ Z ⊆ S, (Z.card : ℝ) ≤ (I.card : ℝ) * S.card / r ∧
      ∀ F ⊆ S \ Z, (G.induce (F : Set V)).Connected → ∃ i ∈ I, ∀ a ∈ F, a ∉ A i := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hI
  · obtain ⟨v, hv⟩ := hS
    refine Or.inl ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, by simpa using hr, fun i hi => by simp at hi⟩
    rw [Finset.coe_singleton]
    exact connected_singleton v
  · obtain ⟨k, hk⟩ : ∃ k, I.card = k + 1 := ⟨I.card - 1, by have := Finset.card_pos.mpr hI; omega⟩
    let e : I ≃ Fin (k + 1) := I.equivFinOfCardEq hk
    let B : ℕ → Set V := fun j => if h : j < k + 1 then A (e.symm ⟨j, h⟩) else ∅
    have hB : ∀ i : I, B (e i) = A i := fun i => by
      simp only [B, (e i).2, dif_pos, Fin.eta, Equiv.symm_apply_apply]
    rcases connected_or_cut_seq (G := G) S B k r hr with ⟨T, h1, h2, h3, h4⟩ | ⟨Z, h1, h2, h3⟩
    · refine Or.inl ⟨T, h1, h2, h3, fun i hi => ?_⟩
      obtain ⟨a, h5, h6⟩ := h4 (e ⟨i, hi⟩) (Nat.lt_succ_iff.mp (e ⟨i, hi⟩).2)
      exact ⟨a, h5, by rwa [hB] at h6⟩
    · refine Or.inr ⟨Z, h1, by rw [hk]; exact h2, fun F hF hc => ?_⟩
      obtain ⟨j, h5, h6⟩ := h3 F hF hc
      refine ⟨e.symm ⟨j, by omega⟩, (e.symm ⟨j, by omega⟩).2, fun a ha h7 => h6 a ha ?_⟩
      have h8 := hB (e.symm ⟨j, by omega⟩)
      rw [Equiv.apply_symm_apply] at h8
      rw [show B j = _ from h8]
      exact h7

end Cut

section Haven

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A haven of order `k`: for every set `X` of at most `k` vertices a connected component `β X` of the rest, such that
`β Y ⊆ β X` for `X ⊆ Y`. -/
structure Haven (G : SimpleGraph V) (k : ℝ) where
  /-- The component of the rest. -/
  β : Finset V → Finset V
  disj : ∀ X : Finset V, (X.card : ℝ) ≤ k → Disjoint (β X) X
  conn : ∀ X : Finset V, (X.card : ℝ) ≤ k → (G.induce (β X : Set V)).Connected
  closed : ∀ X : Finset V, (X.card : ℝ) ≤ k → ∀ a ∈ β X, ∀ b, G.Adj a b → b ∉ X → b ∈ β X
  anti : ∀ X Y : Finset V, X ⊆ Y → (Y.card : ℝ) ≤ k → β Y ⊆ β X

/-- The state of the search for a minor: disjoint connected sets, pairwise joined by an edge, that avoid the component `β X`,
and at most `r` vertices of `X` in each. -/
structure Covey (G : SimpleGraph V) {k : ℝ} (H : Haven G k) (r : ℝ) (𝒞 : Finset (Finset V)) (X : Finset V) : Prop where
  conn : ∀ C ∈ 𝒞, (G.induce (C : Set V)).Connected
  disj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → Disjoint C C'
  adj : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∃ u ∈ C, ∃ v ∈ C', G.Adj u v
  cover : ∀ x ∈ X, ∃ C ∈ 𝒞, x ∈ C
  small : ∀ C ∈ 𝒞, ((X ∩ C).card : ℝ) ≤ r
  avoid : ∀ C ∈ 𝒞, Disjoint C (H.β X)

omit [Fintype V] in
lemma Covey.card_le {k r : ℝ} {H : Haven G k} {𝒞 : Finset (Finset V)} {X : Finset V} (h : Covey G H r 𝒞 X) :
    (X.card : ℝ) ≤ 𝒞.card * r := by
  have h1 : X ⊆ 𝒞.biUnion fun C => X ∩ C := fun x hx => by
    obtain ⟨C, hC, hx'⟩ := h.cover x hx
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩
  calc (X.card : ℝ) ≤ ((𝒞.biUnion fun C => X ∩ C).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h1)
    _ ≤ ((∑ C ∈ 𝒞, (X ∩ C).card : ℕ) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
    _ = ∑ C ∈ 𝒞, ((X ∩ C).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _C ∈ 𝒞, r := Finset.sum_le_sum h.small
    _ = 𝒞.card * r := by rw [Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] in
lemma Covey.minor {k r : ℝ} {H : Haven G k} {𝒞 : Finset (Finset V)} {X : Finset V} (h : Covey G H r 𝒞 X) {n : ℕ}
    (hn : n ≤ 𝒞.card) : HasCliqueMinor G n := by
  let e : Fin 𝒞.card ≃ 𝒞 := 𝒞.equivFin.symm
  let f : Fin n → 𝒞 := fun i => e (Fin.castLE hn i)
  have hf : Function.Injective f := e.injective.comp (Fin.castLE_injective hn)
  have hne : ∀ i j, i ≠ j → ((f i : Finset V)) ≠ f j := fun i j hij h' => hij (hf (Subtype.ext h'))
  refine ⟨fun i => f i, fun i => ⟨?_, h.conn _ (f i).2⟩, fun i j hij => h.disj _ (f i).2 _ (f j).2 (hne i j hij),
    fun i j hij => h.adj _ (f i).2 _ (f j).2 (hne i j hij)⟩
  obtain ⟨⟨x, hx⟩⟩ := (h.conn _ (f i).2).nonempty
  exact ⟨x, hx⟩

/-- **A haven of order `h r` with `h N ≤ r²` forces a `K_h` minor.** -/
theorem haven_minor (h : ℕ) (hh : 1 ≤ h) (r : ℝ) (hr : 1 ≤ r) (hN : (h : ℝ) * Fintype.card V ≤ r * r)
    (H : Haven G (h * r)) : HasCliqueMinor G h := by
  classical
  by_contra hG
  have hr0 : (0 : ℝ) < r := by linarith
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  suffices main : ∀ m : ℕ, ∀ (𝒞 : Finset (Finset V)) (X : Finset V), Covey G H r 𝒞 X →
      𝒞.card + X.card + 3 * (H.β X).card = m → False by
    refine main _ ∅ ∅ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ rfl <;> simp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro 𝒞 X hP hm
  have hcard : (𝒞.card : ℝ) + 1 ≤ h := by
    have h1 : 𝒞.card < h := by
      by_contra h2
      exact hG (hP.minor (not_lt.mp h2))
    exact_mod_cast h1
  have hXr : (X.card : ℝ) + r ≤ h * r := by
    have := hP.card_le
    nlinarith
  have hX : (X.card : ℝ) ≤ h * r := by linarith
  have hB := H.disj X hX
  have hne : (H.β X).Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := (H.conn X hX).nonempty
    exact ⟨x, hx⟩
  let A : Finset V → Set V := fun C => {v | v ∈ H.β X ∧ ∃ u ∈ C, G.Adj u v}
  -- every member of the covey has a neighbour in `β X`
  have hA : ∀ C ∈ 𝒞, ∃ v, v ∈ A C := by
    intro C hC
    by_contra h1
    push Not at h1
    have h2 : ((X \ C).card : ℝ) ≤ h * r := (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hX
    have h3 : H.β (X \ C) = H.β X := by
      refine Finset.Subset.antisymm (Finset.coe_subset.mp (absorb (H.conn _ h2) ?_ fun a ha b hb hab => ?_))
        (H.anti _ _ Finset.sdiff_subset hX)
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, H.anti _ _ Finset.sdiff_subset hX hx, hx⟩
      · refine H.closed X hX a ha b hab fun hbX => ?_
        have h4 : b ∉ X \ C := Finset.disjoint_left.mp (H.disj _ h2) hb
        have h5 : b ∈ C := by
          by_contra h6
          exact h4 (Finset.mem_sdiff.mpr ⟨hbX, h6⟩)
        exact h1 a ⟨ha, b, h5, hab.symm⟩
    refine ih _ ?_ (𝒞.erase C) (X \ C) ⟨fun D hD => hP.conn D (Finset.mem_of_mem_erase hD),
      fun D hD D' hD' => hP.disj D (Finset.mem_of_mem_erase hD) D' (Finset.mem_of_mem_erase hD'),
      fun D hD D' hD' => hP.adj D (Finset.mem_of_mem_erase hD) D' (Finset.mem_of_mem_erase hD'),
      fun x hx => ?_, fun D hD => ?_, fun D hD => ?_⟩ rfl
    · rw [h3]
      have h6 := Finset.card_erase_add_one hC
      have h7 : (X \ C).card ≤ X.card := Finset.card_le_card Finset.sdiff_subset
      omega
    · obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨D, hD, hxD⟩ := hP.cover x hx
      exact ⟨D, Finset.mem_erase.mpr ⟨fun h8 => hx' (h8 ▸ hxD), hD⟩, hxD⟩
    · refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hP.small D (Finset.mem_of_mem_erase hD))
      exact Finset.inter_subset_inter_right Finset.sdiff_subset
    · rw [h3]
      exact hP.avoid D (Finset.mem_of_mem_erase hD)
  rcases connected_or_cut (G := G) (H.β X) hne 𝒞 A r hr with ⟨T, hT1, hT2, hT3, hT4⟩ | ⟨Z, hZ1, hZ2, hZ3⟩
  · -- a new member of the covey
    have hTne : T.Nonempty := by
      obtain ⟨⟨x, hx⟩⟩ := hT2.nonempty
      exact ⟨x, hx⟩
    have hTC : ∀ C ∈ 𝒞, Disjoint C T := fun C hC => (hP.avoid C hC).mono_right hT1
    have hnot : T ∉ 𝒞 := fun h1 => by
      obtain ⟨x, hx⟩ := hTne
      exact Finset.disjoint_left.mp (hTC T h1) hx hx
    have h1 : ((X ∪ T).card : ℝ) ≤ h * r := by
      have h2 : ((X ∪ T).card : ℝ) ≤ X.card + T.card := by exact_mod_cast Finset.card_union_le X T
      linarith
    have h2 : H.β (X ∪ T) ⊆ H.β X \ T := fun x hx => Finset.mem_sdiff.mpr
      ⟨H.anti _ _ Finset.subset_union_left h1 hx, fun h3 =>
        Finset.disjoint_left.mp (H.disj _ h1) hx (Finset.mem_union_right _ h3)⟩
    refine ih _ ?_ (insert T 𝒞) (X ∪ T) ⟨fun D hD => ?_, fun D hD D' hD' hDD => ?_, fun D hD D' hD' hDD => ?_, fun x hx => ?_,
      fun D hD => ?_, fun D hD => ?_⟩ rfl
    · rw [Finset.card_insert_of_notMem hnot]
      have h3 := Finset.card_le_card h2
      rw [Finset.card_sdiff_of_subset hT1] at h3
      have h4 := Finset.card_le_card hT1
      have h5 := Finset.card_union_le X T
      have h6 := hTne.card_pos
      omega
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hT2
      · exact hP.conn D hD
    · rcases Finset.mem_insert.mp hD with rfl | h7 <;> rcases Finset.mem_insert.mp hD' with rfl | h8
      · exact absurd rfl hDD
      · exact (hTC D' h8).symm
      · exact hTC D h7
      · exact hP.disj D h7 D' h8 hDD
    · rcases Finset.mem_insert.mp hD with rfl | h7 <;> rcases Finset.mem_insert.mp hD' with rfl | h8
      · exact absurd rfl hDD
      · obtain ⟨a, h9, -, u, h10, h11⟩ := hT4 D' h8
        exact ⟨a, h9, u, h10, h11.symm⟩
      · obtain ⟨a, h9, -, u, h10, h11⟩ := hT4 D h7
        exact ⟨u, h10, a, h9, h11⟩
      · exact hP.adj D h7 D' h8 hDD
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨D, hD, h7⟩ := hP.cover x hx
        exact ⟨D, Finset.mem_insert_of_mem hD, h7⟩
      · exact ⟨T, Finset.mem_insert_self _ _, hx⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hT3
      · refine (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)).trans (hP.small D hD)
        obtain ⟨h7, h8⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp h7 with h7 | h7
        · exact Finset.mem_inter.mpr ⟨h7, h8⟩
        · exact absurd h7 (Finset.disjoint_left.mp (hTC D hD) h8)
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact Finset.disjoint_left.mpr fun x h7 h8 => (Finset.mem_sdiff.mp (h2 h8)).2 h7
      · exact (hP.avoid D hD).mono_right (h2.trans Finset.sdiff_subset)
  · -- a small cut that separates one member from the component
    have hZr : (Z.card : ℝ) ≤ r := by
      refine hZ2.trans ?_
      rw [div_le_iff₀ hr0]
      have h1 : ((H.β X).card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
      have h2 : (𝒞.card : ℝ) ≤ h := by linarith
      have h3 : (0 : ℝ) ≤ (H.β X).card := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ 𝒞.card := Nat.cast_nonneg _
      calc (𝒞.card : ℝ) * (H.β X).card ≤ h * Fintype.card V := mul_le_mul h2 h1 h3 (by linarith)
        _ ≤ r * r := hN
    have hY : ((X ∪ Z).card : ℝ) ≤ h * r := by
      have h2 : ((X ∪ Z).card : ℝ) ≤ X.card + Z.card := by exact_mod_cast Finset.card_union_le X Z
      linarith
    have hYX : H.β (X ∪ Z) ⊆ H.β X := H.anti _ _ Finset.subset_union_left hY
    have hYne : (H.β (X ∪ Z)).Nonempty := by
      obtain ⟨⟨x, hx⟩⟩ := (H.conn _ hY).nonempty
      exact ⟨x, hx⟩
    obtain ⟨C, hC, hCY⟩ := hZ3 (H.β (X ∪ Z)) (fun x hx => Finset.mem_sdiff.mpr ⟨hYX hx, fun h3 =>
      Finset.disjoint_left.mp (H.disj _ hY) hx (Finset.mem_union_right _ h3)⟩) (H.conn _ hY)
    have hCne : ∃ u, u ∈ C := by
      obtain ⟨⟨x, hx⟩⟩ := (hP.conn C hC).nonempty
      exact ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hCne
    have hCβ := hP.avoid C hC
    -- the member grows by the parts of `β X` that it reaches without entering `β (X ∪ Z)`
    let S : Set V := (C : Set V) ∪ ((H.β X : Set V) \ (H.β (X ∪ Z) : Set V))
    have huS : u ∈ S := Or.inl hu
    let K : Finset V := Finset.univ.filter fun v => v ∈ comp G S u
    have hKmem : ∀ v, v ∈ K ↔ v ∈ comp G S u := fun v => by simp [K]
    have hKc : (K : Set V) = comp G S u := Set.ext fun v => by rw [Finset.mem_coe, hKmem]
    have hKconn : (G.induce (K : Set V)).Connected := by
      rw [hKc]
      exact comp_connected huS
    have hKS : ∀ v ∈ K, v ∈ S := fun v hv => comp_subset S u ((hKmem v).mp hv)
    have hCK : C ⊆ K := by
      rw [← Finset.coe_subset, hKc]
      exact subset_comp huS (fun x hx => Or.inl hx) (hP.conn C hC) ⟨u, hu, self_mem_comp huS⟩
    have hKcl : ∀ a ∈ K, ∀ b ∈ S, G.Adj a b → b ∈ K := fun a ha b hb hab =>
      (hKmem b).mpr (comp_closed huS ((hKmem a).mp ha) hb hab)
    have hKY : ∀ v ∈ K, v ∉ H.β (X ∪ Z) := fun v hv h3 => by
      rcases hKS v hv with h4 | h4
      · exact Finset.disjoint_left.mp hCβ h4 (hYX h3)
      · exact h4.2 h3
    let X' : Finset V := X \ C ∪ Z ∩ K
    have hX'Y : X' ⊆ X ∪ Z := Finset.union_subset_union Finset.sdiff_subset Finset.inter_subset_left
    have hX' : (X'.card : ℝ) ≤ h * r := (Nat.cast_le.mpr (Finset.card_le_card hX'Y)).trans hY
    have hY' : H.β (X ∪ Z) ⊆ H.β X' := H.anti _ _ hX'Y hY
    have hnew : H.β X' ⊆ H.β X \ K := by
      refine Finset.coe_subset.mp (absorb (H.conn _ hX') ?_ fun a ha b hb hab => ?_)
      · obtain ⟨x, hx⟩ := hYne
        exact ⟨x, hY' hx, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hYX hx, fun h3 => hKY x h3 hx⟩)⟩
      · obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
        have hb' : b ∉ X' := Finset.disjoint_left.mp (H.disj _ hX') hb
        have hbX : b ∉ X := fun h3 => by
          have h4 : b ∈ C := by
            by_contra h5
            exact hb' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h3, h5⟩))
          have h5 : a ∉ H.β (X ∪ Z) := fun h6 => hCY a h6 ⟨ha1, b, h4, hab.symm⟩
          exact ha2 (hKcl b (hCK h4) a (Or.inr ⟨ha1, h5⟩) hab.symm)
        have hbβ : b ∈ H.β X := H.closed X hX a ha1 b hab hbX
        refine Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hbβ, fun h3 => ?_⟩)
        have h4 : a ∈ H.β (X ∪ Z) := by
          by_contra h5
          exact ha2 (hKcl b h3 a (Or.inr ⟨ha1, h5⟩) hab.symm)
        have h5 : b ∈ X ∪ Z := by
          by_contra h6
          exact hKY b h3 (H.closed _ hY a h4 b hab h6)
        rcases Finset.mem_union.mp h5 with h5 | h5
        · exact hbX h5
        · exact hb' (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h5, h3⟩))
    -- the bound decreases
    have hZX : ∀ z ∈ Z, z ∉ X := fun z hz => Finset.disjoint_left.mp hB (hZ1 hz)
    have hKD : ∀ D ∈ 𝒞, D ≠ C → Disjoint K D := fun D hD hDC => Finset.disjoint_left.mpr fun x h3 h4 => by
      rcases hKS x h3 with h5 | h5
      · exact Finset.disjoint_left.mp (hP.disj D hD C hC hDC) h4 h5
      · exact Finset.disjoint_left.mp (hP.avoid D hD) h4 h5.1
    refine ih _ ?_ (insert K (𝒞.erase C)) X' ⟨fun D hD => ?_, fun D hD D' hD' hDD => ?_, fun D hD D' hD' hDD => ?_,
      fun x hx => ?_, fun D hD => ?_, fun D hD => ?_⟩ rfl
    · have h1 : (insert K (𝒞.erase C)).card ≤ 𝒞.card := by
        refine (Finset.card_insert_le _ _).trans ?_
        rw [Finset.card_erase_add_one hC]
      have h2 : X'.card ≤ X.card + (H.β X ∩ K).card := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset) ?_)
        exact Finset.card_le_card (Finset.inter_subset_inter_right hZ1)
      have h3 : (H.β X').card + (H.β X ∩ K).card ≤ (H.β X).card := by
        have h4 := Finset.card_le_card hnew
        have h5 := Finset.card_sdiff_add_card_inter (H.β X) K
        omega
      have h4 : 0 < (H.β X ∩ K).card := by
        obtain ⟨a, h5, w, h6, h7⟩ := hA C hC
        refine Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨h5, hKcl w (hCK h6) a (Or.inr ⟨h5, fun h8 => ?_⟩) h7⟩⟩
        exact hCY a h8 ⟨h5, w, h6, h7⟩
      omega
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact hKconn
      · exact hP.conn D (Finset.mem_of_mem_erase hD)
    · rcases Finset.mem_insert.mp hD with rfl | hD <;> rcases Finset.mem_insert.mp hD' with rfl | hD'
      · exact absurd rfl hDD
      · exact hKD D' (Finset.mem_of_mem_erase hD') (Finset.ne_of_mem_erase hD')
      · exact (hKD D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD)).symm
      · exact hP.disj D (Finset.mem_of_mem_erase hD) D' (Finset.mem_of_mem_erase hD') hDD
    · rcases Finset.mem_insert.mp hD with rfl | hD <;> rcases Finset.mem_insert.mp hD' with rfl | hD'
      · exact absurd rfl hDD
      · obtain ⟨a, h7, b, h8, h9⟩ := hP.adj C hC D' (Finset.mem_of_mem_erase hD') (Finset.ne_of_mem_erase hD').symm
        exact ⟨a, hCK h7, b, h8, h9⟩
      · obtain ⟨a, h7, b, h8, h9⟩ := hP.adj D (Finset.mem_of_mem_erase hD) C hC (Finset.ne_of_mem_erase hD)
        exact ⟨a, h7, b, hCK h8, h9⟩
      · exact hP.adj D (Finset.mem_of_mem_erase hD) D' (Finset.mem_of_mem_erase hD') hDD
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨h7, h8⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨D, hD, h9⟩ := hP.cover x h7
        exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h10 => h8 (h10 ▸ h9), hD⟩), h9⟩
      · exact ⟨K, Finset.mem_insert_self _ _, (Finset.mem_inter.mp hx).2⟩
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · refine (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)).trans hZr
        obtain ⟨h7, h8⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp h7 with h7 | h7
        · obtain ⟨h9, h10⟩ := Finset.mem_sdiff.mp h7
          rcases hKS x h8 with h11 | h11
          · exact absurd h11 h10
          · exact absurd h9 (Finset.disjoint_left.mp hB h11.1)
        · exact (Finset.mem_inter.mp h7).1
      · refine (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)).trans (hP.small D (Finset.mem_of_mem_erase hD))
        obtain ⟨h7, h8⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp h7 with h7 | h7
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h7).1, h8⟩
        · exact absurd (Finset.mem_inter.mp h7).2 (Finset.disjoint_right.mp
            (hKD D (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD)) h8)
    · rcases Finset.mem_insert.mp hD with rfl | hD
      · exact Finset.disjoint_left.mpr fun x h7 h8 => (Finset.mem_sdiff.mp (hnew h8)).2 h7
      · exact (hP.avoid D (Finset.mem_of_mem_erase hD)).mono_right (hnew.trans Finset.sdiff_subset)

/-! ### Weights -/

/-- **The separator theorem of Alon, Seymour and Thomas**: `K_h` is not a minor, `n` vertices, nonnegative weights.  Then some
set of at most `h^{3/2} √n` vertices meets every connected set with more than half of the total weight. -/
theorem separator_theorem (G : SimpleGraph V) (h : ℕ) (hG : ¬ HasCliqueMinor G h) (wt : V → ℝ) (hwt : ∀ v, 0 ≤ wt v) :
    ∃ X : Finset V, (X.card : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V) ∧
      ∀ K : Finset V, Disjoint K X → (G.induce (K : Set V)).Connected → ∑ v ∈ K, wt v ≤ (∑ v, wt v) / 2 := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨∅, by rw [h0]; simp, fun K _ hK => ?_⟩
    obtain ⟨⟨x, _⟩⟩ := hK.nonempty
    exact isEmptyElim x
  have hh : 1 ≤ h := by
    by_contra h1
    obtain rfl : h = 0 := by omega
    exact hG ⟨fun i => ∅, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  set r : ℝ := Real.sqrt h * Real.sqrt (Fintype.card V) with hr
  have hrr : r * r = h * Fintype.card V := by
    rw [hr, mul_mul_mul_comm, Real.mul_self_sqrt hh0, Real.mul_self_sqrt hn0]
  have hk : (h : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V) = h * r := by
    rw [hr, ← mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by exact_mod_cast hh), Real.rpow_one]
  have hr1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ Real.sqrt h := Real.one_le_sqrt.mpr (by exact_mod_cast hh)
    have h2 : (1 : ℝ) ≤ Real.sqrt (Fintype.card V) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    nlinarith
  rw [hk]
  by_contra hno
  push Not at hno
  -- the heavy component of the rest
  have hheavy : ∀ X : Finset V, (X.card : ℝ) ≤ h * r → ∃ K : Finset V, Disjoint K X ∧ (G.induce (K : Set V)).Connected ∧
      (∑ v, wt v) / 2 < ∑ v ∈ K, wt v ∧ ∀ a ∈ K, ∀ b, G.Adj a b → b ∉ X → b ∈ K := by
    intro X hX
    obtain ⟨K₀, h1, h2, h3⟩ := hno X hX
    obtain ⟨⟨u, hu⟩⟩ := h2.nonempty
    have hu' : u ∈ ((X : Set V)ᶜ) := fun h4 => Finset.disjoint_left.mp h1 hu h4
    let K : Finset V := Finset.univ.filter fun v => v ∈ comp G ((X : Set V)ᶜ) u
    have hK : ∀ v, v ∈ K ↔ v ∈ comp G ((X : Set V)ᶜ) u := fun v => by simp [K]
    have hKc : (K : Set V) = comp G ((X : Set V)ᶜ) u := Set.ext fun v => by rw [Finset.mem_coe, hK]
    refine ⟨K, Finset.disjoint_left.mpr fun v hv h4 => comp_subset _ u ((hK v).mp hv) h4, ?_, ?_, fun a ha b hab hb =>
      (hK b).mpr (comp_closed hu' ((hK a).mp ha) hb hab)⟩
    · rw [hKc]
      exact comp_connected hu'
    · refine h3.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hwt v)
      rw [← Finset.coe_subset, hKc]
      exact subset_comp hu' (fun x hx h4 => Finset.disjoint_left.mp h1 hx h4) h2 ⟨u, hu, self_mem_comp hu'⟩
  choose! β h1 h2 h3 h4 using hheavy
  refine hG (haven_minor h hh r hr1 hrr.ge ⟨β, h1, h2, h4, fun X Y hXY hY => ?_⟩)
  have hX : (X.card : ℝ) ≤ h * r := (Nat.cast_le.mpr (Finset.card_le_card hXY)).trans hY
  refine Finset.coe_subset.mp (absorb (h2 Y hY) ?_ fun a ha b hb hab => ?_)
  · by_contra h5
    have h6 : Disjoint (β Y) (β X) := Finset.disjoint_left.mpr fun x hx hx' => h5 ⟨x, hx, hx'⟩
    have h7 : ∑ v ∈ β Y, wt v + ∑ v ∈ β X, wt v ≤ ∑ v, wt v := by
      rw [← Finset.sum_union h6]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hwt v
    linarith [h3 Y hY, h3 X hX]
  · exact h4 X hX a ha b hab fun h5 => Finset.disjoint_left.mp (h1 Y hY) hb (hXY h5)

/-- Parts of weight at most one half of the total can be put into two groups of weight at most two thirds. -/
lemma balanced_split {ι : Type} [DecidableEq ι] (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (T : ℝ)
    (hT : ∑ i ∈ I, w i ≤ T) (h : ∀ i ∈ I, w i ≤ T / 2) :
    ∃ S ⊆ I, ∑ i ∈ S, w i ≤ 2 / 3 * T ∧ ∑ i ∈ I \ S, w i ≤ 2 / 3 * T := by
  have hT0 : 0 ≤ T := (Finset.sum_nonneg fun i _ => hw i).trans hT
  by_cases hbig : ∃ i ∈ I, T / 3 < w i
  · obtain ⟨i, hi, h1⟩ := hbig
    refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      linarith [h i hi]
    · have h2 := Finset.sum_sdiff (f := w) (Finset.singleton_subset_iff.mpr hi)
      rw [Finset.sum_singleton] at h2
      linarith
  push Not at hbig
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (I.powerset.filter fun S => ∑ i ∈ S, w i ≤ 2 / 3 * T)
    (fun S => ∑ i ∈ S, w i) ⟨∅, by
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.sum_empty]
      exact ⟨Finset.empty_subset I, by linarith⟩⟩
  obtain ⟨hSI, hS2⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hSI
  refine ⟨S, hSI, hS2, ?_⟩
  have h2 := Finset.sum_sdiff (f := w) hSI
  by_cases h3 : T / 3 ≤ ∑ i ∈ S, w i
  · linarith
  push Not at h3
  have h4 : ∀ i ∈ I \ S, w i = 0 := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
    have h5 := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi1 hSI), by
      rw [Finset.sum_insert hi2]
      linarith [hbig i hi1]⟩)
    rw [Finset.sum_insert hi2] at h5
    linarith [hw i]
  rw [Finset.sum_eq_zero h4]
  linarith

/-- **From components of weight at most one half to a separator with two sides**: it suffices that no connected set of
the rest has more than half of the weight. -/
theorem separators_of_half (G : SimpleGraph V) (s : ℝ)
    (h : ∀ (W : Finset V) (wt : V → ℝ), (∀ v, 0 ≤ wt v) → ∃ X ⊆ W, (X.card : ℝ) ≤ s ∧
      ∀ K ⊆ W \ X, (G.induce (K : Set V)).Connected → ∑ v ∈ K, wt v ≤ (∑ v ∈ W, wt v) / 2) :
    HasWeightedSeparators G s := by
  classical
  intro W wt hwt
  obtain ⟨X, hXW, hXs, hK⟩ := h W wt hwt
  refine ⟨X, hXW, hXs, ?_⟩
  let c : V → Finset V := fun u => Finset.univ.filter fun v => v ∈ comp G ((W \ X : Finset V) : Set V) u
  have hc : ∀ u v, v ∈ c u ↔ v ∈ comp G ((W \ X : Finset V) : Set V) u := fun u v => by simp [c]
  have hcc : ∀ u, (c u : Set V) = comp G ((W \ X : Finset V) : Set V) u := fun u => Set.ext fun v => by
    rw [Finset.mem_coe, hc]
  have hcs : ∀ u, c u ⊆ W \ X := fun u => by
    rw [← Finset.coe_subset, hcc]
    exact comp_subset _ u
  have hself : ∀ u ∈ W \ X, u ∈ c u := fun u hu => (hc u u).mpr (self_mem_comp hu)
  have hconn : ∀ u ∈ W \ X, (G.induce (c u : Set V)).Connected := fun u hu => by
    rw [hcc]
    exact comp_connected hu
  have hsub : ∀ u ∈ W \ X, ∀ v ∈ W \ X, ∀ x, x ∈ c u → x ∈ c v → c u ⊆ c v := fun u hu v hv x h1 h2 => by
    rw [← Finset.coe_subset, hcc v]
    exact subset_comp hv (Finset.coe_subset.mpr (hcs u)) (hconn u hu) ⟨x, h1, (hc v x).mp h2⟩
  have heq : ∀ u ∈ W \ X, ∀ v ∈ W \ X, ∀ x, x ∈ c u → x ∈ c v → c u = c v := fun u hu v hv x h1 h2 =>
    (hsub u hu v hv x h1 h2).antisymm (hsub v hv u hu x h2 h1)
  let I : Finset (Finset V) := (W \ X).image c
  have hI : ∀ K ∈ I, ∀ K' ∈ I, K ≠ K' → Disjoint K K' := by
    intro K hK K' hK' hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hK'
    exact Finset.disjoint_left.mpr fun x h1 h2 => hne (heq u hu v hv x h1 h2)
  have hsum : ∀ S ⊆ I, ∑ v ∈ S.biUnion id, wt v = ∑ K ∈ S, ∑ v ∈ K, wt v := fun S hS =>
    Finset.sum_biUnion fun K hK K' hK' hne => hI K (hS hK) K' (hS hK') hne
  have hIU : I.biUnion id = W \ X := by
    ext v
    simp only [Finset.mem_biUnion, id]
    constructor
    · rintro ⟨K, hK, hv⟩
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hK
      exact hcs u hv
    · exact fun hv => ⟨c v, Finset.mem_image_of_mem c hv, hself v hv⟩
  have hWX : ∑ v ∈ W \ X, wt v ≤ ∑ v ∈ W, wt v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ => hwt v
  obtain ⟨S, hSI, h1, h2⟩ := balanced_split I (fun K => ∑ v ∈ K, wt v) (fun K => Finset.sum_nonneg fun v _ => hwt v)
    (∑ v ∈ W, wt v) (by rw [← hsum I subset_rfl, hIU]; exact hWX) (fun K hK' => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hK'
      exact hK _ (hcs u) (hconn u hu))
  refine ⟨S.biUnion id, (I \ S).biUnion id, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hSI, hIU]
  · rw [Finset.disjoint_biUnion_left]
    intro K hK
    rw [Finset.disjoint_biUnion_right]
    intro K' hK'
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hK'
    exact hI K (hSI hK) K' h3 fun h5 => h4 (h5 ▸ hK)
  · intro a ha b hb hab
    obtain ⟨K, hK, ha⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨K', hK', hb⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hK'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hSI hK)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h3
    have h5 : b ∈ c u := (hc u b).mpr (comp_closed hu ((hc u a).mp ha) (Finset.mem_coe.mpr (hcs v hb)) hab)
    exact h4 (heq u hu v hv b h5 hb ▸ hK)
  · rw [hsum S hSI]
    exact h1
  · rw [hsum _ Finset.sdiff_subset]
    exact h2

omit [Fintype V] [DecidableEq V] in
lemma HasCliqueMinor.mono {G G' : SimpleGraph V} (hle : G ≤ G') {h : ℕ} (hG : HasCliqueMinor G h) : HasCliqueMinor G' h := by
  obtain ⟨B, h1, h2, h3⟩ := hG
  refine ⟨B, fun i => ⟨(h1 i).1, (h1 i).2.mono ?_⟩, h2, fun i j hij => ?_⟩
  · exact fun a b hab => hle hab
  · obtain ⟨u, hu, v, hv, huv⟩ := h3 i j hij
    exact ⟨u, hu, v, hv, hle huv⟩

/-- **Weighted separators of graphs without a `K_h` minor**: every induced subgraph and all nonnegative weights. -/
theorem separators_of_minor (G : SimpleGraph V) (h : ℕ) (hG : ¬ HasCliqueMinor G h) :
    HasWeightedSeparators G ((h : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Fintype.card V)) := by
  classical
  refine separators_of_half G _ fun W wt hwt => ?_
  -- the graph with the edges inside `W`, and the weights of `W`
  let G' : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∈ W ∧ b ∈ W
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hle : G' ≤ G := fun a b h => h.1
  let wt' : V → ℝ := fun v => if v ∈ W then wt v else 0
  obtain ⟨X, h1, h2⟩ := separator_theorem G' h (fun h3 => hG (HasCliqueMinor.mono hle h3)) wt' fun v => by
    show 0 ≤ if v ∈ W then wt v else 0
    split_ifs
    · exact hwt v
    · exact le_rfl
  have hw : ∀ K ⊆ W, ∑ v ∈ K, wt' v = ∑ v ∈ K, wt v := fun K hK => Finset.sum_congr rfl fun v hv => if_pos (hK hv)
  have hw' : ∑ v, wt' v = ∑ v ∈ W, wt v := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ => rfl
  refine ⟨X ∩ W, Finset.inter_subset_right, (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans h1,
    fun K hK hc => ?_⟩
  have hKW : K ⊆ W := hK.trans Finset.sdiff_subset
  have h3 := h2 K (Finset.disjoint_left.mpr fun x hx hx' =>
    (Finset.mem_sdiff.mp (hK hx)).2 (Finset.mem_inter.mpr ⟨hx', hKW hx⟩)) (hc.mono fun a b hab => ⟨hab, hKW a.2, hKW b.2⟩)
  rwa [hw K hKW, hw'] at h3

end Haven

end C3
