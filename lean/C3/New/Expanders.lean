import C3.New.CircuitModel
import Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus

/-!
# Expander graphs of bounded degree on every number of vertices

Lemma 29 of the paper: for every `M ≥ 2` there is a simple graph on `M` vertices with maximum degree at most `32`
whose vertex sets with at most `M / 2` elements have at least `|S| / 4` neighbours outside.

The proof counts 16-tuples of permutations.  `perm_count` bounds the number of permutations that map a set `S` into a
set `T`, `term_bound` is the estimate of the terms of the union bound, and `expander_exists` gives the graph on an
arbitrary finite type.
-/

namespace C3

open IntrinsicCutCost Finset

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### Permutations that map one set into another -/

/-- The permutations that map `S` into `T`. -/
def mapsInto (S T : Finset W) : Finset (Equiv.Perm W) := univ.filter fun π => ∀ x ∈ S, π x ∈ T

lemma mem_mapsInto {S T : Finset W} {π : Equiv.Perm W} : π ∈ mapsInto S T ↔ ∀ x ∈ S, π x ∈ T := by
  simp [mapsInto]

/-- The number of permutations that map `S ∪ {b}` into `T` is the same for all `b` outside `S`. -/
lemma mapsInto_swap {S T : Finset W} {a b : W} (ha : a ∉ S) (hb : b ∉ S) :
    (mapsInto (insert b S) T).card = (mapsInto (insert a S) T).card := by
  have key : ∀ a b : W, a ∉ S → b ∉ S → ∀ π ∈ mapsInto (insert b S) T, π * Equiv.swap a b ∈ mapsInto (insert a S) T := by
    intro a b ha hb π hπ
    rw [mem_mapsInto] at hπ ⊢
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact hπ b (mem_insert_self _ _)
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx ha) (ne_of_mem_of_not_mem hx hb)]
      exact hπ x (mem_insert_of_mem hx)
  refine card_nbij' (fun π => π * Equiv.swap a b) (fun π => π * Equiv.swap a b) (key a b ha hb) (fun π hπ => ?_)
    (fun π _ => by simp [mul_assoc]) (fun π _ => by simp [mul_assoc])
  have h := key b a hb ha π hπ
  rwa [Equiv.swap_comm] at h

/-- One more element of `S`. -/
lemma mapsInto_insert {S T : Finset W} {a : W} (ha : a ∉ S) :
    (Fintype.card W - S.card) * (mapsInto (insert a S) T).card = (T.card - S.card) * (mapsInto S T).card := by
  have h1 : ∑ b ∈ Sᶜ, (mapsInto (insert b S) T).card = (Fintype.card W - S.card) * (mapsInto (insert a S) T).card := by
    rw [sum_congr rfl fun b hb => mapsInto_swap ha (mem_compl.mp hb), sum_const, card_compl, smul_eq_mul]
  have h2 : ∀ b ∈ Sᶜ, (mapsInto (insert b S) T).card = ∑ π ∈ mapsInto S T, if π b ∈ T then 1 else 0 := by
    intro b _
    rw [← card_filter]
    congr 1
    ext π
    rw [mem_filter, mem_mapsInto, mem_mapsInto, forall_mem_insert]
    exact and_comm
  rw [← h1, sum_congr rfl h2, sum_comm, sum_congr rfl fun π hπ => ?_, sum_const, smul_eq_mul, mul_comm]
  -- the preimage of `T` has as many elements as `T` and contains `S`
  rw [← card_filter]
  have h3 : (Sᶜ.filter fun b => π b ∈ T) = (T.map π.symm.toEmbedding) \ S := by
    ext b
    rw [mem_filter, mem_compl, mem_sdiff, mem_map_equiv]
    simp [and_comm]
  rw [h3, card_sdiff_of_subset, card_map]
  intro x hx
  rw [mem_map_equiv]
  exact mem_mapsInto.mp hπ x hx

/-- At most the fraction `(t / M)^s` of the permutations maps a set with `s` elements into a set with `t` elements. -/
lemma perm_count (T : Finset W) (S : Finset W) :
    (mapsInto S T).card * Fintype.card W ^ S.card ≤ T.card ^ S.card * (Fintype.card W).factorial := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, pow_zero, mul_one, one_mul, ← Fintype.card_perm]
    exact card_le_univ _
  | insert a S ha ih =>
    have h1 := mapsInto_insert (T := T) ha
    have h2 : S.card < Fintype.card W := card_lt_univ_of_notMem ha
    have h3 : T.card ≤ Fintype.card W := card_le_univ T
    have h4 : Fintype.card W * (T.card - S.card) ≤ T.card * (Fintype.card W - S.card) := by
      rcases le_total T.card S.card with h | h
      · rw [Nat.sub_eq_zero_of_le h, mul_zero]
        exact Nat.zero_le _
      · rw [Nat.mul_sub, Nat.mul_sub, mul_comm (Fintype.card W) T.card]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right _ h3) _
    rw [card_insert_of_notMem ha]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.sub_pos_of_lt h2)
    calc (Fintype.card W - S.card) * ((mapsInto (insert a S) T).card * Fintype.card W ^ (S.card + 1))
        = ((Fintype.card W - S.card) * (mapsInto (insert a S) T).card) * Fintype.card W ^ (S.card + 1) := by ring
      _ = (Fintype.card W * (T.card - S.card)) * ((mapsInto S T).card * Fintype.card W ^ S.card) := by rw [h1]; ring
      _ ≤ (T.card * (Fintype.card W - S.card)) * (T.card ^ S.card * (Fintype.card W).factorial) :=
          Nat.mul_le_mul h4 ih
      _ = _ := by ring

/-! ### The terms of the union bound -/

/-- `C(M, s) ≤ (3 M / s)^s`. -/
lemma choose_bound (M s : ℕ) (hs : 0 < s) : (M.choose s : ℝ) ≤ (3 * M / s) ^ s := by
  have h1 : (M.choose s : ℝ) ≤ M ^ s / s.factorial := Nat.choose_le_pow_div s M
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs'.le s
  have h3 : Real.exp (s : ℝ) ≤ 3 ^ s := by
    rw [← Real.exp_one_pow s]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  have h4 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  refine h1.trans ?_
  have h5 : (3 * (M : ℝ) / s) ^ s = M ^ s * 3 ^ s / s ^ s := by
    rw [div_pow, mul_pow, mul_comm]
  rw [h5, div_le_div_iff₀ h4 (pow_pos hs' s)]
  have h6 : (s : ℝ) ^ s ≤ 3 ^ s * s.factorial := by
    rw [div_le_iff₀ h4] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h3 h4.le)
  calc (M : ℝ) ^ s * s ^ s ≤ M ^ s * (3 ^ s * s.factorial) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- **The terms of the union bound.** -/
lemma term_bound (M s : ℕ) (hs : 0 < s) (hM : 2 * s ≤ M) :
    (M.choose s : ℝ) * M.choose (5 * s / 4) * (((5 * s / 4 : ℕ) : ℝ) / M) ^ (16 * s) ≤ (1 / 16) ^ s := by
  set t := 5 * s / 4 with ht
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMs : (2 * s : ℝ) ≤ M := by exact_mod_cast hM
  have hst : s ≤ t := by omega
  have ht4 : 4 * t ≤ 5 * s := by omega
  have ht0 : 0 < t := by omega
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have ht4' : (4 * t : ℝ) ≤ 5 * s := by exact_mod_cast ht4
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  set u : ℝ := 3 * M / s with hu
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hs']
    linarith
  have hu0 : 0 < u := by linarith
  -- the fourth power
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  have h1 : (M.choose s : ℝ) ≤ u ^ s := choose_bound M s hs
  have h2 : (M.choose t : ℝ) ≤ u ^ t := by
    refine (choose_bound M t ht0).trans (pow_le_pow_left₀ (by positivity) ?_ t)
    exact div_le_div_of_nonneg_left (by positivity) hs' hst'
  have h3 : ((t : ℝ) / M) ≤ 15 / 4 / u := by
    rw [hu, div_div_eq_mul_div, div_le_div_iff₀ hM' (by positivity)]
    nlinarith
  have hu6 : 6 ≤ u := by
    rw [hu, le_div_iff₀ hs']
    linarith
  calc ((M.choose s : ℝ) * M.choose t * ((t : ℝ) / M) ^ (16 * s)) ^ 4
      ≤ (u ^ s * u ^ t * (15 / 4 / u) ^ (16 * s)) ^ 4 := by
        gcongr
    _ = u ^ (4 * s) * u ^ (4 * t) * (15 / 4 / u) ^ (64 * s) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm s 4, mul_comm t 4,
          show 16 * s * 4 = 64 * s by ring]
    _ ≤ u ^ (4 * s) * u ^ (5 * s) * (15 / 4 / u) ^ (64 * s) := by
        gcongr
    _ = (u ^ 9 * (15 / 4 / u) ^ 64) ^ s := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, show 4 * s + 5 * s = 9 * s by ring]
    _ = ((15 / 4) ^ 64 / u ^ 55) ^ s := by
        congr 1
        rw [div_pow (15 / 4 : ℝ) u 64, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
        ring
    _ ≤ ((15 / 4) ^ 64 / 6 ^ 55) ^ s := by gcongr
    _ ≤ ((1 / 16) ^ 4) ^ s := by
        gcongr
        norm_num
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]

/-- The sum of the terms is less than one. -/
lemma terms_lt_one (k : ℕ) : ∑ s ∈ Icc 1 k, (1 / 16 : ℝ) ^ s < 1 := by
  have h : ∀ k : ℕ, ∑ s ∈ Icc 1 k, (1 / 16 : ℝ) ^ s = 1 / 15 * (1 - (1 / 16) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      ring
  rw [h]
  have : (0 : ℝ) < (1 / 16) ^ k := by positivity
  linarith

/-! ### The graph of a tuple of permutations -/

/-- The graph with the edges `{v, π_j v}`. -/
def permGraph {ι : Type} (π : ι → Equiv.Perm W) : SimpleGraph W := SimpleGraph.fromRel fun v w => ∃ j, π j v = w

omit [Fintype W] [DecidableEq W] in
lemma permGraph_adj {ι : Type} {π : ι → Equiv.Perm W} {v w : W} :
    (permGraph π).Adj v w ↔ v ≠ w ∧ ((∃ j, π j v = w) ∨ ∃ j, π j w = v) := SimpleGraph.fromRel_adj _ _ _

open Classical in
lemma permGraph_degree {n : ℕ} (π : Fin n → Equiv.Perm W) (v : W) :
    (univ.filter ((permGraph π).Adj v)).card ≤ 2 * n := by
  have h : univ.filter ((permGraph π).Adj v) ⊆ (univ.image fun j => π j v) ∪ univ.image fun j => (π j).symm v := by
    intro w hw
    rw [mem_filter, permGraph_adj] at hw
    rcases hw.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, hj⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, (Equiv.symm_apply_eq _).mpr hj.symm⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have h1 : (univ.image fun j => π j v).card ≤ n := card_image_le.trans (by simp)
  have h2 : (univ.image fun j => (π j).symm v).card ≤ n := card_image_le.trans (by simp)
  omega

/-- The images of `S` lie in `S` and its neighbours. -/
lemma permGraph_image {ι : Type} (π : ι → Equiv.Perm W) (S : Finset W) (j : ι) (x : W) (hx : x ∈ S) :
    π j x ∈ S ∪ outNbhd (permGraph π) S := by
  classical
  by_cases h : π j x ∈ S
  · exact mem_union_left _ h
  · refine mem_union_right _ ?_
    unfold outNbhd
    rw [mem_filter]
    exact ⟨mem_univ _, h, x, hx, permGraph_adj.mpr ⟨fun h' => h (by rw [← h']; exact hx), Or.inl ⟨j, rfl⟩⟩⟩

/-- Distinct neighbours outside a set give distinct boundary edges. -/
lemma outNbhd_le_edges (E : SimpleGraph W) (S : Finset W) : (outNbhd E S).card ≤ edgeBdryCard E S := by
  classical
  have h : ∀ v ∈ outNbhd E S, ∃ u, u ∈ S ∧ E.Adj u v := fun v hv => by
    unfold outNbhd at hv
    obtain ⟨u, h1, h2⟩ := (mem_filter.mp hv).2.2
    exact ⟨u, h1, h2⟩
  choose! f hf using h
  unfold edgeBdryCard
  refine card_le_card_of_injOn (fun v => (f v, v)) (fun v hv => ?_) fun v _ w _ h => (Prod.ext_iff.mp h).2
  have h1 : v ∉ S := by
    unfold outNbhd at hv
    exact (mem_filter.mp hv).2.1
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, (hf v hv).1, h1, (hf v hv).2⟩)

/-- **The search of Lemma 29 succeeds**: some sixteen permutations satisfy the neighbour bound. -/
theorem tuple_exists (hW : 2 ≤ Fintype.card W) : ∃ π : Fin 16 → Equiv.Perm W, IsC1Expander (permGraph π) := by
  classical
  set M := Fintype.card W with hM
  -- the tuples for which some set has few neighbours
  let bad : Finset (Fin 16 → Equiv.Perm W) := univ.filter fun π => ∃ S : Finset W, 0 < S.card ∧ 2 * S.card ≤ M ∧
    4 * (outNbhd (permGraph π) S).card < S.card
  suffices h : bad.card < (univ : Finset (Fin 16 → Equiv.Perm W)).card by
    obtain ⟨π, -, hπ⟩ := exists_mem_notMem_of_card_lt_card h
    refine ⟨π, fun v => permGraph_degree π v, fun S h1 h2 => ?_⟩
    by_contra h3
    push Not at h3
    refine hπ (mem_filter.mpr ⟨mem_univ _, S, h1, ?_, ?_⟩)
    · have : (2 * S.card : ℝ) ≤ M := by linarith
      exact_mod_cast this
    · have : (4 * (outNbhd (permGraph π) S).card : ℝ) < S.card := by linarith
      exact_mod_cast this
  -- the union bound
  let I : Finset (Finset W × Finset W) := (Icc 1 (M / 2)).biUnion fun s => powersetCard s univ ×ˢ powersetCard (5 * s / 4) univ
  have h1 : bad ⊆ I.biUnion fun p => Fintype.piFinset fun _ : Fin 16 => mapsInto p.1 p.2 := by
    intro π hπ
    obtain ⟨S, h1, h2, h3⟩ := (mem_filter.mp hπ).2
    have h4 : (S ∪ outNbhd (permGraph π) S).card ≤ 5 * S.card / 4 := (card_union_le _ _).trans (by omega)
    obtain ⟨T, h5, h6⟩ := exists_superset_card_eq h4 (by omega)
    refine mem_biUnion.mpr ⟨(S, T), mem_biUnion.mpr ⟨S.card, mem_Icc.mpr ⟨h1, by omega⟩, mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, mem_powersetCard.mpr ⟨subset_univ _, h6⟩⟩⟩,
      Fintype.mem_piFinset.mpr fun j => mem_mapsInto.mpr fun x hx => h5 (permGraph_image π S j x hx)⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hf : (0 : ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
  have h2 : ∀ s ∈ Icc 1 (M / 2), ∀ p ∈ powersetCard s (univ : Finset W) ×ˢ powersetCard (5 * s / 4) (univ : Finset W),
      ((Fintype.piFinset fun _ : Fin 16 => mapsInto p.1 p.2).card : ℝ) ≤
        (((5 * s / 4 : ℕ) : ℝ) / M) ^ (16 * s) * M.factorial ^ 16 := by
    intro s _ p hp
    obtain ⟨h3, h4⟩ := mem_product.mp hp
    have h5 := perm_count p.2 p.1
    rw [(mem_powersetCard.mp h3).2, (mem_powersetCard.mp h4).2, ← hM] at h5
    have h6 : ((mapsInto p.1 p.2).card : ℝ) ≤ (((5 * s / 4 : ℕ) : ℝ) / M) ^ s * M.factorial := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hM0 s)]
      exact_mod_cast h5
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    push_cast
    calc ((mapsInto p.1 p.2).card : ℝ) ^ 16 ≤ ((((5 * s / 4 : ℕ) : ℝ) / M) ^ s * M.factorial) ^ 16 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h6 16
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s 16]
  have h3 : (bad.card : ℝ) < M.factorial ^ 16 := by
    calc (bad.card : ℝ) ≤ ∑ p ∈ I, ((Fintype.piFinset fun _ : Fin 16 => mapsInto p.1 p.2).card : ℝ) := by
          exact_mod_cast (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ s ∈ Icc 1 (M / 2), ∑ p ∈ powersetCard s (univ : Finset W) ×ˢ powersetCard (5 * s / 4) (univ : Finset W),
            ((Fintype.piFinset fun _ : Fin 16 => mapsInto p.1 p.2).card : ℝ) :=
          (sum_biUnion fun s _ s' _ hne => disjoint_left.mpr fun p hp hp' => hne ((mem_powersetCard.mp
            (mem_product.mp hp).1).2.symm.trans (mem_powersetCard.mp (mem_product.mp hp').1).2)).le
      _ ≤ ∑ s ∈ Icc 1 (M / 2), (1 / 16 : ℝ) ^ s * M.factorial ^ 16 := by
          refine sum_le_sum fun s hs => ?_
          refine (sum_le_sum (h2 s hs)).trans ?_
          rw [sum_const, card_product, card_powersetCard, card_powersetCard, card_univ, ← hM, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.cast_mul]
          obtain ⟨h4, h5⟩ := mem_Icc.mp hs
          exact term_bound M s h4 (by omega)
      _ < M.factorial ^ 16 := by
          rw [← sum_mul]
          exact mul_lt_of_lt_one_left (by positivity) (terms_lt_one _)
  have h4 : (univ : Finset (Fin 16 → Equiv.Perm W)).card = M.factorial ^ 16 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  rw [h4]
  exact_mod_cast h3

/-- **Lemma 29** on an arbitrary set with at least two elements. -/
theorem expander_exists (hW : 2 ≤ Fintype.card W) : ∃ E : SimpleGraph W, IsC1Expander E :=
  let ⟨π, hπ⟩ := tuple_exists hW
  ⟨permGraph π, hπ⟩

/-- **Lemma 29.** -/
theorem expander_supply (M : ℕ) (hM : 2 ≤ M) : ∃ E : SimpleGraph (Fin M), IsC1Expander E ∧
    ∀ S : Finset (Fin M), 0 < S.card → (S.card : ℝ) ≤ (M : ℝ) / 2 → (S.card : ℝ) / 4 ≤ edgeBdryCard E S := by
  obtain ⟨E, hE⟩ := expander_exists (W := Fin M) (by rwa [Fintype.card_fin])
  refine ⟨E, hE, fun S h1 h2 => ?_⟩
  have h3 := hE.2 S h1 (by rwa [Fintype.card_fin])
  exact h3.trans (by exact_mod_cast outNbhd_le_edges E S)

end C3
