import C3.New.AnnulusTheorem
import C3.New.Expanders

/-!
# Details of the annulus construction (Appendix C)

* `ray`, `ray_move`, `annulus_Z_strong`: `4 L` edge-disjoint straight dual paths from the hole to the exterior.  Every
  nontrivial Z-type logical operator meets each of them, so it has weight at least `4 L`.
* `z_distance`, `x_distance`, `distance_min`: the least weights `4 L` and `L + 1` of nontrivial logical operators of the two
  types, attained by the boundary of the hole and by a straight dual path, and the distance as their minimum.
* `vertex_relation`: the product of all vertex checks is the identity, so the deleted check is the product of the others.
* `block_two`: every black block has at least two data qubits.
* `inverse_sum`: `T⁻¹ = ∑_{i < M} (T + I)^i` for the triangular matrix of the recombination.
* `exists_first`: the first tuple of permutations in lexicographic order that satisfies the neighbour bound; `first_eight`: for
  eight vertices it consists of fifteen identities and the cycle `(2, 3, 4, 5, 6, 7, 8, 1)`.
* `smallest_patch`: the numbers of the figure for `L = 1`.
-/

set_option linter.unusedSectionVars false

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

section Rays

variable {L : ℕ}

/-- The four families of straight dual paths from the hole to the exterior: to the left, to the right, to the bottom and to
the top. -/
def InRay (L : ℕ) (s : Fin 4 × Fin L) (e : Fin 2 × ℤ × ℤ) : Prop :=
  (s.1 = 0 ∧ e.1 = 1 ∧ e.2.2 = L + (s.2 : ℕ) ∧ e.2.1 ≤ L) ∨ (s.1 = 1 ∧ e.1 = 1 ∧ e.2.2 = L + (s.2 : ℕ) ∧ 2 * L ≤ e.2.1) ∨
    (s.1 = 2 ∧ e.1 = 0 ∧ e.2.1 = L + (s.2 : ℕ) ∧ e.2.2 ≤ L) ∨ (s.1 = 3 ∧ e.1 = 0 ∧ e.2.1 = L + (s.2 : ℕ) ∧ 2 * L ≤ e.2.2)

instance (s : Fin 4 × Fin L) (e : Fin 2 × ℤ × ℤ) : Decidable (InRay L s e) := by unfold InRay; infer_instance

def ray (L : ℕ) (s : Fin 4 × Fin L) (e : Fin 2 × ℤ × ℤ) : ZMod 2 := if InRay L s e then 1 else 0

/-- The vertices between a path and the first path to the bottom. -/
def Between (L : ℕ) (s : Fin 4 × Fin L) (p : ℤ × ℤ) : Prop :=
  (s.1 = 0 ∧ p.1 ≤ L ∧ p.2 ≤ L + (s.2 : ℕ)) ∨ (s.1 = 1 ∧ (L : ℤ) < p.1 ∧ p.2 ≤ L + (s.2 : ℕ)) ∨
    (s.1 = 2 ∧ (L : ℤ) < p.1 ∧ p.1 ≤ L + (s.2 : ℕ) ∧ p.2 ≤ L) ∨ (s.1 = 3 ∧ (p.1 ≤ L ∨ (p.1 ≤ L + (s.2 : ℕ) ∧ 2 * L ≤ p.2)))

instance (s : Fin 4 × Fin L) (p : ℤ × ℤ) : Decidable (Between L s p) := by unfold Between; infer_instance

lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a
  decide

lemma ray_between (hL : 1 ≤ L) (s : Fin 4 × Fin L) (q : AnnQ L) :
    cobd (fun p => if Between L s p then 1 else 0) (cq q) = ray L s (cq q) + dpath L none (cq q) := by
  obtain ⟨a, k⟩ := s
  have hk := k.2
  rcases q_cases hL q with ⟨i, j, h, he⟩ | ⟨i, j, h, he⟩
  · unfold HorE at h
    rw [he]
    change (if Between L (a, k) (i, j) then (1 : ZMod 2) else 0) + (if Between L (a, k) (i + 1, j) then (1 : ZMod 2) else 0) =
      (if InRay L (a, k) (0, i, j) then (1 : ZMod 2) else 0) + (if (0 : Fin 2) = 0 ∧ i = L ∧ 0 ≤ j ∧ j ≤ L then (1 : ZMod 2) else 0)
    unfold Between InRay
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    all_goals
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and, and_false, or_false, false_or, Fin.reduceEq, reduceIte, zero_add]
      split_ifs <;> first | rfl | omega
  · unfold VerE at h
    rw [he]
    change (if Between L (a, k) (i, j) then (1 : ZMod 2) else 0) + (if Between L (a, k) (i, j + 1) then (1 : ZMod 2) else 0) =
      (if InRay L (a, k) (1, i, j) then (1 : ZMod 2) else 0) + (if (1 : Fin 2) = 0 ∧ i = L ∧ 0 ≤ j ∧ j ≤ L then (1 : ZMod 2) else 0)
    unfold Between InRay
    rcases fin4_cases a with rfl | rfl | rfl | rfl
    all_goals
      simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, true_and, and_false, or_false, false_or, Fin.reduceEq, reduceIte, add_zero]
      split_ifs <;> first | rfl | omega

/-- **All `4 L` paths have the same overlap** with an operator that commutes with the vertex checks. -/
lemma ray_move (hL : 1 ≤ L) (s : Fin 4 × Fin L) (z : AnnQ L → ZMod 2) (hz : ∀ v : AnnV L, ∑ q, vstar (cv v) (cq q) * z q = 0) :
    ∑ q, ray L s (cq q) * z q = ∑ q, dpath L none (cq q) * z q := by
  refine eq_of_add_zero ?_
  rw [← Finset.sum_add_distrib]
  let T : ℤ × ℤ → ZMod 2 := fun p => if Between L s p then 1 else 0
  calc ∑ q, (ray L s (cq q) * z q + dpath L none (cq q) * z q) =
      ∑ q, ∑ v : AnnV L, T (cv v) * (vstar (cv v) (cq q) * z q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← add_mul, ← ray_between hL s q, ← sum_vertices hL T, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
    _ = ∑ v : AnnV L, T (cv v) * ∑ q, vstar (cv v) (cq q) * z q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun f _ => by rw [hz, mul_zero]

/-- The paths have no common edge. -/
lemma ray_disjoint (hL : 1 ≤ L) (e : Fin 2 × ℤ × ℤ) (s s' : Fin 4 × Fin L) (h : InRay L s e) (h' : InRay L s' e) : s = s' := by
  obtain ⟨a, k⟩ := s
  obtain ⟨a', k'⟩ := s'
  obtain ⟨o, i, j⟩ := e
  unfold InRay at h h'
  dsimp only at h h'
  have hk := k.2
  have hk' := k'.2
  rcases h with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩ <;>
    rcases h' with ⟨rfl, h0, h3, h4⟩ | ⟨rfl, h0, h3, h4⟩ | ⟨rfl, h0, h3, h4⟩ | ⟨rfl, h0, h3, h4⟩
  all_goals first
    | exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    | exact absurd h0 (by decide)
    | (exfalso; omega)

/-- An operator that commutes with the retained vertex checks of the block code commutes with every vertex check. -/
lemma commutes_all (hL : 1 ≤ L) (z : AnnQ L → ZMod 2) (hz : ∀ i, ∑ q, (annulus L hL).rowX i q * z q = 0) (v : AnnV L) :
    ∑ q, vstar (cv v) (cq q) * z q = 0 := by
  refine all_vertices hL z (fun v hv => ?_) v
  obtain ⟨i, hi⟩ := (retained L).surjective ⟨v, hv⟩
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hz i)
  rw [rowX_eq hL]
  have h1 : Sum.elim (fun b => b.1) (fun w => w.1) i = v := by
    have h2 : (retained L i).1 = v := congrArg (fun x : AnnVRet L => x.1) hi
    refine Eq.trans ?_ h2
    rcases i with b | w <;> rfl
  rw [h1]

/-- **Products of Z.**  An operator that commutes with the vertex checks is a product of face checks or has weight at least
`4 L`. -/
theorem annulus_Z_strong (hL : 1 ≤ L) (z : AnnQ L → ZMod 2) (hz : ∀ i, ∑ q, (annulus L hL).rowX i q * z q = 0) :
    (∃ γ : AnnF L → ZMod 2, ∀ q, z q = ∑ f, γ f * (annulus L hL).face f q) ∨ 4 * L ≤ (Finset.univ.filter fun q => z q ≠ 0).card := by
  by_cases h : ∑ q, dpath L none (cq q) * z q = 0
  · refine Or.inl ((annulus L hL).memZ (card_annulus hL) (fun q => dpath L none (cq q)) (fun q => loop L 0 (cq q)) (dpath_face hL) (fun i => ?_)
      ?_ z hz h)
    · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv (Sum.elim (fun b => b.1) (fun w => w.1) i)))
      rw [rowX_eq hL]
      exact mul_comm _ _
    · refine fun h1 => one_ne_zero ((loop_dpath hL).symm.trans (Eq.trans (Finset.sum_congr rfl fun q _ => mul_comm _ _) h1))
  · refine Or.inr (le_trans (le_of_eq ?_) (many_hits z (fun (s : Fin 4 × Fin L) q => ray L s (cq q)) (fun q s s' h1 h2 => ?_) fun s => ?_))
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · exact ray_disjoint hL (cq q) s s' (of_not_not fun h3 => h1 (if_neg h3)) (of_not_not fun h3 => h2 (if_neg h3))
    · rw [ray_move hL s z (commutes_all hL z hz)]
      exact h

/-! ### The least weights of the two types -/

/-- Every edge of the boundary of the hole lies on one of the straight paths. -/
lemma loop_ray (hL : 1 ≤ L) (e : Fin 2 × ℤ × ℤ) (h : loop L 0 e ≠ 0) : ∃ s : Fin 4 × Fin L, InRay L s e := by
  obtain ⟨o, i, j⟩ := e
  rcases fin2_cases o with rfl | rfl
  · rw [loop_hor] at h
    have h1 := of_not_not fun h1 => h (if_neg h1)
    push_cast at h1
    have h2 : (i - L).toNat < L := by omega
    rcases h1.2.2 with h3 | h3
    · exact ⟨(2, ⟨_, h2⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩))⟩
    · exact ⟨(3, ⟨_, h2⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩))⟩
  · rw [loop_ver] at h
    have h1 := of_not_not fun h1 => h (if_neg h1)
    push_cast at h1
    have h2 : (j - L).toNat < L := by omega
    rcases h1.2.2 with h3 | h3
    · exact ⟨(0, ⟨_, h2⟩), Or.inl ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
    · exact ⟨(1, ⟨_, h2⟩), Or.inr (Or.inl ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩)⟩

/-- A straight path contains one edge of the boundary of the hole. -/
lemma loop_ray_unique (hL : 1 ≤ L) (s : Fin 4 × Fin L) (e e' : Fin 2 × ℤ × ℤ) (h : loop L 0 e ≠ 0) (h' : loop L 0 e' ≠ 0)
    (hs : InRay L s e) (hs' : InRay L s e') : e = e' := by
  obtain ⟨a, k⟩ := s
  obtain ⟨o, i, j⟩ := e
  obtain ⟨o', i', j'⟩ := e'
  unfold InRay at hs hs'
  dsimp only at hs hs'
  have hk := k.2
  have key : ∀ (o : Fin 2) (i j : ℤ), loop L 0 (o, i, j) ≠ 0 →
      (o = 0 → j = L ∨ j = 2 * L) ∧ (o = 1 → i = L ∨ i = 2 * L) := by
    intro o i j h
    constructor
    · rintro rfl
      rw [loop_hor] at h
      have h1 := of_not_not fun h1 => h (if_neg h1)
      push_cast at h1
      omega
    · rintro rfl
      rw [loop_ver] at h
      have h1 := of_not_not fun h1 => h (if_neg h1)
      push_cast at h1
      omega
  have h1 := key o i j h
  have h2 := key o' i' j' h'
  rcases hs with ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h3, h4⟩ <;>
    rcases hs' with ⟨h0, rfl, h5, h6⟩ | ⟨h0, rfl, h5, h6⟩ | ⟨h0, rfl, h5, h6⟩ | ⟨h0, rfl, h5, h6⟩
  all_goals first
    | exact absurd h0 (by decide)
    | (have h7 := h1.1 rfl
       have h8 := h2.1 rfl
       exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    | (have h7 := h1.2 rfl
       have h8 := h2.2 rfl
       exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))

/-- **The boundary of the hole** has `4 L` edges at most. -/
lemma loop_weight (hL : 1 ≤ L) : (Finset.univ.filter fun q : AnnQ L => loop L 0 (cq q) ≠ 0).card ≤ 4 * L := by
  classical
  have h : ∀ q : AnnQ L, ∃ s : Fin 4 × Fin L, loop L 0 (cq q) ≠ 0 → InRay L s (cq q) := by
    intro q
    by_cases h1 : loop L 0 (cq q) ≠ 0
    · obtain ⟨s, hs⟩ := loop_ray hL _ h1
      exact ⟨s, fun _ => hs⟩
    · exact ⟨(0, ⟨0, hL⟩), fun h2 => absurd h2 h1⟩
  choose f hf using h
  have h1 : (Finset.univ : Finset (Fin 4 × Fin L)).card = 4 * L := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← h1]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) fun q hq q' hq' he => cq_inj ?_
  have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
  have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2
  exact loop_ray_unique hL (f q) _ _ h2 h3 (hf q h2) (he ▸ hf q' h3)

/-- **The straight path** has at most `L + 1` edges. -/
lemma dpath_weight : (Finset.univ.filter fun q : AnnQ L => dpath L none (cq q) ≠ 0).card ≤ L + 1 := by
  rw [← Finset.card_range (L + 1)]
  have key : ∀ q ∈ Finset.univ.filter (fun q : AnnQ L => dpath L none (cq q) ≠ 0),
      cq q = (0, (L : ℤ), (cq q).2.2) ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := by
    intro q hq
    have h3 := (Finset.mem_filter.mp hq).2
    have h4 : (cq q).1 = 0 ∧ (cq q).2.1 = L ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := of_not_not fun h4 => h3 (if_neg h4)
    exact ⟨Prod.ext h4.1 (Prod.ext h4.2.1 rfl), h4.2.2⟩
  refine Finset.card_le_card_of_injOn (fun q => (cq q).2.2.toNat) (fun q hq => ?_) fun q hq q' hq' h => cq_inj ?_
  · have h3 := key q (Finset.mem_coe.mp hq)
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    change (cq q).2.2.toNat < L + 1
    omega
  · have h3 := key q (Finset.mem_coe.mp hq)
    have h4 := key q' (Finset.mem_coe.mp hq')
    have h5 : (cq q).2.2.toNat = (cq q').2.2.toNat := h
    have h6 : (cq q).2.2 = (cq q').2.2 := by omega
    rw [h3.1, h4.1, h6]

/-- Commutation of an operator of one type with the checks of the other type. -/
lemma commutes_iff (hL : 1 ≤ L) (z : Bool) (g : AnnQ L → ZMod 2) :
    (∀ j, symp (tvec z g) (((annulus L hL).list Eq).bin j) = 0) ↔
      ∀ j : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L, BlockCode.kind j ≠ z → ∑ q, (annulus L hL).row Eq j q * g q = 0 := by
  let κ : Fin (Fintype.card (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)) → Bool := BlockCode.kind ∘ order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)
  let R := (annulus L hL).row Eq ∘ order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)
  have h1 : ∀ j, symp (tvec z g) (((annulus L hL).list Eq).bin j) = if κ j = z then 0 else ∑ q, R j q * g q :=
    fun j => symp_tvec κ R 0 z g j
  constructor
  · intro h j hj
    have h2 := (h1 _).symm.trans (h ((order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j))
    have h3 : order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) ((order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j) = j :=
      Equiv.apply_symm_apply _ _
    have h4 : κ ((order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j) = BlockCode.kind j := congrArg BlockCode.kind h3
    have h5 : R ((order (AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L)).symm j) = (annulus L hL).row Eq j := congrArg ((annulus L hL).row Eq) h3
    rw [h4, h5, if_neg hj] at h2
    exact h2
  · intro h j
    rw [h1]
    split_ifs with h2
    · rfl
    · exact h _ h2

/-- The logical operators of the original list. -/
lemma logical_iff (hL : 1 ≤ L) (v : BinVec (AnnQ L)) : (annOrig L).IsLogical v ↔
    (∀ j, symp v (((annulus L hL).list Eq).bin j) = 0) ∧ v ∉ ((annulus L hL).list Eq).space := by
  obtain ⟨h1, h2, -, h3, -⟩ := annOrig_facts hL
  rw [IntrinsicCost.Audit.isLogical_iff h1 h2, symp_span, symp_span, h3]

lemma row_mem (hL : 1 ≤ L) (j : AnnBlack L ⊕ AnnWhiteRet L ⊕ AnnF L) :
    tvec (BlockCode.kind j) ((annulus L hL).row Eq j) ∈ ((annulus L hL).list Eq).space := by
  unfold BlockCode.list
  rw [cssOf_space]
  exact Submodule.subset_span ⟨j, rfl⟩

lemma tvec_sum {D ι : Type} [Fintype D] [Fintype ι] (z : Bool) (c : ι → ZMod 2) (g : ι → D → ZMod 2) :
    tvec z (fun q => ∑ i, c i * g i q) = ∑ i, c i • tvec z (g i) := by
  funext ⟨q, s⟩
  rw [Finset.sum_apply]
  cases z
  · change (if s = 0 then ∑ i, c i * g i q else 0) = ∑ i, c i * if s = 0 then g i q else 0
    split_ifs
    · rfl
    · simp
  · change (if s = 1 then ∑ i, c i * g i q else 0) = ∑ i, c i * if s = 1 then g i q else 0
    split_ifs
    · rfl
    · simp

lemma loop_logical (hL : 1 ≤ L) : (annOrig L).IsLogical (tvec true fun q => loop L 0 (cq q)) ∧
    (annOrig L).IsLogical (tvec false fun q => dpath L none (cq q)) := by
  have h1 : ∀ j, symp (tvec true fun q => loop L 0 (cq q)) (((annulus L hL).list Eq).bin j) = 0 := by
    refine (commutes_iff hL _ _).mpr fun j hj => ?_
    rcases j with b | w | f
    · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv b.1))
      rw [(annulus L hL).row_black, vstar_black hL, mul_comm]
      rfl
    · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (loop_star hL (Nat.zero_le L) (cv w.1))
    · exact absurd rfl hj
  have h2 : ∀ j, symp (tvec false fun q => dpath L none (cq q)) (((annulus L hL).list Eq).bin j) = 0 := by
    refine (commutes_iff hL _ _).mpr fun j hj => ?_
    rcases j with b | w | f
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (dpath_face hL f)
  have h3 : symp (tvec false fun q : AnnQ L => dpath L none (cq q)) (tvec true fun q => loop L 0 (cq q)) = 1 := by
    rw [← loop_dpath hL]
    unfold symp
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [tvec, mul_comm]
  refine ⟨(logical_iff hL _).mpr ⟨h1, not_mem_space (w := tvec false fun q => dpath L none (cq q)) (fun j => ?_) ?_⟩,
    (logical_iff hL _).mpr ⟨h2, not_mem_space (w := tvec true fun q => loop L 0 (cq q)) (fun j => ?_) ?_⟩⟩
  · rw [Upstream.Lemma33.l33_symp_comm]
    exact h2 j
  · rw [Upstream.Lemma33.l33_symp_comm, h3]
    exact one_ne_zero
  · rw [Upstream.Lemma33.l33_symp_comm]
    exact h1 j
  · rw [h3]
    exact one_ne_zero

/-- The weight of an operator of one type. -/
lemma card_tvec (z : Bool) (g : AnnQ L → ZMod 2) : (bsupp (tvec z g)).card = (Finset.univ.filter fun q => g q ≠ 0).card := by
  congr 1
  ext q
  rw [BlockCode.bsupp_tvec, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ _)).symm

/-- **The least weight of a nontrivial Z-type logical operator is `4 L`**; the boundary of the hole attains it. -/
theorem z_distance (hL : 1 ≤ L) :
    IsLeast {w | ∃ z : AnnQ L → ZMod 2, (annOrig L).IsLogical (tvec true z) ∧ (bsupp (tvec true z)).card = w} (4 * L) := by
  have h1 : ∀ z : AnnQ L → ZMod 2, (annOrig L).IsLogical (tvec true z) → 4 * L ≤ (bsupp (tvec true z)).card := by
    intro z hz
    rw [logical_iff hL, commutes_iff hL] at hz
    rw [card_tvec]
    refine (annulus_Z_strong hL z fun i => ?_).resolve_left ?_
    · rcases i with b | w
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hz.1 (.inl b) Bool.false_ne_true)
        rw [(annulus L hL).row_black]
        rfl
      · exact hz.1 (.inr (.inl w)) Bool.false_ne_true
    · rintro ⟨γ, hγ⟩
      refine hz.2 ?_
      have h2 : z = fun q => ∑ f, γ f * (annulus L hL).face f q := funext hγ
      rw [h2, tvec_sum]
      exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (row_mem hL (.inr (.inr f)))
  refine ⟨⟨_, (loop_logical hL).1, le_antisymm ?_ (h1 _ (loop_logical hL).1)⟩, ?_⟩
  · rw [card_tvec]
    exact loop_weight hL
  · rintro w ⟨z, hz, rfl⟩
    exact h1 z hz

/-- **The least weight of a nontrivial X-type logical operator is `L + 1`**; a straight dual path attains it. -/
theorem x_distance (hL : 1 ≤ L) :
    IsLeast {w | ∃ x : AnnQ L → ZMod 2, (annOrig L).IsLogical (tvec false x) ∧ (bsupp (tvec false x)).card = w} (L + 1) := by
  have h1 : ∀ x : AnnQ L → ZMod 2, (annOrig L).IsLogical (tvec false x) → L + 1 ≤ (bsupp (tvec false x)).card := by
    intro x hx
    rw [logical_iff hL, commutes_iff hL] at hx
    rw [card_tvec]
    refine (annulus_X hL x fun f => hx.1 (.inr (.inr f)) Bool.false_ne_true.symm).resolve_left ?_
    rintro ⟨β, γ, hβ⟩
    refine hx.2 ?_
    have h2 : x = fun q => ∑ i : AnnBlack L ⊕ AnnWhiteRet L, Sum.elim β γ i * (annulus L hL).rowX i q := by
      funext q
      rw [BlockCode.sum_rowX]
      exact hβ q
    rw [h2, tvec_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rcases i with b | w
    · have h3 := row_mem hL (.inl b)
      have h4 : (annulus L hL).row Eq (.inl b) = (annulus L hL).rowX (.inl b) := by
        funext q
        rw [(annulus L hL).row_black]
        rfl
      rw [h4] at h3
      exact h3
    · exact row_mem hL (.inr (.inl w))
  refine ⟨⟨_, (loop_logical hL).2, le_antisymm ?_ (h1 _ (loop_logical hL).2)⟩, ?_⟩
  · rw [card_tvec]
    exact dpath_weight
  · rintro w ⟨z, hz, rfl⟩
    exact h1 z hz

/-- **The distance** is the smaller one of the two least weights. -/
theorem distance_min (hL : 1 ≤ L) : (annOrig L).distance = (min (4 * L) (L + 1) : ℕ) := by
  rw [annOrig_distance hL, min_eq_right (by omega)]

/-! ### The vertex checks -/

/-- **The product of all vertex checks is the identity.** -/
theorem vertex_relation (hL : 1 ≤ L) (q : AnnQ L) : ∑ v : AnnV L, vstar (cv v) (cq q) = 0 := by
  have h1 := sum_vertices hL (fun _ => 1) q
  simp only [one_mul] at h1
  rw [h1]
  change (1 : ZMod 2) + (if (cq q).1 = 0 then 1 else 1) = 0
  rw [ite_self]
  rfl

/-- The deleted check at `(1, 0)` is the product of all other vertex checks. -/
theorem deleted_check (hL : 1 ≤ L) (w : AnnV L) (q : AnnQ L) :
    vstar (cv w) (cq q) = ∑ v ∈ Finset.univ.erase w, vstar (cv v) (cq q) := by
  refine eq_of_add_zero ?_
  exact (Finset.add_sum_erase Finset.univ (fun v => vstar (cv v) (cq q)) (Finset.mem_univ w)).trans (vertex_relation hL q)

/-- Every vertex has a horizontal and a vertical edge. -/
lemma degree_two (hL : 1 ≤ L) (v : AnnV L) :
    ∃ q q' : AnnQ L, q ≠ q' ∧ vstar (cv v) (cq q) = 1 ∧ vstar (cv v) (cq q') = 1 := by
  have h1 : VertE L (cv v).1 (cv v).2 := (vert_iff hL _ _).mpr ⟨v, rfl⟩
  unfold VertE at h1
  have h2 : ∃ q : AnnQ L, (cq q).1 = 0 ∧ vstar (cv v) (cq q) = 1 := by
    by_cases h : HorE L (cv v).1 (cv v).2
    · obtain ⟨q, hq⟩ := (hor_iff hL _ _).mp h
      refine ⟨q, by rw [hq], ?_⟩
      rw [hq, vstar_hor, if_pos rfl, if_neg, add_zero]
      intro h3
      have h4 := congrArg Prod.fst h3
      dsimp only at h4
      omega
    · obtain ⟨q, hq⟩ := (hor_iff hL ((cv v).1 - 1) (cv v).2).mp (by unfold HorE at h ⊢; omega)
      refine ⟨q, by rw [hq], ?_⟩
      rw [hq, vstar_hor, if_neg, if_pos, zero_add]
      · exact Prod.ext (by dsimp only; ring) rfl
      · intro h3
        have h4 := congrArg Prod.fst h3
        dsimp only at h4
        omega
  have h3 : ∃ q : AnnQ L, (cq q).1 = 1 ∧ vstar (cv v) (cq q) = 1 := by
    by_cases h : VerE L (cv v).1 (cv v).2
    · obtain ⟨q, hq⟩ := (ver_iff hL _ _).mp h
      refine ⟨q, by rw [hq], ?_⟩
      rw [hq, vstar_ver, if_pos rfl, if_neg, add_zero]
      intro h3
      have h4 := congrArg Prod.snd h3
      dsimp only at h4
      omega
    · obtain ⟨q, hq⟩ := (ver_iff hL (cv v).1 ((cv v).2 - 1)).mp (by unfold VerE at h ⊢; omega)
      refine ⟨q, by rw [hq], ?_⟩
      rw [hq, vstar_ver, if_neg, if_pos, zero_add]
      · exact Prod.ext rfl (by dsimp only; ring)
      · intro h3
        have h4 := congrArg Prod.snd h3
        dsimp only at h4
        omega
  obtain ⟨q, hq, hq1⟩ := h2
  obtain ⟨q', hq', hq1'⟩ := h3
  exact ⟨q, q', fun h => zero_ne_one (hq.symm.trans (h ▸ hq')), hq1, hq1'⟩

/-- **Every block has between two and four data qubits.** -/
theorem block_sizes (hL : 1 ≤ L) (b : AnnBlack L) :
    2 ≤ (Finset.univ.filter fun q => (annulus L hL).own q = b).card ∧
      (Finset.univ.filter fun q => (annulus L hL).own q = b).card ≤ 4 := by
  refine ⟨?_, (annulus L hL).block_le b⟩
  obtain ⟨q, q', hne, h1, h2⟩ := degree_two hL b.1
  have key : ∀ q : AnnQ L, vstar (cv b.1) (cq q) = 1 → (annulus L hL).own q = b := by
    intro q hq
    rw [vstar_black hL] at hq
    by_contra h3
    rw [if_neg (show ¬ blackEnd hL q = b from h3)] at hq
    exact zero_ne_one hq
  refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card fun x hx => ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, key _ h1⟩
  · rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, key _ h2⟩

end Rays

/-! ### The inverse of the triangular matrix -/

section Inverse

open Finset

variable {B : Type} [Fintype B] [DecidableEq B]

open Classical in
/-- The matrix `T` of the recombination: row `b` contains the black checks whose product is the new check `b`. -/
noncomputable def recombMatrix (P : B → B → Prop) : Matrix B B (ZMod 2) := Matrix.of fun b u => if P u b then 1 else 0

variable {ord : B → ℕ} {P : B → B → Prop}

/-- The number of elements before `b`. -/
def below (ord : B → ℕ) (b : B) : ℕ := (univ.filter fun u => ord u < ord b).card

lemma below_lt {u b : B} (h : ord u < ord b) : below ord u < below ord b := by
  refine card_lt_card ⟨fun x hx => ?_, fun h1 => ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h⟩
  · exact lt_irrefl _ (mem_filter.mp (h1 (mem_filter.mpr ⟨mem_univ _, h⟩))).2

lemma below_card (b : B) : below ord b < Fintype.card B := by
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _, fun h => lt_irrefl _ (mem_filter.mp (h (mem_univ b))).2⟩

lemma matrix_strict (hP : BlockCode.Unitri ord P) (b u : B) (h : (recombMatrix P + 1) b u ≠ 0) : ord u < ord b := by
  classical
  by_cases h1 : u = b
  · subst h1
    exfalso
    refine h ?_
    change (if P u u then (1 : ZMod 2) else 0) + (1 : Matrix B B (ZMod 2)) u u = 0
    rw [if_pos (hP.1 u), Matrix.one_apply_eq]
    rfl
  · have h2 : (recombMatrix P + 1) b u = if P u b then 1 else 0 := by
      change (if P u b then (1 : ZMod 2) else 0) + (1 : Matrix B B (ZMod 2)) b u = _
      rw [Matrix.one_apply_ne (Ne.symm h1), add_zero]
    rw [h2] at h
    exact (hP.2 u b (of_not_not fun h3 => h (if_neg h3))).resolve_left h1

lemma matrix_power (hP : BlockCode.Unitri ord P) (k : ℕ) (b u : B) (h : ((recombMatrix P + 1) ^ k) b u ≠ 0) :
    below ord u + k ≤ below ord b := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero] at h
    have h1 : b = u := of_not_not fun h1 => h (Matrix.one_apply_ne h1)
    rw [h1, add_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
    have h1 := ih l (left_ne_zero_of_mul hl)
    have h2 := below_lt (matrix_strict hP l u (right_ne_zero_of_mul hl))
    omega

/-- **The inverse of the triangular matrix**: `(T + I)^M = 0` and `T⁻¹ = I + (T + I) + ⋯ + (T + I)^(M - 1)` over `𝔽₂`. -/
theorem inverse_sum (hP : BlockCode.Unitri ord P) : (recombMatrix P + 1) ^ Fintype.card B = 0 ∧
    (recombMatrix P)⁻¹ = ∑ i ∈ range (Fintype.card B), (recombMatrix P + 1) ^ i ∧
    recombMatrix P * ∑ i ∈ range (Fintype.card B), (recombMatrix P + 1) ^ i = 1 := by
  have h1 : (recombMatrix P + 1) ^ Fintype.card B = 0 := by
    ext b u
    by_contra h
    have h2 := matrix_power hP _ b u h
    have h3 := below_card (ord := ord) b
    omega
  have h2 : (∑ i ∈ range (Fintype.card B), (recombMatrix P + 1) ^ i) * recombMatrix P = 1 := by
    have h3 := geom_sum_mul (recombMatrix P + 1) (Fintype.card B)
    rw [h1, add_sub_cancel_right, zero_sub] at h3
    rw [h3]
    ext b u
    exact ZMod.neg_eq_self_mod_two _
  exact ⟨h1, Matrix.inv_eq_left_inv h2, mul_eq_one_comm.mp h2⟩

end Inverse

/-! ### The first tuple of permutations -/

section First

open Finset

/-- The neighbour bound of Lemma C.1. -/
def NeighbourBound {W : Type} [Fintype W] [DecidableEq W] (E : SimpleGraph W) : Prop :=
  ∀ S : Finset W, 0 < S.card → (S.card : ℝ) ≤ Fintype.card W / 2 → (S.card : ℝ) / 4 ≤ (outNbhd E S).card

lemma mem_outNbhd {W : Type} [Fintype W] [DecidableEq W] (E : SimpleGraph W) (S : Finset W) (v : W) :
    v ∈ outNbhd E S ↔ v ∉ S ∧ ∃ u ∈ S, E.Adj u v := by
  classical
  unfold outNbhd
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- The list of the lists of images of a tuple of permutations, with the lexicographic order. -/
def images {M : ℕ} (p : Fin 16 → Equiv.Perm (Fin M)) : Lex (Fin 16 → Lex (Fin M → Fin M)) := toLex fun j => toLex (p j)

lemma images_inj {M : ℕ} : Function.Injective (images (M := M)) := by
  intro p q h
  funext j
  refine Equiv.ext fun x => ?_
  exact congrFun (congrFun h j) x

/-- **The first tuple** in lexicographic order that satisfies the neighbour bound exists, and its graph is an expander graph in
the sense of Lemma C.1. -/
theorem exists_first (M : ℕ) (hM : 2 ≤ M) : ∃ p : Fin 16 → Equiv.Perm (Fin M), IsC1Expander (permGraph p) ∧
    ∀ q : Fin 16 → Equiv.Perm (Fin M), NeighbourBound (permGraph q) → images p ≤ images q := by
  classical
  obtain ⟨p0, h0⟩ := tuple_exists (W := Fin M) (by rwa [Fintype.card_fin])
  have h1 : (univ.filter fun p : Fin 16 → Equiv.Perm (Fin M) => NeighbourBound (permGraph p)).Nonempty :=
    ⟨p0, mem_filter.mpr ⟨mem_univ _, h0.2⟩⟩
  obtain ⟨p, hp, h2⟩ := exists_min_image _ images h1
  exact ⟨p, ⟨fun v => permGraph_degree p v, (mem_filter.mp hp).2⟩, fun q hq => h2 q (mem_filter.mpr ⟨mem_univ _, hq⟩)⟩

/-- **For eight vertices** the neighbour bound means that the graph is connected. -/
theorem bound_eight (E : SimpleGraph (Fin 8)) : NeighbourBound E ↔ E.Connected := by
  classical
  constructor
  · intro h
    have key : ∀ S : Finset (Fin 8), S.Nonempty → S.card ≤ 4 → ∃ u ∈ S, ∃ v ∉ S, E.Adj u v := by
      intro S h1 h2
      have h3 : (S.card : ℝ) ≤ 4 := by exact_mod_cast h2
      have h4 := h S h1.card_pos (by rw [Fintype.card_fin]; norm_num; linarith)
      have h5 : (0 : ℝ) < (outNbhd E S).card := lt_of_lt_of_le (div_pos (by exact_mod_cast h1.card_pos) (by norm_num)) h4
      obtain ⟨v, hv⟩ := card_pos.mp (by exact_mod_cast h5 : 0 < (outNbhd E S).card)
      obtain ⟨h6, u, h7, h8⟩ := (mem_outNbhd E S v).mp hv
      exact ⟨u, h7, v, h6, h8⟩
    refine ⟨fun u v => ?_⟩
    by_contra huv
    let A : Finset (Fin 8) := univ.filter fun w => E.Reachable u w
    let A' : Finset (Fin 8) := univ.filter fun w => E.Reachable v w
    have hA : ∀ w, w ∈ A ↔ E.Reachable u w := fun w => (mem_filter.trans (and_iff_right (mem_univ _)))
    have hA' : ∀ w, w ∈ A' ↔ E.Reachable v w := fun w => (mem_filter.trans (and_iff_right (mem_univ _)))
    have h1 : Disjoint A A' := disjoint_left.mpr fun w h2 h3 => huv (((hA w).mp h2).trans ((hA' w).mp h3).symm)
    have h2 : A.card + A'.card ≤ 8 := by
      rw [← card_union_of_disjoint h1]
      exact (card_le_univ _).trans (Fintype.card_fin 8).le
    by_cases h3 : A.card ≤ 4
    · obtain ⟨x, hx, y, hy, hxy⟩ := key A ⟨u, (hA u).mpr (SimpleGraph.Reachable.refl u)⟩ h3
      exact hy ((hA y).mpr (((hA x).mp hx).trans hxy.reachable))
    · obtain ⟨x, hx, y, hy, hxy⟩ := key A' ⟨v, (hA' v).mpr (SimpleGraph.Reachable.refl v)⟩ (by omega)
      exact hy ((hA' y).mpr (((hA' x).mp hx).trans hxy.reachable))
  · intro h S h1 h2
    rw [Fintype.card_fin] at h2
    have h3 : S.card ≤ 4 := by
      have : (S.card : ℝ) ≤ 4 := h2.trans (by norm_num)
      exact_mod_cast this
    obtain ⟨u, hu⟩ := card_pos.mp h1
    obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra h4
      push Not at h4
      have h5 : S = univ := eq_univ_iff_forall.mpr h4
      rw [h5, card_univ, Fintype.card_fin] at h3
      omega
    obtain ⟨p⟩ := h.preconnected u v
    obtain ⟨d, -, h4, h5⟩ := p.exists_boundary_dart (S : Set (Fin 8)) (mem_coe.mpr hu) (fun h6 => hv (mem_coe.mp h6))
    have h6 : 1 ≤ (outNbhd E S).card := by
      exact card_pos.mpr ⟨d.snd, (mem_outNbhd E S _).mpr ⟨fun h7 => h5 (mem_coe.mpr h7), d.fst, mem_coe.mp h4, d.adj⟩⟩
    have h7 : (1 : ℝ) ≤ (outNbhd E S).card := by exact_mod_cast h6
    have h8 : (S.card : ℝ) ≤ 4 := by exact_mod_cast h3
    linarith

/-- Fifteen identities and the cycle `(2, 3, 4, 5, 6, 7, 8, 1)`. -/
def cycleTuple : Fin 16 → Equiv.Perm (Fin 8) := fun j => if j = 15 then finRotate 8 else 1

lemma cycleTuple_last : cycleTuple 15 = finRotate 8 := if_pos rfl

lemma cycleTuple_other {j : Fin 16} (h : j ≠ 15) : cycleTuple j = 1 := if_neg h

lemma rotate_val (x : Fin 8) (h : x ≠ 7) : ((finRotate 8 x : Fin 8) : ℕ) = x + 1 := by
  revert x
  decide

/-- The edges of the cycle. -/
lemma cycle_adj (u v : Fin 8) : (permGraph cycleTuple).Adj u v ↔ finRotate 8 u = v ∨ finRotate 8 v = u := by
  rw [permGraph_adj]
  have h1 : ∀ x : Fin 8, finRotate 8 x ≠ x := by decide
  constructor
  · rintro ⟨h2, ⟨j, hj⟩ | ⟨j, hj⟩⟩
    · by_cases h3 : j = 15
      · rw [h3, cycleTuple_last] at hj
        exact Or.inl hj
      · rw [cycleTuple_other h3] at hj
        exact absurd hj h2
    · by_cases h3 : j = 15
      · rw [h3, cycleTuple_last] at hj
        exact Or.inr hj
      · rw [cycleTuple_other h3] at hj
        exact absurd hj.symm h2
  · rintro (rfl | rfl)
    · exact ⟨(h1 u).symm, Or.inl ⟨15, by rw [cycleTuple_last]⟩⟩
    · exact ⟨h1 v, Or.inr ⟨15, by rw [cycleTuple_last]⟩⟩

lemma cycle_connected : (permGraph cycleTuple).Connected := by
  have h1 : ∀ x : Fin 8, (permGraph cycleTuple).Reachable 0 x := by
    intro x
    induction x using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ((cycle_adj _ _).mpr (Or.inl ?_)))
      clear ih
      revert i
      decide
  exact ⟨fun u v => (h1 u).symm.trans (h1 v)⟩

/-- **The neighbours of vertex `8`** in the graph for eight vertices are the vertices `1` and `7`. -/
theorem cycle_last (v : Fin 8) : (permGraph cycleTuple).Adj 7 v ↔ v = 0 ∨ v = 6 := by
  rw [cycle_adj]
  revert v
  decide

/-- **The first tuple for eight vertices** consists of fifteen identities and the cycle `(2, 3, 4, 5, 6, 7, 8, 1)`. -/
theorem first_eight : NeighbourBound (permGraph cycleTuple) ∧
    ∀ q : Fin 16 → Equiv.Perm (Fin 8), NeighbourBound (permGraph q) → images cycleTuple ≤ images q := by
  refine ⟨(bound_eight _).mpr cycle_connected, fun q hq => ?_⟩
  rw [bound_eight] at hq
  by_contra hlt
  obtain ⟨j, h1, h2⟩ := not_le.mp hlt
  obtain ⟨a, h3, h4⟩ := h2
  have h1' : ∀ i < j, q i = cycleTuple i := fun i hi => Equiv.ext fun x => congrFun (h1 i hi) x
  have h3' : ∀ b < a, q j b = cycleTuple j b := h3
  have h4' : q j a < cycleTuple j a := h4
  by_cases hj : j = 15
  · -- the last permutation leaves an initial segment invariant
    subst hj
    rw [cycleTuple_last] at h3' h4'
    have ha : a ≠ 7 := by
      rintro rfl
      exact absurd h4' (Nat.not_lt_zero _)
    have hq1 : ∀ i, i ≠ 15 → q i = 1 := fun i hi =>
      (h1' i (lt_of_le_of_ne (Fin.le_last i) hi)).trans (cycleTuple_other hi)
    have ha' : (a : ℕ) < 7 := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) fun h => ha (Fin.ext h)
    have h5 : ∀ x : Fin 8, x ≤ a → q 15 x ≤ a := by
      intro x hx
      rcases lt_or_eq_of_le hx with hx | rfl
      · rw [h3' x hx]
        have h6 := rotate_val x (fun h => by rw [h] at hx; exact absurd (Fin.lt_def.mp hx) (by have := a.2; omega))
        refine Fin.le_def.mpr ?_
        rw [h6]
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hx)
      · have h6 := rotate_val x ha
        refine Fin.le_def.mpr (Nat.lt_succ_iff.mp ?_)
        have h7 := Fin.lt_def.mp h4'
        rw [h6] at h7
        exact h7
    let S : Finset (Fin 8) := univ.filter fun x => x ≤ a
    have hS : ∀ x, x ∈ S ↔ x ≤ a := fun x => mem_filter.trans (and_iff_right (mem_univ _))
    have h6 : S.image (q 15) = S := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (card_image_of_injective _ (q 15).injective).symm.le
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hS _).mpr (h5 x ((hS x).mp hx))
    have h7 : ∀ x, q 15 x ≤ a → x ≤ a := by
      intro x hx
      have h8 : q 15 x ∈ S.image (q 15) := by rw [h6]; exact (hS _).mpr hx
      obtain ⟨y, hy, he⟩ := mem_image.mp h8
      rw [← (q 15).injective he]
      exact (hS y).mp hy
    obtain ⟨p⟩ := hq.preconnected 0 7
    obtain ⟨d, -, h8, h9⟩ := p.exists_boundary_dart {x | x ≤ a} (Fin.zero_le a)
      (fun h => absurd (Fin.le_def.mp h) (by change ¬ (7 ≤ (a : ℕ)); omega))
    obtain ⟨h10, ⟨i, hi⟩ | ⟨i, hi⟩⟩ := permGraph_adj.mp d.adj
    · by_cases h11 : i = 15
      · rw [h11] at hi
        refine h9 ?_
        change d.snd ≤ a
        rw [← hi]
        exact h5 _ h8
      · rw [hq1 i h11] at hi
        exact h10 hi
    · by_cases h11 : i = 15
      · rw [h11] at hi
        refine h9 (h7 _ ?_)
        rw [hi]
        exact h8
      · rw [hq1 i h11] at hi
        exact h10 hi.symm
  · -- the identity is the first permutation
    rw [cycleTuple_other hj] at h3' h4'
    have h5 : q j a < a := h4'
    have h6 := h3' _ h5
    exact absurd ((q j).injective h6) h5.ne

end First

/-! ### The patch with `L = 1` -/

section Smallest

open Finset

/-- The eight black vertices of the smallest patch in lexicographic order. -/
def black1 : Fin 8 → Fin (3 * 1 + 1) × Fin (3 * 1 + 1) := ![(0, 0), (0, 2), (1, 1), (1, 3), (2, 0), (2, 2), (3, 1), (3, 3)]

lemma black1_mem : ∀ i, annVertB 1 (black1 i).1 (black1 i).2 = true ∧ (((black1 i).1 : ℕ) + ((black1 i).2 : ℕ)) % 2 = 0 := by decide

lemma black1_lt : ∀ i j, i < j ↔ (((black1 i).1 : ℕ) < (black1 j).1 ∨ (((black1 i).1 : ℕ) = (black1 j).1 ∧ ((black1 i).2 : ℕ) < (black1 j).2)) := by
  decide

lemma black1_all : ∀ a b : Fin (3 * 1 + 1), annVertB 1 a b = true → ((a : ℕ) + (b : ℕ)) % 2 = 0 → ∃ i, black1 i = (a, b) := by decide

/-- The numbering of the black vertices of the smallest patch. -/
noncomputable def number1 : Fin 8 ≃ AnnBlack 1 :=
  Equiv.ofBijective (fun i => ⟨⟨black1 i, (black1_mem i).1⟩, (black1_mem i).2⟩) (by
    constructor
    · intro i j h
      have h1 : black1 i = black1 j := congrArg (fun x : AnnBlack 1 => x.1.1) h
      have h2 := black1_lt i j
      have h3 := black1_lt j i
      rw [h1] at h2 h3
      exact le_antisymm (not_lt.mp fun h4 => by have := h3.mp h4; omega) (not_lt.mp fun h4 => by have := h2.mp h4; omega)
    · rintro ⟨⟨⟨a, b⟩, h1⟩, h2⟩
      obtain ⟨i, hi⟩ := black1_all a b h1 h2
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩)

lemma number1_val (i : Fin 8) : (number1 i).1.1 = black1 i := rfl

/-- The cycle on the black vertices of the smallest patch. -/
noncomputable def cycle1 : SimpleGraph (AnnBlack 1) := (permGraph cycleTuple).map number1.toEmbedding

lemma cycle1_adj (i j : Fin 8) : cycle1.Adj (number1 i) (number1 j) ↔ (permGraph cycleTuple).Adj i j :=
  SimpleGraph.map_adj_apply

lemma block_one (hL : 1 ≤ 1) (b : AnnBlack 1) : (univ.filter fun q => (annulus 1 hL).own q = b).card =
    (univ.filter fun q : AnnQ 1 => vstar (cv b.1) (cq q) ≠ 0).card := by
  congr 1
  ext q
  rw [mem_filter, mem_filter, vstar_black hL]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos (show blackEnd hL q = b from h)]
    exact one_ne_zero
  · exact of_not_not fun h1 => h (if_neg h1)

/-- **The patch of the figure** (`L = 1`): `24` data qubits, `8` faces and `8` black vertices.  In lexicographic order the
vertices `1`, `7` and `8` are `(0, 0)`, `(3, 1)` and `(3, 3)`, and their blocks have `2`, `3` and `2` data qubits.  With the
cycle as expander graph, the new check of vertex `8` is the product of the checks `1`, `7` and `8` and acts on seven data
qubits. -/
theorem smallest_patch (hL : 1 ≤ 1) : Fintype.card (AnnQ 1) = 24 ∧ Fintype.card (AnnF 1) = 8 ∧ Fintype.card (AnnBlack 1) = 8 ∧
    (∀ i j, i < j ↔ LexLt (number1 i).1 (number1 j).1) ∧
    cv (number1 0).1 = (0, 0) ∧ cv (number1 6).1 = (3, 1) ∧ cv (number1 7).1 = (3, 3) ∧
    (univ.filter fun q => (annulus 1 hL).own q = number1 0).card = 2 ∧
    (univ.filter fun q => (annulus 1 hL).own q = number1 6).card = 3 ∧
    (univ.filter fun q => (annulus 1 hL).own q = number1 7).card = 2 ∧
    IsC1Expander cycle1 ∧
    recombBin cycle1 (number1 7) = vertexBin (number1 7).1 + (vertexBin (number1 0).1 + vertexBin (number1 6).1) ∧
    (bsupp (recombBin cycle1 (number1 7))).card = 7 := by
  classical
  have h8 : recombBin cycle1 (number1 7) = vertexBin (number1 7).1 + (vertexBin (number1 0).1 + vertexBin (number1 6).1) := by
    have h1 : (univ.filter fun u : AnnBlack 1 => LexLt u.1 (number1 7).1 ∧ cycle1.Adj u (number1 7)) = {number1 0, number1 6} := by
      ext u
      obtain ⟨i, rfl⟩ := number1.surjective u
      rw [mem_filter, mem_insert, mem_singleton, number1.injective.eq_iff, number1.injective.eq_iff, cycle1_adj, SimpleGraph.adj_comm, cycle_last]
      refine ⟨fun h => h.2.2, fun h => ⟨mem_univ _, ?_, h⟩⟩
      refine (black1_lt i 7).mp ?_
      rcases h with rfl | rfl <;> decide
    unfold recombBin
    congr 1
    refine Eq.trans (sum_congr ?_ fun _ _ => rfl) (sum_pair fun h => ?_)
    · refine Eq.trans ?_ h1
      congr
    · exact absurd (number1.injective h) (by decide)
  refine ⟨(card_annQ hL).trans (by norm_num), card_annF.trans (by norm_num), ?_, black1_lt, rfl, rfl, rfl, ?_, ?_, ?_, ?_, h8, ?_⟩
  · rw [← Fintype.card_congr number1, Fintype.card_fin]
  · rw [block_one]
    decide +kernel
  · rw [block_one]
    decide +kernel
  · rw [block_one]
    decide +kernel
  · constructor
    · intro v
      obtain ⟨i, rfl⟩ := number1.surjective v
      refine le_trans ?_ (permGraph_degree cycleTuple i)
      refine card_le_card_of_injOn number1.symm (fun u hu => ?_) number1.symm.injective.injOn
      obtain ⟨j, rfl⟩ := number1.surjective u
      have h1 := (mem_filter.mp (mem_coe.mp hu)).2
      rw [cycle1_adj] at h1
      rw [Equiv.symm_apply_apply]
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h1⟩)
    · intro S h1 h2
      have h3 : (S.map number1.symm.toEmbedding).card = S.card := card_map _
      have h4 := first_eight.1 (S.map number1.symm.toEmbedding) (by rw [h3]; exact h1)
        (by rw [h3, Fintype.card_congr number1]; exact h2)
      rw [h3] at h4
      refine h4.trans ?_
      have h5 : (outNbhd (permGraph cycleTuple) (S.map number1.symm.toEmbedding)).card ≤ (outNbhd cycle1 S).card := by
        refine card_le_card_of_injOn number1 (fun i hi => ?_) number1.injective.injOn
        obtain ⟨h6, j, h7, h8⟩ := (mem_outNbhd _ _ _).mp (mem_coe.mp hi)
        obtain ⟨u, hu, rfl⟩ := mem_map.mp h7
        refine mem_coe.mpr ((mem_outNbhd _ _ _).mpr ⟨fun h9 => h6 (mem_map.mpr ⟨_, h9, number1.symm_apply_apply i⟩), u, hu, ?_⟩)
        have h10 := (cycle1_adj (number1.symm u) i).mpr h8
        rwa [Equiv.apply_symm_apply] at h10
      exact_mod_cast h5
  · rw [h8, vertexBin_eq, vertexBin_eq, vertexBin_eq, ← tvec_add, ← tvec_add, card_tvec]
    decide +kernel

end Smallest

end C3.Annulus
