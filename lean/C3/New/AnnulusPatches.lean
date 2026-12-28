import C3.New.AnnulusTheorem
import C3.New.Tiles
import C3.New.CutGraph

/-!
# One circuit for every expander, and several patches

* `one_circuit`: one circuit on the `(6 L + 1) × (6 L + 1)` grid measures the surface code checks and acts on
  `32 L² + 16 L - 1` sites; for every graph on the black vertices the same circuit with a linear map on its outcomes
  measures the recombined list.
* `card_black`: there are `4 L (L + 1)` black vertices.
* `several_patches`: Corollary 31.
-/

set_option linter.unusedSectionVars false

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

section OneCircuit

variable {L : ℕ}

/-- The sites of the data qubits and of the check qubits of one patch. -/
def layout (L : ℕ) (hL : 1 ≤ L) : (annulus L hL).Layout (6 * L + 1) (6 * L + 1) where
  pq := posQ
  pc := posC
  pq_inj := posQ_inj
  pc_inj := posC_inj
  ne := posQ_ne_posC
  pq_lt := posQ_lt hL
  pc_lt := posC_lt
  near := near_row hL

/-- `n - 1` checks. -/
lemma card_checks (hL : 1 ≤ L) :
    Fintype.card (AnnBlack L) + Fintype.card (AnnWhiteRet L) + Fintype.card (AnnF L) + 1 = 16 * L ^ 2 + 8 * L := by
  rw [← card_annQ hL, card_annulus hL]

/-- **One circuit for every graph.**  The quantum circuit does not depend on the graph on the black vertices, which enters
only the linear map from the outcomes to the reported bits.  All operations act on the data qubits and on one check qubit for
every check, `32 L² + 16 L - 1` sites in total. -/
theorem one_circuit (L : ℕ) (hL : 1 ≤ L) :
    ∃ (pos : AnnQ L ↪ Fin (6 * L + 1) × Fin (6 * L + 1))
      (c : HwCircuit (gridGraph (6 * L + 1) (6 * L + 1)) pos (Fin ((annulus L hL).list Eq).r → ZMod 2))
      (A : Finset (Fin (6 * L + 1) × Fin (6 * L + 1))),
      (∀ q, (((pos q).1 : ℕ), ((pos q).2 : ℕ)) = posQ q) ∧ c.IsExact ((annulus L hL).list Eq) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 ∧
      A.card = 32 * L ^ 2 + 16 * L - 1 ∧ (c.AllPrims fun p => p.sites ⊆ A) ∧
      ∀ E : SimpleGraph (AnnBlack L), ∃ M : Matrix (Fin (annList L E).r) (Fin ((annulus L hL).list Eq).r) (ZMod 2),
        (∀ i, (annList L E).bin i = ∑ j, M i j • ((annulus L hL).list Eq).bin j) ∧ (recast M.mulVec c).IsExact (annList L E) ∧
        (recast M.mulVec c).IsDBTCircuit ∧ (recast M.mulVec c).depth ≤ 13 := by
  obtain ⟨pos, c, A, h1, h2, h3, h4, h5, h6, -, h7⟩ := (layout L hL).circuits ⟨Nat.succ_pos _, Nat.succ_pos _⟩
  refine ⟨pos, c, A, h1, h2, h3, h4, ?_, h6, fun E => ?_⟩
  · have h8 := card_checks hL
    rw [h5, card_annQ hL]
    have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
    omega
  · rw [annList_eq hL E]
    exact h7 _ _ (BlockCode.mixP_unitri E lexOrd)

end OneCircuit

/-! ### The number of black vertices -/

section Black

variable {L : ℕ}

/-- **`4 L (L + 1)` black vertices**, and as many white vertices. -/
theorem card_black (hL : 1 ≤ L) : Fintype.card (AnnBlack L) = 4 * L * (L + 1) := by
  classical
  let f : ℕ → ℤ := fun i => (-1) ^ i
  let c : AnnV L → ℕ × ℕ := fun v => ((v.1.1 : ℕ), (v.1.2 : ℕ))
  have hc : Function.Injective c := by
    intro v v' h
    have h1 : ((v.1.1 : ℕ), (v.1.2 : ℕ)) = ((v'.1.1 : ℕ), (v'.1.2 : ℕ)) := h
    rw [Prod.mk.injEq] at h1
    exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
  let S : Finset (ℕ × ℕ) := (Finset.range (3 * L + 1) ×ˢ Finset.range (3 * L + 1)) \ (Finset.Ico (L + 1) (2 * L) ×ˢ Finset.Ico (L + 1) (2 * L))
  have hS : Finset.univ.map ⟨c, hc⟩ = S := by
    ext ⟨i, j⟩
    rw [Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, S, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    have h1 := vert_iff hL (i : ℤ) (j : ℤ)
    constructor
    · rintro ⟨v, hv⟩
      have h2 : cv v = ((i : ℤ), (j : ℤ)) := by
        have h3 : ((v.1.1 : ℕ), (v.1.2 : ℕ)) = (i, j) := hv
        rw [Prod.mk.injEq] at h3
        change (((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ)) = _
        rw [h3.1, h3.2]
      have h3 := h1.mpr ⟨v, h2⟩
      unfold VertE at h3
      omega
    · intro h2
      obtain ⟨v, hv⟩ := h1.mp (by unfold VertE; omega)
      refine ⟨v, ?_⟩
      have h3 : (((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ)) = ((i : ℤ), (j : ℤ)) := hv
      rw [Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj] at h3
      exact Prod.ext h3.1 h3.2
  have hsum : ∑ v : AnnV L, f (v.1.1 : ℕ) * f (v.1.2 : ℕ) = 0 := by
    have h1 : ∑ v : AnnV L, f (v.1.1 : ℕ) * f (v.1.2 : ℕ) = ∑ p ∈ S, f p.1 * f p.2 := by
      rw [← hS, Finset.sum_map]
      rfl
    have hsub : Finset.Ico (L + 1) (2 * L) ×ˢ Finset.Ico (L + 1) (2 * L) ⊆ Finset.range (3 * L + 1) ×ˢ Finset.range (3 * L + 1) := by
      intro ⟨i, j⟩ h
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at h ⊢
      omega
    have h2 := Finset.sum_sdiff (f := fun p : ℕ × ℕ => f p.1 * f p.2) hsub
    have h3 : ∀ A : Finset ℕ, ∑ p ∈ A ×ˢ A, f p.1 * f p.2 = (∑ i ∈ A, f i) ^ 2 := by
      intro A
      rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    rw [h3, h3] at h2
    have h4 : ∑ i ∈ Finset.Ico (L + 1) (2 * L), f i = f (L + 1) * ∑ i ∈ Finset.range (L - 1), f i := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * L - (L + 1) = L - 1 by omega, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_add _ _ _
    have h5 : (f (L + 1)) ^ 2 = 1 := by
      change ((-1 : ℤ) ^ (L + 1)) ^ 2 = 1
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h6 : (∑ i ∈ Finset.range (3 * L + 1), f i) = ∑ i ∈ Finset.range (L - 1), f i := by
      change ∑ i ∈ Finset.range (3 * L + 1), (-1 : ℤ) ^ i = ∑ i ∈ Finset.range (L - 1), (-1 : ℤ) ^ i
      rw [neg_one_geom_sum, neg_one_geom_sum]
      refine if_congr ?_ rfl rfl
      rw [Nat.even_iff, Nat.even_iff]
      omega
    rw [h4, mul_pow, h5, one_mul, h6] at h2
    rw [h1]
    linarith
  have hsplit : ∑ v : AnnV L, f (v.1.1 : ℕ) * f (v.1.2 : ℕ) = (Fintype.card (AnnBlack L) : ℤ) - Fintype.card {v : AnnV L // ¬ IsBlack v} := by
    have h1 : ∀ v : AnnV L, f (v.1.1 : ℕ) * f (v.1.2 : ℕ) = if IsBlack v then 1 else -1 := by
      intro v
      change (-1 : ℤ) ^ (v.1.1 : ℕ) * (-1) ^ (v.1.2 : ℕ) = _
      rw [← pow_add]
      by_cases h : IsBlack v
      · rw [if_pos h]
        exact Even.neg_one_pow (Nat.even_iff.mpr h)
      · rw [if_neg h]
        have h2 : ((v.1.1 : ℕ) + (v.1.2 : ℕ)) % 2 ≠ 0 := h
        exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_ite, Finset.sum_const, Finset.sum_const, Fintype.card_subtype, Fintype.card_subtype]
    simp [sub_eq_add_neg]
  have h1 := card_annV hL
  rw [hsum] at hsplit
  have h2 : Fintype.card (AnnBlack L) = Fintype.card {v : AnnV L // ¬ IsBlack v} := by omega
  have h3 : Fintype.card {v : AnnV L // ¬ IsBlack v} = Fintype.card (AnnV L) - Fintype.card (AnnBlack L) := Fintype.card_subtype_compl _
  have h5 : Fintype.card (AnnBlack L) ≤ Fintype.card (AnnV L) := Fintype.card_subtype_le _
  have h4 : 4 * L * (L + 1) = 4 * L ^ 2 + 4 * L := by ring
  rw [h4]
  omega

theorem card_white (hL : 1 ≤ L) : Fintype.card (AnnWhiteRet L) + 1 = 4 * L * (L + 1) := by
  have h1 := card_retained hL
  have h2 := card_black hL
  have h4 : 4 * L * (L + 1) = 4 * L ^ 2 + 4 * L := by ring
  omega

end Black

end C3.Annulus

namespace C3.BlockCode

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### The tensor product -/

section Tensor

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F]
  (C : BlockCode D B W F) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Pauli operator on one copy. -/
def embed (i : ι) (v : BinVec D) : BinVec (ι × D) := fun p => if p.1.1 = i then v (p.1.2, p.2) else 0

lemma part_surj : Function.Surjective (part (B := B) (W := W) (F := F) (ι := ι)) := by
  rintro ⟨i, b | w | f⟩
  · exact ⟨.inl (i, b), rfl⟩
  · exact ⟨.inr (.inl (i, w)), rfl⟩
  · exact ⟨.inr (.inr (i, f)), rfl⟩

lemma copies_check (x : (ι × B) ⊕ (ι × W) ⊕ (ι × F)) :
    tvec (kind x) ((C.copies ι).row Eq x) = embed (part x).1 (tvec (kind (part x).2) (C.row Eq (part x).2)) := by
  classical
  funext ⟨⟨i, q⟩, s⟩
  have key : (C.copies ι).row Eq x (i, q) = if i = (part x).1 then C.row Eq (part x).2 q else 0 := by
    rcases x with b | w | f
    · rw [(C.copies ι).row_black]
      change _ = if i = b.1 then C.row Eq (.inl b.2) q else 0
      rw [C.row_black]
      by_cases h : i = b.1
      · rw [if_pos h]
        exact if_congr ⟨fun h1 => congrArg Prod.snd h1, fun h1 => Prod.ext h h1⟩ rfl rfl
      · rw [if_neg h, if_neg fun h1 => h (congrArg Prod.fst h1)]
    · exact if_congr eq_comm rfl rfl
    · exact if_congr eq_comm rfl rfl
  have h2 : kind x = kind (part x).2 := by rcases x with b | w | f <;> rfl
  change (if s = (bif kind x then 1 else 0) then (C.copies ι).row Eq x (i, q) else 0) =
    if i = (part x).1 then (if s = (bif kind (part x).2 then 1 else 0) then C.row Eq (part x).2 q else 0) else 0
  rw [key, h2]
  split_ifs <;> rfl

/-- **The copies are a tensor product**: the stabilizer space is generated by the checks of the code on every copy. -/
theorem copies_space : ((C.copies ι).list Eq).space =
    Submodule.span (ZMod 2) (Set.range fun p : ι × Fin (C.list Eq).r => embed p.1 ((C.list Eq).bin p.2)) := by
  refine cssOf_space.trans ?_
  congr 1
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨((part x).1, (order (B ⊕ W ⊕ F)).symm (part x).2), ?_⟩
    change embed (part x).1 (tvec (kind (order (B ⊕ W ⊕ F) ((order (B ⊕ W ⊕ F)).symm (part x).2)))
      (C.row Eq (order (B ⊕ W ⊕ F) ((order (B ⊕ W ⊕ F)).symm (part x).2)))) = _
    rw [Equiv.apply_symm_apply]
    exact (C.copies_check x).symm
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨x, hx⟩ := part_surj (i, order (B ⊕ W ⊕ F) j)
    refine ⟨x, ?_⟩
    change tvec (kind x) ((C.copies ι).row Eq x) = embed i (tvec (kind (order (B ⊕ W ⊕ F) j)) (C.row Eq (order (B ⊕ W ⊕ F) j)))
    rw [C.copies_check x, hx]

/-- **No cost between copies.**  A region that consists of all data qubits of some of the copies has `χ_U = 0`. -/
theorem copies_chi (J : Finset ι) :
    chi ((C.copies ι).list Eq).space ((Finset.univ.filter fun p : ι × D => p.1 ∈ J : Finset (ι × D)) : Set (ι × D)) = 0 := by
  classical
  refine Nat.le_zero.mp ((chi_le_crossCount _ _).trans (le_of_eq ?_))
  unfold crossCount
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h => ?_)
  obtain ⟨⟨p, hp, hpJ⟩, p', hp', hpJ'⟩ := h
  have key : ∀ p ∈ bsupp (((C.copies ι).list Eq).bin j), (part (order ((ι × B) ⊕ (ι × W) ⊕ (ι × F)) j)).1 = p.1 := by
    intro p hp
    exact (row_part _ p ((bsupp_tvec _ _ _).mp hp)).1
  refine hpJ' ?_
  rw [Finset.mem_coe, Finset.mem_filter] at hpJ ⊢
  exact ⟨Finset.mem_univ _, by rw [← key p' hp', key p hp]; exact hpJ.2⟩

end Tensor

end C3.BlockCode

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Several patches -/

section Several

variable {L : ℕ}

lemma dist_X (hL : 1 ≤ L) : (annulus L hL).DistX (L + 1) := annulus_X hL

lemma dist_Z (hL : 1 ≤ L) : (annulus L hL).DistZ (L + 1) := by
  intro z hb hw
  refine annulus_Z hL z fun i => ?_
  rcases i with b | w
  · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hb b)
    change (if (annulus L hL).own q = b then (1 : ZMod 2) else 0) * z q = _
    rw [ite_mul, one_mul, zero_mul]
  · exact hw w

lemma dpath_card : (Finset.univ.filter fun q : AnnQ L => dpath L none (cq q) ≠ 0).card ≤ L + 1 := by
  rw [← Finset.card_range (L + 1)]
  have key : ∀ q ∈ Finset.univ.filter (fun q : AnnQ L => dpath L none (cq q) ≠ 0), cq q = (0, (L : ℤ), (cq q).2.2) ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := by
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

/-- **The distance of `m` patches.** -/
theorem patches_distance (hL : 1 ≤ L) {m : ℕ} (hm : 1 ≤ m) : (((annulus L hL).copies (Fin m)).list Eq).distance = (L + 1 : ℕ) := by
  refine le_antisymm ?_ (((annulus L hL).copies (Fin m)).distance_ge (L + 1) (BlockCode.copies_distX (dist_X hL)) (BlockCode.copies_distZ (dist_Z hL)))
  refine (BlockCode.copies_distance_le (⟨0, hm⟩ : Fin m) (fun q => dpath L none (cq q)) (fun q => loop L 0 (cq q)) (fun f => ?_) (fun b => ?_)
    (fun w => ?_) ?_).trans (by exact_mod_cast dpath_card)
  · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (dpath_face hL f)
  · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv b.1))
    rw [vstar_black hL, mul_ite, mul_one, mul_zero]
    rfl
  · exact (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (loop_star hL (Nat.zero_le L) (cv w.1))
  · refine fun h => one_ne_zero ((loop_dpath hL).symm.trans (Eq.trans (Finset.sum_congr rfl fun q _ => mul_comm _ _) h))

lemma patches_k (hL : 1 ≤ L) (m : ℕ) : (((annulus L hL).copies (Fin m)).list Eq).k = m := by
  have h1 := card_checks hL
  refine (cssOf_k (((annulus L hL).copies (Fin m)).indep (BlockCode.unitri_eq fun _ => 0))).trans ?_
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    card_annQ hL, ← h1]
  refine Nat.sub_eq_of_eq_add ?_
  ring

/-- `⌈√m⌉² ≤ 2 m`. -/
lemma ceil_sqrt {m : ℕ} (hm : 1 ≤ m) : m ≤ ⌈Real.sqrt m⌉₊ * ⌈Real.sqrt m⌉₊ ∧ ⌈Real.sqrt m⌉₊ * ⌈Real.sqrt m⌉₊ ≤ 2 * m := by
  have h1 : Real.sqrt m ≤ ⌈Real.sqrt m⌉₊ := Nat.le_ceil _
  have h2 : (⌈Real.sqrt m⌉₊ : ℝ) < Real.sqrt m + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h3 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have h4 := Real.sqrt_nonneg (m : ℝ)
  constructor
  · have h5 : (m : ℝ) ≤ (⌈Real.sqrt m⌉₊ : ℝ) * ⌈Real.sqrt m⌉₊ := h3.symm.le.trans (mul_le_mul h1 h1 h4 (h4.trans h1))
    exact_mod_cast h5
  · generalize ⌈Real.sqrt m⌉₊ = s at h1 h2 ⊢
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · omega
    obtain ⟨x, rfl⟩ : ∃ x, s = x + 1 := ⟨s - 1, by omega⟩
    have h5 : (x : ℝ) < Real.sqrt m := by
      push_cast at h2
      linarith
    have h6 : (x : ℝ) * x < m := by
      rw [← h3]
      exact mul_self_lt_mul_self (Nat.cast_nonneg x) h5
    have h7 : x * x < m := by exact_mod_cast h6
    nlinarith [Nat.zero_le (x * x), sq_nonneg ((x : ℤ) - 1)]

/-- `N < 9 n / 2`. -/
lemma patches_side {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    ((⌈Real.sqrt m⌉₊ * (6 * L + 1) : ℕ) : ℝ) ^ 2 < 9 / 2 * ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) := by
  have h1 := (ceil_sqrt hm).2
  generalize ⌈Real.sqrt m⌉₊ = s at h1 ⊢
  have h2 : ((s * s : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast at h2 ⊢
  have h3 : ((6 : ℝ) * L + 1) ^ 2 < 9 / 4 * (16 * L ^ 2 + 8 * L) := by nlinarith
  calc ((s : ℝ) * (6 * (L : ℝ) + 1)) ^ 2 = ((s : ℝ) * s) * (6 * (L : ℝ) + 1) ^ 2 := by ring
    _ ≤ (2 * (m : ℝ)) * (6 * (L : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ < (2 * (m : ℝ)) * (9 / 4 * (16 * (L : ℝ) ^ 2 + 8 * L)) := mul_lt_mul_of_pos_left h3 (by linarith)
    _ = 9 / 2 * ((m : ℝ) * (16 * (L : ℝ) ^ 2 + 8 * L)) := by ring

/-- The rate and `k d² / n`. -/
lemma patches_rate {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) :
    (m : ℝ) / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) = 1 / (16 * L ^ 2 + 8 * L) ∧
    (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) = (L + 1) ^ 2 / (16 * L ^ 2 + 8 * L) ∧
    1 / 16 < (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) ∧
    (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) ≤ 1 / 6 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h0 : (0 : ℝ) < 16 * L ^ 2 + 8 * L := by nlinarith
  have h1 : (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) = (L + 1) ^ 2 / (16 * L ^ 2 + 8 * L) := by
    push_cast
    exact mul_div_mul_left _ _ hm'.ne'
  refine ⟨?_, h1, ?_, ?_⟩
  · push_cast
    rw [div_eq_div_iff (mul_pos hm' h0).ne' h0.ne']
    ring
  · rw [h1, lt_div_iff₀ h0]
    nlinarith
  · rw [h1, div_le_iff₀ h0]
    nlinarith

/-- **Corollary 31.**  For all `m, L ≥ 1`: `m` patches with holes form a CSS code `[[m (16 L² + 8 L), m, L + 1]]`.  For every
expander graph on the black vertices of all patches and every order of them, the recombined checks are an independent
generating set of the same signed stabilizer group with weight at most `132`, at most `36` checks at a qubit and edge
expansion `1 / 18`.  One circuit on a square grid of side `⌈√m⌉ (6 L + 1)` with thirteen layers measures all these lists up
to a linear map on the outcomes. -/
theorem several_patches (m L : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) :
    Fintype.card (Fin m × AnnQ L) = m * (16 * L ^ 2 + 8 * L) ∧
    (((annulus L hL).copies (Fin m)).list Eq).k = m ∧ (((annulus L hL).copies (Fin m)).list Eq).distance = (L + 1 : ℕ) ∧
    (∃ E : SimpleGraph (Fin m × AnnBlack L), IsC1Expander E) ∧
    (∀ (E : SimpleGraph (Fin m × AnnBlack L)) (ord : Fin m × AnnBlack L → ℕ), IsC1Expander E → Function.Injective ord →
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).Commuting ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).Indep ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).IsCSS ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).space = (((annulus L hL).copies (Fin m)).list Eq).space ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).proj 0 = (((annulus L hL).copies (Fin m)).list Eq).proj 0 ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).k = m ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).distance = (L + 1 : ℕ) ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).WeightLE 132 ∧
      (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).IncidenceLE 36 ∧
      ∀ A : Finset (Fin m × AnnQ L), 0 < A.card → (A.card : ℝ) ≤ (Fintype.card (Fin m × AnnQ L) : ℝ) / 2 →
        (A.card : ℝ) / 18 ≤ edgeBdryCard (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).tannerGraph A) ∧
    (∃ (pos : Fin m × AnnQ L ↪ Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)) × Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)))
      (c : HwCircuit (gridGraph (⌈Real.sqrt m⌉₊ * (6 * L + 1)) (⌈Real.sqrt m⌉₊ * (6 * L + 1))) pos
        (Fin (((annulus L hL).copies (Fin m)).list Eq).r → ZMod 2))
      (A : Finset (Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)) × Fin (⌈Real.sqrt m⌉₊ * (6 * L + 1)))),
      c.IsExact (((annulus L hL).copies (Fin m)).list Eq) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 ∧
      A.card + m = 2 * (m * (16 * L ^ 2 + 8 * L)) ∧ (c.AllPrims fun p => p.sites ⊆ A) ∧
      ∀ (E : SimpleGraph (Fin m × AnnBlack L)) (ord : Fin m × AnnBlack L → ℕ),
        ∃ M : Matrix (Fin (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)).r)
          (Fin (((annulus L hL).copies (Fin m)).list Eq).r) (ZMod 2),
          (recast M.mulVec c).IsExact (((annulus L hL).copies (Fin m)).list (BlockCode.mixP E ord)) ∧
          (recast M.mulVec c).IsDBTCircuit ∧ (recast M.mulVec c).depth ≤ 13) ∧
    ((⌈Real.sqrt m⌉₊ * (6 * L + 1) : ℕ) : ℝ) ^ 2 < 9 / 2 * ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) ∧
    (m : ℝ) / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) = 1 / (16 * L ^ 2 + 8 * L) ∧
    (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) = (L + 1) ^ 2 / (16 * L ^ 2 + 8 * L) ∧
    1 / 16 < (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) ∧
    (m : ℝ) * ((L + 1 : ℕ) : ℝ) ^ 2 / ((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) ≤ 1 / 6 := by
  have hcard : Fintype.card (Fin m × AnnQ L) = m * (16 * L ^ 2 + 8 * L) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_annQ hL]
  have hk := patches_k hL m
  have hd := patches_distance hL hm
  obtain ⟨r1, r2, r3, r4⟩ := patches_rate hm hL
  have hE : ∃ E : SimpleGraph (Fin m × AnnBlack L), IsC1Expander E := by
    refine expander_exists ?_
    rw [Fintype.card_prod, Fintype.card_fin, card_black hL]
    have h1 : 2 ≤ L * (L + 1) := by nlinarith
    calc 2 ≤ 1 * (4 * L * (L + 1)) := by nlinarith
      _ ≤ m * (4 * L * (L + 1)) := Nat.mul_le_mul_right _ hm
  refine ⟨hcard, hk, hd, hE, fun E ord hE hord => ?_, ?_, patches_side hm hL, r1, r2, r3, r4⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := ((annulus L hL).copies (Fin m)).recombined E hE ord hord
    refine ⟨n1, n2, n3, n4, n5, ?_, ?_, n6, n7, n8⟩
    · unfold PauliList.k at hk ⊢
      rw [n4]
      exact hk
    · rw [distance_congr n1 n2 (((annulus L hL).copies (Fin m)).commuting Eq)
        (((annulus L hL).copies (Fin m)).indep (BlockCode.unitri_eq fun _ => 0)) n4, hd]
  · have hs := (ceil_sqrt hm).1
    have hs0 : 0 < ⌈Real.sqrt m⌉₊ := Nat.pos_of_ne_zero fun h => by rw [h] at hs; omega
    obtain ⟨pos, c, A, -, h2, h3, h4, h5, h6, -, h7⟩ :=
      ((layout L hL).tiles m ⌈Real.sqrt m⌉₊ hs).circuits ⟨Nat.mul_pos hs0 (Nat.succ_pos _), Nat.mul_pos hs0 (Nat.succ_pos _)⟩
    refine ⟨pos, c, A, h2, h3, h4, ?_, h6, fun E ord => ?_⟩
    · have h8 := card_checks hL
      rw [h5, hcard, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ← h8]
      ring
    · obtain ⟨M, -, f2, f3, f4⟩ := h7 _ _ (BlockCode.mixP_unitri E ord)
      exact ⟨M, f2, f3, f4⟩

/-- **No depth bound of order `n / √N`** for the patches: for every `κ > 0` the bound `κ n / √N` exceeds the depth
thirteen of the circuits as soon as `n` is large, for all `m` and `L`. -/
theorem patches_no_bound (κ : ℝ) (hκ : 0 < κ) : ∃ n₀ : ℕ, ∀ m L : ℕ, 1 ≤ m → 1 ≤ L → n₀ ≤ m * (16 * L ^ 2 + 8 * L) →
    13 < κ * (((m * (16 * L ^ 2 + 8 * L) : ℕ) : ℝ) / Real.sqrt (((⌈Real.sqrt m⌉₊ * (6 * L + 1) : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (9 / 2 * (13 / κ) ^ 2)
  refine ⟨n₀, fun m L hm hL hn => ?_⟩
  have h1 := patches_side hm hL
  set n : ℕ := m * (16 * L ^ 2 + 8 * L) with hn'
  set a : ℕ := ⌈Real.sqrt m⌉₊ * (6 * L + 1)
  have hn1 : 9 / 2 * (13 / κ) ^ 2 < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have ha : 0 < (a : ℝ) := by
    have hs := (ceil_sqrt hm).1
    have hs0 : 0 < ⌈Real.sqrt m⌉₊ := Nat.pos_of_ne_zero fun h => by rw [h] at hs; omega
    exact_mod_cast Nat.mul_pos hs0 (Nat.succ_pos _)
  rw [Real.sqrt_sq ha.le, ← div_lt_iff₀' hκ, lt_div_iff₀ ha]
  have h2 : 0 < 13 / κ := div_pos (by norm_num) hκ
  have h3 : (13 / κ * a) ^ 2 < (n : ℝ) ^ 2 := by
    calc (13 / κ * a) ^ 2 = (13 / κ) ^ 2 * (a : ℝ) ^ 2 := by ring
      _ < (13 / κ) ^ 2 * (9 / 2 * n) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = (9 / 2 * (13 / κ) ^ 2) * n := by ring
      _ ≤ n * n := mul_le_mul_of_nonneg_right hn1.le (Nat.cast_nonneg n)
      _ = (n : ℝ) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg n) h3

end Several

end C3.Annulus
