import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import IntrinsicCost.Upstream.Lemma33

/-!
# The intrinsic cut cost: symmetry, submodularity, and prefixes of small blocks

This file contains the coding-theoretic half of the lower bound of Theorem 25 of
arXiv:2609.39705v3.  Everything is stated for the cut cost `chi` of the binary stabilizer space.

* `chi_compl`, `chi_empty`, `chi_univ`: symmetry and normalisation;
* `chi_submodular`: `χ(U ∪ W) + χ(U ∩ W) ≤ χ(U) + χ(W)`;
* `chi_diff_le`: `χ(P' \ P) ≤ χ(P) + χ(P')`;
* `two_k_le_sum_chi`: if the data are partitioned into blocks smaller than the distance, the
  costs of the blocks add up to at least `2k`;
* `k_le_sum_chi_prefix`: hence the costs of the interior prefixes add up to at least `k`;
* `exists_prefix_chi`: so one interior prefix has cost at least `k / (t - 1)`.
-/

namespace IntrinsicCost

open IntrinsicCutCost Module Finset

section Space

variable {D : Type*} (S : Submodule (ZMod 2) (BinVec D))

lemma mem_supportedIn_iff {U : Set D} {v : BinVec D} :
    v ∈ supportedIn S U ↔ v ∈ S ∧ ∀ q, q ∉ U → ∀ i, v (q, i) = 0 := Iff.rfl

lemma supportedIn_mono {U W : Set D} (h : U ⊆ W) : supportedIn S U ≤ supportedIn S W :=
  fun _ hv => ⟨hv.1, fun q hq i => hv.2 q (fun hq' => hq (h hq')) i⟩

lemma supportedIn_inf (U W : Set D) :
    supportedIn S U ⊓ supportedIn S W = supportedIn S (U ∩ W) := by
  ext v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.1, fun q hq i => ?_⟩
    by_cases hU : q ∈ U
    · exact h2.2 q (fun hW => hq ⟨hU, hW⟩) i
    · exact h1.2 q hU i
  · intro h
    exact ⟨supportedIn_mono S Set.inter_subset_left h, supportedIn_mono S Set.inter_subset_right h⟩

lemma supportedIn_univ : supportedIn S Set.univ = S := by
  ext v
  exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => absurd (Set.mem_univ q) hq⟩⟩

lemma supportedIn_empty : supportedIn S (∅ : Set D) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  funext p
  exact hv.2 p.1 (Set.notMem_empty _) p.2

variable [Finite D]

/-- Supermodularity of `U ↦ dim S_U`. -/
lemma finrank_supportedIn_add_le (U W : Set D) :
    finrank (ZMod 2) (supportedIn S U) + finrank (ZMod 2) (supportedIn S W) ≤
      finrank (ZMod 2) (supportedIn S (U ∪ W)) + finrank (ZMod 2) (supportedIn S (U ∩ W)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (supportedIn S U) (supportedIn S W)
  rw [supportedIn_inf] at h1
  have h2 : supportedIn S U ⊔ supportedIn S W ≤ supportedIn S (U ∪ W) :=
    sup_le (supportedIn_mono S Set.subset_union_left) (supportedIn_mono S Set.subset_union_right)
  have h3 := Submodule.finrank_mono h2
  omega

omit [Finite D] in
lemma finrank_supportedIn_empty : finrank (ZMod 2) (supportedIn S (∅ : Set D)) = 0 := by
  rw [supportedIn_empty, finrank_bot]

lemma finrank_supportedIn_add_of_disjoint {U W : Set D} (h : Disjoint U W) :
    finrank (ZMod 2) (supportedIn S U) + finrank (ZMod 2) (supportedIn S W) ≤
      finrank (ZMod 2) (supportedIn S (U ∪ W)) := by
  have h1 := finrank_supportedIn_add_le S U W
  rwa [Set.disjoint_iff_inter_eq_empty.mp h, finrank_supportedIn_empty, add_zero] at h1

/-- The truncated subtractions in the definition of `chi` never truncate. -/
lemma chi_add_finrank (U : Set D) :
    chi S U + finrank (ZMod 2) (supportedIn S U) + finrank (ZMod 2) (supportedIn S Uᶜ) =
      finrank (ZMod 2) S := by
  have h1 := finrank_supportedIn_add_of_disjoint S (disjoint_compl_right (a := U))
  have h2 : finrank (ZMod 2) (supportedIn S (U ∪ Uᶜ)) = finrank (ZMod 2) S := by
    rw [Set.union_compl_self, supportedIn_univ]
  rw [h2] at h1
  unfold chi
  omega

/-- Symmetry of the cut cost. -/
lemma chi_compl (U : Set D) : chi S Uᶜ = chi S U := by
  have h1 := chi_add_finrank S U
  have h2 := chi_add_finrank S Uᶜ
  rw [compl_compl] at h2
  omega

lemma chi_empty : chi S (∅ : Set D) = 0 := by
  have h := chi_add_finrank S (∅ : Set D)
  rw [Set.compl_empty, supportedIn_univ] at h
  omega

lemma chi_univ : chi S (Set.univ : Set D) = 0 := by
  rw [← chi_compl, Set.compl_univ, chi_empty]

/-- Submodularity of the cut cost. -/
theorem chi_submodular (U W : Set D) : chi S (U ∪ W) + chi S (U ∩ W) ≤ chi S U + chi S W := by
  have h1 := chi_add_finrank S U
  have h2 := chi_add_finrank S W
  have h3 := chi_add_finrank S (U ∪ W)
  have h4 := chi_add_finrank S (U ∩ W)
  have h5 := finrank_supportedIn_add_le S U W
  have h6 := finrank_supportedIn_add_le S Uᶜ Wᶜ
  rw [← Set.compl_inter, ← Set.compl_union] at h6
  omega

/-- The cost of a difference of regions is at most the sum of the costs. -/
theorem chi_diff_le (P P' : Set D) : chi S (P' \ P) ≤ chi S P + chi S P' := by
  have h := chi_submodular S P' Pᶜ
  rw [chi_compl, ← Set.sdiff_eq] at h
  omega

/-- Dimensions of the subspaces supported in pairwise disjoint blocks add up to at most
`dim S`. -/
lemma sum_finrank_supportedIn_le {ι : Type*} (s : Finset ι) (B : ι → Set D)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) :
    ∑ i ∈ s, finrank (ZMod 2) (supportedIn S (B i)) ≤
      finrank (ZMod 2) (supportedIn S (⋃ i ∈ s, B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, set_biUnion_insert]
    have h1 := ih fun i hi j hj => hB i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have h2 : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hB a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have h3 := finrank_supportedIn_add_of_disjoint S h2
    omega

end Space

section Code

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)

/-- A block of fewer qubits than the distance: `χ(U) + 2 dim S_U = 2 |U|`
(Lemma 3.3 of v2; correctability of small erasures). -/
lemma chi_small_block (hC : C.Commuting) (hI : C.Indep) (U : Finset D)
    (hU : (U.card : ℕ∞) < C.distance) :
    chi C.space (U : Set D) + 2 * finrank (ZMod 2) (supportedIn C.space (U : Set D)) =
      2 * U.card := by
  have h := lemma_3_3 C hC hI U
  have h1 := (h.2.1 (h.2.2.1 hU)).2
  omega

/-- **Costs of small blocks add up to `2k`.**  `B` is a partition of the data into blocks that
are smaller than the distance. -/
theorem two_k_le_sum_chi (hC : C.Commuting) (hI : C.Indep) {ι : Type*} (s : Finset ι)
    (B : ι → Finset D) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (hcover : ∀ q, ∃ i ∈ s, q ∈ B i) (hsmall : ∀ i ∈ s, ((B i).card : ℕ∞) < C.distance) :
    2 * C.k ≤ ∑ i ∈ s, chi C.space (B i : Set D) := by
  have h1 : ∑ i ∈ s, (chi C.space (B i : Set D) +
      2 * finrank (ZMod 2) (supportedIn C.space (B i : Set D))) = ∑ i ∈ s, 2 * (B i).card :=
    sum_congr rfl fun i hi => chi_small_block C hC hI (B i) (hsmall i hi)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 : ∑ i ∈ s, (B i).card = Fintype.card D := by
    rw [← card_biUnion hdisj, ← card_univ]
    congr 1
    ext q
    simpa using hcover q
  have h3 := sum_finrank_supportedIn_le C.space s (fun i => (B i : Set D))
    (fun i hi j hj hij => disjoint_coe.mpr (hdisj i hi j hj hij))
  have h4 : finrank (ZMod 2) (supportedIn C.space (⋃ i ∈ s, (B i : Set D))) ≤
      finrank (ZMod 2) C.space := Submodule.finrank_mono (fun v hv => hv.1)
  unfold PauliList.k
  omega

lemma sum_range_add_succ_le (f : ℕ → ℕ) (t : ℕ) (h0 : f 0 = 0) (ht : f t = 0) :
    ∑ j ∈ range t, (f j + f (j + 1)) = 2 * ∑ j ∈ Ico 1 t, f j := by
  have h1 : ∑ j ∈ range t, f (j + 1) = ∑ j ∈ range t, f j := by
    have := sum_range_succ f t
    have h2 := sum_range_succ' f t
    omega
  rw [sum_add_distrib, h1]
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hpos, h0]
    ring

/-- **Costs of prefixes add up to `k`.**  `P 0 = ∅ ⊆ P 1 ⊆ … ⊆ P t = D` are prefixes of the
data whose successive differences are smaller than the distance.  Then the costs of the
interior prefixes add up to at least `k`. -/
theorem k_le_sum_chi_prefix (hC : C.Commuting) (hI : C.Indep) (t : ℕ) (P : ℕ → Finset D)
    (hmono : Monotone P) (h0 : P 0 = ∅) (ht : P t = univ)
    (hsmall : ∀ j < t, ((P (j + 1) \ P j).card : ℕ∞) < C.distance) :
    C.k ≤ ∑ j ∈ Ico 1 t, chi C.space (P j : Set D) := by
  have hdisj : ∀ i ∈ range t, ∀ j ∈ range t, i ≠ j →
      Disjoint (P (i + 1) \ P i) (P (j + 1) \ P j) := by
    have key : ∀ i j, i < j → Disjoint (P (i + 1) \ P i) (P (j + 1) \ P j) := by
      intro i j hij
      rw [disjoint_left]
      intro q hq hq'
      exact (mem_sdiff.mp hq').2 (hmono (Nat.succ_le_of_lt hij) (mem_sdiff.mp hq).1)
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hcover : ∀ q, ∃ i ∈ range t, q ∈ P (i + 1) \ P i := by
    intro q
    have hex : ∃ j, q ∈ P j := ⟨t, by rw [ht]; exact mem_univ q⟩
    classical
    have h1 := Nat.find_spec hex
    have h2 : 0 < Nat.find hex := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      rw [h, h0] at h1
      exact absurd h1 (notMem_empty q)
    have h3 : Nat.find hex ≤ t := Nat.find_min' hex (by rw [ht]; exact mem_univ q)
    refine ⟨Nat.find hex - 1, mem_range.mpr (by omega), mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rwa [Nat.sub_add_cancel h2]
    · exact Nat.find_min hex (by omega)
  have h1 := two_k_le_sum_chi C hC hI (range t) (fun j => P (j + 1) \ P j) hdisj hcover
    (fun j hj => hsmall j (mem_range.mp hj))
  have h2 : ∑ j ∈ range t, chi C.space ((P (j + 1) \ P j : Finset D) : Set D) ≤
      ∑ j ∈ range t, (chi C.space (P j : Set D) + chi C.space (P (j + 1) : Set D)) := by
    refine sum_le_sum fun j _ => ?_
    rw [coe_sdiff]
    exact chi_diff_le C.space _ _
  rw [sum_range_add_succ_le (fun j => chi C.space (P j : Set D)) t
    (by simp only [h0, coe_empty]; exact chi_empty _)
    (by simp only [ht, coe_univ]; exact chi_univ _)] at h2
  omega

/-- Some interior prefix has cost at least `k / (t - 1)`: the high-cost region that is used in
the lower bound exists; it is not assumed. -/
theorem exists_prefix_chi (hC : C.Commuting) (hI : C.Indep) (hk : 0 < C.k) (t : ℕ)
    (P : ℕ → Finset D) (hmono : Monotone P) (h0 : P 0 = ∅) (ht : P t = univ)
    (hsmall : ∀ j < t, ((P (j + 1) \ P j).card : ℕ∞) < C.distance) :
    ∃ j, 1 ≤ j ∧ j < t ∧ C.k ≤ (t - 1) * chi C.space (P j : Set D) := by
  have h1 := k_le_sum_chi_prefix C hC hI t P hmono h0 ht hsmall
  by_contra hcon
  push Not at hcon
  have hne : (Ico 1 t).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at h1
    omega
  have h2 : ∑ j ∈ Ico 1 t, (t - 1) * chi C.space (P j : Set D) < ∑ _j ∈ Ico 1 t, C.k :=
    sum_lt_sum_of_nonempty hne fun j hj => hcon j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  rw [← mul_sum, sum_const, Nat.card_Ico, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_left (t - 1) h1
  omega

end Code

end IntrinsicCost
