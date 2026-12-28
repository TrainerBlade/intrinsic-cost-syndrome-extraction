import C3.New.TorusCodes
import C3.New.Retained
import Definitions.hex_fd.hex_cf.Def_IntrinsicCutCost_GrossCode

/-!
# The gross code and the two halves of its torus

* `proposition_4_1`: the statement of the lemma on the optimal choice among the given checks of the gross code, for the definitions of
  `Def_IntrinsicCutCost_GrossCode`.
* `gross_retained`: the generating set of the Supplemental Material, which omits the `X` rows 64, 65, 68, 69, 70, 71 and the `Z` rows
  46, 47, 50, 51, 52, 53, with the outcomes of the omitted checks and the operators of all sequences of outcomes.
-/

set_option linter.unusedSectionVars false

namespace C3.CutTable

open IntrinsicCutCost IntrinsicCost Matrix Finset

/-! ### Protocols for redundant lists -/

section Net

variable {D : Type} [Fintype D] [DecidableEq D] {U : Finset D}

/-- Bell pairs are sufficient for every list of checks. -/
theorem net_enough {C : PauliList D} (hC : C.Commuting) {m : ℕ} (hm : chi C.space (U : Set D) ≤ m) :
    ∃ π : NetProtocol (bipOwn U) (some ∅) (Fin C.r → ZMod 2), π.nBell = m ∧ π.IsExact C := by
  obtain ⟨A, hI, hA⟩ := exists_indep_list C
  have hAc : A.Commuting := commuting_of_space hC hA
  obtain ⟨φ, -, h2⟩ := Locc.extracts_change hAc hA.symm
  obtain ⟨π, h3, h4⟩ := (Cut38.bell_iff A hAc hI U m).mpr (by rw [hA]; exact hm)
  exact ⟨Locc.relabelNet φ π, h3, h2 Bool π.anc _ π.tree π.initAmp (Locc.init_norm π) h4⟩

/-- Bell pairs are necessary for every list of checks. -/
theorem net_needed {C : PauliList D} (hC : C.Commuting) (π : NetProtocol (bipOwn U) (some ∅) (Fin C.r → ZMod 2)) (hex : π.IsExact C) :
    chi C.space (U : Set D) ≤ π.nBell := by
  have h1 := Locc.bell_lower hC π hex {true}
  have h2 : Locc.dataOf (bipOwn U) {true} = U := by
    ext q
    rw [Locc.mem_dataOf, mem_singleton]
    exact decide_eq_true_iff
  rw [h2] at h1
  exact h1.trans ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin]))

end Net

/-! ### The numbering of the data qubits and of the checks -/

/-- The number `72 s + 6 i + j` of the data qubit or of the check `(s, i, j)`. -/
def grossCode : Coding GrossQ 144 where
  enc v := 72 * v.1.1 + (6 * v.2.1.val + v.2.2.val)
  dec i := (Fin.ofNat 2 (i / 72), ((i % 72 / 6 : ℕ) : ZMod 12), ((i % 6 : ℕ) : ZMod 6))
  enc_lt := by decide +kernel
  dec_enc := by decide +kernel
  enc_dec := by decide +kernel

/-- The number of a check as the index of a row. -/
def grossIdx (c : GrossChk) : Fin 144 := ⟨grossCode.enc c, grossCode.enc_lt c⟩

lemma supp_numbers : ∀ c : GrossChk, (grossSupp c).image grossCode.enc = (grossRows.getD (grossCode.enc c) []).toFinset := by
  decide +kernel

lemma mem_supp_iff (c : GrossChk) (q : GrossQ) : q ∈ grossSupp c ↔ grossCode.enc q ∈ grossRows.getD (grossCode.enc c) [] := by
  rw [← List.mem_toFinset, ← supp_numbers, mem_image]
  exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨p, h1, h2⟩ => enc_inj grossCode h2 ▸ h1⟩

/-- The list of all given checks in the order of their numbers. -/
abbrev grossAll : PauliList GrossQ := cssCode (kindOf 72 144) (rowsOf grossCode grossRows 144) 0

lemma kind_number : ∀ c : GrossChk, (bif Nat.ble 72 (grossCode.enc c) then 1 else 0 : Fin 2) = c.1 := by decide +kernel

lemma gross_bin (c : GrossChk) : grossBin c = grossAll.bin (grossIdx c) := by
  funext x
  change (if x.1 ∈ grossSupp c ∧ (x.2 : ℕ) = (c.1 : ℕ) then (1 : ZMod 2) else 0) =
    if x.2 = (bif Nat.ble 72 (grossCode.enc c) then 1 else 0) then (if grossCode.enc x.1 ∈ grossRows.getD (grossCode.enc c) [] then 1 else 0) else 0
  rw [kind_number c]
  by_cases h1 : x.2 = c.1
  · rw [if_pos h1]
    exact if_congr (by rw [mem_supp_iff, h1]; exact and_iff_left rfl) rfl rfl
  · rw [if_neg h1, if_neg fun h2 => h1 (Fin.ext h2.2)]

lemma gross_range : Set.range grossBin = Set.range grossAll.bin := by
  ext v
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨grossIdx c, (gross_bin c).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨grossCode.dec j.1, ?_⟩
    rw [gross_bin]
    exact congrArg grossAll.bin (Fin.ext (grossCode.enc_dec j.1 j.2))

lemma gross_space : grossList.space = grossAll.space := by
  unfold PauliList.space
  rw [← gross_range]
  congr 1
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨Fintype.equivFin GrossChk c, ?_⟩
    change grossBin ((Fintype.equivFin GrossChk).symm (Fintype.equivFin GrossChk c)) = _
    rw [Equiv.symm_apply_apply]

lemma gross_rowsOk : rowsOk 144 72 (columns 72 72 0 grossRows) 0 grossRows = true := by decide +kernel

lemma gross_len : grossRows.length = 144 := by decide +kernel

lemma gross_lt : ∀ i < grossRows.length, ∀ q ∈ grossRows.getD i [], q < 144 := fun i hi => (rowsOk_iff 144 72 _ grossRows 0 gross_rowsOk i hi).1.1

lemma grossAll_commuting : grossAll.Commuting := lists_commuting grossCode gross_len (by decide) gross_rowsOk 0

lemma grossList_commuting : grossList.Commuting := commuting_of_space grossAll_commuting gross_space

lemma gross_finrank : Module.finrank (ZMod 2) grossList.space = 132 := by
  rw [gross_space]
  exact (lists_rank grossCode (by decide) gross_len gross_lt gross_rank_all 0).1

/-- One of the two halves. -/
def grossSide (b : Bool) : Finset GrossQ := region grossCode fun q => leftHalf 12 6 6 q == b

lemma half_number : ∀ x : GrossQ, leftHalf 12 6 6 (grossCode.enc x) = decide (x.2.1.val < 6) := by decide +kernel

lemma side_true : grossSide true = grossHalf := by
  unfold grossSide region grossHalf
  refine filter_congr fun x _ => ?_
  change (leftHalf 12 6 6 (grossCode.enc x) == true) = true ↔ _
  rw [half_number]
  simp

lemma side_false : grossSide false = grossHalfᶜ := by
  ext x
  unfold grossSide region grossHalf
  rw [mem_compl, mem_filter, mem_filter]
  change _ ∧ (leftHalf 12 6 6 (grossCode.enc x) == false) = true ↔ _
  rw [half_number]
  simp

lemma gross_chi : chi grossList.space (grossHalf : Set GrossQ) = 60 := by
  rw [gross_space, ← side_true]
  exact (lists_cut grossCode (by decide) gross_len gross_lt gross_rank_all (fun q => leftHalf 12 6 6 q == true) 0).trans (by decide +kernel)

/-! ### Sets of given checks -/

/-- The packed vector of a row. -/
def grossVec (i : ℕ) : ℕ := (joint 144 72 0 grossRows).getD i 0

lemma gross_vec (c : GrossChk) : grossBin c = vecOf (pairCode 144 grossCode.enc) (grossVec (grossCode.enc c)) :=
  (gross_bin c).trans (rows_bin grossCode gross_len gross_lt 0 (grossIdx c))

/-- The size and the rank of a set of given checks from the list of their numbers. -/
lemma family_rank (T : Finset GrossChk) (l : List ℕ) (hl : l.Nodup) (hlt : ∀ i ∈ l, i < 144) (h : ∀ c, c ∈ T ↔ grossCode.enc c ∈ l) :
    T.card = l.length ∧ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (grossBin '' (T : Set GrossChk))) = rankN (144 + 144) (l.map grossVec) ∧
      (l.length = rankN (144 + 144) (l.map grossVec) → LinearIndependent (ZMod 2) fun c : ↥T => grossBin c.1) := by
  have h1 : T.card = l.length := by
    rw [← List.toFinset_card_of_nodup hl]
    refine card_bij (fun c _ => grossCode.enc c) (fun c hc => List.mem_toFinset.mpr ((h c).mp hc)) (fun p _ q _ hpq => enc_inj grossCode hpq)
      fun i hi => ?_
    have h2 := grossCode.enc_dec i (hlt i (List.mem_toFinset.mp hi))
    exact ⟨grossCode.dec i, (h _).mpr (by rw [h2]; exact List.mem_toFinset.mp hi), h2⟩
  have h2 : grossBin '' (T : Set GrossChk) = vecOf (pairCode 144 grossCode.enc) '' {a | a ∈ l.map grossVec} := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨grossCode.enc c, (h c).mp hc, (gross_vec c).symm⟩
    · rintro ⟨i, hi, rfl⟩
      have h3 := grossCode.enc_dec i (hlt i hi)
      exact ⟨grossCode.dec i, (h _).mpr (by rw [h3]; exact hi), by rw [gross_vec, h3]⟩
  have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (grossBin '' (T : Set GrossChk))) = rankN (144 + 144) (l.map grossVec) := by
    rw [h2]
    exact finrank_of_rankN (by decide) (pairCode_lt grossCode.enc_lt) (pairCode_surj fun i hi => ⟨grossCode.dec i, grossCode.enc_dec i hi⟩) _
  refine ⟨h1, h3, fun h4 => ?_⟩
  have h5 : Set.range (fun c : ↥T => grossBin c.1) = grossBin '' (T : Set GrossChk) := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c.1, c.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe, h1, h4, ← h3]
  unfold Set.finrank
  rw [h5]

/-- The numbers of the checks that are supported on one half. -/
def localRows (b : Bool) : List ℕ := (List.range 144).filter fun i => (grossRows.getD i []).all fun q => leftHalf 12 6 6 q == b

lemma local_iff (b : Bool) (c : GrossChk) : grossSupp c ⊆ grossSide b ↔ grossCode.enc c ∈ localRows b := by
  unfold localRows
  rw [List.mem_filter, List.mem_range, and_iff_right (grossCode.enc_lt c), List.all_eq_true]
  constructor
  · intro h i hi
    have h1 : i ∈ (grossSupp c).image grossCode.enc := by
      rw [supp_numbers]
      exact List.mem_toFinset.mpr hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h1
    exact (mem_filter.mp (h hq)).2
  · intro h q hq
    exact mem_filter.mpr ⟨mem_univ _, h _ ((mem_supp_iff c q).mp hq)⟩

lemma local_facts (b : Bool) : (localRows b).Nodup ∧ (∀ i ∈ localRows b, i < 144) ∧ (localRows b).length = 36 ∧
    rankN (144 + 144) ((localRows b).map grossVec) = 36 := by
  refine ⟨List.nodup_range.filter _, fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1, ?_, ?_⟩
  · cases b <;> decide +kernel
  · cases b <;> decide +kernel

lemma mem_filter_local (b : Bool) (c : GrossChk) : c ∈ (univ.filter fun c : GrossChk => grossSupp c ⊆ grossSide b) ↔ grossCode.enc c ∈ localRows b := by
  rw [mem_filter, and_iff_right (mem_univ c), local_iff]

lemma bsupp_gross (c : GrossChk) : bsupp (grossBin c) = grossSupp c := by
  ext q
  unfold bsupp grossBin
  rw [mem_filter, and_iff_right (mem_univ q)]
  by_cases h : q ∈ grossSupp c
  · refine iff_of_true ?_ h
    rcases fin2_cases c.1 with h1 | h1
    · exact Or.inl (by rw [if_pos ⟨h, by rw [h1]⟩]; exact one_ne_zero)
    · exact Or.inr (by rw [if_pos ⟨h, by rw [h1]⟩]; exact one_ne_zero)
  · exact iff_of_false (fun h1 => h1.elim (fun h2 => h2 (if_neg fun h3 => h h3.1)) fun h2 => h2 (if_neg fun h3 => h h3.1)) h

/-- The span of the checks on one half is contained in the space of the stabilizers on this half. -/
lemma local_le (b : Bool) : Submodule.span (ZMod 2) (grossBin '' ((univ.filter fun c : GrossChk => grossSupp c ⊆ grossSide b) : Set GrossChk)) ≤
    supportedIn grossList.space (grossSide b : Set GrossQ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨c, hc, rfl⟩
  have h1 : grossSupp c ⊆ grossSide b := (mem_filter.mp hc).2
  refine (IntrinsicCost.Upstream.Lemma33.l33_mem_supportedIn _ _ _).mpr ⟨?_, fun q hq i => ?_⟩
  · rw [gross_space]
    unfold PauliList.space
    rw [← gross_range]
    exact Submodule.subset_span ⟨c, rfl⟩
  · exact if_neg fun h => hq (h1 h.1)

lemma local_dims : Module.finrank (ZMod 2) (supportedIn grossList.space (grossSide true : Set GrossQ)) = 36 ∧
    Module.finrank (ZMod 2) (supportedIn grossList.space (grossSide false : Set GrossQ)) = 36 := by
  have h1 := chi_add_finrank grossList.space (grossHalf : Set GrossQ)
  rw [gross_chi, gross_finrank, ← Finset.coe_compl, ← side_true, side_true, ← side_false] at h1
  have h2 : ∀ b, 36 ≤ Module.finrank (ZMod 2) (supportedIn grossList.space (grossSide b : Set GrossQ)) := fun b => by
    obtain ⟨f1, f2, -, f4⟩ := local_facts b
    have h3 := (family_rank _ (localRows b) f1 f2 (mem_filter_local b)).2.1
    rw [f4] at h3
    rw [← h3]
    exact Submodule.finrank_mono (local_le b)
  have h3 := h2 true
  have h4 := h2 false
  rw [← side_true] at h1
  omega

/-- **The given checks on one half** are independent and generate all stabilizers supported there. -/
theorem local_basis (b : Bool) : (univ.filter fun c : GrossChk => grossSupp c ⊆ grossSide b).card = 36 ∧
    LinearIndependent (ZMod 2) (fun c : ↥(univ.filter fun c : GrossChk => grossSupp c ⊆ grossSide b) => grossBin c.1) ∧
    Submodule.span (ZMod 2) (grossBin '' ((univ.filter fun c : GrossChk => grossSupp c ⊆ grossSide b) : Set GrossChk)) =
      supportedIn grossList.space (grossSide b : Set GrossQ) := by
  obtain ⟨f1, f2, f3, f4⟩ := local_facts b
  obtain ⟨h1, h2, h3⟩ := family_rank _ (localRows b) f1 f2 (mem_filter_local b)
  refine ⟨h1.trans f3, h3 (by rw [f3, f4]), Submodule.eq_of_le_of_finrank_eq (local_le b) ?_⟩
  rw [h2, f4]
  cases b
  · exact local_dims.2.symm
  · exact local_dims.1.symm

/-! ### The retained set of 132 checks -/

/-- The numbers of the twelve omitted checks: Z checks at `(7,4), (7,5), (8,2), …, (8,5)` and at the same places shifted by nine columns. -/
def omitted : List ℕ := [64, 65, 68, 69, 70, 71, 118, 119, 122, 123, 124, 125]

/-- The numbers of the retained checks. -/
def retained : List ℕ := (List.range 144).filter fun i => !(omitted.contains i)

lemma retained_facts : retained.Nodup ∧ (∀ i ∈ retained, i < 144) ∧ retained.length = 132 ∧ rankN (144 + 144) (retained.map grossVec) = 132 := by
  refine ⟨List.nodup_range.filter _, fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1, ?_, ?_⟩ <;> decide +kernel

/-- The retained checks. -/
def grossKeep : Finset GrossChk := univ.filter fun c => grossCode.enc c ∈ retained

lemma mem_keep (c : GrossChk) : c ∈ grossKeep ↔ grossCode.enc c ∈ retained := by
  unfold grossKeep
  rw [mem_filter, and_iff_right (mem_univ c)]

lemma local_test : ∀ c : GrossChk, (grossSupp c ⊆ grossHalf ∨ grossSupp c ⊆ grossHalfᶜ) ↔ (grossCode.enc c ∈ localRows true ∨ grossCode.enc c ∈ localRows false) := by
  intro c
  rw [← local_iff, ← local_iff, side_true, side_false]

lemma keep_counts : (univ.filter fun c : GrossChk => grossCode.enc c ∈ retained ∧ (grossCode.enc c ∈ localRows true ∨ grossCode.enc c ∈ localRows false)).card = 72 ∧
    (univ.filter fun c : GrossChk => grossCode.enc c ∈ retained ∧ ¬ (grossCode.enc c ∈ localRows true ∨ grossCode.enc c ∈ localRows false)).card = 60 := by
  constructor <;> decide +kernel

lemma keep_incidence : ∀ q : GrossQ, (univ.filter fun c : GrossChk => grossCode.enc c ∈ retained ∧ q ∈ grossSupp c).card ≤ 6 := by decide +kernel

lemma gross_weight : ∀ c : GrossChk, (grossSupp c).card = 6 := by decide +kernel

/-- **The retained checks are a basis** of the stabilizer space. -/
theorem keep_basis : LinearIndependent (ZMod 2) (fun c : ↥grossKeep => grossBin c.1) ∧
    Submodule.span (ZMod 2) (grossBin '' (grossKeep : Set GrossChk)) = grossList.space := by
  obtain ⟨f1, f2, f3, f4⟩ := retained_facts
  obtain ⟨-, h2, h3⟩ := family_rank grossKeep retained f1 f2 mem_keep
  refine ⟨h3 (by rw [f3, f4]), Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, -, rfl⟩
    rw [gross_space]
    unfold PauliList.space
    rw [← gross_range]
    exact Submodule.subset_span ⟨c, rfl⟩
  · rw [h2, f4, gross_finrank]

/-- **Proposition 4.1 of version 2; the gross-code entry of the examples section**: local bases of 36 checks, a basis of 72 local and 60 crossing
given checks, `χ = 60`, and the optimality of 60 Bell pairs for the exact syndrome instrument of all 144 given checks. -/
theorem proposition_4_1 :
    (∀ H ∈ ({grossHalf, grossHalfᶜ} : Finset (Finset GrossQ)),
      (Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H).card = 36 ∧
      LinearIndependent (ZMod 2)
        (fun c : ↥(Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H) => grossBin c.1) ∧
      Submodule.span (ZMod 2)
          (grossBin '' ↑(Finset.univ.filter fun c : GrossChk => grossSupp c ⊆ H)) =
        supportedIn grossList.space (H : Set GrossQ)) ∧
    (∀ c : GrossChk, (bsupp (grossBin c)).card = 6) ∧
    (∃ T : Finset GrossChk,
      LinearIndependent (ZMod 2) (fun c : ↥T => grossBin c.1) ∧
      Submodule.span (ZMod 2) (grossBin '' ↑T) = grossList.space ∧
      (T.filter fun c => grossSupp c ⊆ grossHalf ∨ grossSupp c ⊆ grossHalfᶜ).card = 72 ∧
      (T.filter fun c => ¬ (grossSupp c ⊆ grossHalf ∨ grossSupp c ⊆ grossHalfᶜ)).card = 60 ∧
      ∀ q : GrossQ, (T.filter fun c => q ∈ bsupp (grossBin c)).card ≤ 6) ∧
    chi grossList.space (grossHalf : Set GrossQ) = 60 ∧
    (∃ π : NetProtocol (bipOwn grossHalf) (some ∅) (Fin grossList.r → ZMod 2),
      π.nBell = 60 ∧ π.IsExact grossList) ∧
    ∀ π : NetProtocol (bipOwn grossHalf) (some ∅) (Fin grossList.r → ZMod 2),
      π.IsExact grossList → 60 ≤ π.nBell := by
  refine ⟨fun H hH => ?_, fun c => by rw [bsupp_gross]; exact gross_weight c, ⟨grossKeep, keep_basis.1, keep_basis.2, ?_, ?_, fun q => ?_⟩, gross_chi,
    ?_, fun π hex => ?_⟩
  · rcases mem_insert.mp hH with rfl | h
    · rw [← side_true]
      exact local_basis true
    · rw [mem_singleton.mp h, ← side_false]
      exact local_basis false
  · refine Eq.trans (congrArg Finset.card ?_) keep_counts.1
    ext c
    rw [mem_filter, mem_filter, mem_keep, local_test, and_iff_right (mem_univ c)]
  · refine Eq.trans (congrArg Finset.card ?_) keep_counts.2
    ext c
    rw [mem_filter, mem_filter, mem_keep, local_test, and_iff_right (mem_univ c)]
  · refine le_trans (le_of_eq (congrArg Finset.card ?_)) (keep_incidence q)
    ext c
    rw [mem_filter, mem_filter, mem_keep, bsupp_gross, and_iff_right (mem_univ c)]
  · exact net_enough grossList_commuting gross_chi.le
  · exact gross_chi.symm.le.trans (net_needed grossList_commuting π hex)

end C3.CutTable
