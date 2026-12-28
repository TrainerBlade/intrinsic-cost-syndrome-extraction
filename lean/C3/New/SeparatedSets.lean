import C3.New.Conventions
import Audit.Parameters

/-!
# Correctable sets when the commutant splits over separated sets

`S` is a space of stabilizers and `N = S^⊥` the space of Pauli operators that commute with all of them (`normalizer S`).  A set `U` is
`Corr S U` if every element of `N` supported on `U` belongs to `S`.  `Splits S far` says that a Pauli operator on two sets, all of whose
pairs of qubits satisfy `far`, belongs to `N` only if both factors do.

* `corr_union`: a union of correctable sets that are pairwise far apart is correctable.
* `corr_expand`: if `U` and `W` are correctable and `U` is far from the complement of `U ∪ W`, then `U ∪ W` is correctable.
* `k_bound`: if `A` and `B` are correctable, then `k ≤ |(A ∪ B)ᶜ|`.
* `corr_of_card`: every set with fewer qubits than the distance is correctable.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma33 C3.Conventions C3.Symplectic

variable {D : Type} [Fintype D] [DecidableEq D] {S : Submodule (ZMod 2) (BinVec D)}

/-- The set `U` is correctable: every Pauli operator on `U` that commutes with all stabilizers is a stabilizer. -/
def Corr (S : Submodule (ZMod 2) (BinVec D)) (U : Finset D) : Prop := ∀ v ∈ normalizer S, bsupp v ⊆ U → v ∈ S

/-- The part of a vector on the qubits with `P`. -/
def part (P : D → Prop) [DecidablePred P] (v : BinVec D) : BinVec D := fun c => if P c.1 then v c else 0

lemma mem_bsupp (v : BinVec D) (q : D) : q ∈ bsupp v ↔ v (q, 0) ≠ 0 ∨ v (q, 1) ≠ 0 := by
  unfold bsupp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma not_mem_bsupp (v : BinVec D) (q : D) : q ∉ bsupp v ↔ ∀ i, v (q, i) = 0 := by
  rw [mem_bsupp, not_or, not_not, not_not]
  exact ⟨fun h i => by rcases fin2_cases i with rfl | rfl; exacts [h.1, h.2], fun h => ⟨h 0, h 1⟩⟩

lemma bsupp_part (P : D → Prop) [DecidablePred P] (v : BinVec D) (q : D) : q ∈ bsupp (part P v) ↔ P q ∧ q ∈ bsupp v := by
  rw [mem_bsupp, mem_bsupp]
  unfold part
  by_cases h : P q <;> simp [h]

lemma symp_part (P : D → Prop) [DecidablePred P] (v w : BinVec D) : symp (part P v) w = symp v (part P w) := by
  unfold symp part
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : P q <;> simp [h]

lemma symp_part_part (P : D → Prop) [DecidablePred P] (v w : BinVec D) : symp (part P v) (part P w) = symp (part P v) w := by
  unfold symp part
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : P q <;> simp [h]

lemma part_add_part (P : D → Prop) [DecidablePred P] (v : BinVec D) : part P v + part (fun q => ¬ P q) v = v := by
  funext c
  change (if P c.1 then v c else 0) + (if ¬ P c.1 then v c else 0) = v c
  by_cases h : P c.1
  · rw [if_pos h, if_neg (not_not.mpr h), add_zero]
  · rw [if_neg h, if_pos h, zero_add]

/-- The projection as a linear map. -/
def partL (P : D → Prop) [DecidablePred P] : BinVec D →ₗ[ZMod 2] BinVec D where
  toFun := part P
  map_add' := fun v w => funext fun c => by
    change (if P c.1 then v c + w c else 0) = (if P c.1 then v c else 0) + (if P c.1 then w c else 0)
    by_cases h : P c.1 <;> simp [h]
  map_smul' := fun a v => funext fun c => by
    change (if P c.1 then a * v c else 0) = a * (if P c.1 then v c else 0)
    by_cases h : P c.1 <;> simp [h]

/-- The commutant splits over pairs of sets that are far apart. -/
def Splits (S : Submodule (ZMod 2) (BinVec D)) (far : D → D → Prop) : Prop :=
  ∀ v w : BinVec D, (∀ q ∈ bsupp v, ∀ q' ∈ bsupp w, far q q') → v + w ∈ normalizer S → v ∈ normalizer S

lemma Corr.mono {U W : Finset D} (h : Corr S W) (hU : U ⊆ W) : Corr S U := fun v hv hs => h v hv (hs.trans hU)

/-- **The union rule.**  A union of correctable pieces that are pairwise far apart is correctable. -/
theorem corr_union {far : D → D → Prop} (hS : Splits S far) {ι : Type} [DecidableEq ι] (piece : D → ι) (U : Finset D)
    (hcorr : ∀ i, Corr S (U.filter fun q => piece q = i))
    (hfar : ∀ q ∈ U, ∀ q' ∈ U, piece q ≠ piece q' → far q q') : Corr S U := by
  intro v hv hU
  have h1 : ∀ i, part (fun q => piece q = i) v ∈ S := by
    intro i
    refine hcorr i _ (hS _ (part (fun q => ¬ piece q = i) v) (fun q hq q' hq' => ?_) ?_) fun q hq => ?_
    · rw [bsupp_part] at hq hq'
      exact hfar q (hU hq.2) q' (hU hq'.2) fun h => hq'.1 (h.symm.trans hq.1)
    · rw [part_add_part]
      exact hv
    · rw [bsupp_part] at hq
      exact Finset.mem_filter.mpr ⟨hU hq.2, hq.1⟩
  have h2 : v = ∑ i ∈ U.image piece, part (fun q => piece q = i) v := by
    funext c
    rw [Finset.sum_apply]
    change v c = ∑ i ∈ U.image piece, if piece c.1 = i then v c else 0
    by_cases hc : c.1 ∈ U
    · rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ hc)]
    · have h3 : v c = 0 := (not_mem_bsupp v c.1).mp (fun h => hc (hU h)) c.2
      rw [h3]
      exact (Finset.sum_eq_zero fun i _ => by split_ifs <;> rfl).symm
  rw [h2]
  exact Submodule.sum_mem _ fun i _ => h1 i

/-- The double orthogonal complement. -/
lemma mem_of_orth (M : Submodule (ZMod 2) (BinVec D)) (p : BinVec D) (h : ∀ y ∈ normalizer M, symp y p = 0) : p ∈ M := by
  have h1 : normalizer (normalizer M) = M := by
    refine LinearMap.BilinForm.orthogonal_orthogonal ?_ ?_ M
    · exact LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mpr (l33_B_ker D)
    · intro v w hvw
      change symp w v = 0
      rw [l33_symp_comm]
      exact hvw
  rw [← h1, mem_normalizer]
  exact h

/-- **The expansion rule.**  If `U` and `W` are correctable and `U` is far from all qubits outside `U ∪ W`, then `U ∪ W` is correctable. -/
theorem corr_expand {far : D → D → Prop} (hSN : S ≤ normalizer S) (hS : Splits S far) {U W : Finset D} (hU : Corr S U) (hW : Corr S W)
    (hfar : ∀ q ∈ U, ∀ q', q' ∉ U → q' ∉ W → far q q') : Corr S (U ∪ W) := by
  intro v hv hs
  -- the restriction to `U` and to the exterior
  let P : D → Prop := fun q => q ∈ U ∨ (q ∉ U ∧ q ∉ W)
  have h1 : part (fun q => q ∈ U) v ∈ S.map (partL P) := by
    refine mem_of_orth _ _ fun y hy => ?_
    have h2 : part P y ∈ normalizer S := by
      rw [mem_normalizer]
      intro g hg
      rw [← symp_part]
      exact (mem_normalizer _ _).mp hy _ (Submodule.mem_map_of_mem hg)
    have h3 : part (fun q => q ∈ U) (part P y) + part (fun q => ¬ q ∈ U) (part P y) ∈ normalizer S := by
      rw [part_add_part]
      exact h2
    have h4 := hS _ _ (fun q hq q' hq' => by
      rw [bsupp_part, bsupp_part] at hq hq'
      exact hfar q hq.1 q' hq'.1 (hq'.2.1.resolve_left hq'.1).2) h3
    have h5 := hU _ h4 fun q hq => ((bsupp_part _ _ _).mp hq).1
    have h6 : symp y (part (fun q => q ∈ U) v) = symp (part (fun q => q ∈ U) (part P y)) v := by
      rw [← symp_part]
      congr 1
      funext c
      change (if c.1 ∈ U then y c else 0) = if c.1 ∈ U then (if P c.1 then y c else 0) else 0
      by_cases h : c.1 ∈ U
      · rw [if_pos h, if_pos h, if_pos (Or.inl h)]
      · rw [if_neg h, if_neg h]
    rw [h6]
    exact (mem_normalizer _ _).mp hv _ h5
  obtain ⟨g, hg, hgv⟩ := Submodule.mem_map.mp h1
  have hgv' : ∀ c : D × Fin 2, (if P c.1 then g c else 0) = if c.1 ∈ U then v c else 0 := fun c => congrFun hgv c
  have h2 : v + g ∈ S := by
    refine hW _ (Submodule.add_mem _ hv ?_) fun q hq => ?_
    · exact hSN hg
    · by_contra hqW
      refine (not_mem_bsupp (v + g) q).mpr (fun i => ?_) hq
      change v (q, i) + g (q, i) = 0
      by_cases hqU : q ∈ U
      · have h3 := hgv' (q, i)
        rw [if_pos (show P q from Or.inl hqU), if_pos hqU] at h3
        rw [h3]
        exact two_bits _
      · have h3 := hgv' (q, i)
        rw [if_pos (show P q from Or.inr ⟨hqU, hqW⟩), if_neg hqU] at h3
        rw [h3, add_zero]
        refine (not_mem_bsupp v q).mp (fun h => ?_) i
        rcases Finset.mem_union.mp (hs h) with h | h
        exacts [hqU h, hqW h]
  have h3 : v = (v + g) + g := by
    rw [add_assoc, add_self_vec, add_zero]
  rw [h3]
  exact Submodule.add_mem _ h2 hg

/-! ### Dimensions -/

lemma isotropic (C : PauliList D) (hC : C.Commuting) : C.space ≤ normalizer C.space := fun _ hv =>
  (mem_normalizer _ _).mpr fun _ hw => l33_iso C hC hw hv

/-- The elements of the commutant on `U` and the stabilizers on the complement. -/
lemma commutant_dim (C : PauliList D) (U : Finset D) :
    Module.finrank (ZMod 2) (supportedIn (normalizer C.space) (U : Set D)) + Module.finrank (ZMod 2) C.space =
      2 * U.card + Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) := by
  let H : Matrix (Fin C.r) (D × Fin 2) (ZMod 2) := C.bin
  have h1 := (trellis_exponent C.space H rfl U).1
  have h2 := row_dim H fun c => c.1 ∈ U
  have h3 := quotient_dim C.space fun c : D × Fin 2 => c.1 ∈ U
  have h4 : (cols H fun c => c.1 ∈ U).rank = (H.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank := rfl
  have h5 : Submodule.span (ZMod 2) (Set.range H) = C.space := rfl
  rw [h5, h4] at h2
  have h6 : (H.submatrix id fun c : {c : D × Fin 2 // c.1 ∈ U} => c.1).rank + Module.finrank (ZMod 2) (supportedIn C.space (U : Set D)ᶜ) =
      Module.finrank (ZMod 2) C.space := by
    rw [supported_compl_eq, ← h2]
    exact h3
  omega

lemma Corr.supported (hSN : S ≤ normalizer S) {U : Finset D} (h : Corr S U) :
    supportedIn (normalizer S) (U : Set D) = supportedIn S (U : Set D) := by
  ext v
  rw [mem_supportedIn_iff, mem_supportedIn_iff]
  refine ⟨fun hv => ⟨h v hv.1 fun q hq => ?_, hv.2⟩, fun hv => ⟨hSN hv.1, hv.2⟩⟩
  by_contra hcon
  exact (not_mem_bsupp v q).mpr (fun i => hv.2 q (fun h' => hcon h') i) hq

/-- **Two correctable sets.**  If `A` and `B` are correctable, then the number of logical qubits is at most the number of the other
qubits. -/
theorem k_bound (C : PauliList D) (hC : C.Commuting) {A B : Finset D} (hA : Corr C.space A) (hB : Corr C.space B) :
    C.k ≤ (A ∪ B)ᶜ.card := by
  set S := C.space with hS
  have hSN : S ≤ normalizer S := isotropic C hC
  have h1 := commutant_dim C A
  have h2 := commutant_dim C Aᶜ
  rw [← hS, hA.supported hSN] at h1
  rw [← hS, Finset.coe_compl, compl_compl] at h2
  have h3 := quotient_dim (supportedIn (normalizer S) ((A : Set D)ᶜ)) fun c : D × Fin 2 => c.1 ∈ (A ∪ B)ᶜ
  have h4 : Module.finrank (ZMod 2) ((supportedIn (normalizer S) ((A : Set D)ᶜ)).map (res fun c : D × Fin 2 => c.1 ∈ (A ∪ B)ᶜ)) ≤
      2 * (A ∪ B)ᶜ.card := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi, card_in]
  have h5 : sup (supportedIn (normalizer S) ((A : Set D)ᶜ)) (fun c : D × Fin 2 => ¬ c.1 ∈ (A ∪ B)ᶜ) ≤ supportedIn S ((A : Set D)ᶜ) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hv
    rw [mem_supportedIn_iff] at hv1 ⊢
    refine ⟨hB v hv1.1 fun q hq => ?_, hv1.2⟩
    by_contra hcon
    refine (not_mem_bsupp v q).mpr (fun i => ?_) hq
    by_cases hqA : q ∈ A
    · exact hv1.2 q (fun h => h hqA) i
    · refine hv2 (q, i) (not_not.mpr ?_)
      rw [Finset.mem_compl, Finset.mem_union, not_or]
      exact ⟨hqA, hcon⟩
  have h6 : Module.finrank (ZMod 2) (supportedIn (normalizer S) ((A : Set D)ᶜ)) ≤
      2 * (A ∪ B)ᶜ.card + Module.finrank (ZMod 2) (supportedIn S ((A : Set D)ᶜ)) :=
    le_trans (le_of_eq h3.symm) (Nat.add_le_add h4 (Submodule.finrank_mono h5))
  have h7 : A.card + Aᶜ.card = Fintype.card D := Finset.card_add_card_compl A
  have h8 : C.k = Fintype.card D - Module.finrank (ZMod 2) S := rfl
  omega

/-- Every set with fewer qubits than the distance is correctable. -/
theorem corr_of_card (C : PauliList D) (hC : C.Commuting) (hI : C.Indep) (U : Finset D) (hU : (U.card : ℕ∞) < C.distance) :
    Corr C.space U := by
  intro v hv hs
  by_contra hcon
  have h1 : C.IsLogical v := by
    rw [Audit.isLogical_iff hC hI]
    refine ⟨fun j => ?_, hcon⟩
    rw [l33_symp_comm]
    exact (mem_normalizer _ _).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
  have h2 : C.distance ≤ (bsupp v).card := iInf₂_le v h1
  have h3 : ((bsupp v).card : ℕ∞) ≤ U.card := by exact_mod_cast Finset.card_le_card hs
  exact absurd (lt_of_lt_of_le hU (h2.trans h3)) (lt_irrefl _)

/-- The whole set is correctable only if there are no logical qubits. -/
theorem k_zero (C : PauliList D) (hC : C.Commuting) (h : Corr C.space Finset.univ) : C.k = 0 := by
  have h1 := k_bound C hC h h
  rw [Finset.union_self, Finset.compl_univ, Finset.card_empty] at h1
  omega

end C3.Fixed
