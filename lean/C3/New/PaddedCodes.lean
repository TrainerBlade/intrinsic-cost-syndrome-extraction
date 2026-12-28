import C3.New.CutGraph
import C3.New.AnnulusTheorem

/-!
# Rate and distance do not imply a volume law

The remark at the beginning of Section VI.  A code on the qubits `D` gets the additional qubits `E`, each of which is fixed in the state `|0⟩` by the
generator `Z` with the sign `+`.

* `pad C E`: the new list of generators; `pad_commuting`, `pad_indep`.
* `pad_k`, `pad_distance`: the number of logical qubits and the distance do not change; `pad_weight`, `pad_incidence`: the bounds for the weights
  and for the number of generators at a qubit stay constant.
* `chi_added`: a set that contains only added qubits has intrinsic cost zero, since no generator acts on both sides.
* `good_without_volume_law`: the statement for families.
-/

set_option linter.unusedSectionVars false

namespace C3.Padded

open Finset IntrinsicCutCost

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

/-- The extension of a binary vector by the identity on the added qubits. -/
def extend (v : BinVec D) : BinVec (D ⊕ E) := fun p => Sum.elim (fun q => v (q, p.2)) (fun _ => 0) p.1

/-- The operator `Z` on one added qubit. -/
def zAt (e : E) : BinVec (D ⊕ E) := fun p => Sum.elim (fun _ => 0) (fun f => if f = e ∧ p.2 = 1 then 1 else 0) p.1

/-- The restriction to the original qubits. -/
def res (v : BinVec (D ⊕ E)) : BinVec D := fun p => v (Sum.inl p.1, p.2)

/-- **The code with the additional qubits.** -/
noncomputable def pad (C : PauliList D) (E : Type) [Fintype E] [DecidableEq E] : PauliList (D ⊕ E) where
  r := C.r + Fintype.card E
  bin := Fin.append (fun j => extend (C.bin j)) fun k => zAt ((Fintype.equivFin E).symm k)
  sign := Fin.append C.sign fun _ => 0

variable (C : PauliList D)

lemma pad_left (j : Fin C.r) : (pad C E).bin (Fin.castAdd (Fintype.card E) j) = extend (C.bin j) :=
  Fin.append_left (fun j => (extend (C.bin j) : BinVec (D ⊕ E))) (fun k => zAt ((Fintype.equivFin E).symm k)) j

lemma pad_right (k : Fin (Fintype.card E)) : (pad C E).bin (Fin.natAdd C.r k) = zAt ((Fintype.equivFin E).symm k) :=
  Fin.append_right (fun j => (extend (C.bin j) : BinVec (D ⊕ E))) (fun k => zAt ((Fintype.equivFin E).symm k)) k

lemma symp_extend (v : BinVec (D ⊕ E)) (w : BinVec D) : symp v (extend w) = symp (res v) w := by
  unfold symp
  rw [Fintype.sum_sum_type]
  have h : ∑ e : E, (v (Sum.inr e, 0) * (extend w : BinVec (D ⊕ E)) (Sum.inr e, 1) + v (Sum.inr e, 1) * (extend w : BinVec (D ⊕ E)) (Sum.inr e, 0)) = 0 :=
    sum_eq_zero fun e _ => by
      change v (Sum.inr e, 0) * 0 + v (Sum.inr e, 1) * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
  rw [h, add_zero]
  rfl

lemma symp_zAt (v : BinVec (D ⊕ E)) (e : E) : symp v (zAt e) = v (Sum.inr e, 0) := by
  unfold symp
  rw [Fintype.sum_sum_type]
  have h : ∑ q : D, (v (Sum.inl q, 0) * (zAt e : BinVec (D ⊕ E)) (Sum.inl q, 1) + v (Sum.inl q, 1) * (zAt e : BinVec (D ⊕ E)) (Sum.inl q, 0)) = 0 :=
    sum_eq_zero fun q _ => by
      change v (Sum.inl q, 0) * 0 + v (Sum.inl q, 1) * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
  rw [h, zero_add, sum_eq_single e]
  · change v (Sum.inr e, 0) * (if e = e ∧ (1 : Fin 2) = 1 then 1 else 0) + v (Sum.inr e, 1) * (if e = e ∧ (0 : Fin 2) = 1 then 1 else 0) = _
    rw [if_pos ⟨rfl, rfl⟩, if_neg (fun h => absurd h.2 (by decide)), mul_one, mul_zero, add_zero]
  · intro f _ hf
    change v (Sum.inr f, 0) * (if f = e ∧ (1 : Fin 2) = 1 then 1 else 0) + v (Sum.inr f, 1) * (if f = e ∧ (0 : Fin 2) = 1 then 1 else 0) = _
    rw [if_neg (fun h => hf h.1), if_neg (fun h => hf h.1), mul_zero, mul_zero, add_zero]
  · exact fun h => absurd (mem_univ e) h

lemma res_extend (v : BinVec D) : res (extend v : BinVec (D ⊕ E)) = v := rfl

/-- The generators commute. -/
theorem pad_commuting (hC : C.Commuting) : (pad C E).Commuting := by
  intro i j
  refine Fin.addCases (fun j => ?_) (fun k => ?_) j
  · rw [pad_left, symp_extend]
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · rw [pad_left, res_extend]
      exact hC i j
    · rw [pad_right]
      have h : res (zAt ((Fintype.equivFin E).symm k) : BinVec (D ⊕ E)) = 0 := rfl
      rw [h]
      unfold symp
      exact sum_eq_zero fun q _ => by
        change 0 * C.bin j (q, 1) + 0 * C.bin j (q, 0) = 0
        ring
  · rw [pad_right, symp_zAt]
    refine Fin.addCases (fun i => ?_) (fun l => ?_) i
    · rw [pad_left]
      rfl
    · rw [pad_right]
      change (if _ ∧ (0 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0
      exact if_neg fun h => absurd h.2 (by decide)

/-- The generators are independent. -/
theorem pad_indep (hI : C.Indep) : (pad C E).Indep := by
  unfold PauliList.Indep at hI ⊢
  rw [Fintype.linearIndependent_iff] at hI ⊢
  intro g hg
  change ∑ i : Fin (C.r + Fintype.card E), g i • (pad C E).bin i = 0 at hg
  rw [Fin.sum_univ_add] at hg
  have h1 : ∀ j, g (Fin.castAdd (Fintype.card E) j) = 0 := by
    refine hI (fun j => g (Fin.castAdd (Fintype.card E) j)) ?_
    funext p
    have h2 := congrFun hg (Sum.inl p.1, p.2)
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h2
    have h3 : ∑ k, (g (Fin.natAdd C.r k) • (pad C E).bin (Fin.natAdd C.r k)) (Sum.inl p.1, p.2) = 0 := sum_eq_zero fun k _ => by
      rw [pad_right]
      change g (Fin.natAdd C.r k) * 0 = 0
      rw [mul_zero]
    rw [h3, add_zero] at h2
    rw [Finset.sum_apply]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h2
    rw [pad_left]
    rfl
  have h2 : ∀ k, g (Fin.natAdd C.r k) = 0 := by
    intro k
    have h3 := congrFun hg (Sum.inr ((Fintype.equivFin E).symm k), 1)
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply] at h3
    have h4 : ∑ j, (g (Fin.castAdd (Fintype.card E) j) • (pad C E).bin (Fin.castAdd (Fintype.card E) j)) (Sum.inr ((Fintype.equivFin E).symm k), 1) = 0 :=
      sum_eq_zero fun j _ => by
        rw [h1, zero_smul]
        rfl
    rw [h4, zero_add, sum_eq_single k] at h3
    · rw [pad_right] at h3
      change g (Fin.natAdd C.r k) * (if (Fintype.equivFin E).symm k = (Fintype.equivFin E).symm k ∧ (1 : Fin 2) = 1 then 1 else 0) = 0 at h3
      rwa [if_pos ⟨rfl, rfl⟩, mul_one] at h3
    · intro l _ hl
      rw [pad_right]
      change g (Fin.natAdd C.r l) * (if (Fintype.equivFin E).symm k = (Fintype.equivFin E).symm l ∧ (1 : Fin 2) = 1 then 1 else 0) = 0
      rw [if_neg fun h => hl ((Fintype.equivFin E).symm.injective h.1).symm, mul_zero]
    · exact fun h => absurd (mem_univ k) h
  intro i
  exact Fin.addCases h1 h2 i

/-- **The number of logical qubits does not change.** -/
theorem pad_k (hI : C.Indep) : (pad C E).k = C.k := by
  have h1 : Module.finrank (ZMod 2) C.space = C.r := by
    unfold PauliList.space
    rw [finrank_span_eq_card hI, Fintype.card_fin]
  have h2 : Module.finrank (ZMod 2) (pad C E).space = C.r + Fintype.card E := by
    unfold PauliList.space
    rw [finrank_span_eq_card (pad_indep C hI), Fintype.card_fin]
    rfl
  unfold PauliList.k
  rw [h1, h2, Fintype.card_sum]
  omega

lemma res_mem {w : BinVec (D ⊕ E)} (hw : w ∈ (pad C E).space) : res w ∈ C.space := by
  unfold PauliList.space at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · rw [pad_left, res_extend]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [pad_right]
      exact Submodule.zero_mem C.space
  | zero => exact Submodule.zero_mem C.space
  | add x y _ _ hx hy => exact Submodule.add_mem C.space hx hy
  | smul a x _ hx => exact Submodule.smul_mem C.space a hx

lemma extend_mem {v : BinVec D} (hv : v ∈ C.space) : (extend v : BinVec (D ⊕ E)) ∈ (pad C E).space := by
  unfold PauliList.space at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← pad_left]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero =>
    have h : (extend (0 : BinVec D) : BinVec (D ⊕ E)) = 0 := by
      funext ⟨q, i⟩
      cases q <;> rfl
    rw [h]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (extend (x + y) : BinVec (D ⊕ E)) = extend x + extend y := by
      funext ⟨q, i⟩
      cases q
      · rfl
      · exact (add_zero (0 : ZMod 2)).symm
    rw [h]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (extend (a • x) : BinVec (D ⊕ E)) = a • extend x := by
      funext ⟨q, i⟩
      cases q
      · rfl
      · exact (mul_zero a).symm
    rw [h]
    exact Submodule.smul_mem _ a hx

lemma mem_pad {w : BinVec (D ⊕ E)} (h1 : res w ∈ C.space) (h2 : ∀ e : E, w (Sum.inr e, 0) = 0) : w ∈ (pad C E).space := by
  have h3 : w = extend (res w) + ∑ e : E, w (Sum.inr e, 1) • zAt e := by
    funext ⟨q, i⟩
    rw [Pi.add_apply, Finset.sum_apply]
    cases q with
    | inl q =>
      rw [sum_eq_zero fun e _ => ?_, add_zero]
      · rfl
      · exact mul_zero _
    | inr f =>
      change _ = 0 + ∑ e : E, w (Sum.inr e, 1) * (if f = e ∧ i = 1 then 1 else 0)
      rw [zero_add, sum_eq_single f]
      · rcases IntrinsicCost.fin2_cases i with rfl | rfl
        · rw [h2, if_neg fun h => absurd h.2 (by decide), mul_zero]
        · rw [if_pos ⟨rfl, rfl⟩, mul_one]
      · intro e _ he
        rw [if_neg fun h => he h.1.symm, mul_zero]
      · exact fun h => absurd (mem_univ f) h
  rw [h3]
  refine Submodule.add_mem _ (extend_mem C h1) (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_)
  have h4 := pad_right (E := E) C (Fintype.equivFin E e)
  rw [Equiv.symm_apply_apply] at h4
  rw [← h4]
  exact Submodule.subset_span ⟨_, rfl⟩

lemma card_res (v : BinVec (D ⊕ E)) : (bsupp (res v)).card ≤ (bsupp v).card := by
  refine card_le_card_of_injOn Sum.inl (fun q hq => ?_) fun _ _ _ _ h => Sum.inl_injective h
  have h1 := (mem_filter.mp (mem_coe.mp hq)).2
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, h1⟩)

lemma mem_bsupp_extend {v : BinVec D} {q : D ⊕ E} (h : q ∈ bsupp (extend v : BinVec (D ⊕ E))) : ∃ d ∈ bsupp v, q = Sum.inl d := by
  have h1 := (mem_filter.mp h).2
  cases q with
  | inl d => exact ⟨d, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
  | inr e => exact (h1.elim (fun h => h rfl) fun h => h rfl).elim

lemma mem_bsupp_zAt {e : E} {q : D ⊕ E} (h : q ∈ bsupp (zAt e : BinVec (D ⊕ E))) : q = Sum.inr e := by
  have h1 := (mem_filter.mp h).2
  cases q with
  | inl d => exact (h1.elim (fun h => h rfl) fun h => h rfl).elim
  | inr f =>
    by_contra h2
    have h3 : f ≠ e := fun h => h2 (by rw [h])
    refine h1.elim (fun h => h ?_) fun h => h ?_
    · change (if f = e ∧ (0 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0
      exact if_neg fun h => h3 h.1
    · change (if f = e ∧ (1 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0
      exact if_neg fun h => h3 h.1

lemma card_extend (v : BinVec D) : (bsupp (extend v : BinVec (D ⊕ E))).card ≤ (bsupp v).card := by
  refine (card_le_card (t := (bsupp v).image Sum.inl) fun q hq => ?_).trans card_image_le
  obtain ⟨d, h1, rfl⟩ := mem_bsupp_extend hq
  exact mem_image_of_mem _ h1

/-- **The distance does not change.** -/
theorem pad_distance (hC : C.Commuting) (hI : C.Indep) : (pad C E).distance = C.distance := by
  rw [IntrinsicCost.Audit.distance_eq_symplectic (pad_commuting C hC) (pad_indep C hI), IntrinsicCost.Audit.distance_eq_symplectic hC hI]
  refine le_antisymm (le_iInf fun v => le_iInf fun hv => ?_) (le_iInf fun v => le_iInf fun hv => ?_)
  · refine (iInf₂_le (extend v : BinVec (D ⊕ E)) ⟨fun j => ?_, fun h => hv.2 (res_mem C h)⟩).trans (by exact_mod_cast card_extend v)
    refine Fin.addCases (fun j => ?_) (fun k => ?_) j
    · rw [pad_left, symp_extend, res_extend]
      exact hv.1 j
    · rw [pad_right, symp_zAt]
      rfl
  · refine (iInf₂_le (res v) ⟨fun j => ?_, fun h => hv.2 (mem_pad C h fun e => ?_)⟩).trans (by exact_mod_cast card_res v)
    · rw [← symp_extend, ← pad_left]
      exact hv.1 _
    · have h1 := hv.1 (Fin.natAdd C.r (Fintype.equivFin E e))
      rw [pad_right, symp_zAt, Equiv.symm_apply_apply] at h1
      exact h1

/-- **The weights stay bounded.** -/
theorem pad_weight {w : ℕ} (hw : C.WeightLE w) : (pad C E).WeightLE (max w 1) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · rw [pad_left]
    exact (card_extend _).trans ((hw j).trans (le_max_left _ _))
  · rw [pad_right]
    refine le_trans (card_le_card (t := {Sum.inr ((Fintype.equivFin E).symm k)}) fun q hq => ?_) ((card_singleton _).le.trans (le_max_right _ _))
    exact mem_singleton.mpr (mem_bsupp_zAt hq)

/-- **The number of generators at a qubit stays bounded.** -/
theorem pad_incidence {δ : ℕ} (hδ : C.IncidenceLE δ) : (pad C E).IncidenceLE (max δ 1) := by
  intro q
  cases q with
  | inl d =>
    refine le_trans (card_le_card (t := (univ.filter fun j => d ∈ bsupp (C.bin j)).map (Fin.castAddEmb (Fintype.card E))) fun i hi => ?_)
      ((card_map _).le.trans ((hδ d).trans (le_max_left _ _)))
    have h1 := (mem_filter.mp hi).2
    revert h1
    refine Fin.addCases (fun j h1 => ?_) (fun k h1 => ?_) i
    · rw [pad_left] at h1
      obtain ⟨d', h2, h3⟩ := mem_bsupp_extend h1
      rw [← Sum.inl_injective h3] at h2
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩
    · rw [pad_right] at h1
      exact absurd (mem_bsupp_zAt h1) (by simp)
  | inr e =>
    refine le_trans (card_le_card (t := {Fin.natAdd C.r (Fintype.equivFin E e)}) fun i hi => ?_) ((card_singleton _).le.trans (le_max_right _ _))
    have h1 := (mem_filter.mp hi).2
    rw [mem_singleton]
    revert h1
    refine Fin.addCases (fun j h1 => ?_) (fun k h1 => ?_) i
    · rw [pad_left] at h1
      obtain ⟨d', -, h3⟩ := mem_bsupp_extend h1
      exact absurd h3 (by simp)
    · rw [pad_right] at h1
      have h2 := Sum.inr_injective (mem_bsupp_zAt h1)
      rw [h2, Equiv.apply_symm_apply]

/-- **A set of added qubits has intrinsic cost zero**, however many qubits it contains, because no generator acts on both sides. -/
theorem chi_added (U : Finset (D ⊕ E)) (hU : ∀ q ∈ U, ∃ e, q = Sum.inr e) : chi (pad C E).space (U : Set (D ⊕ E)) = 0 := by
  classical
  refine Nat.le_zero.mp ((chi_le_crossCount (pad C E) U).trans ?_)
  unfold crossCount
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  intro i _
  refine Fin.addCases (fun j h => ?_) (fun k h => ?_) i
  · rw [pad_left] at h
    obtain ⟨⟨q, h1, h2⟩, -⟩ := h
    obtain ⟨d, -, rfl⟩ := mem_bsupp_extend h1
    obtain ⟨e, h3⟩ := hU _ (mem_coe.mp h2)
    exact absurd h3 (by simp)
  · rw [pad_right] at h
    obtain ⟨⟨q, h1, h2⟩, q', h3, h4⟩ := h
    rw [mem_bsupp_zAt h1] at h2
    rw [mem_bsupp_zAt h3] at h4
    exact h4 h2

/-- **Rate and distance alone do not imply a volume law.**  Let a code on `m` qubits have `k ≥ R m`, distance at least `a m`, generators of weight at most
`w` and at most `δ` of them on each qubit.  With `c₁ m ≤ |E| ≤ c₂ m` additional qubits the code on `n = m + |E|` qubits has `k ≥ R/(1 + c₂) n`,
distance at least `a/(1 + c₂) n` and the constants `max w 1` and `max δ 1`, but every subset of the at least `c₁/(1 + c₁) n` added qubits has intrinsic
cost zero. -/
theorem good_without_volume_law (hC : C.Commuting) (hI : C.Indep) {R a c₁ c₂ : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hc : 0 < c₁) (hc2 : 0 ≤ c₂)
    (hk : R * Fintype.card D ≤ C.k) (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance) {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    (h1 : c₁ * Fintype.card D ≤ Fintype.card E) (h2 : (Fintype.card E : ℝ) ≤ c₂ * Fintype.card D) :
    (pad C E).Commuting ∧ (pad C E).Indep ∧ R / (1 + c₂) * Fintype.card (D ⊕ E) ≤ (pad C E).k ∧
      (⌈a / (1 + c₂) * Fintype.card (D ⊕ E)⌉₊ : ℕ∞) ≤ (pad C E).distance ∧ (pad C E).WeightLE (max w 1) ∧ (pad C E).IncidenceLE (max δ 1) ∧
        ∃ A : Finset (D ⊕ E), c₁ / (1 + c₁) * Fintype.card (D ⊕ E) ≤ A.card ∧ ∀ U ⊆ A, chi (pad C E).space (U : Set (D ⊕ E)) = 0 := by
  have h3 : (Fintype.card (D ⊕ E) : ℝ) = Fintype.card D + Fintype.card E := by rw [Fintype.card_sum]; push_cast; rfl
  have h4 : (0 : ℝ) < 1 + c₂ := by linarith
  have h5 : (0 : ℝ) < 1 + c₁ := by linarith
  have h6 : ∀ x : ℝ, 0 ≤ x → x / (1 + c₂) * Fintype.card (D ⊕ E) ≤ x * Fintype.card D := by
    intro x hx
    rw [div_mul_eq_mul_div, div_le_iff₀ h4, h3]
    nlinarith [mul_le_mul_of_nonneg_left h2 hx]
  refine ⟨pad_commuting C hC, pad_indep C hI, ?_, ?_, pad_weight C hw, pad_incidence C hδ, univ.map ⟨Sum.inr, Sum.inr_injective⟩, ?_, fun U hU => ?_⟩
  · rw [pad_k C hI]
    exact (h6 R hR).trans hk
  · rw [pad_distance C hC hI]
    refine le_trans ?_ hd
    exact_mod_cast Nat.ceil_le_ceil (h6 a ha)
  · rw [card_map, card_univ, div_mul_eq_mul_div, div_le_iff₀ h5, h3]
    nlinarith
  · refine chi_added C U fun q hq => ?_
    obtain ⟨e, -, rfl⟩ := mem_map.mp (hU hq)
    exact ⟨e, rfl⟩

end C3.Padded
