import C3.New.PlaneSums
import C3.New.DepthBounds

/-!
# Disjoint copies of a code and one circuit for all recombined lists

* `BlockCode.DistX`, `BlockCode.DistZ`, `BlockCode.distance_le_pair`: the two classical conditions for the distance, and the
  upper bound from a pair of operators with odd overlap.
* `BlockCode.copies`: disjoint copies of a block code; the two conditions pass to the copies.
* `BlockCode.circuits`: one circuit that measures the original checks; for every recombined list the same circuit with a
  linear map on the outcomes measures that list.
* `BlockCode.Layout`: sites for the data qubits and the check qubits on a grid; `Layout.tiles` puts the copies on tiles.
* `BlockCode.Layout.circuits`: the circuit on the grid, with thirteen layers, and the sites on which it acts.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

namespace BlockCode

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F]
  (C : BlockCode D B W F)

/-! ### The distance -/

/-- Products of `X` that commute with the face checks are products of vertex checks or have weight at least `d`. -/
def DistX (d : ℕ) : Prop := ∀ x : D → ZMod 2, (∀ f, ∑ q, C.face f q * x q = 0) →
  (∃ (β : B → ZMod 2) (γ : W → ZMod 2), ∀ q, x q = β (C.own q) + ∑ w, γ w * C.white w q) ∨
    d ≤ (Finset.univ.filter fun q => x q ≠ 0).card

/-- Products of `Z` that commute with the vertex checks are products of face checks or have weight at least `d`. -/
def DistZ (d : ℕ) : Prop := ∀ z : D → ZMod 2, (∀ b, ∑ q, (if C.own q = b then z q else 0) = 0) →
  (∀ w, ∑ q, C.white w q * z q = 0) →
  (∃ γ : F → ZMod 2, ∀ q, z q = ∑ f, γ f * C.face f q) ∨ d ≤ (Finset.univ.filter fun q => z q ≠ 0).card

/-- **An upper bound for the distance** from a product of `X` and a product of `Z` that commute with the checks and
anticommute with each other. -/
theorem distance_le_pair (ρ γ : D → ZMod 2) (hρ : ∀ f, ∑ q, C.face f q * ρ q = 0)
    (hb : ∀ b, ∑ q, (if C.own q = b then γ q else 0) = 0) (hw : ∀ w, ∑ q, C.white w q * γ q = 0) (h : ∑ q, ρ q * γ q ≠ 0) :
    (C.list Eq).distance ≤ (Finset.univ.filter fun q => ρ q ≠ 0).card := by
  classical
  let κ : Fin (Fintype.card (B ⊕ W ⊕ F)) → Bool := kind ∘ order (B ⊕ W ⊕ F)
  let R := C.row Eq ∘ order (B ⊕ W ⊕ F)
  have hv : ∀ j, symp (tvec false ρ) ((C.list Eq).bin j) = 0 := by
    intro j
    refine (symp_tvec κ R 0 false _ j).trans ?_
    split_ifs with h
    · rfl
    · have h1 : kind (order (B ⊕ W ⊕ F) j) ≠ false := h
      change ∑ q, C.row Eq (order (B ⊕ W ⊕ F) j) q * ρ q = 0
      generalize order (B ⊕ W ⊕ F) j = x at h1 ⊢
      rcases x with b | u | f
      · exact absurd rfl h1
      · exact absurd rfl h1
      · exact hρ f
  have hw' : ∀ j, symp ((C.list Eq).bin j) (tvec true γ) = 0 := by
    intro j
    rw [Upstream.Lemma33.l33_symp_comm]
    refine (symp_tvec κ R 0 true _ j).trans ?_
    split_ifs with h
    · rfl
    · have h1 : kind (order (B ⊕ W ⊕ F) j) ≠ true := h
      change ∑ q, C.row Eq (order (B ⊕ W ⊕ F) j) q * γ q = 0
      generalize order (B ⊕ W ⊕ F) j = x at h1 ⊢
      rcases x with b | u | f
      · rw [← hb b]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [C.row_black, ite_mul, one_mul, zero_mul]
      · exact hw u
      · exact absurd rfl h1
  have hvw : symp (tvec false ρ) (tvec true γ) ≠ 0 := by
    have h1 : symp (tvec false ρ) (tvec true γ) = ∑ q, ρ q * γ q := by
      unfold symp
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [tvec]
    rwa [h1]
  refine (distance_le (C.commuting Eq) (C.indep (unitri_eq fun _ => 0)) _ _ hv hw' hvw).trans (le_of_eq ?_)
  congr 1
  congr 1
  ext q
  rw [bsupp_tvec, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ _)).symm

/-! ### Copies -/

section Copies

variable (ι : Type) [Fintype ι] [DecidableEq ι]

lemma sum_copy {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (i : ι) (g : ι × X → ZMod 2) (h : ∀ j x, j ≠ i → g (j, x) = 0) :
    ∑ p, g p = ∑ x, g (i, x) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun x _ => h j x hj) fun h => absurd (Finset.mem_univ _) h

/-- **Disjoint copies of a code.** -/
def copies : BlockCode (ι × D) (ι × B) (ι × W) (ι × F) where
  own := fun q => (q.1, C.own q.2)
  white := fun w q => if w.1 = q.1 then C.white w.2 q.2 else 0
  face := fun f q => if f.1 = q.1 then C.face f.2 q.2 else 0
  block_pos := fun b => by
    obtain ⟨q, hq⟩ := C.block_pos b.2
    exact ⟨(b.1, q), Prod.ext rfl hq⟩
  block_le := fun b => by
    refine le_trans (Finset.card_le_card_of_injOn (fun q => q.2) (fun q hq => ?_) fun q hq q' hq' h => ?_) (C.block_le b.2)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd (Finset.mem_filter.mp hq).2⟩)
    · have h1 : q.1 = b.1 := congrArg Prod.fst (Finset.mem_filter.mp hq).2
      have h2 : q'.1 = b.1 := congrArg Prod.fst (Finset.mem_filter.mp hq').2
      exact Prod.ext (h1.trans h2.symm) h
  white_le := fun w => by
    have key : ∀ q : ι × D, (if w.1 = q.1 then C.white w.2 q.2 else 0) ≠ 0 → w.1 = q.1 ∧ C.white w.2 q.2 ≠ 0 := by
      intro q h
      by_cases h1 : w.1 = q.1
      · exact ⟨h1, by rwa [if_pos h1] at h⟩
      · exact absurd (if_neg h1) h
    refine le_trans (Finset.card_le_card_of_injOn (fun q => q.2) (fun q hq => ?_) fun q hq q' hq' h => ?_) (C.white_le w.2)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key q (Finset.mem_filter.mp hq).2).2⟩)
    · exact Prod.ext ((key q (Finset.mem_filter.mp hq).2).1.symm.trans (key q' (Finset.mem_filter.mp hq').2).1) h
  face_le := fun f => by
    have key : ∀ q : ι × D, (if f.1 = q.1 then C.face f.2 q.2 else 0) ≠ 0 → f.1 = q.1 ∧ C.face f.2 q.2 ≠ 0 := by
      intro q h
      by_cases h1 : f.1 = q.1
      · exact ⟨h1, by rwa [if_pos h1] at h⟩
      · exact absurd (if_neg h1) h
    refine le_trans (Finset.card_le_card_of_injOn (fun q => q.2) (fun q hq => ?_) fun q hq q' hq' h => ?_) (C.face_le f.2)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key q (Finset.mem_filter.mp hq).2).2⟩)
    · exact Prod.ext ((key q (Finset.mem_filter.mp hq).2).1.symm.trans (key q' (Finset.mem_filter.mp hq').2).1) h
  white_at := fun q => by
    have key : ∀ w : ι × W, (if w.1 = q.1 then C.white w.2 q.2 else 0) ≠ 0 → w.1 = q.1 ∧ C.white w.2 q.2 ≠ 0 := by
      intro w h
      by_cases h1 : w.1 = q.1
      · exact ⟨h1, by rwa [if_pos h1] at h⟩
      · exact absurd (if_neg h1) h
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w.2) (fun w hw => ?_) fun w hw w' hw' h => ?_) (C.white_at q.2)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key w (Finset.mem_filter.mp hw).2).2⟩)
    · exact Prod.ext ((key w (Finset.mem_filter.mp hw).2).1.trans (key w' (Finset.mem_filter.mp hw').2).1.symm) h
  face_at := fun q => by
    have key : ∀ w : ι × F, (if w.1 = q.1 then C.face w.2 q.2 else 0) ≠ 0 → w.1 = q.1 ∧ C.face w.2 q.2 ≠ 0 := by
      intro w h
      by_cases h1 : w.1 = q.1
      · exact ⟨h1, by rwa [if_pos h1] at h⟩
      · exact absurd (if_neg h1) h
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w.2) (fun w hw => ?_) fun w hw w' hw' h => ?_) (C.face_at q.2)
    · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key w (Finset.mem_filter.mp hw).2).2⟩)
    · exact Prod.ext ((key w (Finset.mem_filter.mp hw).2).1.trans (key w' (Finset.mem_filter.mp hw').2).1.symm) h
  black_face := fun b f => by
    rw [sum_copy b.1]
    · by_cases h : f.1 = b.1
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (C.black_face b.2 f.2)
        change (if (b.1, C.own q) = b then (if f.1 = b.1 then C.face f.2 q else 0) else 0) = _
        rw [if_pos h]
        refine if_congr ⟨fun h1 => congrArg Prod.snd h1, fun h1 => Prod.ext rfl h1⟩ rfl rfl
      · refine Finset.sum_eq_zero fun q _ => ?_
        change (if (b.1, C.own q) = b then (if f.1 = b.1 then C.face f.2 q else 0) else 0) = 0
        rw [if_neg h, ite_self]
    · intro j q hj
      exact if_neg fun h => hj (congrArg Prod.fst h)
  white_face := fun w f => by
    rw [sum_copy w.1]
    · by_cases h : f.1 = w.1
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (C.white_face w.2 f.2)
        change (if w.1 = w.1 then C.white w.2 q else 0) * (if f.1 = w.1 then C.face f.2 q else 0) = _
        rw [if_pos rfl, if_pos h]
      · refine Finset.sum_eq_zero fun q _ => ?_
        change (if w.1 = w.1 then C.white w.2 q else 0) * (if f.1 = w.1 then C.face f.2 q else 0) = 0
        rw [if_neg h, mul_zero]
    · intro j q hj
      change (if w.1 = j then C.white w.2 q else 0) * _ = 0
      rw [if_neg (Ne.symm hj), zero_mul]
  indepX := fun β γ h => by
    have h1 : ∀ i, (fun b => β (i, b)) = 0 ∧ (fun w => γ (i, w)) = 0 := by
      intro i
      refine C.indepX _ _ fun q => ?_
      rw [← h (i, q)]
      congr 1
      rw [sum_copy i]
      · refine Finset.sum_congr rfl fun w _ => ?_
        change _ = γ (i, w) * (if i = i then C.white w q else 0)
        rw [if_pos rfl]
      · intro j w hj
        change γ (j, w) * (if j = i then C.white w q else 0) = 0
        rw [if_neg hj, mul_zero]
    exact ⟨funext fun b => congrFun (h1 b.1).1 b.2, funext fun w => congrFun (h1 w.1).2 w.2⟩
  indepZ := fun γ h => by
    have h1 : ∀ i, (fun f => γ (i, f)) = 0 := by
      intro i
      refine C.indepZ _ fun q => ?_
      refine Eq.trans ?_ (h (i, q))
      rw [sum_copy i]
      · refine Finset.sum_congr rfl fun w _ => ?_
        change _ = γ (i, w) * (if i = i then C.face w q else 0)
        rw [if_pos rfl]
      · intro j w hj
        change γ (j, w) * (if j = i then C.face w q else 0) = 0
        rw [if_neg hj, mul_zero]
    exact funext fun f => congrFun (h1 f.1) f.2

variable {C ι}

lemma card_part (x : ι × D → ZMod 2) (i : ι) : (Finset.univ.filter fun q => x (i, q) ≠ 0).card ≤ (Finset.univ.filter fun p => x p ≠ 0).card := by
  refine Finset.card_le_card_of_injOn (fun q => (i, q)) (fun q hq => ?_) fun q _ q' _ h => congrArg Prod.snd h
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)

lemma copies_distX {d : ℕ} (h : C.DistX d) : (C.copies ι).DistX d := by
  intro x hx
  by_cases h1 : ∃ i, d ≤ (Finset.univ.filter fun q => x (i, q) ≠ 0).card
  · obtain ⟨i, hi⟩ := h1
    exact Or.inr (hi.trans (card_part x i))
  · push Not at h1
    left
    have h2 : ∀ i, ∃ (β : B → ZMod 2) (γ : W → ZMod 2), ∀ q, x (i, q) = β (C.own q) + ∑ w, γ w * C.white w q := by
      intro i
      refine (h (fun q => x (i, q)) fun f => ?_).resolve_right (not_le.mpr (h1 i))
      refine Eq.trans ?_ (hx (i, f))
      rw [sum_copy i]
      · refine Finset.sum_congr rfl fun q _ => ?_
        change _ = (if i = i then C.face f q else 0) * x (i, q)
        rw [if_pos rfl]
      · intro j q hj
        change (if i = j then C.face f q else 0) * x (j, q) = 0
        rw [if_neg (Ne.symm hj), zero_mul]
    choose β γ h3 using h2
    refine ⟨fun b => β b.1 b.2, fun w => γ w.1 w.2, fun ⟨i, q⟩ => ?_⟩
    rw [h3 i q]
    congr 1
    rw [sum_copy i]
    · refine Finset.sum_congr rfl fun w _ => ?_
      change _ = γ i w * (if i = i then C.white w q else 0)
      rw [if_pos rfl]
    · intro j w hj
      change γ j w * (if j = i then C.white w q else 0) = 0
      rw [if_neg hj, mul_zero]

lemma copies_distZ {d : ℕ} (h : C.DistZ d) : (C.copies ι).DistZ d := by
  intro z hz hz'
  by_cases h1 : ∃ i, d ≤ (Finset.univ.filter fun q => z (i, q) ≠ 0).card
  · obtain ⟨i, hi⟩ := h1
    exact Or.inr (hi.trans (card_part z i))
  · push Not at h1
    left
    have h2 : ∀ i, ∃ γ : F → ZMod 2, ∀ q, z (i, q) = ∑ f, γ f * C.face f q := by
      intro i
      refine (h (fun q => z (i, q)) (fun b => ?_) fun w => ?_).resolve_right (not_le.mpr (h1 i))
      · refine Eq.trans ?_ (hz (i, b))
        rw [sum_copy i]
        · refine Finset.sum_congr rfl fun q _ => ?_
          exact if_congr ⟨fun h1 => Prod.ext rfl h1, fun h1 => congrArg Prod.snd h1⟩ rfl rfl
        · intro j q hj
          exact if_neg fun h => hj (congrArg Prod.fst h)
      · refine Eq.trans ?_ (hz' (i, w))
        rw [sum_copy i]
        · refine Finset.sum_congr rfl fun q _ => ?_
          change _ = (if i = i then C.white w q else 0) * z (i, q)
          rw [if_pos rfl]
        · intro j q hj
          change (if i = j then C.white w q else 0) * z (j, q) = 0
          rw [if_neg (Ne.symm hj), zero_mul]
    choose γ h3 using h2
    refine ⟨fun f => γ f.1 f.2, fun ⟨i, q⟩ => ?_⟩
    rw [h3 i q, sum_copy i]
    · refine Finset.sum_congr rfl fun w _ => ?_
      change _ = γ i w * (if i = i then C.face w q else 0)
      rw [if_pos rfl]
    · intro j w hj
      change γ j w * (if j = i then C.face w q else 0) = 0
      rw [if_neg hj, mul_zero]

/-- **The distance of the copies** from a logical pair of one copy. -/
theorem copies_distance_le (i : ι) (ρ γ : D → ZMod 2) (hρ : ∀ f, ∑ q, C.face f q * ρ q = 0)
    (hb : ∀ b, ∑ q, (if C.own q = b then γ q else 0) = 0) (hw : ∀ w, ∑ q, C.white w q * γ q = 0) (h : ∑ q, ρ q * γ q ≠ 0) :
    ((C.copies ι).list Eq).distance ≤ (Finset.univ.filter fun q => ρ q ≠ 0).card := by
  refine ((C.copies ι).distance_le_pair (fun p => if p.1 = i then ρ p.2 else 0) (fun p => if p.1 = i then γ p.2 else 0) (fun f => ?_) (fun b => ?_)
    (fun w => ?_) ?_).trans ?_
  · rw [sum_copy i]
    · by_cases h1 : f.1 = i
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hρ f.2)
        change (if f.1 = i then C.face f.2 q else 0) * (if i = i then ρ q else 0) = _
        rw [if_pos h1, if_pos rfl]
      · refine Finset.sum_eq_zero fun q _ => ?_
        change (if f.1 = i then C.face f.2 q else 0) * _ = 0
        rw [if_neg h1, zero_mul]
    · intro j q hj
      change _ * (if j = i then ρ q else 0) = 0
      rw [if_neg hj, mul_zero]
  · rw [sum_copy i]
    · by_cases h1 : i = b.1
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hb b.2)
        change (if (i, C.own q) = b then (if i = i then γ q else 0) else 0) = _
        rw [if_pos rfl]
        exact if_congr ⟨fun h1 => congrArg Prod.snd h1, fun h2 => Prod.ext h1 h2⟩ rfl rfl
      · exact Finset.sum_eq_zero fun q _ => if_neg fun h2 => h1 (congrArg Prod.fst h2)
    · intro j q hj
      change (if _ then (if j = i then γ q else 0) else 0) = 0
      rw [if_neg hj, ite_self]
  · rw [sum_copy i]
    · by_cases h1 : w.1 = i
      · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hw w.2)
        change (if w.1 = i then C.white w.2 q else 0) * (if i = i then γ q else 0) = _
        rw [if_pos h1, if_pos rfl]
      · refine Finset.sum_eq_zero fun q _ => ?_
        change (if w.1 = i then C.white w.2 q else 0) * _ = 0
        rw [if_neg h1, zero_mul]
    · intro j q hj
      change _ * (if j = i then γ q else 0) = 0
      rw [if_neg hj, mul_zero]
  · rw [sum_copy i]
    · refine fun h1 => h (Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h1)
      change _ = (if i = i then ρ q else 0) * (if i = i then γ q else 0)
      rw [if_pos rfl, if_pos rfl]
    · intro j q hj
      change (if j = i then ρ q else 0) * _ = 0
      rw [if_neg hj, zero_mul]
  · have key : ∀ p : ι × D, (if p.1 = i then ρ p.2 else 0) ≠ 0 → p.1 = i ∧ ρ p.2 ≠ 0 := by
      intro p hp
      by_cases h1 : p.1 = i
      · exact ⟨h1, by rwa [if_pos h1] at hp⟩
      · exact absurd (if_neg h1) hp
    have h2 : (Finset.univ.filter fun p : ι × D => (if p.1 = i then ρ p.2 else 0) ≠ 0).card ≤ (Finset.univ.filter fun q => ρ q ≠ 0).card := by
      refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) fun p hp p' hp' h => ?_
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (key p (Finset.mem_filter.mp hp).2).2⟩)
      · exact Prod.ext ((key p (Finset.mem_filter.mp hp).2).1.trans (key p' (Finset.mem_filter.mp hp').2).1.symm) h
    exact_mod_cast h2

end Copies

/-! ### One circuit for all lists -/

section Circuits

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {pos : D ↪ V} {T : ℕ}

/-- **One circuit for all recombined lists.**  The circuit measures the original checks.  For every triangular recombination
of the black checks, the same circuit with a linear map on its outcomes measures the recombined list. -/
theorem circuits (S : Schedule (fun i => C.row Eq (order (B ⊕ W ⊕ F) i)) T)
    (K : CheckSites G pos fun i => C.row Eq (order (B ⊕ W ⊕ F) i)) :
    ∃ c : HwCircuit G pos (Fin (C.list Eq).r → ZMod 2), c.IsExact (C.list Eq) ∧ c.IsDBTCircuit ∧ c.depth ≤ 2 * T + 5 ∧
      (c.AllPrims fun p => ∀ v ∈ p.sites, (∃ q, pos q = v) ∨ ∃ j, K.anc j = v) ∧
      ∀ (P : B → B → Prop) (ord : B → ℕ), Unitri ord P → ∃ M : Matrix (Fin (C.list P).r) (Fin (C.list Eq).r) (ZMod 2),
        (∀ i, (C.list P).bin i = ∑ j, M i j • (C.list Eq).bin j) ∧ (recast M.mulVec c).IsExact (C.list P) ∧
        (recast M.mulVec c).IsDBTCircuit ∧ (recast M.mulVec c).depth = c.depth := by
  classical
  let κ : Fin (Fintype.card (B ⊕ W ⊕ F)) → Bool := fun i => kind (order (B ⊕ W ⊕ F) i)
  let c0 : HwCircuit G pos (Fin (Fintype.card (B ⊕ W ⊕ F)) → ZMod 2) := S.separatedCircuit κ K (codingOf V) fun ρ j => ρ j.val
  have e0 : c0 = S.separatedCircuit κ K (codingOf V) fun ρ =>
      (1 : Matrix (Fin (Fintype.card (B ⊕ W ⊕ F))) (Fin (Fintype.card (B ⊕ W ⊕ F))) (ZMod 2)).mulVec fun j => ρ j.val := by
    refine congrArg (S.separatedCircuit κ K (codingOf V)) (funext fun ρ => (Matrix.one_mulVec _).symm)
  have e1 : c0 = S.separatedCircuit κ K (codingOf V) fun ρ j => ρ j.val + (0 : Fin (Fintype.card (B ⊕ W ⊕ F)) → ZMod 2) j := by
    refine congrArg (S.separatedCircuit κ K (codingOf V)) (funext fun ρ => funext fun j => (add_zero _).symm)
  have h1 : c0.IsExact (C.list Eq) := by
    rw [e1]
    exact S.separated_exact κ K (codingOf V) 0 (C.commuting Eq)
  have h2 : HwCircuit.IsDBTCircuit (r := Fintype.card (B ⊕ W ⊕ F)) c0 := by
    rw [e0]
    exact S.separated_dbt κ K (codingOf V) 1
  refine ⟨c0, h1, h2, S.separated_depth κ K (codingOf V) _, S.separated_active κ K (codingOf V) _, fun P ord hP => ?_⟩
  obtain ⟨-, M, hb, hM⟩ := css_signs (C.commuting Eq) (C.indep (unitri_eq ord)) (C.space_eq hP)
  have h3 : HwCircuit.IsDBTCircuit (r := Fintype.card (B ⊕ W ⊕ F)) (recast M.mulVec c0) := by
    have e2 : recast M.mulVec c0 = S.separatedCircuit κ K (codingOf V) fun ρ => M.mulVec fun j => ρ j.val :=
      S.recast_separated _ _ _ _ _
    rw [e2]
    exact S.separated_dbt κ K (codingOf V) M
  exact ⟨M, hb, (hM c0).mpr h1, h3, recast_depth _ _⟩

end Circuits

/-! ### Sites on a grid -/

/-- Sites for the data qubits and for the check qubits on an `a × b` grid: all sites are different, and every check qubit is
a nearest neighbour of the data qubits of its check. -/
structure Layout (a b : ℕ) where
  /-- The site of a data qubit. -/
  pq : D → ℕ × ℕ
  /-- The site of a check qubit. -/
  pc : B ⊕ W ⊕ F → ℕ × ℕ
  pq_inj : Function.Injective pq
  pc_inj : Function.Injective pc
  ne : ∀ q x, pq q ≠ pc x
  pq_lt : ∀ q, (pq q).1 < a ∧ (pq q).2 < b
  pc_lt : ∀ x, (pc x).1 < a ∧ (pc x).2 < b
  near : ∀ x q, C.row Eq x q ≠ 0 → Near (pq q) (pc x)

/-- **The circuit on the grid**: thirteen layers for all recombined lists, acting on the data qubits and on one check qubit
for every check. -/
theorem Layout.circuits {C : BlockCode D B W F} {a b : ℕ} (hab : 0 < a ∧ 0 < b) (Λ : C.Layout a b) :
    ∃ (pos : D ↪ Fin a × Fin b) (c : HwCircuit (gridGraph a b) pos (Fin (C.list Eq).r → ZMod 2)) (A : Finset (Fin a × Fin b)),
      (∀ q, (((pos q).1 : ℕ), ((pos q).2 : ℕ)) = Λ.pq q) ∧ c.IsExact (C.list Eq) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 ∧
      A.card = Fintype.card D + (Fintype.card B + Fintype.card W + Fintype.card F) ∧ (c.AllPrims fun p => p.sites ⊆ A) ∧
      (∀ v ∈ A, (∃ q, pos q = v) ∨ ∃ x, Λ.pc x = ((v.1 : ℕ), (v.2 : ℕ))) ∧
      ∀ (P : B → B → Prop) (ord : B → ℕ), Unitri ord P → ∃ M : Matrix (Fin (C.list P).r) (Fin (C.list Eq).r) (ZMod 2),
        (∀ i, (C.list P).bin i = ∑ j, M i j • (C.list Eq).bin j) ∧ (recast M.mulVec c).IsExact (C.list P) ∧
        (recast M.mulVec c).IsDBTCircuit ∧ (recast M.mulVec c).depth ≤ 13 := by
  classical
  have : Nonempty (Fin a × Fin b) := ⟨(⟨0, hab.1⟩, ⟨0, hab.2⟩)⟩
  obtain ⟨pos, K, S, h1, h2⟩ := grid_schedule (fun i => C.row Eq (order (B ⊕ W ⊕ F) i)) a b Λ.pq (fun i => Λ.pc (order (B ⊕ W ⊕ F) i))
    Λ.pq_inj (Λ.pc_inj.comp (order _).injective) (fun q j => Λ.ne q _) Λ.pq_lt (fun j => Λ.pc_lt _) fun j q h => Λ.near _ q h
  obtain ⟨c, e1, e2, e3, e4, e5⟩ := C.circuits S K
  refine ⟨pos, c, Finset.univ.map pos ∪ Finset.univ.map K.anc, h1, e1, e2, e3, ?_, ?_, ?_, fun P ord hP => ?_⟩
  · rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_sum, add_assoc]
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨q, -, hq⟩ := Finset.mem_map.mp hv
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hv'
    exact K.anc_ne j q (hq.trans hj.symm)
  · refine allPrims_mono (fun p hp v hv => ?_) e4
    rcases hp v hv with ⟨q, hq⟩ | ⟨j, hj⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, hq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨q, -, hq⟩ := Finset.mem_map.mp h
      exact Or.inl ⟨q, hq⟩
    · obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h
      refine Or.inr ⟨order (B ⊕ W ⊕ F) j, ?_⟩
      rw [← h2 j, hj]
  · obtain ⟨M, f1, f2, f3, f4⟩ := e5 P ord hP
    exact ⟨M, f1, f2, f3, by rw [f4]; exact e3⟩

/-! ### Tiles -/

section Tiles

variable {C} {m : ℕ}

/-- The copy and the check of a check of the copies. -/
def part {ι : Type} : (ι × B) ⊕ (ι × W) ⊕ (ι × F) → ι × (B ⊕ W ⊕ F)
  | .inl b => (b.1, .inl b.2)
  | .inr (.inl w) => (w.1, .inr (.inl w.2))
  | .inr (.inr f) => (f.1, .inr (.inr f.2))

lemma part_inj {ι : Type} : Function.Injective (part (B := B) (W := W) (F := F) (ι := ι)) := by
  rintro (b | w | f) (b' | w' | f') h <;> simp only [part, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] at h
  · exact congrArg Sum.inl (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext h.1 h.2)
  · exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext h.1 h.2)

lemma row_part {ι : Type} [Fintype ι] [DecidableEq ι] (x : (ι × B) ⊕ (ι × W) ⊕ (ι × F)) (q : ι × D)
    (h : (C.copies ι).row Eq x q ≠ 0) : (part x).1 = q.1 ∧ C.row Eq (part x).2 q.2 ≠ 0 := by
  classical
  rcases x with b | w | f
  · rw [(C.copies ι).row_black] at h
    have h1 : (q.1, C.own q.2) = b := of_not_not fun h1 => h (if_neg h1)
    refine ⟨(congrArg Prod.fst h1).symm, ?_⟩
    change C.row Eq (.inl b.2) q.2 ≠ 0
    rw [C.row_black, if_pos (congrArg Prod.snd h1)]
    exact one_ne_zero
  · have h2 : (if w.1 = q.1 then C.white w.2 q.2 else 0) ≠ 0 := h
    by_cases h1 : w.1 = q.1
    · exact ⟨h1, by rwa [if_pos h1] at h2⟩
    · exact absurd (if_neg h1) h2
  · have h2 : (if f.1 = q.1 then C.face f.2 q.2 else 0) ≠ 0 := h
    by_cases h1 : f.1 = q.1
    · exact ⟨h1, by rwa [if_pos h1] at h2⟩
    · exact absurd (if_neg h1) h2

/-- The site of a point of copy `j` when the copies are placed on tiles of side `a`, `s` tiles in a row. -/
def tile (a s : ℕ) (j : Fin m) (p : ℕ × ℕ) : ℕ × ℕ := (a * (j.val % s) + p.1, a * (j.val / s) + p.2)

lemma mul_add_inj {a x y u v : ℕ} (hu : u < a) (hv : v < a) (h : a * x + u = a * y + v) : x = y ∧ u = v := by
  have h1 : x = y := by
    rcases lt_trichotomy x y with h1 | h1 | h1
    · have h2 := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at h2
      omega
    · exact h1
    · have h2 := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at h2
      omega
  subst h1
  exact ⟨rfl, by omega⟩

lemma tile_inj {a s : ℕ} {j j' : Fin m} {p p' : ℕ × ℕ} (hp : p.1 < a ∧ p.2 < a) (hp' : p'.1 < a ∧ p'.2 < a)
    (h : tile a s j p = tile a s j' p') : j = j' ∧ p = p' := by
  unfold tile at h
  rw [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := mul_add_inj hp.1 hp'.1 h.1
  obtain ⟨h3, h4⟩ := mul_add_inj hp.2 hp'.2 h.2
  refine ⟨Fin.ext ?_, Prod.ext h2 h4⟩
  rw [← Nat.div_add_mod j.val s, ← Nat.div_add_mod j'.val s, h1, h3]

lemma tile_lt {a s : ℕ} (hm : m ≤ s * s) {j : Fin m} {p : ℕ × ℕ} (hp : p.1 < a ∧ p.2 < a) :
    (tile a s j p).1 < s * a ∧ (tile a s j p).2 < s * a := by
  have hj := j.2
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by subst h; omega
  have key : ∀ x u, x < s → u < a → a * x + u < s * a := by
    intro x u hx hu
    have h2 := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hx)
    rw [Nat.mul_succ] at h2
    calc a * x + u < a * x + a := by omega
      _ ≤ a * s := h2
      _ = s * a := mul_comm _ _
  exact ⟨key _ _ (Nat.mod_lt _ hs) hp.1, key _ _ (Nat.div_lt_of_lt_mul (lt_of_lt_of_le hj hm)) hp.2⟩

/-- **The copies on tiles.**  Copy `j` is placed at the offset `a (j mod s, ⌊j / s⌋)`. -/
def Layout.tiles {a : ℕ} (Λ : C.Layout a a) (m s : ℕ) (hm : m ≤ s * s) : (C.copies (Fin m)).Layout (s * a) (s * a) where
  pq := fun q => tile a s q.1 (Λ.pq q.2)
  pc := fun x => tile a s (part x).1 (Λ.pc (part x).2)
  pq_inj := fun q q' h => by
    obtain ⟨h1, h2⟩ := tile_inj (Λ.pq_lt _) (Λ.pq_lt _) h
    exact Prod.ext h1 (Λ.pq_inj h2)
  pc_inj := fun x x' h => by
    obtain ⟨h1, h2⟩ := tile_inj (Λ.pc_lt _) (Λ.pc_lt _) h
    exact part_inj (Prod.ext h1 (Λ.pc_inj h2))
  ne := fun q x h => Λ.ne _ _ (tile_inj (Λ.pq_lt _) (Λ.pc_lt _) h).2
  pq_lt := fun q => tile_lt hm (Λ.pq_lt _)
  pc_lt := fun x => tile_lt hm (Λ.pc_lt _)
  near := fun x q h => by
    obtain ⟨h1, h2⟩ := row_part x q h
    have h3 := Λ.near _ _ h2
    rw [h1]
    unfold Near tile at *
    dsimp only
    omega

end Tiles

end BlockCode

end C3
