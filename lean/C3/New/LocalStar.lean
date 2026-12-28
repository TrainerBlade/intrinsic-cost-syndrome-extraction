import C3.New.LegCount

/-!
# The local constraint

Appendix F, "Local constraint".  Every data qubit `d` has an input tensor, a middle tensor and an output tensor.  The input
tensor has one leg to the middle tensor at `d` and one leg along a check qubit if a check qubit interacts with `d` in the
first layer; the output tensor in the same way in the last layer.  The middle tensors are those at the data qubits, with the
check qubit that interacts there in the middle layer, and one for each check qubit that is idle in the middle layer.

A set of middle tensors is given by its data qubits `E` and its check qubits `M`, where a check qubit is in `M` iff its partner
in the middle layer is in `E`.  `star p E M` is the set of all input (or output) tensors that share a leg with them.

* `star_legs`: the number of the legs between the group and all other tensors is exactly `2(|A| + |B|) - m - n`, where `m` counts
  the legs of the selected middle tensors with multiplicity, and `n` the selected input and output tensors without a leg along
  a check qubit.
* `local_star`: equation (local star), `μ(A,B) ≥ m - |A| - |B|`, with the improvement by `n`.
* `star_stabilizer`: if a selected input or output tensor has all its legs in the group, then a Pauli operator other than the identity
  that commutes with all checks is supported on `A` or on `B`.  This covers two selected middle tensors that share an input
  or output tensor, a middle tensor with two legs to the same one, and a tensor with one contracted leg.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Stabilizers on the selected legs -/

/-- **The number `μ(A,B)`** of independent stabilizers of `|Π_s⟩⟩` that are supported on the selected legs. -/
noncomputable def mu (S : Submodule (ZMod 2) (BinVec D)) (A B : Finset D) : ℕ :=
  Module.finrank (ZMod 2) (supportedIn (choi S) ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D)))

/-- `λ(A,B) = |A| + |B| - μ(A,B)`. -/
lemma demand_add_mu {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) (A B : Finset D) :
    demand S A B + mu S A B = A.card + B.card := by
  let b := Module.finBasis (ZMod 2) (choi S)
  let R : Matrix (Fin (Module.finrank (ZMod 2) (choi S))) ((D ⊕ D) × Fin 2) (ZMod 2) := fun i => (b i : BinVec (D ⊕ D))
  have hR : Submodule.span (ZMod 2) (Set.range R) = choi S := by
    have h1 : Set.range R = (choi S).subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact (demand_rank hS R hR A B).1

/-- A Pauli operator on the qubits in `A`. -/
def On (A : Finset D) (v : BinVec D) : Prop := ∀ d, d ∉ A → ∀ t, v (d, t) = 0

/-- If no Pauli operator other than the identity commutes with all checks and is supported on `A`, and the same holds for `B`,
then the vector has no stabilizer on the selected legs. -/
lemma mu_zero {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) {A B : Finset D}
    (hA : ∀ v ∈ normalizer S, On A v → v = 0) (hB : ∀ v ∈ normalizer S, On B v → v = 0) : mu S A B = 0 := by
  unfold mu
  have h : supportedIn (choi S) ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hw
    have h3 : ∀ q, q ∉ ((B.disjSum A : Finset (D ⊕ D)) : Set (D ⊕ D)) → ∀ i, w (q, i) = 0 := h2
    have h4 : outPart w = 0 := hB _ h1.1 fun d hd t => h3 (Sum.inl d) (fun h => hd (Finset.inl_mem_disjSum.mp h)) t
    have h5 : inPart w = 0 := hA _ (inPart_mem hS h1) fun d hd t => h3 (Sum.inr d) (fun h => hd (Finset.inr_mem_disjSum.mp h)) t
    rw [← join_parts w, h4, h5]
    funext c
    obtain ⟨q | q, i⟩ := c <;> rfl
  rw [h, finrank_bot]

/-! ### The legs at each tensor -/

/-- The legs of the input tensor (or the output tensor) of `d` that lead to the other side. -/
def loss {r : ℕ} (p : Fin r → Option D) (A E : Finset D) (M : Finset (Fin r)) (d : D) : ℕ :=
  far (some (decide (d ∈ A))) (decide (d ∈ E)) + ∑ a, if p a = some d then far (some (decide (d ∈ A))) (decide (a ∈ M)) else 0

lemma sum_loss {r : ℕ} (p : Fin r → Option D) (A E : Finset D) (M : Finset (Fin r)) :
    ∑ d, loss p A E M d = ∑ d, far (some (decide (d ∈ A))) (decide (d ∈ E)) + ∑ a, far (side A (p a)) (decide (a ∈ M)) := by
  unfold loss
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := D))]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  cases h : p a with
  | none => simp [side, far]
  | some i =>
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      rfl
    · intro d _ hd
      exact if_neg fun h' => hd (Option.some_injective _ h').symm
    · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The legs between the two sides are counted at the input and the output tensors. -/
lemma legs_eq_loss {r : ℕ} (p₀ p₂ : Fin r → Option D) (A B E : Finset D) (M : Finset (Fin r)) :
    legs p₀ p₂ A B E M = ∑ d, loss p₀ A E M d + ∑ d, loss p₂ B E M d := by
  rw [sum_loss, sum_loss]
  unfold legs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- **The input tensors (or the output tensors) that share a leg with the selected middle tensors.** -/
def star {r : ℕ} (p : Fin r → Option D) (E : Finset D) (M : Finset (Fin r)) : Finset D := E ∪ M.biUnion fun a => (p a).toFinset

lemma mem_star {r : ℕ} {p : Fin r → Option D} {E : Finset D} {M : Finset (Fin r)} {d : D} :
    d ∈ star p E M ↔ d ∈ E ∨ ∃ a ∈ M, p a = some d := by
  unfold star
  rw [Finset.mem_union, Finset.mem_biUnion]
  simp only [Option.mem_toFinset, Option.mem_def]

/-- **The two legs of an input tensor.**  Those of a selected tensor lead to the group or out of it, and no leg leads from
another tensor into the group. -/
lemma loss_star {r : ℕ} {p : Fin r → Option D} (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') (E : Finset D)
    (M : Finset (Fin r)) (d : D) :
    loss p (star p E M) E M d + ((if d ∈ E then 1 else 0) + ∑ a, if p a = some d then (if a ∈ M then 1 else 0) else 0) +
      (if d ∈ star p E M ∧ ∀ a, p a ≠ some d then 1 else 0) = 2 * if d ∈ star p E M then 1 else 0 := by
  unfold loss
  by_cases h : ∃ a, p a = some d
  · obtain ⟨a, ha⟩ := h
    have h1 : ∀ F : Fin r → ℕ, (∑ a, if p a = some d then F a else 0) = F a := fun F => by
      rw [Finset.sum_eq_single a, if_pos ha]
      · exact fun a' _ hne => if_neg fun h' => hne (hp a' a d h' ha)
      · exact fun h' => absurd (Finset.mem_univ _) h'
    rw [h1, h1, if_neg (show ¬ (d ∈ star p E M ∧ ∀ a, p a ≠ some d) from fun h' => h'.2 a ha)]
    have h2 : d ∈ star p E M ↔ d ∈ E ∨ a ∈ M := by
      rw [mem_star]
      refine or_congr_right ⟨?_, fun h' => ⟨a, h', ha⟩⟩
      rintro ⟨a', h3, h4⟩
      exact hp a' a d h4 ha ▸ h3
    by_cases h3 : d ∈ E <;> by_cases h4 : a ∈ M <;> simp [h2, h3, h4, far]
  · push Not at h
    have h1 : ∀ F : Fin r → ℕ, (∑ a, if p a = some d then F a else 0) = 0 := fun F => Finset.sum_eq_zero fun a _ => if_neg (h a)
    rw [h1, h1]
    have h2 : d ∈ star p E M ↔ d ∈ E := by
      rw [mem_star]
      exact or_iff_left fun ⟨a, _, h4⟩ => h a h4
    by_cases h3 : d ∈ E <;> simp [h2, h3, h, far]

/-- The number of legs along check qubits at the selected middle tensors. -/
def present {r : ℕ} (p : Fin r → Option D) (M : Finset (Fin r)) : ℕ := (M.filter fun a => p a ≠ none).card

/-- The number of selected input (or output) tensors without a leg along a check qubit. -/
def single {r : ℕ} (p : Fin r → Option D) (A : Finset D) : ℕ := (A.filter fun d => ∀ a, p a ≠ some d).card

lemma half_star {r : ℕ} {p : Fin r → Option D} (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') (E : Finset D)
    (M : Finset (Fin r)) : ∑ d, loss p (star p E M) E M d + (E.card + present p M) + single p (star p E M) = 2 * (star p E M).card := by
  have h1 := Finset.sum_congr (rfl : (Finset.univ : Finset D) = Finset.univ) fun d _ => loss_star hp E M d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : ∀ X : Finset D, (∑ d, if d ∈ X then 1 else 0) = X.card := fun X => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have h3 : (∑ d, ∑ a, if p a = some d then (if a ∈ M then 1 else 0) else 0) = present p M := by
    rw [Finset.sum_comm]
    unfold present
    rw [Finset.card_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ M)]
    have h4 : (Finset.univ.filter fun a => a ∈ M) = M := by ext a; simp
    rw [h4, Finset.sum_eq_zero (s := Finset.univ.filter fun a => ¬ a ∈ M), add_zero]
    · refine Finset.sum_congr rfl fun a ha => ?_
      cases h : p a with
      | none => simp
      | some i => simp [ha]
    · intro a ha
      rw [Finset.mem_filter] at ha
      simp [ha.2]
  have h5 : (∑ d, if d ∈ star p E M ∧ ∀ a, p a ≠ some d then 1 else 0) = single p (star p E M) := by
    unfold single
    rw [Finset.card_filter, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => d ∈ star p E M)]
    have h4 : (Finset.univ.filter fun d => d ∈ star p E M) = star p E M := by ext a; simp
    rw [h4, Finset.sum_eq_zero (s := Finset.univ.filter fun d => ¬ d ∈ star p E M), add_zero]
    · refine Finset.sum_congr rfl fun d hd => ?_
      simp only [hd, true_and]
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact if_neg fun h => hd.2 h.1
  rw [h2, h2, h3, h5] at h1
  exact h1

/-- **The legs that connect the group to the rest**: `2(|A| + |B|) - m - n`, where `m` is the number of legs at the selected
middle tensors and `n` the number of selected input and output tensors with only one contracted leg. -/
theorem star_legs {r : ℕ} {p₀ p₂ : Fin r → Option D} (h₀ : ∀ a a' d, p₀ a = some d → p₀ a' = some d → a = a')
    (h₂ : ∀ a a' d, p₂ a = some d → p₂ a' = some d → a = a') (E : Finset D) (M : Finset (Fin r)) :
    legs p₀ p₂ (star p₀ E M) (star p₂ E M) E M + (2 * E.card + present p₀ M + present p₂ M) +
      (single p₀ (star p₀ E M) + single p₂ (star p₂ E M)) = 2 * ((star p₀ E M).card + (star p₂ E M).card) := by
  rw [legs_eq_loss]
  have h1 := half_star h₀ E M
  have h2 := half_star h₂ E M
  omega

/-! ### Schedules that pass the tests -/

/-- For every placement of the tensors, the legs between the two sides suffice for the Schmidt rank. -/
def Passes (C : PauliList D) (p₀ p₁ p₂ : Fin C.r → Option D) : Prop :=
  ∀ (A B E : Finset D) (M : Finset (Fin C.r)), (∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E)) → demand C.space A B ≤ legs p₀ p₂ A B E M

/-- The schedule of a branch that occurs, with at most three layers of two-qubit operations, passes. -/
lemma passes_of_branch (C : PauliList D) (hC : C.Commuting) (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    {p : ℕ → Fin C.r → Option D} (hp : Follows c.tree β.2.1 p) : Passes C (p 0) (p 1) (p 2) := fun A B E M hM =>
  placement_bound C hC c hex β hβ hN hp A B E M hM

/-- **Equation (local star)**, `μ(A,B) ≥ m - |A| - |B|`, for a schedule that passes: `A` and `B` are the sets of all input and output
tensors that share a leg with the selected middle tensors.  Every selected input or output tensor with only one contracted leg
adds one. -/
theorem local_star_of_passes {C : PauliList D} (hC : C.Commuting) {p₀ p₁ p₂ : Fin C.r → Option D} (hP : Passes C p₀ p₁ p₂)
    (h₀ : IsLayer C p₀) (h₂ : IsLayer C p₂) (E : Finset D) (M : Finset (Fin C.r)) (hM : ∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E)) :
    (2 * E.card + present p₀ M + present p₂ M) + (single p₀ (star p₀ E M) + single p₂ (star p₂ E M)) ≤
      mu C.space (star p₀ E M) (star p₂ E M) + ((star p₀ E M).card + (star p₂ E M).card) := by
  have h1 := star_legs h₀.inj h₂.inj E M
  have h2 := hP (star p₀ E M) (star p₂ E M) E M hM
  have h3 := demand_add_mu (isotropic_space hC) (star p₀ E M) (star p₂ E M)
  omega

/-- **Equation (local star)** for a branch that occurs in an exact circuit with feedforward and has at most three layers of
two-qubit operations. -/
theorem local_star (C : PauliList D) (hC : C.Commuting) (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    {p : ℕ → Fin C.r → Option D} (hp : Follows c.tree β.2.1 p) (E : Finset D) (M : Finset (Fin C.r))
    (hM : ∀ a d, p 1 a = some d → (a ∈ M ↔ d ∈ E)) :
    (2 * E.card + present (p 0) M + present (p 2) M) + (single (p 0) (star (p 0) E M) + single (p 2) (star (p 2) E M)) ≤
      mu C.space (star (p 0) E M) (star (p 2) E M) + ((star (p 0) E M).card + (star (p 2) E M).card) :=
  local_star_of_passes hC (passes_of_branch C hC c hex β hβ hN hp) (hp.layer 0) (hp.layer 2) E M hM

/-- Every selected tensor has at most one leg that leaves the group. -/
lemma loss_star_le {r : ℕ} {p : Fin r → Option D} (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') (E : Finset D)
    (M : Finset (Fin r)) (d : D) : loss p (star p E M) E M d ≤ if d ∈ star p E M then 1 else 0 := by
  have h1 := loss_star hp E M d
  by_cases h : d ∈ star p E M
  · rw [if_pos h] at h1 ⊢
    by_cases h3 : d ∈ E
    · rw [if_pos h3] at h1
      omega
    · obtain h4 | ⟨a, h4, h5⟩ := mem_star.mp h
      · exact absurd h4 h3
      · have h6 : 1 ≤ ∑ a, if p a = some d then (if a ∈ M then 1 else 0) else 0 := by
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
          rw [if_pos h5, if_pos h4]
        omega
  · rw [if_neg h] at h1 ⊢
    omega

/-- A tensor with all its legs in the group has none that leaves it. -/
lemma loss_star_zero {r : ℕ} {p : Fin r → Option D} {E : Finset D} {M : Finset (Fin r)} {d : D} (hd : d ∈ E)
    (h : ∀ a, p a = some d → a ∈ M) : loss p (star p E M) E M d = 0 := by
  unfold loss
  have h1 : d ∈ star p E M := mem_star.mpr (Or.inl hd)
  rw [Finset.sum_eq_zero fun a _ => ?_]
  · simp [h1, hd, far]
  · split_ifs with h2
    · simp [h1, h a h2, far]
    · rfl

/-- The legs that leave the group, for a set `X` of selected tensors with all legs in the group. -/
lemma sum_loss_star {r : ℕ} {p : Fin r → Option D} (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') {E : Finset D}
    {M : Finset (Fin r)} {X : Finset D} (hX : ∀ d ∈ X, d ∈ E ∧ ∀ a, p a = some d → a ∈ M) :
    ∑ d, loss p (star p E M) E M d + X.card ≤ (star p E M).card := by
  have h1 : ∀ d, loss p (star p E M) E M d + (if d ∈ X then 1 else 0) ≤ if d ∈ star p E M then 1 else 0 := by
    intro d
    by_cases h : d ∈ X
    · rw [if_pos h, loss_star_zero (hX d h).1 (hX d h).2, if_pos (mem_star.mpr (Or.inl (hX d h).1))]
    · rw [if_neg h, add_zero]
      exact loss_star_le hp E M d
  have h2 : ∀ X : Finset D, (∑ d, if d ∈ X then 1 else 0) = X.card := fun X => by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have h3 := Finset.sum_le_sum fun d (_ : d ∈ (Finset.univ : Finset D)) => h1 d
  rwa [Finset.sum_add_distrib, h2, h2] at h3

/-- **A selected tensor with all its legs in the group forces a stabilizer**: a Pauli operator other than the identity that commutes
with all checks is supported on the selected inputs or on the selected outputs. -/
theorem star_stabilizer {C : PauliList D} (hC : C.Commuting) {p₀ p₁ p₂ : Fin C.r → Option D} (hP : Passes C p₀ p₁ p₂)
    (h₀ : IsLayer C p₀) (h₂ : IsLayer C p₂) {E : Finset D} {M : Finset (Fin C.r)} (hM : ∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E))
    {d : D} (hd : d ∈ E) (h : (∀ a, p₀ a = some d → a ∈ M) ∨ ∀ a, p₂ a = some d → a ∈ M) :
    ∃ v ∈ normalizer C.space, v ≠ 0 ∧ (On (star p₀ E M) v ∨ On (star p₂ E M) v) := by
  by_contra hno
  push Not at hno
  have h1 : mu C.space (star p₀ E M) (star p₂ E M) = 0 := by
    refine mu_zero (isotropic_space hC) (fun v hv hA => ?_) fun v hv hB => ?_
    · by_contra h0
      exact (hno v hv h0).1 hA
    · by_contra h0
      exact (hno v hv h0).2 hB
  have h2 := demand_add_mu (isotropic_space hC) (star p₀ E M) (star p₂ E M)
  have h3 := hP (star p₀ E M) (star p₂ E M) E M hM
  rw [legs_eq_loss] at h3
  have h4 := sum_loss_star h₀.inj (E := E) (M := M) (X := ∅) (by simp)
  have h5 := sum_loss_star h₂.inj (E := E) (M := M) (X := ∅) (by simp)
  rw [Finset.card_empty, add_zero] at h4 h5
  rcases h with h | h
  · have h6 := sum_loss_star h₀.inj (E := E) (M := M) (X := {d}) (by simpa using ⟨hd, h⟩)
    rw [Finset.card_singleton] at h6
    omega
  · have h6 := sum_loss_star h₂.inj (E := E) (M := M) (X := {d}) (by simpa using ⟨hd, h⟩)
    rw [Finset.card_singleton] at h6
    omega

end C3.Legs
