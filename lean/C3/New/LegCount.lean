import C3.New.LegRank
import C3.New.ThreeLayers

/-!
# Schmidt rank bound for a fixed schedule

Appendix F, "Schmidt rank bound for a fixed schedule".  The two-qubit operations of a layer act along a matching of
the connectivity graph.  `IsLayer C p` describes it by the partner `p a` of every check qubit `a`, with `none` for an
idle one.  A schedule consists of three layers `p 0`, `p 1`, `p 2`.

* `placement_bound`: for every branch of an exact circuit with at most three layers of two-qubit operations that
  occurs, and for every placement of the tensors on two sides, the number `λ(A,B)` is at most the number `legs` of the
  legs between the two sides.  The first tensor of data qubit `i` is on the first side iff `i ∈ A`, its last tensor
  iff `i ∈ B`, and `E` and `M` are the data qubits and the check qubits with middle tensor on the first side.  The
  schedule can contain more operations than the branch, which covers added identities.
* `count`: the rule of the paper in three steps, and `leg_bound`: `λ(A,B) ≤ count` for the schedule of a branch.
* `count_eq_legs` and `count_le_legs`: the rule attains the minimum over all sides of the middle tensors.
* `count_mono` and `exists_maximal`: a larger matching does not lower the count, and every matching is contained in
  a maximal one.

`C3.New.LocalStar` applies the bound to a group around selected middle tensors, equation (local star).
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Schedules -/

/-- One layer of two-qubit operations: a matching of the connectivity graph.  `p a` is the data qubit with which the
check qubit `a` interacts, and `p a = none` if it is idle. -/
structure IsLayer (C : PauliList D) (p : Fin C.r → Option D) : Prop where
  adj : ∀ a d, p a = some d → (tanner C).Adj (Sum.inr a) (Sum.inl d)
  inj : ∀ a a' d, p a = some d → p a' = some d → a = a'

/-- The schedule `p` contains the two-qubit operations of a branch. -/
structure Follows {C : PauliList D} {R : Type} (t : GTree (D ⊕ Fin C.r) (HwLocal (tanner C)) R) (β : t.Traj)
    (p : ℕ → Fin C.r → Option D) : Prop where
  layer : ∀ l, IsLayer C (p l)
  pair : ∀ l a d, pairAt t β l (Sum.inr a) (Sum.inl d) → p l a = some d

/-- **Every branch has a schedule.** -/
lemma exists_follows {C : PauliList D} {R : Type} (t : GTree (D ⊕ Fin C.r) (HwLocal (tanner C)) R) (β : t.Traj) :
    ∃ p, Follows t β p ∧ ∀ l a d, p l a = some d → pairAt t β l (Sum.inr a) (Sum.inl d) := by
  classical
  let p : ℕ → Fin C.r → Option D := fun l a =>
    if h : ∃ d, pairAt t β l (Sum.inr a) (Sum.inl d) then some h.choose else none
  have h1 : ∀ l a d, p l a = some d → pairAt t β l (Sum.inr a) (Sum.inl d) := by
    intro l a d h
    change (if h : ∃ d, pairAt t β l (Sum.inr a) (Sum.inl d) then some h.choose else none) = some d at h
    split_ifs at h with h2
    exact Option.some_injective _ h ▸ h2.choose_spec
  refine ⟨p, ⟨fun l => ⟨fun a d h => (pairAt_matching t β l).adj _ _ (h1 l a d h) (by simp), fun a a' d h h' => ?_⟩, ?_⟩, h1⟩
  · have hm := pairAt_matching t β l
    exact Sum.inr_injective (hm.unique _ _ _ (hm.symm _ _ (h1 l a d h)) (hm.symm _ _ (h1 l a' d h')) (by simp) (by simp))
  · intro l a d h
    have h2 : ∃ d, pairAt t β l (Sum.inr a) (Sum.inl d) := ⟨d, h⟩
    change (if h : ∃ d, pairAt t β l (Sum.inr a) (Sum.inl d) then some h.choose else none) = some d
    rw [dif_pos h2]
    exact congrArg some (Sum.inl_injective ((pairAt_matching t β l).unique _ _ _ h2.choose_spec h (by simp) (by simp)))

/-- Only the counted layers contain pairs. -/
lemma pairAt_lt {V : Type} [Fintype V] [DecidableEq V] {ok : QOp V → Prop} {R : Type} : ∀ (t : GTree V ok R) (β : t.Traj) (l : ℕ) (u v : V),
    pairAt t β l u v → l < t.layersWith QOp.IsTwoQubit β := by
  intro t
  induction t with
  | stop r => intro _ _ _ _ h; exact h.elim
  | step L next ih =>
    rintro ⟨o, a, β⟩ l u v h
    simp only [pairAt] at h
    simp only [GTree.layersWith]
    by_cases h2 : ∃ i, (L.prim i).IsTwoQubit
    · rw [if_pos h2] at h
      rw [if_pos h2]
      cases l with
      | zero => omega
      | succ l =>
        have := ih o β l u v h
        omega
    · rw [if_neg h2] at h
      rw [if_neg h2, zero_add]
      exact ih o β l u v h
  | coin n p hp next ih =>
    rintro ⟨i, β⟩ l u v h
    exact ih i β l u v h

/-! ### Legs between two sides -/

/-- The leg from a tensor on side `m` to a tensor on side `x` counts if the sides differ.  An absent leg does not
count. -/
def far (x : Option Bool) (m : Bool) : ℕ := match x with
  | some u => if u = m then 0 else 1
  | none => 0

/-- The side of the tensor to which the leg along a check qubit leads. -/
def side (A : Finset D) (d : Option D) : Option Bool := d.map fun d => decide (d ∈ A)

/-- **The number of legs between the two sides**, for the first tensors in `A`, the last tensors in `B` and the middle
tensors in `E` and `M` on the first side.  Every data qubit has a leg to its middle tensor and one from it, and
every check qubit has a leg for each of its interactions in the first and in the last layer. -/
def legs {r : ℕ} (p₀ p₂ : Fin r → Option D) (A B E : Finset D) (M : Finset (Fin r)) : ℕ :=
  ∑ d, (far (some (decide (d ∈ A))) (decide (d ∈ E)) + far (some (decide (d ∈ B))) (decide (d ∈ E))) +
    ∑ a, (far (side A (p₀ a)) (decide (a ∈ M)) + far (side B (p₂ a)) (decide (a ∈ M)))

lemma card_symmDiff_eq {X : Type} [Fintype X] [DecidableEq X] (S T : Finset X) :
    (S ∆ T).card = ∑ x, far (some (decide (x ∈ T))) (decide (x ∈ S)) := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S ∆ T)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun x => ¬ x ∈ S ∆ T), add_zero]
  · refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_symmDiff] at hx
    unfold far
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp_all
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_symmDiff] at hx
    unfold far
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp_all

lemma card_disjSum_symmDiff {X Y : Type} [DecidableEq X] [DecidableEq Y] (S S' : Finset X) (T T' : Finset Y) :
    (S.disjSum T ∆ S'.disjSum T').card = (S ∆ S').card + (T ∆ T').card := by
  have h : S.disjSum T ∆ S'.disjSum T' = (S ∆ S').disjSum (T ∆ T') := by
    ext x
    rcases x with x | x <;> simp [Finset.mem_symmDiff]
  rw [h, Finset.card_disjSum]

/-- The check qubits on the first side at the first or last layer: a check qubit is on the side of its partner, and
on the side of its middle tensor if it is idle. -/
def checkSide {r : ℕ} (p : Fin r → Option D) (A : Finset D) (M : Finset (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter fun a => (side A (p a)).getD (decide (a ∈ M)) = true

lemma card_checkSide {r : ℕ} (p : Fin r → Option D) (A : Finset D) (M : Finset (Fin r)) :
    (M ∆ checkSide p A M).card = ∑ a, far (side A (p a)) (decide (a ∈ M)) := by
  rw [card_symmDiff_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (a ∈ checkSide p A M) ↔ (side A (p a)).getD (decide (a ∈ M)) = true := by
    unfold checkSide
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have h1 : decide (a ∈ checkSide p A M) = (side A (p a)).getD (decide (a ∈ M)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact h
  have h2 : ∀ (x : Option Bool) (m : Bool), far (some (x.getD m)) m = far x m := by decide
  rw [h1, h2]

lemma dataIn_disjSum {C : PauliList D} (A : Finset D) (T : Finset (Fin C.r)) :
    dataIn (tannerPos C) (A.disjSum T) = A := by
  ext d
  unfold dataIn
  rw [Finset.mem_filter]
  change _ ∧ Sum.inl d ∈ A.disjSum T ↔ _
  rw [Finset.inl_mem_disjSum]
  exact and_iff_right (Finset.mem_univ _)

/-- **The Schmidt rank that three layers can reach.**  In a branch that occurs, with at most three layers of
two-qubit operations, `λ(A,B)` is at most the number of legs between the two sides, for every placement of the
middle tensors.  A two-qubit operation of the middle layer is one tensor, so its two qubits are on the same side. -/
theorem placement_bound (C : PauliList D) (hC : C.Commuting) (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    {p : ℕ → Fin C.r → Option D} (hp : Follows c.tree β.2.1 p) (A B E : Finset D) (M : Finset (Fin C.r))
    (hM : ∀ a d, p 1 a = some d → (a ∈ M ↔ d ∈ E)) : demand C.space A B ≤ legs (p 0) (p 2) A B E M := by
  classical
  let U : ℕ → Finset (D ⊕ Fin C.r) := fun l => match l with
    | 0 => A.disjSum (checkSide (p 0) A M)
    | 1 => E.disjSum M
    | _ + 2 => B.disjSum (checkSide (p 2) B M)
  have hside : ∀ (l : ℕ) (X : Finset D) (a : Fin C.r) (d : D), p l a = some d → (a ∈ checkSide (p l) X M ↔ d ∈ X) := by
    intro l X a d h
    unfold checkSide
    rw [Finset.mem_filter, h]
    simp [side]
  have hU1 : ∀ l a d, pairAt c.tree β.2.1 l (Sum.inr a) (Sum.inl d) → (Sum.inr a ∈ U l ↔ Sum.inl d ∈ U l) := by
    intro l a d h
    have h1 := hp.pair l a d h
    have h2 := (pairAt_lt _ _ _ _ _ h).trans_le hN
    match l, h1, h2 with
    | 0, h1, _ =>
      change Sum.inr a ∈ A.disjSum _ ↔ Sum.inl d ∈ A.disjSum _
      rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum]
      exact hside 0 A a d h1
    | 1, h1, _ =>
      change Sum.inr a ∈ E.disjSum _ ↔ Sum.inl d ∈ E.disjSum _
      rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum]
      exact hM a d h1
    | 2, h1, _ =>
      change Sum.inr a ∈ B.disjSum _ ↔ Sum.inl d ∈ B.disjSum _
      rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum]
      exact hside 2 B a d h1
  have hU : ∀ l u v, pairAt c.tree β.2.1 l u v → (u ∈ U l ↔ v ∈ U l) := by
    intro l u v h
    by_cases huv : u = v
    · rw [huv]
    have h1 := (pairAt_matching c.tree β.2.1 l).adj u v h huv
    rcases u with d | a <;> rcases v with d' | a'
    · exact h1.elim
    · exact (hU1 l a' d ((pairAt_matching c.tree β.2.1 l).symm _ _ h)).symm
    · exact hU1 l a d' h
    · exact h1.elim
  have hok : ∀ p : QOp (D ⊕ Fin C.r), HwLocal (tanner C) p → p.sites.card = 1 ∨ p.sites.card = 2 := by
    rintro p (h1 | ⟨a, b, hab, h1⟩)
    · exact Or.inl h1
    · exact Or.inr (by rw [h1, Finset.card_pair hab.ne])
  have h1 := (cutSum_tree hok c.tree β.2.1 U 3 hN hU).contract β.2.2 fun w => c.ancVec w (β.1 w)
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex β
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz
    exact hβ hz
  have h2 : CheckP10.t35_Phi (tannerPos C) β.2.2 (fun a => ∏ w, c.ancVec w (β.1 w) (a w)) (c.tree.op β.2.1) =
      z • C.proj (c.report β) := hz
  rw [h2] at h1
  have h3 := h1.smul z⁻¹
  rw [smul_smul, inv_mul_cancel₀ hz0, one_smul] at h3
  have hne : C.proj (c.report β) ≠ 0 := fun h0 => hβ (by rw [hz, h0, smul_zero])
  have h4 : dataIn (tannerPos C) (U 3) = B := dataIn_disjSum B _
  have h5 : dataIn (tannerPos C) (U 0) = A := dataIn_disjSum A _
  rw [h4, h5] at h3
  have h6 := (legRank_le_iff B A _ _).mpr h3
  rw [(legRank_proj C hC hne A B).1] at h6
  have h7 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h6
  refine h7.trans (le_of_eq ?_)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  change (E.disjSum M ∆ A.disjSum (checkSide (p 0) A M)).card + (B.disjSum (checkSide (p 2) B M) ∆ E.disjSum M).card +
    (B.disjSum (checkSide (p 2) B M) ∆ B.disjSum (checkSide (p 2) B M)).card = _
  rw [symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, add_zero, symmDiff_comm (B.disjSum _),
    card_disjSum_symmDiff, card_disjSum_symmDiff, card_checkSide, card_checkSide, card_symmDiff_eq, card_symmDiff_eq]
  unfold legs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-! ### The rule of the paper -/

/-- **Steps 2 and 3 of the rule**: the number of legs that a check qubit adds.  Its partners in the three layers are
`j`, `i`, `k`.  If the middle partner `i` is present, the list has the entries `x_i, y_i`, `x_j` if `j` is present and
`y_k` if `k` is present, the middle tensor is on a side with at least half of the entries, and the entries on the other
side are added, minus `[x_i ≠ y_i]`.  If the check qubit is idle in the middle layer and interacts in both the
first and the last layer, `[x_j ≠ y_k]` is added. -/
def extra (xj : Option Bool) (mid : Option (Bool × Bool)) (yk : Option Bool) : ℕ := match mid with
  | some (xi, yi) =>
    min ((xi :: yi :: (xj.toList ++ yk.toList)).count true) ((xi :: yi :: (xj.toList ++ yk.toList)).count false) -
      (if xi = yi then 0 else 1)
  | none => match xj, yk with
    | some u, some v => if u = v then 0 else 1
    | _, _ => 0

/-- **The number of legs by the rule of the paper**: step 1 gives `|A △ B|`. -/
def count {r : ℕ} (p₀ p₁ p₂ : Fin r → Option D) (A B : Finset D) : ℕ :=
  (A ∆ B).card + ∑ a, extra (side A (p₀ a)) ((p₁ a).map fun i => (decide (i ∈ A), decide (i ∈ B))) (side B (p₂ a))

/-- A side with at least half of the entries. -/
def major (xj : Option Bool) (mid : Option (Bool × Bool)) (yk : Option Bool) : Bool := match mid with
  | some (xi, yi) => decide ((xi :: yi :: (xj.toList ++ yk.toList)).count false ≤ (xi :: yi :: (xj.toList ++ yk.toList)).count true)
  | none => (xj <|> yk).getD false

lemma extra_some_le : ∀ (x y : Bool) (u v : Option Bool) (m : Bool),
    (if x = y then 0 else 1) + extra u (some (x, y)) v ≤ far (some x) m + far (some y) m + (far u m + far v m) := by
  decide

lemma extra_some_eq : ∀ (x y : Bool) (u v : Option Bool),
    (if x = y then 0 else 1) + extra u (some (x, y)) v =
      far (some x) (major u (some (x, y)) v) + far (some y) (major u (some (x, y)) v) +
        (far u (major u (some (x, y)) v) + far v (major u (some (x, y)) v)) := by
  decide

lemma extra_none_le : ∀ (u v : Option Bool) (m : Bool), extra u none v ≤ far u m + far v m := by decide

lemma extra_none_eq : ∀ u v : Option Bool, extra u none v = far u (major u none v) + far v (major u none v) := by decide

lemma far_pair_le : ∀ x y m : Bool, (if x = y then 0 else 1) ≤ far (some x) m + far (some y) m := by decide

lemma far_pair_eq : ∀ x y : Bool, (if x = y then 0 else 1) = far (some x) x + far (some y) x := by decide

/-- A sum over the data qubits is a sum over the idle ones and over the partners of the check qubits. -/
lemma sum_partner {r : ℕ} (p : Fin r → Option D) (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') (F : D → ℕ) :
    ∑ d, F d = ∑ d, (if ∃ a, p a = some d then 0 else F d) + ∑ a, (p a).elim 0 F := by
  classical
  have h1 : ∑ a, (p a).elim 0 F = ∑ d, if ∃ a, p a = some d then F d else 0 := by
    have h2 : ∀ a, (p a).elim 0 F = ∑ d, if p a = some d then F d else 0 := by
      intro a
      cases h : p a with
      | none => simp
      | some i => simp
    rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h
    · obtain ⟨a, ha⟩ := h
      rw [Finset.sum_eq_single a, if_pos ha]
      · intro a' _ hne
        exact if_neg fun h' => hne (hp a' a d h' ha)
      · exact fun h' => absurd (Finset.mem_univ _) h'
    · exact Finset.sum_eq_zero fun a _ => if_neg fun h' => h ⟨a, h'⟩
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

lemma card_symmDiff_ite (A B : Finset D) :
    (A ∆ B).card = ∑ d, if decide (d ∈ A) = decide (d ∈ B) then 0 else 1 := by
  rw [symmDiff_comm, card_symmDiff_eq]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [far]

/-- **The rule gives at most the number of legs of any placement.** -/
theorem count_le_legs {r : ℕ} (p₀ p₁ p₂ : Fin r → Option D) (h₁ : ∀ a a' d, p₁ a = some d → p₁ a' = some d → a = a')
    (A B E : Finset D) (M : Finset (Fin r)) (hM : ∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E)) :
    count p₀ p₁ p₂ A B ≤ legs p₀ p₂ A B E M := by
  classical
  unfold count legs
  rw [card_symmDiff_ite, sum_partner p₁ h₁, sum_partner p₁ h₁ fun d => far (some (decide (d ∈ A))) (decide (d ∈ E)) + _,
    add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Nat.add_le_add (Finset.sum_le_sum fun d _ => ?_) (Finset.sum_le_sum fun a _ => ?_)
  · split_ifs
    · exact le_refl _
    · simp
    · exact far_pair_le _ _ _ |>.trans' (by simp_all)
  · cases h : p₁ a with
    | none =>
      change 0 + extra _ none _ ≤ 0 + _
      rw [zero_add, zero_add]
      exact extra_none_le _ _ _
    | some i =>
      have h2 : decide (a ∈ M) = decide (i ∈ E) := decide_eq_decide.mpr (hM a i h)
      rw [h2]
      exact extra_some_le _ _ _ _ _

/-- **The rule attains the minimum**: some placement of the middle tensors has as many legs as the rule counts. -/
theorem count_eq_legs {r : ℕ} (p₀ p₁ p₂ : Fin r → Option D) (h₁ : ∀ a a' d, p₁ a = some d → p₁ a' = some d → a = a')
    (A B : Finset D) : ∃ (E : Finset D) (M : Finset (Fin r)), (∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E)) ∧
      legs p₀ p₂ A B E M = count p₀ p₁ p₂ A B := by
  classical
  let m : Fin r → Bool := fun a => major (side A (p₀ a)) ((p₁ a).map fun i => (decide (i ∈ A), decide (i ∈ B))) (side B (p₂ a))
  let M : Finset (Fin r) := Finset.univ.filter fun a => m a = true
  let E : Finset D := Finset.univ.filter fun d => (∃ a, p₁ a = some d ∧ m a = true) ∨ (¬ (∃ a, p₁ a = some d) ∧ d ∈ A)
  have hMm : ∀ a, decide (a ∈ M) = m a := fun a => by
    have : a ∈ M ↔ m a = true := by
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, this]
  have hE : ∀ d, d ∈ E ↔ (∃ a, p₁ a = some d ∧ m a = true) ∨ (¬ (∃ a, p₁ a = some d) ∧ d ∈ A) := fun d => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  have hcons : ∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E) := by
    intro a d h
    rw [hE, Finset.mem_filter]
    constructor
    · exact fun h' => Or.inl ⟨a, h, h'.2⟩
    · rintro (⟨a', h1, h2⟩ | ⟨h1, -⟩)
      · exact ⟨Finset.mem_univ _, h₁ a' a d h1 h ▸ h2⟩
      · exact absurd ⟨a, h⟩ h1
  refine ⟨E, M, hcons, ?_⟩
  unfold count legs
  rw [card_symmDiff_ite, sum_partner p₁ h₁, sum_partner p₁ h₁ fun d => if decide (d ∈ A) = decide (d ∈ B) then 0 else 1,
    add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · by_cases h : ∃ a, p₁ a = some d
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have h2 : decide (d ∈ E) = decide (d ∈ A) := by
        refine decide_eq_decide.mpr ((hE d).trans ?_)
        constructor
        · rintro (⟨a, h3, -⟩ | h3)
          · exact absurd ⟨a, h3⟩ h
          · exact h3.2
        · exact fun h3 => Or.inr ⟨h, h3⟩
      rw [h2]
      exact (far_pair_eq _ _).symm
  · rw [hMm]
    change _ + (far _ (major _ _ _) + far _ (major _ _ _)) = _
    cases h : p₁ a with
    | none =>
      change 0 + _ = 0 + extra _ none _
      rw [zero_add, zero_add]
      exact (extra_none_eq _ _).symm
    | some i =>
      have h2 : decide (i ∈ E) = m a := by
        rw [← hMm]
        exact (decide_eq_decide.mpr (hcons a i h)).symm
      change far _ (decide (i ∈ E)) + far _ (decide (i ∈ E)) + _ = (if _ then 0 else 1) + _
      rw [h2]
      change far _ (major _ ((p₁ a).map _) _) + far _ (major _ ((p₁ a).map _) _) + _ = _
      rw [h]
      exact (extra_some_eq _ _ _ _).symm

/-- **The test for a schedule**: for the schedule of a branch that occurs, with at most three layers of two-qubit
operations, the number of legs by the rule is at least `λ(A,B)`, for every set `A` of inputs and every set `B` of
outputs. -/
theorem leg_bound (C : PauliList D) (hC : C.Commuting) (c : HwCircuit (tanner C) (tannerPos C) (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (β : c.FTraj) (hβ : c.K β ≠ 0) (hN : c.tree.layersWith QOp.IsTwoQubit β.2.1 ≤ 3)
    {p : ℕ → Fin C.r → Option D} (hp : Follows c.tree β.2.1 p) (A B : Finset D) :
    demand C.space A B ≤ count (p 0) (p 1) (p 2) A B := by
  obtain ⟨E, M, h1, h2⟩ := count_eq_legs (p 0) (p 1) (p 2) (hp.layer 1).inj A B
  rw [← h2]
  exact placement_bound C hC c hex β hβ hN hp A B E M h1

/-! ### Larger matchings -/

/-- The layer `q` contains the operations of `p`. -/
def Extends {r : ℕ} (p q : Fin r → Option D) : Prop := ∀ a d, p a = some d → q a = some d

/-- A maximal matching: no idle check qubit has an unused adjacent data qubit. -/
def IsMaximal (C : PauliList D) (p : Fin C.r → Option D) : Prop :=
  ∀ a d, p a = none → (tanner C).Adj (Sum.inr a) (Sum.inl d) → ∃ a', p a' = some d

lemma legs_mono {r : ℕ} {p₀ p₂ q₀ q₂ : Fin r → Option D} (h₀ : Extends p₀ q₀) (h₂ : Extends p₂ q₂) (A B E : Finset D)
    (M : Finset (Fin r)) : legs p₀ p₂ A B E M ≤ legs q₀ q₂ A B E M := by
  have h : ∀ (p q : Fin r → Option D) (X : Finset D) (a : Fin r), Extends p q → ∀ m, far (side X (p a)) m ≤ far (side X (q a)) m := by
    intro p q X a hpq m
    cases h1 : p a with
    | none => exact Nat.zero_le _
    | some d => rw [hpq a d h1]
  exact Nat.add_le_add_left (Finset.sum_le_sum fun a _ => Nat.add_le_add (h p₀ q₀ A a h₀ _) (h p₂ q₂ B a h₂ _)) _

/-- **Additional operations never lower the count of legs.** -/
theorem count_mono {r : ℕ} {p₀ p₁ p₂ q₀ q₁ q₂ : Fin r → Option D} (hq : ∀ a a' d, q₁ a = some d → q₁ a' = some d → a = a')
    (h₀ : Extends p₀ q₀) (h₁ : Extends p₁ q₁) (h₂ : Extends p₂ q₂) (A B : Finset D) :
    count p₀ p₁ p₂ A B ≤ count q₀ q₁ q₂ A B := by
  obtain ⟨E, M, h3, h4⟩ := count_eq_legs q₀ q₁ q₂ hq A B
  rw [← h4]
  exact (count_le_legs p₀ p₁ p₂ (fun a a' d h h' => hq a a' d (h₁ a d h) (h₁ a' d h')) A B E M
    fun a d h => h3 a d (h₁ a d h)).trans (legs_mono h₀ h₂ A B E M)

/-- **Every matching is contained in a maximal one.** -/
theorem exists_maximal (C : PauliList D) {p : Fin C.r → Option D} (hp : IsLayer C p) :
    ∃ q, IsLayer C q ∧ Extends p q ∧ IsMaximal C q := by
  classical
  let S : Finset (Fin C.r → Option D) := Finset.univ.filter fun q => IsLayer C q ∧ Extends p q
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image (fun q => (Finset.univ.filter fun a => q a ≠ none).card)
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, fun _ _ h => h⟩⟩
  obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.mp hq
  refine ⟨q, hq1, hq2, fun a d ha hadj => ?_⟩
  by_contra hno
  push Not at hno
  let q' : Fin C.r → Option D := Function.update q a (some d)
  have h1 : IsLayer C q' := by
    refine ⟨fun b e h => ?_, fun b b' e h h' => ?_⟩
    · by_cases hb : b = a
      · subst hb
        have h2 : q' b = some d := Function.update_self _ _ _
        rw [h2] at h
        exact Option.some_injective _ h ▸ hadj
      · have h2 : q' b = q b := Function.update_of_ne hb _ _
        exact hq1.adj b e (h2 ▸ h)
    · have key : ∀ b, b ≠ a → q' b = q b := fun b hb => Function.update_of_ne hb _ _
      have h2 : q' a = some d := Function.update_self _ _ _
      by_cases hb : b = a <;> by_cases hb' : b' = a
      · rw [hb, hb']
      · rw [hb, h2] at h
        rw [key b' hb', ← h] at h'
        exact absurd h' (hno b')
      · rw [hb', h2] at h'
        rw [key b hb, ← h'] at h
        exact absurd h (hno b)
      · rw [key b hb] at h
        rw [key b' hb'] at h'
        exact hq1.inj b b' e h h'
  have h2 : Extends p q' := by
    intro b e h
    have h3 : b ≠ a := by
      rintro rfl
      rw [hq2 b e h] at ha
      cases ha
    exact (Function.update_of_ne h3 _ _).trans (hq2 b e h)
  have h3 := hmax q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have h4 : (Finset.univ.filter fun b => q b ≠ none) ⊂ Finset.univ.filter fun b => q' b ≠ none := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hb ⊢
      refine ⟨hb.1, ?_⟩
      have h5 : b ≠ a := by
        rintro rfl
        exact hb.2 ha
      have h6 : q' b = q b := Function.update_of_ne h5 _ _
      rw [h6]
      exact hb.2
    · have h5 : a ∈ Finset.univ.filter fun b => q' b ≠ none := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h6 : q' a = some d := Function.update_self _ _ _
        rw [h6]
        simp
      rw [← h] at h5
      exact (Finset.mem_filter.mp h5).2 ha
  exact absurd h3 (not_le.mpr (Finset.card_lt_card h4))

end C3.Legs
