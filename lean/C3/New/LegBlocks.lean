import C3.New.PatchStrips

/-!
# The numbers `λ(A,B)` of a strip from a table

The stabilizers of `|Π_s⟩⟩` restricted to a strip are the checks on the inputs, the checks on the outputs, and the two logical
operators on both.  The checks on the inputs and those on the outputs have disjoint supports, so that

`λ(A,B) + |A| + |B| = r(A) + r(B) + [X̄ restricted to A or to B is not a restricted check] + [the same for Z̄]`,

where `r(A)` is the rank of the checks restricted to `A`.  Hence a table with one entry for every set `A` gives all numbers
`λ(A,B)`.  `rankAt_eq_quick` proves this formula, and `checkTable` compares the table with ranks computed by elimination.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

/-! ### Sums of spaces with disjoint supports -/

section Blocks

variable {κ : Type} [Finite κ] (e : κ → ℕ)

/-- Keep the coordinates of a mask. -/
def keep (M : ℕ) : (κ → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) where
  toFun v k := if M.testBit (e k) then v k else 0
  map_add' v w := by
    funext k
    change (if _ then v k + w k else 0) = (if _ then v k else 0) + if _ then w k else 0
    split_ifs <;> simp
  map_smul' c v := by
    funext k
    change (if _ then c * v k else 0) = c * if _ then v k else 0
    split_ifs <;> simp

lemma keep_vecOf (M a : ℕ) : keep e M (vecOf e a) = vecOf e (Nat.land M a) := by
  funext k
  change (if M.testBit (e k) then vecOf e a k else 0) = vecOf e (M &&& a) k
  rw [Nat.and_comm, vecOf_and]

lemma map_keep (M : ℕ) (l : List ℕ) : (spanL e l).map (keep e M) = spanL e (l.map (Nat.land M)) := by
  unfold spanL
  rw [Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem ha, (keep_vecOf e M a).symm⟩
  · rintro ⟨_, ha, rfl⟩
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    exact ⟨_, ⟨a, ha', rfl⟩, keep_vecOf e M a⟩

/-- A linear map that fixes or kills every generator maps the span to itself. -/
lemma keep_mem {M : ℕ} {l : List ℕ} (h : ∀ a ∈ l, Nat.land M a = a ∨ Nat.land M a = 0) {v : κ → ZMod 2} (hv : v ∈ spanL e l) :
    keep e M v ∈ spanL e l := by
  have h1 : (spanL e l).map (keep e M) ≤ spanL e l := by
    rw [map_keep]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ha, rfl⟩
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
    rcases h a ha' with h2 | h2
    · rw [h2]
      exact Submodule.subset_span ⟨a, ha', rfl⟩
    · rw [h2, vecOf_zero]
      exact Submodule.zero_mem _
  exact h1 ⟨v, hv, rfl⟩

lemma keep_fix {M : ℕ} {l : List ℕ} (h : ∀ a ∈ l, Nat.land M a = a) {v : κ → ZMod 2} (hv : v ∈ spanL e l) : keep e M v = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [keep_vecOf, h a ha]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, hx]

lemma keep_kill {M : ℕ} {l : List ℕ} (h : ∀ a ∈ l, Nat.land M a = 0) {v : κ → ZMod 2} (hv : v ∈ spanL e l) : keep e M v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [keep_vecOf, h a ha, vecOf_zero]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- One more vector increases the dimension by one if it is new. -/
lemma finrank_add_vector (S : Submodule (ZMod 2) (κ → ZMod 2)) (v : κ → ZMod 2) [Decidable (v ∈ S)] :
    Module.finrank (ZMod 2) (S ⊔ Submodule.span (ZMod 2) {v} : Submodule (ZMod 2) (κ → ZMod 2)) =
      Module.finrank (ZMod 2) S + if v ∈ S then 0 else 1 := by
  split_ifs with h
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h), add_zero]
  · exact Submodule.finrank_sup_span_singleton h

/-- **The dimension of two spaces with disjoint supports and two vectors of different types.** -/
theorem finrank_blocks {L₁ L₂ : List ℕ} {P Q X : ℕ} {g₁ g₂ : ℕ} (h1P : ∀ a ∈ L₁, Nat.land P a = a) (h1Q : ∀ a ∈ L₁, Nat.land Q a = 0)
    (h2P : ∀ a ∈ L₂, Nat.land P a = 0) (h2Q : ∀ a ∈ L₂, Nat.land Q a = a)
    (hsum : ∀ g ∈ [g₁, g₂], vecOf e g = vecOf e (Nat.land P g) + vecOf e (Nat.land Q g))
    (hX : ∀ a ∈ L₁ ++ L₂, Nat.land X a = a ∨ Nat.land X a = 0) (hg₁ : Nat.land X g₁ = g₁) (hg₂ : Nat.land X g₂ = 0)
    [Decidable (vecOf e (Nat.land P g₁) ∈ spanL e L₁ ∧ vecOf e (Nat.land Q g₁) ∈ spanL e L₂)]
    [Decidable (vecOf e (Nat.land P g₂) ∈ spanL e L₁ ∧ vecOf e (Nat.land Q g₂) ∈ spanL e L₂)] :
    Module.finrank (ZMod 2) (spanL e (L₁ ++ L₂ ++ [g₁, g₂])) =
      Module.finrank (ZMod 2) (spanL e L₁) + Module.finrank (ZMod 2) (spanL e L₂) +
        (if vecOf e (Nat.land P g₁) ∈ spanL e L₁ ∧ vecOf e (Nat.land Q g₁) ∈ spanL e L₂ then 0 else 1) +
        if vecOf e (Nat.land P g₂) ∈ spanL e L₁ ∧ vecOf e (Nat.land Q g₂) ∈ spanL e L₂ then 0 else 1 := by
  classical
  have happ : ∀ l l' : List ℕ, spanL e (l ++ l') = spanL e l ⊔ spanL e l' := fun l l' => by
    unfold spanL
    rw [← Submodule.span_union, ← Set.image_union]
    congr 2
    ext a
    exact List.mem_append
  have hmem : ∀ g ∈ [g₁, g₂], (vecOf e g ∈ spanL e (L₁ ++ L₂) ↔ vecOf e (Nat.land P g) ∈ spanL e L₁ ∧ vecOf e (Nat.land Q g) ∈ spanL e L₂) := by
    intro g hg
    rw [happ]
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
      constructor
      · rw [← keep_vecOf, ← huv, map_add, keep_fix e h1P hu, keep_kill e h2P hv, add_zero]
        exact hu
      · rw [← keep_vecOf, ← huv, map_add, keep_kill e h1Q hu, keep_fix e h2Q hv, zero_add]
        exact hv
    · rintro ⟨h1, h2⟩
      rw [hsum g hg]
      exact Submodule.add_mem_sup h1 h2
  have h3 : Module.finrank (ZMod 2) (spanL e (L₁ ++ L₂)) = Module.finrank (ZMod 2) (spanL e L₁) + Module.finrank (ZMod 2) (spanL e L₂) := by
    have h4 : spanL e L₁ ⊓ spanL e L₂ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
      rw [← keep_fix e h1P hx1, keep_kill e h2P hx2]
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq (spanL e L₁) (spanL e L₂)
    rw [h4, finrank_bot, add_zero] at h5
    rw [happ, h5]
  have h6 : vecOf e g₂ ∈ spanL e (L₁ ++ L₂) ⊔ Submodule.span (ZMod 2) {vecOf e g₁} ↔ vecOf e g₂ ∈ spanL e (L₁ ++ L₂) := by
    refine ⟨fun h => ?_, fun h => Submodule.mem_sup_left h⟩
    obtain ⟨s, hs, y, hy, hsy⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h7 : keep e X s + c • vecOf e g₁ = 0 := by
      have h8 := congrArg (keep e X) hsy
      rwa [map_add, map_smul, keep_vecOf, keep_vecOf, hg₁, hg₂, vecOf_zero] at h8
    have h9 : c • vecOf e g₁ = -keep e X s := (neg_eq_of_add_eq_zero_right h7).symm
    rw [← hsy, h9]
    exact Submodule.add_mem _ hs (Submodule.neg_mem _ (keep_mem e hX hs))
  have h10 : spanL e (L₁ ++ L₂ ++ [g₁, g₂]) = spanL e (L₁ ++ L₂) ⊔ Submodule.span (ZMod 2) {vecOf e g₁} ⊔ Submodule.span (ZMod 2) {vecOf e g₂} := by
    rw [happ, spanL_cons, spanL_cons, spanL_nil, sup_bot_eq, sup_assoc]
  rw [h10, finrank_add_vector, finrank_add_vector, h3]
  congr 1
  · congr 1
    exact if_congr (hmem g₁ (by simp)) rfl rfl
  · exact if_congr (h6.trans (hmem g₂ (by simp))) rfl rfl

end Blocks

/-! ### The table -/

/-- The bit `k` of a number, as a number. -/
def bitN (a k : ℕ) : ℕ := Nat.land (Nat.shiftRight a k) 1

lemma bitN_eq (a k : ℕ) : bitN a k = if a.testBit k then 1 else 0 := by
  have h1 : bitN a k = (a >>> k) % 2 := Nat.and_one_is_mod _
  rw [h1, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : a / 2 ^ k % 2 = 1
  · rw [decide_eq_true h, h]
    rfl
  · rw [decide_eq_false h]
    have h2 : a / 2 ^ k % 2 = 0 := by omega
    rw [h2]
    rfl

/-- The entry of the table for `A`: five bits for the rank of the checks restricted to `A`, and one bit for each of the two
logical operators whose restriction to `A` is not a restricted check. -/
def entry (T A : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 A)) 255

/-- The rank for `(A,B)` from two entries. -/
def quick (T A B : ℕ) : ℕ := force (entry T A) fun a => force (entry T B) fun b => force (Nat.lor a b) fun c =>
  Nat.add (Nat.add (Nat.land a 31) (Nat.land b 31)) (Nat.add (bitN c 5) (bitN c 6))

/-- The rank of a list of masks is `r`. -/
def hasRank (N : ℕ) (l : List ℕ) (r : ℕ) : Bool := Option.casesOn (rankOf N l) false fun k => Nat.beq k r

lemma hasRank_sound {N : ℕ} {l : List ℕ} {r : ℕ} (h : hasRank N l r = true) : rankOf N l = some r := by
  unfold hasRank at h
  cases h1 : rankOf N l with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some k => rw [h1] at h; rw [Nat.eq_of_beq_eq_true h]

/-- One entry for one side of the strip. -/
def checkEntry (N : ℕ) (R : List ℕ) (g₁ g₂ M t : ℕ) : Bool :=
  force t fun t => force M fun M => force (Nat.land t 31) fun r =>
    cond (hasRank N (R.map (Nat.land M)) r)
      (cond (hasRank N (Nat.land M g₁ :: R.map (Nat.land M)) (Nat.add r (bitN t 5)))
        (hasRank N (Nat.land M g₂ :: R.map (Nat.land M)) (Nat.add r (bitN t 6))) false) false

/-- All entries below `k`. -/
def checkTable (n : ℕ) (R₁ R₂ : List ℕ) (g₁ g₂ T : ℕ) : ℕ → Bool
  | 0 => true
  | A + 1 => cond (checkEntry (Nat.mul 4 n) R₁ g₁ g₂ (legMask n A 0) (entry T A))
      (cond (checkEntry (Nat.mul 4 n) R₂ g₁ g₂ (legMask n 0 A) (entry T A)) (checkTable n R₁ R₂ g₁ g₂ T A) false) false

lemma cond_true_left {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a
  · exact absurd h (by simp)
  · exact ⟨rfl, h⟩

lemma checkTable_sound {n : ℕ} {R₁ R₂ : List ℕ} {g₁ g₂ T : ℕ} : ∀ {k : ℕ}, checkTable n R₁ R₂ g₁ g₂ T k = true → ∀ A < k,
    checkEntry (4 * n) R₁ g₁ g₂ (legMask n A 0) (entry T A) = true ∧ checkEntry (4 * n) R₂ g₁ g₂ (legMask n 0 A) (entry T A) = true
  | 0, _, A, hA => absurd hA (Nat.not_lt_zero _)
  | k + 1, h, A, hA => by
    unfold checkTable at h
    obtain ⟨h1, h2⟩ := cond_true_left h
    obtain ⟨h3, h4⟩ := cond_true_left h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hA with h5 | rfl
    · exact checkTable_sound h4 A h5
    · exact ⟨h1, h3⟩

section Entry

variable {κ : Type} [Finite κ] (e : κ → ℕ)

/-- The meaning of an entry. -/
lemma checkEntry_sound {N : ℕ} (he : ∀ q < N, ∃ k, e k = q) {R : List ℕ} {g₁ g₂ M t : ℕ} (h : checkEntry N R g₁ g₂ M t = true) :
    Module.finrank (ZMod 2) (spanL e (R.map (Nat.land M))) = Nat.land t 31 ∧
    (vecOf e (Nat.land M g₁) ∈ spanL e (R.map (Nat.land M)) ↔ t.testBit 5 = false) ∧
    (vecOf e (Nat.land M g₂) ∈ spanL e (R.map (Nat.land M)) ↔ t.testBit 6 = false) := by
  classical
  unfold checkEntry at h
  rw [force_eq, force_eq, force_eq] at h
  obtain ⟨h1, h2⟩ := cond_true_left h
  obtain ⟨h3, h4⟩ := cond_true_left h2
  have h1' := finrank_of_rankOf e he (hasRank_sound h1)
  have key : ∀ g k, Module.finrank (ZMod 2) (spanL e (Nat.land M g :: R.map (Nat.land M))) = Nat.land t 31 + bitN t k →
      (vecOf e (Nat.land M g) ∈ spanL e (R.map (Nat.land M)) ↔ t.testBit k = false) := by
    intro g k h5
    rw [spanL_cons, sup_comm, finrank_add_vector, h1', bitN_eq] at h5
    by_cases h6 : vecOf e (Nat.land M g) ∈ spanL e (R.map (Nat.land M))
    · rw [if_pos h6] at h5
      refine ⟨fun _ => ?_, fun _ => h6⟩
      cases h7 : t.testBit k
      · rfl
      · rw [h7, if_pos rfl] at h5
        omega
    · rw [if_neg h6] at h5
      refine ⟨fun h7 => absurd h7 h6, fun h7 => ?_⟩
      rw [h7, if_neg (by simp)] at h5
      omega
  exact ⟨h1', key g₁ 5 (finrank_of_rankOf e he (hasRank_sound h3)), key g₂ 6 (finrank_of_rankOf e he (hasRank_sound h4))⟩

end Entry

/-! ### The bits of the masks -/

lemma testBit_legMask' (n A B x : ℕ) : (legMask n A B).testBit x =
    ((A.testBit x || (decide (n ≤ x) && B.testBit (x - n))) ||
      (decide (2 * n ≤ x) && (A.testBit (x - 2 * n) || (decide (n ≤ x - 2 * n) && B.testBit (x - 2 * n - n))))) := by
  unfold legMask
  rw [force_eq]
  change ((A ||| (B <<< n)) ||| ((A ||| (B <<< n)) <<< (2 * n))).testBit x = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_or, Nat.testBit_shiftLeft]

lemma legMask_split (n A B : ℕ) : legMask n A B = legMask n A 0 ||| legMask n 0 B := by
  refine Nat.eq_of_testBit_eq fun x => ?_
  rw [Nat.testBit_or, testBit_legMask', testBit_legMask', testBit_legMask']
  simp only [Nat.zero_testBit, Bool.and_false, Bool.or_false, Bool.false_or]
  generalize A.testBit x = a, decide (n ≤ x) = b₁, B.testBit (x - n) = b₂, decide (2 * n ≤ x) = c, A.testBit (x - 2 * n) = d,
    decide (n ≤ x - 2 * n) = f₁, B.testBit (x - 2 * n - n) = f₂
  revert a b₁ b₂ c d f₁ f₂
  decide

lemma legMask_mono {n A A' B B' : ℕ} (hA : ∀ i, A.testBit i = true → A'.testBit i = true)
    (hB : ∀ i, B.testBit i = true → B'.testBit i = true) (x : ℕ) (h : (legMask n A B).testBit x = true) :
    (legMask n A' B').testBit x = true := by
  rw [testBit_legMask'] at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (h | ⟨h, h'⟩) | ⟨h, h' | ⟨h', h''⟩⟩
  · exact Or.inl (Or.inl (hA _ h))
  · exact Or.inl (Or.inr ⟨h, hB _ h'⟩)
  · exact Or.inr ⟨h, Or.inl (hA _ h')⟩
  · exact Or.inr ⟨h, Or.inr ⟨h', hB _ h''⟩⟩

lemma land_zero_of_sub {P Q a : ℕ} (h : ∀ x, P.testBit x = true → Q.testBit x = true) (hQ : Nat.land Q a = 0) : Nat.land P a = 0 := by
  refine Nat.eq_of_testBit_eq fun x => ?_
  have h1 := congrArg (fun y => Nat.testBit y x) hQ
  change (Q &&& a).testBit x = Nat.testBit 0 x at h1
  change (P &&& a).testBit x = _
  rw [Nat.testBit_and, Nat.zero_testBit] at h1 ⊢
  cases h2 : P.testBit x
  · rfl
  · rwa [h x h2] at h1

lemma testBit_full {n A : ℕ} (hA : A < 2 ^ n) (i : ℕ) (h : A.testBit i = true) : (2 ^ n - 1).testBit i = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  by_contra hi
  rw [testBit_high hA (by omega)] at h
  exact absurd h (by simp)

/-! ### The formula -/

/-- **All numbers of a strip from a table.** -/
theorem rankAt_eq_quick {n m Tr T : ℕ} (hn : 0 < n) {R₁ R₂ : List ℕ} {g₁ g₂ : ℕ} (hT : packR (4 * n) (R₁ ++ R₂ ++ [g₁, g₂]) = Tr)
    (hm : (R₁ ++ R₂ ++ [g₁, g₂]).length = m) (hR₁ : ∀ a ∈ R₁, Nat.land (legMask n 0 (2 ^ n - 1)) a = 0)
    (hR₂ : ∀ a ∈ R₂, Nat.land (legMask n (2 ^ n - 1) 0) a = 0)
    (hX : ∀ a ∈ R₁ ++ R₂, Nat.land (2 ^ (2 * n) - 1) a = a ∨ Nat.land (2 ^ (2 * n) - 1) a = 0)
    (hg₁ : Nat.land (2 ^ (2 * n) - 1) g₁ = g₁) (hg₂ : Nat.land (2 ^ (2 * n) - 1) g₂ = 0)
    (htab : checkTable n R₁ R₂ g₁ g₂ T (2 ^ n) = true) (A : ℕ) (hA : A < 2 ^ n) (B : ℕ) (hB : B < 2 ^ n) :
    rankAt n m Tr (ones (4 * n) m) A B = quick T A B := by
  classical
  subst hm
  subst hT
  let e := legBit n 0
  have he : ∀ q < 4 * n, ∃ k, e k = q := legBit_surj 0
  set P := legMask n A 0 with hP
  set Q := legMask n 0 B with hQ
  have hU : legMask n A B = P ||| Q := legMask_split n A B
  have hrank : rankAt n (R₁ ++ R₂ ++ [g₁, g₂]).length (packR (4 * n) (R₁ ++ R₂ ++ [g₁, g₂]))
      (ones (4 * n) (R₁ ++ R₂ ++ [g₁, g₂]).length) A B =
      Module.finrank (ZMod 2) (spanL e ((R₁ ++ R₂ ++ [g₁, g₂]).map (Nat.land (legMask n A B)))) := by
    have h1 := prank_restrict (e := e) (S := 4 * n) (by omega) (legBit_lt 0) he (R₁ ++ R₂ ++ [g₁, g₂]) (legMask n A B) 0
    rw [Nat.mod_eq_of_lt (legMask_lt hA hB), zero_add] at h1
    unfold rankAt
    rw [force_eq, force_eq]
    refine h1.trans ?_
    rw [← map_keep, spanL_eq_range, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hrank]
  have hQ₁ : ∀ a ∈ R₁, Nat.land Q a = 0 := fun a ha =>
    land_zero_of_sub (legMask_mono (fun i h => h) (testBit_full hB)) (hR₁ a ha)
  have hP₂ : ∀ a ∈ R₂, Nat.land P a = 0 := fun a ha =>
    land_zero_of_sub (legMask_mono (testBit_full hA) (fun i h => h)) (hR₂ a ha)
  have hor : ∀ a, Nat.land (legMask n A B) a = Nat.land P a ||| Nat.land Q a := fun a => by
    rw [hU]
    exact Nat.and_or_distrib_right _ _ _
  have e1 : (R₁ ++ R₂ ++ [g₁, g₂]).map (Nat.land (legMask n A B)) =
      R₁.map (Nat.land P) ++ R₂.map (Nat.land Q) ++ [Nat.land (legMask n A B) g₁, Nat.land (legMask n A B) g₂] := by
    rw [List.map_append, List.map_append]
    congr 1
    congr 1
    · refine List.map_congr_left fun a ha => ?_
      rw [hor, hQ₁ a ha, Nat.or_zero]
    · refine List.map_congr_left fun a ha => ?_
      rw [hor, hP₂ a ha, Nat.zero_or]
  have hPU : ∀ g, Nat.land P (Nat.land (legMask n A B) g) = Nat.land P g := fun g => by
    rw [hU]
    change P &&& ((P ||| Q) &&& g) = P &&& g
    rw [← Nat.and_assoc, Nat.and_or_distrib_left, Nat.and_self]
    refine Nat.eq_of_testBit_eq fun x => ?_
    simp only [Nat.testBit_and, Nat.testBit_or]
    generalize P.testBit x = a, Q.testBit x = b, g.testBit x = c
    revert a b c
    decide
  have hQU : ∀ g, Nat.land Q (Nat.land (legMask n A B) g) = Nat.land Q g := fun g => by
    rw [hU]
    change Q &&& ((P ||| Q) &&& g) = Q &&& g
    refine Nat.eq_of_testBit_eq fun x => ?_
    simp only [Nat.testBit_and, Nat.testBit_or]
    generalize P.testBit x = a, Q.testBit x = b, g.testBit x = c
    revert a b c
    decide
  have hsum : ∀ g, vecOf e (Nat.land (legMask n A B) g) = vecOf e (Nat.land P g) + vecOf e (Nat.land Q g) := fun g => by
    rw [← keep_vecOf, ← keep_vecOf, ← keep_vecOf]
    funext k
    change (if (legMask n A B).testBit (legBit n 0 k) then vecOf e g k else 0) =
      (if (legMask n A 0).testBit (legBit n 0 k) then vecOf e g k else 0) + if (legMask n 0 B).testBit (legBit n 0 k) then vecOf e g k else 0
    rw [testBit_legMask hA hB, testBit_legMask hA (Nat.two_pow_pos n), testBit_legMask (Nat.two_pow_pos n) hB, Nat.zero_testBit]
    by_cases h1 : k.1.2 = 0
    · rw [if_pos h1, if_pos h1, if_pos h1, if_neg (by simp : ¬ false = true), add_zero]
    · rw [if_neg h1, if_neg h1, if_neg h1, if_neg (by simp : ¬ false = true), zero_add]
  have hcomm : ∀ M a : ℕ, Nat.land (2 ^ (2 * n) - 1) (Nat.land M a) = Nat.land M (Nat.land (2 ^ (2 * n) - 1) a) := fun M a =>
    Nat.and_left_comm _ _ _
  have main := finrank_blocks e (L₁ := R₁.map (Nat.land P)) (L₂ := R₂.map (Nat.land Q)) (P := P) (Q := Q) (X := 2 ^ (2 * n) - 1)
    (g₁ := Nat.land (legMask n A B) g₁) (g₂ := Nat.land (legMask n A B) g₂)
    (fun a ha => by
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      change P &&& (P &&& a') = P &&& a'
      rw [← Nat.and_assoc, Nat.and_self])
    (fun a ha => by
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      have h1 : Q &&& a' = 0 := hQ₁ a' ha'
      change Q &&& (P &&& a') = 0
      rw [Nat.and_left_comm, h1, Nat.and_zero])
    (fun a ha => by
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      have h1 : P &&& a' = 0 := hP₂ a' ha'
      change P &&& (Q &&& a') = 0
      rw [Nat.and_left_comm, h1, Nat.and_zero])
    (fun a ha => by
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      change Q &&& (Q &&& a') = Q &&& a'
      rw [← Nat.and_assoc, Nat.and_self])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hPU, hQU, hsum]
      · rw [List.mem_singleton.mp hg, hPU, hQU, hsum])
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        rw [hcomm]
        rcases hX a' (List.mem_append_left _ ha') with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h]; exact Nat.and_zero _)
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
        rw [hcomm]
        rcases hX a' (List.mem_append_right _ ha') with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h]; exact Nat.and_zero _))
    (by rw [hcomm, hg₁]) (by rw [hcomm, hg₂]; exact Nat.and_zero _)
  rw [e1, main, hPU, hPU, hQU, hQU]
  obtain ⟨t1, -⟩ := checkTable_sound htab A hA
  obtain ⟨-, t2⟩ := checkTable_sound htab B hB
  obtain ⟨r1, x1, z1⟩ := checkEntry_sound e he t1
  obtain ⟨r2, x2, z2⟩ := checkEntry_sound e he t2
  rw [r1, r2, if_congr (and_congr x1 x2) rfl rfl, if_congr (and_congr z1 z2) rfl rfl]
  unfold quick
  rw [force_eq, force_eq, force_eq]
  change _ = (Nat.land (entry T A) 31 + Nat.land (entry T B) 31) + (bitN (entry T A ||| entry T B) 5 + bitN (entry T A ||| entry T B) 6)
  rw [bitN_eq, bitN_eq, Nat.testBit_or, Nat.testBit_or, add_assoc]
  congr 1
  congr 1
  · cases (entry T A).testBit 5 <;> cases (entry T B).testBit 5 <;> rfl
  · cases (entry T A).testBit 6 <;> cases (entry T B).testBit 6 <;> rfl

end C3.Legs
