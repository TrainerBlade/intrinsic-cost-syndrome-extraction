import C3.New.Locc

/-!
# Stabilizer groups on a rooted tree of parties

Algebra for the protocol with Bell pairs on the edges of a tree.  The combinations of the independent checks form the space
`W = F₂^r`.

* `Rooted`: a rooted tree, given by the parent of every vertex; `below v` is the set of vertices whose path to the root passes `v`.
* `exists_half`, `exists_refine`: an alternating form is `θ + θᵀ`, and a symmetric form has a quadratic refinement with values
  `±1, ±i`.
* `exists_edge_map`: for `χ ≤ b` there is a linear map to `b` bits whose kernel consists of the sums of a combination that acts
  only on one side of the edge and one that acts only on the other side.
* `glue_solutions`: combinations of the parties that agree on all edges come from one combination of the checks.
* `fuse`: the sum over all such families is a Pauli operator times the projector onto a joint eigenspace.
-/

set_option linter.unusedSectionVars false

namespace C3.Tree

open IntrinsicCutCost IntrinsicCost Matrix Finset IntrinsicCost.Upstream.Lemma34

/-! ### Rooted trees -/

/-- A rooted tree on the finite type `P`: the parent of every vertex other than the root is closer to the root. -/
structure Rooted (P : Type) where
  /-- The root. -/
  root : P
  /-- The next vertex on the path to the root. -/
  parent : P → P
  /-- The distance from the root. -/
  depth : P → ℕ
  parent_root : parent root = root
  depth_lt : ∀ v, v ≠ root → depth (parent v) < depth v

namespace Rooted

variable {P : Type} [Fintype P] [DecidableEq P] (t : Rooted P)

lemma depth_le (v : P) : t.depth (t.parent v) ≤ t.depth v := by
  by_cases h : v = t.root
  · rw [h, t.parent_root]
  · exact (t.depth_lt v h).le

lemma depth_iterate (k : ℕ) (v : P) : t.depth (t.parent^[k] v) ≤ t.depth v := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (t.depth_le v)

open Classical in
/-- The vertices whose path to the root passes `v`. -/
noncomputable def below (v : P) : Finset P := univ.filter fun p => ∃ k, t.parent^[k] p = v

lemma mem_below {p v : P} : p ∈ t.below v ↔ ∃ k, t.parent^[k] p = v := by
  classical
  unfold below
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma self_mem (v : P) : v ∈ t.below v := t.mem_below.mpr ⟨0, rfl⟩

lemma below_trans {p u v : P} (h : p ∈ t.below u) (h' : u ∈ t.below v) : p ∈ t.below v := by
  obtain ⟨k, hk⟩ := t.mem_below.mp h
  obtain ⟨l, hl⟩ := t.mem_below.mp h'
  exact t.mem_below.mpr ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

lemma below_subset {u v : P} (h : u ∈ t.below v) : t.below u ⊆ t.below v := fun _ hp => t.below_trans hp h

lemma child_mem {c v : P} (h : t.parent c = v) : c ∈ t.below v := t.mem_below.mpr ⟨1, h⟩

lemma nested {p u v : P} (h : p ∈ t.below u) (h' : p ∈ t.below v) : u ∈ t.below v ∨ v ∈ t.below u := by
  obtain ⟨k, hk⟩ := t.mem_below.mp h
  obtain ⟨l, hl⟩ := t.mem_below.mp h'
  rcases le_total k l with hkl | hkl
  · left
    exact t.mem_below.mpr ⟨l - k, by rw [← hk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkl, hl]⟩
  · right
    exact t.mem_below.mpr ⟨k - l, by rw [← hl, ← Function.iterate_add_apply, Nat.sub_add_cancel hkl, hk]⟩

lemma iterate_root (k : ℕ) : t.parent^[k] t.root = t.root := Function.iterate_fixed t.parent_root k

/-- Every path ends at the root. -/
lemma below_root : t.below t.root = univ := by
  rw [eq_univ_iff_forall]
  intro p
  induction h : t.depth p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : p = t.root
    · rw [hp]
      exact t.self_mem _
    · exact t.below_trans (t.child_mem rfl) (ih _ (h ▸ t.depth_lt p hp) (t.parent p) rfl)

/-- A vertex below `v` other than `v` is below the parent only if its parent is. -/
lemma parent_mem {p v : P} (h : p ∈ t.below v) (hne : p ≠ v) : t.parent p ∈ t.below v := by
  obtain ⟨k, hk⟩ := t.mem_below.mp h
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact t.mem_below.mpr ⟨k, by rw [← Function.iterate_succ_apply, hk]⟩

/-- A child of `v` does not have `v` below it. -/
lemma not_below_child {c v : P} (hc : c ≠ t.root) (h : t.parent c = v) : v ∉ t.below c := by
  intro h1
  obtain ⟨k, hk⟩ := t.mem_below.mp h1
  have h2 := t.depth_iterate k v
  rw [hk, ← h] at h2
  exact absurd (t.depth_lt c hc) (by omega)

/-- A vertex below `v` is `v` or lies below exactly one child of `v`. -/
lemma exists_child {p v : P} (h : p ∈ t.below v) (hne : p ≠ v) : ∃ c, c ≠ t.root ∧ t.parent c = v ∧ p ∈ t.below c := by
  classical
  have h1 : ∃ k, t.parent^[k] p = v := t.mem_below.mp h
  have h2 := Nat.find_spec h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h1) (fun h3 => hne (by rw [h3] at h2; exact h2))
  rw [hk, Function.iterate_succ_apply'] at h2
  refine ⟨t.parent^[k] p, fun h3 => ?_, h2, t.mem_below.mpr ⟨k, rfl⟩⟩
  have h4 : t.parent^[k] p = v := by rw [← h2, h3, t.parent_root]
  exact Nat.find_min h1 (by omega) h4

lemma child_unique {p v c c' : P} (hc : c ≠ t.root) (hc' : c' ≠ t.root) (h : t.parent c = v) (h' : t.parent c' = v)
    (hp : p ∈ t.below c) (hp' : p ∈ t.below c') : c = c' := by
  by_contra hne
  rcases t.nested hp hp' with h1 | h1
  · have h2 := t.parent_mem h1 hne
    rw [h] at h2
    exact t.not_below_child hc' h' h2
  · have h2 := t.parent_mem h1 (Ne.symm hne)
    rw [h'] at h2
    exact t.not_below_child hc h h2

/-- **A sum over the vertices below `v`** is the term of `v` plus the sums over the subtrees of its children. -/
lemma sum_below {M : Type} [AddCommMonoid M] (F : P → M) (v : P) :
    ∑ p ∈ t.below v, F p = F v + ∑ c ∈ univ.filter (fun c => c ≠ t.root ∧ t.parent c = v), ∑ p ∈ t.below c, F p := by
  classical
  rw [← sum_biUnion]
  · rw [← sum_insert]
    · refine sum_congr ?_ fun _ _ => rfl
      ext p
      rw [mem_insert, mem_biUnion]
      constructor
      · intro h
        by_cases hp : p = v
        · exact Or.inl hp
        · obtain ⟨c, h1, h2, h3⟩ := t.exists_child h hp
          exact Or.inr ⟨c, mem_filter.mpr ⟨mem_univ _, h1, h2⟩, h3⟩
      · rintro (rfl | ⟨c, hc, h⟩)
        · exact t.self_mem _
        · exact t.below_trans h (t.child_mem (mem_filter.mp hc).2.2)
    · rw [mem_biUnion]
      rintro ⟨c, hc, h⟩
      exact t.not_below_child (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2 h
  · intro c hc c' hc' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    have h1 := (mem_filter.mp (mem_coe.mp hc)).2
    have h2 := (mem_filter.mp (mem_coe.mp hc')).2
    exact hne (t.child_unique h1.1 h2.1 h1.2 h2.2 hp hp')

open Classical in
/-- The vertices on the path from `p` to the root. -/
noncomputable def path (p : P) : Finset P := univ.filter fun v => p ∈ t.below v

lemma mem_path {p v : P} : v ∈ t.path p ↔ p ∈ t.below v := by
  classical
  unfold path
  rw [mem_filter, and_iff_right (mem_univ _)]

/-- **Telescoping along the path to the root**, in characteristic two. -/
lemma path_sum {M : Type} [AddCommGroup M] (h2 : ∀ x : M, x + x = 0) (u : P → M) (p : P) :
    u p = u t.root + ∑ v ∈ t.path p, (u v + u (t.parent v)) := by
  classical
  induction h : t.depth p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : p = t.root
    · subst hp
      have h1 : t.path t.root = {t.root} := by
        ext v
        rw [t.mem_path, mem_singleton, t.mem_below]
        constructor
        · rintro ⟨k, hk⟩
          rw [← hk, t.iterate_root]
        · rintro rfl
          exact ⟨0, rfl⟩
      rw [h1, sum_singleton, t.parent_root, h2, add_zero]
    · have h1 : t.path p = insert p (t.path (t.parent p)) := by
        ext v
        rw [mem_insert, t.mem_path, t.mem_path]
        constructor
        · intro h3
          by_cases h4 : p = v
          · exact Or.inl h4.symm
          · exact Or.inr (t.parent_mem h3 h4)
        · rintro (rfl | h3)
          · exact t.self_mem _
          · exact t.below_trans (t.child_mem rfl) h3
      have h3 : p ∉ t.path (t.parent p) := fun h4 => t.not_below_child hp rfl (t.mem_path.mp h4)
      have h4 := ih _ (h ▸ t.depth_lt p hp) (t.parent p) rfl
      rw [h1, sum_insert h3, add_left_comm, ← h4, add_assoc, h2, add_zero]

end Rooted

/-! ### Forms over the field with two elements -/

section Forms

variable {r : ℕ}

/-- The combinations of `r` checks. -/
abbrev Comb (r : ℕ) := Fin r → ZMod 2

lemma add_self_comb (x : Comb r) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

lemma bit_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Additive functions are given by their values on the unit vectors. -/
lemma add_expand (f : Comb r → ZMod 2) (hf : ∀ x y, f (x + y) = f x + f y) (x : Comb r) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  let F : Comb r →+ ZMod 2 := AddMonoidHom.mk' f hf
  have h1 : F x = ∑ i, F (Pi.single i (x i)) := by
    rw [← map_sum]
    congr 1
    exact (Finset.univ_sum_single x).symm
  refine h1.trans (sum_congr rfl fun i _ => ?_)
  rcases l33_zmod2_cases (x i) with h | h
  · rw [h, Pi.single_zero, map_zero, zero_mul]
  · rw [h, one_mul]
    rfl

/-- A function of two combinations that is additive in both. -/
def BiAdd (B : Comb r → Comb r → ZMod 2) : Prop :=
  (∀ x y z, B (x + y) z = B x z + B y z) ∧ ∀ x y z, B x (y + z) = B x y + B x z

lemma BiAdd.expand {B : Comb r → Comb r → ZMod 2} (h : BiAdd B) (x y : Comb r) :
    B x y = ∑ i, ∑ j, x i * (y j * B (Pi.single i 1) (Pi.single j 1)) := by
  rw [add_expand (fun x => B x y) (fun a b => h.1 a b y) x]
  refine sum_congr rfl fun i _ => ?_
  rw [add_expand (fun y => B (Pi.single i 1) y) (h.2 _) y, mul_sum]

/-- **An alternating form is `θ + θᵀ`.** -/
theorem exists_half (B : Comb r → Comb r → ZMod 2) (h : BiAdd B) (h0 : ∀ x, B x x = 0) :
    ∃ θ : Comb r → Comb r → ZMod 2, BiAdd θ ∧ ∀ x y, θ x y + θ y x = B x y := by
  let b : Fin r → Fin r → ZMod 2 := fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hs : ∀ i j, b i j = b j i := by
    intro i j
    have h1 := h0 (Pi.single i 1 + Pi.single j 1)
    rw [h.1, h.2, h.2, h0, h0, zero_add, add_zero] at h1
    exact CharTwo.add_eq_zero.mp h1
  refine ⟨fun x y => ∑ i, ∑ j, if i < j then x i * (y j * b i j) else 0, ⟨fun x y z => ?_, fun x y z => ?_⟩, fun x y => ?_⟩
  · simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.add_apply]
      ring
    · rw [add_zero]
  · simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [Pi.add_apply]
      ring
    · rw [add_zero]
  · rw [h.expand x y]
    have h1 : (∑ i, ∑ j, if i < j then y i * (x j * b i j) else 0) = ∑ i, ∑ j, if j < i then x i * (y j * b i j) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [hs j i]
        ring
      · rfl
    beta_reduce
    rw [h1]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change _ = x i * (y j * b i j)
    rcases lt_trichotomy i j with h2 | h2 | h2
    · rw [if_pos h2, if_neg (asymm h2), add_zero]
    · subst h2
      have h3 : b i i = 0 := h0 _
      rw [if_neg (lt_irrefl _), h3, mul_zero, mul_zero, add_zero]
    · rw [if_neg (asymm h2), if_pos h2, zero_add]

/-- The fourth root of unity for a bit. -/
noncomputable def im (a : ZMod 2) : ℂ := if a = 1 then Complex.I else 1

lemma im_add (a b : ZMod 2) : im (a + b) = im a * im b * l33_sg (a * b) := by
  rcases l33_zmod2_cases a with rfl | rfl <;> rcases l33_zmod2_cases b with rfl | rfl <;>
    simp [im, l33_sg, l33_h11, Complex.I_mul_I]

lemma im_unit (a : ZMod 2) : star (im a) * im a = 1 := by
  rcases l33_zmod2_cases a with rfl | rfl <;> simp [im, Complex.I_mul_I]

lemma sg_zero : l33_sg 0 = 1 := by simp [l33_sg]

lemma sg_ne_zero' (a : ZMod 2) : l33_sg a ≠ 0 := by
  unfold l33_sg
  split_ifs <;> norm_num

lemma sg_unit (a : ZMod 2) : star (l33_sg a) * l33_sg a = 1 := by
  rcases l33_zmod2_cases a with rfl | rfl <;> simp [l33_sg]

/-- **A symmetric form has a quadratic refinement** with values in the fourth roots of unity. -/
theorem exists_refine (γ : Comb r → Comb r → ZMod 2) (h : BiAdd γ) (hs : ∀ x y, γ x y = γ y x) :
    ∃ c : Comb r → ℂ, (∀ x y, c (x + y) = c x * c y * l33_sg (γ x y)) ∧ ∀ x, star (c x) * c x = 1 := by
  have h1 : ∀ x y, γ (x + y) (x + y) = γ x x + γ y y := by
    intro x y
    rw [h.1, h.2, h.2, hs y x]
    linear_combination bit_add_self (γ x y)
  obtain ⟨θ, h2, h3⟩ := exists_half (fun x y => γ x y + γ x x * γ y y)
    ⟨fun x y z => by beta_reduce; rw [h.1, h1]; ring, fun x y z => by beta_reduce; rw [h.2, h1]; ring⟩ fun x => by
      rcases l33_zmod2_cases (γ x x) with h4 | h4 <;> rw [h4]
      · rw [mul_zero, add_zero]
      · rw [mul_one, l33_h11]
  refine ⟨fun x => im (γ x x) * l33_sg (θ x x), fun x y => ?_, fun x => ?_⟩
  · beta_reduce
    have h4 : θ (x + y) (x + y) = θ x x + θ y y + (γ x y + γ x x * γ y y) := by
      rw [h2.1, h2.2, h2.2, ← h3 x y]
      ring
    rw [h1, im_add, h4, l33_sg_add, l33_sg_add, l33_sg_add]
    linear_combination (im (γ x x) * im (γ y y) * l33_sg (θ x x) * l33_sg (θ y y) * l33_sg (γ x y)) * l33_sg_mul_self (γ x x * γ y y)
  · beta_reduce
    rw [star_mul']
    linear_combination (star (l33_sg (θ x x)) * l33_sg (θ x x)) * im_unit (γ x x) + sg_unit (θ x x)

/-- **A multiplicative function of the combinations is a sign character.** -/
theorem exists_character (f : Comb r → ℂ) (h0 : f 0 = 1) (h : ∀ x y, f (x + y) = f x * f y) :
    ∃ s : Comb r, ∀ x, f x = Cut38.char s x := by
  have h1 : ∀ x, f x = 1 ∨ f x = -1 := by
    intro x
    have h2 := h x x
    rw [add_self_comb, h0] at h2
    exact mul_self_eq_one_iff.mp h2.symm
  let g : Comb r → ZMod 2 := fun x => if f x = 1 then 0 else 1
  have h2 : ∀ x, f x = l33_sg (g x) := by
    intro x
    rcases h1 x with h3 | h3
    · simp [g, h3, l33_sg]
    · have h4 : ¬ ((-1 : ℂ) = 1) := by norm_num
      simp [g, h3, l33_sg, h4]
  have h3 : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    have h4 := h x y
    have h5 : ¬ ((-1 : ℂ) = 1) := by norm_num
    rcases h1 x with hx | hx <;> rcases h1 y with hy | hy <;> rw [hx, hy] at h4 <;> simp [g, hx, hy, h4, h5, l33_h11]
  refine ⟨fun i => g (Pi.single i 1), fun x => ?_⟩
  rw [h2]
  unfold Cut38.char
  congr 1
  rw [add_expand g h3 x]
  unfold dotProduct
  exact sum_congr rfl fun i _ => mul_comm _ _

end Forms

/-! ### Checks on the two sides of an edge -/

section Checks

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

lemma g_zero (C : PauliList D) : l33_g C 0 = 0 := by
  unfold l33_g
  exact sum_eq_zero fun j _ => zero_smul _ _

lemma mem_loc {C : PauliList D} {U : Finset D} {x : Comb C.r} :
    x ∈ Cut38.loc C U ↔ ∀ d ∉ U, l33_g C x (d, 0) = 0 ∧ l33_g C x (d, 1) = 0 := by
  change x ∈ l33_EV C U ↔ _
  unfold l33_EV
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma symp_g (C : PauliList D) (hC : C.Commuting) (x y : Comb C.r) : symp (l33_g C x) (l33_g C y) = 0 := by
  have h1 : ∀ (x : Comb C.r) (v : BinVec D), (∀ j, symp (C.bin j) v = 0) → symp (l33_g C x) v = 0 := by
    intro x v hv
    unfold l33_g
    refine sum_induction (fun j => x j • C.bin j) (fun a => symp a v = 0) (fun a b ha hb => ?_) ?_ fun j _ => ?_
    · rw [l33_symp_add_left, ha, hb, add_zero]
    · simpa using l33_symp_smul_left 0 (0 : BinVec D) v
    · rw [l33_symp_smul_left, hv, smul_zero]
  refine h1 x _ fun j => ?_
  rw [l33_symp_comm]
  exact h1 y _ fun i => hC i j

/-- **The map of an edge.**  If `χ ≤ b`, then `b` bits determine a combination of the checks up to combinations that act only on
one side and combinations that act only on the other side.  `π` chooses a representative. -/
theorem exists_edge_map (C : PauliList D) (hI : C.Indep) (U : Finset D) {b : ℕ} (hb : chi C.space (U : Set D) ≤ b) :
    ∃ (q : Comb C.r →ₗ[ZMod 2] (Fin b → ZMod 2)) (π : Comb C.r →ₗ[ZMod 2] Comb C.r),
      (∀ x, q x = 0 ↔ ∃ a ∈ Cut38.loc C U, ∃ a' ∈ Cut38.loc C Uᶜ, x = a + a') ∧
      (∀ x, q x = 0 → π x = 0) ∧ ∀ x, q (x + π x) = 0 := by
  classical
  obtain ⟨J, hJ, e, he⟩ := Cut38.split_space C hI U
  have h1 : Module.finrank (ZMod 2) J = chi C.space (U : Set D) := by
    have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := J)
    have h3 : Nat.card J = 2 ^ chi C.space (U : Set D) := by
      rw [← hJ]
      exact @Nat.card_eq_fintype_card _ _
    rw [h3, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h2
    exact (Nat.pow_right_injective le_rfl h2).symm
  have h2 : Module.finrank (ZMod 2) J ≤ b := h1.trans_le hb
  let ι : J →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    (Function.ExtendByZero.linearMap (ZMod 2) (Fin.castLE h2)).comp (Module.finBasis (ZMod 2) J).equivFun.toLinearMap
  have hι : ∀ j, ι j = 0 → j = 0 := by
    intro j hj
    have h3 : (Module.finBasis (ZMod 2) J).equivFun j = 0 := by
      funext i
      have h4 := congrFun hj (Fin.castLE h2 i)
      change Function.extend (Fin.castLE h2) _ 0 (Fin.castLE h2 i) = _ at h4
      rwa [(Fin.castLE_injective h2).extend_apply] at h4
    exact (LinearEquiv.map_eq_zero_iff _).mp h3
  let f : Comb C.r →ₗ[ZMod 2] J := (LinearMap.fst (ZMod 2) J (Cut38.loc C U × Cut38.loc C Uᶜ)).comp e.symm.toLinearMap
  have hf : ∀ x, f x = 0 ↔ ∃ a ∈ Cut38.loc C U, ∃ a' ∈ Cut38.loc C Uᶜ, x = a + a' := by
    intro x
    constructor
    · intro h
      refine ⟨(e.symm x).2.1, (e.symm x).2.1.2, (e.symm x).2.2, (e.symm x).2.2.2, ?_⟩
      have h3 := he (e.symm x).1 (e.symm x).2.1 (e.symm x).2.2
      have h4 : (e.symm x).1 = 0 := h
      rw [h4] at h3
      have h5 : e (0, (e.symm x).2.1, (e.symm x).2.2) = x := by
        rw [← h4]
        exact e.apply_symm_apply x
      rw [h5, Submodule.coe_zero, zero_add] at h3
      exact h3
    · rintro ⟨a, ha, a', ha', rfl⟩
      have h3 : e.symm (a + a') = (0, ⟨a, ha⟩, ⟨a', ha'⟩) := by
        rw [LinearEquiv.symm_apply_eq, he, Submodule.coe_zero, zero_add]
      change (e.symm (a + a')).1 = 0
      rw [h3]
  have hq : ∀ x, (ι.comp f) x = 0 ↔ f x = 0 := fun x => ⟨fun h => hι _ h, fun h => by
    rw [LinearMap.comp_apply, h, map_zero]⟩
  refine ⟨ι.comp f, J.subtype.comp f, fun x => (hq x).trans (hf x), fun x hx => ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply, (hq x).mp hx, map_zero]
  · rw [hq, map_add]
    have h3 : f (J.subtype.comp f x) = f x := by
      have h4 : e.symm (f x : Comb C.r) = (f x, 0, 0) := by
        rw [LinearEquiv.symm_apply_eq, he, Submodule.coe_zero, Submodule.coe_zero, add_zero, add_zero]
      change (e.symm (f x : Comb C.r)).1 = f x
      rw [h4]
    rw [h3]
    exact Subtype.ext (add_self_comb _)

variable (C : PauliList D) (own : D → P) (t : Rooted P) {b : P → ℕ} (q : (v : P) → Comb C.r →ₗ[ZMod 2] (Fin (b v) → ZMod 2))

/-- The kernel of every edge map consists of the combinations that split at the edge. -/
def EdgeMaps : Prop := ∀ v x, q v x = 0 ↔ ∃ a ∈ Cut38.loc C (Locc.dataOf own (t.below v)),
  ∃ a' ∈ Cut38.loc C (Locc.dataOf own (t.below v))ᶜ, x = a + a'

/-- The combinations that the party `p` cannot see: they act trivially on its data qubits and vanish on its edges. -/
def nul (p : P) : Submodule (ZMod 2) (Comb C.r) where
  carrier := {x | (∀ d, own d = p → l33_g C x (d, 0) = 0 ∧ l33_g C x (d, 1) = 0) ∧ ∀ v, (p = v ∨ p = t.parent v) → q v x = 0}
  zero_mem' := ⟨fun d _ => by rw [g_zero]; exact ⟨rfl, rfl⟩, fun v _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun d hd => ?_, fun v hv => by rw [map_add, h2 v hv, h4 v hv, add_zero]⟩
    rw [l33_g_add, Pi.add_apply, Pi.add_apply, (h1 d hd).1, (h1 d hd).2, (h3 d hd).1, (h3 d hd).2]
    exact ⟨add_zero _, add_zero _⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    rcases l33_zmod2_cases c with rfl | rfl
    · rw [zero_smul]
      exact ⟨fun d _ => by rw [g_zero]; exact ⟨rfl, rfl⟩, fun v _ => map_zero _⟩
    · rw [one_smul]
      exact ⟨h1, h2⟩

lemma mem_nul {p : P} {x : Comb C.r} : x ∈ nul C own t q p ↔
    (∀ d, own d = p → l33_g C x (d, 0) = 0 ∧ l33_g C x (d, 1) = 0) ∧ ∀ v, (p = v ∨ p = t.parent v) → q v x = 0 := Iff.rfl

lemma loc_mono {U V : Finset D} (h : U ⊆ V) : Cut38.loc C U ≤ Cut38.loc C V :=
  fun _ hx => mem_loc.mpr fun d hd => mem_loc.mp hx d fun h' => hd (h h')

lemma dataOf_mono {S S' : Finset P} (h : S ⊆ S') : Locc.dataOf own S ⊆ Locc.dataOf own S' :=
  fun _ hd => Locc.mem_dataOf.mpr (h (Locc.mem_dataOf.mp hd))

variable {C own t q}

/-- **Gluing.**  Combinations `u p` of the parties that agree at every edge are equal, up to combinations that the parties cannot see,
to one combination of the checks. -/
theorem glue_solutions (hq : EdgeMaps C own t q) (u : P → Comb C.r) (hu : ∀ v, q v (u v + u (t.parent v)) = 0) :
    ∃ w, ∀ p, w + u p ∈ nul C own t q p := by
  classical
  have h1 := fun v => (hq v _).mp (hu v)
  choose B hB A hA hAB using h1
  refine ⟨u t.root + ∑ v, B v, fun p => ?_⟩
  have h2 : u t.root + ∑ v, B v + u p = ∑ v ∈ univ.filter (fun v => v ∉ t.path p), B v + ∑ v ∈ t.path p, A v := by
    have h3 := t.path_sum (fun x : Comb C.r => add_self_comb x) u p
    have h4 : ∑ v, B v = ∑ v ∈ t.path p, B v + ∑ v ∈ univ.filter (fun v => v ∉ t.path p), B v := by
      rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ t.path p)]
      congr 1
      exact sum_congr (by ext v; simp) fun _ _ => rfl
    have h5 : ∑ v ∈ t.path p, (u v + u (t.parent v)) = ∑ v ∈ t.path p, B v + ∑ v ∈ t.path p, A v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun v _ => hAB v
    rw [h3, h4, h5]
    have e1 := add_self_comb (u t.root)
    have e2 := add_self_comb (∑ v ∈ t.path p, B v)
    generalize u t.root = a at *
    generalize ∑ v ∈ t.path p, B v = b' at *
    generalize ∑ v ∈ univ.filter (fun v => v ∉ t.path p), B v = c at *
    generalize ∑ v ∈ t.path p, A v = d at *
    calc a + (b' + c) + (a + (b' + d)) = (a + a) + (b' + b') + (c + d) := by abel
      _ = c + d := by rw [e1, e2, zero_add, zero_add]
  rw [h2]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun v hv => ?_) (Submodule.sum_mem _ fun v hv => ?_)
  · have h3 : p ∉ t.below v := fun h => (mem_filter.mp hv).2 (t.mem_path.mpr h)
    refine (mem_nul C own t q).mpr ⟨fun d hd => mem_loc.mp (hB v) d fun h => h3 (hd ▸ Locc.mem_dataOf.mp h), fun v' hv' => ?_⟩
    rw [hq]
    by_cases h4 : v ∈ t.below v'
    · exact ⟨B v, loc_mono C (dataOf_mono own (t.below_subset h4)) (hB v), 0, Submodule.zero_mem _, (add_zero _).symm⟩
    · refine ⟨0, Submodule.zero_mem _, B v, loc_mono C (fun d hd => ?_) (hB v), (zero_add _).symm⟩
      rw [mem_compl, Locc.mem_dataOf]
      intro h5
      rcases t.nested (Locc.mem_dataOf.mp hd) h5 with h6 | h6
      · exact h4 h6
      · by_cases h7 : v' = v
        · exact h4 (h7 ▸ t.self_mem _)
        · rcases hv' with rfl | rfl
          · exact h3 h6
          · exact h3 (t.parent_mem h6 h7)
  · have h3 : p ∈ t.below v := t.mem_path.mp hv
    refine (mem_nul C own t q).mpr ⟨fun d hd => mem_loc.mp (hA v) d fun h => ?_, fun v' hv' => ?_⟩
    · rw [mem_compl, Locc.mem_dataOf, hd] at h
      exact h h3
    · rw [hq]
      refine ⟨0, Submodule.zero_mem _, A v, loc_mono C (fun d hd => ?_) (hA v), (zero_add _).symm⟩
      rw [mem_compl, Locc.mem_dataOf] at hd ⊢
      intro h5
      refine hd (t.below_trans h5 ?_)
      rcases hv' with rfl | rfl
      · exact h3
      · exact t.below_trans (t.child_mem rfl) h3

/-! ### Phases of the local measurements -/

variable (own) in
/-- The part of the exponent of the sign in `XZ x * XZ y` that belongs to one party. -/
def svP (p : P) (x y : BinVec D) : ZMod 2 := ∑ d ∈ univ.filter (fun d => own d = p), x (d, 1) * y (d, 0)

lemma sum_svP (x y : BinVec D) : ∑ p, svP own p x y = l33_sv x y := sum_fiberwise _ _ _

lemma svP_add_left (p : P) (x y z : BinVec D) : svP own p (x + y) z = svP own p x z + svP own p y z := by
  unfold svP
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Pi.add_apply]
  ring

lemma svP_add_right (p : P) (x y z : BinVec D) : svP own p x (y + z) = svP own p x y + svP own p x z := by
  unfold svP
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [Pi.add_apply]
  ring

lemma svP_zero {p : P} {x : BinVec D} (h : ∀ d, own d = p → x (d, 0) = 0 ∧ x (d, 1) = 0) (y : BinVec D) :
    svP own p x y = 0 ∧ svP own p y x = 0 := by
  unfold svP
  refine ⟨sum_eq_zero fun d hd => ?_, sum_eq_zero fun d hd => ?_⟩
  · rw [(h d (mem_filter.mp hd).2).2, zero_mul]
  · rw [(h d (mem_filter.mp hd).2).1, mul_zero]

variable (C own t) in
/-- The commutator of the parts of two combinations on the parties below `v`. -/
noncomputable def Om (v : P) (x y : Comb C.r) : ZMod 2 :=
  ∑ p ∈ t.below v, (svP own p (l33_g C x) (l33_g C y) + svP own p (l33_g C y) (l33_g C x))

lemma Om_biadd (v : P) : BiAdd (Om C own t v) := by
  constructor
  · intro x y z
    unfold Om
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [l33_g_add, svP_add_left, svP_add_right]
    ring
  · intro x y z
    unfold Om
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [l33_g_add, svP_add_left, svP_add_right]
    ring

lemma Om_self (v : P) (x : Comb C.r) : Om C own t v x x = 0 := sum_eq_zero fun _ _ => bit_add_self _

lemma Om_symm (v : P) (x y : Comb C.r) : Om C own t v x y = Om C own t v y x := sum_congr rfl fun _ _ => add_comm _ _

lemma sum_om (hC : C.Commuting) (x y : Comb C.r) :
    ∑ p, (svP own p (l33_g C x) (l33_g C y) + svP own p (l33_g C y) (l33_g C x)) = 0 := by
  rw [sum_add_distrib, sum_svP, sum_svP, l33_sv_add_symm, symp_g C hC]

lemma Om_root (hC : C.Commuting) (x y : Comb C.r) : Om C own t t.root x y = 0 := by
  unfold Om
  rw [t.below_root]
  exact sum_om hC x y

/-- The commutator across an edge depends only on the values of the edge map. -/
lemma Om_ker (hC : C.Commuting) (hq : EdgeMaps C own t q) (v : P) (x y : Comb C.r) (hx : q v x = 0) : Om C own t v x y = 0 := by
  obtain ⟨a, ha, a', ha', rfl⟩ := (hq v x).mp hx
  rw [(Om_biadd v).1]
  have h1 : Om C own t v a y = 0 := by
    have h2 := sum_om (own := own) hC a y
    rw [← sum_subset (subset_univ (t.below v)) fun p _ hp => ?_] at h2
    · exact h2
    · have h3 := svP_zero (own := own) (p := p) (x := l33_g C a) (fun d hd => mem_loc.mp ha d fun h =>
        hp (hd ▸ Locc.mem_dataOf.mp h)) (l33_g C y)
      rw [h3.1, h3.2, add_zero]
  have h2 : Om C own t v a' y = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have h3 := svP_zero (own := own) (p := p) (x := l33_g C a') (fun d hd => mem_loc.mp ha' d fun h => by
      rw [mem_compl, Locc.mem_dataOf, hd] at h
      exact h hp) (l33_g C y)
    rw [h3.1, h3.2, add_zero]
  rw [h1, h2, add_zero]

/-- Phases for the local measurements: `c p` refines the form `γ p`, the forms add up to the form of the checks, and no phase depends
on what the party cannot see. -/
structure Phases (C : PauliList D) (own : D → P) (t : Rooted P) (q : (v : P) → Comb C.r →ₗ[ZMod 2] (Fin (b v) → ZMod 2)) where
  /-- The phases. -/
  c : P → Comb C.r → ℂ
  /-- The forms. -/
  γ : P → Comb C.r → Comb C.r → ZMod 2
  mul : ∀ p x y, c p (x + y) = c p x * c p y * l33_sg (γ p x y)
  unit : ∀ p x, star (c p x) * c p x = 1
  biadd : ∀ p, BiAdd (γ p)
  sum : ∀ x y, ∑ p, γ p x y = l33_sv (l33_g C x) (l33_g C y)
  null : ∀ p, ∀ n ∈ nul C own t q p, ∀ y, γ p y n = 0

/-- **Phases exist.** -/
theorem exists_phases (hC : C.Commuting) (hq : EdgeMaps C own t q) (π : (v : P) → Comb C.r →ₗ[ZMod 2] Comb C.r)
    (h0 : ∀ v x, q v x = 0 → π v x = 0) (h1 : ∀ v x, q v (x + π v x) = 0) : Nonempty (Phases C own t q) := by
  classical
  have h2 := fun v => exists_half (Om C own t v) (Om_biadd v) (Om_self v)
  choose θ' hθ1 hθ2 using h2
  let θ : P → Comb C.r → Comb C.r → ZMod 2 := fun v x y => θ' v (π v x) (π v y)
  have hθ : ∀ v, BiAdd (θ v) := fun v => ⟨fun x y z => by
    change θ' v (π v (x + y)) (π v z) = _
    rw [map_add, (hθ1 v).1], fun x y z => by
    change θ' v (π v x) (π v (y + z)) = _
    rw [map_add, (hθ1 v).2]⟩
  have h3 : ∀ v x y, Om C own t v (π v x) y = Om C own t v x y := by
    intro v x y
    have h4 := Om_ker (own := own) (t := t) hC hq v _ y (h1 v x)
    rw [(Om_biadd v).1] at h4
    exact (CharTwo.add_eq_zero.mp h4).symm
  have h4 : ∀ v x y, θ v x y + θ v y x = Om C own t v x y := by
    intro v x y
    change θ' v (π v x) (π v y) + θ' v (π v y) (π v x) = _
    rw [hθ2, h3, Om_symm, h3, Om_symm]
  have h5 : ∀ v x y, q v x = 0 → θ v y x = 0 := by
    intro v x y hx
    change θ' v (π v y) (π v x) = 0
    rw [h0 v x hx]
    have h6 := (hθ1 v).2 (π v y) 0 0
    rw [add_zero] at h6
    exact (add_eq_left.mp h6.symm)
  let γ : P → Comb C.r → Comb C.r → ZMod 2 := fun p x y => svP own p (l33_g C x) (l33_g C y) +
    ((∑ v, if p = v then θ v x y else 0) + ∑ v, if p = t.parent v then θ v x y else 0)
  have hγ : ∀ p, BiAdd (γ p) := by
    refine fun p => ⟨fun x y z => ?_, fun x y z => ?_⟩
    · have e1 : ∀ s : P → Prop, ∀ [DecidablePred s], (∑ v, if s v then θ v (x + y) z else 0) =
          (∑ v, if s v then θ v x z else 0) + ∑ v, if s v then θ v y z else 0 := by
        intro s _
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        split_ifs
        · exact (hθ v).1 x y z
        · rw [add_zero]
      change svP own p (l33_g C (x + y)) (l33_g C z) + _ = _
      rw [e1, e1, l33_g_add, svP_add_left]
      change _ = svP own p (l33_g C x) (l33_g C z) + _ + (svP own p (l33_g C y) (l33_g C z) + _)
      ring
    · have e1 : ∀ s : P → Prop, ∀ [DecidablePred s], (∑ v, if s v then θ v x (y + z) else 0) =
          (∑ v, if s v then θ v x y else 0) + ∑ v, if s v then θ v x z else 0 := by
        intro s _
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        split_ifs
        · exact (hθ v).2 x y z
        · rw [add_zero]
      change svP own p (l33_g C x) (l33_g C (y + z)) + _ = _
      rw [e1, e1, l33_g_add, svP_add_right]
      change _ = svP own p (l33_g C x) (l33_g C y) + _ + (svP own p (l33_g C x) (l33_g C z) + _)
      ring
  have hs : ∀ p x y, γ p x y = γ p y x := by
    intro p x y
    rw [← CharTwo.add_eq_zero]
    have e1 : ∀ s : P → Prop, ∀ [DecidablePred s], (∑ v, if s v then θ v x y else 0) + (∑ v, if s v then θ v y x else 0) =
        ∑ v, if s v then Om C own t v x y else 0 := by
      intro s _
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      split_ifs
      · exact h4 v x y
      · rw [add_zero]
    have e2 : (∑ v, if p = v then Om C own t v x y else 0) = Om C own t p x y := by
      rw [sum_ite_eq, if_pos (mem_univ p)]
    have e3 : (∑ v, if p = t.parent v then Om C own t v x y else 0) =
        ∑ v ∈ univ.filter (fun v => v ≠ t.root ∧ t.parent v = p), Om C own t v x y := by
      rw [← sum_filter]
      symm
      refine sum_subset (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2.symm⟩) fun v hv hv' => ?_
      have h6 : v = t.root := by
        by_contra h7
        exact hv' (mem_filter.mpr ⟨mem_univ _, h7, (mem_filter.mp hv).2.symm⟩)
      rw [h6]
      exact Om_root hC x y
    have e4 : Om C own t p x y = (svP own p (l33_g C x) (l33_g C y) + svP own p (l33_g C y) (l33_g C x)) +
        ∑ v ∈ univ.filter (fun v => v ≠ t.root ∧ t.parent v = p), Om C own t v x y := t.sum_below _ p
    change svP own p (l33_g C x) (l33_g C y) + (_ + _) + (svP own p (l33_g C y) (l33_g C x) + (_ + _)) = 0
    have e5 := e1 (fun v => p = v)
    have e6 := e1 (fun v => p = t.parent v)
    rw [e2] at e5
    rw [e3] at e6
    have e7 := bit_add_self (Om C own t p x y)
    nth_rewrite 2 [e4] at e7
    linear_combination e5 + e6 + e7
  have hsum : ∀ x y, ∑ p, γ p x y = l33_sv (l33_g C x) (l33_g C y) := by
    intro x y
    change ∑ p, (svP own p (l33_g C x) (l33_g C y) + (_ + _)) = _
    rw [sum_add_distrib, sum_svP, sum_add_distrib, sum_comm, sum_comm (f := fun p v => if p = t.parent v then θ v x y else 0)]
    simp only [sum_ite_eq', mem_univ, if_true]
    rw [bit_add_self, add_zero]
  have hnull : ∀ p, ∀ n ∈ nul C own t q p, ∀ y, γ p y n = 0 := by
    intro p n hn y
    obtain ⟨h6, h7⟩ := (mem_nul C own t q).mp hn
    change svP own p (l33_g C y) (l33_g C n) + (_ + _) = 0
    rw [(svP_zero h6 _).2, sum_eq_zero fun v _ => ?_, sum_eq_zero fun v _ => ?_, add_zero, add_zero]
    · split_ifs with h8
      · exact h5 v n y (h7 v (Or.inr h8))
      · rfl
    · split_ifs with h8
      · exact h5 v n y (h7 v (Or.inl h8))
      · rfl
  have h6 := fun p => exists_refine (γ p) (hγ p) (hs p)
  choose c hc1 hc2 using h6
  exact ⟨⟨c, γ, hc1, hc2, hγ, hsum, hnull⟩⟩

/-! ### The sum over the agreeing choices -/

variable (C own) in
/-- The Pauli operator whose part at every party comes from the combination that the party chose. -/
def glueV (w : P → Comb C.r) : BinVec D := fun x => l33_g C (w (own x.1)) x

open Classical in
variable (q t) in
/-- The families of combinations that differ at every edge like the family `z`. -/
noncomputable def Sol (z : P → Comb C.r) : Finset (P → Comb C.r) :=
  univ.filter fun w => ∀ v, q v (w v + z v) = q v (w (t.parent v) + z (t.parent v))

lemma mem_Sol {z w : P → Comb C.r} : w ∈ Sol t q z ↔ ∀ v, q v (w v + z v) = q v (w (t.parent v) + z (t.parent v)) := by
  classical
  unfold Sol
  rw [mem_filter, and_iff_right (mem_univ _)]

lemma nul_all (hI : C.Indep) {x : Comb C.r} (h : ∀ p, x ∈ nul C own t q p) : x = 0 := by
  refine l33_g_inj C hI (funext fun ⟨d, i⟩ => ?_)
  have h1 := ((mem_nul C own t q).mp (h (own d))).1 d rfl
  fin_cases i
  · exact h1.1
  · exact h1.2

open Classical in
/-- **All agreeing families** are `z + u` with one combination `u` for all parties, up to what the parties cannot see. -/
theorem sum_Sol (hI : C.Indep) (hq : EdgeMaps C own t q) (z : P → Comb C.r) {M : Type} [AddCommMonoid M]
    (F : (P → Comb C.r) → M) : ∑ w ∈ Sol t q z, F w = ∑ u : Comb C.r,
      ∑ n ∈ Fintype.piFinset (fun p => univ.filter fun x => x ∈ nul C own t q p), F fun p => z p + u + n p := by
  rw [← sum_product']
  symm
  refine sum_bij (fun x _ => fun p => z p + x.1 + x.2 p) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun w hw => ?_) fun _ _ => rfl
  · have h1 : ∀ p, x.2 p ∈ nul C own t q p := fun p =>
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hx).2 p)).2
    refine mem_Sol.mpr fun v => ?_
    have h2 : ∀ p, (p = v ∨ p = t.parent v) → q v (z p + x.1 + x.2 p + z p) = q v x.1 := by
      intro p hp
      have h3 : z p + x.1 + x.2 p + z p = x.1 + x.2 p + (z p + z p) := by abel
      rw [h3, add_self_comb, add_zero, map_add, ((mem_nul C own t q).mp (h1 p)).2 v hp, add_zero]
    rw [h2 v (Or.inl rfl), h2 _ (Or.inr rfl)]
  · have h1 : ∀ p, x.2 p ∈ nul C own t q p := fun p =>
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hx).2 p)).2
    have h2 : ∀ p, y.2 p ∈ nul C own t q p := fun p =>
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_product.mp hy).2 p)).2
    have h3 : ∀ p, x.1 + x.2 p = y.1 + y.2 p := by
      intro p
      have h4 : z p + x.1 + x.2 p = z p + y.1 + y.2 p := congrFun h p
      rw [add_assoc, add_assoc] at h4
      exact add_left_cancel h4
    have h4 : x.1 + y.1 = 0 := by
      refine nul_all (own := own) (t := t) (q := q) hI fun p => ?_
      have h5 : x.1 + y.1 = x.2 p + y.2 p := by
        have h6 : x.1 + y.1 + (x.2 p + y.2 p) = 0 := by
          calc x.1 + y.1 + (x.2 p + y.2 p) = (x.1 + x.2 p) + (y.1 + y.2 p) := by abel
            _ = 0 := by rw [h3 p, add_self_comb]
        exact (add_eq_zero_iff_eq_neg.mp h6).trans (neg_eq_of_add_eq_zero_left (add_self_comb _))
      rw [h5]
      exact Submodule.add_mem _ (h1 p) (h2 p)
    have h5 : x.1 = y.1 := (add_eq_zero_iff_eq_neg.mp h4).trans (neg_eq_of_add_eq_zero_left (add_self_comb _))
    refine Prod.ext h5 (funext fun p => ?_)
    have h6 := h3 p
    rw [h5] at h6
    exact add_left_cancel h6
  · obtain ⟨u, hu⟩ := glue_solutions (own := own) hq (fun p => w p + z p) fun v => by
      rw [map_add, mem_Sol.mp hw v]
      funext i
      exact bit_add_self _
    refine ⟨(u, fun p => u + (w p + z p)), mem_product.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun p =>
      mem_filter.mpr ⟨mem_univ _, hu p⟩⟩, funext fun p => ?_⟩
    change z p + u + (u + (w p + z p)) = w p
    calc z p + u + (u + (w p + z p)) = (z p + z p) + (u + u) + w p := by abel
      _ = w p := by rw [add_self_comb, add_self_comb, add_zero, zero_add]

lemma char_add_right {r : ℕ} (s x y : Comb r) : Cut38.char s (x + y) = Cut38.char s x * Cut38.char s y := by
  unfold Cut38.char
  rw [dotProduct_add, l33_sg_add]

/-- The phase of a product of checks relative to its Pauli string. -/
theorem group_phase (C : PauliList D) (hC : C.Commuting) : ∃ c : Comb C.r → ℂ, (∀ x, l33_G C.check x = c x • l33_XZ (l33_g C x)) ∧
    (∀ x, c x ≠ 0) ∧ c 0 = 1 ∧ ∀ x y, c (x + y) = c x * c y * l33_sg (l33_sv (l33_g C x) (l33_g C y)) := by
  have h1 := fun x => l33_G_IsXZ C x
  choose c hc using h1
  have hXZ : ∀ v : BinVec D, l33_XZ v ≠ 0 := by
    intro v h
    have h2 := l33_XZ_mul v v
    have h3 : v + v = 0 := by
      funext x
      exact bit_add_self (v x)
    rw [h, Matrix.zero_mul, h3, l33_XZ_zero] at h2
    have h4 := congrFun (congrFun h2 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one] at h4
    exact sg_ne_zero' _ h4.symm
  have hsq : ∀ x, l33_G C.check x * l33_G C.check x = 1 := by
    intro x
    rw [l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C), add_self_comb]
    exact l33_G_zero C
  refine ⟨c, hc, fun x h => ?_, ?_, fun x y => ?_⟩
  · have h2 := hsq x
    rw [hc x, h, zero_smul, Matrix.zero_mul] at h2
    exact zero_ne_one h2
  · have h2 := hc 0
    rw [l33_G_zero, g_zero, l33_XZ_zero] at h2
    have h4 := congrFun (congrFun h2 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
    exact h4.symm
  · have h2 := l33_G_mul C.r C.check (l33_check_comm C hC) (l33_check_sq C) x y
    rw [hc x, hc y, hc (x + y), Matrix.smul_mul, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul, l33_g_add] at h2
    have h3 : (c x * c y * l33_sg (l33_sv (l33_g C x) (l33_g C y)) - c (x + y)) • l33_XZ (l33_g C x + l33_g C y) = 0 := by
      rw [sub_smul, ← h2, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right (hXZ _))).symm

/-- **Fusion.**  The sum over all agreeing families of local choices, with the phases of the parties and arbitrary characters, is a
multiple of a product of local Pauli operators and the projector for one syndrome. -/
theorem fuse (hC : C.Commuting) (hI : C.Indep) (hq : EdgeMaps C own t q) (ph : Phases C own t q) (μ z : P → Comb C.r) :
    ∃ (s : Comb C.r) (κ : ℂ), ∑ w ∈ Sol t q z, (∏ p, Cut38.char (μ p) (w p) * ph.c p (w p)) • l33_XZ (glueV C own w) =
      κ • (l33_XZ (glueV C own z) * C.proj s) := by
  classical
  obtain ⟨cG, hG, hG0, hG1, hGm⟩ := group_phase C hC
  let E : Comb C.r → ℂ := fun u => ∏ p, Cut38.char (μ p) u * ph.c p u * l33_sg (ph.γ p (z p) u)
  let f : Comb C.r → ℂ := fun u => E u * l33_sg (l33_sv (glueV C own z) (l33_g C u)) * (cG u)⁻¹
  have hc0 : ∀ p, ph.c p 0 = 1 := by
    intro p
    have h1 := ph.mul p 0 0
    have h2 := ph.unit p 0
    have h3 : ph.γ p 0 0 = 0 := ph.null p 0 (Submodule.zero_mem _) 0
    rw [h3, add_zero, l33_sg, if_neg (by decide), mul_one] at h1
    have h4 : ph.c p 0 ≠ 0 := by
      intro h5
      rw [h5, mul_zero] at h2
      exact zero_ne_one h2
    exact (mul_right_cancel₀ h4 (by rw [one_mul]; exact h1)).symm
  have hsv : ∀ (v x y : BinVec D), l33_sv v (x + y) = l33_sv v x + l33_sv v y := by
    intro v x y
    unfold l33_sv
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Pi.add_apply]
    ring
  have hE : ∀ x y, E (x + y) = E x * E y * l33_sg (l33_sv (l33_g C x) (l33_g C y)) := by
    intro x y
    change ∏ p, _ = (∏ p, _) * (∏ p, _) * _
    rw [← ph.sum x y, ← l33_sg_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [char_add_right, ph.mul, (ph.biadd p).2, l33_sg_add]
    ring
  obtain ⟨s, hs⟩ := exists_character f (by
    have h1 : E 0 = 1 := prod_eq_one fun p _ => by
      have h2 : ph.γ p (z p) 0 = 0 := ph.null p 0 (Submodule.zero_mem _) _
      have h3 : Cut38.char (μ p) 0 = 1 := by
        unfold Cut38.char
        rw [dotProduct_zero, l33_sg, if_neg (by decide)]
      rw [h2, h3, hc0, l33_sg, if_neg (by decide), one_mul, one_mul]
    have h2 : l33_sv (glueV C own z) (l33_g C 0) = 0 := by
      rw [g_zero]
      exact sum_eq_zero fun d _ => mul_zero _
    change E 0 * l33_sg (l33_sv (glueV C own z) (l33_g C 0)) * (cG 0)⁻¹ = 1
    rw [h1, h2, hG1, l33_sg, if_neg (by decide), one_mul, inv_one, one_mul]) fun x y => by
    change E (x + y) * l33_sg (l33_sv (glueV C own z) (l33_g C (x + y))) * (cG (x + y))⁻¹ =
      E x * l33_sg (l33_sv (glueV C own z) (l33_g C x)) * (cG x)⁻¹ * (E y * l33_sg (l33_sv (glueV C own z) (l33_g C y)) * (cG y)⁻¹)
    rw [hE, hGm, l33_g_add, hsv, l33_sg_add]
    have h1 := hG0 x
    have h2 := hG0 y
    have h3 := sg_ne_zero' (l33_sv (l33_g C x) (l33_g C y))
    field_simp
  let A : ℂ := ∏ p, Cut38.char (μ p) (z p) * ph.c p (z p)
  let κ₁ : ℂ := ∑ n ∈ Fintype.piFinset (fun p => univ.filter fun x => x ∈ nul C own t q p), ∏ p, Cut38.char (μ p) (n p) * ph.c p (n p)
  refine ⟨s, A * κ₁ * 2 ^ C.r, ?_⟩
  rw [sum_Sol hI hq z]
  have h1 : ∀ u : Comb C.r, ∑ n ∈ Fintype.piFinset (fun p => univ.filter fun x => x ∈ nul C own t q p),
      (∏ p, Cut38.char (μ p) (z p + u + n p) * ph.c p (z p + u + n p)) • l33_XZ (glueV C own fun p => z p + u + n p) =
      (A * κ₁) • (l33_XZ (glueV C own z) * (Cut38.char s u • l33_G C.check u)) := by
    intro u
    have h2 : ∀ n ∈ Fintype.piFinset (fun p => univ.filter fun x => x ∈ nul C own t q p),
        (∏ p, Cut38.char (μ p) (z p + u + n p) * ph.c p (z p + u + n p)) • l33_XZ (glueV C own fun p => z p + u + n p) =
        (∏ p, Cut38.char (μ p) (n p) * ph.c p (n p)) • ((A * E u) • l33_XZ (glueV C own z + l33_g C u)) := by
      intro n hn
      have hn' : ∀ p, n p ∈ nul C own t q p := fun p => (mem_filter.mp (Fintype.mem_piFinset.mp hn p)).2
      have h3 : (glueV C own fun p => z p + u + n p) = glueV C own z + l33_g C u := by
        funext ⟨d, i⟩
        change l33_g C (z (own d) + u + n (own d)) (d, i) = l33_g C (z (own d)) (d, i) + l33_g C u (d, i)
        rw [l33_g_add, l33_g_add, Pi.add_apply, Pi.add_apply]
        have h4 := ((mem_nul C own t q).mp (hn' (own d))).1 d rfl
        have h5 : l33_g C (n (own d)) (d, i) = 0 := by
          fin_cases i
          · exact h4.1
          · exact h4.2
        rw [h5, add_zero]
      have h4 : ∏ p, Cut38.char (μ p) (z p + u + n p) * ph.c p (z p + u + n p) =
          (∏ p, Cut38.char (μ p) (n p) * ph.c p (n p)) * (A * E u) := by
        change _ = _ * ((∏ p, _) * ∏ p, _)
        rw [← prod_mul_distrib, ← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        rw [char_add_right, char_add_right, ph.mul, ph.mul, ph.null p _ (hn' p), sg_zero]
        ring
      rw [h3, h4, smul_smul]
    rw [sum_congr rfl h2, ← sum_smul, smul_smul]
    have h5 : l33_XZ (glueV C own z + l33_g C u) =
        (l33_sg (l33_sv (glueV C own z) (l33_g C u)) * (cG u)⁻¹) • (l33_XZ (glueV C own z) * l33_G C.check u) := by
      rw [hG, Matrix.mul_smul, l33_XZ_mul, smul_smul, smul_smul]
      have h6 := l33_sg_mul_self (l33_sv (glueV C own z) (l33_g C u))
      have h7 := hG0 u
      have h8 : l33_sg (l33_sv (glueV C own z) (l33_g C u)) * (cG u)⁻¹ * cG u * l33_sg (l33_sv (glueV C own z) (l33_g C u)) = 1 := by
        field_simp
        rw [sq]
        exact h6
      rw [h8, one_smul]
    rw [h5, smul_smul, Matrix.mul_smul, smul_smul, ← hs u]
    congr 1
    change κ₁ * (A * E u) * _ = A * κ₁ * (E u * _ * _)
    ring
  rw [sum_congr rfl fun u _ => h1 u, ← smul_sum, ← Matrix.mul_sum]
  have h2 : ∑ u, Cut38.char s u • l33_G C.check u = (2 : ℂ) ^ C.r • C.proj s := by
    rw [Cut38.proj_fourier, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  rw [h2, Matrix.mul_smul, smul_smul]

end Checks

end C3.Tree
