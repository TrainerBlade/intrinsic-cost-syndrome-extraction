import C3.New.SquareComplex

/-!
# Dimension count for small sets of squares

`X` is a left-right Cayley complex of degree `n` on both sides, `L` a local code on the labels `ι × κ`.

* `locals L`, `gen c L`: the choices of local codewords at all vertices of the class `c`, and the words that they represent.
* `used s`: the vertices with a nonzero component.  `relation_card`: a nonzero relation uses at least a fixed fraction of the vertices.
* `singleton`: the Singleton bound for a code supported on a given set of coordinates.
* `HasRep`: every represented word that is supported on `U` has a representation that uses at most `|U|` vertices.
* `count_one`: the bound for one class, `dim ≤ 2 e(R) + |B| - (ℓ - 1)|R|` with the set `R` of used vertices, `|R| ≤ 2|U|`.
* `overlap`: the squares that are counted in both classes.
* `dim_bound`: the sum over both classes.
-/

set_option linter.unusedSectionVars false

namespace C3.Tanner

open Finset

/-! ### The Singleton bound -/

section Singleton

variable {J : Type*} [Fintype J]

/-- The words of a code supported on `U`. -/
def inU (C : Submodule (ZMod 2) (J → ZMod 2)) (U : Finset J) : Submodule (ZMod 2) (J → ZMod 2) where
  carrier := {x | x ∈ C ∧ ∀ q, q ∉ U → x q = 0}
  zero_mem' := ⟨C.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun hx hy => ⟨C.add_mem hx.1 hy.1, fun q hq => by rw [Pi.add_apply, hx.2 q hq, hy.2 q hq, add_zero]⟩
  smul_mem' := fun c _ hx => ⟨C.smul_mem c hx.1, fun q hq => by rw [Pi.smul_apply, hx.2 q hq, smul_zero]⟩

lemma mem_inU {C : Submodule (ZMod 2) (J → ZMod 2)} {U : Finset J} {x : J → ZMod 2} : x ∈ inU C U ↔ x ∈ C ∧ ∀ q, q ∉ U → x q = 0 := Iff.rfl

/-- **Singleton bound** for a nonzero code whose words vanish outside `K`. -/
theorem singleton {P : Submodule (ZMod 2) (J → ZMod 2)} (hP : P ≠ ⊥) (K : Finset J) (hK : ∀ x ∈ P, ∀ j, j ∉ K → x j = 0) {ℓ : ℝ}
    (hℓ : ∀ x ∈ P, x ≠ 0 → ℓ ≤ wt x) : (Module.finrank (ZMod 2) P : ℝ) + ℓ ≤ K.card + 1 := by
  classical
  obtain ⟨x, hx, h0, h1⟩ := exists_minDist hP
  set m := minDist P with hm
  have h2 : ℓ ≤ m := by rw [← h1]; exact hℓ x hx h0
  have h3 : m ≤ K.card := by rw [← h1]; exact wt_le_card (hK x hx)
  have h4 : 1 ≤ m := by rw [← h1]; exact hammingNorm_pos_iff.mpr h0
  obtain ⟨K₀, hK1, hK2⟩ := exists_subset_card_eq (s := K) (n := m - 1) (by omega)
  let f : P →ₗ[ZMod 2] ((K \ K₀ : Finset J) → ZMod 2) := (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : (K \ K₀ : Finset J) → J)).comp P.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, hy⟩ hy0
    by_contra h5
    have h6 : y ≠ 0 := fun h => h5 (Subtype.ext h)
    have h7 : wt y ≤ K₀.card := wt_le_card fun j hj => by
      by_cases hjK : j ∈ K
      · exact congrFun hy0 ⟨j, mem_sdiff.mpr ⟨hjK, hj⟩⟩
      · exact hK y hy j hjK
    have h8 := minDist_le hy h6
    omega
  have h5 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi, Fintype.card_coe, card_sdiff_of_subset hK1, hK2] at h5
  have h6 : Module.finrank (ZMod 2) P + m ≤ K.card + 1 := by omega
  have h7 : (Module.finrank (ZMod 2) P : ℝ) + m ≤ K.card + 1 := by exact_mod_cast h6
  linarith

end Singleton

namespace LR

variable {G ι κ : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [Fintype κ] (X : LR G ι κ)

/-- The choices of local codewords at all vertices of a class. -/
def locals (G : Type) (L : Submodule (ZMod 2) (ι × κ → ZMod 2)) : Submodule (ZMod 2) (G → ι × κ → ZMod 2) where
  carrier := {s | ∀ g, s g ∈ L}
  zero_mem' := fun _ => L.zero_mem
  add_mem' := fun hs ht g => L.add_mem (hs g) (ht g)
  smul_mem' := fun c _ hs g => L.smul_mem c (hs g)

/-- The words represented by local codewords at the vertices of the class `c`. -/
noncomputable def gen (c : Fin 2) (L : Submodule (ZMod 2) (ι × κ → ZMod 2)) : Submodule (ZMod 2) (X.Sq → ZMod 2) := (locals G L).map (X.syn c)

lemma mem_gen {c : Fin 2} {L : Submodule (ZMod 2) (ι × κ → ZMod 2)} {x : X.Sq → ZMod 2} :
    x ∈ X.gen c L ↔ ∃ s : G → ι × κ → ZMod 2, (∀ g, s g ∈ L) ∧ X.syn c s = x := Iff.rfl

/-- The vertices with a nonzero component. -/
def used (s : G → ι × κ → ZMod 2) : Finset G := univ.filter fun g => s g ≠ 0

lemma mem_used {s : G → ι × κ → ZMod 2} {g : G} : g ∈ used s ↔ s g ≠ 0 := by
  unfold used
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ g, h⟩⟩

lemma used_add (s t : G → ι × κ → ZMod 2) : used (s + t) ⊆ used s ∪ used t := by
  intro g hg
  rw [mem_union]
  by_contra h
  rw [not_or, mem_used, mem_used, not_not, not_not] at h
  rw [mem_used, Pi.add_apply, h.1, h.2, add_zero] at hg
  exact hg rfl

section Bounds

variable {n : ℕ} {lam ℓ : ℝ} {L : Submodule (ZMod 2) (ι × κ → ZMod 2)}

/-- **A nonzero relation uses many vertices.** -/
theorem relation_card (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (hLa : LeftBound X.a lam) (hLb : RightBound X.b lam)
    (hℓ : ∀ x ∈ L, x ≠ 0 → ℓ ≤ wt x) (c : Fin 2) {s : G → ι × κ → ZMod 2} (hs : ∀ g, s g ∈ L) (h0 : X.syn c s = 0) (hs0 : s ≠ 0) :
    (ℓ - lam ^ 2) * Fintype.card G ≤ n * n * (used s).card := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have h1 : ((used s).card : ℝ) * ℓ ≤ ∑ g ∈ used s, (wt (s g) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun g hg => hℓ _ (hs g) (mem_used.mp hg)
  have h2 : ∑ g ∈ used s, wt (s g) ≤ ∑ g ∈ used s, (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ used s).card := by
    refine sum_le_sum fun g _ => ?_
    rw [wt_eq]
    refine card_le_card fun p hp => ?_
    rw [mem_filter] at hp ⊢
    refine ⟨mem_univ _, mem_used.mpr (Function.ne_iff.mpr ⟨(X.ia p.1, X.ib p.2), fun h => hp.2 ?_⟩)⟩
    have h3 := X.syn_link c s g p.1 p.2
    rw [h0, h] at h3
    exact ((add_zero _).symm.trans h3.symm)
  have h3 := mixing_square hLa hLb (used s) (used s)
  rw [hι, hκ, Real.sqrt_mul_self (Nat.cast_nonneg _)] at h3
  have h4 : ∑ g ∈ used s, (wt (s g) : ℝ) ≤ ((∑ g ∈ used s, (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ used s).card : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h5 : (0 : ℝ) < (used s).card := by
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hs0
    exact_mod_cast card_pos.mpr ⟨g, mem_used.mpr hg⟩
  have h6 : (used s).card * ℓ ≤ (used s).card * ((n * n : ℝ) / Fintype.card G * (used s).card + lam ^ 2) := by nlinarith
  have h7 := le_of_mul_le_mul_left h6 h5
  have h8 : (n * n : ℝ) / Fintype.card G * (used s).card = n * n * (used s).card / Fintype.card G := by ring
  rw [h8] at h7
  have h9 : ℓ - lam ^ 2 ≤ n * n * (used s).card / Fintype.card G := by linarith
  rwa [le_div_iff₀ hN] at h9

/-- Every represented word supported on `U` has a representation that uses at most `|U|` vertices. -/
def HasRep (c : Fin 2) (L : Submodule (ZMod 2) (ι × κ → ZMod 2)) (U : Finset X.Sq) : Prop :=
  ∀ x ∈ inU (X.gen c L) U, ∃ s, (∀ g, s g ∈ L) ∧ X.syn c s = x ∧ (used s).card ≤ U.card

/-- The squares of `U` with exactly one corner of the class `c` in `R`. -/
def single (c : Fin 2) (R : Finset G) (U : Finset X.Sq) : Finset X.Sq := by
  classical
  exact U.filter fun q => ∃ g ∈ R, ∃ p : ι × κ, X.link c g p = q ∧ X.a p.1 * g * X.b p.2 ∉ R

lemma mem_single {c : Fin 2} {R : Finset G} {U : Finset X.Sq} {q : X.Sq} :
    q ∈ X.single c R U ↔ q ∈ U ∧ ∃ g ∈ R, ∃ p : ι × κ, X.link c g p = q ∧ X.a p.1 * g * X.b p.2 ∉ R := by
  unfold single
  rw [mem_filter]

/-- **The bound for one class.** -/
theorem count_one (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (hLa : LeftBound X.a lam) (hLb : RightBound X.b lam)
    (hℓ : ∀ x ∈ L, x ≠ 0 → ℓ ≤ wt x) (c : Fin 2) (U : Finset X.Sq) (hrep : X.HasRep c L U)
    (hU : 3 * (n * n : ℝ) * U.card < (ℓ - lam ^ 2) * Fintype.card G) :
    ∃ R : Finset G, R.card ≤ 2 * U.card ∧
      (Module.finrank (ZMod 2) (inU (X.gen c L) U) : ℝ) ≤
        (n * n : ℝ) / Fintype.card G * R.card * R.card + lam ^ 2 * R.card + (X.single c R U).card - (ℓ - 1) * R.card ∧
      Module.finrank (ZMod 2) (inU (X.gen c L) U) ≤ Module.finrank (ZMod 2) L * R.card := by
  classical
  have hn2 : (0 : ℝ) ≤ n * n := by positivity
  -- relations that use few vertices vanish
  have key : ∀ s : G → ι × κ → ZMod 2, (∀ g, s g ∈ L) → X.syn c s = 0 → (used s).card ≤ 3 * U.card → s = 0 := by
    intro s h1 h2 h3
    by_contra h4
    have h5 := X.relation_card hι hκ hLa hLb hℓ c h1 h2 h4
    have h6 : ((used s).card : ℝ) ≤ 3 * U.card := by exact_mod_cast h3
    nlinarith
  -- the space of representations
  let E : Submodule (ZMod 2) (G → ι × κ → ZMod 2) :=
    { carrier := {s | (∀ g, s g ∈ L) ∧ (∀ q, q ∉ U → X.syn c s q = 0) ∧ (used s).card ≤ U.card}
      zero_mem' := ⟨fun _ => L.zero_mem, fun q _ => by rw [map_zero]; rfl, by
        have h1 : used (0 : G → ι × κ → ZMod 2) = ∅ := by
          ext g
          rw [mem_used]
          simp
        rw [h1]
        exact Nat.zero_le _⟩
      add_mem' := by
        rintro s t ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        have h7 : X.syn c (s + t) ∈ inU (X.gen c L) U := by
          refine ⟨⟨s + t, fun g => L.add_mem (h1 g) (h4 g), rfl⟩, fun q hq => ?_⟩
          rw [map_add, Pi.add_apply, h2 q hq, h5 q hq, add_zero]
        obtain ⟨r, h8, h9, h10⟩ := hrep _ h7
        have h11 : s + t + r = 0 := by
          refine key _ (fun g => L.add_mem (L.add_mem (h1 g) (h4 g)) (h8 g)) ?_ ?_
          · rw [map_add, h9, word_add_self]
          · refine (card_le_card ((used_add _ _).trans (union_subset_union (used_add s t) (Subset.refl _)))).trans ?_
            refine (card_union_le _ _).trans ?_
            have := card_union_le (used s) (used t)
            omega
        have h12 : s + t = r := by
          have h13 : r + r = 0 := funext fun g => word_add_self (r g)
          calc s + t = s + t + (r + r) := by rw [h13, add_zero]
            _ = s + t + r + r := by abel
            _ = r := by rw [h11, zero_add]
        exact ⟨fun g => L.add_mem (h1 g) (h4 g), h7.2, by rw [h12]; exact h10⟩
      smul_mem' := by
        rintro a s ⟨h1, h2, h3⟩
        refine ⟨fun g => L.smul_mem a (h1 g), fun q hq => by rw [map_smul, Pi.smul_apply, h2 q hq, smul_zero], (card_le_card fun g hg => ?_).trans h3⟩
        rw [mem_used] at hg ⊢
        intro h4
        rw [Pi.smul_apply, h4, smul_zero] at hg
        exact hg rfl }
  have hE : ∀ s, s ∈ E ↔ (∀ g, s g ∈ L) ∧ (∀ q, q ∉ U → X.syn c s q = 0) ∧ (used s).card ≤ U.card := fun s => Iff.rfl
  have hdim : Module.finrank (ZMod 2) (inU (X.gen c L) U) ≤ Module.finrank (ZMod 2) E := by
    refine le_trans (Submodule.finrank_mono (t := E.map (X.syn c)) ?_) (Submodule.finrank_map_le _ _)
    intro x hx
    obtain ⟨s, h1, h2, h3⟩ := hrep x hx
    exact ⟨s, ⟨h1, fun q hq => by rw [h2]; exact hx.2 q hq, h3⟩, h2⟩
  -- the used vertices
  set R := univ.filter (fun g => ∃ s ∈ E, s g ≠ 0) with hR
  let pr : G → (G → ι × κ → ZMod 2) →ₗ[ZMod 2] (ι × κ → ZMod 2) := fun g => LinearMap.proj g
  have hPE : ∀ g, E.map (pr g) ≤ L := by
    rintro g x ⟨s, hs, rfl⟩
    exact hs.1 g
  have hdimR : Module.finrank (ZMod 2) E ≤ ∑ g ∈ R, Module.finrank (ZMod 2) (E.map (pr g)) := by
    let f : E →ₗ[ZMod 2] (∀ g : R, E.map (pr g)) := LinearMap.pi fun g => ((pr g).comp E.subtype).codRestrict (E.map (pr g)) fun s => ⟨s, s.2, rfl⟩
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨s, hs⟩ h1
      refine Subtype.ext (funext fun g => ?_)
      by_cases hg : g ∈ R
      · exact congrArg Subtype.val (congrFun h1 ⟨g, hg⟩)
      · by_contra h2
        exact hg (mem_filter.mpr ⟨mem_univ g, s, hs, h2⟩)
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    rw [Module.finrank_pi_fintype] at h1
    exact h1.trans_eq (sum_coe_sort R fun g => Module.finrank (ZMod 2) (E.map (pr g)))
  refine ⟨R, ?_, ?_, ?_⟩
  · -- averaging
    have h1 : ∑ s : E, (used (s : G → ι × κ → ZMod 2)).card ≤ Fintype.card E * U.card := by
      rw [← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun s _ => s.2.2.2
    have h2 : ∑ s : E, (used (s : G → ι × κ → ZMod 2)).card = ∑ g, (univ.filter fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0).card := by
      have h3 : ∀ s : E, (used (s : G → ι × κ → ZMod 2)).card = ∑ g, if (s : G → ι × κ → ZMod 2) g ≠ 0 then 1 else 0 := fun s => card_filter _ _
      simp only [h3, card_filter]
      exact sum_comm
    have h3 : ∀ g ∈ R, Fintype.card E ≤ 2 * (univ.filter fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0).card := by
      intro g hg
      obtain ⟨s₀, hs₀, h4⟩ := (mem_filter.mp hg).2
      have h5 : (univ.filter fun s : E => ¬ (s : G → ι × κ → ZMod 2) g ≠ 0).card ≤ (univ.filter fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0).card := by
        refine card_le_card_of_injOn (fun s => s + ⟨s₀, hs₀⟩) (fun s hs => ?_) fun s _ t _ h => add_right_cancel h
        have h6 := (mem_filter.mp (mem_coe.mp hs)).2
        rw [not_not] at h6
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        change (s : G → ι × κ → ZMod 2) g + s₀ g ≠ 0
        rw [h6, zero_add]
        exact h4
      have h6 := card_filter_add_card_filter_not (s := (univ : Finset E)) fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0
      rw [card_univ] at h6
      omega
    have h4 : R.card * Fintype.card E ≤ 2 * (Fintype.card E * U.card) := by
      calc R.card * Fintype.card E = ∑ _g ∈ R, Fintype.card E := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ g ∈ R, 2 * (univ.filter fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0).card := sum_le_sum h3
        _ ≤ ∑ g, 2 * (univ.filter fun s : E => (s : G → ι × κ → ZMod 2) g ≠ 0).card := sum_le_sum_of_subset (subset_univ R)
        _ = 2 * ∑ s : E, (used (s : G → ι × κ → ZMod 2)).card := by rw [← mul_sum, h2]
        _ ≤ _ := Nat.mul_le_mul_left 2 h1
    have h5 : 0 < Fintype.card E := Fintype.card_pos
    have h6 : R.card * Fintype.card E ≤ 2 * U.card * Fintype.card E := by
      refine h4.trans_eq ?_
      ring
    exact Nat.le_of_mul_le_mul_right h6 h5
  · -- the Singleton bounds
    have h1 : ∀ g ∈ R, (Module.finrank (ZMod 2) (E.map (pr g)) : ℝ) + ℓ ≤
        ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ R).card : ℝ) +
          ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U).card : ℝ) + 1 := by
      intro g hg
      obtain ⟨s₀, hs₀, h2⟩ := (mem_filter.mp hg).2
      have h3 : E.map (pr g) ≠ ⊥ := by
        intro h4
        have h5 : s₀ g ∈ E.map (pr g) := ⟨s₀, hs₀, rfl⟩
        rw [h4, Submodule.mem_bot] at h5
        exact h2 h5
      refine (singleton h3 ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ R) ∪
        univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U) ?_ fun x hx hx0 => hℓ x (hPE g hx) hx0).trans ?_
      · rintro x ⟨s, hs, rfl⟩ ⟨i, k⟩ hp
        have h4 : X.a i * g * X.b k ∉ R := fun h => hp (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
        have h5 : X.link c g (i, k) ∉ U := fun h => hp (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h4, h⟩))
        have h6 : s (X.a i * g * X.b k) = 0 := by
          by_contra h7
          exact h4 (mem_filter.mpr ⟨mem_univ _, s, hs, h7⟩)
        have h7 := X.syn_link c s g i k
        rw [hs.2.1 _ h5, h6] at h7
        exact ((add_zero _).symm.trans h7.symm)
      · have h4 := card_union_le (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ R)
          (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U)
        have h5 : (((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ R) ∪
          univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U).card : ℝ) ≤
            ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∈ R).card : ℝ) +
              ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U).card : ℝ) := by exact_mod_cast h4
        linarith
    have h2 : (∑ g ∈ R, (univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U).card) ≤ (X.single c R U).card := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun y => X.link c y.1 y.2) (fun y hy => ?_) fun y hy z hz h => ?_
      · obtain ⟨h3, h4⟩ := mem_sigma.mp (mem_coe.mp hy)
        obtain ⟨-, h5, h6⟩ := mem_filter.mp h4
        exact mem_coe.mpr (X.mem_single.mpr ⟨h6, y.1, h3, y.2, rfl, h5⟩)
      · obtain ⟨h3, h4⟩ := mem_sigma.mp (mem_coe.mp hy)
        obtain ⟨h5, h6⟩ := mem_sigma.mp (mem_coe.mp hz)
        obtain ⟨g, i, k⟩ := y
        obtain ⟨g', i', k'⟩ := z
        rcases (X.link_eq_iff c g g' i i' k k').mp h with ⟨h7, h8, h9⟩ | ⟨h7, -⟩
        · subst h7 h8 h9
          rfl
        · refine absurd ?_ (mem_filter.mp h4).2.1
          change X.a i * g * X.b k ∈ R
          rw [← h7]
          exact h5
    have h3 := mixing_square hLa hLb R R
    rw [hι, hκ, Real.sqrt_mul_self (Nat.cast_nonneg _)] at h3
    have h4 : (Module.finrank (ZMod 2) (inU (X.gen c L) U) : ℝ) ≤ ∑ g ∈ R, (Module.finrank (ZMod 2) (E.map (pr g)) : ℝ) := by
      exact_mod_cast hdim.trans hdimR
    have h5 := sum_le_sum h1
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h5
    have h6 : (∑ g ∈ R, ((univ.filter fun p : ι × κ => X.a p.1 * g * X.b p.2 ∉ R ∧ X.link c g p ∈ U).card : ℝ)) ≤ (X.single c R U).card := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  · refine (hdim.trans hdimR).trans ?_
    calc ∑ g ∈ R, Module.finrank (ZMod 2) (E.map (pr g)) ≤ ∑ _g ∈ R, Module.finrank (ZMod 2) L := sum_le_sum fun g _ => Submodule.finrank_mono (hPE g)
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Squares counted in both classes** are assigned to the side between their used corners. -/
theorem overlap (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (hl0 : 0 ≤ lam) (hLa : LeftBound X.a lam) (hLb : RightBound X.b lam)
    (R₀ R₁ : Finset G) (U : Finset X.Sq) :
    ((X.single 0 R₀ U ∩ X.single 1 R₁ U).card : ℝ) ≤
      2 * (n * n : ℝ) / Fintype.card G * R₀.card * R₁.card + 2 * n * lam * Real.sqrt (R₀.card * R₁.card) := by
  classical
  have h1 : (X.single 0 R₀ U ∩ X.single 1 R₁ U).card ≤ ∑ g ∈ R₀, (univ.filter fun p : ι × κ => X.a p.1 * g ∈ R₁ ∨ g * X.b p.2 ∈ R₁).card := by
    rw [← card_sigma]
    refine le_trans (card_le_card fun q hq => ?_) (card_image_le (f := fun y : Σ _ : G, ι × κ => X.link 0 y.1 y.2))
    obtain ⟨h2, h3⟩ := mem_inter.mp hq
    obtain ⟨-, g, hg, ⟨i, k⟩, h4, -⟩ := X.mem_single.mp h2
    obtain ⟨-, h, hh, ⟨j, l⟩, h5, -⟩ := X.mem_single.mp h3
    refine mem_image.mpr ⟨⟨g, (i, k)⟩, mem_sigma.mpr ⟨hg, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, h4⟩
    have h6 : X.link 1 (X.a i * g) (X.ia i, k) = X.link 1 h (j, l) := by
      rw [h5, ← h4]
      exact (X.link_row 1 g i k).symm
    rcases (X.link_eq_iff 1 (X.a i * g) h (X.ia i) j k l).mp h6 with ⟨h7, -⟩ | ⟨h7, -⟩
    · exact Or.inl (h7 ▸ hh)
    · refine Or.inr ?_
      rw [a_ia, inv_mul_cancel_left] at h7
      exact h7 ▸ hh
  have h2 : ∑ g ∈ R₀, (univ.filter fun p : ι × κ => X.a p.1 * g ∈ R₁ ∨ g * X.b p.2 ∈ R₁).card ≤
      n * ∑ g ∈ R₀, ((univ.filter fun i => X.a i * g ∈ R₁).card + (univ.filter fun k => g * X.b k ∈ R₁).card) := by
    rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    have h3 : (univ.filter fun p : ι × κ => X.a p.1 * g ∈ R₁ ∨ g * X.b p.2 ∈ R₁) ⊆
        (univ.filter fun i => X.a i * g ∈ R₁) ×ˢ (univ : Finset κ) ∪ (univ : Finset ι) ×ˢ (univ.filter fun k => g * X.b k ∈ R₁) := by
      intro p hp
      rw [mem_union, mem_product, mem_product, mem_filter, mem_filter]
      rcases (mem_filter.mp hp).2 with h | h
      · exact Or.inl ⟨⟨mem_univ _, h⟩, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, mem_univ _, h⟩
    refine (card_le_card h3).trans ((card_union_le _ _).trans ?_)
    rw [card_product, card_product, card_univ, card_univ, hι, hκ]
    exact le_of_eq (by ring)
  have h3 := mixing_cup hl0 hLa hLb R₀ R₁
  rw [hι, hκ] at h3
  have h4 : ((X.single 0 R₀ U ∩ X.single 1 R₁ U).card : ℝ) ≤
      n * ((∑ g ∈ R₀, ((univ.filter fun i => X.a i * g ∈ R₁).card + (univ.filter fun k => g * X.b k ∈ R₁).card) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  refine h4.trans ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)).trans (le_of_eq ?_))
  ring

/-- The arithmetic of the last step. -/
lemma num_dim {d₀ d₁ x y t u q g ℓ Λ c o r s₀ s₁ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hc : 0 ≤ c) (hq : 0 ≤ q) (hg0 : 0 ≤ g)
    (hxu : x ≤ 2 * u) (hyu : y ≤ 2 * u) (a2 : d₀ ≤ t * x * x + Λ * x + s₀ - (ℓ - 1) * x) (b2 : d₁ ≤ t * y * y + Λ * y + s₁ - (ℓ - 1) * y)
    (h1 : o ≤ 2 * t * x * y + 2 * c * r) (hr : r ≤ (x + y) / 2) (h3 : s₀ + s₁ ≤ u + o) (hg : g ≤ ℓ - 1 - Λ - c - t * (4 * u))
    (a3 : d₀ ≤ q * x) (b3 : d₁ ≤ q * y) : (d₀ + d₁) * (q + g) ≤ q * u := by
  have h2 : 2 * c * r ≤ c * (x + y) := by
    have := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2 * c)
    linarith
  have h4 : d₀ + d₁ ≤ u - (ℓ - 1 - Λ - c - t * (x + y)) * (x + y) := by
    have e : u - (ℓ - 1 - Λ - c - t * (x + y)) * (x + y) =
        t * x * x + Λ * x - (ℓ - 1) * x + (t * y * y + Λ * y - (ℓ - 1) * y) + (u + (2 * t * x * y + c * (x + y))) := by ring
    rw [e]
    linarith
  have h5 : t * (x + y) ≤ t * (4 * u) := mul_le_mul_of_nonneg_left (by linarith) ht
  have h6 : g * (x + y) ≤ (ℓ - 1 - Λ - c - t * (x + y)) * (x + y) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h7 : d₀ + d₁ ≤ u - g * (x + y) := by linarith
  have h8 : d₀ + d₁ ≤ q * (x + y) := by linarith
  have h9 := mul_le_mul_of_nonneg_left h7 hq
  have h10 := mul_le_mul_of_nonneg_left h8 hg0
  have e1 : (d₀ + d₁) * (q + g) = q * (d₀ + d₁) + g * (d₀ + d₁) := by ring
  have e2 : q * (u - g * (x + y)) + g * (q * (x + y)) = q * u := by ring
  rw [e1, ← e2]
  linarith

/-- **The dimension count for both classes.**  With `h = ℓ - 1 - lam² - n lam` and any `g ≥ 0` with `g ≤ h - 4 n² |U| / |G|`, the
dimensions `d₀, d₁` of the represented words supported on `U` satisfy `(d₀ + d₁)(q + g) ≤ q |U|`. -/
theorem dim_bound (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (hl0 : 0 ≤ lam) (hLa : LeftBound X.a lam) (hLb : RightBound X.b lam)
    {L₀ L₁ : Submodule (ZMod 2) (ι × κ → ZMod 2)} (h₀ : ∀ x ∈ L₀, x ≠ 0 → ℓ ≤ wt x) (h₁ : ∀ x ∈ L₁, x ≠ 0 → ℓ ≤ wt x) {q : ℕ}
    (hq₀ : Module.finrank (ZMod 2) L₀ ≤ q) (hq₁ : Module.finrank (ZMod 2) L₁ ≤ q) (U : Finset X.Sq) (hr₀ : X.HasRep 0 L₀ U) (hr₁ : X.HasRep 1 L₁ U)
    (hU : 3 * (n * n : ℝ) * U.card < (ℓ - lam ^ 2) * Fintype.card G) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : g ≤ ℓ - 1 - lam ^ 2 - n * lam - (n * n : ℝ) / Fintype.card G * (4 * U.card)) :
    ((Module.finrank (ZMod 2) (inU (X.gen 0 L₀) U) : ℝ) + Module.finrank (ZMod 2) (inU (X.gen 1 L₁) U)) * (q + g) ≤ q * U.card := by
  obtain ⟨R₀, a1, a2, a3⟩ := X.count_one hι hκ hLa hLb h₀ 0 U hr₀ hU
  obtain ⟨R₁, b1, b2, b3⟩ := X.count_one hι hκ hLa hLb h₁ 1 U hr₁ hU
  have h1 := X.overlap hι hκ hl0 hLa hLb R₀ R₁ U
  have h3 : ((X.single 0 R₀ U).card : ℝ) + (X.single 1 R₁ U).card ≤ U.card + (X.single 0 R₀ U ∩ X.single 1 R₁ U).card := by
    have h4 := card_union_add_card_inter (X.single 0 R₀ U) (X.single 1 R₁ U)
    have h5 : (X.single 0 R₀ U ∪ X.single 1 R₁ U).card ≤ U.card :=
      card_le_card (union_subset (fun q hq => (X.mem_single.mp hq).1) fun q hq => (X.mem_single.mp hq).1)
    have h6 : (X.single 0 R₀ U).card + (X.single 1 R₁ U).card ≤ U.card + (X.single 0 R₀ U ∩ X.single 1 R₁ U).card := by omega
    exact_mod_cast h6
  have h4 : Real.sqrt ((R₀.card : ℝ) * R₁.card) ≤ (R₀.card + R₁.card : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((R₀.card : ℝ) - R₁.card)]
  refine num_dim (x := (R₀.card : ℝ)) (y := (R₁.card : ℝ)) (c := n * lam) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) hl0) (Nat.cast_nonneg _) hg0 (by exact_mod_cast a1) (by exact_mod_cast b1) a2 b2 (h1.trans (le_of_eq ?_)) h4 h3 hg ?_ ?_
  · ring
  · exact_mod_cast a3.trans (Nat.mul_le_mul_right _ hq₀)
  · exact_mod_cast b3.trans (Nat.mul_le_mul_right _ hq₁)

end Bounds

end LR

end C3.Tanner
