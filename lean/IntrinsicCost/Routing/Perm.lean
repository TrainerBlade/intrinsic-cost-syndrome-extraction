import Mathlib
import IntrinsicCost.Circuit.Classical
import IntrinsicCost.Combinatorics.Sorting
import IntrinsicCost.Combinatorics.Coloring
import IntrinsicCost.LowerBound.Grid

/-!
# Permutation routing on the `a × b` grid in `2 b + a` layers of SWAP gates

`line_perm` permutes the contents of every line of a family of disjoint paths in parallel, by
odd-even transposition sort.  `three_stage` writes a permutation of the grid as a permutation
inside rows, one inside columns, and one inside rows; this is König's edge colouring theorem.
`perm_route` combines them.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Line

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ι : Type} {m : ℕ}
  (φ : ι × Fin m ≃ V)
  (hadj : ∀ i (k k' : Fin m), k.1 + 1 = k'.1 → G.Adj (φ (i, k)) (φ (i, k')))

/-- The exchange of round `t` of odd-even transposition sort, on all lines in parallel. -/
def lineSwap (σ : ι → Equiv.Perm (Fin m)) (t : ℕ) (v : V) : V :=
  φ ((φ.symm v).1, oesPartner t (oesState (σ (φ.symm v).1) t) (φ.symm v).2)

omit [Fintype V] [DecidableEq V] in
lemma lineSwap_involutive (σ : ι → Equiv.Perm (Fin m)) (t : ℕ) :
    Function.Involutive (lineSwap φ σ t) := by
  intro v
  unfold lineSwap
  rw [φ.symm_apply_apply, oesPartner_involutive t _ _]
  exact φ.apply_symm_apply v

include hadj in
omit [Fintype V] [DecidableEq V] in
lemma lineSwap_adj (σ : ι → Equiv.Perm (Fin m)) (t : ℕ) (v : V) :
    lineSwap φ σ t v = v ∨ G.Adj v (lineSwap φ σ t v) := by
  unfold lineSwap
  have hv : v = φ ((φ.symm v).1, (φ.symm v).2) := (φ.apply_symm_apply v).symm
  rcases oesPartner_cases t (oesState (σ (φ.symm v).1) t) (φ.symm v).2 with
    h | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · left
    rw [h]
    exact hv.symm
  · right
    have := hadj (φ.symm v).1 _ _ h.symm
    rwa [← hv] at this
  · right
    have := (hadj (φ.symm v).1 _ _ h).symm
    rwa [← hv] at this

include hadj in
/-- Permute the contents of every line of length `m` in `m` layers. -/
theorem line_perm (σ : ι → Equiv.Perm (Fin m)) :
    ClStep G Set.univ
      (fun (z : V → Fin 2) v => z (φ ((φ.symm v).1, (σ (φ.symm v).1).symm (φ.symm v).2))) m := by
  have key : ∀ t, ClStep G Set.univ (fun (z : V → Fin 2) v =>
      z (φ ((φ.symm v).1,
        (σ (φ.symm v).1).symm (oesState (σ (φ.symm v).1) t (φ.symm v).2)))) t := by
    intro t
    induction t with
    | zero =>
      refine ClStep.id.congr fun z _ => funext fun v => ?_
      simp only [oesState]
      rw [Equiv.symm_apply_apply]
      exact congrArg z (φ.apply_symm_apply v).symm
    | succ t ih =>
      refine (ih.comp (ClStep.swaps (lineSwap φ σ t) (lineSwap_involutive φ σ t)
        (lineSwap_adj φ hadj σ t)) fun _ _ => Set.mem_univ _).congr fun z _ => funext fun v => ?_
      simp only [Function.comp_apply, lineSwap, φ.symm_apply_apply]
      rfl
  refine (key m).congr fun z _ => funext fun v => ?_
  rw [oesState_eq_id _ (σ _).bijective]
  rfl

include hadj in
/-- A permutation of the sites that maps every line to itself is done in `m` layers. -/
theorem line_perm' (ρ : Equiv.Perm V) (hρ : ∀ p, (φ.symm (ρ (φ p))).1 = p.1) :
    ClStep G Set.univ (fun z : V → Fin 2 => z ∘ ρ.symm) m := by
  let s : ι → Fin m → Fin m := fun i k => (φ.symm (ρ (φ (i, k)))).2
  have hs : ∀ i k, ρ (φ (i, k)) = φ (i, s i k) := by
    intro i k
    rw [← φ.symm_apply_eq]
    exact Prod.ext (hρ (i, k)) rfl
  have hinj : ∀ i, Function.Injective (s i) := by
    intro i k k' h
    have h1 := hs i k
    rw [h, ← hs i k'] at h1
    exact congrArg Prod.snd (φ.injective (ρ.injective h1))
  let σ : ι → Equiv.Perm (Fin m) := fun i =>
    Equiv.ofBijective (s i) (Finite.injective_iff_bijective.mp (hinj i))
  refine (line_perm φ hadj σ).congr fun z _ => funext fun v => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [eq_comm, Equiv.symm_apply_eq, hs]
  have h1 : s (φ.symm v).1 ((σ (φ.symm v).1).symm (φ.symm v).2) = (φ.symm v).2 :=
    (σ (φ.symm v).1).apply_symm_apply _
  rw [h1]
  exact (φ.apply_symm_apply v).symm

end Line

section Grid

variable {a b : ℕ}

lemma grid_adj_row (r : Fin a) (k k' : Fin b) (h : k.1 + 1 = k'.1) :
    (gridGraph a b).Adj (r, k) (r, k') := gridGraph_adj_iff.mpr (Or.inr ⟨Or.inl h, rfl⟩)

lemma grid_adj_col (c : Fin b) (k k' : Fin a) (h : k.1 + 1 = k'.1) :
    (gridGraph a b).Adj (k, c) (k', c) := gridGraph_adj_iff.mpr (Or.inl ⟨Or.inl h, rfl⟩)

/-- A permutation that keeps every row is done in `b` layers. -/
theorem row_perm (ρ : Equiv.Perm (Fin a × Fin b)) (hρ : ∀ v, (ρ v).1 = v.1) :
    ClStep (gridGraph a b) Set.univ (fun z : Fin a × Fin b → Fin 2 => z ∘ ρ.symm) b :=
  line_perm' (Equiv.refl _) (fun i k k' h => grid_adj_row i k k' h) ρ hρ

/-- A permutation that keeps every column is done in `a` layers. -/
theorem col_perm (ρ : Equiv.Perm (Fin a × Fin b)) (hρ : ∀ v, (ρ v).2 = v.2) :
    ClStep (gridGraph a b) Set.univ (fun z : Fin a × Fin b → Fin 2 => z ∘ ρ.symm) a :=
  line_perm' (Equiv.prodComm (Fin b) (Fin a)) (fun i k k' h => grid_adj_col i k k' h) ρ
    (fun p => hρ (p.2, p.1))

lemma card_row (r : Fin a) : (Finset.univ.filter fun e : Fin a × Fin b => e.1 = r).card = b := by
  have h : (Finset.univ.filter fun e : Fin a × Fin b => e.1 = r) =
      (Finset.univ : Finset (Fin b)).map ⟨fun c => (r, c), fun c c' h => congrArg Prod.snd h⟩ := by
    ext ⟨r', c⟩
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨c, Finset.mem_univ _, Prod.ext (Eq.symm h) rfl⟩
    · rintro ⟨c', -, h⟩
      exact ⟨Finset.mem_univ _, (congrArg Prod.fst h).symm⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every permutation of a grid is a permutation inside rows, then one inside columns, then one
inside rows. -/
theorem three_stage (π : Equiv.Perm (Fin a × Fin b)) :
    ∃ ρ₁ ρ₂ ρ₃ : Equiv.Perm (Fin a × Fin b), (∀ v, (ρ₁ v).1 = v.1) ∧ (∀ v, (ρ₂ v).2 = v.2) ∧
      (∀ v, (ρ₃ v).1 = v.1) ∧ ∀ v, π v = ρ₃ (ρ₂ (ρ₁ v)) := by
  have hcol : ∀ r, (Finset.univ.filter fun e : Fin a × Fin b => (π e).1 = r).card = b := by
    intro r
    refine Eq.trans ?_ (card_row (b := b) r)
    refine Finset.card_bij (fun e _ => π e) ?_ (fun e _ e' _ h => π.injective h) ?_
    · intro e he
      simpa using he
    · intro e he
      exact ⟨π.symm e, by simpa using he, by simp⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := konig_coloring (fun e : Fin a × Fin b => e.1) (fun e => (π e).1) b
    Finset.univ (fun r => card_row r) hcol
  -- first stage: move each packet to the column given by its colour
  let g₁ : Fin a × Fin b → Fin a × Fin b := fun e => (e.1, ⟨f e, hf1 e (Finset.mem_univ e)⟩)
  have hg₁ : Function.Injective g₁ := by
    intro e e' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun v => v.2.1) h
    exact hf2 e (Finset.mem_univ _) e' (Finset.mem_univ _) h1 h2
  let ρ₁ : Equiv.Perm (Fin a × Fin b) :=
    Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁)
  have hρ₁ : ∀ e, ρ₁ e = g₁ e := fun _ => rfl
  -- second stage: move each packet to its final row
  let g₂ : Fin a × Fin b → Fin a × Fin b := fun x => ((π (ρ₁.symm x)).1, x.2)
  have hg₂ : Function.Injective g₂ := by
    intro x x' h
    obtain ⟨e, rfl⟩ := ρ₁.surjective x
    obtain ⟨e', rfl⟩ := ρ₁.surjective x'
    simp only [g₂, Equiv.symm_apply_apply, Prod.mk.injEq] at h
    have h2 := congrArg Fin.val h.2
    have h3 : e = e' := hf3 e (Finset.mem_univ _) e' (Finset.mem_univ _) h.1 h2
    rw [h3]
  let ρ₂ : Equiv.Perm (Fin a × Fin b) :=
    Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂)
  have hρ₂ : ∀ e, ρ₂ (ρ₁ e) = ((π e).1, (ρ₁ e).2) := by
    intro e
    change g₂ (ρ₁ e) = _
    simp only [g₂, Equiv.symm_apply_apply]
  refine ⟨ρ₁, ρ₂, (ρ₂.symm.trans ρ₁.symm).trans π, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := ρ₂.surjective x
    obtain ⟨e, rfl⟩ := ρ₁.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hρ₂]
  · intro v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- **Permutation routing** in `2 b + a` layers of SWAP gates. -/
theorem perm_route (π : Equiv.Perm (Fin a × Fin b)) :
    ClStep (gridGraph a b) Set.univ (fun z : Fin a × Fin b → Fin 2 => z ∘ π.symm)
      (2 * b + a) := by
  obtain ⟨ρ₁, ρ₂, ρ₃, h1, h2, h3, hπ⟩ := three_stage π
  have h := ((row_perm ρ₁ h1).comp (col_perm ρ₂ h2) fun _ _ => Set.mem_univ _).comp
    (row_perm ρ₃ h3) fun _ _ => Set.mem_univ _
  refine (h.time (by omega)).congr fun z _ => funext fun v => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [eq_comm, Equiv.symm_apply_eq, hπ]
  simp only [Equiv.apply_symm_apply]

/-- Any injective assignment of sites extends to a permutation of all sites. -/
lemma exists_perm_extending {α V : Type*} [Finite V] (f g : α → V) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ π : Equiv.Perm V, ∀ x, π (f x) = g x := by
  classical
  have := Fintype.ofFinite V
  let e : {v // v ∈ Set.range f} ≃ {v // v ∈ Set.range g} :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f x) ⟨x, rfl⟩]
  have h1 : (Equiv.ofInjective f hf).symm ⟨f x, ⟨x, rfl⟩⟩ = x :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr rfl
  change ((Equiv.ofInjective g hg) ((Equiv.ofInjective f hf).symm ⟨f x, _⟩)).1 = g x
  rw [h1]
  rfl

end Grid

end IntrinsicCost
