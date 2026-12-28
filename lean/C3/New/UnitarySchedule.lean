import C3.New.FixedCircuit
import IntrinsicCost.Routing.Perm

/-!
# Fixed schedules of unitary gates and permutation routing without outcomes

* `Acts ls U`: every operation of the layers `ls` is a unitary gate without an outcome, and the product of the layers is `U`.
* `Sched G t U`: the operator `U` is the product of at most `t` such layers of one- and two-qubit gates on the graph `G`.
* `final_op`: the trajectories of a circuit with unitary layers and one last layer of measurements.
* `Route G t f`: a rearrangement of the sites by `t` rounds that exchange neighboring sites, and `perm_route` for the permutations of a
  grid in `2 b + a` rounds.  The routing files of the grid theorem state this for adaptive protocols; here the schedule is fixed.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : Type}

/-! ### Unitary layers -/

/-- Every operation of the layer is a unitary gate without an outcome. -/
def UnitaryLayer (L : GLayer V (HwLocal G)) : Prop := ∀ i, (L.prim i).nOut = 1 ∧ (L.prim i).IsUnitary

/-- The layers `ls` consist of unitary gates, and their product is `U`. -/
def Acts : List (GLayer V (HwLocal G)) → Op V → Prop
  | [], U => U = 1
  | L :: ls, U => UnitaryLayer L ∧ ∃ U₁ U₂ : Op V, (∀ o a, L.op o a = U₁) ∧ Acts ls U₂ ∧ U = U₂ * U₁

lemma Acts.append : ∀ {ls ls' : List (GLayer V (HwLocal G))} {U U' : Op V}, Acts ls U → Acts ls' U' → Acts (ls ++ ls') (U' * U)
  | [], ls', U, U', h, h' => by
    have h1 : U = 1 := h
    rw [h1, Matrix.mul_one]
    exact h'
  | L :: ls, ls', U, U', h, h' => by
    obtain ⟨h1, U₁, U₂, h2, h3, rfl⟩ := h
    exact ⟨h1, U₁, U' * U₂, h2, h3.append h', (Matrix.mul_assoc _ _ _).symm⟩

lemma Acts.unitary : ∀ {ls : List (GLayer V (HwLocal G))} {U : Op V}, Acts ls U → ∀ L ∈ ls, UnitaryLayer L
  | [], _, _, L, hL => absurd hL (List.not_mem_nil)
  | L' :: ls, U, h, L, hL => by
    obtain ⟨h1, U₁, U₂, -, h3, -⟩ := h
    rcases List.mem_cons.mp hL with h4 | h4
    · rw [h4]
      exact h1
    · exact h3.unitary L h4

/-- The operator `U` is the product of at most `t` layers of unitary gates. -/
def Sched (G : SimpleGraph V) (t : ℕ) (U : Op V) : Prop := ∃ ls : List (GLayer V (HwLocal G)), ls.length ≤ t ∧ Acts ls U

lemma Sched.one : Sched G 0 (1 : Op V) := ⟨[], le_refl _, rfl⟩

lemma Sched.comp {t t' : ℕ} {U U' : Op V} (h : Sched G t U) (h' : Sched G t' U') : Sched G (t + t') (U' * U) := by
  obtain ⟨ls, h1, h2⟩ := h
  obtain ⟨ls', h3, h4⟩ := h'
  exact ⟨ls ++ ls', by rw [List.length_append]; omega, h2.append h4⟩

lemma Sched.mono {t t' : ℕ} {U : Op V} (h : Sched G t U) (ht : t ≤ t') : Sched G t' U := by
  obtain ⟨ls, h1, h2⟩ := h
  exact ⟨ls, h1.trans ht, h2⟩

lemma Sched.layer {U : Op V} (L : GLayer V (HwLocal G)) (hL : UnitaryLayer L) (hU : ∀ o a, L.op o a = U) : Sched G 1 U :=
  ⟨[L], le_refl _, hL, U, 1, hU, rfl, (Matrix.one_mul _).symm⟩

omit [Fintype V] in
lemma mkPrim_unitary (S : Finset V) (K : Fin 1 → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (h : ∑ o, (K o)ᴴ * K o = 1) :
    (mkPrim S K h).IsUnitary := by
  refine ⟨K 0, (Matrix.mem_unitaryGroup_iff' (n := ↥S → Fin 2)).mpr ?_, fun o a => ⟨1, ?_⟩⟩
  · rw [Fin.sum_univ_one] at h
    exact h
  · have ho : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ((one_smul ℂ (K 0)).trans (congrArg K ho.symm)).symm

/-- A family of unitary gates on disjoint sets as one layer. -/
theorem Sched.gates {ι : Type} [Fintype ι] (S : ι → Finset V) (K : (i : ι) → Fin 1 → Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ)
    (htp : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hok : ∀ i, HwLocal G (mkPrim (S i) (K i) (htp i))) : Sched G 1 (uOp S K fun _ => 0) := by
  refine Sched.layer (uLayer S K htp hd hok) (fun i => ⟨rfl, mkPrim_unitary _ _ (htp _)⟩) fun o a => ?_
  rw [uLayer_op]
  congr 1
  exact funext fun i => Subsingleton.elim (α := Fin 1) _ _

/-! ### The trajectories of a circuit with one last layer of measurements -/

/-- The outcomes of the last layer. -/
def lastOut {ok : QOp V → Prop} (M : GLayer V ok) : (ls : List (GLayer V ok)) → Record (ls ++ [M]) → M.Out
  | [], r => r.1
  | _ :: ls, r => lastOut M ls r.2

theorem final_op (M : GLayer V (HwLocal G)) (f : M.Out → R) : ∀ (ls : List (GLayer V (HwLocal G))) (U : Op V), Acts ls U →
    ∀ β : (tree (ls ++ [M]) fun r => f (lastOut M ls r)).Traj, ∃ o a,
      (tree (ls ++ [M]) fun r => f (lastOut M ls r)).op β = M.op o a * U ∧
      (tree (ls ++ [M]) fun r => f (lastOut M ls r)).report β = f o ∧
      (tree (ls ++ [M]) fun r => f (lastOut M ls r)).layers β ≤ ls.length + 1
  | [], U, hU, ⟨o, a, β⟩ => by
    have h1 : U = 1 := hU
    refine ⟨o, a, ?_, rfl, ?_⟩
    · rw [h1]
      change (1 : Op V) * M.op o a = M.op o a * 1
      rw [Matrix.one_mul, Matrix.mul_one]
    · change (if 0 < M.m then 1 else 0) + 0 ≤ 0 + 1
      split_ifs <;> omega
  | L :: ls, U, hU, ⟨o, a, β⟩ => by
    obtain ⟨-, U₁, U₂, h2, h3, rfl⟩ := hU
    obtain ⟨o', a', h4, h5, h6⟩ := final_op M f ls U₂ h3 β
    refine ⟨o', a', ?_, h5, ?_⟩
    · change (tree (ls ++ [M]) fun r => f (lastOut M ls r)).op β * L.op o a = _
      rw [h4, h2, Matrix.mul_assoc]
    · change (if 0 < L.m then 1 else 0) + (tree (ls ++ [M]) fun r => f (lastOut M ls r)).layers β ≤ _
      rw [List.length_cons]
      split_ifs <;> omega

/-! ### SWAP layers -/

/-- Simultaneous SWAP gates along the edges `{v, τ v}` of an involution that moves every site to itself or to a neighbor. -/
theorem Sched.swaps (τ : V → V) (hτ : Function.Involutive τ) (hadj : ∀ v, τ v = v ∨ G.Adj v (τ v)) :
    Sched G 1 (detM fun z : V → Fin 2 => z ∘ τ) := by
  classical
  let I : Finset (Finset V) := Finset.univ.image fun v => ({v, τ v} : Finset V)
  have hI : ∀ i : ↥I, ∃ v, ({v, τ v} : Finset V) = i.1 := fun i => by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp i.2
    exact ⟨v, hv⟩
  have hmem : ∀ i : ↥I, ∀ w ∈ i.1, i.1 = {w, τ w} := by
    intro i w hw
    obtain ⟨v, hv⟩ := hI i
    rw [← hv] at hw ⊢
    rcases Finset.mem_insert.mp hw with h | h
    · rw [h]
    · rw [Finset.mem_singleton.mp h, hτ v, Finset.pair_comm]
  have hstab : ∀ i : ↥I, ∀ w : ↥i.1, τ w.1 ∈ i.1 := by
    intro i w
    exact (Finset.ext_iff.mp (hmem i w.1 w.2) _).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let τ' : ∀ i : ↥I, ↥i.1 → ↥i.1 := fun i w => ⟨τ w.1, hstab i w⟩
  have hτ' : ∀ i, Function.Involutive (τ' i) := fun i w => Subtype.ext (hτ w.1)
  let F : ∀ i : ↥I, (↥i.1 → Fin 2) → (↥i.1 → Fin 2) := fun i z => z ∘ τ' i
  have hF : ∀ i, Function.Involutive (F i) := fun i z => funext fun w => by
    change z (τ' i (τ' i w)) = z w
    rw [hτ' i w]
  have htp : ∀ i, ∑ _o : Fin 1, (detM (F i))ᴴ * detM (F i) = 1 := fun i => sum_kraus_one (detM_unitary (hF i).injective)
  have h := Sched.gates (G := G) (fun i : ↥I => i.1) (fun i (_ : Fin 1) => detM (F i)) htp
    (fun i j hij => by
      rw [Finset.disjoint_left]
      intro w hw hw'
      exact hij (Subtype.ext ((hmem i w hw).trans (hmem j w hw').symm)))
    (fun i => by
      obtain ⟨v, hv⟩ := hI i
      rcases hadj v with h1 | h1
      · left
        change i.1.card = 1
        rw [← hv, h1, Finset.pair_eq_singleton, Finset.card_singleton]
      · right
        exact ⟨v, τ v, h1, hv.symm⟩)
  refine cast (congrArg (Sched G 1) ?_) h
  ext x y
  unfold uOp detM
  have hcov : ∀ w, ∃ i : ↥I, w ∈ i.1 := fun w =>
    ⟨⟨{w, τ w}, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩, Finset.mem_insert_self _ _⟩
  rw [if_pos fun w hw => by obtain ⟨i, hi⟩ := hcov w; exact absurd hi (hw i)]
  by_cases hx : x = y ∘ τ
  · rw [if_pos hx]
    refine Finset.prod_eq_one fun i _ => if_pos ?_
    rw [hx]
    rfl
  · rw [if_neg hx]
    by_cases h2 : ∀ i : ↥I, restrictCfg i.1 x = F i (restrictCfg i.1 y)
    · refine absurd (funext fun w => ?_) hx
      obtain ⟨i, hi⟩ := hcov w
      exact congrFun (h2 i) ⟨w, hi⟩
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ### Routing -/

/-- The map `f` is a composition of `t` rounds that exchange neighboring sites. -/
inductive Route {V : Type} (G : SimpleGraph V) : ℕ → (V → V) → Prop
  | nil : Route G 0 id
  | round {t : ℕ} {f : V → V} (h : Route G t f) (τ : V → V) (hτ : Function.Involutive τ) (hadj : ∀ v, τ v = v ∨ G.Adj v (τ v)) :
      Route G (t + 1) (f ∘ τ)

lemma Route.comp {t t' : ℕ} {f g : V → V} (h : Route G t f) (h' : Route G t' g) : Route G (t + t') (f ∘ g) := by
  induction h' with
  | nil => exact h
  | round _ τ hτ hadj ih => exact ih.round τ hτ hadj

/-- Every rearrangement is the product of as many layers of SWAP gates as it has rounds. -/
theorem Route.sched {t : ℕ} {f : V → V} (h : Route G t f) : Sched G t (detM fun z : V → Fin 2 => z ∘ f) := by
  induction h with
  | nil =>
    refine cast (congrArg (Sched G 0) ?_) (Sched.one (G := G))
    exact (detM_id (T := V → Fin 2)).symm
  | round _ τ hτ hadj ih =>
    refine cast (congrArg (Sched G _) ?_) (ih.comp (Sched.swaps τ hτ hadj))
    rw [detM_mul]
    rfl

/-- Routing on a smaller graph is routing on a larger one that fixes all other sites. -/
theorem Route.map {X : Type} {H : SimpleGraph X} (e : X ↪ V) (he : ∀ u v, H.Adj u v → G.Adj (e u) (e v)) {t : ℕ} {f : X → X}
    (h : Route H t f) : ∃ f' : V → V, Route G t f' ∧ (∀ x, f' (e x) = e (f x)) ∧ ∀ v, v ∉ Set.range e → f' v = v := by
  classical
  induction h with
  | nil => exact ⟨id, Route.nil, fun _ => rfl, fun _ _ => rfl⟩
  | round _ τ hτ hadj ih =>
    obtain ⟨f', h1, h2, h5⟩ := ih
    let τ' : V → V := Function.extend e (e ∘ τ) id
    have h3 : ∀ x, τ' (e x) = e (τ x) := fun x => e.injective.extend_apply _ _ _
    have h4 : ∀ v, v ∉ Set.range e → τ' v = v := fun v hv => Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hv ⟨x, hx⟩
    refine ⟨f' ∘ τ', h1.round τ' ?_ ?_, fun x => ?_, fun v hv => ?_⟩
    · intro v
      by_cases hv : v ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hv
        rw [h3, h3, hτ x]
      · rw [h4 v hv, h4 v hv]
    · intro v
      by_cases hv : v ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hv
        rw [h3]
        exact (hadj x).imp (congrArg e) (he _ _)
      · exact Or.inl (h4 v hv)
    · change f' (τ' (e x)) = _
      rw [h3, h2]
      rfl
    · change f' (τ' v) = _
      rw [h4 v hv, h5 v hv]

section Line

variable {ι : Type} {m : ℕ} (φ : ι × Fin m ≃ V) (hadj : ∀ i (k k' : Fin m), k.1 + 1 = k'.1 → G.Adj (φ (i, k)) (φ (i, k')))

include hadj in
/-- Permute the contents of every line of length `m` in `m` rounds, by odd-even transposition sort. -/
theorem line_route (σ : ι → Equiv.Perm (Fin m)) :
    Route G m fun v => φ ((φ.symm v).1, (σ (φ.symm v).1).symm (φ.symm v).2) := by
  have key : ∀ t, Route G t fun v => φ ((φ.symm v).1, (σ (φ.symm v).1).symm (oesState (σ (φ.symm v).1) t (φ.symm v).2)) := by
    intro t
    induction t with
    | zero =>
      refine cast (congrArg (Route G 0) (funext fun v => ?_)) (Route.nil (G := G))
      simp only [oesState]
      rw [Equiv.symm_apply_apply]
      exact (φ.apply_symm_apply v).symm
    | succ t ih =>
      refine cast (congrArg (Route G _) (funext fun v => ?_)) (ih.round (lineSwap φ σ t) (lineSwap_involutive φ σ t) (lineSwap_adj φ hadj σ t))
      simp only [Function.comp_apply, lineSwap, φ.symm_apply_apply]
      rfl
  refine cast (congrArg (Route G m) (funext fun v => ?_)) (key m)
  rw [oesState_eq_id _ (σ _).bijective]
  rfl

include hadj in
/-- A permutation of the sites that maps every line to itself takes `m` rounds. -/
theorem line_route' (ρ : Equiv.Perm V) (hρ : ∀ p, (φ.symm (ρ (φ p))).1 = p.1) : Route G m ρ.symm := by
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
  let σ : ι → Equiv.Perm (Fin m) := fun i => Equiv.ofBijective (s i) (Finite.injective_iff_bijective.mp (hinj i))
  refine cast (congrArg (Route G m) (funext fun v => ?_)) (line_route φ hadj σ)
  rw [eq_comm, Equiv.symm_apply_eq, hs]
  have h1 : s (φ.symm v).1 ((σ (φ.symm v).1).symm (φ.symm v).2) = (φ.symm v).2 := (σ (φ.symm v).1).apply_symm_apply _
  rw [h1]
  exact (φ.apply_symm_apply v).symm

end Line

/-- **Permutation routing** on the `a × b` grid in `2 b + a` rounds. -/
theorem perm_route {a b : ℕ} (π : Equiv.Perm (Fin a × Fin b)) : Route (gridGraph a b) (2 * b + a) π.symm := by
  obtain ⟨ρ₁, ρ₂, ρ₃, h1, h2, h3, hπ⟩ := three_stage π
  have r1 : Route (gridGraph a b) b ρ₁.symm := line_route' (Equiv.refl _) (fun i k k' h => grid_adj_row i k k' h) ρ₁ h1
  have r2 : Route (gridGraph a b) a ρ₂.symm :=
    line_route' (Equiv.prodComm (Fin b) (Fin a)) (fun i k k' h => grid_adj_col i k k' h) ρ₂ (fun p => h2 (p.2, p.1))
  have r3 : Route (gridGraph a b) b ρ₃.symm := line_route' (Equiv.refl _) (fun i k k' h => grid_adj_row i k k' h) ρ₃ h3
  have ht : b + a + b = 2 * b + a := by omega
  rw [← ht]
  refine cast (congrArg (Route (gridGraph a b) _) (funext fun v => ?_)) ((r1.comp r2).comp r3)
  simp only [Function.comp_apply]
  rw [eq_comm, Equiv.symm_apply_eq, hπ]
  simp only [Equiv.apply_symm_apply]

end C3.Fixed
