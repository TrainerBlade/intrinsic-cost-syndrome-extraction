import C3.New.UnitarySchedule

/-!
# Controlled Pauli gates in fixed schedules

`blk u` applies to each basis state `x` of the controls the Pauli operator `u x`.  Products of controlled one-qubit Pauli gates with
distinct targets have this form (`pairU`), so their products are sums of binary vectors (`blk_union`).

* `Sched.pairs`: controlled Pauli gates on disjoint edges in one layer.
* `Sched.matching`: controlled Pauli gates on any matching of the sites of an `a × b` subgrid in `3 (2 (2 b + a) + 1)` layers.  Each of
  three batches is routed to disjoint pairs of neighbors, where the gates are applied, and routed back.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic IntrinsicCost.Upstream.Lemma33

section Blocks

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The one-qubit Pauli operator `P` at the site `q`. -/
def site (q : X) (P : Fin 2 → ZMod 2) : BinVec X := fun w => if w.1 = q then P w.2 else 0

/-- The operator that applies the Pauli operator `u x` to the row `x`. -/
noncomputable def blk (u : (X → Fin 2) → BinVec X) : Op X := fun x y => pauliOp (u x) x y

lemma blk_mul_apply {Y : Type*} (u : (X → Fin 2) → BinVec X) (A : Matrix (X → Fin 2) Y ℂ) (x : X → Fin 2) (y : Y) :
    (blk u * A) x y = (pauliOp (u x) * A) x y := rfl

lemma pauliOp_eq_locOp (v : BinVec X) : pauliOp v = locOp fun w => pauli1 (v (w, 0)) (v (w, 1)) := rfl

/-- Pauli operators with disjoint supports multiply without a phase. -/
lemma pauliOp_add_disjoint (v v' : BinVec X) (h : ∀ w, (∀ i, v (w, i) = 0) ∨ ∀ i, v' (w, i) = 0) :
    pauliOp (v + v') = pauliOp v * pauliOp v' := by
  rw [pauliOp_eq_locOp, pauliOp_eq_locOp, pauliOp_eq_locOp, locOp_mul]
  congr 1
  funext w
  simp only [Pi.add_apply]
  rcases h w with h1 | h1
  · rw [h1, h1, zero_add, zero_add, IntrinsicCost.pauli1_zero, Matrix.one_mul]
  · rw [h1, h1, add_zero, add_zero, IntrinsicCost.pauli1_zero, Matrix.mul_one]

/-- A Pauli operator without `X` part at `w` does not change the bit at `w`. -/
lemma pauliOp_off (v : BinVec X) {w : X} (hw : v (w, 0) = 0) {x y : X → Fin 2} (h : x w ≠ y w) : pauliOp v x y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
  rw [hw]
  exact C3.Symplectic.pauli1_zero _ _ _ h

/-- The controls: `u x` depends only on the bits of `x` in `A`, and it acts trivially there. -/
structure Controlled (A : Set X) (u : (X → Fin 2) → BinVec X) : Prop where
  off : ∀ x, ∀ w ∈ A, ∀ i, u x (w, i) = 0
  dep : ∀ x y : X → Fin 2, (∀ w ∈ A, x w = y w) → u x = u y

lemma blk_mul {A : Set X} {u u' : (X → Fin 2) → BinVec X} (hu : Controlled A u) (hu' : Controlled A u')
    (h : ∀ x w, (∀ i, u x (w, i) = 0) ∨ ∀ i, u' x (w, i) = 0) : blk u * blk u' = blk fun x => u x + u' x := by
  ext x y
  change ∑ z, pauliOp (u x) x z * pauliOp (u' z) z y = pauliOp (u x + u' x) x y
  rw [pauliOp_add_disjoint _ _ (h x), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∀ w ∈ A, x w = z w
  · rw [hu'.dep x z hz]
  · push Not at hz
    obtain ⟨w, hw, hne⟩ := hz
    rw [pauliOp_off _ (hu.off x w hw 0) hne, zero_mul, zero_mul]

lemma blk_unitary {A : Set X} {u : (X → Fin 2) → BinVec X} (hu : Controlled A u) : (blk u)ᴴ * blk u = 1 := by
  have h1 : (blk u)ᴴ = blk u := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    change star (pauliOp (u y) y x) = pauliOp (u x) x y
    have h2 := congrFun (congrFun (l33_pauliOp_herm (u y)) x) y
    rw [Matrix.conjTranspose_apply] at h2
    rw [h2]
    by_cases h : ∀ w ∈ A, x w = y w
    · rw [hu.dep x y h]
    · push Not at h
      obtain ⟨w, hw, hne⟩ := h
      rw [pauliOp_off _ (hu.off y w hw 0) hne, pauliOp_off _ (hu.off x w hw 0) hne]
  rw [h1]
  ext x y
  change ∑ z, pauliOp (u x) x z * pauliOp (u z) z y = _
  rw [← l33_pauliOp_sq (u x), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∀ w ∈ A, x w = z w
  · rw [hu.dep x z hz]
  · push Not at hz
    obtain ⟨w, hw, hne⟩ := hz
    rw [pauliOp_off _ (hu.off x w hw 0) hne, zero_mul, zero_mul]

/-- The Pauli operators applied by the gates `T`: the gate `i` applies `P i` at `t i` if the bit at `c i` is one. -/
def pairU {ι : Type} (T : Finset ι) (c t : ι → X) (P : ι → Fin 2 → ZMod 2) (x : X → Fin 2) : BinVec X :=
  ∑ i ∈ T, bt (x (c i)) • site (t i) (P i)

variable {ι : Type}

lemma pairU_apply (T : Finset ι) (c t : ι → X) (P : ι → Fin 2 → ZMod 2) (x : X → Fin 2) (w : X) (k : Fin 2) :
    pairU T c t P x (w, k) = ∑ i ∈ T, bt (x (c i)) * if w = t i then P i k else 0 := by
  unfold pairU
  rw [Finset.sum_apply]
  rfl

lemma pairU_controlled (T : Finset ι) (c t : ι → X) (P : ι → Fin 2 → ZMod 2) (hct : ∀ i j, c i ≠ t j) :
    Controlled (Set.range c) (pairU T c t P) := by
  constructor
  · rintro x _ ⟨j, rfl⟩ k
    rw [pairU_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg (hct j i), mul_zero]
  · intro x y h
    unfold pairU
    exact Finset.sum_congr rfl fun i _ => by rw [h _ ⟨i, rfl⟩]

/-- Families of controlled Pauli gates with different targets compose to one family. -/
lemma blk_union [DecidableEq ι] (T T' : Finset ι) (c t : ι → X) (P : ι → Fin 2 → ZMod 2) (hct : ∀ i j, c i ≠ t j)
    (h : ∀ i ∈ T, ∀ i' ∈ T', t i ≠ t i') : blk (pairU T c t P) * blk (pairU T' c t P) = blk (pairU (T ∪ T') c t P) := by
  rw [blk_mul (pairU_controlled T c t P hct) (pairU_controlled T' c t P hct)]
  · congr 1
    funext x
    unfold pairU
    rw [Finset.sum_union]
    rw [Finset.disjoint_left]
    exact fun i hi hi' => h i hi i hi' rfl
  · intro x w
    by_cases hw : ∃ i ∈ T, w = t i
    · right
      obtain ⟨i, hi, rfl⟩ := hw
      intro k
      rw [pairU_apply]
      exact Finset.sum_eq_zero fun i' hi' => by rw [if_neg (h i hi i' hi'), mul_zero]
    · left
      push Not at hw
      intro k
      rw [pairU_apply]
      exact Finset.sum_eq_zero fun i hi => by rw [if_neg (hw i hi), mul_zero]

lemma blk_empty (c t : ι → X) (P : ι → Fin 2 → ZMod 2) : blk (pairU ∅ c t P) = 1 := by
  ext x y
  change pauliOp (∑ i ∈ (∅ : Finset ι), _) x y = _
  rw [Finset.sum_empty, pauliOp_zero_vec]

/-- Rearranging the sites before and after a family of controlled gates moves the gates. -/
lemma blk_conj (f g : X → X) (hfg : ∀ v, f (g v) = v) (hgf : ∀ v, g (f v) = v) (T : Finset ι) (c t dc dt : ι → X)
    (P : ι → Fin 2 → ZMod 2) (hc : ∀ i ∈ T, f (dc i) = c i) (ht : ∀ i ∈ T, f (dt i) = t i) :
    detM (fun z : X → Fin 2 => z ∘ g) * blk (pairU T dc dt P) * detM (fun z : X → Fin 2 => z ∘ f) = blk (pairU T c t P) := by
  ext x y
  rw [mul_detM_apply, Matrix.mul_apply, Finset.sum_eq_single (x ∘ f)]
  · have h1 : x = (x ∘ f) ∘ g := funext fun v => congrArg x (hfg v).symm
    rw [detM, if_pos h1, one_mul]
    change pauliOp (pairU T dc dt P (x ∘ f)) (x ∘ f) (y ∘ f) = pauliOp (pairU T c t P x) x y
    let e : X ≃ X := ⟨f, g, hgf, hfg⟩
    unfold pauliOp
    refine Fintype.prod_equiv e _ _ fun w => ?_
    have h2 : ∀ k, pairU T dc dt P (x ∘ f) (w, k) = pairU T c t P x (e w, k) := by
      intro k
      rw [pairU_apply, pairU_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h3 : (w = dt i) ↔ (e w = t i) := by
        rw [← ht i hi]
        exact ⟨fun h => congrArg f h, fun h => e.injective h⟩
      have h4 : (x ∘ f) (dc i) = x (c i) := congrArg x (hc i hi)
      rw [h4]
      congr 1
      exact if_congr h3 rfl rfl
    rw [h2, h2]
    rfl
  · intro z _ hz
    rw [detM, if_neg, zero_mul]
    intro h
    refine hz ?_
    rw [h]
    exact funext fun v => (congrArg z (hgf v)).symm
  · exact fun h => absurd (Finset.mem_univ _) h

end Blocks

section Layers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ι : Type}

/-- Controlled one-qubit Pauli gates on disjoint edges form one layer. -/
theorem Sched.pairs [Fintype ι] (c t : ι → V) (P : ι → Fin 2 → ZMod 2) (hc : Function.Injective c) (ht : Function.Injective t)
    (hct : ∀ i j, c i ≠ t j) (hadj : ∀ i, G.Adj (c i) (t i)) : Sched G 1 (blk (pairU Finset.univ c t P)) := by
  classical
  let c' : ∀ i, ↥({c i, t i} : Finset V) := fun i => ⟨c i, Finset.mem_insert_self _ _⟩
  let t' : ∀ i, ↥({c i, t i} : Finset V) := fun i => ⟨t i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hne : ∀ i, c' i ≠ t' i := fun i h => hct i i (congrArg Subtype.val h)
  let K : (i : ι) → Fin 1 → Matrix (↥({c i, t i} : Finset V) → Fin 2) (↥({c i, t i} : Finset V) → Fin 2) ℂ := fun i _ =>
    blk (pairU (Finset.univ : Finset Unit) (fun _ => c' i) (fun _ => t' i) fun _ => P i)
  have htp : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1 := fun i => by
    rw [Fin.sum_univ_one]
    exact blk_unitary (pairU_controlled _ _ _ _ fun _ _ => hne i)
  have h := Sched.gates (G := G) (fun i : ι => ({c i, t i} : Finset V)) K htp
    (fun i j hij => by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_insert.mp hv with h1 | h1 <;> rcases Finset.mem_insert.mp hv' with h2 | h2
      · exact hij (hc (h1.symm.trans h2))
      · exact hct i j (h1.symm.trans (Finset.mem_singleton.mp h2))
      · exact hct j i (h2.symm.trans (Finset.mem_singleton.mp h1))
      · exact hij (ht ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2))))
    (fun i => Or.inr ⟨c i, t i, hadj i, rfl⟩)
  refine cast (congrArg (Sched G 1) ?_) h
  ext x y
  let F : V → ℂ := fun w => pauli1 (pairU Finset.univ c t P x (w, 0)) (pairU Finset.univ c t P x (w, 1)) (x w) (y w)
  change _ = ∏ w, F w
  unfold uOp
  -- the factors of one gate
  have h1 : ∀ i, K i 0 (restrictCfg {c i, t i} x) (restrictCfg {c i, t i} y) = ∏ w ∈ ({c i, t i} : Finset V), F w := by
    intro i
    rw [← Finset.prod_coe_sort]
    change ∏ s : ↥({c i, t i} : Finset V), pauli1 _ _ (x s.1) (y s.1) = _
    refine Finset.prod_congr rfl fun s _ => ?_
    have h2 : ∀ k, pairU (Finset.univ : Finset Unit) (fun _ => c' i) (fun _ => t' i) (fun _ => P i) (restrictCfg {c i, t i} x) (s, k) =
        pairU Finset.univ c t P x (s.1, k) := by
      intro k
      rw [pairU_apply, pairU_apply, Finset.sum_eq_single i]
      · rw [Fintype.sum_unique]
        change bt (x (c i)) * _ = _
        congr 1
        exact if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        rcases Finset.mem_insert.mp s.2 with h3 | h3
        · exact hct i j (h3.symm.trans h)
        · exact hj (ht ((Finset.mem_singleton.mp h3).symm.trans h)).symm
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h2, h2]
  have h2 : ∀ w, (∀ i, w ∉ ({c i, t i} : Finset V)) → F w = if x w = y w then 1 else 0 := by
    intro w hw
    have h3 : ∀ k, pairU Finset.univ c t P x (w, k) = 0 := fun k => by
      rw [pairU_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg, mul_zero]
      rintro rfl
      exact hw i (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    change pauli1 _ _ (x w) (y w) = _
    rw [h3, h3, IntrinsicCost.pauli1_zero, Matrix.one_apply]
  by_cases h3 : ∀ w, (∀ i, w ∉ ({c i, t i} : Finset V)) → x w = y w
  · rw [if_pos h3, Finset.prod_congr rfl fun i _ => h1 i, ← Finset.prod_biUnion]
    · refine Finset.prod_subset (Finset.subset_univ _) fun w _ hw => ?_
      have h4 : ∀ i, w ∉ ({c i, t i} : Finset V) := fun i hi => hw (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
      rw [h2 w h4, if_pos (h3 w h4)]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_insert.mp hv with h1 | h1 <;> rcases Finset.mem_insert.mp hv' with h2 | h2
      · exact hij (hc (h1.symm.trans h2))
      · exact hct i j (h1.symm.trans (Finset.mem_singleton.mp h2))
      · exact hct j i (h2.symm.trans (Finset.mem_singleton.mp h1))
      · exact hij (ht ((Finset.mem_singleton.mp h1).symm.trans (Finset.mem_singleton.mp h2)))
  · rw [if_neg h3]
    push Not at h3
    obtain ⟨w, hw, hne'⟩ := h3
    exact (Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h2 w hw, if_neg hne'])).symm

/-- One batch: route to disjoint pairs of neighbors, apply the gates, and route back. -/
theorem Sched.batch {a b : ℕ} (e : Fin a × Fin b ↪ V) (he : ∀ u v, (gridGraph a b).Adj u v → G.Adj (e u) (e v)) (T : Finset ι)
    (c t dc dt : ι → Fin a × Fin b) (P : ι → Fin 2 → ZMod 2) (hc : Set.InjOn c T) (ht : Set.InjOn t T) (hct : ∀ i j, c i ≠ t j)
    (hdc : Set.InjOn dc T) (hdt : Set.InjOn dt T) (hdct : ∀ i j, dc i ≠ dt j) (hadj : ∀ i, (gridGraph a b).Adj (dc i) (dt i)) :
    Sched G (2 * (2 * b + a) + 1) (blk (pairU T (e ∘ c) (e ∘ t) P)) := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_extending (Sum.elim (fun i : ↥T => c i.1) fun i : ↥T => t i.1)
    (Sum.elim (fun i : ↥T => dc i.1) fun i : ↥T => dt i.1)
    (Function.Injective.sumElim (fun i j h => Subtype.ext (hc i.2 j.2 h)) (fun i j h => Subtype.ext (ht i.2 j.2 h)) fun i j => hct _ _)
    (Function.Injective.sumElim (fun i j h => Subtype.ext (hdc i.2 j.2 h)) (fun i j h => Subtype.ext (hdt i.2 j.2 h)) fun i j => hdct _ _)
  have hπc : ∀ i ∈ T, π.symm (dc i) = c i := fun i hi => (Equiv.symm_apply_eq π).mpr (hπ (Sum.inl ⟨i, hi⟩)).symm
  have hπt : ∀ i ∈ T, π.symm (dt i) = t i := fun i hi => (Equiv.symm_apply_eq π).mpr (hπ (Sum.inr ⟨i, hi⟩)).symm
  obtain ⟨f, hf1, hf2, hf3⟩ := (perm_route π).map (G := G) e he
  obtain ⟨g, hg1, hg2, hg3⟩ := (perm_route π.symm).map (G := G) e he
  have hfg : ∀ v, f (g v) = v := by
    intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hv
      rw [hg2, hf2]
      exact congrArg e (π.symm_apply_apply x)
    · rw [hg3 v hv, hf3 v hv]
  have hgf : ∀ v, g (f v) = v := by
    intro v
    by_cases hv : v ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hv
      rw [hf2, hg2]
      exact congrArg e (π.apply_symm_apply x)
    · rw [hf3 v hv, hg3 v hv]
  have h1 := Sched.pairs (G := G) (fun i : ↥T => e (dc i.1)) (fun i : ↥T => e (dt i.1)) (fun i => P i.1)
    (fun i j h => Subtype.ext (hdc i.2 j.2 (e.injective h))) (fun i j h => Subtype.ext (hdt i.2 j.2 (e.injective h)))
    (fun i j h => hdct _ _ (e.injective h)) (fun i => he _ _ (hadj i.1))
  have h2 : (pairU Finset.univ (fun i : ↥T => e (dc i.1)) (fun i : ↥T => e (dt i.1)) fun i => P i.1) = pairU T (e ∘ dc) (e ∘ dt) P := by
    funext x
    exact Finset.sum_coe_sort T fun i => bt (x (e (dc i))) • site (e (dt i)) (P i)
  rw [h2] at h1
  have h3 := (hf1.sched.comp h1).comp hg1.sched
  rw [← Matrix.mul_assoc, blk_conj f g hfg hgf T (e ∘ c) (e ∘ t) (e ∘ dc) (e ∘ dt) P (fun i hi => (hf2 _).trans (congrArg e (hπc i hi)))
    (fun i hi => (hf2 _).trans (congrArg e (hπt i hi)))] at h3
  exact h3.mono (by omega)

/-- **Controlled Pauli gates on any matching** of the sites of an `a × b` subgrid with `b ≥ 2`, in `3 (2 (2 b + a) + 1)` layers. -/
theorem Sched.matching {a b : ℕ} (hb : 2 ≤ b) (e : Fin a × Fin b ↪ V) (he : ∀ u v, (gridGraph a b).Adj u v → G.Adj (e u) (e v))
    (T : Finset ι) (c t : ι → Fin a × Fin b) (P : ι → Fin 2 → ZMod 2) (hc : Set.InjOn c T) (ht : Set.InjOn t T)
    (hct : ∀ i j, c i ≠ t j) : Sched G (3 * (2 * (2 * b + a) + 1)) (blk (pairU T (e ∘ c) (e ∘ t) P)) := by
  classical
  have hlt : ∀ i : ι, 2 * ((c i).2.1 / 3) + 1 < b := by
    intro i
    have := (c i).2.2
    omega
  have key : ∀ n ≤ 3, Sched G (n * (2 * (2 * b + a) + 1)) (blk (pairU (T.filter fun i => (c i).2.1 % 3 < n) (e ∘ c) (e ∘ t) P)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have h1 : (T.filter fun i => (c i).2.1 % 3 < 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ h => absurd h (Nat.not_lt_zero _)
      rw [h1, blk_empty, Nat.zero_mul]
      exact Sched.one
    | succ n ih =>
      intro hn
      have hsub : ∀ i ∈ (T.filter fun i => (c i).2.1 % 3 = n), i ∈ T := fun i hi => (Finset.mem_filter.mp hi).1
      have hcol : ∀ i ∈ (T.filter fun i => (c i).2.1 % 3 = n), ∀ j ∈ (T.filter fun i => (c i).2.1 % 3 = n), (c i).1 = (c j).1 →
          (c i).2.1 / 3 = (c j).2.1 / 3 → i = j := by
        intro i hi j hj h1 h2
        have h3 := (Finset.mem_filter.mp hi).2
        have h4 := (Finset.mem_filter.mp hj).2
        exact hc (hsub i hi) (hsub j hj) (Prod.ext h1 (Fin.ext (by omega)))
      have h1 := Sched.batch (G := G) e he (T.filter fun i => (c i).2.1 % 3 = n) c t
        (fun i => ((c i).1, ⟨2 * ((c i).2.1 / 3), by have := hlt i; omega⟩)) (fun i => ((c i).1, ⟨2 * ((c i).2.1 / 3) + 1, hlt i⟩)) P
        (fun i hi j hj h => hc (hsub i hi) (hsub j hj) h) (fun i hi j hj h => ht (hsub i hi) (hsub j hj) h) hct
        (fun i hi j hj h => by
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact hcol i hi j hj h.1 (by omega))
        (fun i hi j hj h => by
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact hcol i hi j hj h.1 (by omega))
        (fun i j h => by
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          omega)
        (fun i => grid_adj_row _ _ _ rfl)
      have h2 := (ih (by omega)).comp h1
      rw [blk_union _ _ (e ∘ c) (e ∘ t) P (fun i j h => hct i j (e.injective h))] at h2
      · have h3 : (T.filter fun i => (c i).2.1 % 3 = n) ∪ (T.filter fun i => (c i).2.1 % 3 < n) = T.filter fun i => (c i).2.1 % 3 < n + 1 := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
            · exact ⟨h, by omega⟩
            · exact ⟨h, by omega⟩
          · rintro ⟨h, h'⟩
            by_cases h4 : (c i).2.1 % 3 = n
            · exact Or.inl ⟨h, h4⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [h3] at h2
        exact h2.mono (le_of_eq (Nat.succ_mul _ _).symm)
      · intro i hi j hj h
        have h4 := ht (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 (e.injective h)
        have h5 := (Finset.mem_filter.mp hi).2
        have h6 := (Finset.mem_filter.mp hj).2
        rw [h4] at h5
        omega
  have h1 := key 3 (le_refl _)
  rw [Finset.filter_true_of_mem fun i _ => Nat.mod_lt _ (by norm_num)] at h1
  exact h1

end Layers

end C3.Fixed
