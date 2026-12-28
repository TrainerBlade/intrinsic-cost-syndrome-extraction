import Mathlib
import IntrinsicCost.Circuit.Fanout
import IntrinsicCost.Routing.Batches
import IntrinsicCost.Routing.Perm

/-!
# CNOT matchings for spread-out data

The data sit at the sites `(3 r + 1, 3 k)`, one in each `3 × 3` tile.  A CNOT gate between the
data of tiles `(r, k)` and `(r', k')` is carried by a parked copy that travels in constant depth
along row `3 r`, column `3 r + 1` and row `3 r' + 2`.  These lines contain no data, and the lines
of different pairs do not meet when the pairs have different control rows and different target
rows.  Such a batch takes 75 layers (`sparse_batch`).  Greedy colouring then schedules a whole
matching in `2 h - 1` batches when every tile row holds at most `h` data (`sparse_matching`).
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {a b q : ℕ} {ι : Type} [Fintype ι]

section Batch

variable (hqa : 3 * q ≤ a) (hqb : 3 * q ≤ b) (rc kc rt kt : ι → Fin q)

/-- The site with coordinates `(x, y)`. -/
def st (x y : ℕ) (hx : x < a) (hy : y < b) : Fin a × Fin b := (⟨x, hx⟩, ⟨y, hy⟩)

lemma st_ne {x y x' y' : ℕ} {hx : x < a} {hy : y < b} {hx' : x' < a} {hy' : y' < b}
    (h : x ≠ x' ∨ y ≠ y') : (st x y hx hy : Fin a × Fin b) ≠ st x' y' hx' hy' := by
  intro h'
  simp only [st, Prod.mk.injEq, Fin.mk.injEq] at h'
  omega

lemma st_inj {x y x' y' : ℕ} {hx : x < a} {hy : y < b} {hx' : x' < a} {hy' : y' < b}
    (h : (st x y hx hy : Fin a × Fin b) = st x' y' hx' hy') : x = x' ∧ y = y' := by
  simpa only [st, Prod.mk.injEq, Fin.mk.injEq] using h

/-- The data sites: row `1` and column `0` modulo `3`. -/
def dataMod : Set (Fin a × Fin b → Fin 2) :=
  {z | ∀ v : Fin a × Fin b, ¬ (v.1.1 % 3 = 1 ∧ v.2.1 % 3 = 0) → z v = 0}

include hqa hqb in
/-- **One batch in 75 layers**: CNOT gates between data in tiles `(rc i, kc i)` and
`(rt i, kt i)` with distinct control rows and distinct target rows. -/
theorem sparse_batch (hrc : Function.Injective rc) (hrt : Function.Injective rt)
    (hct : ∀ i j, rc i ≠ rt j ∨ kc i ≠ kt j) :
    ClStep (gridGraph a b) dataMod
      (addF (fun i => st (3 * (rc i).1 + 1) (3 * (kc i).1) (by have := (rc i).2; omega)
          (by have := (kc i).2; omega))
        (fun i => st (3 * (rt i).1 + 1) (3 * (kt i).1) (by have := (rt i).2; omega)
          (by have := (kt i).2; omega))) 75 := by
  have b1 : ∀ i, (rc i).1 < q := fun i => (rc i).2
  have b2 : ∀ i, (kc i).1 < q := fun i => (kc i).2
  have b3 : ∀ i, (rt i).1 < q := fun i => (rt i).2
  have b4 : ∀ i, (kt i).1 < q := fun i => (kt i).2
  have hrc' : ∀ i j, (rc i).1 = (rc j).1 → i = j := fun i j h => hrc (Fin.ext h)
  have hrt' : ∀ i j, (rt i).1 = (rt j).1 → i = j := fun i j h => hrt (Fin.ext h)
  set cS : ι → Fin a × Fin b := fun i => st (3 * (rc i).1 + 1) (3 * (kc i).1)
    (by have := (rc i).2; omega) (by have := (kc i).2; omega) with hcS
  set tS : ι → Fin a × Fin b := fun i => st (3 * (rt i).1 + 1) (3 * (kt i).1)
    (by have := (rt i).2; omega) (by have := (kt i).2; omega) with htS
  -- the four parking sites
  let p1 : ι → Fin a × Fin b := fun i => st (3 * (rc i).1) (3 * (kc i).1)
    (by have := b1 i; omega) (by have := b2 i; omega)
  let p2 : ι → Fin a × Fin b := fun i => st (3 * (rc i).1) (3 * (rc i).1 + 1)
    (by have := b1 i; omega) (by have := b1 i; omega)
  let p3 : ι → Fin a × Fin b := fun i => st (3 * (rt i).1 + 2) (3 * (rc i).1 + 1)
    (by have := b3 i; omega) (by have := b1 i; omega)
  let p4 : ι → Fin a × Fin b := fun i => st (3 * (rt i).1 + 2) (3 * (kt i).1)
    (by have := b3 i; omega) (by have := b4 i; omega)
  have i_c : Function.Injective cS := fun i j h => hrc' i j (by have := (st_inj h).1; omega)
  have i_t : Function.Injective tS := fun i j h => hrt' i j (by have := (st_inj h).1; omega)
  have i_1 : Function.Injective p1 := fun i j h => hrc' i j (by have := (st_inj h).1; omega)
  have i_2 : Function.Injective p2 := fun i j h => hrc' i j (by have := (st_inj h).1; omega)
  have i_3 : Function.Injective p3 := fun i j h => hrt' i j (by have := (st_inj h).1; omega)
  have i_4 : Function.Injective p4 := fun i j h => hrt' i j (by have := (st_inj h).1; omega)
  have n_ct : ∀ i j, cS i ≠ tS j := by
    intro i j h
    have h1 := st_inj h
    rcases hct i j with h2 | h2
    · exact h2 (Fin.ext (by omega))
    · exact h2 (Fin.ext (by omega))
  have n_c1 : ∀ i j, cS i ≠ p1 j := fun i j => st_ne (by omega)
  have n_1t : ∀ i j, p1 i ≠ tS j := fun i j => st_ne (by omega)
  have n_12 : ∀ i j, p1 i ≠ p2 j := fun i j => st_ne (by omega)
  have n_2t : ∀ i j, p2 i ≠ tS j := fun i j => st_ne (by omega)
  have n_23 : ∀ i j, p2 i ≠ p3 j := fun i j => st_ne (by omega)
  have n_3t : ∀ i j, p3 i ≠ tS j := fun i j => st_ne (by omega)
  have n_34 : ∀ i j, p3 i ≠ p4 j := fun i j => st_ne (by omega)
  have n_4t : ∀ i j, p4 i ≠ tS j := fun i j => st_ne (by omega)
  -- the last step: CNOT from the fourth parking site
  have s0 : ClStep (gridGraph a b) Set.univ (addF p4 tS) 1 :=
    ClStep.cnots p4 tS i_4 i_t n_4t fun i => (grid_adj_col _ _ _ rfl).symm
  -- along the target row
  let φ1 : ι × Fin b → Fin a × Fin b := fun x =>
    (⟨3 * (rt x.1).1 + 2, by have := b3 x.1; omega⟩, x.2)
  have hφ1 : Function.Injective φ1 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [φ1, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (hrt' i j (by omega)) h.2
  have l1 := line_cnot (G := gridGraph a b) φ1 hφ1 (fun i k k' h => grid_adj_row _ k k' h)
    (fun i => ⟨3 * (rc i).1 + 1, by have := b1 i; omega⟩)
    (fun i => ⟨3 * (kt i).1, by have := b4 i; omega⟩)
    (fun i h => by simp only [Fin.mk.injEq] at h; omega)
  let Z3 : Set (Fin a × Fin b → Fin 2) := {z | ∀ v, v.1.1 % 3 = 2 → (∀ i, v ≠ p3 i) → z v = 0}
  have in1 : ∀ i (k : Fin b), Btw (3 * (rc i).1 + 1) k (3 * (kt i).1) →
      (∀ j, φ1 (i, k) ≠ p3 j) ∧ (∀ j, φ1 (i, k) ≠ p4 j) := by
    intro i k hk
    constructor
    · intro j h
      simp only [φ1, p3, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrt' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
    · intro j h
      simp only [φ1, p4, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrt' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
  have s1 : ClStep (gridGraph a b) Z3 (addF p3 tS) (12 + 1 + 12) := by
    refine conj_copy (p := p4) i_4 i_t n_34 n_4t n_3t ?_ l1 s0 ?_ (fun _ _ => Set.mem_univ _) ?_
    · intro z hz i
      exact hz _ (by simp only [p4, st]; omega) fun j h => n_34 j i h.symm
    · intro z hz i k hk
      exact hz _ (by simp only [φ1]; omega) (in1 i k hk).1
    · intro z hz i k hk
      rw [addF_other _ fun j h => ?_, addF_other _ fun j h => (in1 i k hk).2 j h.symm]
      · exact hz _ (by simp only [φ1]; omega) (in1 i k hk).1
      · simp only [φ1, htS, st, Prod.mk.injEq, Fin.ext_iff] at h
        omega
  -- along the routing column
  let φ2 : ι × Fin a → Fin a × Fin b := fun x =>
    (x.2, ⟨3 * (rc x.1).1 + 1, by have := b1 x.1; omega⟩)
  have hφ2 : Function.Injective φ2 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [φ2, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (hrc' i j (by omega)) h.1
  have l2 := line_cnot (G := gridGraph a b) φ2 hφ2 (fun i k k' h => grid_adj_col _ k k' h)
    (fun i => ⟨3 * (rc i).1, by have := b1 i; omega⟩)
    (fun i => ⟨3 * (rt i).1 + 2, by have := b3 i; omega⟩)
    (fun i h => by simp only [Fin.mk.injEq] at h; omega)
  let Z2 : Set (Fin a × Fin b → Fin 2) :=
    {z | (∀ v, v.2.1 % 3 = 1 → (∀ i, v ≠ p2 i) → z v = 0) ∧ ∀ v, v.1.1 % 3 = 2 → z v = 0}
  have in2 : ∀ i (k : Fin a), Btw (3 * (rc i).1) k (3 * (rt i).1 + 2) →
      (∀ j, φ2 (i, k) ≠ p2 j) ∧ (∀ j, φ2 (i, k) ≠ p3 j) := by
    intro i k hk
    constructor
    · intro j h
      simp only [φ2, p2, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrc' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
    · intro j h
      simp only [φ2, p3, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrc' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
  have s2 : ClStep (gridGraph a b) Z2 (addF p2 tS) (12 + (12 + 1 + 12) + 12) := by
    refine conj_copy (p := p3) i_3 i_t n_23 n_3t n_2t ?_ l2 s1 ?_ ?_ ?_
    · intro z hz i
      exact hz.2 _ (by simp only [p3, st]; omega)
    · intro z hz i k hk
      exact hz.1 _ (by simp only [φ2]; omega) (in2 i k hk).1
    · intro z hz v hv hv'
      rw [addF_other _ fun i h => hv' i h.symm]
      exact hz.2 v hv
    · intro z hz i k hk
      rw [addF_other _ fun j h => ?_, addF_other _ fun j h => (in2 i k hk).2 j h.symm]
      · exact hz.1 _ (by simp only [φ2]; omega) (in2 i k hk).1
      · simp only [φ2, htS, st, Prod.mk.injEq, Fin.ext_iff] at h
        omega
  -- along the control row
  let φ3 : ι × Fin b → Fin a × Fin b := fun x =>
    (⟨3 * (rc x.1).1, by have := b1 x.1; omega⟩, x.2)
  have hφ3 : Function.Injective φ3 := by
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    simp only [φ3, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (hrc' i j (by omega)) h.2
  have l3 := line_cnot (G := gridGraph a b) φ3 hφ3 (fun i k k' h => grid_adj_row _ k k' h)
    (fun i => ⟨3 * (kc i).1, by have := b2 i; omega⟩)
    (fun i => ⟨3 * (rc i).1 + 1, by have := b1 i; omega⟩)
    (fun i h => by simp only [Fin.mk.injEq] at h; omega)
  let Z1 : Set (Fin a × Fin b → Fin 2) :=
    {z | (∀ v, v.1.1 % 3 = 0 → (∀ i, v ≠ p1 i) → z v = 0) ∧ (∀ v, v.2.1 % 3 = 1 → z v = 0) ∧
      ∀ v, v.1.1 % 3 = 2 → z v = 0}
  have in3 : ∀ i (k : Fin b), Btw (3 * (kc i).1) k (3 * (rc i).1 + 1) →
      (∀ j, φ3 (i, k) ≠ p1 j) ∧ (∀ j, φ3 (i, k) ≠ p2 j) := by
    intro i k hk
    constructor
    · intro j h
      simp only [φ3, p1, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrc' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
    · intro j h
      simp only [φ3, p2, st, Prod.mk.injEq, Fin.ext_iff] at h
      have h1 := hrc' i j (by omega)
      subst h1
      simp only [Btw] at hk
      omega
  have s3 : ClStep (gridGraph a b) Z1 (addF p1 tS) (12 + (12 + (12 + 1 + 12) + 12) + 12) := by
    refine conj_copy (p := p2) i_2 i_t n_12 n_2t n_1t ?_ l3 s2 ?_ ?_ ?_
    · intro z hz i
      exact hz.2.1 _ (by simp only [p2, st]; omega)
    · intro z hz i k hk
      exact hz.1 _ (by simp only [φ3]; omega) (in3 i k hk).1
    · intro z hz
      constructor
      · intro v hv hv'
        rw [addF_other _ fun i h => hv' i h.symm]
        exact hz.2.1 v hv
      · intro v hv
        rw [addF_other _ fun i h => ?_]
        · exact hz.2.2 v hv
        · rw [← h] at hv
          simp only [p2, st] at hv
          omega
    · intro z hz i k hk
      rw [addF_other _ fun j h => ?_, addF_other _ fun j h => (in3 i k hk).2 j h.symm]
      · exact hz.1 _ (by simp only [φ3]; omega) (in3 i k hk).1
      · simp only [φ3, htS, st, Prod.mk.injEq, Fin.ext_iff] at h
        omega
  -- the first step: copy each control to the row below
  have s4 : ClStep (gridGraph a b) Set.univ (addF cS p1) 1 :=
    ClStep.cnots cS p1 i_c i_1 n_c1 fun i => (grid_adj_col _ _ _ rfl).symm
  refine conj_copy (p := p1) (T₁ := 1) i_1 i_t n_c1 n_1t n_ct ?_ s4 s3
    (fun _ _ => Set.mem_univ _) ?_ (fun _ _ => Set.mem_univ _)
  · intro z hz i
    exact hz _ (by simp only [p1, st]; omega)
  · intro z hz
    refine ⟨fun v hv hv' => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [addF_other _ fun i h => hv' i h.symm]
      exact hz v (by omega)
    · rw [addF_other _ fun i h => ?_]
      · exact hz v (by omega)
      · rw [← h] at hv
        simp only [p1, st] at hv
        omega
    · rw [addF_other _ fun i h => ?_]
      · exact hz v (by omega)
      · rw [← h] at hv
        simp only [p1, st] at hv
        omega

end Batch

/-- **CNOT matchings on spread-out data.**  Datum `d` sits at `(3 R d + 1, 3 K d)` and every tile
row holds at most `h` data; then every matching takes at most `(2 (h - 1) + 1) * 75` layers. -/
theorem sparse_matching {D : Type} [Fintype D] [DecidableEq D] (hqa : 3 * q ≤ a)
    (hqb : 3 * q ≤ b) (R K : D → Fin q) (hRK : ∀ d d', R d = R d' → K d = K d' → d = d') (h : ℕ)
    (hh : ∀ r, (Finset.univ.filter fun d => R d = r).card ≤ h)
    (c t : ι → D) (hc : Function.Injective c) (ht : Function.Injective t)
    (hct : ∀ i j, c i ≠ t j) :
    ClStep (gridGraph a b) dataMod
      (addF (fun i => st (3 * (R (c i)).1 + 1) (3 * (K (c i)).1) (by have := (R (c i)).2; omega)
          (by have := (K (c i)).2; omega))
        (fun i => st (3 * (R (t i)).1 + 1) (3 * (K (t i)).1) (by have := (R (t i)).2; omega)
          (by have := (K (t i)).2; omega)))
      ((2 * (h - 1) + 1) * 75) := by
  classical
  -- conflicts between pairs
  let rel : ι → ι → Prop := fun i j => R (c i) = R (c j) ∨ R (t i) = R (t j)
  have hdeg : ∀ (g : ι → D), Function.Injective g → ∀ i,
      (Finset.univ.filter fun j => j ≠ i ∧ R (g i) = R (g j)).card ≤ h - 1 := by
    intro g hg i
    have h1 : (Finset.univ.filter fun j => j ≠ i ∧ R (g i) = R (g j)) =
        (Finset.univ.filter fun j => R (g j) = R (g i)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
    rw [h1, Finset.card_erase_of_mem (by simp)]
    refine Nat.sub_le_sub_right (le_trans ?_ (hh (R (g i)))) 1
    refine Finset.card_le_card_of_injOn g ?_ hg.injOn
    intro j hj
    simpa using hj
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring rel (fun i j hij => hij.imp Eq.symm Eq.symm)
    (2 * (h - 1)) Finset.univ (by
      intro i _
      have hsub : (Finset.univ.filter fun j => j ≠ i ∧ rel i j) ⊆
          (Finset.univ.filter fun j => j ≠ i ∧ R (c i) = R (c j)) ∪
            (Finset.univ.filter fun j => j ≠ i ∧ R (t i) = R (t j)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, rel] at hj ⊢
        tauto
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 := hdeg c hc i
      have h2 := hdeg t ht i
      omega)
  refine batches (f := f) ?_ _ 75 (fun i => Nat.lt_succ_of_le (hf1 i)) ?_ fun k _ => ?_
  · intro i j h'
    have h1 := st_inj h'
    exact hct i j (hRK _ _ (Fin.ext (by omega)) (Fin.ext (by omega)))
  · intro z hz s v hv
    simp only []
    rw [hz v hv, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [if_neg]
    intro h'
    apply hv
    rw [← h']
    simp only [st]
    omega
  · refine sparse_batch hqa hqb (fun i : {i // f i = k} => R (c i.1)) (fun i => K (c i.1))
      (fun i => R (t i.1)) (fun i => K (t i.1)) ?_ ?_ ?_
    · intro i j hij
      by_contra hne
      exact hf2 i.1 (Finset.mem_univ _) j.1 (Finset.mem_univ _) (fun h' => hne (Subtype.ext h'))
        (Or.inl hij) (i.2.trans j.2.symm)
    · intro i j hij
      by_contra hne
      exact hf2 i.1 (Finset.mem_univ _) j.1 (Finset.mem_univ _) (fun h' => hne (Subtype.ext h'))
        (Or.inr hij) (i.2.trans j.2.symm)
    · intro i j
      by_contra hcon
      push Not at hcon
      exact hct _ _ (hRK _ _ hcon.1 hcon.2)

end IntrinsicCost
