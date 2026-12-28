import C3.New.TileBatches

/-!
# Matchings of CNOT gates on the grid

Appendix E applies CNOT gates on disjoint pairs of data qubits, wherever these are placed, by nearest-neighbor operations that return every data
qubit to its site.

* `tile_matching`: when every data qubit has its own tile and each row of tiles holds at most `h` of them, a greedy coloring partitions the matching
  into at most `2 h - 1` batches of `51` layers.
* `tiles_exist`: data qubit `i` in tile `(i mod q, ⌊i / q⌋)`, with at most `⌈n / q⌉` data qubits in each row.
* `dense_matching`: permutation routing on the whole grid, `6 (2 b + a) + 1` layers, hence `18 √N + 1` on a square.  The pairs are moved to disjoint
  edges of the path that visits the sites row by row in alternating directions.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic
open C3.Fixed (Op Route)

section Matching

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V}

/-- Every family of CNOT gates on disjoint pairs of data qubits takes at most `M` layers. -/
def Matchings (G : SimpleGraph V) (pos : D ↪ V) (M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c t : ι → D), Function.Injective c → Function.Injective t → (∀ i j, c i ≠ t j) →
    Block G pos (fun _ : Unit => detM (addF c t)) M

/-- **Batches.**  If the gates carry a batch number below `K` and every batch takes at most `T` layers, all gates take at most `K T` layers. -/
theorem Block.batches {ι : Type} [Fintype ι] {c t : ι → D} (hct : ∀ i j, c i ≠ t j) (f : ι → ℕ) (K T : ℕ) (hf : ∀ i, f i < K)
    (h : ∀ k < K, Block G pos (fun _ : Unit => detM (addF (fun i : {i // f i = k} => c i.1) fun i => t i.1)) T) :
    Block G pos (fun _ : Unit => detM (addF c t)) (K * T) := by
  classical
  have key : ∀ k ≤ K, Block G pos (fun _ : Unit => detM (addF (fun i : {i // f i < k} => c i.1) fun i => t i.1)) (k * T) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_mul]
      refine Block.one () ?_
      rw [← detM_id]
      congr 1
      funext z v
      rw [addF_subtype]
      simp
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul]
      refine ((ih (by omega)).comp (h k (by omega))).map (fun _ => ()) fun _ => ?_
      rw [detM_mul]
      congr 1
      funext z v
      change addF (fun i : {i // f i = k} => c i.1) (fun i => t i.1) (addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1) z) v = _
      rw [addF_subtype, addF_subtype, addF_subtype]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => f i = k), (if t i = v then addF (fun i : {i // f i < k} => c i.1) (fun i => t i.1) z (c i) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i => f i = k), if t i = v then z (c i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [addF_other z fun j h' => hct i j.1 h'.symm]
      rw [h2, add_assoc]
      congr 1
      have h3 : Finset.univ.filter (fun i => f i < k + 1) = Finset.univ.filter (fun i => f i < k) ∪ Finset.univ.filter (fun i => f i = k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      rw [h3, Finset.sum_union]
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      omega
  refine (key K le_rfl).map id fun _ => ?_
  congr 1
  funext z v
  rw [addF_subtype]
  unfold addF
  congr 1
  exact Finset.sum_congr (Finset.filter_true_of_mem fun i _ => hf i) fun _ _ => rfl

end Matching

/-! ### Batches with disjoint rows of tiles -/

section Rows

variable {a b q h : ℕ} {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] (loc : D ↪ Fin q × Fin q) (c t : ι → D)

/-- Two pairs share a row of tiles. -/
def Share (i i' : ι) : Prop :=
  (loc (c i)).1 = (loc (c i')).1 ∨ (loc (c i)).1 = (loc (t i')).1 ∨ (loc (t i)).1 = (loc (c i')).1 ∨ (loc (t i)).1 = (loc (t i')).1

instance : DecidableRel (Share loc c t) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

variable {loc c t}

lemma Share.symm {i i' : ι} (h : Share loc c t i i') : Share loc c t i' i := by
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- **A pair shares a row with at most `2 h - 2` other pairs** when each row holds at most `h` data qubits. -/
lemma share_degree (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j)
    (hh : ∀ R, (Finset.univ.filter fun d => (loc d).1 = R).card ≤ h) (i : ι) :
    (Finset.univ.filter fun i' => i' ≠ i ∧ Share loc c t i i').card ≤ 2 * h - 2 := by
  classical
  set A := Finset.univ.filter fun d => (loc d).1 = (loc (c i)).1 with hA
  set B := Finset.univ.filter fun d => (loc d).1 = (loc (t i)).1 with hB
  have hcA : c i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have htB : t i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  -- one data qubit of each such pair in one of the two rows
  let g : ι → D := fun i' => if c i' ∈ A ∪ B then c i' else t i'
  have hg : Function.Injective g := by
    intro x y hxy
    simp only [g] at hxy
    split_ifs at hxy
    · exact hc hxy
    · exact absurd hxy (hct _ _)
    · exact absurd hxy.symm (hct _ _)
    · exact ht hxy
  have hsub : (Finset.univ.filter fun i' => i' ≠ i ∧ Share loc c t i i').image g ⊆ A.erase (c i) ∪ B.erase (t i) := by
    intro d hd
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨-, hne, hs⟩ := Finset.mem_filter.mp hi'
    rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase]
    by_cases h1 : c i' ∈ A ∪ B
    · have h2 : g i' = c i' := if_pos h1
      rw [h2]
      rcases Finset.mem_union.mp h1 with h1 | h1
      · exact Or.inl ⟨fun h' => hne (hc h'), h1⟩
      · exact Or.inr ⟨hct _ _, h1⟩
    · have h2 : g i' = t i' := if_neg h1
      rw [h2]
      rw [Finset.mem_union, not_or] at h1
      rcases hs with hs | hs | hs | hs
      · exact absurd (show c i' ∈ A from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩) h1.1
      · exact Or.inl ⟨(hct _ _).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩⟩
      · exact absurd (show c i' ∈ B from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩) h1.2
      · exact Or.inr ⟨fun h' => hne (ht h'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg] at h1
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_erase_of_mem hcA, Finset.card_erase_of_mem htB]
  have h2 : A.card ≤ h := hh _
  have h3 : B.card ≤ h := hh _
  omega

/-- **A complete matching takes at most `51 (2 h - 1)` layers.** -/
theorem tile_matching (hh : ∀ R, (Finset.univ.filter fun d => (loc d).1 = R).card ≤ h) (h0 : 0 < h) (hqa : 4 * q ≤ a) (hqb : 4 * q ≤ b)
    (pos : D ↪ Fin a × Fin b) (hpos : ∀ d, pos d = tileSite hqa hqb (loc d, (0, 0))) : Matchings (gridGraph a b) pos (51 * (2 * h - 1)) := by
  classical
  intro ι _ c t hc ht hct
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring (Share loc c t) (fun _ _ h => h.symm) (2 * h - 2) Finset.univ fun i _ => share_degree hc ht hct hh i
  rw [Nat.mul_comm]
  refine Block.batches hct f (2 * h - 1) 51 (fun i => by have := hf1 i; omega) fun k _ => ?_
  refine tile_batch (loc := loc) (fun i => hct _ _) (fun i i' hi => ?_) hqa hqb pos hpos
  have h1 : ¬ Share loc c t i.1 i'.1 := fun hs =>
    hf2 i.1 (Finset.mem_univ _) i'.1 (Finset.mem_univ _) (fun h' => hi (Subtype.ext h')) hs (i.2.trans i'.2.symm)
  unfold Share at h1
  push Not at h1
  exact h1

/-- **The placement of the paper**: data qubit `i`, indexed from zero, occupies tile `(i mod q, ⌊i / q⌋)`.  Every row of tiles holds at most
`⌈n / q⌉` data qubits. -/
theorem tiles_exist (hn : Fintype.card D ≤ q * q) :
    ∃ loc : D ↪ Fin q × Fin q, ∀ R, (Finset.univ.filter fun d => (loc d).1 = R).card ≤ ⌈(Fintype.card D : ℝ) / q⌉₊ := by
  classical
  let e := Fintype.equivFin D
  have hq : ∀ d : D, 0 < q := by
    intro d
    have h1 := (e d).isLt
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      omega
    · exact h
  let loc : D ↪ Fin q × Fin q := {
    toFun := fun d => (⟨(e d).val % q, Nat.mod_lt _ (hq d)⟩, ⟨(e d).val / q, Nat.div_lt_of_lt_mul ((e d).isLt.trans_le hn)⟩)
    inj' := by
      intro d d' h
      have h1 : (e d).val % q = (e d').val % q := congrArg (fun x : Fin q × Fin q => x.1.val) h
      have h2 : (e d).val / q = (e d').val / q := congrArg (fun x : Fin q × Fin q => x.2.val) h
      refine e.injective (Fin.ext ?_)
      rw [← Nat.div_add_mod (e d).val q, ← Nat.div_add_mod (e d').val q, h1, h2] }
  refine ⟨loc, fun R => ?_⟩
  have hsub : (Finset.univ.filter fun d => (loc d).1 = R).image (fun d => (e d).val / q) ⊆ Finset.range ⌈(Fintype.card D : ℝ) / q⌉₊ := by
    intro k hk
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range, Nat.lt_ceil]
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq d
    rw [lt_div_iff₀ hq']
    have h1 : (e d).val / q * q < Fintype.card D := (Nat.div_mul_le_self _ _).trans_lt (e d).isLt
    exact_mod_cast h1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_image_of_injOn] at h1
  · exact h1
  · intro d hd d' hd' h
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
    have h3 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).2
    refine loc.injective (Prod.ext (h2.trans h3.symm) (Fin.ext h))

end Rows

/-! ### Permutation routing -/

section Dense

variable {a b : ℕ}

/-- The path that visits all sites of the grid row by row in alternating directions. -/
def snake (k : Fin (a * b)) : Fin a × Fin b := (k.divNat, if k.divNat.val % 2 = 0 then k.modNat else k.modNat.rev)

lemma snake_injective : Function.Injective (snake (a := a) (b := b)) := by
  intro k k' h
  have h1 : k.divNat = k'.divNat := congrArg Prod.fst h
  have h2 : (if k.divNat.val % 2 = 0 then k.modNat else k.modNat.rev) = if k'.divNat.val % 2 = 0 then k'.modNat else k'.modNat.rev := congrArg Prod.snd h
  rw [← h1] at h2
  have h3 : k.modNat = k'.modNat := by
    split_ifs at h2
    · exact h2
    · exact Fin.rev_injective h2
  have h4 : k.val / b = k'.val / b := congrArg Fin.val h1
  have h5 : k.val % b = k'.val % b := congrArg Fin.val h3
  refine Fin.ext ?_
  rw [← Nat.div_add_mod k.val b, ← Nat.div_add_mod k'.val b, h4, h5]

/-- Consecutive sites of the path are nearest neighbors. -/
lemma snake_adj (k k' : Fin (a * b)) (h : k'.val = k.val + 1) : (gridGraph a b).Adj (snake k) (snake k') := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      exact absurd k.isLt (by simp)
    · exact h0
  have hm := Nat.mod_lt k.val hb
  refine gridGraph_adj_iff.mpr ?_
  by_cases h1 : k.val % b + 1 < b
  · -- inside a row
    have h2 : k'.val / b = k.val / b := by
      rw [h, Nat.add_div hb, if_neg (by rw [Nat.mod_eq_of_lt (by omega : 1 < b)]; omega), Nat.div_eq_of_lt (by omega : 1 < b), Nat.add_zero]
    have h3 : k'.val % b = k.val % b + 1 := by
      rw [h, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b), Nat.mod_eq_of_lt h1]
    have h4 : k'.divNat = k.divNat := Fin.ext h2
    refine Or.inr ⟨?_, h4.symm⟩
    unfold snake
    dsimp only
    rw [h4]
    split_ifs
    · left
      exact h3.symm
    · right
      rw [Fin.val_rev, Fin.val_rev]
      have e1 : k.modNat.val = k.val % b := rfl
      have e2 : k'.modNat.val = k.val % b + 1 := h3
      omega
  · -- from one row to the next
    have h0 : k.val % b + 1 = b := by omega
    have h2 : k'.val = b * (k.val / b + 1) := by
      have h5 := Nat.div_add_mod k.val b
      rw [Nat.mul_add, Nat.mul_one, h]
      omega
    have h3 : k'.val / b = k.val / b + 1 := by rw [h2, Nat.mul_div_cancel_left _ hb]
    have h4 : k'.val % b = 0 := by rw [h2, Nat.mul_mod_right]
    refine Or.inl ⟨Or.inl h3.symm, Fin.ext ?_⟩
    unfold snake
    dsimp only
    have e0 : k.divNat.val = k.val / b := rfl
    have e0' : k'.divNat.val = k.val / b + 1 := h3
    have e1 : k.modNat.val = k.val % b := rfl
    have e2 : k'.modNat.val = 0 := h4
    rw [e0, e0']
    split_ifs with h5 h6 h6
    · omega
    · rw [Fin.val_rev]
      omega
    · rw [Fin.val_rev]
      omega
    · omega

/-- **A matching by permutation routing.**  The two sites of each pair are moved to adjacent sites, the CNOT gates act, and the permutation is
reversed.  This needs no free site. -/
theorem dense_impl {ι : Type} [Fintype ι] (c t : ι → Fin a × Fin b) (hc : Function.Injective c) (ht : Function.Injective t) (hct : ∀ i j, c i ≠ t j) :
    Impl (gridGraph a b) (detM (addF c t)) (6 * (2 * b + a) + 1) := by
  classical
  let e := Fintype.equivFin ι
  have hcard : 2 * Fintype.card ι ≤ a * b := by
    have h1 := Fintype.card_le_of_injective _ (hc.sumElim ht hct)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  let dc : ι → Fin a × Fin b := fun i => snake ⟨2 * (e i).val, by have := (e i).isLt; omega⟩
  let dt : ι → Fin a × Fin b := fun i => snake ⟨2 * (e i).val + 1, by have := (e i).isLt; omega⟩
  have hdc : Function.Injective dc := by
    intro i j h
    have h1 := congrArg Fin.val (snake_injective h)
    exact e.injective (Fin.ext (by dsimp only at h1; omega))
  have hdt : Function.Injective dt := by
    intro i j h
    have h1 := congrArg Fin.val (snake_injective h)
    exact e.injective (Fin.ext (by dsimp only at h1; omega))
  have hdct : ∀ i j, dc i ≠ dt j := by
    intro i j h
    have h1 := congrArg Fin.val (snake_injective h)
    dsimp only at h1
    omega
  have hadj : ∀ i, (gridGraph a b).Adj (dc i) (dt i) := fun i => snake_adj _ _ rfl
  obtain ⟨π, hπ⟩ := exists_perm_extending (Sum.elim c t) (Sum.elim dc dt) (hc.sumElim ht hct) (hdc.sumElim hdt hdct)
  have hπc : ∀ i, π (c i) = dc i := fun i => hπ (Sum.inl i)
  have hπt : ∀ i, π (t i) = dt i := fun i => hπ (Sum.inr i)
  refine ((((Impl.route (C3.Fixed.perm_route π)).comp (Impl.cnots dc dt hdc hdt hdct hadj)).comp
    (Impl.route (C3.Fixed.perm_route π.symm))).mono (by omega)).congr ?_
  rw [detM_mul, detM_mul]
  congr 1
  funext z v
  change addF dc dt (z ∘ π.symm) (π v) = addF c t z v
  by_cases hv : ∃ i, t i = v
  · obtain ⟨i, rfl⟩ := hv
    rw [hπt, addF_target hdt, addF_target ht, ← hπt, ← hπc]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · push Not at hv
    rw [addF_other _ hv, addF_other]
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    · intro i h
      rw [← hπt] at h
      exact hv i (π.injective h)

/-- **A complete matching by permutation routing**, for every placement of the data qubits. -/
theorem dense_matching {D : Type} [Fintype D] [DecidableEq D] (pos : D ↪ Fin a × Fin b) : Matchings (gridGraph a b) pos (6 * (2 * b + a) + 1) := by
  intro ι _ c t hc ht hct
  refine Block.of_step (RStep.cnots ht hct (dense_impl (fun i => pos (c i)) (fun i => pos (t i)) (fun i j h => hc (pos.injective h))
    (fun i j h => ht (pos.injective h)) fun i j h => hct i j (pos.injective h)) id fun _ => ⟨1, ?_⟩)
  rw [Matrix.mul_one, one_smul]

end Dense

end C3.Slots
