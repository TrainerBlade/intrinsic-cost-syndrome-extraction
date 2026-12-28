import C3.New.InterleavedCounts
import C3.New.TableCodes

/-!
# Seven layers for the bivariate bicycle codes

`bicycle_seven`: let `A` and `B` be two lists of three elements of a finite abelian group such that the
nine products of an element of `A` and an element of `B` are distinct.  Then every balanced interleaved
schedule for the checks of the bicycle code of `A` and `B` has at least seven layers of CNOT gates.

The proof is a weighted count.  An `X` check `g` and the `Z` check `g A_i B_j` have exactly two common
data qubits.  The four gates of this square have times `a, b` (at the `X` check) and `c, d` (at the `Z`
check).  If there are only six layers, every check and every data qubit is busy in all six layers, three
times with a gate of an element of `A` and three times with a gate of an element of `B`.  The two weight
tables `wF` and `wG` have a nonnegative sum over every partition of the six layers into two triples, but
the four weights of every balanced square have a sum of at most `-1`.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### The weights -/

/-- The weights at a check. -/
def wF : Fin 6 → Fin 6 → ℤ :=
  ![![0, -3, -3, 4, 2, 0], ![-3, 0, -3, 4, 2, 0], ![-3, -3, 0, 4, 2, 0],
    ![4, 4, 4, 0, 0, -2], ![2, 2, 2, 0, 0, -4], ![0, 0, 0, -2, -4, 0]]

/-- The weights at a data qubit. -/
def wG : Fin 6 → Fin 6 → ℤ :=
  ![![0, -2, -2, 0, 2, 4], ![-2, 0, -2, 0, 2, 4], ![-2, -2, 0, 0, 2, 4],
    ![0, 0, 0, 0, -5, -3], ![2, 2, 2, -5, 0, -1], ![4, 4, 4, -3, -1, 0]]

/-- The weights of a balanced square. -/
lemma square_neg : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → c ≠ d → b ≠ d → (a < c ↔ b < d) →
    wF a b + wF d c + wG a c + wG d b ≤ -1 := by decide +kernel

/-- The weights of a partition of the layers. -/
lemma split_nonneg : ∀ s : Finset (Fin 6), s.card = 3 →
    0 ≤ ∑ a ∈ s, ∑ b ∈ sᶜ, wF a b ∧ 0 ≤ ∑ a ∈ s, ∑ b ∈ sᶜ, wG a b := by decide +kernel

lemma split_sum (w : Fin 6 → Fin 6 → ℤ)
    (hw : ∀ s : Finset (Fin 6), s.card = 3 → 0 ≤ ∑ a ∈ s, ∑ b ∈ sᶜ, w a b) (u v : Fin 3 → Fin 6)
    (hu : Function.Injective u) (hv : Function.Injective v) (h : ∀ i j, u i ≠ v j) :
    0 ≤ ∑ i, ∑ j, w (u i) (v j) := by
  have h1 : (Finset.univ.image u).card = 3 := by
    rw [Finset.card_image_of_injective _ hu]; rfl
  have h2 : (Finset.univ.image v).card = 3 := by
    rw [Finset.card_image_of_injective _ hv]; rfl
  have h3 : (Finset.univ.image u)ᶜ = Finset.univ.image v := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_compl, Finset.mem_image]
      rintro ⟨i, -, h4⟩
      exact h i j h4
    · rw [Finset.card_compl, h1, h2]; rfl
  have h4 := hw _ h1
  rw [h3, Finset.sum_image fun _ _ _ _ h => hu h] at h4
  refine h4.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_image fun _ _ _ _ h => hv h]

section Group

variable {M : Type} [AddCommGroup M] [Fintype M]

/-- Six layers do not suffice, in terms of the times of the gates. -/
lemma no_six (A B : Fin 3 → M) (xl xr zl zr : M → Fin 3 → Fin 6)
    (hx : ∀ g, Function.Injective (xl g) ∧ Function.Injective (xr g) ∧ ∀ i j, xl g i ≠ xr g j)
    (hz : ∀ h, Function.Injective (zr h) ∧ Function.Injective (zl h) ∧ ∀ i j, zr h i ≠ zl h j)
    (hl : ∀ q, (Function.Injective fun i => xl (q - A i) i) ∧ (Function.Injective fun j => zl (q + B j) j) ∧
      ∀ i j, xl (q - A i) i ≠ zl (q + B j) j)
    (hr : ∀ q, (Function.Injective fun i => zr (q + A i) i) ∧ (Function.Injective fun j => xr (q - B j) j) ∧
      ∀ i j, zr (q + A i) i ≠ xr (q - B j) j)
    (hb : ∀ g i j, xl g i < zl (g + A i + B j) j ↔ xr g j < zr (g + A i + B j) i) : False := by
  have h1 : 0 ≤ ∑ g : M, ∑ i, ∑ j, wF (xl g i) (xr g j) := Finset.sum_nonneg fun g _ =>
    split_sum wF (fun s hs => (split_nonneg s hs).1) _ _ (hx g).1 (hx g).2.1 (hx g).2.2
  have h2 : 0 ≤ ∑ h : M, ∑ i, ∑ j, wF (zr h i) (zl h j) := Finset.sum_nonneg fun h _ =>
    split_sum wF (fun s hs => (split_nonneg s hs).1) _ _ (hz h).1 (hz h).2.1 (hz h).2.2
  have h3 : 0 ≤ ∑ q : M, ∑ i, ∑ j, wG (xl (q - A i) i) (zl (q + B j) j) := Finset.sum_nonneg fun q _ =>
    split_sum wG (fun s hs => (split_nonneg s hs).2) _ _ (hl q).1 (hl q).2.1 (hl q).2.2
  have h4 : 0 ≤ ∑ q : M, ∑ i, ∑ j, wG (zr (q + A i) i) (xr (q - B j) j) := Finset.sum_nonneg fun q _ =>
    split_sum wG (fun s hs => (split_nonneg s hs).2) _ _ (hr q).1 (hr q).2.1 (hr q).2.2
  have swap : ∀ f : M → Fin 3 → Fin 3 → ℤ, ∑ g, ∑ i, ∑ j, f g i j = ∑ i, ∑ j, ∑ g, f g i j := by
    intro f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have e2 : ∑ h : M, ∑ i, ∑ j, wF (zr h i) (zl h j) =
      ∑ g : M, ∑ i, ∑ j, wF (zr (g + A i + B j) i) (zl (g + A i + B j) j) := by
    rw [swap, swap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (A i + B j)) _ _ fun g => by
      simp [add_assoc]).symm
  have e3 : ∑ q : M, ∑ i, ∑ j, wG (xl (q - A i) i) (zl (q + B j) j) =
      ∑ g : M, ∑ i, ∑ j, wG (xl g i) (zl (g + A i + B j) j) := by
    rw [swap, swap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (A i)) _ _ fun g => by simp).symm
  have e4 : ∑ q : M, ∑ i, ∑ j, wG (zr (q + A i) i) (xr (q - B j) j) =
      ∑ g : M, ∑ i, ∑ j, wG (zr (g + A i + B j) i) (xr g j) := by
    rw [swap, swap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (Fintype.sum_equiv (Equiv.addRight (B j)) _ _ fun g => by
      simp [add_right_comm]).symm
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  have h5 : ∑ g : M, ∑ i, ∑ j, (wF (xl g i) (xr g j) + wF (zr (g + A i + B j) i) (zl (g + A i + B j) j) +
      wG (xl g i) (zl (g + A i + B j) j) + wG (zr (g + A i + B j) i) (xr g j)) ≤
      ∑ _g : M, ∑ _i : Fin 3, ∑ _j : Fin 3, (-1 : ℤ) := by
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    refine square_neg _ _ _ _ ((hx g).2.2 i j) ?_ ((hz _).2.2 i j).symm ?_ (hb g i j)
    · have := (hl (g + A i)).2.2 i j
      rwa [add_sub_cancel_right] at this
    · have := (hr (g + B j)).2.2 i j
      rw [add_sub_cancel_right, add_right_comm] at this
      exact this.symm
  simp only [Finset.sum_add_distrib] at h5
  have h6 : ∑ _g : M, ∑ _i : Fin 3, ∑ _j : Fin 3, (-1 : ℤ) = -9 * Fintype.card M := by
    simp
    ring
  have h7 : 0 < Fintype.card M := Fintype.card_pos
  rw [h6] at h5
  have : (0 : ℤ) < Fintype.card M := by exact_mod_cast h7
  linarith

/-- **The checks of the bicycle code** of two triples `A` and `B`: the `X` check `g` acts on the left
data qubits `g A_i` and on the right data qubits `g B_j`, and the `Z` check `h` acts on the left data qubits
`h B_j⁻¹` and on the right data qubits `h A_i⁻¹`. -/
def Inc (A B : Fin 3 → M) : M ⊕ M → M ⊕ M → Prop
  | Sum.inl g, Sum.inl q => ∃ i, q = g + A i
  | Sum.inl g, Sum.inr q => ∃ j, q = g + B j
  | Sum.inr h, Sum.inl q => ∃ j, h = q + B j
  | Sum.inr h, Sum.inr q => ∃ i, h = q + A i

/-- **At least seven layers.**  `A` and `B` list three elements each of a finite abelian group, with nine
distinct products.  Every balanced schedule with one gate for every check and every data qubit of the check
has at least seven layers. -/
theorem bicycle_seven [DecidableEq M] (A B : Fin 3 → M)
    (hAB : Function.Injective fun p : Fin 3 × Fin 3 => A p.1 + B p.2) {r T : ℕ}
    {H : Fin r → M ⊕ M → ZMod 2} {kind : Fin r → Bool} (e : Fin r ≃ M ⊕ M)
    (hk : ∀ j, kind j = (e j).isRight) (hH : ∀ j q, H j q ≠ 0 ↔ Inc A B (e j) q)
    (S : Schedule H T) (hS : S.Balanced kind) : 7 ≤ T := by
  let x : M → Fin r := fun g => e.symm (Sum.inl g)
  let z : M → Fin r := fun g => e.symm (Sum.inr g)
  have hx : Function.Injective x := fun g g' h => Sum.inl_injective (e.symm.injective h)
  have hz : Function.Injective z := fun g g' h => Sum.inr_injective (e.symm.injective h)
  have hkx : ∀ g, kind (x g) = false := fun g => by
    rw [hk]; change (e (e.symm _)).isRight = _; rw [e.apply_symm_apply]; rfl
  have hkz : ∀ g, kind (z g) = true := fun g => by
    rw [hk]; change (e (e.symm _)).isRight = _; rw [e.apply_symm_apply]; rfl
  have hxl : ∀ g q, H (x g) (Sum.inl q) ≠ 0 ↔ ∃ i, q = g + A i := fun g q => by
    rw [hH]; change Inc A B (e (e.symm _)) _ ↔ _; rw [e.apply_symm_apply]; rfl
  have hxr : ∀ g q, H (x g) (Sum.inr q) ≠ 0 ↔ ∃ j, q = g + B j := fun g q => by
    rw [hH]; change Inc A B (e (e.symm _)) _ ↔ _; rw [e.apply_symm_apply]; rfl
  have hzl : ∀ h q, H (z h) (Sum.inl q) ≠ 0 ↔ ∃ j, h = q + B j := fun h q => by
    rw [hH]; change Inc A B (e (e.symm _)) _ ↔ _; rw [e.apply_symm_apply]; rfl
  have hzr : ∀ h q, H (z h) (Sum.inr q) ≠ 0 ↔ ∃ i, h = q + A i := fun h q => by
    rw [hH]; change Inc A B (e (e.symm _)) _ ↔ _; rw [e.apply_symm_apply]; rfl
  by_contra hT
  have hT6 : T ≤ 6 := by omega
  have hA : Function.Injective A := fun i i' h => by
    have := @hAB (i, 0) (i', 0) (by simp [h])
    exact congrArg Prod.fst this
  have hB : Function.Injective B := fun j j' h => by
    have := @hAB (0, j) (0, j') (by simp [h])
    exact congrArg Prod.snd this
  have hc : Function.Injective (Fin.castLE hT6) := Fin.castLE_injective hT6
  have hzx : ∀ g h, x g ≠ z h := fun g h h' => by
    have := hkx g
    rw [h', hkz h] at this
    exact absurd this (by simp)
  have axl : ∀ g i, H (x g) (Sum.inl (g + A i)) ≠ 0 := fun g i => (hxl _ _).mpr ⟨i, rfl⟩
  have axr : ∀ g j, H (x g) (Sum.inr (g + B j)) ≠ 0 := fun g j => (hxr _ _).mpr ⟨j, rfl⟩
  have azl : ∀ h j, H (z h) (Sum.inl (h - B j)) ≠ 0 := fun h j => (hzl _ _).mpr ⟨j, by simp⟩
  have azr : ∀ h i, H (z h) (Sum.inr (h - A i)) ≠ 0 := fun h i => (hzr _ _).mpr ⟨i, by simp⟩
  refine no_six A B (fun g i => Fin.castLE hT6 (S.time (x g) (Sum.inl (g + A i))))
    (fun g j => Fin.castLE hT6 (S.time (x g) (Sum.inr (g + B j))))
    (fun h j => Fin.castLE hT6 (S.time (z h) (Sum.inl (h - B j))))
    (fun h i => Fin.castLE hT6 (S.time (z h) (Sum.inr (h - A i)))) ?_ ?_ ?_ ?_ ?_
  · refine fun g => ⟨fun i i' h => ?_, fun j j' h => ?_, fun i j h => ?_⟩
    · have := S.check_inj _ _ _ (axl g i) (axl g i') (hc h)
      exact hA (add_left_cancel (Sum.inl_injective this))
    · have := S.check_inj _ _ _ (axr g j) (axr g j') (hc h)
      exact hB (add_left_cancel (Sum.inr_injective this))
    · have := S.check_inj _ _ _ (axl g i) (axr g j) (hc h)
      cases this
  · refine fun h => ⟨fun i i' h' => ?_, fun j j' h' => ?_, fun i j h' => ?_⟩
    · have := S.check_inj _ _ _ (azr h i) (azr h i') (hc h')
      exact hA (sub_right_injective (Sum.inr_injective this))
    · have := S.check_inj _ _ _ (azl h j) (azl h j') (hc h')
      exact hB (sub_right_injective (Sum.inl_injective this))
    · have := S.check_inj _ _ _ (azr h i) (azl h j) (hc h')
      cases this
  · refine fun q => ⟨fun i i' h => ?_, fun j j' h => ?_, fun i j h => ?_⟩
    · have h1 := hc h
      simp only [sub_add_cancel] at h1
      have h2 := axl (q - A i) i
      have h3 := axl (q - A i') i'
      rw [sub_add_cancel] at h2 h3
      exact hA (sub_right_injective (hx (S.data_inj _ _ _ h2 h3 h1)))
    · have h1 := hc h
      simp only [add_sub_cancel_right] at h1
      have h2 := azl (q + B j) j
      have h3 := azl (q + B j') j'
      rw [add_sub_cancel_right] at h2 h3
      exact hB (add_left_cancel (hz (S.data_inj _ _ _ h2 h3 h1)))
    · have h1 := hc h
      simp only [add_sub_cancel_right, sub_add_cancel] at h1
      have h2 := axl (q - A i) i
      have h3 := azl (q + B j) j
      rw [sub_add_cancel] at h2
      rw [add_sub_cancel_right] at h3
      exact hzx _ _ (S.data_inj _ _ _ h2 h3 h1)
  · refine fun q => ⟨fun i i' h => ?_, fun j j' h => ?_, fun i j h => ?_⟩
    · have h1 := hc h
      simp only [add_sub_cancel_right] at h1
      have h2 := azr (q + A i) i
      have h3 := azr (q + A i') i'
      rw [add_sub_cancel_right] at h2 h3
      exact hA (add_left_cancel (hz (S.data_inj _ _ _ h2 h3 h1)))
    · have h1 := hc h
      simp only [sub_add_cancel] at h1
      have h2 := axr (q - B j) j
      have h3 := axr (q - B j') j'
      rw [sub_add_cancel] at h2 h3
      exact hB (sub_right_injective (hx (S.data_inj _ _ _ h2 h3 h1)))
    · have h1 := hc h
      simp only [add_sub_cancel_right, sub_add_cancel] at h1
      have h2 := azr (q + A i) i
      have h3 := axr (q - B j) j
      rw [add_sub_cancel_right] at h2
      rw [sub_add_cancel] at h3
      exact hzx _ _ (S.data_inj _ _ _ h3 h2 h1.symm)
  · intro g i j
    have e1 : g + A i + B j - B j = g + A i := add_sub_cancel_right _ _
    have e2 : g + A i + B j - A i = g + B j := by rw [add_right_comm, add_sub_cancel_right]
    simp only [e1, e2, Fin.castLE_lt_castLE_iff]
    have h1 := hS _ _ (hkx g) (hkz (g + A i + B j))
    have h2 : (Finset.univ.filter fun q => H (x g) q ≠ 0 ∧ H (z (g + A i + B j)) q ≠ 0 ∧
        S.time (x g) q < S.time (z (g + A i + B j)) q) =
        ({Sum.inl (g + A i), Sum.inr (g + B j)} : Finset (M ⊕ M)).filter fun q =>
          S.time (x g) q < S.time (z (g + A i + B j)) q := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h3, h4, h5⟩
        refine ⟨?_, h5⟩
        rcases q with q | q
        · obtain ⟨i', rfl⟩ := (hxl _ _).mp h3
          obtain ⟨j', h6⟩ := (hzl _ _).mp h4
          rw [add_assoc, add_assoc] at h6
          have := @hAB (i, j) (i', j') (add_left_cancel h6)
          rw [show i' = i from (congrArg Prod.fst this).symm]
          exact Or.inl rfl
        · obtain ⟨j', rfl⟩ := (hxr _ _).mp h3
          obtain ⟨i', h6⟩ := (hzr _ _).mp h4
          rw [add_right_comm g (B j'), add_assoc, add_assoc] at h6
          have := @hAB (i, j) (i', j') (add_left_cancel h6)
          rw [show j' = j from (congrArg Prod.snd this).symm]
          exact Or.inr rfl
      · rintro ⟨h3, h5⟩
        refine ⟨?_, ?_, h5⟩
        · rcases h3 with rfl | rfl
          · exact axl g i
          · exact axr g j
        · rcases h3 with rfl | rfl
          · exact (hzl _ _).mpr ⟨j, rfl⟩
          · exact (hzr _ _).mpr ⟨i, by rw [add_right_comm]⟩
    unfold Schedule.early at h1
    rw [h2, Finset.filter_insert, Finset.filter_singleton] at h1
    by_cases c1 : S.time (x g) (Sum.inl (g + A i)) < S.time (z (g + A i + B j)) (Sum.inl (g + A i)) <;>
      by_cases c2 : S.time (x g) (Sum.inr (g + B j)) < S.time (z (g + A i + B j)) (Sum.inr (g + B j))
    · exact iff_of_true c1 c2
    · rw [if_pos c1, if_neg c2] at h1
      simp at h1
    · rw [if_neg c1, if_pos c2] at h1
      simp at h1
    · exact iff_of_false c1 c2

/-! ### Seven layers suffice -/

/-- The position of an element in a triple. -/
def idx [DecidableEq M] (A : Fin 3 → M) (d : M) : Fin 3 := if d = A 0 then 0 else if d = A 1 then 1 else 2

omit [AddCommGroup M] [Fintype M] in
lemma idx_eq [DecidableEq M] {A : Fin 3 → M} (hA : Function.Injective A) (i : Fin 3) : idx A (A i) = i := by
  unfold idx
  fin_cases i
  · simp
  · have h1 : A 1 ≠ A 0 := fun h => absurd (hA h) (by decide)
    simp [h1]
  · have h1 : A 2 ≠ A 0 := fun h => absurd (hA h) (by decide)
    have h2 : A 2 ≠ A 1 := fun h => absurd (hA h) (by decide)
    simp [h1, h2]

/-- The published layers of the gates at an `X` check. -/
def pXl : Fin 3 → Fin 7 := ![5, 1, 6]
/-- The published layers of the gates at an `X` check on the right data qubits. -/
def pXr : Fin 3 → Fin 7 := ![3, 2, 4]
/-- The published layers of the gates at a `Z` check on the left data qubits. -/
def pZl : Fin 3 → Fin 7 := ![2, 3, 4]
/-- The published layers of the gates at a `Z` check on the right data qubits. -/
def pZr : Fin 3 → Fin 7 := ![0, 5, 1]

/-- The layer of the gate of a check and a data qubit in the published schedule. -/
def pTime [DecidableEq M] (A B : Fin 3 → M) : M ⊕ M → M ⊕ M → Fin 7
  | Sum.inl g, Sum.inl q => pXl (idx A (q - g))
  | Sum.inl g, Sum.inr q => pXr (idx B (q - g))
  | Sum.inr h, Sum.inl q => pZl (idx B (h - q))
  | Sum.inr h, Sum.inr q => pZr (idx A (h - q))

/-- **The published schedule with seven layers**, for any two triples with nine distinct products. -/
theorem bicycle_schedule [DecidableEq M] (A B : Fin 3 → M)
    (hAB : Function.Injective fun p : Fin 3 × Fin 3 => A p.1 + B p.2) {r : ℕ}
    {H : Fin r → M ⊕ M → ZMod 2} {kind : Fin r → Bool} (e : Fin r ≃ M ⊕ M)
    (hk : ∀ j, kind j = (e j).isRight) (hH : ∀ j q, H j q ≠ 0 ↔ Inc A B (e j) q) :
    ∃ S : Schedule H 7, (∀ j q, S.time j q = pTime A B (e j) q) ∧ S.Balanced kind ∧
      ∀ t : Fin 7, ∃ j q, H j q ≠ 0 ∧ S.time j q = t := by
  have hA : Function.Injective A := fun i i' h => by
    have := @hAB (i, 0) (i', 0) (by simp [h])
    exact congrArg Prod.fst this
  have hB : Function.Injective B := fun j j' h => by
    have := @hAB (0, j) (0, j') (by simp [h])
    exact congrArg Prod.snd this
  have c1 : Function.Injective pXl := by decide
  have c2 : Function.Injective pXr := by decide
  have c3 : Function.Injective pZl := by decide
  have c4 : Function.Injective pZr := by decide
  have c5 : ∀ i j, pXl i ≠ pXr j := by decide
  have c6 : ∀ i j, pZl i ≠ pZr j := by decide
  have c7 : ∀ i j, pXl i ≠ pZl j := by decide
  have c8 : ∀ i j, pXr i ≠ pZr j := by decide
  have c9 : ∀ i j, pXl i < pZl j ↔ pXr j < pZr i := by decide
  have t1 : ∀ g i, pTime A B (Sum.inl g) (Sum.inl (g + A i)) = pXl i := fun g i => by
    change pXl (idx A (g + A i - g)) = _; rw [add_sub_cancel_left, idx_eq hA]
  have t2 : ∀ g j, pTime A B (Sum.inl g) (Sum.inr (g + B j)) = pXr j := fun g j => by
    change pXr (idx B (g + B j - g)) = _; rw [add_sub_cancel_left, idx_eq hB]
  have t3 : ∀ q j, pTime A B (Sum.inr (q + B j)) (Sum.inl q) = pZl j := fun q j => by
    change pZl (idx B (q + B j - q)) = _; rw [add_sub_cancel_left, idx_eq hB]
  have t4 : ∀ q i, pTime A B (Sum.inr (q + A i)) (Sum.inr q) = pZr i := fun q i => by
    change pZr (idx A (q + A i - q)) = _; rw [add_sub_cancel_left, idx_eq hA]
  have k1 : ∀ c q q', Inc A B c q → Inc A B c q' → pTime A B c q = pTime A B c q' → q = q' := by
    rintro (g | h) (q | q) (q' | q') ⟨i, h1⟩ ⟨i', h2⟩ h3
    · subst h1; subst h2; rw [t1, t1] at h3; rw [c1 h3]
    · subst h1; subst h2; rw [t1, t2] at h3; exact absurd h3 (c5 _ _)
    · subst h1; subst h2; rw [t2, t1] at h3; exact absurd h3.symm (c5 _ _)
    · subst h1; subst h2; rw [t2, t2] at h3; rw [c2 h3]
    · have h4 := t3 q i; have h5 := t3 q' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      rw [h1, c3 h3] at h2
      rw [add_right_cancel h2]
    · have h4 := t3 q i; have h5 := t4 q' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      exact absurd h3 (c6 _ _)
    · have h4 := t4 q i; have h5 := t3 q' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      exact absurd h3.symm (c6 _ _)
    · have h4 := t4 q i; have h5 := t4 q' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      rw [h1, c4 h3] at h2
      rw [add_right_cancel h2]
  have k2 : ∀ q c c', Inc A B c q → Inc A B c' q → pTime A B c q = pTime A B c' q → c = c' := by
    rintro (q | q) (g | h) (g' | h') ⟨i, h1⟩ ⟨i', h2⟩ h3
    · have h4 := t1 g i; have h5 := t1 g' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      rw [h1, c1 h3] at h2
      rw [add_right_cancel h2]
    · have h4 := t1 g i
      rw [← h1] at h4; rw [h4, h2, t3] at h3
      exact absurd h3 (c7 _ _)
    · have h4 := t1 g' i'
      rw [← h2] at h4; rw [h4, h1, t3] at h3
      exact absurd h3.symm (c7 _ _)
    · subst h1; subst h2; rw [t3, t3] at h3; rw [c3 h3]
    · have h4 := t2 g i; have h5 := t2 g' i'
      rw [← h1] at h4; rw [← h2] at h5; rw [h4, h5] at h3
      rw [h1, c2 h3] at h2
      rw [add_right_cancel h2]
    · have h4 := t2 g i
      rw [← h1] at h4; rw [h4, h2, t4] at h3
      exact absurd h3 (c8 _ _)
    · have h4 := t2 g' i'
      rw [← h2] at h4; rw [h4, h1, t4] at h3
      exact absurd h3.symm (c8 _ _)
    · subst h1; subst h2; rw [t4, t4] at h3; rw [c4 h3]
  refine ⟨⟨fun j q => pTime A B (e j) q, fun j q q' h1 h2 h3 => k1 _ _ _ ((hH _ _).mp h1) ((hH _ _).mp h2) h3,
    fun q j j' h1 h2 h3 => e.injective (k2 _ _ _ ((hH _ _).mp h1) ((hH _ _).mp h2) h3)⟩, fun _ _ => rfl,
    fun a b ha hb => ?_, fun t => ?_⟩
  · classical
    rw [hk] at ha hb
    obtain ⟨g, hg⟩ : ∃ g, e a = Sum.inl g := by
      cases h : e a with
      | inl g => exact ⟨g, rfl⟩
      | inr g => rw [h] at ha; exact absurd ha (by simp)
    obtain ⟨h, hh⟩ : ∃ h, e b = Sum.inr h := by
      cases h : e b with
      | inl g => rw [h] at hb; exact absurd hb (by simp)
      | inr g => exact ⟨g, rfl⟩
    have h0 : (Finset.univ.filter fun q => H a q ≠ 0 ∧ H b q ≠ 0 ∧
        pTime A B (e a) q < pTime A B (e b) q) =
        Finset.univ.filter fun q => Inc A B (Sum.inl g) q ∧ Inc A B (Sum.inr h) q ∧
          pTime A B (Sum.inl g) q < pTime A B (Sum.inr h) q := by
      ext q
      simp only [Finset.mem_filter, hH, hg, hh]
    change Even (Finset.univ.filter fun q => H a q ≠ 0 ∧ H b q ≠ 0 ∧
        pTime A B (e a) q < pTime A B (e b) q).card
    rw [h0]
    by_cases hp : ∃ i j, h = g + A i + B j
    · obtain ⟨i, j, rfl⟩ := hp
      have u1 : pTime A B (Sum.inr (g + A i + B j)) (Sum.inl (g + A i)) = pZl j := t3 _ _
      have u2 : pTime A B (Sum.inr (g + A i + B j)) (Sum.inr (g + B j)) = pZr i := by
        rw [add_right_comm]; exact t4 _ _
      by_cases c : pXl i < pZl j
      · have h2 : (Finset.univ.filter fun q => Inc A B (Sum.inl g) q ∧ Inc A B (Sum.inr (g + A i + B j)) q ∧
            pTime A B (Sum.inl g) q < pTime A B (Sum.inr (g + A i + B j)) q) =
            {Sum.inl (g + A i), Sum.inr (g + B j)} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h3, h4, -⟩
            rcases q with q | q
            · obtain ⟨i', rfl⟩ := h3
              obtain ⟨j', h6⟩ := h4
              rw [add_assoc, add_assoc] at h6
              have := @hAB (i, j) (i', j') (add_left_cancel h6)
              rw [show i' = i from (congrArg Prod.fst this).symm]
              exact Or.inl rfl
            · obtain ⟨j', rfl⟩ := h3
              obtain ⟨i', h6⟩ := h4
              rw [add_right_comm g (B j'), add_assoc, add_assoc] at h6
              have := @hAB (i, j) (i', j') (add_left_cancel h6)
              rw [show j' = j from (congrArg Prod.snd this).symm]
              exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, by rw [t1, u1]; exact c⟩
            · exact ⟨⟨j, rfl⟩, ⟨i, by rw [add_right_comm]⟩, by rw [t2, u2]; exact (c9 _ _).mp c⟩
        rw [h2, Finset.card_pair (by simp)]
        exact ⟨1, rfl⟩
      · rw [Finset.card_eq_zero.mpr]
        · exact ⟨0, rfl⟩
        · refine Finset.filter_eq_empty_iff.mpr ?_
          rintro (q | q) - ⟨h3, h4, h5⟩
          · obtain ⟨i', rfl⟩ := h3
            obtain ⟨j', h6⟩ := h4
            rw [add_assoc, add_assoc] at h6
            have := @hAB (i, j) (i', j') (add_left_cancel h6)
            rw [show i' = i from (congrArg Prod.fst this).symm, t1, u1] at h5
            exact c h5
          · obtain ⟨j', rfl⟩ := h3
            obtain ⟨i', h6⟩ := h4
            rw [add_right_comm g (B j'), add_assoc, add_assoc] at h6
            have := @hAB (i, j) (i', j') (add_left_cancel h6)
            rw [show j' = j from (congrArg Prod.snd this).symm, t2, u2] at h5
            exact c ((c9 _ _).mpr h5)
    · rw [Finset.card_eq_zero.mpr]
      · exact ⟨0, rfl⟩
      · refine Finset.filter_eq_empty_iff.mpr ?_
        rintro (q | q) - ⟨h3, h4, -⟩
        · obtain ⟨i', rfl⟩ := h3
          obtain ⟨j', h6⟩ := h4
          exact hp ⟨i', j', h6⟩
        · obtain ⟨j', rfl⟩ := h3
          obtain ⟨i', h6⟩ := h4
          exact hp ⟨i', j', by rw [h6, add_right_comm]⟩
  · have hz : ∀ t : Fin 7, (∃ i, pZr i = t) ∨ (∃ i, pZl i = t) ∨ ∃ i, pXl i = t := by decide
    simp only [hH]
    rcases hz t with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨e.symm (Sum.inr (0 + A i)), Sum.inr 0, by rw [e.apply_symm_apply]; exact ⟨i, rfl⟩, by
        rw [e.apply_symm_apply]; exact t4 _ _⟩
    · exact ⟨e.symm (Sum.inr (0 + B i)), Sum.inl 0, by rw [e.apply_symm_apply]; exact ⟨i, rfl⟩, by
        rw [e.apply_symm_apply]; exact t3 _ _⟩
    · exact ⟨e.symm (Sum.inl 0), Sum.inl (0 + A i), by rw [e.apply_symm_apply]; exact ⟨i, rfl⟩, by
        rw [e.apply_symm_apply]; exact t1 _ _⟩

end Group

end C3
