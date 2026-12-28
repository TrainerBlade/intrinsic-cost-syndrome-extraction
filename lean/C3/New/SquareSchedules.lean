import C3.New.PatchStrips
import C3.New.LegsDiagonal
import C3.New.LegPlanes

/-!
# Schedules on the smallest patch

Appendix F, "The smallest patch".  The sets of data qubits of the `3 × 3` patch are encoded by numbers: `maskSet X`
contains data qubit `i` in row order iff bit `i` of `X` is one.

* `square_checks`: the supports of the checks and of the two logical operators.
* `square_stabilizers`: `18` independent commuting stabilizers of `|Π_s⟩⟩`.
* `square_layers`: there are `361` maximal matchings, and `361³ = 47 045 881` ordered triples.
* `square_tests`: there are `630` pairs with `|A| = 4` and `B = A ∪ {q}`.  By `square_schedules`, every triple fails one of
  the tests.
* `diagonal_tests`: `255` nontrivial tests with `A = B` up to complementation.
* `diagonal_survivors`: exactly `104` ordered triples of maximal matchings pass all tests with `A = B`.
* `eight_pairs`: for each of the eight listed pairs the logarithm of the Schmidt rank is four, and every triple that passes
  the tests with `A = B` fails the test for one of these pairs.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

/-! ### Complements -/

section Complement

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Both sides of the bipartition have the same Schmidt rank. -/
lemma demand_compl {S : Submodule (ZMod 2) (BinVec D)} (hS : S ≤ normalizer S) (A B : Finset D) : demand S Aᶜ Bᶜ = demand S A B := by
  let b := Module.finBasis (ZMod 2) (choi S)
  let R : Matrix (Fin (Module.finrank (ZMod 2) (choi S))) ((D ⊕ D) × Fin 2) (ZMod 2) := fun i => (b i : BinVec (D ⊕ D))
  have hR : Submodule.span (ZMod 2) (Set.range R) = choi S := by
    have h1 : Set.range R = (choi S).subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h1 := (demand_rank hS R hR A B).2.1
  have h2 := (demand_rank hS R hR Aᶜ Bᶜ).2.2
  have h3 : ∀ c : D ⊕ D, c ∈ Bᶜ.disjSum Aᶜ ↔ c ∉ B.disjSum A := by
    rintro (d | d)
    · rw [Finset.inl_mem_disjSum, Finset.inl_mem_disjSum, Finset.mem_compl]
    · rw [Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, Finset.mem_compl]
  have h4 : (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∈ Bᶜ.disjSum Aᶜ} => c.1).rank =
      (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∉ B.disjSum A} => c.1).rank := by
    let e : {c : (D ⊕ D) × Fin 2 // c.1 ∈ Bᶜ.disjSum Aᶜ} ≃ {c : (D ⊕ D) × Fin 2 // c.1 ∉ B.disjSum A} :=
      Equiv.subtypeEquivRight fun c => h3 c.1
    exact Matrix.rank_submatrix (R.submatrix id fun c : {c : (D ⊕ D) × Fin 2 // c.1 ∉ B.disjSum A} => c.1) (Equiv.refl _) e
  rw [h4] at h2
  have h5 := Finset.card_compl_add_card A
  have h6 := Finset.card_compl_add_card B
  omega

lemma extra_not : ∀ (u v : Option Bool) (m : Option (Bool × Bool)),
    extra (u.map not) (m.map fun x => (!x.1, !x.2)) (v.map not) = extra u m v := by decide

/-- The rule gives the same number for the complements. -/
lemma count_compl {r : ℕ} (p₀ p₁ p₂ : Fin r → Option D) (A B : Finset D) : count p₀ p₁ p₂ Aᶜ Bᶜ = count p₀ p₁ p₂ A B := by
  unfold count
  have h1 : Aᶜ ∆ Bᶜ = A ∆ B := by
    ext d
    rw [Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_compl]
    tauto
  have h2 : ∀ (X : Finset D) (x : Option D), side Xᶜ x = (side X x).map not := by
    intro X x
    cases x with
    | none => rfl
    | some d =>
      change some (decide (d ∈ Xᶜ)) = some (!decide (d ∈ X))
      rw [← decide_not]
      exact congrArg some (decide_eq_decide.mpr Finset.mem_compl)
  rw [h1]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [h2, h2, ← extra_not (side A (p₀ a)) (side B (p₂ a)), Option.map_map]
  congr 1
  refine congrArg (fun f => Option.map f (p₁ a)) (funext fun i => Prod.ext ?_ ?_)
  · change decide (i ∈ Aᶜ) = !decide (i ∈ A)
    rw [← decide_not]
    exact decide_eq_decide.mpr Finset.mem_compl
  · change decide (i ∈ Bᶜ) = !decide (i ∈ B)
    rw [← decide_not]
    exact decide_eq_decide.mpr Finset.mem_compl

end Complement

/-! ### The numbering of the `3 × 3` patch -/

/-- Data qubit `i` in row order. -/
abbrev sqD : ℕ → Fin 3 × Fin 3 := squareData (h := 3) (w := 3) (by norm_num) (by norm_num)

/-- Check `a`, the square `(0,1), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (3,2)`. -/
noncomputable abbrev sqC : ℕ → Fin (Fintype.card (Cell 3 3)) := fun a => patchIndex (h := 3) (w := 3) (by norm_num) (by norm_num) (squareI a) (squareJ a)

/-- **The set of data qubits encoded by the integer `X = ∑_{i ∈ A} 2^i`.** -/
def maskSet (X : ℕ) : Finset (Fin 3 × Fin 3) := dSet 9 sqD X

variable (σ : Fin (Fintype.card (Cell 3 3)) → ZMod 2)

lemma sq_strip : Strip (patch 3 3 σ) 9 8 LegsSquare.wide sqD sqC := (square_numbers σ rfl rfl).2.2.1

lemma sq_rank (A : ℕ) (hA : A < 2 ^ 9) (B : ℕ) (hB : B < 2 ^ 9) :
    demand (patch 3 3 σ).space (maskSet A) (maskSet B) + (pc 9 A 0 + pc 9 B 0) = rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) A B :=
  (square_numbers σ rfl rfl).2.2.2 A hA B hB

lemma sq_window : Window (patchRow 3 3) 9 8 0 LegsSquare.sup sqD sqC := (square_numbers (fun _ => 0) rfl rfl).2.1

lemma sq_kept : ∀ a < 8, Kept 3 3 (squareI a) (squareJ a) := (square_numbers (fun _ => 0) rfl rfl).1

lemma sqD_all (d : Fin 3 × Fin 3) : ∃ i < 9, d = sqD i := by
  revert d
  decide +kernel

lemma sq_whole : Whole 9 8 sqD sqC := by
  refine ⟨sqD_all, fun j => ?_⟩
  have hk := (patchCell 3 3 j).2
  have key : ∀ x < 4, ∀ y < 4, Kept 3 3 x y → ∃ a ∈ List.range 8, squareI a = x ∧ squareJ a = y := by decide +kernel
  obtain ⟨a, ha, h1, h2⟩ := key _ (patchCell 3 3 j).1.1.2 _ (patchCell 3 3 j).1.2.2 hk
  rw [List.mem_range] at ha
  have h3 := patchCell_index (h := 3) (w := 3) (by norm_num) (by norm_num) (sq_kept a ha)
  exact ⟨a, ha, (patchCell 3 3).injective (Subtype.ext (Prod.ext (Fin.ext (h1.symm.trans h3.1.symm)) (Fin.ext (h2.symm.trans h3.2.symm))))⟩

lemma sq_exact : ∀ a < 8, ∀ i < 9, (LegsSquare.wide.getD a 0).testBit i = true →
    (tanner (patch 3 3 σ)).Adj (Sum.inr (sqC a)) (Sum.inl (sqD i)) := by
  intro a ha i hi h
  refine tanner_css_adj.mpr ?_
  rw [sq_window.row a ha i hi]
  have h1 : LegsSquare.wide = LegsSquare.sup := rfl
  rw [← h1, h]
  exact one_ne_zero

lemma mem_maskSet {X i : ℕ} (hi : i < 9) : sqD i ∈ maskSet X ↔ X.testBit i = true := mem_data (sq_strip fun _ => 0) hi

lemma card_maskSet (X : ℕ) : (maskSet X).card = pc 9 X 0 := card_data (sq_strip fun _ => 0) X

/-- Every set of data qubits is encoded by one number. -/
lemma exists_mask (A : Finset (Fin 3 × Fin 3)) : ∃ X < 2 ^ 9, A = maskSet X := by
  classical
  refine ⟨maskOf (fun i => decide (sqD i ∈ A)) 9, ?_, ?_⟩
  · refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [testBit_maskOf, decide_eq_false (by omega), Bool.false_and]
  · ext d
    obtain ⟨i, hi, rfl⟩ := sqD_all d
    rw [mem_maskSet hi, testBit_maskOf, decide_eq_true hi, Bool.true_and, decide_eq_true_eq]

lemma maskSet_inj {X Y : ℕ} (hX : X < 2 ^ 9) (hY : Y < 2 ^ 9) (h : maskSet X = maskSet Y) : X = Y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 9
  · rw [Bool.eq_iff_iff, ← mem_maskSet hi, ← mem_maskSet hi, h]
  · rw [testBit_high hX (by omega), testBit_high hY (by omega)]

/-! ### Checks and stabilizers -/

/-- **The supports in this encoding**: the `X` checks have supports `3, 54, 216, 384`, the `Z` checks have supports
`27, 36, 72, 432`, and there are no other checks.  The logical `X` operator on the first column has support `73`, and the
logical `Z` operator on the first row has support `7`. -/
theorem square_checks :
    (Finset.univ.filter fun a => patchKind 3 3 a = false).image (fun a => Finset.univ.filter fun d => patchRow 3 3 a d ≠ 0) =
        ([3, 54, 216, 384].map maskSet).toFinset ∧
      (Finset.univ.filter fun a => patchKind 3 3 a = true).image (fun a => Finset.univ.filter fun d => patchRow 3 3 a d ≠ 0) =
        ([27, 36, 72, 432].map maskSet).toFinset ∧
      Fintype.card (Cell 3 3) = 8 ∧ (Finset.univ.filter fun d => colOp 3 3 0 d ≠ 0) = maskSet 73 ∧
      (Finset.univ.filter fun d => rowOp 3 3 0 d ≠ 0) = maskSet 7 := by
  have hsup : ∀ a < 8, (Finset.univ.filter fun d => patchRow 3 3 (sqC a) d ≠ 0) = maskSet (LegsSquare.sup.getD a 0) := by
    intro a ha
    ext d
    obtain ⟨i, hi, rfl⟩ := sqD_all d
    rw [Finset.mem_filter, mem_maskSet hi, sq_window.row a ha i hi]
    cases (LegsSquare.sup.getD a 0).testBit i <;> simp [bz]
  have hkind : ∀ a < 8, patchKind 3 3 (sqC a) = decide ((squareI a + squareJ a) % 2 = 0) := fun a ha =>
    kind_index (by norm_num) (by norm_num) (sq_kept a ha)
  have key : ∀ (b : Bool) (L : List ℕ), (∀ a < 8, decide ((squareI a + squareJ a) % 2 = 0) = b → LegsSquare.sup.getD a 0 ∈ L) →
      (∀ X ∈ L, ∃ a ∈ List.range 8, decide ((squareI a + squareJ a) % 2 = 0) = b ∧ LegsSquare.sup.getD a 0 = X) →
      (Finset.univ.filter fun a => patchKind 3 3 a = b).image (fun a => Finset.univ.filter fun d => patchRow 3 3 a d ≠ 0) =
        (L.map maskSet).toFinset := by
    intro b L h1 h2
    ext A
    rw [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨a, ha, rfl⟩ := sq_whole.check j
      rw [Finset.mem_filter, hkind a ha] at hj
      exact ⟨_, h1 a ha hj.2, (hsup a ha).symm⟩
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨a, ha, h3, h4⟩ := h2 X hX
      rw [List.mem_range] at ha
      refine ⟨sqC a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hkind a ha).trans h3⟩, ?_⟩
      rw [hsup a ha, h4]
  refine ⟨key false _ (by decide +kernel) (by decide +kernel), key true _ (by decide +kernel) (by decide +kernel), ?_, ?_, ?_⟩
  · have := card_cell (h := 3) (w := 3) (by norm_num) (by norm_num)
    omega
  · ext d
    obtain ⟨i, hi, rfl⟩ := sqD_all d
    rw [Finset.mem_filter, mem_maskSet hi]
    have h1 : ∀ i < 9, colOp 3 3 0 (sqD i) ≠ 0 ↔ Nat.testBit 73 i = true := by decide +kernel
    exact ⟨fun h => (h1 i hi).mp h.2, fun h => ⟨Finset.mem_univ _, (h1 i hi).mpr h⟩⟩
  · ext d
    obtain ⟨i, hi, rfl⟩ := sqD_all d
    rw [Finset.mem_filter, mem_maskSet hi]
    have h1 : ∀ i < 9, rowOp 3 3 0 (sqD i) ≠ 0 ↔ Nat.testBit 7 i = true := by decide +kernel
    exact ⟨fun h => (h1 i hi).mp h.2, fun h => ⟨Finset.mem_univ _, (h1 i hi).mpr h⟩⟩

/-- **Stabilizers of `|Π_s⟩⟩` for the `3 × 3` patch**: the eight checks on each copy and the two logical operators on both
copies generate a space of `18` independent commuting stabilizers. -/
theorem square_stabilizers :
    choi (patch 3 3 σ).space = Submodule.span (ZMod 2) (Set.range (fun a => join ((patch 3 3 σ).bin a) 0) ∪
        Set.range (fun a => join 0 ((patch 3 3 σ).bin a)) ∪
        Set.range fun i => join (![typed 0 (colOp 3 3 0), typed (0 + 1) (rowOp 3 3 0)] i) (![typed 0 (colOp 3 3 0), typed (0 + 1) (rowOp 3 3 0)] i)) ∧
      Module.finrank (ZMod 2) (choi (patch 3 3 σ).space) = 18 ∧
      ∀ w ∈ choi (patch 3 3 σ).space, ∀ w' ∈ choi (patch 3 3 σ).space, symp w w' = 0 := by
  refine ⟨?_, ?_, fun w hw w' hw' => choi_isotropic (patch_isotropic σ) hw hw'⟩
  · exact choi_span _ _ (patch_normalizer σ (by norm_num) (by norm_num) (x := 0) (z := 0) (by norm_num) (by norm_num)) (patch_isotropic σ)
  · rw [finrank_choi, Fintype.card_prod, Fintype.card_fin]

/-- **The example `(27, 91)`**: the pair selects nine qubits that support five independent stabilizers, and `λ = 4`. -/
theorem square_example :
    (maskSet 27).card + (maskSet 91).card = 9 ∧
      Module.finrank (ZMod 2) (supportedIn (choi (patch 3 3 σ).space)
        (((maskSet 91).disjSum (maskSet 27) : Finset ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))) : Set _)) = 5 ∧
      demand (patch 3 3 σ).space (maskSet 27) (maskSet 91) = 4 := by
  have h1 := sq_rank σ 27 (by norm_num) 91 (by norm_num)
  have h2 : pc 9 27 0 = 4 ∧ pc 9 91 0 = 5 ∧ rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) 27 91 = 13 := by decide +kernel
  rw [h2.1, h2.2.1, h2.2.2] at h1
  have h3 := card_maskSet 27
  have h4 := card_maskSet 91
  rw [h2.1] at h3
  rw [h2.2.1] at h4
  have h5 : demand (patch 3 3 σ).space (maskSet 27) (maskSet 91) = 4 := by omega
  refine ⟨by rw [h3, h4], ?_, h5⟩
  let b := Module.finBasis (ZMod 2) (choi (patch 3 3 σ).space)
  have h6 := (demand_rank (patch_isotropic σ) (fun i => (b i : BinVec ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)))) (by
    have h1 : Set.range (fun i => (b i : BinVec ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)))) = (choi (patch 3 3 σ).space).subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [h1, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]) (maskSet 27) (maskSet 91)).1
  omega

/-! ### Maximal matchings -/

/-- **There are `361` maximal matchings** of the connectivity graph of the `3 × 3` patch. -/
theorem square_layers :
    {p : Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | IsLayer (patch 3 3 σ) p ∧ IsMaximal (patch 3 3 σ) p}.ncard = 361 := by
  have h1 : (matchings 9 LegsSquare.wide 0 0 0 0).length = 361 := by decide +kernel
  have h2 : ∀ P ∈ matchings 9 LegsSquare.wide 0 0 0 0, Valid 9 8 LegsSquare.wide P 0 ∧ P < 2 ^ (4 * 8) := by decide +kernel
  have h3 : (matchings 9 LegsSquare.wide 0 0 0 0).Nodup := by decide +kernel
  rw [← h1]
  exact maximal_card sq_whole (sq_strip σ) (by norm_num) (by decide +kernel) (sq_exact σ) rfl h2 h3

/-- The ordered triples of maximal matchings: `361³ = 47 045 881`. -/
theorem square_triples :
    {p : Fin 3 → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | ∀ l, IsLayer (patch 3 3 σ) (p l) ∧ IsMaximal (patch 3 3 σ) (p l)}.ncard =
      47045881 := by
  have h1 : {p : Fin 3 → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | ∀ l, IsLayer (patch 3 3 σ) (p l) ∧ IsMaximal (patch 3 3 σ) (p l)} =
      Set.univ.pi fun _ : Fin 3 =>
        {p : Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | IsLayer (patch 3 3 σ) p ∧ IsMaximal (patch 3 3 σ) p} := by
    ext p
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  classical
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi _), Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_coe_set_eq, square_layers σ]
  norm_num

/-- **The number of tests with one more output** is `C(9,4) · 5 = 630`. -/
theorem square_tests :
    (Finset.univ.filter fun P : Finset (Fin 3 × Fin 3) × Finset (Fin 3 × Fin 3) => P.1.card = 4 ∧ ∃ q, q ∉ P.1 ∧ P.2 = insert q P.1).card =
        Nat.choose 9 4 * 5 ∧ Nat.choose 9 4 * 5 = 630 := by
  refine ⟨?_, by decide⟩
  classical
  have h1 : (Finset.univ.filter fun P : Finset (Fin 3 × Fin 3) × Finset (Fin 3 × Fin 3) => P.1.card = 4 ∧ ∃ q, q ∉ P.1 ∧ P.2 = insert q P.1) =
      ((Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard 4).biUnion fun A => Aᶜ.image fun q => (A, insert q A) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_image,
      Finset.mem_compl, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, q, h2, rfl⟩
      exact ⟨A, h1, q, h2, rfl, rfl⟩
    · rintro ⟨A', h1, q, h2, rfl, rfl⟩
      exact ⟨h1, q, h2, rfl⟩
  rw [h1, Finset.card_biUnion]
  · have h2 : ∀ A ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard 4, (Aᶜ.image fun q => (A, insert q A)).card = 5 := by
      intro A hA
      have h3 := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.card_image_of_injOn, Finset.card_compl, h3, Fintype.card_prod, Fintype.card_fin]
      intro q hq q' hq' h
      have h4 : insert q A = insert q' A := (Prod.mk.injEq _ _ _ _ ▸ h).2
      have h5 : q ∈ insert q' A := h4 ▸ Finset.mem_insert_self q A
      exact (Finset.mem_insert.mp h5).resolve_right (Finset.mem_compl.mp hq)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  · intro A _ A' _ hne
    refine Finset.disjoint_left.mpr fun P hP hP' => hne ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨q', -, h⟩ := Finset.mem_image.mp hP'
    exact (Prod.mk.injEq _ _ _ _ ▸ h).1.symm

/-! ### The tests with equal sets -/

/-- **The nontrivial tests with `A = B`**: the test requires a positive Schmidt rank exponent iff `A` is neither empty nor
the whole patch.  The two sides of a bipartition give the same test, and up to complementation there are `255`
nontrivial tests. -/
theorem diagonal_tests :
    (∀ A : Finset (Fin 3 × Fin 3), 0 < demand (patch 3 3 σ).space A A ↔ A ≠ ∅ ∧ A ≠ Finset.univ) ∧
      (∀ A B : Finset (Fin 3 × Fin 3), demand (patch 3 3 σ).space Aᶜ Bᶜ = demand (patch 3 3 σ).space A B) ∧
      (∀ (p₀ p₁ p₂ : Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3)) (A B : Finset (Fin 3 × Fin 3)), count p₀ p₁ p₂ Aᶜ Bᶜ = count p₀ p₁ p₂ A B) ∧
      ((Finset.univ.filter fun A : Finset (Fin 3 × Fin 3) => 0 < demand (patch 3 3 σ).space A A).image fun A => ({A, Aᶜ} : Finset (Finset (Fin 3 × Fin 3)))).card = 255 := by
  classical
  have h0 : ∀ A : Finset (Fin 3 × Fin 3), 0 < demand (patch 3 3 σ).space A A ↔ A ≠ ∅ ∧ A ≠ Finset.univ := by
    intro A
    obtain ⟨X, hX, rfl⟩ := exists_mask A
    have h1 := sq_rank σ X hX X hX
    have h2 : ∀ X < 2 ^ 9, (pc 9 X 0 + pc 9 X 0 < rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) X X ↔ X ≠ 0 ∧ X ≠ 511) := by decide +kernel
    have h3 : maskSet X = ∅ ↔ X = 0 := by
      have h4 : maskSet 0 = ∅ := by
        ext d
        obtain ⟨i, hi, rfl⟩ := sqD_all d
        rw [mem_maskSet hi, Nat.zero_testBit]
        simp
      rw [← h4]
      exact ⟨maskSet_inj hX (by norm_num), fun h => by rw [h]⟩
    have h5 : maskSet X = Finset.univ ↔ X = 511 := by
      have h4 : maskSet 511 = Finset.univ := by
        ext d
        obtain ⟨i, hi, rfl⟩ := sqD_all d
        rw [mem_maskSet hi, show (511 : ℕ) = 2 ^ 9 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
        simp
      rw [← h4]
      exact ⟨maskSet_inj hX (by norm_num), fun h => by rw [h]⟩
    rw [Ne, Ne, h3, h5]
    refine Iff.trans ?_ (h2 X hX)
    omega
  refine ⟨h0, demand_compl (patch_isotropic σ), fun p₀ p₁ p₂ A B => count_compl p₀ p₁ p₂ A B, ?_⟩
  -- one representative contains the first data qubit
  have h1 : (Finset.univ.filter fun A : Finset (Fin 3 × Fin 3) => 0 < demand (patch 3 3 σ).space A A).image (fun A => ({A, Aᶜ} : Finset (Finset (Fin 3 × Fin 3)))) =
      (((Finset.univ : Finset (Fin 3 × Fin 3)).powerset.filter fun A => (0, 0) ∈ A ∧ A ≠ Finset.univ).image fun A => ({A, Aᶜ} : Finset (Finset (Fin 3 × Fin 3)))) := by
    ext E
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [Finset.mem_filter, h0] at hA
      by_cases h2 : (0, 0) ∈ A
      · exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h2, hA.2.2⟩, rfl⟩
      · refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_compl.mpr h2, fun h3 => hA.2.1 ?_⟩, ?_⟩
        · rw [← compl_compl A, h3, Finset.compl_univ]
        · rw [compl_compl, Finset.pair_comm]
    · rintro ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h0 A).mpr ⟨fun h2 => by rw [h2] at hA; exact absurd hA.2.1 (Finset.notMem_empty _), hA.2.2⟩⟩, rfl⟩
  rw [h1, Finset.card_image_of_injOn]
  · -- the sets with the first data qubit have odd numbers
    have h2 : ((Finset.univ : Finset (Fin 3 × Fin 3)).powerset.filter fun A => (0, 0) ∈ A ∧ A ≠ Finset.univ) =
        ((Finset.range (2 ^ 9)).filter fun X => X.testBit 0 = true ∧ X ≠ 511).image maskSet := by
      have h3 : ∀ X, (0, 0) ∈ maskSet X ↔ X.testBit 0 = true := fun X => mem_maskSet (X := X) (i := 0) (by norm_num)
      have h4 : maskSet 511 = Finset.univ := by
        ext d
        obtain ⟨i, hi, rfl⟩ := sqD_all d
        rw [mem_maskSet hi, show (511 : ℕ) = 2 ^ 9 - 1 by norm_num, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
        simp
      ext A
      obtain ⟨X, hX, rfl⟩ := exists_mask A
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨-, h5, h6⟩
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hX, (h3 X).mp h5, fun h7 => h6 (by rw [h7, h4])⟩, rfl⟩
      · rintro ⟨Y, hY, h5⟩
        rw [Finset.mem_filter, Finset.mem_range] at hY
        have h6 := maskSet_inj hY.1 hX h5
        subst h6
        exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (h3 Y).mpr hY.2.1, fun h7 => hY.2.2 (maskSet_inj hX (by norm_num) (h7.trans h4.symm))⟩
    rw [h2, Finset.card_image_of_injOn]
    · decide +kernel
    · intro X hX Y hY h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hX hY
      exact maskSet_inj hX.1 hY.1 h
  · intro A hA B hB h
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    have h2 : A ∈ ({B, Bᶜ} : Finset (Finset (Fin 3 × Fin 3))) := by
      have h3 : ({A, Aᶜ} : Finset (Finset (Fin 3 × Fin 3))) = {B, Bᶜ} := h
      rw [← h3]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp h2 with h3 | h3
    · exact h3
    · rw [Finset.mem_singleton] at h3
      rw [h3] at hA
      exact absurd hB.2.1 (Finset.mem_compl.mp hA.2.1)

/-- The sets that contain data qubit `i`, as bits. -/
def sqPlanes : List ℕ :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
    0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
    0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
    0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
    0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
    0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
    0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000]

/-- Bit `X` of the entry `i` is one iff `λ(A,A) ≥ i + 1` for the set `A` with number `X`. -/
def sqNeeds : List ℕ :=
  [0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    0x77f7fff77ffffff7f7ffffffffffffe7ffffffffffffffffffffffffffffffe7ffffffffffffffffffffffffffffffe7ffffffffffffefeffffffeefffefee0,
    0x67f7fff66fffefe7f0fffeffffffefe7ffffffff7ffffffffffffeffffffffe7ffffffff7ffffffffffffeffffffffe7f7ffffff7fff0fe7f7fff66fffefe60,
    0x7076f007770fe07066f6e7766fee0077f7fff76fffefe7f7fff6efffefee0077f7fff76fffefe7f7fff6efffefee0077f66ee76f660e07f0eee00f6e0e000,
    0x60666006660600600660666006060067f0fef60f7f0fe7f0fef06f7f0fe60067f0fef60f7f0fe7f0fef06f7f0fe6006060066606600600606660066606000,
    0x60000006000000600000060000007066e007660e007066e007660e0000007066e007660e007066e007660e00000060000006000000600000060000000,
    0x600060060006006000600600060000006000600600060060006006000600000000000000000000000000000000000]

lemma sqPlanes_eq : ∀ i < 9, sqPlanes.getD i 0 = plane 9 i := by decide +kernel

lemma sqNeeds_eq : needs 9 18 LegsSquare.rows (ones (4 * 9) 18) sqNeeds (2 ^ 9) = true := by decide +kernel

lemma survivors_valid : ∀ P ∈ LegsDiagonal.survivors, (∀ l < 3, Valid 9 8 LegsSquare.wide P (l * 8)) ∧ P < 2 ^ (4 * 24) := by decide +kernel

lemma survivors_pass : ∀ P ∈ LegsDiagonal.survivors, passes 9 8 sqPlanes (2 ^ 2 ^ 9 - 1) sqNeeds [0, 0, 0, 0, 0, 0, 0, 0] P = true := by
  decide +kernel

/-- The layers of a listed schedule. -/
noncomputable def readAll (P : ℕ) (l : ℕ) : Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) := read (r := (patch 3 3 σ).r) sq_whole P (l * 8)

/-- Every schedule that passes the tests with `A = B` is contained in a listed one. -/
lemma diagonal_within {p : ℕ → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3)} (hp : ∀ l, IsLayer (patch 3 3 σ) (p l))
    (h : ∀ A, demand (patch 3 3 σ).space A A ≤ count (p 0) (p 1) (p 2) A A) :
    ∃ P ∈ LegsDiagonal.survivors, Within 9 8 sqD sqC P p := by
  refine fewSchedules_sound (sq_strip σ) (by norm_num) (sq_rank σ) (T := LegsSquare.rows) (m := 18) LegsDiagonal.listed hp fun A _ B _ hAB => ?_
  have h1 : A = B := Nat.eq_of_beq_eq_true hAB
  subst h1
  exact h _

lemma count_readAll (P A B : ℕ) : count (readAll σ P 0) (readAll σ P 1) (readAll σ P 2) (maskSet A) (maskSet B) = countN 9 8 P A B 8 :=
  count_read sq_whole (sq_strip σ) P A B

/-- **Exactly `104` ordered triples of maximal matchings pass all tests with `A = B`.** -/
theorem diagonal_survivors :
    {p : Fin 3 → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | (∀ l, IsLayer (patch 3 3 σ) (p l) ∧ IsMaximal (patch 3 3 σ) (p l)) ∧
      ∀ A, demand (patch 3 3 σ).space A A ≤ count (p 0) (p 1) (p 2) A A}.ncard = 104 := by
  classical
  have h1 : {p : Fin 3 → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) | (∀ l, IsLayer (patch 3 3 σ) (p l) ∧ IsMaximal (patch 3 3 σ) (p l)) ∧
      ∀ A, demand (patch 3 3 σ).space A A ≤ count (p 0) (p 1) (p 2) A A} =
      ↑(LegsDiagonal.survivors.toFinset.image fun P => fun l : Fin 3 => readAll σ P l) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hp, hA⟩
      -- repeat the last layer to obtain a sequence of layers
      let p' : ℕ → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3) := fun l => if h : l < 3 then p ⟨l, h⟩ else p 0
      have hp' : ∀ l, IsLayer (patch 3 3 σ) (p' l) ∧ IsMaximal (patch 3 3 σ) (p' l) := fun l => by
        change IsLayer _ (if h : l < 3 then p ⟨l, h⟩ else p 0) ∧ IsMaximal _ (if h : l < 3 then p ⟨l, h⟩ else p 0)
        split_ifs
        · exact hp _
        · exact hp _
      obtain ⟨P, hP, h2⟩ := diagonal_within σ (fun l => (hp' l).1) hA
      refine ⟨P, List.mem_toFinset.mpr hP, funext fun l => ?_⟩
      have h3 := within_read sq_whole (sq_strip σ) (sq_exact σ) (survivors_valid P hP).1 (fun l => (hp' l).2) h2 l l.2
      have h4 : p' l = p l := dif_pos l.2
      exact h3.symm.trans h4
    · rintro ⟨P, hP, rfl⟩
      rw [List.mem_toFinset] at hP
      refine ⟨fun l => valid_layer sq_whole (sq_strip σ) (sq_exact σ) ((survivors_valid P hP).1 l l.2), fun A => ?_⟩
      obtain ⟨X, hX, rfl⟩ := exists_mask A
      have h2 := passes_sound (T := LegsSquare.rows) sqPlanes_eq (fun i => by
        by_cases hi : i < 8
        · interval_cases i <;> rfl
        · exact List.getD_eq_default _ _ (by change 8 ≤ i; omega)) sqNeeds_eq (survivors_pass P hP) X hX
      have h3 := sq_rank σ X hX X hX
      have h4 := count_readAll σ P X X
      change _ ≤ count (readAll σ P 0) (readAll σ P 1) (readAll σ P 2) _ _
      omega
  have h5 : LegsDiagonal.survivors.Nodup := by decide +kernel
  have h6 : LegsDiagonal.survivors.length = 104 := by decide +kernel
  rw [h1, Set.ncard_coe_finset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup h5, h6]
  intro P hP Q hQ h
  have hP' := survivors_valid P (List.mem_toFinset.mp hP)
  have hQ' := survivors_valid Q (List.mem_toFinset.mp hQ)
  refine digit_ext hP'.2 hQ'.2 fun s hs => ?_
  have h7 := read_inj sq_whole (sq_strip σ) (hP'.1 (s / 8) (by omega)) (hQ'.1 (s / 8) (by omega)) (congrFun h ⟨s / 8, by omega⟩) (s % 8) (by omega)
  rwa [show s / 8 * 8 + s % 8 = s by omega] at h7

/-- The eight pairs with different sets. -/
def eightPairs : List (ℕ × ℕ) := [(456, 457), (432, 436), (420, 484), (216, 472), (75, 79), (54, 55), (39, 295), (27, 91)]

/-- **The eight pairs exclude the remaining triples.**  For each of the eight pairs the logarithm of the Schmidt rank is
four, and every schedule that passes all tests with `A = B` fails the test for one of these pairs. -/
theorem eight_pairs :
    (∀ K ∈ eightPairs, demand (patch 3 3 σ).space (maskSet K.1) (maskSet K.2) = 4) ∧
      ∀ p : ℕ → Fin (patch 3 3 σ).r → Option (Fin 3 × Fin 3), (∀ l, IsLayer (patch 3 3 σ) (p l)) →
        (∀ A, demand (patch 3 3 σ).space A A ≤ count (p 0) (p 1) (p 2) A A) →
        ∃ K ∈ eightPairs, count (p 0) (p 1) (p 2) (maskSet K.1) (maskSet K.2) < demand (patch 3 3 σ).space (maskSet K.1) (maskSet K.2) := by
  have h1 : ∀ K ∈ eightPairs, K.1 < 2 ^ 9 ∧ K.2 < 2 ^ 9 ∧ rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) K.1 K.2 = 4 + (pc 9 K.1 0 + pc 9 K.2 0) := by
    decide +kernel
  have h2 : ∀ K ∈ eightPairs, demand (patch 3 3 σ).space (maskSet K.1) (maskSet K.2) = 4 := fun K hK => by
    obtain ⟨h3, h4, h5⟩ := h1 K hK
    have h6 := sq_rank σ K.1 h3 K.2 h4
    omega
  refine ⟨h2, fun p hp h => ?_⟩
  obtain ⟨P, hP, h3⟩ := diagonal_within σ hp h
  have h4 : ∀ P ∈ LegsDiagonal.survivors, ∃ K ∈ eightPairs, countN 9 8 P K.1 K.2 8 < 4 := by decide +kernel
  obtain ⟨K, hK, h5⟩ := h4 P hP
  refine ⟨K, hK, ?_⟩
  rw [h2 K hK]
  refine lt_of_le_of_lt ?_ h5
  rw [← count_readAll σ P K.1 K.2]
  have h6 : ∀ l < 3, Extends (p l) (readAll σ P l) := by
    intro l hl j d hd
    obtain ⟨i, hi, rfl⟩ := sqD_all d
    have h7 := h3 l hl _ (checkNo_lt sq_whole j) i hi.le ⟨sqD i, by rw [checkNo_eq sq_whole j]; exact hd, by rw [if_pos hi]⟩
    exact partner_some.mpr ⟨h7 ▸ hi, congrArg sqD h7⟩
  exact count_mono (valid_layer sq_whole (sq_strip σ) (sq_exact σ) ((survivors_valid P hP).1 1 (by norm_num))).1.inj (h6 0 (by norm_num))
    (h6 1 (by norm_num)) (h6 2 (by norm_num)) _ _

/-- **Three layers do not suffice on the `3 × 3` patch**: every branch that occurs in an exact circuit has at least four
layers with two-qubit operations, whatever syndrome it returns. -/
theorem square_four_le (c : HwCircuit (tanner (patch 3 3 σ)) (tannerPos (patch 3 3 σ)) (Fin (patch 3 3 σ).r → ZMod 2))
    (hex : c.IsExact (patch 3 3 σ)) (β : c.FTraj) (hβ : c.K β ≠ 0) : 4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 :=
  four_layers_of_tests (patch_commuting σ) (fun _ hp => (square_schedules σ rfl rfl hp).elim fun _ h => h.elim fun _ h => ⟨_, _, h.2.2⟩) c hex β hβ

end C3.Legs
