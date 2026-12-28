import C3.New.PatchDistance
import C3.New.LargePatch

/-!
# Logical components on small groups of legs

Appendix F, "Stabilizers on a small group of legs" and "Three middle tensors".  Two statements of the text that the proof in
`LargePatch` does not need, because `full_square_of_four` and `full_square_of_five` treat every Pauli operator that commutes with all
checks at once.

* `logical_component`: an operator that commutes with every check and has a nontrivial logical `X` component meets every row, one with a
  nontrivial logical `Z` component meets every column, and one without logical component is a product of checks.
* `four_are_checks` and `interior_are_checks`: at most four data qubits for `h, w ≥ 5`, and any set of interior data qubits, support
  only products of checks.
* `six_outputs`: a group with all six output tensors of the two adjacent squares supports two independent stabilizers.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

section Patch

variable {h w : ℕ} {σ : Fin (Fintype.card (Cell h w)) → ZMod 2}

/-- The parity of the `X` part in a row is the commutator with the `Z` operator on this row. -/
lemma symp_row (v : BinVec (Fin h × Fin w)) {z : ℕ} (hz : z < h) : symp v (typed 1 (rowOp h w z)) = ∑ c, v ((⟨z, hz⟩, c), 0) := by
  have h1 : symp v (typed 1 (rowOp h w z)) = ∑ d, v (d, 0) * rowOp h w z d := by
    unfold symp typed
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  rw [h1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (⟨z, hz⟩ : Fin h)]
  · unfold rowOp
    rw [if_pos rfl, mul_one]
  · intro a _ ha
    unfold rowOp
    rw [if_neg (fun h1 => ha (Fin.ext h1)), mul_zero]
  · exact fun h1 => absurd (Finset.mem_univ _) h1

/-- The parity of the `Z` part in a column is the commutator with the `X` operator on this column. -/
lemma symp_col (v : BinVec (Fin h × Fin w)) {x : ℕ} (hx : x < w) : symp v (typed 0 (colOp h w x)) = ∑ a, v ((a, ⟨x, hx⟩), 1) := by
  have h1 : symp v (typed 0 (colOp h w x)) = ∑ d, v (d, 1) * colOp h w x d := by
    unfold symp typed
    refine Finset.sum_congr rfl fun d _ => ?_
    simp
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin w)]
  · unfold colOp
    rw [if_pos rfl, mul_one]
  · intro c _ hc
    unfold colOp
    rw [if_neg (fun h1 => hc (Fin.ext h1)), mul_zero]
  · exact fun h1 => absurd (Finset.mem_univ _) h1

/-- An operator that commutes with all checks has the same parity of its `X` part in every row and the same parity of its `Z` part in
every column. -/
lemma same_parity (hh : 0 < h) (hw : 0 < w) {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) :
    (∀ a a' : Fin h, ∑ c, v ((a, c), 0) = ∑ c, v ((a', c), 0)) ∧ ∀ c c' : Fin w, ∑ a, v ((a, c), 1) = ∑ a, v ((a, c'), 1) := by
  have S := patch_squares hh hw
  have hv' : ∀ j, symp ((patch h w σ).bin j) v = 0 := fun j => (mem_normalizer _ _).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
  have hsym : ∀ a : Fin (Fintype.card (Cell h w)), symp ((cssCode (patchKind h w) (patchRow h w) σ).bin a) v =
      ∑ d, patchRow h w a d * v (d, bif patchKind h w a then 0 else 1) := by
    intro a
    rw [Upstream.Lemma33.l33_symp_comm, symp_css_left]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  constructor
  · refine rows_equal S.color (fun d => v (d, 0)) fun i j h0 h1 h2 h3 => ?_
    obtain ⟨a, ha, he⟩ := S.z_all i j h0 h1 h2 h3
    have h4 := hsym a
    rw [show symp ((cssCode (patchKind h w) (patchRow h w) σ).bin a) v = 0 from hv' a, ha, he] at h4
    exact h4.symm
  · refine rows_equal (p := 1 - 0) (by omega) (fun d => v ((d.2, d.1), 1)) fun i j h0 h1 h2 h3 => ?_
    obtain ⟨a, ha, he⟩ := S.x_all j i h0 h1 h2 (by omega)
    have h4 := hsym a
    rw [show symp ((cssCode (patchKind h w) (patchRow h w) σ).bin a) v = 0 from hv' a, ha, he] at h4
    rw [Fintype.sum_prod_type_right]
    rw [Fintype.sum_prod_type] at h4
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_) h4.symm
    unfold C3.square
    rw [mul_comm (corner i _)]
    rfl

/-- A nonzero sum over `T` has a nonzero term in `T`. -/
lemma meets_of_sum {ι : Type} [Fintype ι] {v : BinVec (Fin h × Fin w)} {T : Finset (Fin h × Fin w)} (hT : On T v) (t : Fin 2)
    (f : ι → Fin h × Fin w) (hs : ∑ i, v (f i, t) ≠ 0) : ∃ i, f i ∈ T := by
  by_contra hno
  push Not at hno
  exact hs (Finset.sum_eq_zero fun i _ => hT _ (hno i) t)

/-- **Logical components meet every row or every column.**  Let a Pauli operator on the data qubits in `T` commute with every check.
If it anticommutes with the `Z` operator on a row, so that its logical `X` component is nontrivial, `T` meets every row.  If it
anticommutes with the `X` operator on a column, so that its logical `Z` component is nontrivial, `T` meets every column.  If it
commutes with both, it is a product of checks. -/
theorem logical_component (hh : 0 < h) (hw : 0 < w) {x z : ℕ} (hx : x < w) (hz : z < h) {v : BinVec (Fin h × Fin w)}
    (hv : v ∈ normalizer (patch h w σ).space) {T : Finset (Fin h × Fin w)} (hT : On T v) :
    (symp v (typed 1 (rowOp h w z)) ≠ 0 → ∀ r : Fin h, ∃ d ∈ T, d.1 = r) ∧
    (symp v (typed 0 (colOp h w x)) ≠ 0 → ∀ c : Fin w, ∃ d ∈ T, d.2 = c) ∧
    (symp v (typed 1 (rowOp h w z)) = 0 → symp v (typed 0 (colOp h w x)) = 0 → v ∈ (patch h w σ).space) := by
  obtain ⟨p1, p2⟩ := same_parity hh hw hv
  refine ⟨fun h1 r => ?_, fun h1 c => ?_, fun h1 h2 => ?_⟩
  · rw [symp_row v hz, p1 _ r] at h1
    obtain ⟨c, hc⟩ := meets_of_sum hT 0 (fun c => (r, c)) h1
    exact ⟨_, hc, rfl⟩
  · rw [symp_col v hx, p2 _ c] at h1
    obtain ⟨a, ha⟩ := meets_of_sum hT 1 (fun a => (a, c)) h1
    exact ⟨_, ha, rfl⟩
  · by_contra hS
    have hv' : ∀ j, symp ((cssCode (patchKind h w) (patchRow h w) σ).bin j) v = 0 :=
      fun j => (mem_normalizer _ _).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
    rcases (patch_squares hh hw).odd hh hw σ v hv' hS with h3 | h3
    · rw [symp_row v hz, h3] at h1
      exact one_ne_zero h1
    · rw [symp_col v hx, h3] at h2
      exact one_ne_zero h2

/-- **At most four data qubits support only products of checks** if both sides have length at least five. -/
theorem four_are_checks (hh : 5 ≤ h) (hw : 5 ≤ w) {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space)
    {T : Finset (Fin h × Fin w)} (hT : On T v) (h4 : T.card ≤ 4) : v ∈ (patch h w σ).space := by
  classical
  have free : ∀ {n : ℕ} (f : Fin h × Fin w → Fin n), 5 ≤ n → ¬ ∀ r, ∃ d ∈ T, f d = r := by
    intro n f hn hall
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ T.image f := fun r _ => by
      obtain ⟨d, hd, h2⟩ := hall r
      exact Finset.mem_image.mpr ⟨d, hd, h2⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨h1, h2, h3⟩ := logical_component (x := 0) (z := 0) (by omega) (by omega) (by omega) (by omega) hv hT
  exact h3 (by_contra fun h5 => free _ hh (h1 h5)) (by_contra fun h5 => free _ hw (h2 h5))

/-- **Interior data qubits support only products of checks**, for all lengths of the sides, because they meet neither the outer rows nor
the outer columns. -/
theorem interior_are_checks {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) {T : Finset (Fin h × Fin w)}
    (hT : On T v) (hb : ∀ d ∈ T, ¬ OnBoundary d) : v ∈ (patch h w σ).space := by
  by_cases hv0 : v = 0
  · rw [hv0]
    exact Submodule.zero_mem _
  · obtain ⟨⟨d, t⟩, -⟩ : ∃ c, v c ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hv0 (funext hno)
    have hh : 0 < h := (Nat.zero_le _).trans_lt d.1.2
    have hw : 0 < w := (Nat.zero_le _).trans_lt d.2.2
    obtain ⟨h1, h2, h3⟩ := logical_component (x := 0) (z := 0) hh hw hw hh hv hT
    refine h3 (by_contra fun h5 => ?_) (by_contra fun h5 => ?_)
    · obtain ⟨e, he, h6⟩ := h1 h5 ⟨0, hh⟩
      exact hb e he (Or.inl (congrArg Fin.val h6))
    · obtain ⟨e, he, h6⟩ := h2 h5 ⟨0, hw⟩
      exact hb e he (Or.inr (Or.inr (Or.inl (congrArg Fin.val h6))))

/-- A check is an operator on the corners of its square. -/
lemma check_on (a : Fin (patch h w σ).r) : On (square h w (rowAt a) (colAt a)) ((patch h w σ).bin a) := by
  intro d hd t
  by_contra h1
  refine hd (mem_square.mpr (patchRow_ne_zero.mp fun h2 => h1 ?_))
  change (if t = (bif patchKind h w a then 1 else 0) then patchRow h w a d else 0) = 0
  rw [h2, ite_self]

/-- Four different corners are the whole square. -/
lemma square_of_corners {i j : ℕ} (hi : 0 < i) (hi' : i < h) (hj : 0 < j) (hj' : j < w) {x y z t : Fin h × Fin w} (h1 : Corner i j x)
    (h2 : Corner i j y) (h3 : Corner i j z) (h4 : Corner i j t) (n : x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t) :
    square h w i j = {x, y, z, t} := by
  classical
  symm
  refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact mem_square.mpr h1
    · exact mem_square.mpr h2
    · exact mem_square.mpr h3
    · exact mem_square.mpr h4
  · obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
    rw [card_square hi hi' hj hj', Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n6]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n4, n5⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨n1, n2, n3⟩

/-- **A group with all six output tensors supports two independent stabilizers**, the checks of the two adjacent squares on the output
copy.  This is why the last step of the proof leaves out the output tensor at `c`. -/
theorem six_outputs {p₀ p₁ p₂ : Fin (patch h w σ).r → Option (Fin h × Fin w)} {c : Fin h × Fin w} {a b s : Fin (patch h w σ).r}
    {u y e k q : Fin h × Fin w} (H : Adjacent p₀ p₁ p₂ c a b s u y e k q) (A : Finset (Fin h × Fin w)) {B : Finset (Fin h × Fin w)}
    (hB : ({u, c, y, q, e, k} : Finset (Fin h × Fin w)) ⊆ B) : 2 ≤ mu (patch h w σ).space A B := by
  classical
  have hh : 0 < h := (Nat.zero_le _).trans_lt c.1.2
  have hw : 0 < w := (Nat.zero_le _).trans_lt c.2.2
  have hab : a ≠ b := by
    rintro rfl
    exact H.distA.1 (Option.some_injective _ (H.b₁.symm.trans H.a₁))
  have sa : square h w (rowAt a) (colAt a) = {c, y, e, k} :=
    square_of_corners H.fullA.1 H.fullA.2.1 H.fullA.2.2.1 H.fullA.2.2.2 H.cornA.1 H.cornA.2.1 H.cornA.2.2.1 H.cornA.2.2.2 H.distA
  have sb : square h w (rowAt b) (colAt b) = {u, c, q, e} :=
    square_of_corners H.fullB.1 H.fullB.2.1 H.fullB.2.2.1 H.fullB.2.2.2 H.cornB.1 H.cornB.2.1 H.cornB.2.2.1 H.cornB.2.2.2 H.distB
  have on : ∀ i ∈ ({a, b} : Finset (Fin (patch h w σ).r)), On B ((patch h w σ).bin i) := by
    intro i hi
    refine (check_on i).mono (Finset.Subset.trans ?_ hB)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [sa]
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      tauto
    · rw [Finset.mem_singleton.mp hi, sb]
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      tauto
  have mem : ∀ i ∈ ({a, b} : Finset (Fin (patch h w σ).r)),
      join ((patch h w σ).bin i) 0 ∈ supportedIn (choi (patch h w σ).space) ((B.disjSum A : Finset _) : Set ((Fin h × Fin w) ⊕ (Fin h × Fin w))) := by
    intro i hi
    have h1 : (patch h w σ).bin i ∈ (patch h w σ).space := Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.mem_inf.mpr ⟨mem_choi.mpr ⟨patch_isotropic σ h1, ?_⟩, ?_⟩
    · change (patch h w σ).bin i + 0 ∈ _
      rw [add_zero]
      exact h1
    · intro x hx t
      rcases x with x | x
      · exact on i hi x (fun h2 => hx (Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr h2))) t
      · rfl
  have ind : LinearIndependent (ZMod 2) ![join ((patch h w σ).bin a) 0, join ((patch h w σ).bin b) 0] := by
    have h1 : LinearIndependent (ZMod 2) ((patch h w σ).bin ∘ ![a, b]) := by
      refine (patch_indep hh hw σ).comp _ fun i i' h2 => ?_
      fin_cases i <;> fin_cases i'
      · rfl
      · exact absurd h2 hab
      · exact absurd h2.symm hab
      · rfl
    refine LinearIndependent.of_comp outPart ?_
    convert h1 using 1
    funext i
    fin_cases i <;> rfl
  have h2 := finrank_span_eq_card ind
  rw [Fintype.card_fin] at h2
  unfold mu
  refine (le_of_eq (show 2 = _ from h2.symm)).trans (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact mem a (Finset.mem_insert_self _ _)
  · exact mem b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end Patch

end C3.Legs
