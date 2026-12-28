import C3.New.PatchSupports

/-!
# Patches with both sides at least five

Appendix F, "Two adjacent squares" and "Three middle tensors".  For `h, w ≥ 5` no schedule with three layers passes the
tests.  The argument does not enumerate schedules.

* `second_square`: a central data qubit `c` has an input tensor whose second leg leads to the middle tensor at another data qubit
  `j`.  The group of the middle tensors at `c` and `j` forces the output set `{c, j, g(c), g(j)}` to be the square of the check
  qubit at `j`.
* `adjacent_squares`: with input and output exchanged, `u = f(c)` exists, and the group of the middle tensors at `u` and `c` forces
  `{u, c, g(u), g(c)}` to be the square of the check qubit at `c`.  The two squares are different and share the edge
  `{c, g(c)}`, with `u` and `j` on opposite sides.
* `no_passing_schedule`: the group of the three middle tensors at `u`, `c`, `j` with all its input tensors and five of its six output
  tensors, without `c`, has `|A| + 5` legs and no stabilizer, but at most `|A| + 4` legs connect it to the other tensors.
* `large_four_le`: hence every branch that occurs in an exact circuit has at least four layers with two-qubit operations.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions

/-! ### Groups of middle tensors -/

section General

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The check qubits that interact with a data qubit in `E` in the middle layer. -/
def mids {r : ℕ} (p : Fin r → Option D) (E : Finset D) : Finset (Fin r) := Finset.univ.filter fun a => ∃ d ∈ E, p a = some d

lemma mem_mids {r : ℕ} {p : Fin r → Option D} {E : Finset D} {a : Fin r} : a ∈ mids p E ↔ ∃ d ∈ E, p a = some d := by
  unfold mids
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

lemma mids_iff {r : ℕ} {p : Fin r → Option D} {E : Finset D} (a : Fin r) (d : D) (h : p a = some d) : a ∈ mids p E ↔ d ∈ E := by
  rw [mem_mids]
  constructor
  · rintro ⟨d', h1, h2⟩
    rw [h] at h2
    exact Option.some_injective _ h2 ▸ h1
  · exact fun h1 => ⟨d, h1, h⟩

/-- Every selected tensor with all its legs in the group forces a stabilizer. -/
def Forced (C : PauliList D) (p₀ p₁ p₂ : Fin C.r → Option D) : Prop :=
  ∀ (E : Finset D) (M : Finset (Fin C.r)), (∀ a d, p₁ a = some d → (a ∈ M ↔ d ∈ E)) → ∀ d ∈ E, (∀ a, p₀ a = some d → a ∈ M) →
    ∃ v ∈ normalizer C.space, v ≠ 0 ∧ (On (star p₀ E M) v ∨ On (star p₂ E M) v)

lemma forced_of_passes {C : PauliList D} (hC : C.Commuting) {p₀ p₁ p₂ : Fin C.r → Option D} (hP : Passes C p₀ p₁ p₂)
    (h₀ : IsLayer C p₀) (h₂ : IsLayer C p₂) : Forced C p₀ p₁ p₂ ∧ Forced C p₂ p₁ p₀ :=
  ⟨fun _ _ hM _ hd h => star_stabilizer hC hP h₀ h₂ hM hd (Or.inl h), fun _ _ hM _ hd h => by
    obtain ⟨v, h1, h2, h3⟩ := star_stabilizer hC hP h₀ h₂ hM hd (Or.inr h)
    exact ⟨v, h1, h2, h3.symm⟩⟩

lemma On.mono {A B : Finset D} {v : BinVec D} (h : On A v) (hAB : A ⊆ B) : On B v := fun d hd t => h d (fun h1 => hd (hAB h1)) t

/-- Four elements that contain a set with four elements are distinct. -/
lemma four_distinct {T : Finset D} (hT : T.card = 4) {a b c d : D} (h : T ⊆ {a, b, c, d}) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ x y z : D, ¬ T ⊆ {x, y, z} := fun x y z h1 => by
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_three
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact key a c d (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  · exact key a b d (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  · exact key a b c (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  · exact key a b d (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  · exact key a b c (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  · exact key a b c (h.trans fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)

/-- The legs between the group and the rest if one output tensor is left out whose only leg to the group is the one along its
data qubit. -/
lemma sum_loss_erase {r : ℕ} {p : Fin r → Option D} (hp : ∀ a a' d, p a = some d → p a' = some d → a = a') {E : Finset D}
    {M : Finset (Fin r)} {c : D} (hc : c ∈ E) (h : ∀ a ∈ M, p a ≠ some c) :
    ∑ d, loss p ((star p E M).erase c) E M d ≤ (star p E M).card := by
  have h1 : ∀ d, loss p ((star p E M).erase c) E M d ≤ if d ∈ star p E M then 1 else 0 := by
    intro d
    by_cases hd : d = c
    · subst hd
      rw [if_pos (mem_star.mpr (Or.inl hc))]
      unfold loss
      rw [Finset.sum_eq_zero fun a _ => ?_]
      · simp [hc, far]
      · split_ifs with h2
        · have h3 : a ∉ M := fun h3 => h a h3 h2
          simp [h3, far]
        · rfl
    · refine le_trans (le_of_eq ?_) (loss_star_le hp E M d)
      have h2 : decide (d ∈ (star p E M).erase c) = decide (d ∈ star p E M) :=
        decide_eq_decide.mpr (Finset.mem_erase.trans (and_iff_right hd))
      unfold loss
      rw [h2]
  refine (Finset.sum_le_sum fun d _ => h1 d).trans (le_of_eq ?_)
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]

end General

/-! ### Squares -/

section Patch

variable {h w : ℕ}

/-- A central data qubit: every data qubit that shares a check with it is interior. -/
def Central (c : Fin h × Fin w) : Prop := 2 ≤ (c.1 : ℕ) ∧ (c.1 : ℕ) + 3 ≤ h ∧ 2 ≤ (c.2 : ℕ) ∧ (c.2 : ℕ) + 3 ≤ w

lemma Central.interior {c d : Fin h × Fin w} (hc : Central c) {i j : ℕ} (h1 : Corner i j c) (h2 : Corner i j d) : ¬ OnBoundary d := by
  unfold Central at hc
  unfold Corner at h1 h2
  unfold OnBoundary
  omega

lemma Central.self {c : Fin h × Fin w} (hc : Central c) : ¬ OnBoundary c := by
  unfold Central at hc
  unfold OnBoundary
  omega

lemma ne_iff {c d : Fin h × Fin w} : c ≠ d ↔ (c.1 : ℕ) ≠ d.1 ∨ (c.2 : ℕ) ≠ d.2 := by
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    exact h1 (Prod.ext (Fin.ext h2.1) (Fin.ext h2.2))
  · rintro (h1 | h1) rfl
    · exact h1 rfl
    · exact h1 rfl

/-- Three corners determine a square. -/
lemma same_square {i j i' j' : ℕ} {x y z : Fin h × Fin w} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (x1 : Corner i j x) (y1 : Corner i j y)
    (z1 : Corner i j z) (x2 : Corner i' j' x) (y2 : Corner i' j' y) (z2 : Corner i' j' z) : i = i' ∧ j = j' := by
  rw [ne_iff] at hxy hxz hyz
  unfold Corner at *
  constructor
  · by_contra hne
    have h1 : (x.1 : ℕ) = y.1 := by omega
    have h2 : (x.1 : ℕ) = z.1 := by omega
    omega
  · by_contra hne
    have h1 : (x.2 : ℕ) = y.2 := by omega
    have h2 : (x.2 : ℕ) = z.2 := by omega
    omega

variable {σ : Fin (Fintype.card (Cell h w)) → ZMod 2}

/-- The row index of the square of a check qubit. -/
noncomputable def rowAt (a : Fin (patch h w σ).r) : ℕ := (patchCell h w a).1.1

/-- The column index of the square of a check qubit. -/
noncomputable def colAt (a : Fin (patch h w σ).r) : ℕ := (patchCell h w a).1.2

/-- The data qubits that interact with a check qubit are corners of its square. -/
lemma corner_of {p : Fin (patch h w σ).r → Option (Fin h × Fin w)} (hp : IsLayer (patch h w σ) p) {a : Fin (patch h w σ).r}
    {d : Fin h × Fin w} (hd : p a = some d) : Corner (rowAt a) (colAt a) d :=
  patchRow_ne_zero.mp (tanner_css_adj.mp (hp.adj a d hd))

/-- Different check qubits have different squares. -/
lemma cell_inj {a b : Fin (patch h w σ).r} (h1 : rowAt a = rowAt b) (h2 : colAt a = colAt b) : a = b :=
  (patchCell h w).injective (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))

/-- At most three data qubits, of which at most one lies on the boundary, support no Pauli operator other than the identity that
commutes with all checks. -/
lemma three_none (hh : 5 ≤ h) (hw : 5 ≤ w) {T : Finset (Fin h × Fin w)} (h3 : T.card ≤ 3) (hb : (T.filter fun d => OnBoundary d).card ≤ 1)
    {v : BinVec (Fin h × Fin w)} (hv : v ∈ normalizer (patch h w σ).space) (hv0 : v ≠ 0) : ¬ On T v := fun hT => by
  obtain ⟨i, j, hi, hi', hj, hj', h1⟩ := full_square_of_four σ hh hw hv hv0 hT (by omega) hb
  have h2 := card_square (h := h) (w := w) hi hi' hj hj'
  rw [← h1] at h2
  omega

lemma no_boundary {T : Finset (Fin h × Fin w)} (h1 : ∀ d ∈ T, ¬ OnBoundary d) : (T.filter fun d => OnBoundary d).card ≤ 1 := by
  rw [Finset.filter_eq_empty_iff.mpr fun e he => h1 e he, Finset.card_empty]
  exact Nat.zero_le _

/-- At most one element on the boundary, if all but one are interior. -/
lemma one_boundary {T : Finset (Fin h × Fin w)} (x : Fin h × Fin w) (h1 : ∀ d ∈ T, d ≠ x → ¬ OnBoundary d) :
    (T.filter fun d => OnBoundary d).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.mp ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.mp hb
  have ea : a = x := by_contra fun h2 => h1 a a1 h2 a2
  have eb : b = x := by_contra fun h2 => h1 b b1 h2 b2
  rw [ea, eb]

/-! ### Two adjacent squares -/

variable {p₀ p₁ p₂ : Fin (patch h w σ).r → Option (Fin h × Fin w)}

/-- **The second square of a central data qubit.**  The second leg of the input tensor `c` leads to the middle tensor at a data qubit
`j ≠ c`, and the output set `{c, j, g(c), g(j)}` consists of four different data qubits, the corners of the square of the check
qubit `a` at `j`.  In particular `g(c)` exists. -/
theorem second_square (hh : 5 ≤ h) (hw : 5 ≤ w) (h₀ : IsLayer (patch h w σ) p₀) (h₁ : IsLayer (patch h w σ) p₁) (h₂ : IsLayer (patch h w σ) p₂)
    (hF : Forced (patch h w σ) p₀ p₁ p₂) {c : Fin h × Fin w} (hc : Central c) :
    ∃ (a b : Fin (patch h w σ).r) (j e k : Fin h × Fin w), p₀ a = some c ∧ p₁ a = some j ∧ p₂ a = some k ∧ p₁ b = some c ∧ p₂ b = some e ∧
      (0 < rowAt a ∧ rowAt a < h ∧ 0 < colAt a ∧ colAt a < w) ∧ Corner (rowAt a) (colAt a) e ∧
      c ≠ j ∧ c ≠ e ∧ c ≠ k ∧ j ≠ e ∧ j ≠ k ∧ e ≠ k := by
  classical
  -- the star of the middle tensor at `c`
  have own : ∀ {p : Fin (patch h w σ).r → Option (Fin h × Fin w)}, IsLayer (patch h w σ) p → ∃ x, star p {c} (mids p₁ {c}) ⊆ {c, x} := by
    intro p hp
    by_cases hb : ∃ b, p₁ b = some c ∧ ∃ x, p b = some x
    · obtain ⟨b, hb1, x, hx⟩ := hb
      refine ⟨x, fun d hd => ?_⟩
      rcases mem_star.mp hd with h1 | ⟨a, h1, h2⟩
      · rw [Finset.mem_singleton] at h1
        rw [h1]
        exact Finset.mem_insert_self _ _
      · obtain ⟨d', h3, h4⟩ := mem_mids.mp h1
        rw [Finset.mem_singleton] at h3
        rw [h3] at h4
        rw [h₁.inj a b c h4 hb1, hx] at h2
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Option.some_injective _ h2).symm
    · refine ⟨c, fun d hd => ?_⟩
      rcases mem_star.mp hd with h1 | ⟨a, h1, h2⟩
      · rw [Finset.mem_singleton] at h1
        rw [h1]
        exact Finset.mem_insert_self _ _
      · obtain ⟨d', h3, h4⟩ := mem_mids.mp h1
        rw [Finset.mem_singleton] at h3
        rw [h3] at h4
        exact absurd ⟨a, h4, d, h2⟩ hb
  have inner : ∀ {p : Fin (patch h w σ).r → Option (Fin h × Fin w)}, IsLayer (patch h w σ) p → ∀ {a d}, p₁ a = some c ∨ p₀ a = some c →
      p a = some d → ¬ OnBoundary d := by
    intro p hp a d ha hd
    rcases ha with ha | ha
    · exact hc.interior (corner_of h₁ ha) (corner_of hp hd)
    · exact hc.interior (corner_of h₀ ha) (corner_of hp hd)
  have ownIn : ∀ {p : Fin (patch h w σ).r → Option (Fin h × Fin w)}, IsLayer (patch h w σ) p → ∀ d ∈ star p {c} (mids p₁ {c}), ¬ OnBoundary d := by
    intro p hp d hd
    rcases mem_star.mp hd with h1 | ⟨a, h1, h2⟩
    · rw [Finset.mem_singleton] at h1
      rw [h1]
      exact hc.self
    · obtain ⟨d', h3, h4⟩ := mem_mids.mp h1
      rw [Finset.mem_singleton] at h3
      rw [h3] at h4
      exact inner hp (Or.inl h4) h2
  have hcc : c ∈ ({c} : Finset (Fin h × Fin w)) := Finset.mem_singleton_self c
  -- the second leg exists and leads to another middle tensor
  obtain ⟨a, ha0, ha1⟩ : ∃ a, p₀ a = some c ∧ p₁ a ≠ some c := by
    by_contra hno
    push Not at hno
    obtain ⟨v, hv, hv0, hon⟩ := hF {c} (mids p₁ {c}) mids_iff c hcc fun a ha => mem_mids.mpr ⟨c, hcc, hno a ha⟩
    have small : ∀ {p : Fin (patch h w σ).r → Option (Fin h × Fin w)}, IsLayer (patch h w σ) p → ¬ On (star p {c} (mids p₁ {c})) v := by
      intro p hp
      obtain ⟨x, hx⟩ := own hp
      refine three_none hh hw ?_ (no_boundary (ownIn hp)) hv hv0
      exact ((Finset.card_le_card hx).trans Finset.card_le_two).trans (by norm_num)
    rcases hon with hon | hon
    · exact small h₀ hon
    · exact small h₂ hon
  -- this middle tensor is not that of an idle check qubit
  obtain ⟨j, hj⟩ : ∃ j, p₁ a = some j := by
    by_contra hno
    have hnone : p₁ a = none := Option.eq_none_iff_forall_ne_some.mpr fun j hj => hno ⟨j, hj⟩
    obtain ⟨v, hv, hv0, hon⟩ := hF {c} (insert a (mids p₁ {c})) (fun a' d h1 => by
        rw [Finset.mem_insert, ← mids_iff a' d h1]
        refine or_iff_right ?_
        rintro rfl
        rw [hnone] at h1
        cases h1) c hcc fun a' ha' => Finset.mem_insert.mpr (Or.inl (h₀.inj a' a c ha' ha0))
    rcases hon with hon | hon
    · obtain ⟨x, hx⟩ := own h₀
      have hsub : star p₀ {c} (insert a (mids p₁ {c})) ⊆ star p₀ {c} (mids p₁ {c}) := by
        intro d hd
        rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
        · exact mem_star.mpr (Or.inl h1)
        · rcases Finset.mem_insert.mp h1 with rfl | h1
          · rw [ha0] at h2
            exact mem_star.mpr (Or.inl (by rw [← Option.some_injective _ h2]; exact hcc))
          · exact mem_star.mpr (Or.inr ⟨a', h1, h2⟩)
      refine three_none hh hw ?_ (no_boundary (ownIn h₀)) hv hv0 (hon.mono hsub)
      exact ((Finset.card_le_card hx).trans Finset.card_le_two).trans (by norm_num)
    · obtain ⟨x, hx⟩ := own h₂
      have hsub : star p₂ {c} (insert a (mids p₁ {c})) ⊆ star p₂ {c} (mids p₁ {c}) ∪ (p₂ a).toFinset := by
        intro d hd
        rw [Finset.mem_union, Option.mem_toFinset]
        rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
        · exact Or.inl (mem_star.mpr (Or.inl h1))
        · rcases Finset.mem_insert.mp h1 with rfl | h1
          · exact Or.inr h2
          · exact Or.inl (mem_star.mpr (Or.inr ⟨a', h1, h2⟩))
      have hcard : (p₂ a).toFinset.card ≤ 1 := by
        cases p₂ a <;> simp
      refine three_none hh hw ?_ (no_boundary fun d hd => ?_) hv hv0 (hon.mono hsub)
      · have h1 := Finset.card_union_le (star p₂ {c} (mids p₁ {c})) (p₂ a).toFinset
        have h2 := (Finset.card_le_card hx).trans Finset.card_le_two
        omega
      · rcases Finset.mem_union.mp hd with h1 | h1
        · exact ownIn h₂ d h1
        · exact inner h₂ (Or.inr ha0) (Option.mem_toFinset.mp h1)
  have hjc : j ≠ c := by
    rintro rfl
    exact ha1 hj
  -- the group of the middle tensors at `c` and `j`
  have hEc : c ∈ ({c, j} : Finset (Fin h × Fin w)) := Finset.mem_insert_self _ _
  have hEj : j ∈ ({c, j} : Finset (Fin h × Fin w)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hjin : ¬ OnBoundary j := inner h₁ (Or.inr ha0) hj
  obtain ⟨v, hv, hv0, hon⟩ := hF {c, j} (mids p₁ {c, j}) mids_iff c hEc fun a' ha' => by
    rw [h₀.inj a' a c ha' ha0]
    exact mem_mids.mpr ⟨j, hEj, hj⟩
  have hM : ∀ a' ∈ mids p₁ {c, j}, p₁ a' = some c ∨ a' = a := by
    intro a' h1
    obtain ⟨d, h2, h3⟩ := mem_mids.mp h1
    rcases Finset.mem_insert.mp h2 with rfl | h2
    · exact Or.inl h3
    · rw [Finset.mem_singleton.mp h2] at h3
      exact Or.inr (h₁.inj a' a j h3 hj)
  rcases hon with hon | hon
  · exfalso
    obtain ⟨x, hx⟩ := own h₀
    have hsub : star p₀ {c, j} (mids p₁ {c, j}) ⊆ insert j (star p₀ {c} (mids p₁ {c})) := by
      intro d hd
      rw [Finset.mem_insert]
      rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact Or.inr (mem_star.mpr (Or.inl hcc))
        · exact Or.inl (Finset.mem_singleton.mp h1)
      · rcases hM a' h1 with h3 | rfl
        · exact Or.inr (mem_star.mpr (Or.inr ⟨a', mem_mids.mpr ⟨c, hcc, h3⟩, h2⟩))
        · rw [ha0] at h2
          exact Or.inr (mem_star.mpr (Or.inl (by rw [← Option.some_injective _ h2]; exact hcc)))
    refine three_none hh hw ?_ (no_boundary fun d hd => ?_) hv hv0 (hon.mono hsub)
    · have h1 := Finset.card_insert_le j (star p₀ {c} (mids p₁ {c}))
      have h2 := (Finset.card_le_card hx).trans Finset.card_le_two
      omega
    · rcases Finset.mem_insert.mp hd with rfl | h1
      · exact hjin
      · exact ownIn h₀ d h1
  · set T := star p₂ {c, j} (mids p₁ {c, j}) with hT
    have hTin : ∀ d ∈ T, ¬ OnBoundary d := by
      intro d hd
      rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact hc.self
        · rw [Finset.mem_singleton.mp h1]
          exact hjin
      · rcases hM a' h1 with h3 | rfl
        · exact inner h₂ (Or.inl h3) h2
        · exact inner h₂ (Or.inr ha0) h2
    -- the elements of the output set
    have cover : ∀ x y : Fin h × Fin w, (∀ b, p₁ b = some c → ∀ d, p₂ b = some d → d = x) → (∀ d, p₂ a = some d → d = y) → T ⊆ {c, j, x, y} := by
      intro x y hx hy d hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1))
      · rcases hM a' h1 with h3 | rfl
        · exact Or.inr (Or.inr (Or.inl (hx a' h3 d h2)))
        · exact Or.inr (Or.inr (Or.inr (hy d h2)))
    obtain ⟨x, hx⟩ : ∃ x, ∀ b, p₁ b = some c → ∀ d, p₂ b = some d → d = x := by
      by_cases h1 : ∃ b x, p₁ b = some c ∧ p₂ b = some x
      · obtain ⟨b, x, h2, h3⟩ := h1
        refine ⟨x, fun b' h4 d h5 => ?_⟩
        rw [h₁.inj b' b c h4 h2, h3] at h5
        exact (Option.some_injective _ h5).symm
      · exact ⟨c, fun b h2 d h3 => absurd ⟨b, d, h2, h3⟩ h1⟩
    obtain ⟨y, hy⟩ : ∃ y, ∀ d, p₂ a = some d → d = y := by
      cases h1 : p₂ a with
      | none => exact ⟨c, fun d h2 => by cases h2⟩
      | some y => exact ⟨y, fun d h2 => (Option.some_injective _ h2).symm⟩
    have hT4 : T.card ≤ 4 := (Finset.card_le_card (cover x y hx hy)).trans Finset.card_le_four
    obtain ⟨i', j', hi, hi', hj1, hj2, hsq⟩ := full_square_of_four σ hh hw hv hv0 hon hT4 (no_boundary hTin)
    have hc4 : T.card = 4 := by rw [hsq]; exact card_square hi hi' hj1 hj2
    -- both data qubits of the last layer are present
    obtain ⟨b, e, hb, he⟩ : ∃ b e, p₁ b = some c ∧ p₂ b = some e := by
      by_contra hno
      push Not at hno
      have h1 := cover c y (fun b h2 d h3 => absurd h3 (hno b d h2)) hy
      exact (four_distinct hc4 h1).2.1 rfl
    obtain ⟨k, hk⟩ : ∃ k, p₂ a = some k := by
      by_contra hno
      push Not at hno
      have h1 := cover x c hx fun d h2 => absurd h2 (hno d)
      exact (four_distinct hc4 h1).2.2.1 rfl
    have hsub := cover e k (fun b' h2 d h3 => by
        rw [h₁.inj b' b c h2 hb, he] at h3
        exact (Option.some_injective _ h3).symm) fun d h2 => by
      rw [hk] at h2
      exact (Option.some_injective _ h2).symm
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_distinct hc4 hsub
    have hmem : ∀ d ∈ T, Corner i' j' d := fun d hd => mem_square.mp (hsq ▸ hd)
    have c1 := hmem c (mem_star.mpr (Or.inl hEc))
    have c2 := hmem j (mem_star.mpr (Or.inl hEj))
    have c3 := hmem k (mem_star.mpr (Or.inr ⟨a, mem_mids.mpr ⟨j, hEj, hj⟩, hk⟩))
    have c4 := hmem e (mem_star.mpr (Or.inr ⟨b, mem_mids.mpr ⟨c, hEc, hb⟩, he⟩))
    obtain ⟨e1, e2⟩ := same_square n1 n3 n5 c1 c2 c3 (corner_of h₀ ha0) (corner_of h₁ hj) (corner_of h₂ hk)
    subst e1
    subst e2
    exact ⟨a, b, j, e, k, ha0, hj, hk, hb, he, ⟨hi, hi', hj1, hj2⟩, c4, n1, n2, n3, n4, n5, n6⟩

/-- The middle tensors at `u`, `c` and `y` with the squares of the check qubits `b` at `c` and `a` at `y`.  In the notation of the text,
`u = f(c)`, `e = g(c)`, `q = g(u)`, `c = f(y)`, `k = g(y)`, and `y` is the data qubit `j`. -/
structure Adjacent (p₀ p₁ p₂ : Fin (patch h w σ).r → Option (Fin h × Fin w)) (c : Fin h × Fin w) (a b s : Fin (patch h w σ).r)
    (u y e k q : Fin h × Fin w) : Prop where
  a₀ : p₀ a = some c
  a₁ : p₁ a = some y
  a₂ : p₂ a = some k
  b₀ : p₀ b = some u
  b₁ : p₁ b = some c
  b₂ : p₂ b = some e
  s₁ : p₁ s = some u
  s₂ : p₂ s = some q
  fullA : 0 < rowAt a ∧ rowAt a < h ∧ 0 < colAt a ∧ colAt a < w
  fullB : 0 < rowAt b ∧ rowAt b < h ∧ 0 < colAt b ∧ colAt b < w
  cornA : Corner (rowAt a) (colAt a) c ∧ Corner (rowAt a) (colAt a) y ∧ Corner (rowAt a) (colAt a) e ∧ Corner (rowAt a) (colAt a) k
  cornB : Corner (rowAt b) (colAt b) u ∧ Corner (rowAt b) (colAt b) c ∧ Corner (rowAt b) (colAt b) q ∧ Corner (rowAt b) (colAt b) e
  distA : c ≠ y ∧ c ≠ e ∧ c ≠ k ∧ y ≠ e ∧ y ≠ k ∧ e ≠ k
  distB : u ≠ c ∧ u ≠ q ∧ u ≠ e ∧ c ≠ q ∧ c ≠ e ∧ q ≠ e

/-- **Two adjacent squares.**  For a central data qubit `c`, the output sets `{c, j, g(c), g(j)}` and `{u, c, g(u), g(c)}` with `u = f(c)` are
the squares of the check qubits at `j` and at `c`. -/
theorem adjacent_squares (hh : 5 ≤ h) (hw : 5 ≤ w) (h₀ : IsLayer (patch h w σ) p₀) (h₁ : IsLayer (patch h w σ) p₁) (h₂ : IsLayer (patch h w σ) p₂)
    (hF : Forced (patch h w σ) p₀ p₁ p₂) (hF' : Forced (patch h w σ) p₂ p₁ p₀) {c : Fin h × Fin w} (hc : Central c) :
    ∃ a b s u y e k q, Adjacent p₀ p₁ p₂ c a b s u y e k q := by
  classical
  obtain ⟨a, b, y, e, k, a0, a1, a2, b1, b2, fullA, ce, n1, n2, n3, n4, n5, n6⟩ := second_square hh hw h₀ h₁ h₂ hF hc
  -- time reversal shows that `u = f(c)` exists
  obtain ⟨-, b', -, u, -, -, -, -, b1', b0', -⟩ := second_square hh hw h₂ h₁ h₀ hF' hc
  obtain rfl := h₁.inj b' b c b1' b1
  have hEu : u ∈ ({u, c} : Finset (Fin h × Fin w)) := Finset.mem_insert_self _ _
  have hEc : c ∈ ({u, c} : Finset (Fin h × Fin w)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have cb := corner_of h₁ b1
  have hui : ¬ OnBoundary u := hc.interior cb (corner_of h₀ b0')
  have hei : ¬ OnBoundary e := hc.interior cb (corner_of h₂ b2)
  -- the group of the middle tensors at `u` and `c`
  obtain ⟨v, hv, hv0, hon⟩ := hF {u, c} (mids p₁ {u, c}) mids_iff u hEu fun a' ha' => by
    rw [h₀.inj a' b' u ha' b0']
    exact mem_mids.mpr ⟨c, hEc, b1⟩
  have hM : ∀ a' ∈ mids p₁ {u, c}, p₁ a' = some u ∨ a' = b' := by
    intro a' h1
    obtain ⟨d, h2, h3⟩ := mem_mids.mp h1
    rcases Finset.mem_insert.mp h2 with rfl | h2
    · exact Or.inl h3
    · rw [Finset.mem_singleton.mp h2] at h3
      exact Or.inr (h₁.inj a' b' c h3 b1)
  have at_u : ∀ {p : Fin (patch h w σ).r → Option (Fin h × Fin w)}, ∃ x, ∀ s, p₁ s = some u → ∀ d, p s = some d → d = x := by
    intro p
    by_cases h1 : ∃ s x, p₁ s = some u ∧ p s = some x
    · obtain ⟨s, x, h2, h3⟩ := h1
      refine ⟨x, fun s' h4 d h5 => ?_⟩
      rw [h₁.inj s' s u h4 h2, h3] at h5
      exact (Option.some_injective _ h5).symm
    · exact ⟨c, fun s h2 d h3 => absurd ⟨s, d, h2, h3⟩ h1⟩
  rcases hon with hon | hon
  · exfalso
    obtain ⟨x, hx⟩ := at_u (p := p₀)
    have hsub : star p₀ {u, c} (mids p₁ {u, c}) ⊆ {u, c, x} := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1))
      · rcases hM a' h1 with h3 | rfl
        · exact Or.inr (Or.inr (hx a' h3 d h2))
        · rw [b0'] at h2
          exact Or.inl (Option.some_injective _ h2).symm
    refine three_none hh hw Finset.card_le_three (one_boundary x fun d hd hne => ?_) hv hv0 (hon.mono hsub)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hui
    · exact hc.self
    · exact absurd rfl hne
  · set T := star p₂ {u, c} (mids p₁ {u, c}) with hT
    have cover : ∀ x, (∀ s, p₁ s = some u → ∀ d, p₂ s = some d → d = x) → T ⊆ {u, c, x, e} := by
      intro x hx d hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1))
      · rcases hM a' h1 with h3 | rfl
        · exact Or.inr (Or.inr (Or.inl (hx a' h3 d h2)))
        · rw [b2] at h2
          exact Or.inr (Or.inr (Or.inr (Option.some_injective _ h2).symm))
    obtain ⟨x, hx⟩ := at_u (p := p₂)
    have hb : (T.filter fun d => OnBoundary d).card ≤ 1 := one_boundary x fun d hd hne => by
      have h1 := cover x hx hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · exact hui
      · exact hc.self
      · exact absurd rfl hne
      · exact hei
    obtain ⟨i', j', hi, hi', hj1, hj2, hsq⟩ := full_square_of_four σ hh hw hv hv0 hon
      ((Finset.card_le_card (cover x hx)).trans Finset.card_le_four) hb
    have hc4 : T.card = 4 := by rw [hsq]; exact card_square hi hi' hj1 hj2
    obtain ⟨s, q, hs, hq⟩ : ∃ s q, p₁ s = some u ∧ p₂ s = some q := by
      by_contra hno
      push Not at hno
      exact (four_distinct hc4 (cover u fun s h2 d h3 => absurd h3 (hno s d h2))).2.1 rfl
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := four_distinct hc4 (cover q fun s' h2 d h3 => by
      rw [h₁.inj s' s u h2 hs, hq] at h3
      exact (Option.some_injective _ h3).symm)
    have hmem : ∀ d ∈ T, Corner i' j' d := fun d hd => mem_square.mp (hsq ▸ hd)
    have c1 := hmem u (mem_star.mpr (Or.inl hEu))
    have c2 := hmem c (mem_star.mpr (Or.inl hEc))
    have c3 := hmem e (mem_star.mpr (Or.inr ⟨b', mem_mids.mpr ⟨c, hEc, b1⟩, b2⟩))
    have c4 := hmem q (mem_star.mpr (Or.inr ⟨s, mem_mids.mpr ⟨u, hEu, hs⟩, hq⟩))
    obtain ⟨e1, e2⟩ := same_square m1 m3 m5 c1 c2 c3 (corner_of h₀ b0') cb (corner_of h₂ b2)
    subst e1
    subst e2
    exact ⟨a, b', s, u, y, e, k, q, ⟨a0, a1, a2, b0', b1, b2, hs, hq, fullA, ⟨hi, hi', hj1, hj2⟩,
      ⟨corner_of h₀ a0, corner_of h₁ a1, ce, corner_of h₂ a2⟩, ⟨c1, c2, c4, c3⟩, ⟨n1, n2, n3, n4, n5, n6⟩, ⟨m1, m2, m3, m4, m5, m6⟩⟩⟩

/-- Two different squares share at most one row and at most one column. -/
lemma meet {i i' x y : ℕ} (hi : i ≠ i') (x1 : x = i ∨ x + 1 = i) (x2 : x = i' ∨ x + 1 = i') (y1 : y = i ∨ y + 1 = i) (y2 : y = i' ∨ y + 1 = i') :
    x = y := by omega

/-- A corner that is not on the edge `{c, e}` lies in the other column. -/
lemma off_edge {i : ℕ} {c e x : Fin h × Fin w} (hc : (c.1 : ℕ) = i ∨ (c.1 : ℕ) + 1 = i) (he : (e.1 : ℕ) = i ∨ (e.1 : ℕ) + 1 = i)
    (hx : (x.1 : ℕ) = i ∨ (x.1 : ℕ) + 1 = i) (h1 : (c.2 : ℕ) = e.2) (h2 : c ≠ e) (h3 : x ≠ c) (h4 : x ≠ e) : (x.2 : ℕ) ≠ c.2 := by
  rw [ne_iff] at h2 h3 h4
  omega

/-- The same for rows. -/
lemma off_edge' {j : ℕ} {c e x : Fin h × Fin w} (hc : (c.2 : ℕ) = j ∨ (c.2 : ℕ) + 1 = j) (he : (e.2 : ℕ) = j ∨ (e.2 : ℕ) + 1 = j)
    (hx : (x.2 : ℕ) = j ∨ (x.2 : ℕ) + 1 = j) (h1 : (c.1 : ℕ) = e.1) (h2 : c ≠ e) (h3 : x ≠ c) (h4 : x ≠ e) : (x.1 : ℕ) ≠ c.1 := by
  rw [ne_iff] at h2 h3 h4
  omega

/-- The other line of a square. -/
lemma other {i x y z : ℕ} (hx : x = i ∨ x + 1 = i) (hy : y = i ∨ y + 1 = i) (hz : z = i ∨ z + 1 = i) (h1 : x ≠ z) (h2 : y ≠ z) : x = y := by
  omega

/-- The other lines of two squares that share the line `m` are on opposite sides of it. -/
lemma sides {i i' m y u : ℕ} (hi : i ≠ i') (m1 : m = i ∨ m + 1 = i) (m2 : m = i' ∨ m + 1 = i') (y1 : y = i ∨ y + 1 = i) (u1 : u = i' ∨ u + 1 = i')
    (h1 : y ≠ m) (h2 : u ≠ m) : (u + 1 = m ∧ y = m + 1) ∨ (u = m + 1 ∧ y + 1 = m) := by
  omega

/-- **The configuration of the two squares.**  They share the edge `{c, e}`, and `{u, q}` and `{y, k}` lie on opposite sides of it, for
columns or for rows. -/
theorem Adjacent.opposite {c : Fin h × Fin w} {a b s : Fin (patch h w σ).r} {u y e k q : Fin h × Fin w}
    (H : Adjacent p₀ p₁ p₂ c a b s u y e k q) :
    (((c.2 : ℕ) = e.2 ∧ (u.2 : ℕ) = q.2 ∧ (y.2 : ℕ) = k.2) ∧ (((u.2 : ℕ) + 1 = c.2 ∧ (y.2 : ℕ) = c.2 + 1) ∨ ((u.2 : ℕ) = c.2 + 1 ∧ (y.2 : ℕ) + 1 = c.2))) ∨
    (((c.1 : ℕ) = e.1 ∧ (u.1 : ℕ) = q.1 ∧ (y.1 : ℕ) = k.1) ∧ (((u.1 : ℕ) + 1 = c.1 ∧ (y.1 : ℕ) = c.1 + 1) ∨ ((u.1 : ℕ) = c.1 + 1 ∧ (y.1 : ℕ) + 1 = c.1))) := by
  have hne : rowAt a ≠ rowAt b ∨ colAt a ≠ colAt b := by
    by_contra h1
    push Not at h1
    have h2 := H.a₁
    rw [cell_inj h1.1 h1.2, H.b₁] at h2
    exact H.distA.1 (Option.some_injective _ h2)
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩⟩ := H.cornA
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩⟩ := H.cornB
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := H.distA
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := H.distB
  generalize rowAt a = i at *
  generalize colAt a = j at *
  generalize rowAt b = i' at *
  generalize colAt b = j' at *
  by_cases hi : i = i'
  · subst hi
    have hj : j ≠ j' := hne.resolve_left fun h1 => h1 rfl
    have h1 : (c.2 : ℕ) = e.2 := meet hj a2 b4 a6 b8
    have h2 := off_edge b3 b7 b1 h1 m5 m1 m3
    have h3 := off_edge b3 b7 b5 h1 m5 m4.symm m6
    have h4 := off_edge a1 a5 a3 h1 n2 n1.symm n4
    have h5 := off_edge a1 a5 a7 h1 n2 n3.symm n6.symm
    exact Or.inl ⟨⟨h1, other b2 b6 b4 h2 h3, other a4 a8 a2 h4 h5⟩, sides hj a2 b4 a4 b2 h4 h2⟩
  · have h1 : (c.1 : ℕ) = e.1 := meet hi a1 b3 a5 b7
    have hj : j = j' := by
      by_contra hj
      have h2 : (c.2 : ℕ) = e.2 := meet hj a2 b4 a6 b8
      exact n2 (Prod.ext (Fin.ext h1) (Fin.ext h2))
    subst hj
    have h2 := off_edge' b4 b8 b2 h1 m5 m1 m3
    have h3 := off_edge' b4 b8 b6 h1 m5 m4.symm m6
    have h4 := off_edge' a2 a6 a4 h1 n2 n1.symm n4
    have h5 := off_edge' a2 a6 a8 h1 n2 n3.symm n6.symm
    exact Or.inr ⟨⟨h1, other b1 b5 b3 h2 h3, other a3 a7 a1 h4 h5⟩, sides hi a1 b3 a3 b1 h4 h2⟩

/-- The data qubit `f(u)`, if present, is none of `u`, `c`, `y`: the check qubits at `u`, `c`, `y` are different, and no check qubit
is adjacent to both `u` and `y`. -/
lemma Adjacent.first_partner {c : Fin h × Fin w} {a b s : Fin (patch h w σ).r} {u y e k q : Fin h × Fin w}
    (h₀ : IsLayer (patch h w σ) p₀) (h₁ : IsLayer (patch h w σ) p₁) (H : Adjacent p₀ p₁ p₂ c a b s u y e k q) {x : Fin h × Fin w}
    (hx : p₀ s = some x) : x ≠ u ∧ x ≠ c ∧ x ≠ y := by
  have hop := H.opposite
  have huy : ∀ i j, Corner i j u → ¬ Corner i j y := fun i j h1 h2 => by
    unfold Corner at h1 h2
    omega
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 := H.s₁
    rw [h₀.inj s b x hx H.b₀, H.b₁] at h1
    exact H.distB.1 (Option.some_injective _ h1).symm
  · rintro rfl
    have h1 := H.s₁
    rw [h₀.inj s a x hx H.a₀, H.a₁] at h1
    have h2 := Option.some_injective _ h1
    subst h2
    exact huy _ _ H.cornA.2.1 H.cornA.2.1
  · rintro rfl
    exact huy _ _ (corner_of h₁ H.s₁) (corner_of h₀ hx)

/-! ### Three middle tensors -/

/-- Five of the six data qubits of the two squares, without the shared corner `c`, contain no full square. -/
lemma Adjacent.no_square {c : Fin h × Fin w} {a b s : Fin (patch h w σ).r} {u y e k q : Fin h × Fin w}
    (H : Adjacent p₀ p₁ p₂ c a b s u y e k q) {i j : ℕ} (hi : 0 < i) (hi' : i < h) (hj : 0 < j) (hj' : j < w) :
    ¬ square h w i j ⊆ {u, y, q, e, k} := by
  intro hsub
  have hop := H.opposite
  have key : ∀ d : Fin h × Fin w, d ∈ ({u, y, q, e, k} : Finset (Fin h × Fin w)) →
      (d.1 : ℕ) = u.1 ∧ (d.2 : ℕ) = u.2 ∨ (d.1 : ℕ) = y.1 ∧ (d.2 : ℕ) = y.2 ∨ (d.1 : ℕ) = q.1 ∧ (d.2 : ℕ) = q.2 ∨
        (d.1 : ℕ) = e.1 ∧ (d.2 : ℕ) = e.2 ∨ (d.1 : ℕ) = k.1 ∧ (d.2 : ℕ) = k.2 := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have k1 := key _ (hsub (mem_square.mpr (show Corner i j ((⟨i - 1, by omega⟩ : Fin h), (⟨j - 1, by omega⟩ : Fin w)) from
    ⟨Or.inr (by change i - 1 + 1 = i; omega), Or.inr (by change j - 1 + 1 = j; omega)⟩)))
  have k2 := key _ (hsub (mem_square.mpr (show Corner i j ((⟨i - 1, by omega⟩ : Fin h), (⟨j, hj'⟩ : Fin w)) from
    ⟨Or.inr (by change i - 1 + 1 = i; omega), Or.inl rfl⟩)))
  have k3 := key _ (hsub (mem_square.mpr (show Corner i j ((⟨i, hi'⟩ : Fin h), (⟨j - 1, by omega⟩ : Fin w)) from
    ⟨Or.inl rfl, Or.inr (by change j - 1 + 1 = j; omega)⟩)))
  have k4 := key _ (hsub (mem_square.mpr (show Corner i j ((⟨i, hi'⟩ : Fin h), (⟨j, hj'⟩ : Fin w)) from ⟨Or.inl rfl, Or.inl rfl⟩)))
  dsimp only at k1 k2 k3 k4
  rcases hop with ⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩
  · have l : ∀ r t : ℕ, (r = u.1 ∧ t = u.2 ∨ r = y.1 ∧ t = y.2 ∨ r = q.1 ∧ t = q.2 ∨ r = e.1 ∧ t = e.2 ∨ r = k.1 ∧ t = k.2) →
        t + 1 = c.2 ∨ t = c.2 + 1 ∨ (r = e.1 ∧ t = c.2) := fun r t h5 => by omega
    have l1 := l _ _ k1
    have l2 := l _ _ k2
    have l3 := l _ _ k3
    have l4 := l _ _ k4
    clear k1 k2 k3 k4 l key hsub
    omega
  · have l : ∀ r t : ℕ, (r = u.1 ∧ t = u.2 ∨ r = y.1 ∧ t = y.2 ∨ r = q.1 ∧ t = q.2 ∨ r = e.1 ∧ t = e.2 ∨ r = k.1 ∧ t = k.2) →
        r + 1 = c.1 ∨ r = c.1 + 1 ∨ (r = c.1 ∧ t = e.2) := fun r t h5 => by omega
    have l1 := l _ _ k1
    have l2 := l _ _ k2
    have l3 := l _ _ k3
    have l4 := l _ _ k4
    clear k1 k2 k3 k4 l key hsub
    omega

/-- **No schedule with three layers passes on a patch with both sides at least five.** -/
theorem no_passing_schedule (hh : 5 ≤ h) (hw : 5 ≤ w) (h₀ : IsLayer (patch h w σ) p₀) (h₁ : IsLayer (patch h w σ) p₁)
    (h₂ : IsLayer (patch h w σ) p₂) : ¬ Passes (patch h w σ) p₀ p₁ p₂ := by
  classical
  intro hP
  obtain ⟨hF, hF'⟩ := forced_of_passes (patch_commuting σ) hP h₀ h₂
  have hc : Central ((⟨2, by omega⟩, ⟨2, by omega⟩) : Fin h × Fin w) := ⟨le_rfl, hh, le_rfl, hw⟩
  generalize ((⟨2, by omega⟩, ⟨2, by omega⟩) : Fin h × Fin w) = c at hc
  obtain ⟨a, b, s, u, y, e, k, q, H⟩ := adjacent_squares hh hw h₀ h₁ h₂ hF hF' hc
  let E : Finset (Fin h × Fin w) := {u, c, y}
  have hEu : u ∈ E := Finset.mem_insert_self _ _
  have hEc : c ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hEy : y ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hE : ∀ d ∈ E, d = u ∨ d = c ∨ d = y := fun d hd => by
    simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hd
  have hM : ∀ a' ∈ mids p₁ E, a' = s ∨ a' = b ∨ a' = a := by
    intro a' h1
    obtain ⟨d, h2, h3⟩ := mem_mids.mp h1
    rcases hE d h2 with rfl | rfl | rfl
    · exact Or.inl (h₁.inj a' s _ h3 H.s₁)
    · exact Or.inr (Or.inl (h₁.inj a' b _ h3 H.b₁))
    · exact Or.inr (Or.inr (h₁.inj a' a _ h3 H.a₁))
  have ha : a ∈ mids p₁ E := mem_mids.mpr ⟨y, hEy, H.a₁⟩
  have hb : b ∈ mids p₁ E := mem_mids.mpr ⟨c, hEc, H.b₁⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := H.distA
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := H.distB
  set A := star p₀ E (mids p₁ E) with hA
  set B₀ := star p₂ E (mids p₁ E) with hB₀
  -- the legs that leave the group
  have e1 := hP A (B₀.erase c) E (mids p₁ E) mids_iff
  rw [legs_eq_loss] at e1
  have e2 : ∑ d, loss p₀ A E (mids p₁ E) d + ({u, c} : Finset (Fin h × Fin w)).card ≤ A.card :=
    sum_loss_star h₀.inj fun d hd => by
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨hEu, fun a' h1 => by rw [h₀.inj a' b _ h1 H.b₀]; exact hb⟩
      · rw [Finset.mem_singleton.mp hd]
        exact ⟨hEc, fun a' h1 => by rw [h₀.inj a' a _ h1 H.a₀]; exact ha⟩
  rw [Finset.card_pair m1] at e2
  have e3 : ∑ d, loss p₂ (B₀.erase c) E (mids p₁ E) d ≤ B₀.card := sum_loss_erase h₂.inj hEc fun a' h1 h2 => by
    rcases hM a' h1 with rfl | rfl | rfl
    · rw [H.s₂] at h2
      exact m4 (Option.some_injective _ h2).symm
    · rw [H.b₂] at h2
      exact n2 (Option.some_injective _ h2).symm
    · rw [H.a₂] at h2
      exact n3 (Option.some_injective _ h2).symm
  have e4 : (B₀.erase c).card + 1 = B₀.card := Finset.card_erase_add_one (mem_star.mpr (Or.inl hEc))
  -- the selected legs support no stabilizer
  have hui : ¬ OnBoundary u := hc.interior H.cornB.2.1 H.cornB.1
  have hyi : ¬ OnBoundary y := hc.interior H.cornA.1 H.cornA.2.1
  have e5 : mu (patch h w σ).space A (B₀.erase c) = 0 := by
    refine mu_zero (patch_isotropic σ) (fun v hv hon => ?_) fun v hv hon => ?_
    · by_contra hv0
      obtain ⟨x, hx⟩ : ∃ x, ∀ d, p₀ s = some d → d = x := by
        cases h1 : p₀ s with
        | none => exact ⟨c, fun d h2 => by cases h2⟩
        | some x => exact ⟨x, fun d h2 => (Option.some_injective _ h2).symm⟩
      have hsub : A ⊆ {u, c, y, x} := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
        · rcases hE d h1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases hM a' h1 with rfl | rfl | rfl
          · exact Or.inr (Or.inr (Or.inr (hx d h2)))
          · rw [H.b₀] at h2
            exact Or.inl (Option.some_injective _ h2).symm
          · rw [H.a₀] at h2
            exact Or.inr (Or.inl (Option.some_injective _ h2).symm)
      obtain ⟨i, j, -, -, -, -, hsq⟩ := full_square_of_four σ hh hw hv hv0 hon ((Finset.card_le_card hsub).trans Finset.card_le_four)
        (one_boundary x fun d hd hne => by
          have h1 := hsub hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · exact hui
          · exact hc.self
          · exact hyi
          · exact absurd rfl hne)
      have c1 : Corner i j u := mem_square.mp (hsq ▸ mem_star.mpr (Or.inl hEu))
      have c2 : Corner i j y := mem_square.mp (hsq ▸ mem_star.mpr (Or.inl hEy))
      have hop := H.opposite
      unfold Corner at c1 c2
      omega
    · by_contra hv0
      have hsub : B₀.erase c ⊆ {u, y, q, e, k} := by
        intro d hd
        obtain ⟨hdc, hd⟩ := Finset.mem_erase.mp hd
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mem_star.mp hd with h1 | ⟨a', h1, h2⟩
        · rcases hE d h1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hdc
          · exact Or.inr (Or.inl rfl)
        · rcases hM a' h1 with rfl | rfl | rfl
          · rw [H.s₂] at h2
            exact Or.inr (Or.inr (Or.inl (Option.some_injective _ h2).symm))
          · rw [H.b₂] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inl (Option.some_injective _ h2).symm)))
          · rw [H.a₂] at h2
            exact Or.inr (Or.inr (Or.inr (Or.inr (Option.some_injective _ h2).symm)))
      obtain ⟨i, j, hi, hi', hj, hj', hsq⟩ := full_square_of_five σ hv hv0 hon ((Finset.card_le_card hsub).trans Finset.card_le_five)
        fun d hd => by
          have h1 := hsub hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl
          · exact hui
          · exact hyi
          · exact hc.interior H.cornB.2.1 H.cornB.2.2.1
          · exact hc.interior H.cornA.1 H.cornA.2.2.1
          · exact hc.interior H.cornA.1 H.cornA.2.2.2
      exact H.no_square hi hi' hj hj' (hsq.trans hsub)
  have e6 := demand_add_mu (patch_isotropic σ) A (B₀.erase c)
  omega

/-- **Appendix F for both sides at least five**: every branch that occurs in an exact circuit has at least four layers with two-qubit
operations. -/
theorem large_four_le (hh : 5 ≤ h) (hw : 5 ≤ w)
    (c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2)) (hex : c.IsExact (patch h w σ))
    (β : c.FTraj) (hβ : c.K β ≠ 0) : 4 ≤ c.tree.layersWith QOp.IsTwoQubit β.2.1 := by
  by_contra hN
  obtain ⟨p, hp, -⟩ := exists_follows c.tree β.2.1
  exact no_passing_schedule hh hw (hp.layer 0) (hp.layer 1) (hp.layer 2)
    (passes_of_branch _ (patch_commuting σ) c hex β hβ (by omega) hp)

end Patch

end C3.Legs
