import C3.New.Recombination

/-!
# Sums over the edges of the square lattice

* `vstar`, `vbox`: the edges at a vertex and around a face; `bd`, `cobd`: the boundary of a set of faces and the edges that
  leave a set of vertices.
* `sum_vstar`, `sum_vbox`, `sum_ends`, `sum_sides`: sums over the edges at a vertex, around a face, over the ends of an edge
  and over the faces at an edge, for objects with injective integer coordinates.
* `mem_rows`, `BlockCode.memX`, `BlockCode.memZ`: for a code with one logical qubit, an operator that commutes with the
  checks and with one logical operator is a product of checks.
* `many_hits`: an operator with odd overlap with `m` disjoint sets has weight at least `m`.
-/

set_option linter.unusedSectionVars false

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Sums over coordinates -/

section PlaneSums

variable {ι P : Type} [Fintype ι] [DecidableEq P]

/-- Extension by zero of a function along coordinates. -/
noncomputable def ext0 (c : ι → P) (g : ι → ZMod 2) : P → ZMod 2 := Function.extend c g 0

lemma ext0_apply {c : ι → P} (hc : Function.Injective c) (g : ι → ZMod 2) (i : ι) : ext0 c g (c i) = g i :=
  hc.extend_apply g 0 i

lemma ext0_zero {c : ι → P} (g : ι → ZMod 2) {p : P} (h : ∀ i, c i ≠ p) : ext0 c g p = 0 :=
  Function.extend_apply' g (0 : P → ZMod 2) p (by rintro ⟨i, hi⟩; exact h i hi)

/-- A function of the coordinates that vanishes outside the image. -/
lemma ext0_comp {c : ι → P} (hc : Function.Injective c) (G : P → ZMod 2) (hG : ∀ p, (∀ i, c i ≠ p) → G p = 0) (p : P) :
    ext0 c (fun i => G (c i)) p = G p := by
  by_cases h : ∃ i, c i = p
  · obtain ⟨i, rfl⟩ := h
    exact ext0_apply hc _ i
  · rw [ext0_zero _ fun i hi => h ⟨i, hi⟩, hG p fun i hi => h ⟨i, hi⟩]

lemma sum_pt {c : ι → P} (hc : Function.Injective c) (g : ι → ZMod 2) (p : P) :
    ∑ i, g i * (if c i = p then 1 else 0) = ext0 c g p := by
  by_cases h : ∃ i, c i = p
  · obtain ⟨i, rfl⟩ := h
    rw [ext0_apply hc, Finset.sum_eq_single i, if_pos rfl, mul_one]
    · intro j _ hj
      rw [if_neg fun h => hj (hc h), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [ext0_zero g fun i hi => h ⟨i, hi⟩]
    exact Finset.sum_eq_zero fun i _ => by rw [if_neg fun hi => h ⟨i, hi⟩, mul_zero]

/-- The edges at a vertex of the square lattice. -/
def vstar (p : ℤ × ℤ) (e : Fin 2 × ℤ × ℤ) : ZMod 2 :=
  (if e = (0, p.1, p.2) then 1 else 0) + (if e = (0, p.1 - 1, p.2) then 1 else 0) + (if e = (1, p.1, p.2) then 1 else 0) +
    (if e = (1, p.1, p.2 - 1) then 1 else 0)

/-- The edges around a face of the square lattice. -/
def vbox (p : ℤ × ℤ) (e : Fin 2 × ℤ × ℤ) : ZMod 2 :=
  (if e = (0, p.1, p.2) then 1 else 0) + (if e = (0, p.1, p.2 + 1) then 1 else 0) + (if e = (1, p.1, p.2) then 1 else 0) +
    (if e = (1, p.1 + 1, p.2) then 1 else 0)

lemma if_congr_two {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : (if p then (1 : ZMod 2) else 0) = if q then 1 else 0 :=
  if_congr h rfl rfl

lemma vstar_hor (p : ℤ × ℤ) (i j : ℤ) :
    vstar p (0, i, j) = (if p = (i, j) then 1 else 0) + if p = (i + 1, j) then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  unfold vstar
  rw [if_neg (by simp : ¬ (((0 : Fin 2), i, j) = (1, a, b))), if_neg (by simp : ¬ (((0 : Fin 2), i, j) = (1, a, b - 1))), add_zero,
    add_zero]
  congr 1
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega

lemma vstar_ver (p : ℤ × ℤ) (i j : ℤ) :
    vstar p (1, i, j) = (if p = (i, j) then 1 else 0) + if p = (i, j + 1) then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  unfold vstar
  rw [if_neg (by simp : ¬ (((1 : Fin 2), i, j) = (0, a, b))), if_neg (by simp : ¬ (((1 : Fin 2), i, j) = (0, a - 1, b))), zero_add,
    zero_add]
  congr 1
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega

lemma vbox_hor (p : ℤ × ℤ) (i j : ℤ) :
    vbox p (0, i, j) = (if p = (i, j) then 1 else 0) + if p = (i, j - 1) then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  unfold vbox
  rw [if_neg (by simp : ¬ (((0 : Fin 2), i, j) = (1, a, b))), if_neg (by simp : ¬ (((0 : Fin 2), i, j) = (1, a + 1, b))), add_zero,
    add_zero]
  congr 1
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega

lemma vbox_ver (p : ℤ × ℤ) (i j : ℤ) :
    vbox p (1, i, j) = (if p = (i, j) then 1 else 0) + if p = (i - 1, j) then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  unfold vbox
  rw [if_neg (by simp : ¬ (((1 : Fin 2), i, j) = (0, a, b))), if_neg (by simp : ¬ (((1 : Fin 2), i, j) = (0, a, b + 1))), zero_add,
    zero_add]
  congr 1
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega
  · refine if_congr_two ?_
    simp only [Prod.mk.injEq, true_and]
    omega

/-- The sum over the edges at a vertex. -/
lemma sum_vstar {c : ι → Fin 2 × ℤ × ℤ} (hc : Function.Injective c) (g : ι → ZMod 2) (p : ℤ × ℤ) :
    ∑ q, g q * vstar p (c q) =
      ext0 c g (0, p.1, p.2) + ext0 c g (0, p.1 - 1, p.2) + ext0 c g (1, p.1, p.2) + ext0 c g (1, p.1, p.2 - 1) := by
  unfold vstar
  simp_rw [mul_add, Finset.sum_add_distrib, sum_pt hc]

/-- The sum over the edges around a face. -/
lemma sum_vbox {c : ι → Fin 2 × ℤ × ℤ} (hc : Function.Injective c) (g : ι → ZMod 2) (p : ℤ × ℤ) :
    ∑ q, g q * vbox p (c q) =
      ext0 c g (0, p.1, p.2) + ext0 c g (0, p.1, p.2 + 1) + ext0 c g (1, p.1, p.2) + ext0 c g (1, p.1 + 1, p.2) := by
  unfold vbox
  simp_rw [mul_add, Finset.sum_add_distrib, sum_pt hc]

/-- The change of a function between the ends of an edge. -/
def cobd (T : ℤ × ℤ → ZMod 2) (e : Fin 2 × ℤ × ℤ) : ZMod 2 :=
  T e.2 + if e.1 = 0 then T (e.2.1 + 1, e.2.2) else T (e.2.1, e.2.2 + 1)

/-- The boundary of a set of faces. -/
def bd (S : ℤ × ℤ → ZMod 2) (e : Fin 2 × ℤ × ℤ) : ZMod 2 :=
  S e.2 + if e.1 = 0 then S (e.2.1, e.2.2 - 1) else S (e.2.1 - 1, e.2.2)

lemma sum_ends {c : ι → ℤ × ℤ} (hc : Function.Injective c) (g : ι → ZMod 2) (e : Fin 2 × ℤ × ℤ) :
    ∑ v, g v * vstar (c v) e = cobd (ext0 c g) e := by
  obtain ⟨o, i, j⟩ := e
  rcases fin2_cases o with rfl | rfl
  · simp_rw [vstar_hor, mul_add, Finset.sum_add_distrib, sum_pt hc]
    rfl
  · simp_rw [vstar_ver, mul_add, Finset.sum_add_distrib, sum_pt hc]
    rfl

lemma sum_sides {c : ι → ℤ × ℤ} (hc : Function.Injective c) (g : ι → ZMod 2) (e : Fin 2 × ℤ × ℤ) :
    ∑ f, g f * vbox (c f) e = bd (ext0 c g) e := by
  obtain ⟨o, i, j⟩ := e
  rcases fin2_cases o with rfl | rfl
  · simp_rw [vbox_hor, mul_add, Finset.sum_add_distrib, sum_pt hc]
    rfl
  · simp_rw [vbox_ver, mul_add, Finset.sum_add_distrib, sum_pt hc]
    rfl

/-- A boundary has even overlap with the edges at a vertex. -/
lemma bd_star (S : ℤ × ℤ → ZMod 2) (a b : ℤ) : bd S (0, a, b) + bd S (0, a - 1, b) + bd S (1, a, b) + bd S (1, a, b - 1) = 0 := by
  change (S (a, b) + S (a, b - 1)) + (S (a - 1, b) + S (a - 1, b - 1)) + (S (a, b) + S (a - 1, b)) +
    (S (a, b - 1) + S (a - 1, b - 1)) = 0
  generalize S (a, b) = s1
  generalize S (a, b - 1) = s2
  generalize S (a - 1, b) = s3
  generalize S (a - 1, b - 1) = s4
  revert s1 s2 s3 s4
  decide

/-- A vertex has even overlap with the edges around a face. -/
lemma star_box (p : ℤ × ℤ) (a b : ℤ) :
    vstar p (0, a, b) + vstar p (0, a, b + 1) + vstar p (1, a, b) + vstar p (1, a + 1, b) = 0 := by
  rw [vstar_hor, vstar_hor, vstar_ver, vstar_ver]
  generalize (if p = (a, b) then (1 : ZMod 2) else 0) = s1
  generalize (if p = (a + 1, b) then (1 : ZMod 2) else 0) = s2
  generalize (if p = (a, b + 1) then (1 : ZMod 2) else 0) = s3
  generalize (if p = (a + 1, b + 1) then (1 : ZMod 2) else 0) = s4
  revert s1 s2 s3 s4
  decide

end PlaneSums

/-! ### Two logical operators determine the code -/

section OneQubit

/-- **Two logical operators.**  If all but one of the independent products are fixed by the checks, then an operator that
commutes with the checks and with the conjugate logical operator is a product of checks. -/
theorem mem_rows {D ι κ : Type} [Fintype D] [Fintype ι] [Fintype κ] (A : ι → D → ZMod 2) (B : κ → D → ZMod 2)
    (hA : LinearIndependent (ZMod 2) A) (hB : LinearIndependent (ZMod 2) B) (hAB : ∀ i j, ∑ q, B j q * A i q = 0)
    (hcard : Fintype.card D = Fintype.card ι + Fintype.card κ + 1) (ρ γ : D → ZMod 2) (hρ : ∀ j, ∑ q, B j q * ρ q = 0)
    (hγ : ∀ i, ∑ q, γ q * A i q = 0) (hργ : ∑ q, γ q * ρ q ≠ 0) (x : D → ZMod 2) (hx : ∀ j, ∑ q, B j q * x q = 0)
    (hxγ : ∑ q, γ q * x q = 0) : ∃ c : ι → ZMod 2, ∀ q, x q = ∑ i, c i * A i q := by
  classical
  have h1 : LinearIndependent (ZMod 2) (fun o : Option κ => Option.casesOn' o γ B) := by
    rw [linearIndependent_option']
    refine ⟨hB, fun h => hργ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h
    rw [← hc]
    calc ∑ q, (∑ j, c j • B j) q * ρ q = ∑ q, ∑ j, c j * (B j q * ρ q) := Finset.sum_congr rfl fun q _ => by
          rw [Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      _ = ∑ j, c j * ∑ q, B j q * ρ q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _ |>.symm
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hρ, mul_zero]
  let M : Matrix (Option κ) D (ZMod 2) := Matrix.of fun o : Option κ => Option.casesOn' o γ B
  have h2 : M.rank = Fintype.card κ + 1 := by
    have h3 : LinearIndependent (ZMod 2) M.row := h1
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card h3, Fintype.card_option]
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = Fintype.card ι := by
    have h4 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi] at h4
    have h5 : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Fintype.card κ + 1 := h2
    omega
  have h4 : Submodule.span (ZMod 2) (Set.range A) = LinearMap.ker M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun o => ?_)
      cases o
      · exact hγ i
      · exact hAB i _
    · rw [finrank_span_eq_card hA, h3]
  have h5 : x ∈ Submodule.span (ZMod 2) (Set.range A) := by
    rw [h4]
    refine LinearMap.mem_ker.mpr (funext fun o => ?_)
    cases o
    · exact hxγ
    · exact hx _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp h5
  refine ⟨c, fun q => ?_⟩
  rw [← hc, Finset.sum_apply]
  rfl

/-- An operator with odd overlap with many disjoint sets has a large support. -/
lemma many_hits {D ι : Type} [Fintype D] [Fintype ι] (x : D → ZMod 2) (G : ι → D → ZMod 2)
    (hdis : ∀ q i i', G i q ≠ 0 → G i' q ≠ 0 → i = i') (h : ∀ i, ∑ q, G i q * x q ≠ 0) :
    Fintype.card ι ≤ (Finset.univ.filter fun q => x q ≠ 0).card := by
  classical
  choose f hf hf' using fun i => Finset.exists_ne_zero_of_sum_ne_zero (h i)
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun i _ => ?_) fun i _ i' _ hi => ?_
  · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul (hf' i)⟩)
  · refine hdis (f i) i i' (left_ne_zero_of_mul (hf' i)) ?_
    rw [hi]
    exact left_ne_zero_of_mul (hf' i')

namespace BlockCode

variable {D B W F : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype W] [Fintype F]
  (C : BlockCode D B W F)

/-- The rows of the vertex checks. -/
noncomputable def rowX : B ⊕ W → D → ZMod 2 := Sum.elim (fun b q => if C.own q = b then 1 else 0) C.white

lemma sum_rowX (c : B ⊕ W → ZMod 2) (q : D) :
    ∑ j, c j * C.rowX j q = c (.inl (C.own q)) + ∑ w, c (.inr w) * C.white w q := by
  rw [Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_eq_single (C.own q)]
  · change _ * (if C.own q = C.own q then 1 else 0) = _
    rw [if_pos rfl, mul_one]
  · intro b _ hb
    change _ * (if C.own q = b then 1 else 0) = _
    rw [if_neg (Ne.symm hb), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma rowX_indep : LinearIndependent (ZMod 2) C.rowX := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := C.indepX (fun b => g (.inl b)) (fun w => g (.inr w)) fun q => by
    rw [← C.sum_rowX g q]
    have h2 := congrFun hg q
    rw [Finset.sum_apply] at h2
    exact h2
  rintro (b | w)
  · exact congrFun h1.1 b
  · exact congrFun h1.2 w

lemma face_indep : LinearIndependent (ZMod 2) C.face := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine congrFun (C.indepZ g fun q => ?_)
  have h2 := congrFun hg q
  rw [Finset.sum_apply] at h2
  exact h2

lemma rowX_face (i : B ⊕ W) (f : F) : ∑ q, C.face f q * C.rowX i q = 0 := by
  rcases i with b | w
  · rw [← C.black_face b f]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ * (if C.own q = b then 1 else 0) = _
    rw [mul_ite, mul_one, mul_zero]
  · rw [← C.white_face w f]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- **Products of X** that commute with the face checks and with the logical `Z`. -/
theorem memX (hcard : Fintype.card D = Fintype.card B + Fintype.card W + Fintype.card F + 1) (ρ γ : D → ZMod 2)
    (hρ : ∀ f, ∑ q, C.face f q * ρ q = 0) (hγ : ∀ i, ∑ q, γ q * C.rowX i q = 0) (hργ : ∑ q, γ q * ρ q ≠ 0) (x : D → ZMod 2)
    (hx : ∀ f, ∑ q, C.face f q * x q = 0) (hxγ : ∑ q, γ q * x q = 0) :
    ∃ (β : B → ZMod 2) (δ : W → ZMod 2), ∀ q, x q = β (C.own q) + ∑ w, δ w * C.white w q := by
  obtain ⟨c, hc⟩ := mem_rows C.rowX C.face C.rowX_indep C.face_indep C.rowX_face (by rw [Fintype.card_sum]; exact hcard) ρ γ hρ hγ
    hργ x hx hxγ
  exact ⟨fun b => c (.inl b), fun w => c (.inr w), fun q => (hc q).trans (C.sum_rowX c q)⟩

/-- **Products of Z** that commute with the vertex checks and with the logical `X`. -/
theorem memZ (hcard : Fintype.card D = Fintype.card B + Fintype.card W + Fintype.card F + 1) (ρ γ : D → ZMod 2)
    (hρ : ∀ f, ∑ q, ρ q * C.face f q = 0) (hγ : ∀ i, ∑ q, C.rowX i q * γ q = 0) (hργ : ∑ q, ρ q * γ q ≠ 0) (z : D → ZMod 2)
    (hz : ∀ i, ∑ q, C.rowX i q * z q = 0) (hzρ : ∑ q, ρ q * z q = 0) : ∃ δ : F → ZMod 2, ∀ q, z q = ∑ f, δ f * C.face f q :=
  mem_rows C.face C.rowX C.face_indep C.rowX_indep (fun f i => (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (C.rowX_face i f))
    (by rw [Fintype.card_sum]; omega) γ ρ hγ hρ hργ z hz hzρ

end BlockCode

end OneQubit

end C3
