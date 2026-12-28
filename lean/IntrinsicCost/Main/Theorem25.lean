import Mathlib
import IntrinsicCost.LowerBound.Grid
import IntrinsicCost.Extraction.GridCompiler
import IntrinsicCost.Main.Generators

/-!
# Theorem 25 of arXiv:2609.39705v3: optimal scaling on every square grid

`Dmin C ℓ` is the least depth of an exact adaptive extraction circuit for the stabilizer code `C`
on the `ℓ × ℓ` grid, over all circuits of Definition 2 and all fixed placements of the data.

* `theorem_25`: for codes with `k ≥ R n`, `d ≥ a n` and a generating set of bounded weight and
  incidence, `Dmin = Θ(max {1, n / √N})` for `n ≥ n₀` and all `N = ℓ² ≥ n`.  The constants and
  the threshold are chosen before the code, the grid, the placement and the circuit.
* `theorem_25_explicit`: the same without the minimum, for all placements and circuits, together
  with a circuit that attains the bound.
* `theorem_25_family`, `theorem_25_isTheta`: the statement for a family of codes, with explicit
  constants and as a `Θ` along the filter `n → ∞`, uniformly in `N`.
* `theorem_25_product`: `N · Dmin² = Θ(n²)` for `n ≤ N ≤ c n²`.
* `theorem_25_power`: `Dmin = Θ(n ^ (1 - α / 2))` for `Θ(n^α)` sites, `α ≤ 2`.
* `quadratic_sites_necessary`, `quadratic_sites_sufficient`: constant depth is possible exactly
  when the number of sites is at least of order `n²`.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Defs

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The depths of the exact extraction circuits for `C` on the `ℓ × ℓ` grid, over all fixed
placements of the data and all adaptive hardware-local circuits. -/
def exactDepths (C : PauliList D) (ℓ : ℕ) : Set ℕ :=
  {t | ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
    c.IsExact C ∧ c.depth = t}

/-- `D_min(n, N)` for `N = ℓ²`: the minimum depth of an exact extraction circuit.  The minimum is
over a nonempty set in all statements below, where this is proved. -/
noncomputable def Dmin (C : PauliList D) (ℓ : ℕ) : ℕ := sInf (exactDepths C ℓ)

/-- The stabilizer group of `C` has a generating set in which every generator has weight between
`1` and `w` and at most `δ` generators act on each qubit. -/
def HasBoundedGenerators (C : PauliList D) (w δ : ℕ) : Prop :=
  ∃ B : PauliList D, SameGroup B C ∧ (∀ j, (bsupp (B.bin j)).Nonempty) ∧ B.WeightLE w ∧
    B.IncidenceLE δ

end Defs

section Commuting

variable {D : Type} [Fintype D] [DecidableEq D]

lemma pauliOp_anticomm (v w : BinVec D) (h : symp v w = 1) :
    pauliOp v * pauliOp w = -(pauliOp w * pauliOp v) := by
  have h1 := Upstream.Lemma33.l33_sv_add_symm v w
  rw [h] at h1
  have h2 : Upstream.Lemma33.l33_sg (Upstream.Lemma33.l33_sv v w) =
      - Upstream.Lemma33.l33_sg (Upstream.Lemma33.l33_sv w v) := by
    rcases zmod2_cases (Upstream.Lemma33.l33_sv v w) with h3 | h3 <;>
      rcases zmod2_cases (Upstream.Lemma33.l33_sv w v) with h4 | h4 <;>
      rw [h3, h4] at h1 ⊢ <;> revert h1 <;> simp [Upstream.Lemma33.l33_sg]
  rw [Upstream.Lemma33.l33_pauliOp_eq, Upstream.Lemma33.l33_pauliOp_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Upstream.Lemma33.l33_XZ_mul, h2, add_comm w v,
    smul_smul, ← neg_smul]
  congr 1
  ring

lemma pauliOp_ne_zero (v : BinVec D) : pauliOp v ≠ 0 := by
  intro h
  have h1 := Upstream.Lemma33.l33_pauliOp_sq v
  rw [h, Matrix.zero_mul] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2

/-- Generators of an abelian Pauli group commute in the symplectic sense. -/
lemma commuting_of_mem {B C : PauliList D} (hC : C.Commuting)
    (h : ∀ j, B.check j ∈ stabGroup C) : B.Commuting := by
  have hcomm : ∀ X ∈ stabGroup C, ∀ Y ∈ stabGroup C, X * Y = Y * X := by
    intro X hX Y hY
    unfold stabGroup at hX hY
    have h1 : ∀ x ∈ Set.range C.check, ∀ y ∈ Set.range C.check, x * y = y * x := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact Upstream.Lemma33.l33_check_comm C hC i j
    have h2 := Submonoid.isMulCommutative_closure _ h1
    exact congrArg Subtype.val (h2.is_comm.comm ⟨X, hX⟩ ⟨Y, hY⟩)
  intro i j
  rcases zmod2_cases (symp (B.bin i) (B.bin j)) with h0 | h0
  · exact h0
  · exfalso
    have h1 := hcomm _ (h i) _ (h j)
    unfold PauliList.check at h1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
    rw [mul_comm (if B.sign j = 1 then (-1 : ℂ) else 1), pauliOp_anticomm _ _ h0] at h1
    set c := (if B.sign i = 1 then (-1 : ℂ) else 1) * (if B.sign j = 1 then (-1 : ℂ) else 1) with hc
    have hc0 : c ≠ 0 := by rw [hc]; split_ifs <;> norm_num
    have h2 : -(pauliOp (B.bin j) * pauliOp (B.bin i)) = pauliOp (B.bin j) * pauliOp (B.bin i) :=
      smul_right_injective _ hc0 h1
    have h3 : pauliOp (B.bin j) * pauliOp (B.bin i) = 0 := by
      have h4 : (2 : ℂ) • (pauliOp (B.bin j) * pauliOp (B.bin i)) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h2]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
    have h5 : pauliOp (B.bin i) = 0 := by
      calc pauliOp (B.bin i) = pauliOp (B.bin j) * pauliOp (B.bin j) * pauliOp (B.bin i) := by
            rw [Upstream.Lemma33.l33_pauliOp_sq, Matrix.one_mul]
        _ = 0 := by rw [Matrix.mul_assoc, h3, Matrix.mul_zero]
    exact pauliOp_ne_zero _ h5

end Commuting

section Main

/-- The constant in the lower bound. -/
noncomputable def lowerConst (R a : ℝ) : ℝ := min 1 (R * a / 8)

lemma lowerConst_pos {R a : ℝ} (hR : 0 < R) (ha : 0 < a) : 0 < lowerConst R a :=
  lt_min one_pos (by positivity)

/-- The threshold on the block length in the lower bound. -/
noncomputable def lengthThreshold (a : ℝ) : ℕ := max 1 ⌈2 / a⌉₊

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)

lemma sqrt_side (ℓ : ℕ) : Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ) = ℓ := by
  push_cast
  exact Real.sqrt_sq (Nat.cast_nonneg _)

/-- **Universal lower bound on the square grid**: for every fixed placement and every exact
adaptive extraction circuit.  No weight or incidence bound is assumed. -/
theorem lower_bound {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (hC : C.Commuting) (hI : C.Indep)
    (hk : R * Fintype.card D ≤ C.k) (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance)
    (hn : lengthThreshold a ≤ Fintype.card D) {ℓ : ℕ} (pos : D ↪ Fin ℓ × Fin ℓ)
    (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    lowerConst R a * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ c.depth := by
  rw [sqrt_side]
  refine asymptotic_lower_bound hR ha C hC hI hk hd ((le_max_left _ _).trans hn) ?_ pos c hex
  exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)

/-- **Upper bound on the square grid** (Theorem 26 of v3): some fixed placement has an exact
extraction circuit of depth `O(max {1, n / √N})` made of Clifford gates on grid edges, one-qubit
Clifford gates and one-qubit Pauli measurements, with ancillas that start in `|0⟩` (`IsBasic`). -/
theorem upper_bound {w δ : ℕ} (hC : C.Commuting) (hB : HasBoundedGenerators C w δ)
    (hn : 1 ≤ Fintype.card D) {ℓ : ℕ} (hℓ : Fintype.card D ≤ ℓ ^ 2) :
    ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
      c.IsExact C ∧ IsBasic c ∧ (c.depth : ℝ) ≤ gridConst w δ 1 *
        max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨B, hg, hne, hw, hδ⟩ := hB
  have hBc : B.Commuting := commuting_of_mem hC fun j => by
    rw [← hg]; exact check_mem_stabGroup B j
  obtain ⟨pos, c, h1, h2, h3⟩ := grid_extraction B hBc hne hw hδ hn (le_refl (1 : ℝ))
    (a := ℓ) (b := ℓ) (by rw [one_mul]) (by rw [one_mul]) (by rwa [← sq])
  obtain ⟨c', h4, h5, -, h6, -⟩ := exact_transfer hBc hC hg c h1
  refine ⟨pos, c', h4, h6 h2, ?_⟩
  rw [h5]
  rwa [← sq] at h3

/-- **Theorem 25 of arXiv:2609.39705v3.**  Fix `R, a > 0` and `w, δ`.  There are positive
constants `c₁, c₂` and a threshold `n₀` such that for every stabilizer code with `n ≥ n₀`
qubits, `k ≥ R n`, `d ≥ a n` and a generating set of weights in `[1, w]` with at most `δ`
generators on each qubit, and for every `ℓ × ℓ` grid with `N = ℓ² ≥ n` sites,
`c₁ max {1, n / √N} ≤ D_min(n, N) ≤ c₂ max {1, n / √N}`.  The set of exact circuits is not
empty, so `D_min` is a minimum. -/
theorem theorem_25 (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          (exactDepths C ℓ).Nonempty ∧
          c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ Dmin C ℓ ∧
          (Dmin C ℓ : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  refine ⟨lowerConst R a, gridConst w δ 1, lowerConst_pos hR ha, gridConst_pos w δ 1,
    lengthThreshold a, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ
  obtain ⟨pos, c, h1, -, h2⟩ := upper_bound C hC hB ((le_max_left _ _).trans hn) hℓ
  have hmem : c.depth ∈ exactDepths C ℓ := ⟨pos, c, h1, rfl⟩
  refine ⟨⟨_, hmem⟩, ?_, ?_⟩
  · obtain ⟨pos', c', h3, h4⟩ := Nat.sInf_mem ⟨_, hmem⟩
    have h5 := lower_bound C hR ha hC hI hk hd hn pos' c' h3
    rw [h4] at h5
    exact h5
  · exact le_trans (by exact_mod_cast Nat.sInf_le hmem) h2

/-- **Theorem 25 without the minimum.**  In the notation of `theorem_25`: every exact circuit on
every placement has depth at least `c₁ max {1, n / √N}`, and some placement has an exact circuit of
depth at most `c₂ max {1, n / √N}`, made of Clifford gates on single qubits and grid edges and of
one-qubit Pauli measurements, with ancillas that start in `|0⟩` (`IsBasic`). -/
theorem theorem_25_explicit (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          (∀ (pos : D ↪ Fin ℓ × Fin ℓ)
            (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)), c.IsExact C →
            c₁ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ c.depth) ∧
          ∃ (pos : D ↪ Fin ℓ × Fin ℓ)
            (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
            c.IsExact C ∧ IsBasic c ∧
            (c.depth : ℝ) ≤ c₂ * max 1 ((Fintype.card D : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) :=
  ⟨lowerConst R a, gridConst w δ 1, lowerConst_pos hR ha, gridConst_pos w δ 1, lengthThreshold a,
    fun _ _ _ C hC hI hk hd hB hn _ hℓ =>
      ⟨fun pos c hex => lower_bound C hR ha hC hI hk hd hn pos c hex,
        upper_bound C hC hB ((le_max_left _ _).trans hn) hℓ⟩⟩

/-- A family of stabilizer codes with linear rate and distance and with generating sets of bounded
weight and incidence, as in the hypothesis of Theorem 25. -/
structure GoodFamily (ι : Type*) (R a : ℝ) (w δ : ℕ) where
  /-- the data qubits of each member -/
  Q : ι → Type
  [fin : ∀ i, Fintype (Q i)]
  [dec : ∀ i, DecidableEq (Q i)]
  /-- an independent list of generators of each stabilizer group -/
  code : ∀ i, PauliList (Q i)
  commuting : ∀ i, (code i).Commuting
  indep : ∀ i, (code i).Indep
  rate : ∀ i, R * Fintype.card (Q i) ≤ (code i).k
  dist : ∀ i, (⌈a * Fintype.card (Q i)⌉₊ : ℕ∞) ≤ (code i).distance
  bounded : ∀ i, HasBoundedGenerators (code i) w δ

attribute [instance] GoodFamily.fin GoodFamily.dec

/-- Block length of a member of a family. -/
def GoodFamily.n {ι : Type*} {R a : ℝ} {w δ : ℕ} (F : GoodFamily ι R a w δ) (i : ι) : ℕ :=
  Fintype.card (F.Q i)

/-- **Theorem 25 for a family of codes**: the constants depend on `R, a, w, δ` only. -/
theorem theorem_25_family {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ (ι : Type) (F : GoodFamily ι R a w δ) (i : ι),
      n₀ ≤ F.n i → ∀ ℓ : ℕ, F.n i ≤ ℓ ^ 2 →
        c₁ * max 1 ((F.n i : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) ≤ Dmin (F.code i) ℓ ∧
        (Dmin (F.code i) ℓ : ℝ) ≤ c₂ * max 1 ((F.n i : ℝ) / Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_25 R a hR ha w δ
  exact ⟨c₁, c₂, h1, h2, n₀, fun ι F i hi ℓ hℓ =>
    (h (F.Q i) (F.code i) (F.commuting i) (F.indep i) (F.rate i) (F.dist i) (F.bounded i) hi ℓ
      hℓ).2⟩

/-- **Theorem 25 in `Θ` notation.**  Along the pairs (member, grid side) with `N = ℓ² ≥ n` and
block length tending to infinity, `D_min(n, N) = Θ(max {1, n / √N})`; the filter does not
restrict `N` further, so the implied constants are uniform in `N`. -/
theorem theorem_25_isTheta {ι : Type} {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {w δ : ℕ}
    (F : GoodFamily ι R a w δ) :
    (fun p : ι × ℕ => (Dmin (F.code p.1) p.2 : ℝ)) =Θ[
        Filter.comap (fun p : ι × ℕ => F.n p.1) Filter.atTop ⊓
          Filter.principal {p | F.n p.1 ≤ p.2 ^ 2}]
      fun p => max 1 ((F.n p.1 : ℝ) / Real.sqrt ((p.2 ^ 2 : ℕ) : ℝ)) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_25_family hR ha w δ
  have hev : ∀ᶠ p : ι × ℕ in Filter.comap (fun p : ι × ℕ => F.n p.1) Filter.atTop ⊓
      Filter.principal {p | F.n p.1 ≤ p.2 ^ 2}, n₀ ≤ F.n p.1 ∧ F.n p.1 ≤ p.2 ^ 2 := by
    refine Filter.Eventually.and ?_ ?_
    · exact Filter.Eventually.filter_mono inf_le_left
        ((Filter.eventually_ge_atTop n₀).comap _)
    · exact Filter.Eventually.filter_mono inf_le_right
        (Filter.eventually_principal.mpr fun _ h => h)
  have hpos : ∀ p : ι × ℕ, 0 ≤ max 1 ((F.n p.1 : ℝ) / Real.sqrt ((p.2 ^ 2 : ℕ) : ℝ)) := fun p =>
    zero_le_one.trans (le_max_left _ _)
  constructor
  · refine Asymptotics.IsBigO.of_bound c₂ (hev.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hpos p)]
    exact (h ι F p.1 hp.1 p.2 hp.2).2
  · refine Asymptotics.IsBigO.of_bound c₁⁻¹ (hev.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (hpos p),
      ← div_eq_inv_mul, le_div_iff₀ h1, mul_comm]
    exact (h ι F p.1 hp.1 p.2 hp.2).1

/-! ### Consequences -/

lemma side_mul_max {n ℓ : ℝ} (hℓ : 0 < ℓ) : ℓ * max 1 (n / ℓ) = max ℓ n := by
  rw [mul_max_of_nonneg _ _ hℓ.le, mul_one, mul_div_cancel₀ _ hℓ.ne']

/-- **Space-depth tradeoff**: `N · D_min² = Θ(n²)` for all `n ≤ N ≤ c n²`, for each fixed
`c > 0`. -/
theorem theorem_25_product (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) (c : ℝ) (_hc : 0 < c) :
    ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          ((ℓ ^ 2 : ℕ) : ℝ) ≤ c * (Fintype.card D : ℝ) ^ 2 →
          c₃ * (Fintype.card D : ℝ) ^ 2 ≤ ((ℓ ^ 2 : ℕ) : ℝ) * (Dmin C ℓ : ℝ) ^ 2 ∧
          ((ℓ ^ 2 : ℕ) : ℝ) * (Dmin C ℓ : ℝ) ^ 2 ≤ c₄ * (Fintype.card D : ℝ) ^ 2 := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_25 R a hR ha w δ
  refine ⟨c₁ ^ 2, c₂ ^ 2 * max 1 c, by positivity, by positivity, max n₀ 1, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ hℓc
  obtain ⟨-, hlo, hhi⟩ := h D C hC hI hk hd hB ((le_max_left _ _).trans hn) ℓ hℓ
  rw [sqrt_side] at hlo hhi
  set n := Fintype.card D with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hℓ0 : (0 : ℝ) < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0
      have : n = 0 := by simpa using hℓ
      rw [this] at hn1
      norm_num at hn1
    · exact_mod_cast h0
  have e1 := side_mul_max (n := (n : ℝ)) hℓ0
  have hD0 : (0 : ℝ) ≤ Dmin C ℓ := Nat.cast_nonneg _
  have hM0 : 0 ≤ max 1 ((n : ℝ) / ℓ) := zero_le_one.trans (le_max_left _ _)
  have e2 : c₁ * max (ℓ : ℝ) n ≤ ℓ * Dmin C ℓ := by
    rw [← e1]
    calc c₁ * (ℓ * max 1 ((n : ℝ) / ℓ)) = ℓ * (c₁ * max 1 ((n : ℝ) / ℓ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hℓ0.le
  have e3 : (ℓ : ℝ) * Dmin C ℓ ≤ c₂ * max (ℓ : ℝ) n := by
    rw [← e1]
    calc (ℓ : ℝ) * Dmin C ℓ ≤ ℓ * (c₂ * max 1 ((n : ℝ) / ℓ)) :=
          mul_le_mul_of_nonneg_left hhi hℓ0.le
      _ = _ := by ring
  push_cast at hℓc ⊢
  constructor
  · calc c₁ ^ 2 * (n : ℝ) ^ 2 = (c₁ * n) ^ 2 := by ring
      _ ≤ ((ℓ : ℝ) * Dmin C ℓ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) (le_trans ?_ e2) 2
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le
      _ = _ := by ring
  · calc (ℓ : ℝ) ^ 2 * (Dmin C ℓ : ℝ) ^ 2 = ((ℓ : ℝ) * Dmin C ℓ) ^ 2 := by ring
      _ ≤ (c₂ * max (ℓ : ℝ) n) ^ 2 := pow_le_pow_left₀ (by positivity) e3 2
      _ = c₂ ^ 2 * (max (ℓ : ℝ) n) ^ 2 := by ring
      _ ≤ c₂ ^ 2 * (max 1 c * (n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (ℓ : ℝ) n with h3 | h3
          · rw [max_eq_right h3]
            nlinarith [le_max_left 1 c, sq_nonneg (n : ℝ)]
          · rw [max_eq_left h3]
            exact hℓc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = _ := by ring

/-- **The depth for `Θ(n^α)` sites**, `α ≤ 2`: if `u n^α ≤ N ≤ v n^α`, then
`D_min = Θ(n ^ (1 - α / 2))`.  So the minimum depth is of order `√n` for `Θ(n)` sites, of order
`n ^ (1 / 4)` for `Θ(n ^ (3 / 2))` sites, and constant for `Θ(n²)` sites.  (For `α < 1` the condition
`N ≥ n` leaves no large `n`.) -/
theorem theorem_25_power (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) {α u v : ℝ} (hα : α ≤ 2)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
          u * (Fintype.card D : ℝ) ^ α ≤ ((ℓ ^ 2 : ℕ) : ℝ) →
          ((ℓ ^ 2 : ℕ) : ℝ) ≤ v * (Fintype.card D : ℝ) ^ α →
          c₅ * (Fintype.card D : ℝ) ^ (1 - α / 2) ≤ Dmin C ℓ ∧
          (Dmin C ℓ : ℝ) ≤ c₆ * (Fintype.card D : ℝ) ^ (1 - α / 2) := by
  obtain ⟨c₁, c₂, h1, h2, n₀, h⟩ := theorem_25 R a hR ha w δ
  refine ⟨c₁ / Real.sqrt v, c₂ * max 1 (1 / Real.sqrt u), by positivity, by positivity,
    max n₀ 1, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ hlow hupp
  obtain ⟨-, hlo, hhi⟩ := h D C hC hI hk hd hB ((le_max_left _ _).trans hn) ℓ hℓ
  have hn1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast (le_max_right _ _).trans hn
  set n : ℝ := (Fintype.card D : ℝ)
  have hn0 : 0 < n := by linarith
  set x : ℝ := n ^ (α / 2) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hxx : n ^ α = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  have hy : n ^ (1 - α / 2) = n / x := by rw [Real.rpow_sub hn0, Real.rpow_one]
  have hy1 : 1 ≤ n / x := by
    rw [← hy]
    exact Real.one_le_rpow hn1 (by linarith)
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  -- the side of the grid is of order `x`
  set s : ℝ := Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ)
  have hs1 : Real.sqrt u * x ≤ s := by
    rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul hu.le, ← hxx]
    exact Real.sqrt_le_sqrt hlow
  have hs2 : s ≤ Real.sqrt v * x := by
    rw [← Real.sqrt_sq hx0.le, ← Real.sqrt_mul hv.le, ← hxx]
    exact Real.sqrt_le_sqrt hupp
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  rw [hy]
  constructor
  · calc c₁ / Real.sqrt v * (n / x) = c₁ * (n / (Real.sqrt v * x)) := by field_simp
      _ ≤ c₁ * (n / s) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn0.le hs0 hs2) h1.le
      _ ≤ c₁ * max 1 (n / s) := mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le
      _ ≤ _ := hlo
  · refine hhi.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) h2.le
    · exact le_trans hy1 (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · calc n / s ≤ n / (Real.sqrt u * x) :=
            div_le_div_of_nonneg_left hn0.le (by positivity) hs1
        _ = 1 / Real.sqrt u * (n / x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Constant depth needs quadratically many sites.**  An exact circuit of depth at most `Δ`, for
any placement on the `ℓ × ℓ` grid, forces `N = ℓ² ≥ (c₁ n / Δ)²`. -/
theorem quadratic_sites_necessary {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (hC : C.Commuting)
    (hI : C.Indep) (hk : R * Fintype.card D ≤ C.k)
    (hd : (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance)
    (hn : lengthThreshold a ≤ Fintype.card D) {ℓ Δ : ℕ} (hΔ : 0 < Δ)
    (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2))
    (hex : c.IsExact C) (hdep : c.depth ≤ Δ) :
    (lowerConst R a * Fintype.card D / Δ) ^ 2 ≤ ((ℓ ^ 2 : ℕ) : ℝ) := by
  have h1 := lower_bound C hR ha hC hI hk hd hn pos c hex
  rw [sqrt_side] at h1
  have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hn1 : 1 ≤ Fintype.card D := (le_max_left _ _).trans hn
  have hℓ0 : (0 : ℝ) < ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0
      obtain ⟨q⟩ := Fintype.card_pos_iff.mp hn1
      exact (pos q).1.elim0
    · exact_mod_cast h0
  have h2 : lowerConst R a * ((Fintype.card D : ℝ) / ℓ) ≤ Δ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (lowerConst_pos hR ha).le).trans
      (h1.trans (by exact_mod_cast hdep))
  have h3 : lowerConst R a * Fintype.card D / Δ ≤ ℓ := by
    rw [div_le_iff₀ hΔ']
    rw [← mul_div_assoc, div_le_iff₀ hℓ0] at h2
    linarith
  push_cast
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg (lowerConst_pos hR ha).le
    (Nat.cast_nonneg _)) hΔ'.le) h3 2

/-- **Quadratically many sites suffice for constant depth**: if `N = ℓ² ≥ c n²` and `N ≥ n`, some
placement has an exact circuit whose depth is bounded by a constant that depends only on
`w, δ, c`. -/
theorem quadratic_sites_sufficient {w δ : ℕ} (hC : C.Commuting) (hB : HasBoundedGenerators C w δ)
    (hn : 1 ≤ Fintype.card D) {ℓ : ℕ} (hℓ : Fintype.card D ≤ ℓ ^ 2) {c : ℝ} (hc : 0 < c)
    (hℓc : c * (Fintype.card D : ℝ) ^ 2 ≤ ((ℓ ^ 2 : ℕ) : ℝ)) :
    ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c' : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
      c'.IsExact C ∧ IsBasic c' ∧
        (c'.depth : ℝ) ≤ gridConst w δ 1 * max 1 (1 / Real.sqrt c) := by
  obtain ⟨pos, c', h1, h2, h3⟩ := upper_bound C hC hB hn hℓ
  refine ⟨pos, c', h1, h2, h3.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (gridConst_pos w δ 1).le
  refine max_le_max le_rfl ?_
  have hn' : (0 : ℝ) < Fintype.card D := by exact_mod_cast hn
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h4 : Real.sqrt c * Fintype.card D ≤ Real.sqrt ((ℓ ^ 2 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt hc.le]
    exact hℓc
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h4) hsc, one_mul, mul_comm]
  exact h4

end Main

end IntrinsicCost
