import IntrinsicCost.Main.CountedPreparation

/-! Local check against v3 Section II B and Theorem 25. Derive the product law
    from the counted depth bounds, with a witness for the minimum. -/

open IntrinsicCutCost IntrinsicCost
namespace C3Check

private lemma square_scale {l n d x y : ℝ} (hl : 0 < l) (hn : 0 ≤ n)
    (hx : 0 < x) (lo : x * max 1 (n / l) ≤ d) (hi : d ≤ y * max 1 (n / l)) :
    x ^ 2 * max (l ^ 2) (n ^ 2) ≤ l ^ 2 * d ^ 2 ∧
    l ^ 2 * d ^ 2 ≤ y ^ 2 * max (l ^ 2) (n ^ 2) := by
  have h : max (l ^ 2) (n ^ 2) = (l * max 1 (n / l)) ^ 2 := by
    rw [mul_max_of_nonneg _ _ hl.le, mul_one, mul_div_cancel₀ _ hl.ne']
    rcases le_total l n with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hl.le h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hn h 2)]
  have h0 : 0 ≤ x * max 1 (n / l) := by positivity
  rw [h, mul_pow]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 lo 2) (sq_nonneg l)
    rwa [mul_pow, mul_left_comm] at h1
  · have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0.trans lo) hi 2) (sq_nonneg l)
    rwa [mul_pow, mul_left_comm] at h2

/-- With preparations counted, an exact circuit attains the minimum over all placements.
    For every square size N at least n, its N times depth squared scales as max(N, n²). -/
theorem counted_grid_product (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (w δ : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ,
      ∀ (D : Type) [Fintype D] [DecidableEq D] (C : PauliList D),
        C.Commuting → C.Indep → R * Fintype.card D ≤ C.k →
        (⌈a * Fintype.card D⌉₊ : ℕ∞) ≤ C.distance → HasBoundedGenerators C w δ →
        n₀ ≤ Fintype.card D → ∀ ℓ : ℕ, Fintype.card D ≤ ℓ ^ 2 →
        ∃ (pos : D ↪ Fin ℓ × Fin ℓ) (c : HwCircuit (gridGraph ℓ ℓ) pos (Fin C.r → ZMod 2)),
          c.IsExact C ∧ CountsPreparation c ∧
          (∀ (q : D ↪ Fin ℓ × Fin ℓ) (b : HwCircuit (gridGraph ℓ ℓ) q (Fin C.r → ZMod 2)),
            b.IsExact C → CountsPreparation b → c.depth ≤ b.depth) ∧
          A * max ((ℓ : ℝ) ^ 2) ((Fintype.card D : ℝ) ^ 2) ≤ (ℓ : ℝ) ^ 2 * (c.depth : ℝ) ^ 2 ∧
          (ℓ : ℝ) ^ 2 * (c.depth : ℝ) ^ 2 ≤ B * max ((ℓ : ℝ) ^ 2) ((Fintype.card D : ℝ) ^ 2) := by
  obtain ⟨x, y, hx, hy, m, h⟩ := theorem_25_counted R a hR ha w δ
  refine ⟨x ^ 2, y ^ 2, by positivity, by positivity, max 1 m, ?_⟩
  intro D _ _ C hC hI hk hd hB hn ℓ hℓ
  obtain ⟨ne, lo, hi⟩ := h D C hC hI hk hd hB ((le_max_right _ _).trans hn) ℓ hℓ
  obtain ⟨pos, c, hc, hp, hmin⟩ := Nat.sInf_mem ne
  refine ⟨pos, c, hc, hp, ?_, ?_⟩
  · intro q b hb hbp
    rw [hmin]
    exact Nat.sInf_le (s := exactDepthsPrep C ℓ) ⟨q, b, hb, hbp, rfl⟩
  · have hpos : 0 < ℓ := by
      have : 1 ≤ ℓ ^ 2 := le_trans (le_max_left 1 m) (le_trans hn hℓ)
      exact Nat.pos_of_ne_zero (fun hzero => by simp [hzero] at this)
    rw [sqrt_side] at lo hi
    rw [hmin]
    exact square_scale (by exact_mod_cast hpos) (Nat.cast_nonneg _) hx lo hi

#print axioms counted_grid_product
end C3Check
