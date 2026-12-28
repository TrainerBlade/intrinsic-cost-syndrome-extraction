import Mathlib
import IntrinsicCost.Upstream.Lemma33
import IntrinsicCost.Upstream.Theorem35

/-!
# Syndrome projectors as products over classes of checks
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

/-- The sign `(-1)^b` in the syndrome projectors. -/
noncomputable def zs (b : ZMod 2) : ℂ := if b = 1 then -1 else 1

lemma zs_mul_self (b : ZMod 2) : zs b * zs b = 1 := by
  unfold zs
  split_ifs <;> norm_num

lemma zs_add (b b' : ZMod 2) : zs (b + b') = zs b * zs b' := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h b with rfl | rfl <;> rcases h b' with rfl | rfl <;> simp [zs, h11]

/-- Products of two families that commute with each other can be merged. -/
lemma prod_ofFn_mul {M : Type*} [Monoid M] : ∀ (r : ℕ) (f g : Fin r → M),
    (∀ i j, g i * f j = f j * g i) →
      (List.ofFn f).prod * (List.ofFn g).prod = (List.ofFn fun i => f i * g i).prod
  | 0, f, g, _ => by simp
  | r + 1, f, g, h => by
    have ih := prod_ofFn_mul r (fun i => f i.succ) (fun i => g i.succ) fun i j => h _ _
    have hc : Commute (g 0) (List.ofFn fun i : Fin r => f i.succ).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      rw [List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact h 0 i.succ
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ← ih]
    calc f 0 * (List.ofFn fun i : Fin r => f i.succ).prod *
          (g 0 * (List.ofFn fun i : Fin r => g i.succ).prod)
        = f 0 * ((List.ofFn fun i : Fin r => f i.succ).prod * g 0) *
            (List.ofFn fun i : Fin r => g i.succ).prod := by simp only [mul_assoc]
      _ = f 0 * (g 0 * (List.ofFn fun i : Fin r => f i.succ).prod) *
            (List.ofFn fun i : Fin r => g i.succ).prod := by rw [hc.eq]
      _ = _ := by simp only [mul_assoc]

variable {D : Type} [Fintype D] [DecidableEq D] (C : PauliList D)

/-- The factor `(1 + (-1)^b P_j) / 2` of a syndrome projector. -/
noncomputable def fac (j : Fin C.r) (b : ZMod 2) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + zs b • C.check j)

lemma proj_eq_fac (s : Fin C.r → ZMod 2) :
    C.proj s = (List.ofFn fun j => fac C j (s j)).prod := rfl

lemma check_sq (j : Fin C.r) : C.check j * C.check j = 1 := Upstream.Lemma33.l33_check_sq C j

lemma fac_comm (hC : C.Commuting) (i j : Fin C.r) (b b' : ZMod 2) :
    fac C i b * fac C j b' = fac C j b' * fac C i b := by
  have h := Upstream.Lemma33.l33_check_comm C hC i j
  unfold fac
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one]
  rw [h]
  module

lemma fac_mul (j : Fin C.r) (b b' : ZMod 2) :
    fac C j b * fac C j b' = if b = b' then fac C j b else 0 := by
  have h := check_sq C j
  have hz := zs_mul_self b
  unfold fac
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, h]
  split_ifs with hb
  · subst hb
    match_scalars
    · linear_combination (1 / 4) * hz
    · ring
  · have hz' : zs b' = - zs b := by
      have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases hc b with rfl | rfl <;> rcases hc b' with rfl | rfl <;> simp [zs] at hb ⊢
    rw [hz']
    match_scalars
    · linear_combination (-1 / 4) * hz
    · ring

/-- The product of the projector factors of the checks in `J`. -/
noncomputable def facOn (J : Finset (Fin C.r)) (s : Fin C.r → ZMod 2) :
    Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  (List.ofFn fun j => if j ∈ J then fac C j (s j) else 1).prod

lemma facOn_univ (s : Fin C.r → ZMod 2) : facOn C Finset.univ s = C.proj s := by
  rw [proj_eq_fac]
  unfold facOn
  simp only [Finset.mem_univ, if_true]

lemma facOn_empty (s : Fin C.r → ZMod 2) : facOn C ∅ s = 1 := by
  unfold facOn
  simp only [Finset.notMem_empty, if_false]
  refine List.prod_eq_one fun x hx => ?_
  rw [List.mem_ofFn] at hx
  obtain ⟨_, rfl⟩ := hx
  rfl

lemma facOn_congr {J : Finset (Fin C.r)} {s s' : Fin C.r → ZMod 2} (h : ∀ j ∈ J, s j = s' j) :
    facOn C J s = facOn C J s' := by
  unfold facOn
  congr 2
  funext j
  split_ifs with hj
  · rw [h j hj]
  · rfl

lemma facOn_mul (hC : C.Commuting) {J J' : Finset (Fin C.r)} (hd : Disjoint J J')
    (s s' : Fin C.r → ZMod 2) : facOn C J s * facOn C J' s' =
      facOn C (J ∪ J') (fun j => if j ∈ J then s j else s' j) := by
  unfold facOn
  rw [prod_ofFn_mul]
  · congr 2
    funext j
    by_cases h1 : j ∈ J
    · have h2 : j ∉ J' := Finset.disjoint_left.mp hd h1
      simp [h1, h2]
    · by_cases h2 : j ∈ J' <;> simp [h1, h2]
  · intro i j
    split_ifs
    · exact fac_comm C hC _ _ _ _
    · rw [Matrix.one_mul, Matrix.mul_one]
    · rw [Matrix.one_mul, Matrix.mul_one]
    · rfl

lemma proj_mul_proj (hC : C.Commuting) (s s' : Fin C.r → ZMod 2) :
    C.proj s * C.proj s' = if s = s' then C.proj s else 0 := by
  rw [proj_eq_fac, proj_eq_fac, prod_ofFn_mul _ _ _ fun i j => fac_comm C hC _ _ _ _]
  simp only [fac_mul]
  split_ifs with h
  · subst h
    simp
  · have h1 : ∃ j, s j ≠ s' j := by
      by_contra hcon
      push Not at hcon
      exact h (funext hcon)
    obtain ⟨j, hj⟩ := h1
    refine List.prod_eq_zero ?_
    rw [List.mem_ofFn]
    exact ⟨j, if_neg hj⟩

lemma proj_herm (hC : C.Commuting) (s : Fin C.r → ZMod 2) : (C.proj s)ᴴ = C.proj s :=
  Upstream.Theorem35.t35_proj_herm C hC s

end IntrinsicCost
