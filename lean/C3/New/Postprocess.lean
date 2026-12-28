import C3.New.LowerCertificate
import C3.New.Relations
import IntrinsicCost.Main.CountedPreparation

/-!
# Classical processing of the report

`recast f c` is the circuit `c` with the report `f` of the report of `c`.  It has the same operators,
operations, depth and numbers of layers of every type of operation (`recast_counts`, `recast_ops`).
`proj_supp`, `proj_flip` and `proj_diag` are the relations of a syndrome projector of a CSS check list.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {R R' : Type}

/-- The counts of layers do not change. -/
theorem recast_counts (f : R → R') (c : HwCircuit G pos R) :
    (recast f c).depth = c.depth ∧ (recast f c).T2 = c.T2 ∧
      ∀ Q, (recast f c).worstLayersWith Q = c.worstLayersWith Q := by
  classical
  refine ⟨?_, recast_worst f c _, recast_worst f c⟩
  unfold HwCircuit.depth
  have h3 : (Finset.univ.filter fun β : (recast f c).FTraj => (recast f c).K β ≠ 0) =
      (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).map (recastTraj f c).toEmbedding := by
    ext β
    obtain ⟨β, rfl⟩ := (recastTraj f c).surjective β
    simp [recast_K]
  have h4 : ((Finset.univ.filter fun β : (recast f c).FTraj => (recast f c).K β ≠ 0).sup
      fun β => (recast f c).tree.layers β.2.1) =
      (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).sup fun β => c.tree.layers β.2.1 := by
    rw [h3, Finset.sup_map]
    exact Finset.sup_congr rfl fun β _ => relabel_layers f c.tree β.2.1
  convert h4

omit [DecidableEq D] in
/-- The operations do not change. -/
theorem recast_ops (f : R → R') (c : HwCircuit G pos R) :
    (∀ P, c.AllPrims P → (recast f c).AllPrims P) ∧
      (CountsPreparation c → CountsPreparation (recast f c)) :=
  ⟨fun _ h => relabel_allPrims f c.tree h, fun h => relabel_preparedFirst f c.tree _ h⟩

end Circuit

section Proj

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} (kind : Fin r → Bool) (H : Fin r → D → ZMod 2)
  (σ : Fin r → ZMod 2)

/-- The support of a syndrome projector: the `Z` checks have the given values. -/
lemma proj_supp (hC : (cssCode kind H σ).Commuting) (s : Fin r → ZMod 2) (j : Fin r) (hk : kind j = true)
    (x y : D → Fin 2) (h0 : (cssCode kind H σ).proj s x y ≠ 0) : dt (mb (H j)) x = s j + σ j := by
  have h := congrFun (congrFun (check_mul_proj (cssCode kind H σ) hC s j) x) y
  have e0 : (cssCode kind H σ).check j = zs (σ j) • pauliOp (tvec true (H j)) := by
    rw [← hk]; rfl
  rw [e0, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    pauli_z_mul, ← mul_assoc] at h
  have h5 := mul_right_cancel₀ h0 h
  rw [← zs_add] at h5
  have h6 := zs_inj h5
  rw [← h6]
  have := CharTwo.add_self_eq_zero (σ j)
  linear_combination -this

/-- A syndrome projector is invariant under a product of `X` that commutes with the checks. -/
lemma proj_flip (s : Fin r → ZMod 2) (g : D → ZMod 2) (hg : ∀ j, kind j = true → ∑ q, H j q * g q = 0)
    (x y : D → Fin 2) :
    (cssCode kind H σ).proj s (fl (mb g) x) (fl (mb g) y) = (cssCode kind H σ).proj s x y := by
  have hc := pauli_comm_proj (cssCode kind H σ) (tvec false g) (fun (j : Fin r) => by
    refine (symp_tvec kind H σ false g j).trans ?_
    split_ifs with hk
    · rfl
    · exact hg j (by simpa using hk)) s
  have h := congrFun (congrFun hc x) (fl (mb g) y)
  rw [pauli_x_mul, mul_pauli_x, fl_self] at h
  exact h

/-- A syndrome projector commutes with a product of `Z` that commutes with the checks. -/
lemma proj_diag (s : Fin r → ZMod 2) (g : D → ZMod 2) (hg : ∀ j, kind j = false → ∑ q, H j q * g q = 0)
    (x y : D → Fin 2) (h0 : (cssCode kind H σ).proj s x y ≠ 0) : dt (mb g) x = dt (mb g) y := by
  have hc := pauli_comm_proj (cssCode kind H σ) (tvec true g) (fun (j : Fin r) => by
    refine (symp_tvec kind H σ true g j).trans ?_
    split_ifs with hk
    · rfl
    · exact hg j (by simpa using hk)) s
  have h := congrFun (congrFun hc x) y
  rw [pauli_z_mul, mul_pauli_z, mul_comm] at h
  exact zs_inj (mul_left_cancel₀ h0 h)

end Proj

end C3
