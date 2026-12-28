import Mathlib
import IntrinsicCost.Circuit.Tree

/-!
# Layers of disjoint gates and their matrix entries

`prod_embedOp_apply` computes the entries of a product of gates with disjoint supports.
`uLayer` packages a finite family of disjoint gates into a layer of the circuit model, and
`Proto.uLayer` is the resulting rule for protocols.
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

section Product

variable {X : Type} [DecidableEq X] [Fintype X]

open Classical in
/-- Entries of a product of operators on pairwise disjoint sets of sites. -/
theorem prod_embedOp_apply : ∀ (m : ℕ) (S : Fin m → Finset X)
    (M : (i : Fin m) → Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ),
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) → ∀ x y : X → Fin 2,
    (List.ofFn fun i => embedOp (S i) (M i)).prod x y =
      if (∀ w, (∀ i, w ∉ S i) → x w = y w) then
        ∏ i, M i (restrictCfg (S i) x) (restrictCfg (S i) y) else 0
  | 0, S, M, _, x, y => by
    rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Fin.prod_univ_zero]
    refine if_congr ⟨fun h w _ => congrFun h w, fun h => funext fun w => h w ?_⟩ rfl rfl
    exact fun i => i.elim0
  | m + 1, S, M, hS, x, y => by
    have ih := prod_embedOp_apply m (fun i => S i.succ) (fun i => M i.succ)
      (fun i j h => hS _ _ fun h' => h (Fin.succ_injective _ h'))
    have hrest : ∀ (u : ↥(S 0) → Fin 2) (i : Fin m),
        restrictCfg (S i.succ) (overlay (S 0) x u) = restrictCfg (S i.succ) x := by
      intro u i
      funext s
      exact overlay_of_notMem x u
        (fun h => Finset.disjoint_left.mp (hS 0 i.succ (Fin.succ_ne_zero i).symm) h s.2)
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_agree_off (S 0) x]
    · rw [Finset.sum_eq_single (restrictCfg (S 0) y)]
      · rw [embedOp_apply, if_pos fun w hw => (overlay_of_notMem x _ hw).symm, restrict_overlay,
          ih, Fin.prod_univ_succ]
        simp only [hrest]
        have hiff : (∀ w, (∀ i : Fin m, w ∉ S i.succ) →
            overlay (S 0) x (restrictCfg (S 0) y) w = y w) ↔
            (∀ w, (∀ i : Fin (m + 1), w ∉ S i) → x w = y w) := by
          constructor
          · intro h w hw
            rw [← h w fun i => hw i.succ, overlay_of_notMem _ _ (hw 0)]
          · intro h w hw
            by_cases h0 : w ∈ S 0
            · simp [overlay, h0, restrictCfg]
            · rw [overlay_of_notMem _ _ h0]
              refine h w fun i => ?_
              refine Fin.cases h0 (fun j => hw j) i
        by_cases h : ∀ w, (∀ i : Fin (m + 1), w ∉ S i) → x w = y w
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mp h')), mul_zero]
      · intro u _ hu
        rw [ih, if_neg, mul_zero]
        intro h
        apply hu
        funext s
        have h1 := h s.1 fun i hi =>
          Finset.disjoint_left.mp (hS 0 i.succ (Fin.succ_ne_zero i).symm) s.2 hi
        have h2 := congrFun (restrict_overlay (S 0) x u) s
        exact h2.symm.trans h1
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro z hz
      rw [embedOp_apply, if_neg hz, zero_mul]

end Product

section ULayer

variable {X : Type} [DecidableEq X]

/-- A primitive with `nO` outcomes and one Kraus operator per outcome. -/
def mkPrim (S : Finset X) {nO : ℕ} (K : Fin nO → Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ)
    (h : ∑ o, (K o)ᴴ * K o = 1) : QOp X where
  sites := S
  nOut := nO
  nKr := 1
  kraus := fun o _ => K o
  tp := by simpa using h

variable {ι : Type} [Fintype ι] {nO : ℕ} (S : ι → Finset X)
  (K : (i : ι) → Fin nO → Matrix (↥(S i) → Fin 2) (↥(S i) → Fin 2) ℂ)

/-- A layer given by a finite family of primitives on disjoint sets. -/
noncomputable def uLayer {ok : QOp X → Prop} (htp : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hok : ∀ i, ok (mkPrim (S i) (K i) (htp i))) :
    GLayer X ok where
  m := Fintype.card ι
  prim := fun i => mkPrim (S ((Fintype.equivFin ι).symm i)) (K ((Fintype.equivFin ι).symm i))
    (htp _)
  prim_ok := fun _ => hok _
  disj := fun _ _ h => hd _ _ fun h' => h ((Fintype.equivFin ι).symm.injective h')

open Classical in
/-- The operator of a family of primitives on disjoint sets, for the outcomes `r`. -/
noncomputable def uOp (r : ι → Fin nO) : Matrix (X → Fin 2) (X → Fin 2) ℂ := fun x y =>
  if (∀ w, (∀ i, w ∉ S i) → x w = y w) then
    ∏ i, K i (r i) (restrictCfg (S i) x) (restrictCfg (S i) y) else 0

variable [Fintype X]

lemma uLayer_op {ok : QOp X → Prop} (htp : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hok : ∀ i, ok (mkPrim (S i) (K i) (htp i)))
    (o : (uLayer S K htp hd hok).Out) (a : (uLayer S K htp hd hok).KIdx) :
    (uLayer S K htp hd hok).op o a = uOp S K (fun i => o (Fintype.equivFin ι i)) := by
  classical
  ext x y
  set e := Fintype.equivFin ι
  have h := prod_embedOp_apply (Fintype.card ι) (fun i => S (e.symm i))
    (fun i => K (e.symm i) (o i)) (fun i j h => hd _ _ fun h' => h (e.symm.injective h')) x y
  refine (Eq.trans rfl h).trans ?_
  unfold uOp
  have hiff : (∀ w, (∀ i, w ∉ S (e.symm i)) → x w = y w) ↔
      (∀ w, (∀ i, w ∉ S i) → x w = y w) := by
    refine ⟨fun h w hw => h w fun i => hw _, fun h w hw => h w fun i => ?_⟩
    have := hw (e i)
    rwa [e.symm_apply_apply] at this
  by_cases h' : ∀ w, (∀ i, w ∉ S i) → x w = y w
  · rw [if_pos (hiff.mpr h'), if_pos h']
    refine Fintype.prod_equiv e.symm _ _ fun i => ?_
    let o' : Fin (Fintype.card ι) → Fin nO := o
    have hoi : o' (e (e.symm i)) = o' i := congrArg o' (e.apply_symm_apply i)
    exact congrArg (fun r => K (e.symm i) r (restrictCfg (S (e.symm i)) x)
      (restrictCfg (S (e.symm i)) y)) hoi.symm
  · rw [if_neg (fun h2 => h' (hiff.mp h2)), if_neg h']

variable {G : SimpleGraph X} {Y : Type*} {A : Matrix (X → Fin 2) Y ℂ}

/-- The protocol rule for a layer of disjoint primitives; the report is the list of outcomes. -/
theorem Proto.uLayer (htp : ∀ i, ∑ o, (K i o)ᴴ * K i o = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hok : ∀ i, HwLocal G (mkPrim (S i) (K i) (htp i)))
    (hgate : ∀ i, BasicGate (mkPrim (S i) (K i) (htp i))) :
    Proto G A (fun r : ι → Fin nO => uOp S K r * A) 1 := by
  refine Proto.layer (IntrinsicCost.uLayer S K htp hd hok) (fun i => hgate _)
    (fun o i => o (Fintype.equivFin ι i)) fun o a => ⟨1, ?_⟩
  rw [uLayer_op, one_smul]

end ULayer

end IntrinsicCost
