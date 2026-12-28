import C3.Base
import IntrinsicCost.Main.CountedPreparation

/-!
# Circuits with a CNOT gate on every edge

`GTree.Applies e T β`: some layer on the trajectory `β` contains a CNOT gate on the pair of sites `e`.
The operations of a layer have disjoint supports.  Therefore the CNOT gates between one site and `d` other
sites lie in `d` different layers (`card_le_layersWith`), and a circuit that applies a CNOT gate on every
edge of a graph has at least as many layers of CNOT gates as the largest degree of the graph
(`degree_le_cnot_layers`).  The bound holds for all adaptive circuits, and also if the circuit uses further
operations.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

section Cover

variable {V : Type} [DecidableEq V] {ok : QOp V → Prop} {R : Type}

/-- Some layer on the trajectory contains a CNOT gate on the pair `e` of sites. -/
def Applies [Fintype V] (e : Finset V) : (T : GTree V ok R) → T.Traj → Prop
  | GTree.stop _, _ => False
  | GTree.step L next, ⟨o, _, β⟩ =>
      (∃ i, (L.prim i).IsCNOT ∧ (L.prim i).sites = e) ∨ Applies e (next o) β
  | GTree.coin _ _ _ next, ⟨i, β⟩ => Applies e (next i) β

/-- The CNOT gates between the site `v` and the sites in `N` lie in different layers. -/
theorem card_le_layersWith [Fintype V] (v : V) : ∀ (T : GTree V ok R) (β : T.Traj) (N : Finset V),
    v ∉ N → (∀ w ∈ N, Applies {v, w} T β) → N.card ≤ T.layersWith QOp.IsCNOT β
  | GTree.stop _, _, N, _, h => by
    rw [Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w hw => h w hw)]
    exact Nat.zero_le _
  | GTree.step L next, ⟨o, a, β⟩, N, hv, h => by
    classical
    have ih := card_le_layersWith v (next o) β (N.filter fun w => Applies {v, w} (next o) β)
      (fun h' => hv (Finset.mem_filter.mp h').1) fun w hw => (Finset.mem_filter.mp hw).2
    have h1 : (N.filter fun w => ¬ Applies {v, w} (next o) β).card ≤
        if ∃ i, (L.prim i).IsCNOT then 1 else 0 := by
      have hw : ∀ w ∈ N.filter fun w => ¬ Applies {v, w} (next o) β,
          ∃ i, (L.prim i).IsCNOT ∧ (L.prim i).sites = {v, w} := fun w hw => by
        obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hw
        exact (h w h2).resolve_right h3
      split_ifs with hex
      · rw [Finset.card_le_one]
        intro w h2 w' h2'
        obtain ⟨i, -, h3⟩ := hw w h2
        obtain ⟨i', -, h3'⟩ := hw w' h2'
        have hii : i = i' := by
          by_contra hne
          have h4 := L.disj i i' hne
          rw [h3, h3', Finset.disjoint_left] at h4
          exact h4 (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        subst hii
        have h5 : w ∈ ({v, w'} : Finset V) := by
          rw [← h3', h3]; simp
        rcases Finset.mem_insert.mp h5 with h6 | h6
        · exact absurd (h6 ▸ (Finset.mem_filter.mp h2).1) hv
        · exact Finset.mem_singleton.mp h6
      · refine (Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun w h2 => ?_)).le
        obtain ⟨i, h3, -⟩ := hw w h2
        exact hex ⟨i, h3⟩
    have h2 : (GTree.step L next).layersWith QOp.IsCNOT ⟨o, a, β⟩ =
        (if ∃ i, (L.prim i).IsCNOT then 1 else 0) + (next o).layersWith QOp.IsCNOT β := rfl
    rw [h2, ← Finset.card_filter_add_card_filter_not (s := N) fun w => Applies {v, w} (next o) β]
    omega
  | GTree.coin _ _ _ next, ⟨i, β⟩, N, hv, h => card_le_layersWith v (next i) β N hv h

end Cover

section Circuit

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-- **The circuit applies a CNOT gate on every edge of the graph `F`** on some trajectory with a nonzero
operator. -/
def EveryEdge (F : SimpleGraph V) (c : HwCircuit G pos R) : Prop :=
  ∃ β, c.K β ≠ 0 ∧ ∀ u v, F.Adj u v → Applies {u, v} c.tree β.2.1

/-- **The degree bound.**  A circuit that applies a CNOT gate on every edge of a graph has at least as many
layers of CNOT gates as every site has neighbors in the graph. -/
theorem degree_le_cnot_layers (F : SimpleGraph V) [DecidableRel F.Adj] (c : HwCircuit G pos R)
    (h : EveryEdge F c) (v : V) :
    (Finset.univ.filter fun w => F.Adj v w).card ≤ c.worstLayersWith QOp.IsCNOT := by
  classical
  obtain ⟨β, h1, h2⟩ := h
  refine (card_le_layersWith v c.tree β.2.1 _ (fun h3 => ?_) fun w hw =>
    h2 v w (Finset.mem_filter.mp hw).2).trans ?_
  · exact F.loopless.irrefl v (Finset.mem_filter.mp h3).2
  · unfold HwCircuit.worstLayersWith
    exact Finset.le_sup (f := fun β : c.FTraj => c.tree.layersWith QOp.IsCNOT β.2.1)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)

end Circuit

end C3
