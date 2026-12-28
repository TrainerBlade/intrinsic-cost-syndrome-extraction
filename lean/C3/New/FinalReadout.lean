import C3.New.PauliBlocks
import IntrinsicCost.Main.Theorem25

/-!
# Extraction with all measurements in the final layer

One ancilla qubit per check is prepared in `|+⟩` and controls its check.  The checks are treated in color classes with disjoint supports;
the controlled one-qubit Pauli gates of a class form at most `w` matchings, each done by permutation routing.  In the last layer all
these ancilla qubits are measured in the `X` basis.

* `Sched.checks`: the operator of all controlled checks as a fixed schedule of unitary gates, with its action on states on which every
  check is a sign: the ancilla `j` picks up the sign of the check `j`.
* `readout_K`: the operator of a trajectory with outcomes `o` is a multiple of the projector of the syndrome `o + σ`.
* `final_readout`: the resulting circuit on an `m × m` grid with `m ≥ s` and `n + r ≤ s²`.
-/

set_option linter.unusedSectionVars false

namespace C3.Fixed

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic IntrinsicCost.Upstream.Lemma33

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}

/-! ### Pauli operators of the data on the register -/

/-- The Pauli operator `v` of the data qubits on the register. -/
def push (pos : D ↪ V) (v : BinVec D) : BinVec V := ∑ q, site (pos q) fun k => v (q, k)

lemma push_apply (pos : D ↪ V) (v : BinVec D) (w : V) (k : Fin 2) : push pos v (w, k) = ∑ q, if w = pos q then v (q, k) else 0 := by
  unfold push
  rw [Finset.sum_apply]
  rfl

lemma push_data (pos : D ↪ V) (v : BinVec D) (q : D) (k : Fin 2) : push pos v (pos q, k) = v (q, k) := by
  rw [push_apply, Finset.sum_eq_single q, if_pos rfl]
  · intro q' _ h
    exact if_neg fun h' => h (pos.injective h').symm
  · exact fun h => absurd (Finset.mem_univ _) h

lemma push_off (pos : D ↪ V) (v : BinVec D) {w : V} (hw : ∀ q, pos q ≠ w) (k : Fin 2) : push pos v (w, k) = 0 := by
  rw [push_apply]
  exact Finset.sum_eq_zero fun q _ => if_neg fun h => hw q h.symm

lemma pauliOp_push (pos : D ↪ V) (v : BinVec D) : pauliOp (push pos v) = lift pos (pauliOp v) := by
  rw [lift_pauli, pauliOp_eq_locOp]
  congr 1
  funext w
  by_cases h : ∃ q, pos q = w
  · obtain ⟨q, rfl⟩ := h
    rw [siteFactor_data, push_data, push_data]
  · push Not at h
    rw [push_off pos v h, push_off pos v h, siteFactor_anc v ⟨w, h⟩, IntrinsicCost.pauli1_zero]

/-- The data qubits with the ancilla qubits in the state with amplitudes `amp`. -/
noncomputable def jj (pos : D ↪ V) (amp : (V → Fin 2) → ℂ) : Matrix (V → Fin 2) (D → Fin 2) ℂ := fun x y =>
  if (fun q => x (pos q)) = y then amp x else 0

lemma jj_mul (pos : D ↪ V) (amp : (V → Fin 2) → ℂ) (O : Op D) (x : V → Fin 2) (y : D → Fin 2) :
    (jj pos amp * O) x y = amp x * O (fun q => x (pos q)) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single fun q => x (pos q)]
  · rw [jj, if_pos rfl]
  · intro z _ hz
    rw [jj, if_neg (Ne.symm hz), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

lemma lift_jj (pos : D ↪ V) (amp : (V → Fin 2) → ℂ) (h : ∀ x x' : V → Fin 2, (∀ w : Anc pos, x w.1 = x' w.1) → amp x = amp x') (O : Op D) :
    lift pos O * jj pos amp = jj pos amp * O := by
  classical
  ext x y
  rw [jj_mul, Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos y fun w => x w.1)]
  · have h1 : ∀ w : Anc pos, x w.1 = fullCfg pos y (fun w => x w.1) w.1 := fun w =>
      (fullCfg_anc pos y (fun w => x w.1) w).symm
    have h2 : (fun q => fullCfg pos y (fun w => x w.1) (pos q)) = y := funext fun q => fullCfg_data pos _ _ q
    rw [lift_apply, if_pos h1, jj, if_pos h2, h2, ← h x _ h1, mul_comm]
  · intro z _ hz
    by_cases h1 : (fun q => z (pos q)) = y
    · have h2 : ¬ ∀ w : Anc pos, x w.1 = z w.1 := by
        intro h2
        refine hz ?_
        rw [← h1]
        have h3 : z = fullCfg pos (fun q => z (pos q)) (fun w => z w.1) := ((Upstream.Corollary39.c39_fullEquiv pos).apply_symm_apply z).symm
        rw [show (fun w : Anc pos => x w.1) = fun w => z w.1 from funext h2]
        exact h3
      rw [lift_apply, if_neg h2, zero_mul]
    · rw [jj, if_neg h1, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The signs `φ x` on the rows of a matrix. -/
noncomputable def signs {Y : Type} (φ : (V → Fin 2) → ZMod 2) (A : Matrix (V → Fin 2) Y ℂ) : Matrix (V → Fin 2) Y ℂ := fun x y => zs (φ x) * A x y

/-! ### The checks of one color class -/

section Color

variable (C : PauliList D) (ca : Fin C.r → V) (pos : D ↪ V)

/-- The pairs of a check in `S` and a qubit in its support. -/
def pairsOf (S : Finset (Fin C.r)) : Finset (Fin C.r × D) := Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∈ bsupp (C.bin p.1)

/-- The one-qubit factor of a check at a qubit. -/
def factor (p : Fin C.r × D) (k : Fin 2) : ZMod 2 := C.bin p.1 (p.2, k)

lemma not_supp {v : BinVec D} {q : D} (h : q ∉ bsupp v) (k : Fin 2) : v (q, k) = 0 := by
  unfold bsupp at h
  rw [Finset.mem_filter, not_and] at h
  have h1 := h (Finset.mem_univ _)
  push Not at h1
  rcases fin2_cases k with rfl | rfl
  · exact h1.1
  · exact h1.2

lemma pairU_color (S : Finset (Fin C.r)) (x : V → Fin 2) :
    pairU (pairsOf C S) (fun p => ca p.1) (fun p => pos p.2) (factor C) x = ∑ j ∈ S, bt (x (ca j)) • push pos (C.bin j) := by
  funext ⟨w, k⟩
  rw [pairU_apply, Finset.sum_apply]
  unfold pairsOf
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => j ∈ S]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), ∑ q, (if j ∈ S ∧ q ∈ bsupp (C.bin j) then
      bt (x (ca j)) * (if w = pos q then factor C (j, q) k else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun q _ => if_neg fun h => (Finset.mem_filter.mp hj).2 h.1
  refine (congrArg₂ (· + ·) rfl h1).trans ?_
  rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Pi.smul_apply, smul_eq_mul, push_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ bsupp (C.bin j)
  · rw [if_pos ⟨hj, hq⟩]
    rfl
  · rw [if_neg fun h => hq h.2]
    split_ifs
    · rw [not_supp hq, mul_zero]
    · rw [mul_zero]

variable {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) (t : Fin C.r → ZMod 2) (hA : ∀ j, pauliOp (push pos (C.bin j)) * A = zs (t j) • A)

include hA in
lemma sum_act (S : Finset (Fin C.r)) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) (c : Fin C.r → ZMod 2) :
    pauliOp (∑ j ∈ S, c j • push pos (C.bin j)) * A = zs (∑ j ∈ S, c j * t j) • A := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, pauliOp_zero_vec, Matrix.one_mul]
    simp [zs]
  | insert a S ha ih =>
    have h1 := ih fun i hi j hj => hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliOp_add_disjoint, Matrix.mul_assoc, h1, Matrix.mul_smul, zs_add, mul_comm (zs _),
      mul_smul]
    · congr 1
      rcases zmod2_cases (c a) with h2 | h2
      · rw [h2, zero_smul, zero_mul, pauliOp_zero_vec, Matrix.one_mul]
        simp [zs]
      · rw [h2, one_smul, one_mul, hA]
    · intro w
      by_cases hw : ∃ q ∈ bsupp (C.bin a), pos q = w
      · right
        obtain ⟨q, hq, rfl⟩ := hw
        intro k
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have h2 := Finset.disjoint_left.mp (hS a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) fun h => ha (h ▸ hj)) hq
        rw [Pi.smul_apply, push_data, not_supp h2, smul_zero]
      · left
        push Not at hw
        intro k
        rw [Pi.smul_apply, push_apply, Finset.sum_eq_zero, smul_zero]
        intro q _
        by_cases h2 : w = pos q
        · rw [if_pos h2, not_supp fun h => hw q h h2.symm]
        · rw [if_neg h2]

include hA in
/-- The controlled checks of a color class turn the sign of each check into a phase of its ancilla qubit. -/
lemma color_act (hne : ∀ j q, ca j ≠ pos q) (S : Finset (Fin C.r))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) (φ : (V → Fin 2) → ZMod 2)
    (hφ : ∀ x x' : V → Fin 2, (∀ j, x (ca j) = x' (ca j)) → φ x = φ x') (x : V → Fin 2) (y : Y) :
    (blk (pairU (pairsOf C S) (fun p => ca p.1) (fun p => pos p.2) (factor C)) *
      signs φ A) x y =
      zs (φ x + ∑ j ∈ S, bt (x (ca j)) * t j) * A x y := by
  have h1 := congrFun (congrFun (sum_act C pos A t hA S hS fun j => bt (x (ca j))) x) y
  rw [Matrix.smul_apply, smul_eq_mul, ← pairU_color C ca pos S x, Matrix.mul_apply] at h1
  rw [zs_add, mul_assoc, ← h1, Finset.mul_sum]
  change ∑ z, pauliOp _ x z * (zs (φ z) * A z y) = _
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∀ j, x (ca j) = z (ca j)
  · rw [hφ x z hz]
    ring
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    rw [pauliOp_off _ _ hj, zero_mul, zero_mul, mul_zero]
    rw [pairU_apply]
    exact Finset.sum_eq_zero fun p _ => by rw [if_neg (hne j p.2), mul_zero]

end Color

/-! ### All controlled checks -/

/-- **All controlled checks as a fixed schedule of unitary gates** on an embedded `a × b` grid, `b ≥ 2`, that contains the data qubits and
one ancilla qubit for each check. -/
theorem Sched.checks {a b : ℕ} (hb : 2 ≤ b) (e : Fin a × Fin b ↪ V) (he : ∀ u v, (gridGraph a b).Adj u v → G.Adj (e u) (e v))
    (C : PauliList D) (ca : Fin C.r → Fin a × Fin b) (td : D → Fin a × Fin b) (hca : Function.Injective ca) (htd : Function.Injective td)
    (hne : ∀ j q, ca j ≠ td q) {w δ : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ) (pos : D ↪ V) (hpos : ∀ q, pos q = e (td q)) :
    ∃ U : Op V, Sched G ((w * (δ - 1) + 1) * (w * (3 * (2 * (2 * b + a) + 1)))) U ∧
      ∀ {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) (t : Fin C.r → ZMod 2), (∀ j, pauliOp (push pos (C.bin j)) * A = zs (t j) • A) →
        ∀ x y, (U * A) x y = zs (∑ j, bt (x (e (ca j))) * t j) * A x y := by
  classical
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring (fun i j : Fin C.r => ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j)))
    (fun i j h h' => h h'.symm) (w * (δ - 1)) Finset.univ (fun i _ => conflict_degree C hw hδ i)
  set M := 3 * (2 * (2 * b + a) + 1) with hM
  have hne' : ∀ j q, e (ca j) ≠ pos q := fun j q h => hne j q (e.injective (h.trans (hpos q)))
  have hS : ∀ κ, ∀ i ∈ Finset.univ.filter (fun j => f j = κ), ∀ j ∈ Finset.univ.filter (fun j => f j = κ), i ≠ j →
      Disjoint (bsupp (C.bin i)) (bsupp (C.bin j)) := by
    intro κ i hi j hj hij
    by_contra hcon
    exact hf2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcon ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  -- the number of a qubit in the support of a check
  let ix : Fin C.r → D → ℕ := fun j q => if h : q ∈ bsupp (C.bin j) then ((bsupp (C.bin j)).equivFin ⟨q, h⟩).1 else 0
  have hix : ∀ j, ∀ q ∈ bsupp (C.bin j), ix j q < w := by
    intro j q hq
    change (if h : q ∈ bsupp (C.bin j) then ((bsupp (C.bin j)).equivFin ⟨q, h⟩).1 else 0) < w
    rw [dif_pos hq]
    exact lt_of_lt_of_le (Fin.is_lt _) (hw j)
  have hix' : ∀ j, ∀ q ∈ bsupp (C.bin j), ∀ q' ∈ bsupp (C.bin j), ix j q = ix j q' → q = q' := by
    intro j q hq q' hq' h
    change (if h : q ∈ bsupp (C.bin j) then ((bsupp (C.bin j)).equivFin ⟨q, h⟩).1 else 0) =
      (if h : q' ∈ bsupp (C.bin j) then ((bsupp (C.bin j)).equivFin ⟨q', h⟩).1 else 0) at h
    rw [dif_pos hq, dif_pos hq'] at h
    exact congrArg Subtype.val ((bsupp (C.bin j)).equivFin.injective (Fin.ext h))
  -- one color class
  have hcolor : ∀ κ, Sched G (w * M) (blk (pairU (pairsOf C (Finset.univ.filter fun j => f j = κ)) (fun p => e (ca p.1)) (fun p => pos p.2)
      (factor C))) := by
    intro κ
    set P := pairsOf C (Finset.univ.filter fun j => f j = κ) with hP
    have hPm : ∀ p ∈ P, f p.1 = κ ∧ p.2 ∈ bsupp (C.bin p.1) := fun p hp =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1).2, (Finset.mem_filter.mp hp).2.2⟩
    have hPt : ∀ p ∈ P, ∀ p' ∈ P, td p.2 = td p'.2 → p = p' := by
      intro p hp p' hp' h
      have h1 : p.2 = p'.2 := htd h
      refine Prod.ext ?_ h1
      by_contra hcon
      have h2 := hS κ p.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPm p hp).1⟩) p'.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPm p' hp').1⟩) hcon
      exact Finset.disjoint_left.mp h2 (hPm p hp).2 (by rw [h1]; exact (hPm p' hp').2)
    have key : ∀ n, Sched G (n * M) (blk (pairU (P.filter fun p => ix p.1 p.2 < n) (e ∘ fun p => ca p.1) (e ∘ fun p => td p.2) (factor C))) := by
      intro n
      induction n with
      | zero =>
        have h1 : (P.filter fun p => ix p.1 p.2 < 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ h => absurd h (Nat.not_lt_zero _)
        rw [h1, blk_empty, Nat.zero_mul]
        exact Sched.one
      | succ n ih =>
        have h1 := Sched.matching (G := G) hb e he (P.filter fun p => ix p.1 p.2 = n) (fun p => ca p.1) (fun p => td p.2) (factor C)
          (fun p hp p' hp' h => by
            have h2 : p.1 = p'.1 := hca h
            have h3 := Finset.mem_filter.mp hp
            have h4 := Finset.mem_filter.mp hp'
            refine Prod.ext h2 (hix' p.1 p.2 (hPm p h3.1).2 p'.2 ?_ ?_)
            · rw [h2]
              exact (hPm p' h4.1).2
            · rw [h3.2, h2, h4.2])
          (fun p hp p' hp' h => hPt p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1 h) (fun p p' => hne _ _)
        have h2 := ih.comp h1
        rw [blk_union _ _ (e ∘ fun p => ca p.1) (e ∘ fun p => td p.2) (factor C) fun p p' h => hne _ _ (e.injective h)] at h2
        · have h3 : (P.filter fun p => ix p.1 p.2 = n) ∪ (P.filter fun p => ix p.1 p.2 < n) = P.filter fun p => ix p.1 p.2 < n + 1 := by
            ext p
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
              · exact ⟨h, by omega⟩
              · exact ⟨h, by omega⟩
            · rintro ⟨h, h'⟩
              by_cases h4 : ix p.1 p.2 = n
              · exact Or.inl ⟨h, h4⟩
              · exact Or.inr ⟨h, by omega⟩
          rw [h3] at h2
          exact h2.mono (le_of_eq (Nat.succ_mul _ _).symm)
        · intro p hp p' hp' h
          have h4 := hPt p (Finset.mem_filter.mp hp).1 p' (Finset.mem_filter.mp hp').1 (e.injective h)
          have h5 := (Finset.mem_filter.mp hp).2
          have h6 := (Finset.mem_filter.mp hp').2
          rw [h4] at h5
          omega
    have h1 := key w
    rw [Finset.filter_true_of_mem fun p hp => hix p.1 p.2 (hPm p hp).2] at h1
    have h2 : (fun p : Fin C.r × D => pos p.2) = e ∘ fun p => td p.2 := funext fun p => hpos p.2
    rw [h2]
    exact h1
  -- all color classes
  have key : ∀ n, ∃ U : Op V, Sched G (n * (w * M)) U ∧
      ∀ {Y : Type} (A : Matrix (V → Fin 2) Y ℂ) (t : Fin C.r → ZMod 2), (∀ j, pauliOp (push pos (C.bin j)) * A = zs (t j) • A) →
        U * A = signs (fun x => ∑ j ∈ Finset.univ.filter (fun j => f j < n), bt (x (e (ca j))) * t j) A := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by rw [Nat.zero_mul]; exact Sched.one, fun A t _ => ?_⟩
      have h1 : (Finset.univ.filter fun j => f j < 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ h => absurd h (Nat.not_lt_zero _)
      rw [Matrix.one_mul, h1]
      ext x y
      simp [signs, zs]
    | succ n ih =>
      obtain ⟨U, hU, hU'⟩ := ih
      refine ⟨_, (hU.comp (hcolor n)).mono (le_of_eq (Nat.succ_mul _ _).symm), fun A t hA => ?_⟩
      rw [Matrix.mul_assoc, hU' A t hA]
      ext x y
      rw [color_act C (fun j => e (ca j)) pos A t hA hne' _ (hS n) (fun x => ∑ j ∈ Finset.univ.filter (fun j => f j < n), bt (x (e (ca j))) * t j)
        (fun x x' h => Finset.sum_congr rfl fun j _ => by rw [h j])]
      unfold signs
      congr 2
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rw [Finset.disjoint_left]
        intro j hj hj'
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hj').2
        omega
  obtain ⟨U, hU, hU'⟩ := key (w * (δ - 1) + 1)
  refine ⟨U, hU, fun A t hA x y => ?_⟩
  rw [hU' A t hA, Finset.filter_true_of_mem fun j _ => Nat.lt_succ_of_le (hf1 j)]
  rfl

end C3.Fixed
