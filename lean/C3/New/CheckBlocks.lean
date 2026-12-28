import C3.New.GridMatchings

/-!
# Checks without check qubits

The circuit of Appendix E that measures each check on one of its own data qubits.  For checks with disjoint supports it applies single-qubit
Clifford gates `V`, collects the parity of each check on a chosen data qubit by at most `w - 1` layers of CNOT gates, measures this qubit, and applies
the inverse circuits.  A greedy coloring partitions all checks into at most `w (δ - 1) + 1` such classes.

* `collect`: the parities, in `w - 1` matchings.
* `class_block`: one class, `2 (w - 1) M + 5` layers if a matching takes `M` layers.
* `all_checks`: the ideal stabilizer measurement, `(w (δ - 1) + 1) (2 (w - 1) M + 5)` layers.
* `exact_run`: the exact adaptive circuit, which follows a fixed schedule with places for Pauli corrections.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic Upstream.Corollary39
open C3.Fixed (Start)

section Class

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V} {C : PauliList D}
  {J : Finset (Fin C.r)}

/-- **Collecting parities.**  For checks with disjoint nonempty supports of at most `w` qubits, `w - 1` matchings of CNOT gates add the bits of each
support to a representative qubit in it. -/
lemma collect {w M : ℕ} (hw : C.WeightLE w) (hM : Matchings G pos M) (hne : ∀ j ∈ J, (bsupp (C.bin j)).Nonempty)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    ∃ (rep : ↥J → D) (Fd : (D → Fin 2) → D → Fin 2), Function.Injective rep ∧ (∀ j : ↥J, rep j ∈ bsupp (C.bin j.1)) ∧
      Function.Involutive Fd ∧ (∀ z (j : ↥J), Fd z (rep j) = ∑ q ∈ bsupp (C.bin j.1), z q) ∧
      Block G pos (fun _ : Unit => detM Fd) ((w - 1) * M) := by
  classical
  let rep : ↥J → D := fun j => (hne j.1 j.2).choose
  have hrep : ∀ j : ↥J, rep j ∈ bsupp (C.bin j.1) := fun j => (hne j.1 j.2).choose_spec
  have huniq : ∀ (i j : ↥J) (q : D), q ∈ bsupp (C.bin i.1) → q ∈ bsupp (C.bin j.1) → i = j := by
    intro i j q hi hj
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h)) hi hj
  have hrep_inj : Function.Injective rep := fun i j h => huniq i j (rep i) (hrep i) (by rw [h]; exact hrep j)
  -- the other qubits of each support, numbered below `w - 1`
  choose num hnum1 hnum2 using fun j : ↥J => exists_numbering ((bsupp (C.bin j.1)).erase (rep j))
  let I := {x : ↥J × D // x.2 ∈ bsupp (C.bin x.1.1) ∧ x.2 ≠ rep x.1}
  let c : I → D := fun x => x.1.2
  let t : I → D := fun x => rep x.1.1
  have hcS : ∀ x : I, c x ∈ bsupp (C.bin x.1.1.1) := fun x => x.2.1
  have hcE : ∀ x : I, c x ∈ (bsupp (C.bin x.1.1.1)).erase (rep x.1.1) := fun x => Finset.mem_erase.mpr ⟨x.2.2, x.2.1⟩
  have hext : ∀ x y : I, x.1.1 = y.1.1 → c x = c y → x = y := fun x y h1 h2 => Subtype.ext (Prod.ext h1 h2)
  have hct : ∀ x y : I, c x ≠ t y := by
    intro x y h
    have h1 : x.1.1 = y.1.1 := huniq _ _ (c x) (hcS x) (by rw [h]; exact hrep _)
    exact x.2.2 (by rw [h1]; exact h)
  let f : I → ℕ := fun x => num x.1.1 (c x)
  have hf : ∀ x y : I, x.1.1 = y.1.1 → f x = f y → x = y := by
    intro x y h1 h2
    refine hext x y h1 (hnum2 x.1.1 _ (hcE x) _ ?_ ?_)
    · rw [h1]; exact hcE y
    · have h3 : num x.1.1 (c x) = num y.1.1 (c y) := h2
      rw [h3, h1]
  have hfw : ∀ x : I, f x < w - 1 := by
    intro x
    refine (hnum1 _ _ (hcE x)).trans_le ?_
    rw [Finset.card_erase_of_mem (hrep _)]
    exact Nat.sub_le_sub_right (hw _) 1
  refine ⟨rep, addF c t, hrep_inj, hrep, addF_addF hct, ?_, ?_⟩
  · intro z j
    change z (rep j) + ∑ x : I, (if t x = rep j then z (c x) else 0) = _
    rw [← Finset.add_sum_erase _ _ (hrep j)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => c x) ?_ ?_ ?_ ?_
    · intro x hx
      have h1 : x.1.1 = j := hrep_inj (Finset.mem_filter.mp hx).2
      rw [Finset.mem_erase, ← h1]
      exact ⟨x.2.2, x.2.1⟩
    · intro x hx y hy h
      have h1 : x.1.1 = j := hrep_inj (Finset.mem_filter.mp hx).2
      have h2 : y.1.1 = j := hrep_inj (Finset.mem_filter.mp hy).2
      exact hext x y (h1.trans h2.symm) h
    · intro q hq
      rw [Finset.mem_erase] at hq
      exact ⟨⟨(j, q), hq.2, hq.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro x _
      rfl
  · refine Block.batches hct f (w - 1) M hfw fun k _ => hM _ _ _ ?_ ?_ fun _ _ => hct _ _
    · intro x y h
      exact Subtype.ext (hf _ _ (huniq _ _ (c x.1) (hcS x.1) (by
        have h' : c x.1 = c y.1 := h
        rw [h']
        exact hcS y.1)) (x.2.trans y.2.symm))
    · intro x y h
      exact Subtype.ext (hf _ _ (hrep_inj h) (x.2.trans y.2.symm))

/-- **The checks of one class** with disjoint nonempty supports: the Kraus operators are the products of their projectors.  At most `2 (w - 1)`
matchings of CNOT gates and five further layers suffice. -/
theorem class_block {w M : ℕ} (hw : C.WeightLE w) (hM : Matchings G pos M) (hne : ∀ j ∈ J, (bsupp (C.bin j)).Nonempty)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    Block G pos (fun s : Fin C.r → ZMod 2 => facOn C J s) (2 * (w - 1) * M + 5) := by
  classical
  obtain ⟨rep, Fd, hrep, -, hinv, hFd, hcollect⟩ := collect hw hM hne hdisj
  obtain ⟨u, hu, hu', hUU, hrot⟩ := rotate hdisj
  have hblock := (((Block.locals (G := G) (pos := pos) u hu).comp hcollect).comp (Block.meas (G := G) (pos := pos) rep hrep)).comp
    (hcollect.comp (Block.locals (G := G) (pos := pos) (fun q => (u q)ᴴ) hu'))
  have ht : 1 + (w - 1) * M + 1 + ((w - 1) * M + 1) ≤ 2 * (w - 1) * M + 5 := by
    rw [Nat.mul_assoc]
    omega
  refine (hblock.mono ht).map (fun p => IntrinsicCost.bits p.1.2) ?_
  rintro ⟨⟨⟨⟨⟩, ⟨⟩⟩, r⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have h1 : locOp (fun q => (u q)ᴴ) * detM Fd * (measOp rep r * (detM Fd * locOp u)) =
      conjHom (locOp u) hUU (detM Fd * (measOp rep r * detM Fd)) := by
    change _ = (locOp u)ᴴ * (detM Fd * (measOp rep r * detM Fd)) * locOp u
    rw [locOp_conjTranspose]
    simp only [Matrix.mul_assoc]
  refine h1.trans ?_
  rw [parity_part hinv hFd, map_list_prod, List.map_ofFn]
  unfold facOn
  congr 2
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j ∈ J
  · rw [dif_pos hj, if_pos hj]
    change (locOp u)ᴴ * ((1 / 2 : ℂ) • (1 + zs ((r ⟨j, hj⟩ : ℕ) : ZMod 2) • pauliOp (zvec C j))) * locOp u = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul, Matrix.smul_mul, hrot j hj]
    unfold fac IntrinsicCost.bits
    rw [dif_pos hj]
    unfold PauliList.check
    congr 2
    rw [smul_smul, zs_add]
    congr 1
    change _ = zs _ * zs (C.sign j) * zs (C.sign j)
    rw [mul_assoc, zs_mul_self, mul_one]
  · rw [dif_neg hj, if_neg hj, map_one]

variable (C)

/-- **All checks.**  The classes of a greedy coloring with at most `w (δ - 1) + 1` colors are measured one after the other. -/
theorem all_checks (hC : C.Commuting) (hne : ∀ j, (bsupp (C.bin j)).Nonempty) {w δ M : ℕ} (hw : C.WeightLE w) (hδ : C.IncidenceLE δ)
    (hM : Matchings G pos M) :
    Block G pos (fun s : Fin C.r → ZMod 2 => C.proj s) ((w * (δ - 1) + 1) * (2 * (w - 1) * M + 5)) := by
  classical
  obtain ⟨f, hf1, hf2⟩ := greedy_coloring (fun i j : Fin C.r => ¬ Disjoint (bsupp (C.bin i)) (bsupp (C.bin j)))
    (fun i j h h' => h h'.symm) (w * (δ - 1)) Finset.univ (fun i _ => conflict_degree C hw hδ i)
  have key : ∀ k : ℕ, Block G pos (fun s : Fin C.r → ZMod 2 => facOn C (Finset.univ.filter fun j => f j < k) s) (k * (2 * (w - 1) * M + 5)) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul]
      refine Block.one 0 ?_
      have h1 : (Finset.univ.filter fun j => f j < 0) = ∅ := by simp
      rw [h1, facOn_empty]
    | succ k ih =>
      have hblock := class_block (G := G) (pos := pos) (C := C) (J := Finset.univ.filter fun j => f j = k) hw hM (fun j _ => hne j) (by
        intro i hi j hj hij
        by_contra hcon
        exact hf2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij hcon ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      have hd : Disjoint (Finset.univ.filter fun j => f j = k) (Finset.univ.filter fun j => f j < k) := by
        rw [Finset.disjoint_left]
        intro j hj hj'
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 := (Finset.mem_filter.mp hj').2
        omega
      have hu : (Finset.univ.filter fun j => f j = k) ∪ (Finset.univ.filter fun j => f j < k) = Finset.univ.filter fun j => f j < k + 1 := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [Nat.succ_mul]
      refine (ih.comp hblock).map (fun p j => if j ∈ Finset.univ.filter (fun j => f j = k) then p.2 j else p.1 j) ?_
      intro p
      rw [facOn_mul C hC hd, hu]
  refine (key (w * (δ - 1) + 1)).map id fun s => ?_
  have h1 : (Finset.univ.filter fun j => f j < w * (δ - 1) + 1) = Finset.univ := Finset.filter_true_of_mem fun j _ => Nat.lt_succ_of_le (hf1 j)
  rw [h1, facOn_univ]
  rfl

/-- The initial state `|0⟩` of all ancilla qubits. -/
lemma zeroS_J {R : Type} (T : GTree V (HwLocal G) R) (k : (w : Anc pos) → Fin (((C3.Fixed.zeroS pos).run T).ancK w)) :
    c39_J ((C3.Fixed.zeroS pos).run T) k = tens pos (zeroVec pos) := by
  classical
  ext v y
  rw [c39_J_apply]
  unfold tens
  refine if_congr Iff.rfl ?_ rfl
  change ∏ w : Anc pos, QOp.ket0 (v w.1) = zeroVec pos fun w => v w.1
  unfold zeroVec
  by_cases h : (fun w : Anc pos => v w.1) = 0
  · rw [if_pos h]
    refine Finset.prod_eq_one fun w _ => ?_
    have h1 : v w.1 = 0 := congrFun h w
    rw [h1]
    rfl
  · rw [if_neg h]
    obtain ⟨w, hw⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ w) ?_
    have h1 : v w.1 = 1 := (fin2_cases (v w.1)).resolve_left hw
    rw [h1]
    rfl

/-- The final projection of the ancilla qubits. -/
lemma cut_tens (φ : AncVec pos) (M : Matrix (D → Fin 2) (D → Fin 2) ℂ) (b : Anc pos → Fin 2) : c39_P pos b * (tens pos φ * M) = φ b • M := by
  classical
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg pos x b)]
  · unfold c39_P
    rw [if_pos rfl, one_mul, tens_mul_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (fun w : Anc pos => fullCfg pos x b w.1) = b := funext fun w => fullCfg_anc pos x b w
    have h2 : (fun q => fullCfg pos x b (pos q)) = x := funext fun q => fullCfg_data pos x b q
    rw [h1, h2]
  · intro v _ hv
    unfold c39_P
    rw [if_neg hv, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The exact circuit.**  All ancilla qubits start in `|0⟩`.  The circuit follows a schedule of at most `t` layers of CNOT gates, single-qubit
Clifford gates, single-qubit Pauli measurements and resets to `|0⟩`, in which only the Pauli gates at prescribed places depend on outcomes. -/
theorem exact_run (hC : C.Commuting) {t : ℕ} (h : Block G pos (fun s : Fin C.r → ZMod 2 => C.proj s) t) :
    ∃ (sh : List (Slot G)) (T : GTree V (HwLocal G) (Fin C.r → ZMod 2)), sh.length ≤ t ∧ (∀ L, Slot.gate L ∈ sh → ∀ i, Simple (L.prim i)) ∧
      Follows sh T ∧ ((C3.Fixed.zeroS pos).run T).IsExact C := by
  obtain ⟨sh, h1, h2, h3⟩ := h
  obtain ⟨T, h4, h5⟩ := h3 (zeroVec pos)
  refine ⟨sh, _, h1, h2, h4.relabel Prod.fst, C3.exact_of_prop C hC _ ?_⟩
  rintro ⟨k, β, b⟩
  obtain ⟨β₁, β₂, e1, -, e3⟩ := tbind_traj (fun r : (Fin C.r → ZMod 2) × AncVec pos => GTree.stop r.1) T β
  obtain ⟨z, hz⟩ := h5 β₁
  have e4 : (tbind T fun r => GTree.stop r.1).report β = (T.report β₁).1 := e3
  have e5 : (tbind T fun r => GTree.stop r.1).op β = T.op β₁ := e1.trans (Matrix.one_mul _)
  refine ⟨z * (T.report β₁).2 b, ?_⟩
  rw [c39_K_eq, zeroS_J]
  change c39_P pos b * (tbind T fun r => GTree.stop r.1).op β * tens pos (zeroVec pos) = _ • C.proj ((tbind T fun r => GTree.stop r.1).report β)
  rw [e4, e5, Matrix.mul_assoc, hz, Matrix.mul_smul, cut_tens, smul_smul]

end Class

end C3.Slots
