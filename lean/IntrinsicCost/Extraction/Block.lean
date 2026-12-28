import Mathlib
import IntrinsicCost.Circuit.Fanout
import IntrinsicCost.Routing.Placement
import IntrinsicCost.Extraction.Exact

/-!
# Measuring a class of checks with disjoint supports

The block for a class `J` rotates every check of `J` to a product of `Z` operators with
one-qubit Clifford gates, collects its parity on one of its own data qubits with CNOT matchings,
measures that qubit, and runs the matchings and the rotation backwards.  Its Kraus operators are
multiples of `∏_{j ∈ J} (1 + (-1)^{s j} P_j) / 2` (`class_block`).
-/

namespace IntrinsicCost

open IntrinsicCutCost Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V}
  {pos : D ↪ V} {R R₁ R₂ : Type}

/-! ### Protocols described by data operators -/

/-- A protocol that acts on data ⊗ `|0…0⟩` as a multiple of `N r ⊗ |0…0⟩⟨0…0|`. -/
def DProto (G : SimpleGraph V) (pos : D ↪ V) (N : R → Matrix (D → Fin 2) (D → Fin 2) ℂ) (t : ℕ) :
    Prop := Proto G (emb pos) (fun r => emb pos * N r) t

theorem DProto.comp {N₁ : R₁ → Matrix (D → Fin 2) (D → Fin 2) ℂ}
    {N₂ : R₂ → Matrix (D → Fin 2) (D → Fin 2) ℂ} {t₁ t₂ : ℕ} (h₁ : DProto G pos N₁ t₁)
    (h₂ : DProto G pos N₂ t₂) : DProto G pos (fun p : R₁ × R₂ => N₂ p.2 * N₁ p.1) (t₁ + t₂) :=
  Proto.bind h₁ fun r₁ => (h₂.mul_right (N₁ r₁)).map (fun r₂ => (r₁, r₂)) fun r₂ =>
    ⟨1, by rw [one_smul, Matrix.mul_assoc]⟩

theorem DProto.map {N : R₁ → Matrix (D → Fin 2) (D → Fin 2) ℂ}
    {N' : R₂ → Matrix (D → Fin 2) (D → Fin 2) ℂ} {t : ℕ} (h : DProto G pos N t) (f : R₁ → R₂)
    (hN : ∀ r, N r = N' (f r)) : DProto G pos N' t :=
  Proto.map h f fun r => ⟨1, by rw [one_smul, hN]⟩

theorem DProto.time {N : R → Matrix (D → Fin 2) (D → Fin 2) ℂ} {t t' : ℕ} (h : DProto G pos N t)
    (ht : t ≤ t') : DProto G pos N t' := h.mono ht

omit [Fintype V] [DecidableEq D] in
lemma ext_fullCfg {Y : Type*} {A B : Matrix (V → Fin 2) Y ℂ}
    (h : ∀ x a y, A (fullCfg pos x a) y = B (fullCfg pos x a) y) : A = B := by
  ext X y
  have hX : X = fullCfg pos (fun q => X (pos q)) (fun w => X w.1) := by
    funext v
    by_cases hv : ∃ q, pos q = v
    · obtain ⟨q, rfl⟩ := hv
      rw [fullCfg_data]
    · push Not at hv
      exact (fullCfg_anc pos _ (fun w => X w.1) ⟨v, hv⟩).symm
  rw [hX]
  exact h _ _ _

/-- One-qubit Clifford gates on the data. -/
theorem DProto.locals (u : D → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ q, Cl1 (u q)) :
    DProto G pos (fun _ : Unit => locOp u) 1 := by
  classical
  let U : V → Matrix (Fin 2) (Fin 2) ℂ := fun v => if h : ∃ q, pos q = v then u h.choose else 1
  have hUd : ∀ q, U (pos q) = u q := by
    intro q
    have h : ∃ q', pos q' = pos q := ⟨q, rfl⟩
    simp only [U]
    rw [dif_pos h, pos.injective h.choose_spec]
  have hUa : ∀ v, (∀ q, pos q ≠ v) → U v = 1 := by
    intro v hv
    simp only [U]
    rw [dif_neg fun ⟨q, hq⟩ => hv q hq]
  have hU : ∀ v, Cl1 (U v) := by
    intro v
    simp only [U]
    split_ifs
    · exact hu _
    · exact Cl1.one
  refine (Proto.locals (G := G) U hU (emb pos)).congr fun _ => ?_
  refine ext_fullCfg (pos := pos) fun x a y => ?_
  rw [emb_mul_apply]
  unfold emb
  rw [mul_detM_apply]
  unfold locOp
  have hsplit : ∏ v, U v (fullCfg pos x a v) (fullCfg pos y 0 v) =
      (∏ v, if ∃ q, pos q = v then U v (fullCfg pos x a v) (fullCfg pos y 0 v) else 1) *
        ∏ v, if ∃ q, pos q = v then 1 else U v (fullCfg pos x a v) (fullCfg pos y 0 v) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hdata : (∏ v, if ∃ q, pos q = v then U v (fullCfg pos x a v) (fullCfg pos y 0 v) else 1) =
      ∏ q, u q (x q) (y q) := by
    rw [← Finset.prod_filter]
    have him : (Finset.univ.filter fun v => ∃ q, pos q = v) = Finset.univ.map pos := by
      ext v
      simp
    rw [him, Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hUd, fullCfg_data, fullCfg_data]
  rw [hsplit, hdata]
  by_cases ha : a = 0
  · have hone : (∏ v, if ∃ q, pos q = v then (1 : ℂ) else
        U v (fullCfg pos x a v) (fullCfg pos y 0 v)) = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      split_ifs with hv
      · rfl
      · push Not at hv
        have h1 : fullCfg pos x a v = a ⟨v, hv⟩ := fullCfg_anc pos x a ⟨v, hv⟩
        have h2 : fullCfg pos y 0 v = 0 := fullCfg_anc pos y 0 ⟨v, hv⟩
        rw [hUa v hv, h1, h2, ha]
        exact Matrix.one_apply_eq _
    rw [if_pos ha, hone, mul_one]
  · rw [if_neg ha]
    have h1 : ∃ w, a w ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact ha (funext hcon)
    obtain ⟨w, hw⟩ := h1
    have hzero : (∏ v, if ∃ q, pos q = v then (1 : ℂ) else
        U v (fullCfg pos x a v) (fullCfg pos y 0 v)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ w.1) ?_
      rw [if_neg fun ⟨q, hq⟩ => w.2 q hq, hUa w.1 w.2, fullCfg_anc, fullCfg_anc]
      exact Matrix.one_apply_ne hw
    rw [hzero, mul_zero]

/-- `Z` measurements of data qubits. -/
theorem DProto.meas {P : Type} [Fintype P] (s : P → D) (hs : Function.Injective s) :
    DProto G pos (fun r : P → Fin 2 => measOp s r) 1 := by
  classical
  refine (Proto.measZ (G := G) (fun p => pos (s p)) (fun p p' h => hs (pos.injective h))
    (emb pos)).congr fun r => ?_
  refine ext_fullCfg (pos := pos) fun x a y => ?_
  rw [measOp_mul_apply, emb_mul_apply]
  simp only [fullCfg_data]
  by_cases h1 : ∀ p, x (s p) = r p
  · rw [if_pos h1]
    by_cases ha : a = 0
    · rw [if_pos ha]
      unfold emb detM measOp
      by_cases hxy : x = y
      · rw [if_pos ((fullCfg_inj pos).mpr ⟨hxy, ha⟩), if_pos ⟨hxy, h1⟩]
      · rw [if_neg fun h => hxy ((fullCfg_inj pos).mp h).1, if_neg fun h => hxy h.1]
    · rw [if_neg ha]
      unfold emb detM
      rw [if_neg fun h => ha ((fullCfg_inj pos).mp h).2]
  · rw [if_neg h1]
    split_ifs with ha
    · unfold measOp
      rw [if_neg fun h => h1 h.2]
    · rfl

/-- Coherent classical steps on the data. -/
theorem DProto.classical {F : (V → Fin 2) → V → Fin 2} {Fd : (D → Fin 2) → D → Fin 2} {t : ℕ}
    (h : ClStep G (ancZero pos) F t) (hF : ∀ y, F (fullCfg pos y 0) = fullCfg pos (Fd y) 0) :
    DProto G pos (fun _ : Unit => detM Fd) t := by
  refine (h (D → Fin 2) (fun y => fullCfg pos y 0) fun y v hv =>
    fullCfg_anc pos y 0 ⟨v, hv⟩).congr fun _ => ?_
  unfold emb
  rw [detM_mul]
  congr 1
  exact funext hF

/-! ### Rotating a Pauli operator to `Z` -/

/-- A one-qubit Clifford gate with `V† Z V = P(x, z)`. -/
noncomputable def cliff (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x = 1 then (if z = 1 then hada * phSᴴ else hada) else 1

lemma cliff_cl1 (x z : ZMod 2) : Cl1 (cliff x z) := by
  unfold cliff
  split_ifs
  · exact Cl1.hada.mul Cl1.phS_adj
  · exact Cl1.hada
  · exact Cl1.one

lemma cliff_adj_cl1 (x z : ZMod 2) : Cl1 (cliff x z)ᴴ := by
  unfold cliff
  split_ifs
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hada_herm]
    exact Cl1.phS.mul Cl1.hada
  · rw [hada_herm]
    exact Cl1.hada
  · rw [Matrix.conjTranspose_one]
    exact Cl1.one

lemma cliff_conj {x z : ZMod 2} (h : x ≠ 0 ∨ z ≠ 0) :
    (cliff x z)ᴴ * pauli1 0 1 * cliff x z = pauli1 x z := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl
  · simp at h
  · simp [cliff]
  · have h1 := hada_conj 0 1
    simp only [h10, false_and, if_false, one_smul] at h1
    simp only [cliff, if_true, if_neg h10, hada_herm, h1]
  · have h1 := hada_conj 0 1
    have h2 := phS_conj 1 0
    simp only [h10, false_and, and_false, if_false, one_smul, zero_add] at h1 h2
    simp only [cliff, if_true, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hada_herm]
    calc phS * hada * pauli1 0 1 * (hada * phSᴴ) = phS * (hada * pauli1 0 1 * hada) * phSᴴ := by
          simp only [Matrix.mul_assoc]
      _ = pauli1 1 1 := by rw [h1, h2]

lemma locOp_conjTranspose {X : Type} [Fintype X] (u : X → Matrix (Fin 2) (Fin 2) ℂ) :
    (locOp u)ᴴ = locOp fun q => (u q)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold locOp
  rw [star_prod]
  rfl

omit [DecidableEq D] in
lemma pauliOp_eq_locOp (v : BinVec D) :
    pauliOp v = locOp fun q => pauli1 (v (q, 0)) (v (q, 1)) := rfl

/-! ### The block -/

section ClassBlock

variable (C : PauliList D) (J : Finset (Fin C.r))

/-- The `Z`-type vector supported on the support of check `j`. -/
def zvec (j : Fin C.r) : BinVec D := fun p => if p.2 = 1 ∧ p.1 ∈ bsupp (C.bin j) then 1 else 0

lemma zvec_pauli (j : Fin C.r) (r : Fin 2) :
    (1 / 2 : ℂ) • (1 + zs ((r : ℕ) : ZMod 2) • pauliOp (zvec C j)) =
      Matrix.diagonal fun x : D → Fin 2 =>
        if ∑ q ∈ bsupp (C.bin j), x q = r then (1 : ℂ) else 0 := by
  have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
  have hent : ∀ x y : D → Fin 2, pauliOp (zvec C j) x y =
      if x = y then zs (((∑ q ∈ bsupp (C.bin j), x q : Fin 2) : ℕ) : ZMod 2) else 0 := by
    intro x y
    unfold pauliOp
    have hfac : ∀ q, pauli1 (zvec C j (q, 0)) (zvec C j (q, 1)) (x q) (y q) =
        if x q = y q then (if q ∈ bsupp (C.bin j) then zs ((x q : ℕ) : ZMod 2) else 1) else 0 := by
      intro q
      have e0 : zvec C j (q, 0) = 0 := by simp [zvec]
      have e1 : zvec C j (q, 1) = if q ∈ bsupp (C.bin j) then 1 else 0 := by simp [zvec]
      rw [e0, e1]
      generalize x q = a
      generalize y q = b
      split_ifs with hq hab hab
      · subst hab
        rcases fin2_cases a with rfl | rfl <;> simp [pauli1, zs, ZMod.val_zero]
      · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
          simp [pauli1, ZMod.val_zero] at hab ⊢
      · subst hab
        rw [pauli1_zero, Matrix.one_apply_eq]
      · rw [pauli1_zero, Matrix.one_apply_ne hab]
    simp only [hfac]
    by_cases hxy : x = y
    · subst hxy
      simp only [if_true]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
      generalize bsupp (C.bin j) = A
      induction A using Finset.induction_on with
      | empty => simp [zs, h10]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zs_add]
        congr 1
        generalize x a = b
        generalize ∑ q ∈ s, x q = b'
        revert b b'
        decide
    · rw [if_neg hxy]
      have h1 : ∃ q, x q ≠ y q := by
        by_contra hcon
        push Not at hcon
        exact hxy (funext hcon)
      obtain ⟨q, hq⟩ := h1
      exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)
  ext x y
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, hent, Matrix.one_apply,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [if_true]
    generalize ∑ q ∈ bsupp (C.bin j), x q = b
    rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases r with rfl | rfl <;>
      simp [zs] <;> norm_num
  · simp [hxy]

variable {C J}

/-- The syndrome bits produced by the outcomes of the block. -/
def bits (r : ↥J → Fin 2) (j : Fin C.r) : ZMod 2 :=
  if h : j ∈ J then ((r ⟨j, h⟩ : ℕ) : ZMod 2) + C.sign j else 0

omit [Fintype D] in
lemma exists_numbering (A : Finset D) : ∃ f : D → ℕ, (∀ q ∈ A, f q < A.card) ∧
    ∀ q ∈ A, ∀ q' ∈ A, f q = f q' → q = q' := by
  refine ⟨fun q => if h : q ∈ A then (A.equivFin ⟨q, h⟩).1 else 0, fun q hq => ?_,
    fun q hq q' hq' h => ?_⟩
  · simp only [dif_pos hq]
    exact Fin.is_lt _
  · simp only [dif_pos hq, dif_pos hq'] at h
    exact congrArg Subtype.val (A.equivFin.injective (Fin.ext h))

omit [Fintype D] [DecidableEq D] in
/-- A family of CNOT gates whose controls and targets are distinct within each class of a
numbering `f < w` takes at most `w * T` layers. -/
lemma schedule {I : Type} [Fintype I] {c t : I → D} {T : ℕ} (hT : MatchCost G pos T)
    (hct : ∀ x y, c x ≠ t y) (f : I → ℕ) (w : ℕ) (hf : ∀ x, f x < w)
    (h1 : ∀ x y, c x = c y → f x = f y → x = y) (h2 : ∀ x y, t x = t y → f x = f y → x = y) :
    ClStep G (ancZero pos) (addF (fun x => pos (c x)) fun x => pos (t x)) (w * T) := by
  refine batches (fun x y h => hct x y (pos.injective h)) f w T hf ?_ ?_
  · intro z hz s v hv
    change z v + ∑ x ∈ s, (if pos (t x) = v then z (pos (c x)) else 0) = 0
    rw [hz v hv, Finset.sum_eq_zero, add_zero]
    intro x _
    rw [if_neg (hv _)]
  · intro k _
    exact hT {x : I // f x = k} (fun x => c x.1) (fun x => t x.1)
      (fun x y h => Subtype.ext (h1 _ _ h (x.2.trans y.2.symm)))
      (fun x y h => Subtype.ext (h2 _ _ h (x.2.trans y.2.symm))) fun x y => hct _ _

/-- **Collecting parities.**  For checks with disjoint nonempty supports of at most `w` qubits, a
coherent classical step of `w * T` layers adds the bits of each support to a representative. -/
lemma collect {w T : ℕ} (hw : C.WeightLE w) (hT : MatchCost G pos T)
    (hne : ∀ j ∈ J, (bsupp (C.bin j)).Nonempty)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    ∃ (rep : ↥J → D) (Fd : (D → Fin 2) → D → Fin 2), Function.Injective rep ∧
      Function.Involutive Fd ∧ (∀ z (j : ↥J), Fd z (rep j) = ∑ q ∈ bsupp (C.bin j.1), z q) ∧
      DProto G pos (fun _ : Unit => detM Fd) (w * T) := by
  classical
  -- a representative qubit in each support
  let rep : ↥J → D := fun j => (hne j.1 j.2).choose
  have hrep : ∀ j : ↥J, rep j ∈ bsupp (C.bin j.1) := fun j => (hne j.1 j.2).choose_spec
  have huniq : ∀ (i j : ↥J) (q : D), q ∈ bsupp (C.bin i.1) → q ∈ bsupp (C.bin j.1) → i = j := by
    intro i j q hi hj
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h)) hi hj
  have hrep_inj : Function.Injective rep := fun i j h =>
    huniq i j (rep i) (hrep i) (by rw [h]; exact hrep j)
  choose num hnum1 hnum2 using fun j : Fin C.r => exists_numbering (bsupp (C.bin j))
  -- the CNOT gates that collect the parities
  let I := {x : ↥J × D // x.2 ∈ bsupp (C.bin x.1.1) ∧ x.2 ≠ rep x.1}
  let c : I → D := fun x => x.1.2
  let t : I → D := fun x => rep x.1.1
  have hcS : ∀ x : I, c x ∈ bsupp (C.bin x.1.1.1) := fun x => x.2.1
  have hext : ∀ x y : I, x.1.1 = y.1.1 → c x = c y → x = y := fun x y h1 h2 =>
    Subtype.ext (Prod.ext h1 h2)
  have hct : ∀ x y : I, c x ≠ t y := by
    intro x y h
    have h1 : x.1.1 = y.1.1 := huniq _ _ (c x) (hcS x) (by rw [h]; exact hrep _)
    exact x.2.2 (by rw [h1]; exact h)
  let f : I → ℕ := fun x => num x.1.1.1 (c x)
  have hf : ∀ x y : I, x.1.1 = y.1.1 → f x = f y → x = y := by
    intro x y h1 h2
    refine hext x y h1 (hnum2 x.1.1.1 _ (hcS x) _ ?_ ?_)
    · rw [h1]; exact hcS y
    · have h3 : num x.1.1.1 (c x) = num y.1.1.1 (c y) := h2
      rw [h3, h1]
  -- the gates are scheduled in `w` matchings
  have hstep : ClStep G (ancZero pos) (addF (fun x => pos (c x)) fun x => pos (t x)) (w * T) := by
    refine schedule hT hct f w (fun x => (hnum1 _ _ (hcS x)).trans_le (hw x.1.1.1)) ?_ ?_
    · intro x y h
      exact hf x y (huniq _ _ (c x) (hcS x) (by rw [h]; exact hcS y))
    · intro x y h
      exact hf x y (hrep_inj h)
  refine ⟨rep, addF c t, hrep_inj, addF_addF hct, ?_, ?_⟩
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
  · refine DProto.classical hstep fun y => ?_
    rw [eq_fullCfg_zero_iff]
    constructor
    · intro q
      change fullCfg pos y 0 (pos q) + ∑ x, (if pos (t x) = pos q then
        fullCfg pos y 0 (pos (c x)) else 0) = y q + ∑ x, if t x = q then y (c x) else 0
      simp only [fullCfg_data, pos.apply_eq_iff_eq]
    · intro v hv
      rw [addF_other _ fun x => hv _]
      exact fullCfg_anc pos y 0 ⟨v, hv⟩

/-- **Rotating to `Z`.**  For checks with disjoint supports, one layer of one-qubit Clifford gates
turns the `Z` strings on all supports into the checks. -/
lemma rotate (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    ∃ u : D → Matrix (Fin 2) (Fin 2) ℂ, (∀ q, Cl1 (u q)) ∧ (∀ q, Cl1 (u q)ᴴ) ∧
      (locOp u)ᴴ * locOp u = 1 ∧
      ∀ j ∈ J, (locOp u)ᴴ * pauliOp (zvec C j) * locOp u = pauliOp (C.bin j) := by
  classical
  have huniq : ∀ (i j : ↥J) (q : D), q ∈ bsupp (C.bin i.1) → q ∈ bsupp (C.bin j.1) → i = j := by
    intro i j q hi hj
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h)) hi hj
  let u : D → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
    if h : ∃ j : ↥J, q ∈ bsupp (C.bin j.1) then
      cliff (C.bin h.choose.1 (q, 0)) (C.bin h.choose.1 (q, 1)) else 1
  have hu : ∀ q, Cl1 (u q) := by
    intro q
    simp only [u]
    split_ifs
    · exact cliff_cl1 _ _
    · exact Cl1.one
  have hu' : ∀ q, Cl1 (u q)ᴴ := by
    intro q
    simp only [u]
    split_ifs
    · exact cliff_adj_cl1 _ _
    · rw [Matrix.conjTranspose_one]
      exact Cl1.one
  have huj : ∀ (j : ↥J) q, q ∈ bsupp (C.bin j.1) →
      u q = cliff (C.bin j.1 (q, 0)) (C.bin j.1 (q, 1)) := by
    intro j q hq
    have h : ∃ j : ↥J, q ∈ bsupp (C.bin j.1) := ⟨j, hq⟩
    simp only [u]
    rw [dif_pos h, huniq h.choose j q h.choose_spec hq]
  refine ⟨u, hu, hu', ?_, ?_⟩
  · rw [locOp_conjTranspose, locOp_mul]
    simp only [(hu _).1]
    ext x y
    change ∏ v, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x v) (y v) = _
    simp only [Matrix.one_apply]
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  · intro j hj
    rw [locOp_conjTranspose, pauliOp_eq_locOp, pauliOp_eq_locOp, locOp_mul, locOp_mul]
    congr 1
    funext q
    by_cases hq : q ∈ bsupp (C.bin j)
    · have e0 : zvec C j (q, 0) = 0 := by simp [zvec]
      have e1 : zvec C j (q, 1) = 1 := by simp [zvec, hq]
      rw [e0, e1, huj ⟨j, hj⟩ q hq]
      exact cliff_conj (Finset.mem_filter.mp hq).2
    · have e0 : zvec C j (q, 0) = 0 := by simp [zvec]
      have e1 : zvec C j (q, 1) = 0 := by simp [zvec, hq]
      have h1 : ¬ (C.bin j (q, 0) ≠ 0 ∨ C.bin j (q, 1) ≠ 0) := fun h =>
        hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at h1
      rw [e0, e1, h1.1, h1.2, pauli1_zero, Matrix.mul_one, (hu q).1]

lemma prod_diag (n : ℕ) (f : Fin n → (D → Fin 2) → ℂ) :
    (List.ofFn fun j => Matrix.diagonalRingHom (D → Fin 2) ℂ (f j)).prod =
      Matrix.diagonalRingHom (D → Fin 2) ℂ (∏ j, f j) := by
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl

/-- **The diagonal part.**  Collecting the parities, measuring the representatives and undoing the
collection projects onto the prescribed parities of all supports. -/
lemma parity_part {rep : ↥J → D} {Fd : (D → Fin 2) → D → Fin 2} (hinv : Function.Involutive Fd)
    (hFd : ∀ z (j : ↥J), Fd z (rep j) = ∑ q ∈ bsupp (C.bin j.1), z q) (r : ↥J → Fin 2) :
    detM Fd * (measOp rep r * detM Fd) = (List.ofFn fun j : Fin C.r => if h : j ∈ J then
      (1 / 2 : ℂ) • (1 + zs ((r ⟨j, h⟩ : ℕ) : ZMod 2) • pauliOp (zvec C j)) else 1).prod := by
  classical
  have h1 : (fun j : Fin C.r => if h : j ∈ J then
      (1 / 2 : ℂ) • (1 + zs ((r ⟨j, h⟩ : ℕ) : ZMod 2) • pauliOp (zvec C j)) else 1) =
      fun j : Fin C.r => Matrix.diagonalRingHom (D → Fin 2) ℂ fun x =>
        if h : j ∈ J then (if ∑ q ∈ bsupp (C.bin j), x q = r ⟨j, h⟩ then (1 : ℂ) else 0)
          else 1 := by
    funext j
    rw [Matrix.diagonalRingHom_apply]
    split_ifs with h
    · rw [zvec_pauli]
    · exact Matrix.diagonal_one.symm
  rw [h1, prod_diag, Matrix.diagonalRingHom_apply]
  ext x y
  rw [detM_mul_apply hinv, measOp_mul_apply, Matrix.diagonal_apply]
  simp only [hFd, Finset.prod_apply]
  have h3 : (detM Fd : Matrix (D → Fin 2) (D → Fin 2) ℂ) (Fd x) y = if x = y then 1 else 0 := by
    unfold detM
    by_cases hxy : x = y
    · rw [if_pos (by rw [hxy]), if_pos hxy]
    · rw [if_neg fun h => hxy (hinv.injective h), if_neg hxy]
  rw [h3]
  by_cases h4 : ∀ j : ↥J, ∑ q ∈ bsupp (C.bin j.1), x q = r j
  · rw [if_pos h4]
    refine if_congr Iff.rfl ?_ rfl
    symm
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with h5 h6
    · rfl
    · exact absurd (h4 ⟨j, h5⟩) h6
    · rfl
  · rw [if_neg h4]
    push Not at h4
    obtain ⟨j, hj⟩ := h4
    split_ifs
    · symm
      refine Finset.prod_eq_zero (Finset.mem_univ j.1) ?_
      rw [dif_pos j.2, if_neg hj]
    · rfl

/-- Conjugation by a unitary, as a monoid homomorphism. -/
def conjHom {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) (h : Wᴴ * W = 1) :
    Matrix n n ℂ →* Matrix n n ℂ where
  toFun X := Wᴴ * X * W
  map_one' := by rw [Matrix.mul_one, h]
  map_mul' X Y := by
    have h' : W * Wᴴ = 1 := mul_eq_one_comm.mp h
    calc Wᴴ * (X * Y) * W = Wᴴ * X * 1 * Y * W := by
          rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h']; simp only [Matrix.mul_assoc]

/-- **The block for a class of checks with disjoint nonempty supports.** -/
theorem class_block {w T : ℕ} (hw : C.WeightLE w) (hT : MatchCost G pos T)
    (hne : ∀ j ∈ J, (bsupp (C.bin j)).Nonempty)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (bsupp (C.bin i)) (bsupp (C.bin j))) :
    DProto G pos (fun s : Fin C.r → ZMod 2 => facOn C J s) (2 * (w * T) + 3) := by
  classical
  obtain ⟨rep, Fd, hrep, hinv, hFd, hcollect⟩ := collect hw hT hne hdisj
  obtain ⟨u, hu, hu', hUU, hrot⟩ := rotate hdisj
  have hblock := (((DProto.locals (G := G) (pos := pos) u hu).comp hcollect).comp
    (DProto.meas (G := G) (pos := pos) rep hrep)).comp
      (hcollect.comp (DProto.locals (G := G) (pos := pos) (fun q => (u q)ᴴ) hu'))
  refine (hblock.time (by omega)).map (fun p => bits p.1.2) ?_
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
    change (locOp u)ᴴ * ((1 / 2 : ℂ) • (1 + zs ((r ⟨j, hj⟩ : ℕ) : ZMod 2) •
      pauliOp (zvec C j))) * locOp u = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU,
      Matrix.mul_smul, Matrix.smul_mul, hrot j hj]
    unfold fac bits
    rw [dif_pos hj]
    unfold PauliList.check
    congr 2
    rw [smul_smul, zs_add]
    congr 1
    change _ = zs _ * zs (C.sign j) * zs (C.sign j)
    rw [mul_assoc, zs_mul_self, mul_one]
  · rw [dif_neg hj, if_neg hj, map_one]

end ClassBlock

end IntrinsicCost
