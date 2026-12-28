import C3.New.GridDepth

/-!
# A Pauli frame without feedforward: the example with 64 records

Three Bell pairs on nearest neighbors lie between two data qubits at the ends of a line of eight sites.  Two simultaneous Bell measurements join
them, CZ gates couple the outer halves to the data qubits, and these halves are measured in the `X` basis.  The four layers are fixed, so no
operation depends on an outcome.  With the outcomes `(q, p)` and `(h, r)` of the two Bell measurements and `u`, `v` of the two `X` measurements, let
`s = u + v + q + h` and `a = p + r`.

* `record_channel`: the branch of each of the `64` records applies `Z_B^a Π_s`, with factor `1 / 32` in the output state, where `Π_s` projects onto
  the outcome `s` of the check `Z_A Z_B`.
* `record_count`: every pair `(a, s)` occurs for `16` records.
* `records_framed`: with the frame `Z_B^a` the circuit is exact.
* `raw_adjoint`, `framed_adjoint`: without the frame the adjoint of the channel maps `X_A X_B` to zero, as the argument with light cones requires for
  a product of two distant observables that do not commute with the check separately.  With the frame it preserves `X_A X_B`, like the ideal
  measurement.  On `|++⟩` the two expectation values are `0` and `1`.
-/

set_option linter.unusedSectionVars false

namespace C3.Records

open IntrinsicCutCost Matrix IntrinsicCost Upstream.Corollary39
open C3.Slots (projX projX_tp one_tp gate_tp siteOp tens zeroVec zeroS_J framed_of_prop)
open C3.Fixed (Record tree zeroS)

/-! ### The circuit -/

/-- The line of eight sites: the data qubit `A`, six ancilla qubits, and the data qubit `B`. -/
abbrev line : SimpleGraph (Fin 8) := SimpleGraph.pathGraph 8

/-- The two data qubits at the ends of the line. -/
def ends : Fin 2 ↪ Fin 8 := ⟨![0, 7], by decide⟩

section Gates

variable {V : Type} [DecidableEq V]

/-- The CZ gate. -/
noncomputable def czK (c t : V) : Matrix (↥({c, t} : Finset V) → Fin 2) (↥({c, t} : Finset V) → Fin 2) ℂ :=
  QOp.czOn ⟨c, Finset.mem_insert_self _ _⟩ ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

lemma czK_tp (c t : V) : (czK c t)ᴴ * czK c t = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single x]
  · rw [Matrix.conjTranspose_apply]
    unfold czK QOp.czOn
    rw [if_pos rfl]
    by_cases h : x = y
    · subst h
      rw [if_pos rfl, if_pos rfl]
      split_ifs <;> simp
    · rw [if_neg h, if_neg h, mul_zero]
  · intro z _ hz
    rw [Matrix.conjTranspose_apply]
    unfold czK QOp.czOn
    rw [if_neg hz, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The operator of a CNOT gate. -/
noncomputable def cxK (c t : V) : Matrix (↥({c, t} : Finset V) → Fin 2) (↥({c, t} : Finset V) → Fin 2) ℂ := (cxOp c t).kraus (0 : Fin 1) (0 : Fin 1)

lemma cxK_tp (c t : V) : (cxK c t)ᴴ * cxK c t = 1 := by
  have h := (cxOp c t).tp
  exact (Fin.sum_univ_one (fun _ : Fin 1 => (cxK c t)ᴴ * cxK c t)).symm.trans ((Fin.sum_univ_one (fun _ : Fin 1 => ∑ _a : Fin 1, (cxK c t)ᴴ * cxK c t)).symm.trans h)

/-- A CZ gate (`z = true`) or a CNOT gate with control `c` and target `t`. -/
noncomputable def twoOp (z : Bool) (c t : V) : QOp V where
  sites := {c, t}
  nOut := 1
  nKr := 1
  kraus := fun _ _ => bif z then czK c t else cxK c t
  tp := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    cases z
    · exact cxK_tp c t
    · exact czK_tp c t

/-- A Hadamard gate. -/
noncomputable def hOp (v : V) : QOp V := siteOp v (fun (_ _ : Fin 1) => hada) (gate_tp Cl1.hada.1)

/-- The measurement of `X` (`x = true`) or of `Z`. -/
noncomputable def mOp (x : Bool) (v : V) : QOp V :=
  siteOp v (fun (o : Fin 2) (_ : Fin 1) => bif x then projX o else projZ o) (one_tp (by cases x <;> [exact projZ_tp; exact projX_tp]))

variable [Fintype V] {Y : Type*}

/-- The operator of a Hadamard gate on all sites. -/
noncomputable def hM (v : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ := embedOp {v} (lift1 v hada)

/-- The operator of a CNOT gate on all sites. -/
noncomputable def cxM (c t : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ := embedOp {c, t} (cxK c t)

/-- The operator of a CZ gate on all sites. -/
noncomputable def czM (c t : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ := embedOp {c, t} (czK c t)

/-- The operator of the outcome `o` of a measurement on all sites. -/
noncomputable def mM (z : Bool) (v : V) (o : Fin 2) : Matrix (V → Fin 2) (V → Fin 2) ℂ := embedOp {v} (lift1 v (bif z then projX o else projZ o))

lemma act_h (v : V) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (hM v * A) x y = ∑ b, hada (x v) b * A (Function.update x v b) y := act_site v hada A x y

lemma act_mx (v : V) (o : Fin 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (mM true v o * A) x y = ∑ b, projX o (x v) b * A (Function.update x v b) y := act_site v (projX o) A x y

lemma act_mz (v : V) (o : Fin 2) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) :
    (mM false v o * A) x y = ∑ b, projZ o (x v) b * A (Function.update x v b) y := act_site v (projZ o) A x y

lemma act_cx' {c t : V} (h : c ≠ t) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) : (cxM c t * A) x y = A (Function.update x t (x t + x c)) y := by
  have h1 : cxK c t = QOp.cnotOn ⟨c, Finset.mem_insert_self _ _⟩ ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ := if_neg h
  unfold cxM
  rw [h1]
  exact act_cx h A x y

lemma act_cz (c t : V) (A : Matrix (V → Fin 2) Y ℂ) (x : V → Fin 2) (y : Y) : (czM c t * A) x y = sg (x c) (x t) * A x y := by
  unfold czM
  rw [embedOp_mul_apply, Finset.sum_eq_single (restrictCfg {c, t} x)]
  · unfold czK QOp.czOn sg
    rw [if_pos rfl]
    congr 2
    funext w
    by_cases hw : w ∈ ({c, t} : Finset V)
    · simp [overlay, hw, restrictCfg]
    · rw [overlay_of_notMem x _ hw]
  · intro u _ hu
    unfold czK QOp.czOn
    rw [if_neg (Ne.symm hu), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Gates

/-- Hadamard gates on the first halves of the Bell pairs. -/
noncomputable def lay₁ : GLayer (Fin 8) (HwLocal line) where
  m := 3
  prim := fun i => hOp (![1, 3, 5] i)
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := by
    intro i j h
    change Disjoint ({_} : Finset (Fin 8)) {_}
    revert i j
    decide

/-- CNOT gates that complete the three Bell pairs. -/
noncomputable def lay₂ : GLayer (Fin 8) (HwLocal line) where
  m := 3
  prim := fun i => twoOp false (![1, 3, 5] i) (![2, 4, 6] i)
  prim_ok := fun i => Or.inr ⟨_, _, SimpleGraph.pathGraph_adj.mpr (by revert i; decide), rfl⟩
  disj := by
    intro i j h
    change Disjoint ({_, _} : Finset (Fin 8)) {_, _}
    revert i j
    decide

/-- The CNOT gates of the two Bell measurements, and the CZ gates between the outer halves and the data qubits. -/
noncomputable def lay₃ : GLayer (Fin 8) (HwLocal line) where
  m := 4
  prim := fun i => twoOp (![true, false, false, true] i) (![0, 2, 4, 6] i) (![1, 3, 5, 7] i)
  prim_ok := fun i => Or.inr ⟨_, _, SimpleGraph.pathGraph_adj.mpr (by revert i; decide), rfl⟩
  disj := by
    intro i j h
    change Disjoint ({_, _} : Finset (Fin 8)) {_, _}
    revert i j
    decide

/-- The measurements: `X` on both outer halves, and `X` on the first and `Z` on the second qubit of each Bell measurement. -/
noncomputable def lay₄ : GLayer (Fin 8) (HwLocal line) where
  m := 6
  prim := fun i => mOp (![true, true, false, true, false, true] i) (![1, 2, 3, 4, 5, 6] i)
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := by
    intro i j h
    change Disjoint ({_} : Finset (Fin 8)) {_}
    revert i j
    decide

/-! ### The operator of a branch -/

/-- `1` if the bit vanishes, and `0` otherwise. -/
noncomputable def dl (c : Fin 2) : ℂ := if c = 0 then 1 else 0

lemma sum_dl (c : Fin 2) (F : Fin 2 → ℂ) : ∑ b, dl (b + c) * F b = F c := by
  rcases fin2_cases c with rfl | rfl <;> simp [Fin.sum_univ_two, dl]

lemma sum_projZ (o a : Fin 2) (F : Fin 2 → ℂ) : ∑ b, projZ o a b * F b = dl (a + o) * F a := by
  rcases fin2_cases o with rfl | rfl <;> rcases fin2_cases a with rfl | rfl <;> simp [dl, projZ]

lemma sum_hada (a : Fin 2) (F : Fin 2 → ℂ) : ∑ b, hada a b * (dl b * F b) = rh * F 0 := by
  rcases fin2_cases a with rfl | rfl <;> simp [dl, C3.Slots.hada_apply, sg]

section Layers

variable {Y : Type*} (A : Matrix (Fin 8 → Fin 2) Y ℂ) (x : Fin 8 → Fin 2) (y : Y)

lemma prod₃ {M : Type*} [Monoid M] (f : Fin 3 → M) : (List.ofFn f).prod = f 0 * (f 1 * f 2) := by simp [List.ofFn_succ]

lemma prod₄ {M : Type*} [Monoid M] (f : Fin 4 → M) : (List.ofFn f).prod = f 0 * (f 1 * (f 2 * f 3)) := by simp [List.ofFn_succ]

lemma prod₆ {M : Type*} [Monoid M] (f : Fin 6 → M) : (List.ofFn f).prod = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * f 5)))) := by simp [List.ofFn_succ]

lemma op₁ (o : lay₁.Out) (a : lay₁.KIdx) : (lay₁.op o a * A) x y =
    ∑ b₁, hada (x 1) b₁ * ∑ b₃, hada (x 3) b₃ * ∑ b₅, hada (x 5) b₅ * A (Function.update (Function.update (Function.update x 1 b₁) 3 b₃) 5 b₅) y := by
  have h : lay₁.op o a = hM 1 * (hM 3 * hM 5) := prod₃ _
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, act_h]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [act_h]
  refine congrArg _ (Finset.sum_congr rfl fun b₃ _ => ?_)
  rw [act_h]
  rfl

lemma op₂ (o : lay₂.Out) (a : lay₂.KIdx) : (lay₂.op o a * A) x y =
    A (Function.update (Function.update (Function.update x 2 (x 2 + x 1)) 4 (x 4 + x 3)) 6 (x 6 + x 5)) y := by
  have h : lay₂.op o a = cxM 1 2 * (cxM 3 4 * cxM 5 6) := prod₃ _
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, act_cx' (by decide), act_cx' (by decide), act_cx' (by decide)]
  rfl

lemma op₃ (o : lay₃.Out) (a : lay₃.KIdx) : (lay₃.op o a * A) x y =
    sg (x 0) (x 1) * (sg (x 6) (x 7) * A (Function.update (Function.update x 3 (x 3 + x 2)) 5 (x 5 + x 4)) y) := by
  have h : lay₃.op o a = czM 0 1 * (cxM 2 3 * (cxM 4 5 * czM 6 7)) := prod₄ _
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, act_cz, act_cx' (by decide), act_cx' (by decide), act_cz]
  rfl

lemma op₄ (r : Fin 6 → Fin 2) (a : lay₄.KIdx) :
    lay₄.op r a = mM true 1 (r 0) * (mM true 2 (r 1) * (mM false 3 (r 2) * (mM true 4 (r 3) * (mM false 5 (r 4) * mM true 6 (r 5))))) := prod₆ _

end Layers

/-- The state after the preparation of the Bell pairs, the CNOT gates and the CZ gates, on all eight sites. -/
noncomputable def coupled (x : Fin 8 → Fin 2) (y : Fin 2 → Fin 2) : ℂ :=
  rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)) * dl (x 6 + (x 5 + x 4)))) * (sg (x 0) (x 1) * sg (x 6) (x 7))

lemma start_apply (x : Fin 8 → Fin 2) (y : Fin 2 → Fin 2) : tens ends (zeroVec ends) x y =
    dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 1) * dl (x 2) * dl (x 3) * dl (x 4) * dl (x 5) * dl (x 6)) := by
  have h1 : (fun k => x (ends k)) = y ↔ x 0 + y 0 = 0 ∧ x 7 + y 1 = 0 := by
    rw [C3.Slots.fin2_eq_iff, C3.Slots.fin2_eq_iff, funext_iff, Fin.forall_fin_two]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have h2 : (fun w : Anc ends => x w.1) = 0 ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
    constructor
    · intro h
      exact ⟨congrFun h ⟨1, by decide⟩, congrFun h ⟨2, by decide⟩, congrFun h ⟨3, by decide⟩, congrFun h ⟨4, by decide⟩, congrFun h ⟨5, by decide⟩,
        congrFun h ⟨6, by decide⟩⟩
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      funext ⟨w, hw⟩
      change x w = 0
      fin_cases w
      · exact absurd rfl (hw 0)
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact e5
      · exact e6
      · exact absurd rfl (hw 1)
  unfold tens zeroVec dl
  simp only [h1, h2]
  by_cases a1 : x 0 + y 0 = 0
  swap
  · simp [a1]
  by_cases a2 : x 7 + y 1 = 0
  swap
  · simp [a2]
  by_cases a3 : x 1 = 0
  swap
  · simp [a3]
  by_cases a4 : x 2 = 0
  swap
  · simp [a4]
  by_cases a5 : x 3 = 0
  swap
  · simp [a5]
  by_cases a6 : x 4 = 0
  swap
  · simp [a6]
  by_cases a7 : x 5 = 0
  swap
  · simp [a7]
  by_cases a8 : x 6 = 0
  swap
  · simp [a8]
  simp [a1, a2, a3, a4, a5, a6, a7, a8]

/-- The first three layers. -/
lemma coupled_eq (o₁ : lay₁.Out) (a₁ : lay₁.KIdx) (o₂ : lay₂.Out) (a₂ : lay₂.KIdx) (o₃ : lay₃.Out) (a₃ : lay₃.KIdx) (x : Fin 8 → Fin 2)
    (y : Fin 2 → Fin 2) : (lay₃.op o₃ a₃ * (lay₂.op o₂ a₂ * (lay₁.op o₁ a₁ * tens ends (zeroVec ends)))) x y = coupled x y := by
  have h1 : ∀ x : Fin 8 → Fin 2, (lay₁.op o₁ a₁ * tens ends (zeroVec ends)) x y =
      rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))) := by
    intro x
    rw [op₁]
    have e5 : ∀ b₁ b₃, ∑ b₅, hada (x 5) b₅ * tens ends (zeroVec ends) (Function.update (Function.update (Function.update x 1 b₁) 3 b₃) 5 b₅) y =
        rh * (dl b₃ * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))) := by
      intro b₁ b₃
      rw [← sum_hada (x 5) fun _ => dl b₃ * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))]
      refine Finset.sum_congr rfl fun b₅ _ => ?_
      rw [start_apply]
      change _ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl b₁ * dl (x 2) * dl b₃ * dl (x 4) * dl b₅ * dl (x 6))) = _
      ring
    have e3 : ∀ b₁, ∑ b₃, hada (x 3) b₃ * (rh * (dl b₃ * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6)))))) =
        rh * (rh * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))) := by
      intro b₁
      rw [← sum_hada (x 3) fun _ => rh * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))]
      exact Finset.sum_congr rfl fun b₃ _ => by ring
    have e1 : ∑ b₁, hada (x 1) b₁ * (rh * (rh * (dl b₁ * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6)))))) =
        rh * (rh * (rh * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))) := by
      rw [← sum_hada (x 1) fun _ => rh * (rh * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2) * dl (x 4) * dl (x 6))))]
      exact Finset.sum_congr rfl fun b₁ _ => by ring
    simp only [e5, e3, e1]
    ring
  rw [op₃, op₂, h1]
  change sg (x 0) (x 1) * (sg (x 6) (x 7) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) *
    (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)) * dl (x 6 + (x 5 + x 4)))))) = _
  unfold coupled
  ring

/-- The amplitude of a branch, as a sum over the common value `ζ` of the first Bell pair. -/
noncomputable def amp (r : Fin 6 → Fin 2) (x : Fin 8 → Fin 2) : ℂ :=
  ∑ ζ, projX (r 0) (x 1) ζ * (projX (r 1) (x 2) ζ * (projX (r 3) (x 4) (x 3 + ζ) * (projX (r 5) (x 6) (x 5 + (x 3 + ζ)) *
    (sg (x 0) ζ * sg (x 5 + (x 3 + ζ)) (x 7)))))

/-- The measurements. -/
lemma measured_eq (r : Fin 6 → Fin 2) (a : lay₄.KIdx) (A : Matrix (Fin 8 → Fin 2) (Fin 2 → Fin 2) ℂ) (hA : ∀ x y, A x y = coupled x y)
    (x : Fin 8 → Fin 2) (y : Fin 2 → Fin 2) : (lay₄.op r a * A) x y =
      rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 3 + r 2) * dl (x 5 + r 4))) * amp r x := by
  -- the last site
  have m6 : ∀ x : Fin 8 → Fin 2, (mM true (6 : Fin 8) (r 5) * A) x y = rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)))) *
      (sg (x 0) (x 1) * sg (x 5 + x 4) (x 7)) * projX (r 5) (x 6) (x 5 + x 4) := by
    intro x
    rw [act_mx, ← sum_dl (x 5 + x 4) fun b => rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)))) *
      (sg (x 0) (x 1) * sg b (x 7)) * projX (r 5) (x 6) b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hA]
    change _ * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)) * dl (b + (x 5 + x 4)))) *
      (sg (x 0) (x 1) * sg b (x 7))) = _
    ring
  have m5 : ∀ x : Fin 8 → Fin 2, (mM false (5 : Fin 8) (r 4) * (mM true (6 : Fin 8) (r 5) * A)) x y = dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) *
      (dl (x 2 + x 1) * dl (x 4 + (x 3 + x 2)))) * (sg (x 0) (x 1) * sg (x 5 + x 4) (x 7)) * projX (r 5) (x 6) (x 5 + x 4)) := by
    intro x
    rw [act_mz, sum_projZ, Function.update_eq_self, m6]
  have m4 : ∀ x : Fin 8 → Fin 2, (mM true (4 : Fin 8) (r 3) * (mM false (5 : Fin 8) (r 4) * (mM true (6 : Fin 8) (r 5) * A))) x y =
      dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * dl (x 2 + x 1)) *
        (sg (x 0) (x 1) * sg (x 5 + (x 3 + x 2)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + x 2))) * projX (r 3) (x 4) (x 3 + x 2) := by
    intro x
    rw [act_mx, ← sum_dl (x 3 + x 2) fun b => dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * dl (x 2 + x 1)) *
        (sg (x 0) (x 1) * sg (x 5 + b) (x 7)) * projX (r 5) (x 6) (x 5 + b)) * projX (r 3) (x 4) b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [m5]
    change _ * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * (dl (x 2 + x 1) * dl (b + (x 3 + x 2)))) *
      (sg (x 0) (x 1) * sg (x 5 + b) (x 7)) * projX (r 5) (x 6) (x 5 + b))) = _
    ring
  have m3 : ∀ x : Fin 8 → Fin 2, (mM false (3 : Fin 8) (r 2) * (mM true (4 : Fin 8) (r 3) * (mM false (5 : Fin 8) (r 4) * (mM true (6 : Fin 8) (r 5) * A)))) x y =
      dl (x 3 + r 2) * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * dl (x 2 + x 1)) *
        (sg (x 0) (x 1) * sg (x 5 + (x 3 + x 2)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + x 2))) * projX (r 3) (x 4) (x 3 + x 2)) := by
    intro x
    rw [act_mz, sum_projZ, Function.update_eq_self, m4]
  have m2 : ∀ x : Fin 8 → Fin 2, (mM true (2 : Fin 8) (r 1) * (mM false (3 : Fin 8) (r 2) * (mM true (4 : Fin 8) (r 3) * (mM false (5 : Fin 8) (r 4) * (mM true (6 : Fin 8) (r 5) * A))))) x y =
      dl (x 3 + r 2) * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1)) *
        (sg (x 0) (x 1) * sg (x 5 + (x 3 + x 1)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + x 1))) * projX (r 3) (x 4) (x 3 + x 1)) *
          projX (r 1) (x 2) (x 1) := by
    intro x
    rw [act_mx, ← sum_dl (x 1) fun b => dl (x 3 + r 2) * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1)) *
        (sg (x 0) (x 1) * sg (x 5 + (x 3 + b)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + b))) * projX (r 3) (x 4) (x 3 + b)) * projX (r 1) (x 2) b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [m3]
    change _ * (dl (x 3 + r 2) * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1) * dl (b + x 1)) *
      (sg (x 0) (x 1) * sg (x 5 + (x 3 + b)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + b))) * projX (r 3) (x 4) (x 3 + b))) = _
    ring
  rw [op₄]
  simp only [Matrix.mul_assoc]
  rw [act_mx]
  unfold amp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [m2]
  change _ * (dl (x 3 + r 2) * (dl (x 5 + r 4) * (rh ^ 3 * (dl (x 0 + y 0) * dl (x 7 + y 1)) *
    (sg (x 0) ζ * sg (x 5 + (x 3 + ζ)) (x 7)) * projX (r 5) (x 6) (x 5 + (x 3 + ζ))) * projX (r 3) (x 4) (x 3 + ζ)) * projX (r 1) (x 2) ζ) = _
  ring

/-! ### Records, syndrome and frame -/

/-- The check `Z_A Z_B`. -/
def zzCheck : PauliList (Fin 2) := ⟨1, fun _ p => if p.2 = 1 then 1 else 0, fun _ => 0⟩

/-- The reported outcome `u + v + q + h` of the check.  A record lists `u, q, p, h, r, v`, in the order of the sites. -/
def syndBit (r : Fin 6 → Fin 2) : Fin 2 := r 0 + r 5 + (r 1 + r 3)

/-- The exponent `a = p + r` of the frame `Z_B^a`. -/
def frameBit (r : Fin 6 → Fin 2) : Fin 2 := r 2 + r 4

/-- The syndrome with the outcome `b`. -/
def synd (b : Fin 2) : Fin zzCheck.r → ZMod 2 := fun _ => ((b : ℕ) : ZMod 2)

/-- The operator `Z_B^a`. -/
def zFrame (a : Fin 2) : BinVec (Fin 2) := fun p => if p = (1, 1) then ((a : ℕ) : ZMod 2) else 0

/-- **Every pair `(a, s)` occurs for `16` of the `64` records.** -/
theorem record_count : Fintype.card (Fin 6 → Fin 2) = 64 ∧
    ∀ a s : Fin 2, (Finset.univ.filter fun r : Fin 6 → Fin 2 => frameBit r = a ∧ syndBit r = s).card = 16 := by
  refine ⟨by simp, ?_⟩
  decide +kernel

lemma zline (h : Fin 2 → Fin 2) (x y : Fin 2 → Fin 2) (v : BinVec (Fin 2)) (h0 : ∀ q, v (q, 0) = 0) (h1 : ∀ q, v (q, 1) = ((h q : ℕ) : ZMod 2)) :
    pauliOp v x y = if x = y then sg (h 0) (x 0) * sg (h 1) (x 1) else 0 := by
  unfold pauliOp
  simp only [h0, h1, pauliZ_apply, Fin.prod_univ_two]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    have h2 : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
      by_contra hcon
      push Not at hcon
      exact hxy (funext (Fin.forall_fin_two.mpr hcon))
    rcases h2 with h2 | h2
    · rw [if_neg h2, zero_mul]
    · rw [if_neg h2, mul_zero]

/-- The diagonal of `Z_B^a Π_s`. -/
noncomputable def dg (a s : Fin 2) (x : Fin 2 → Fin 2) : ℂ := sg a (x 1) * dl (x 0 + x 1 + s)

lemma proj_eq (s : Fin 2) : zzCheck.proj (synd s) = Matrix.diagonal fun x => dl (x 0 + x 1 + s) := by
  have h1 : zzCheck.proj (synd s) = (1 / 2 : ℂ) • (1 + (if ((s : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • pauliOp (zzCheck.bin (0 : Fin 1))) := by
    unfold PauliList.proj
    have h2 : (List.ofFn fun j : Fin zzCheck.r => (1 / 2 : ℂ) • (1 + (if synd s j = 1 then (-1 : ℂ) else 1) • zzCheck.check j)) =
        [(1 / 2 : ℂ) • (1 + (if ((s : ℕ) : ZMod 2) = 1 then (-1 : ℂ) else 1) • zzCheck.check (0 : Fin 1))] := rfl
    have h3 : zzCheck.check (0 : Fin 1) = pauliOp (zzCheck.bin (0 : Fin 1)) := by
      unfold PauliList.check
      have h4 : ¬ zzCheck.sign (0 : Fin 1) = 1 := by
        change ¬ (0 : ZMod 2) = 1
        decide
      rw [if_neg h4, one_smul]
    rw [h2, List.prod_singleton, h3]
  rw [h1]
  ext x y
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, zline (fun _ => 1) x y _ (fun _ => rfl) (fun _ => rfl), Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · rw [if_pos hxy, if_pos hxy, if_pos hxy]
    have h10 : ¬ ((0 : ZMod 2) = 1) := by decide
    have h11 : (1 : Fin 2) + 1 = 0 := by decide
    generalize x 0 = a
    generalize x 1 = b
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases s with rfl | rfl <;>
      norm_num [sg, dl, h10, h11]
  · rw [if_neg hxy, if_neg hxy, if_neg hxy]
    simp

/-- The operator `Z_B^a Π_s` is diagonal. -/
lemma target_eq (a s : Fin 2) : pauliOp (zFrame a) * zzCheck.proj (synd s) = Matrix.diagonal (dg a s) := by
  rw [proj_eq]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_apply, zline ![0, a] x y _ (by decide +revert) (by decide +revert)]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos rfl]
    unfold dg
    change sg 0 (x 0) * sg a (x 1) * _ = _
    rw [C3.Slots.sg_zero, one_mul]
  · rw [if_neg hxy, if_neg hxy, zero_mul]

/-! ### The circuit and its branches -/

/-- The circuit runs through the four fixed layers and reports the syndrome and the frame. -/
noncomputable def recordTree : GTree (Fin 8) (HwLocal line) ((Fin zzCheck.r → ZMod 2) × BinVec (Fin 2)) :=
  tree [lay₁, lay₂, lay₃, lay₄] fun o => (synd (syndBit o.2.2.2.1), zFrame (frameBit o.2.2.2.1))

/-- The circuit with all ancilla qubits in `|0⟩` at the start. -/
noncomputable def recordCircuit : HwCircuit line ends ((Fin zzCheck.r → ZMod 2) × BinVec (Fin 2)) := (zeroS ends).run recordTree

/-- The trajectory with a given record. -/
noncomputable def traj (r : Fin 6 → Fin 2) : recordTree.Traj :=
  ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1), ⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 1),
    ⟨r, fun _ => (0 : Fin 1), ()⟩⟩⟩⟩

lemma traj_bijective : Function.Bijective traj := by
  constructor
  · intro r r' h
    have h1 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj h1).2).2
    have h3 := eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj h2).2).2
    exact (Sigma.mk.inj_iff.mp (Prod.mk.inj h3).2).1
  · rintro ⟨o₁, a₁, o₂, a₂, o₃, a₃, r, a₄, ⟨⟩⟩
    refine ⟨r, ?_⟩
    have e1 : (fun _ => (0 : Fin 1) : lay₁.Out) = o₁ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e2 : (fun _ => (0 : Fin 1) : lay₁.KIdx) = a₁ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e3 : (fun _ => (0 : Fin 1) : lay₂.Out) = o₂ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e4 : (fun _ => (0 : Fin 1) : lay₂.KIdx) = a₂ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e5 : (fun _ => (0 : Fin 1) : lay₃.Out) = o₃ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e6 : (fun _ => (0 : Fin 1) : lay₃.KIdx) = a₃ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    have e7 : (fun _ => (0 : Fin 1) : lay₄.KIdx) = a₄ := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    subst e1 e2 e3 e4 e5 e6 e7
    rfl

/-- The only index of the initial states. -/
def start₀ : (w : Anc ends) → Fin (recordCircuit.ancK w) := fun _ => (0 : Fin 1)

/-- The sum over all trajectories is a sum over the records and the final basis states of the ancilla qubits. -/
lemma sum_records {M : Type*} [AddCommMonoid M] (F : recordCircuit.FTraj → M) : ∑ β, F β = ∑ r, ∑ b, F (start₀, traj r, b) := by
  have : Unique ((w : Anc ends) → Fin (recordCircuit.ancK w)) := ⟨⟨start₀⟩, fun k => funext fun w => Subsingleton.elim (α := Fin 1) _ _⟩
  have h0 : ∀ k : (w : Anc ends) → Fin (recordCircuit.ancK w), k = start₀ := fun k => funext fun w => Subsingleton.elim (α := Fin 1) _ _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, h0 default]
  exact (traj_bijective.sum_comp fun t => ∑ b, F (start₀, t, b)).symm

lemma traj_op (r : Fin 6 → Fin 2) {Y : Type*} (A : Matrix (Fin 8 → Fin 2) Y ℂ) : recordTree.op (traj r) * A =
    lay₄.op r (fun _ => (0 : Fin 1)) * (lay₃.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) * (lay₂.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) *
      (lay₁.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) * A))) := by
  have h : recordTree.op (traj r) = 1 * lay₄.op r (fun _ => (0 : Fin 1)) * lay₃.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) *
      lay₂.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) * lay₁.op (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) := rfl
  rw [h, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The sign `(-1)^{a b}` as an integer. -/
def sgi (a b : Fin 2) : ℤ := if a = 1 ∧ b = 1 then -1 else 1

lemma sg_int (a b : Fin 2) : sg a b = (sgi a b : ℂ) := by
  unfold sg sgi
  split_ifs <;> simp

/-- `dl` as an integer. -/
def dli (c : Fin 2) : ℤ := if c = 0 then 1 else 0

lemma dl_int (c : Fin 2) : dl c = (dli c : ℂ) := by
  unfold dl dli
  split_ifs <;> simp

/-- The value at the ancilla qubit `w` of a basis state. -/
def bit (b : Anc ends → Fin 2) (w : Fin 8) (h : ∀ q, ends q ≠ w := by decide) : Fin 2 := b ⟨w, h⟩

/-- The sign of a branch. -/
def branchSign (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) : ℤ :=
  sgi (r 0) (bit b 1) * sgi (r 1) (bit b 2) * sgi (r 3) (bit b 4) * sgi (r 5) (bit b 6) * (sgi (r 5) (r 4 + r 2) * sgi (r 3) (r 2))

/-- The factor of a branch. -/
noncomputable def factor (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) : ℂ :=
  rh ^ 3 / 8 * (branchSign r b : ℂ) * (dl (bit b 3 + r 2) * dl (bit b 5 + r 4))

lemma sum_signs : ∀ r₀ r₁ r₂ r₃ r₄ r₅ x₀ x₁ : Fin 2,
    ∑ ζ, sgi r₀ ζ * (sgi r₁ ζ * (sgi r₃ (r₂ + ζ) * (sgi r₅ (r₄ + (r₂ + ζ)) * (sgi x₀ ζ * sgi (r₄ + (r₂ + ζ)) x₁)))) =
      2 * (sgi r₅ (r₄ + r₂) * sgi r₃ r₂) * (sgi (r₂ + r₄) x₁ * dli (x₀ + x₁ + (r₀ + r₅ + (r₁ + r₃)))) := by decide +kernel

/-- **The operator of every branch** is a multiple of `Z_B^a Π_s`. -/
theorem branch_eq (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) :
    recordCircuit.K (start₀, traj r, b) = factor r b • (pauliOp (zFrame (frameBit r)) * zzCheck.proj (synd (syndBit r))) := by
  ext x y
  rw [target_eq, c39_K_eq, Matrix.mul_assoc]
  have h1 : c39_J recordCircuit start₀ = tens ends (zeroVec ends) := zeroS_J recordTree start₀
  change (c39_P ends b * (recordTree.op (traj r) * c39_J recordCircuit start₀)) x y = _
  have h2 : ∀ A : Matrix (Fin 8 → Fin 2) (Fin 2 → Fin 2) ℂ, (c39_P ends b * A) x y = A (fullCfg ends x b) y := by
    intro A
    rw [Matrix.mul_apply, Finset.sum_eq_single (fullCfg ends x b)]
    · unfold c39_P
      rw [if_pos rfl, one_mul]
    · intro v _ hv
      unfold c39_P
      rw [if_neg hv, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h2, h1, traj_op]
  refine (measured_eq r _ _ (coupled_eq _ _ _ _ _ _) (fullCfg ends x b) y).trans ?_
  have e0 : fullCfg ends x b 0 = x 0 := fullCfg_data ends x b 0
  have e7 : fullCfg ends x b 7 = x 1 := fullCfg_data ends x b 1
  have ew : ∀ (w : Fin 8) (h : ∀ q, ends q ≠ w), fullCfg ends x b w = bit b w h := fun w h => fullCfg_anc ends x b ⟨w, h⟩
  rw [e0, e7, ew 3 (by decide), ew 5 (by decide)]
  unfold amp
  rw [e0, e7, ew 1 (by decide), ew 2 (by decide), ew 3 (by decide), ew 4 (by decide), ew 5 (by decide), ew 6 (by decide)]
  rw [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h3 : bit b 3 = r 2 ∧ bit b 5 = r 4
  · obtain ⟨h3, h5⟩ := h3
    rw [h3, h5]
    have h6 : ∑ ζ, projX (r 0) (bit b 1) ζ * (projX (r 1) (bit b 2) ζ * (projX (r 3) (bit b 4) (r 2 + ζ) * (projX (r 5) (bit b 6) (r 4 + (r 2 + ζ)) *
        (sg (x 0) ζ * sg (r 4 + (r 2 + ζ)) (x 1))))) = 1 / 16 * ((sgi (r 0) (bit b 1) * sgi (r 1) (bit b 2) * sgi (r 3) (bit b 4) * sgi (r 5) (bit b 6) : ℤ) : ℂ) *
          ((∑ ζ, sgi (r 0) ζ * (sgi (r 1) ζ * (sgi (r 3) (r 2 + ζ) * (sgi (r 5) (r 4 + (r 2 + ζ)) * (sgi (x 0) ζ * sgi (r 4 + (r 2 + ζ)) (x 1))))) : ℤ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      unfold projX
      simp only [sg_int]
      ring
    rw [h6, sum_signs]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      have h7 : ∀ c : Fin 2, dl (c + c) = 1 := fun c => by
        rcases fin2_cases c with rfl | rfl <;> simp [dl]
      unfold factor branchSign dg frameBit syndBit
      rw [h7, h7, h3, h5, h7, h7, sg_int, dl_int]
      push_cast
      ring
    · rw [if_neg hxy, mul_zero]
      have h2 : x 0 + y 0 ≠ 0 ∨ x 1 + y 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        refine hxy (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
        · exact ((C3.Slots.fin2_eq_iff _ _).mp hcon.1).symm
        · exact ((C3.Slots.fin2_eq_iff _ _).mp hcon.2).symm
      rcases h2 with h2 | h2 <;> simp [dl, h2]
  · have h4 : bit b 3 + r 2 ≠ 0 ∨ bit b 5 + r 4 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h3 ⟨((C3.Slots.fin2_eq_iff _ _).mp hcon.1).symm, ((C3.Slots.fin2_eq_iff _ _).mp hcon.2).symm⟩
    unfold factor
    rcases h4 with h4 | h4 <;> simp [dl, h4]

/-! ### The channel -/

lemma sgi_sq (a b : Fin 2) : sgi a b * sgi a b = 1 := by
  revert a b
  decide

lemma branchSign_sq (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) : branchSign r b * branchSign r b = 1 := by
  unfold branchSign
  calc _ = (sgi (r 0) (bit b 1) * sgi (r 0) (bit b 1)) * (sgi (r 1) (bit b 2) * sgi (r 1) (bit b 2)) * (sgi (r 3) (bit b 4) * sgi (r 3) (bit b 4)) *
        (sgi (r 5) (bit b 6) * sgi (r 5) (bit b 6)) * ((sgi (r 5) (r 4 + r 2) * sgi (r 5) (r 4 + r 2)) * (sgi (r 3) (r 2) * sgi (r 3) (r 2))) := by ring
    _ = 1 := by simp only [sgi_sq, mul_one]

lemma factor_star (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) : star (factor r b) = factor r b := by
  unfold factor
  rw [dl_int, dl_int]
  simp only [star_mul', star_div₀, star_pow, rh_star, star_intCast, star_ofNat]

lemma free_bits : ∀ p r : Fin 2, (Finset.univ.filter fun b : Anc ends → Fin 2 => bit b 3 = p ∧ bit b 5 = r).card = 16 := by decide +kernel

/-- The weights of the branches with the same record add up to `1 / 32`. -/
lemma factor_sum (r : Fin 6 → Fin 2) : ∑ b, factor r b * star (factor r b) = 1 / 32 := by
  have h1 : ∀ b, factor r b * star (factor r b) = if bit b 3 = r 2 ∧ bit b 5 = r 4 then 1 / 512 else 0 := by
    intro b
    rw [factor_star]
    have h2 : ((branchSign r b : ℤ) : ℂ) * (branchSign r b : ℂ) = 1 := by
      rw [← Int.cast_mul, branchSign_sq, Int.cast_one]
    have h3 : rh ^ 3 * rh ^ 3 = 1 / 8 := by
      calc rh ^ 3 * rh ^ 3 = (rh * rh) ^ 3 := by ring
        _ = 1 / 8 := by rw [rh_mul]; norm_num
    have h4 : ∀ c d : Fin 2, dl (c + d) = if c = d then 1 else 0 := by
      intro c d
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [C3.Slots.fin2_eq_iff]
      exact eq_comm
    unfold factor
    rw [h4, h4]
    calc _ = (rh ^ 3 * rh ^ 3) / 64 * (((branchSign r b : ℤ) : ℂ) * (branchSign r b : ℂ)) *
          (((if bit b 3 = r 2 then (1 : ℂ) else 0) * (if bit b 5 = r 4 then 1 else 0)) * ((if bit b 3 = r 2 then 1 else 0) * (if bit b 5 = r 4 then 1 else 0))) := by ring
      _ = _ := by
        rw [h2, h3]
        by_cases h5 : bit b 3 = r 2
        · by_cases h6 : bit b 5 = r 4
          · rw [if_pos h5, if_pos h6, if_pos ⟨h5, h6⟩]
            norm_num
          · rw [if_neg h6, if_neg (show ¬ (bit b 3 = r 2 ∧ bit b 5 = r 4) from fun h => h6 h.2)]
            ring
        · rw [if_neg h5, if_neg (show ¬ (bit b 3 = r 2 ∧ bit b 5 = r 4) from fun h => h5 h.1)]
          ring
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, free_bits]
  norm_num

/-- **The channel of one record**: the output state is `Z_B^a Π_s ρ Π_s Z_B^a / 32`. -/
theorem record_channel (r : Fin 6 → Fin 2) (ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    ∑ b, recordCircuit.K (start₀, traj r, b) * ρ * (recordCircuit.K (start₀, traj r, b))ᴴ =
      (1 / 32 : ℂ) • (pauliOp (zFrame (frameBit r)) * zzCheck.proj (synd (syndBit r)) * ρ *
        (pauliOp (zFrame (frameBit r)) * zzCheck.proj (synd (syndBit r)))ᴴ) := by
  rw [← factor_sum r, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [branch_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma zz_commuting : zzCheck.Commuting := by
  intro i j
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst hi hj
  decide

lemma report_eq (r : Fin 6 → Fin 2) (b : Anc ends → Fin 2) :
    recordCircuit.report (start₀, traj r, b) = (synd (syndBit r), zFrame (frameBit r)) := rfl

/-- Every trajectory is that of a record. -/
lemma trajectory (β : recordCircuit.FTraj) : ∃ r b, β = (start₀, traj r, b) := by
  obtain ⟨k, t, b⟩ := β
  obtain ⟨r, rfl⟩ := traj_bijective.2 t
  have h0 : k = start₀ := funext fun w => Subsingleton.elim (α := Fin 1) _ _
  subst h0
  exact ⟨r, b, rfl⟩

/-- **With the tracked frame the circuit is exact**, although none of its operations depends on an outcome. -/
theorem records_framed : recordCircuit.IsFramedExact zzCheck := by
  refine framed_of_prop zzCheck zz_commuting _ fun β => ?_
  obtain ⟨r, b, rfl⟩ := trajectory β
  exact ⟨factor r b, branch_eq r b⟩

/-- The observable `X_A X_B`. -/
def xxVec : BinVec (Fin 2) := fun p => if p.2 = 0 then 1 else 0

lemma xx_apply (x y : Fin 2 → Fin 2) : pauliOp xxVec x y = if y 0 = x 0 + 1 ∧ y 1 = x 1 + 1 then 1 else 0 := by
  unfold pauliOp
  rw [Fin.prod_univ_two]
  change pauli1 1 0 (x 0) (y 0) * pauli1 1 0 (x 1) (y 1) = _
  generalize x 0 = a
  generalize x 1 = b
  generalize y 0 = c
  generalize y 1 = d
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
    rcases fin2_cases d with rfl | rfl <;> simp [pauli1, ZMod.val_one]

/-- The adjoint of the channel of diagonal operators. -/
lemma diag_adjoint (d : (Fin 6 → Fin 2) → (Fin 2 → Fin 2) → ℤ) (c : ℂ)
    (h : ∀ x₀ x₁ : Fin 2, ∑ r, d r ![x₀, x₁] * d r ![x₀ + 1, x₁ + 1] = 0 ∧ c = 0 ∨ ∑ r, d r ![x₀, x₁] * d r ![x₀ + 1, x₁ + 1] = 32 ∧ c = 1) :
    ∑ r, (1 / 32 : ℂ) • ((Matrix.diagonal fun x => (d r x : ℂ))ᴴ * pauliOp xxVec * Matrix.diagonal fun x => (d r x : ℂ)) = c • pauliOp xxVec := by
  ext x y
  rw [Matrix.sum_apply, Matrix.smul_apply]
  have h1 : ∀ r, ((1 / 32 : ℂ) • ((Matrix.diagonal fun x => (d r x : ℂ))ᴴ * pauliOp xxVec * Matrix.diagonal fun x => (d r x : ℂ))) x y =
      1 / 32 * pauliOp xxVec x y * ((d r x * d r y : ℤ) : ℂ) := by
    intro r
    rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, smul_eq_mul]
    change 1 / 32 * (star ((d r x : ℤ) : ℂ) * _ * _) = _
    rw [star_intCast]
    push_cast
    ring
  simp only [h1]
  rw [← Finset.mul_sum, ← Int.cast_sum, xx_apply]
  split_ifs with h2
  · have hx : x = ![x 0, x 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    have hy : y = ![x 0 + 1, x 1 + 1] := funext (Fin.forall_fin_two.mpr ⟨h2.1, h2.2⟩)
    have h3 : ∑ r, d r x * d r y = ∑ r, d r ![x 0, x 1] * d r ![x 0 + 1, x 1 + 1] := by rw [← hx, ← hy]
    rw [h3]
    rcases h (x 0) (x 1) with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h4, h5]
      simp
    · rw [h4, h5]
      norm_num
  · simp

/-- **Without the frame the adjoint of the channel maps `X_A X_B` to zero.** -/
theorem raw_adjoint : ∑ β, (recordCircuit.K β)ᴴ * pauliOp xxVec * recordCircuit.K β = 0 := by
  rw [sum_records]
  have h1 : ∀ r, ∑ b, (recordCircuit.K (start₀, traj r, b))ᴴ * pauliOp xxVec * recordCircuit.K (start₀, traj r, b) =
      (1 / 32 : ℂ) • ((Matrix.diagonal fun x => ((sgi (frameBit r) (x 1) * dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ))ᴴ * pauliOp xxVec *
        Matrix.diagonal fun x => ((sgi (frameBit r) (x 1) * dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ)) := by
    intro r
    have h2 : (fun x : Fin 2 → Fin 2 => ((sgi (frameBit r) (x 1) * dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ)) = dg (frameBit r) (syndBit r) := by
      funext x
      unfold dg
      rw [sg_int, dl_int]
      push_cast
      rfl
    rw [h2, ← factor_sum r, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [branch_eq, target_eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star _)]
  simp only [h1]
  refine (diag_adjoint (fun r x => sgi (frameBit r) (x 1) * dli (x 0 + x 1 + syndBit r)) 0 ?_).trans (zero_smul _ _)
  intro x₀ x₁
  refine Or.inl ⟨?_, rfl⟩
  revert x₀ x₁
  decide +kernel

/-- **With the frame it preserves `X_A X_B`**, as the ideal measurement does. -/
theorem framed_adjoint : ∑ β, ((pauliOp (recordCircuit.report β).2)ᴴ * recordCircuit.K β)ᴴ * pauliOp xxVec *
    ((pauliOp (recordCircuit.report β).2)ᴴ * recordCircuit.K β) = pauliOp xxVec := by
  rw [sum_records]
  have h1 : ∀ r, ∑ b, ((pauliOp (recordCircuit.report (start₀, traj r, b)).2)ᴴ * recordCircuit.K (start₀, traj r, b))ᴴ * pauliOp xxVec *
      ((pauliOp (recordCircuit.report (start₀, traj r, b)).2)ᴴ * recordCircuit.K (start₀, traj r, b)) =
        (1 / 32 : ℂ) • ((Matrix.diagonal fun x => ((dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ))ᴴ * pauliOp xxVec *
          Matrix.diagonal fun x => ((dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ)) := by
    intro r
    have h2 : (fun x : Fin 2 → Fin 2 => ((dli (x 0 + x 1 + syndBit r) : ℤ) : ℂ)) = fun x => dl (x 0 + x 1 + syndBit r) :=
      funext fun x => (dl_int _).symm
    rw [h2, ← factor_sum r, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h3 : (pauliOp (recordCircuit.report (start₀, traj r, b)).2)ᴴ * recordCircuit.K (start₀, traj r, b) =
        factor r b • Matrix.diagonal fun x => dl (x 0 + x 1 + syndBit r) := by
      rw [branch_eq, report_eq, Matrix.mul_smul, ← Matrix.mul_assoc, C3.pauliOp_herm, C3.pauliOp_isUnit, Matrix.one_mul, proj_eq]
    rw [h3, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star _)]
  simp only [h1]
  refine (diag_adjoint (fun r x => dli (x 0 + x 1 + syndBit r)) 1 ?_).trans (one_smul _ _)
  intro x₀ x₁
  refine Or.inr ⟨?_, rfl⟩
  revert x₀ x₁
  decide +kernel

lemma expectation {B : Type*} [Fintype B] (A : B → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (O ρ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
    ∑ β, (O * (A β * ρ * (A β)ᴴ)).trace = ((∑ β, (A β)ᴴ * O * A β) * ρ).trace := by
  rw [Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The state `|++⟩`. -/
noncomputable def plusState : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := fun _ _ => 1 / 4

/-- **On `|++⟩` the raw expectation value of `X_A X_B` is `0`, and the frame-adjusted one is `1`.** -/
theorem expectation_values : ∑ β, (pauliOp xxVec * (recordCircuit.K β * plusState * (recordCircuit.K β)ᴴ)).trace = 0 ∧
    ∑ β, (pauliOp xxVec * (((pauliOp (recordCircuit.report β).2)ᴴ * recordCircuit.K β) * plusState *
      ((pauliOp (recordCircuit.report β).2)ᴴ * recordCircuit.K β)ᴴ)).trace = 1 := by
  constructor
  · rw [expectation, raw_adjoint, Matrix.zero_mul, Matrix.trace_zero]
  · rw [expectation, framed_adjoint]
    unfold Matrix.trace
    have h1 : ∀ x : Fin 2 → Fin 2, (pauliOp xxVec * plusState).diag x = 1 / 4 := by
      intro x
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single ![x 0 + 1, x 1 + 1]]
      · rw [xx_apply, if_pos ⟨rfl, rfl⟩, one_mul]
        rfl
      · intro y _ hy
        rw [xx_apply, if_neg, zero_mul]
        exact fun h => hy (funext (Fin.forall_fin_two.mpr ⟨h.1, h.2⟩))
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [h1]
    simp

/-- The schedule is fixed and has four layers. -/
theorem records_depth : recordCircuit.depth ≤ 4 :=
  Finset.sup_le fun β _ => C3.Fixed.tree_layers_le [lay₁, lay₂, lay₃, lay₄]
    (fun o => (synd (syndBit o.2.2.2.1), zFrame (frameBit o.2.2.2.1))) β.2.1

end C3.Records
