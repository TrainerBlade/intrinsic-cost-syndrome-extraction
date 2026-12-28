import C3.New.PatchCode
import C3.New.FrameRecords
import C3.New.RowSurface3
import C3.New.RowSurface5

/-!
# Explicit layers of Hadamard gates

The circuits of supplement S4 prepare and read each check qubit in the basis of its check.  A device that only prepares `|0⟩` and only measures `Z`
needs a layer of Hadamard gates after the preparations and another one before the measurements.  `hadamard_exact` proves this for every program that
starts with a layer of preparations and ends with a layer of measurements of single qubits: the circuit with explicit Hadamard gates is exact if the
program is, it has the same layers of two-qubit gates, and its depth is larger by two.

`balanced_hadamard` is the case of an interleaved schedule with even overlaps, and `patch_hadamard` the rotated patch with `h, w ≥ 2`: four layers of
CNOT gates and depth eight.  `surface_hadamard` is the remark on the surface codes in the caption of the table of circuits, for the CNOT gates of the
two archived circuits (`archived_gates`).

The proof compares trajectories (`Covers`).  Hadamard gates turn the Kraus operators of the preparation of `|0⟩` into those of the preparation of
`|+⟩`, and a measurement of `Z` after a Hadamard gate is a Hadamard gate after a measurement of `X`.  The last Hadamard gates then act on discarded
qubits, so every operator of the new circuit is a combination of operators of the program with the same report.
-/

set_option linter.unusedSectionVars false

namespace C3.Explicit

open IntrinsicCutCost Matrix IntrinsicCost
open C3.Records (hOp hM act_h)
open C3.Fixed (Op)

/-- The operations of the new circuits: preparation of `|0⟩`, Hadamard gates, CNOT gates and measurements of `Z` on one qubit. -/
def BasicGate {V : Type} [DecidableEq V] (p : QOp V) : Prop :=
  (∃ v, p = prepOp false v) ∨ (∃ v, p = hOp v) ∨ p.IsCNOT ∨ ∃ v, p = measP false {v}

section Gates

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Single gates -/

lemma hada_outK (a : Fin 2) : hada * outK (stateOf false) a = outK (stateOf true) a := by
  ext b c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;>
    simp [hada, outK, stateOf, QOp.ket0, QOp.ketPlus, rh]

/-- A Hadamard gate turns the preparation of `|0⟩` into the preparation of `|+⟩`. -/
lemma hM_prep (v : V) (a : Fin 2) : hM v * embedOp {v} (lift1 v (outK (stateOf false) a)) = embedOp {v} (lift1 v (outK (stateOf true) a)) := by
  unfold hM
  rw [embedOp_mul, lift1_mul, hada_outK]

/-- A measurement of `Z` after a Hadamard gate is a Hadamard gate after a measurement of `X`. -/
lemma measZ_hM (v : V) (s : ℂ) : embedOp {v} ((1 / 2 : ℂ) • (1 + s • pauliOp (allP false ({v} : Finset V)))) * hM v =
    hM v * embedOp {v} ((1 / 2 : ℂ) • (1 + s • pauliOp (allP true ({v} : Finset V)))) := by
  have hz : pauliOp (allP false ({v} : Finset V)) = lift1 v (pauli1 0 1) := by
    rw [pauliOp_site]
    rfl
  have hx : pauliOp (allP true ({v} : Finset V)) = lift1 v (pauli1 1 0) := by
    rw [pauliOp_site]
    rfl
  have h1 : pauli1 0 1 * hada = hada * pauli1 1 0 := by
    have h2 := hada_conj 1 0
    rw [if_neg (by decide), one_smul] at h2
    calc pauli1 0 1 * hada = hada * pauli1 1 0 * hada * hada := by rw [h2]
      _ = hada * pauli1 1 0 := by rw [Matrix.mul_assoc, hada_sq, Matrix.mul_one]
  unfold hM
  rw [embedOp_mul, embedOp_mul, hz, hx]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    lift1_mul, lift1_mul, h1]

/-- The product of Hadamard gates on the sites of a list. -/
noncomputable def hProd (vs : List V) : Op V := (vs.map hM).prod

lemma hProd_nil : hProd ([] : List V) = 1 := rfl

lemma hProd_cons (v : V) (vs : List V) : hProd (v :: vs) = hM v * hProd vs := by
  unfold hProd
  rw [List.map_cons, List.prod_cons]

/-- Hadamard gates on other sites commute with an operator. -/
lemma hProd_commute (S : Finset V) (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) (vs : List V) (h : ∀ v ∈ vs, v ∉ S) :
    hProd vs * embedOp S M = embedOp S M * hProd vs := by
  refine (Commute.list_prod_left _ _ fun x hx => ?_).eq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact embed_commute (Finset.disjoint_singleton_left.mpr (h v hv)) _ _

/-- A layer of Hadamard gates. -/
noncomputable def hLayer (G : SimpleGraph V) (vs : List V) (h : vs.Nodup) : GLayer V (HwLocal G) where
  m := vs.length
  prim := fun i => hOp (vs.get i)
  prim_ok := fun _ => Or.inl (Finset.card_singleton _)
  disj := fun _ _ hij => Finset.disjoint_singleton.mpr fun h' => hij (List.nodup_iff_injective_get.mp h h')

lemma hLayer_op (G : SimpleGraph V) (vs : List V) (h : vs.Nodup) (o : (hLayer G vs h).Out) (a : (hLayer G vs h).KIdx) :
    (hLayer G vs h).op o a = hProd vs := by
  unfold hProd
  refine congrArg List.prod ?_
  refine List.ext_get (by rw [List.length_ofFn, List.length_map]; rfl) fun n h1 h2 => ?_
  rw [List.get_ofFn, List.get_eq_getElem, List.getElem_map]
  rfl

/-! ### Layers of a program -/

/-- The same operation in the computational basis. -/
def toZ : Gate → Gate
  | .prep _ v => .prep false v
  | .m1 _ v r => .m1 false v r
  | g => g

/-- The site of a preparation or a measurement in the `X` basis. -/
def hSite (dec : ℕ → V) : Gate → Option V
  | .prep true v => some (dec v)
  | .m1 true v _ => some (dec v)
  | _ => none

/-- The sites of the Hadamard gates. -/
def hSites (dec : ℕ → V) (l : List Gate) : List V := l.filterMap (hSite dec)

lemma toZ_sites (dec : ℕ → V) (g : Gate) : (toZ g).sites dec = g.sites dec := by cases g <;> rfl

lemma hSite_mem {dec : ℕ → V} {g : Gate} {v : V} (h : hSite dec g = some v) : v ∈ g.sites dec := by
  cases g with
  | prep x w =>
    cases x with
    | false => exact absurd h (by simp [hSite])
    | true =>
      have h1 : dec w = v := Option.some.inj h
      exact h1 ▸ Finset.mem_singleton_self _
  | m1 x w r =>
    cases x with
    | false => exact absurd h (by simp [hSite])
    | true =>
      have h1 : dec w = v := Option.some.inj h
      exact h1 ▸ Finset.mem_singleton_self _
  | cx c t => exact absurd h (by simp [hSite])
  | m2 x u w r => exact absurd h (by simp [hSite])
  | fix x w m => exact absurd h (by simp [hSite])

variable {G : SimpleGraph V} {dec : ℕ → V}

lemma toZ_valid {l : List Gate} (h : LayerValid G dec l) : LayerValid G dec (l.map toZ) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    have := h.legal g' hg'
    cases g' <;> exact this
  · rw [List.pairwise_map]
    refine h.disj.imp fun {a b} hab => ?_
    rw [toZ_sites, toZ_sites]
    exact hab

lemma hSites_nodup {l : List Gate} (h : LayerValid G dec l) : (hSites dec l).Nodup := by
  unfold hSites
  refine List.pairwise_filterMap.mpr (h.disj.imp fun {a b} hab v hv w hw hvw => ?_)
  exact Finset.disjoint_left.mp hab (hSite_mem hv) (hvw ▸ hSite_mem hw)

lemma hSites_cons (g : Gate) (l : List Gate) : hSites dec (g :: l) = (match hSite dec g with | some v => [v] | none => []) ++ hSites dec l := by
  unfold hSites
  rw [List.filterMap_cons]
  cases hSite dec g <;> rfl

/-- The Hadamard gates of a layer act on other sites than an operation that is disjoint from the layer. -/
lemma hSites_disjoint {g : Gate} {l : List Gate} (h : LayerValid G dec (g :: l)) : ∀ v ∈ hSites dec l, v ∉ g.sites dec := by
  intro v hv hg
  obtain ⟨g', hg', hv'⟩ := List.mem_filterMap.mp hv
  exact Finset.disjoint_left.mp ((List.pairwise_cons.mp h.disj).1 g' hg') hg (hSite_mem hv')

lemma op_cons {g : Gate} {l : List Gate} (h : LayerValid G dec (g :: l)) (h' : LayerValid G dec l) (ρ : ℕ → ZMod 2)
    (o : (layerOf G dec ρ (g :: l) h).Out) (a : (layerOf G dec ρ (g :: l) h).KIdx) :
    (layerOf G dec ρ (g :: l) h).op o a = embedOp (gateOp dec ρ g).sites ((gateOp dec ρ g).kraus (o (0 : Fin (l.length + 1))) (a (0 : Fin (l.length + 1)))) *
      (layerOf G dec ρ l h').op (fun i => o (Fin.succ i)) (fun i => a (Fin.succ i)) := by
  have h1 := layer_cons (D := V) h h' ρ o a 1
  rw [Matrix.mul_one, Matrix.mul_one] at h1
  exact h1

/-- **The preparations**: Hadamard gates after the preparation of `|0⟩`. -/
lemma prep_hada : ∀ (l : List Gate) (h : LayerValid G dec l) (h0 : LayerValid G dec (l.map toZ)) (_ : ∀ g ∈ l, ∃ x v, g = .prep x v)
    (ρ : ℕ → ZMod 2) (o' : (layerOf G dec ρ (l.map toZ) h0).Out) (a' : (layerOf G dec ρ (l.map toZ) h0).KIdx),
    ∃ (o : (layerOf G dec ρ l h).Out) (a : (layerOf G dec ρ l h).KIdx),
      hProd (hSites dec l) * (layerOf G dec ρ (l.map toZ) h0).op o' a' = (layerOf G dec ρ l h).op o a
  | [], _, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, Matrix.one_mul _⟩
  | g :: l, h, h0, hp, ρ, o', a' => by
    obtain ⟨x, v, rfl⟩ := hp g List.mem_cons_self
    obtain ⟨o, a, h1⟩ := prep_hada l (validTail h) (validTail h0) (fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')) ρ
      (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i))
    let a0 : Fin 2 := a' (0 : Fin ((l.map toZ).length + 1))
    let o1 : (layerOf G dec ρ (.prep x v :: l) h).Out :=
      Fin.cons (α := fun i : Fin (l.length + 1) => Fin (gateOp dec ρ ((Gate.prep x v :: l).get i)).nOut) (0 : Fin 1) o
    let a1 : (layerOf G dec ρ (.prep x v :: l) h).KIdx :=
      Fin.cons (α := fun i : Fin (l.length + 1) => Fin (gateOp dec ρ ((Gate.prep x v :: l).get i)).nKr) a0 a
    refine ⟨o1, a1, ?_⟩
    have e0 : (layerOf G dec ρ ((Gate.prep x v :: l).map toZ) h0).op o' a' = embedOp {dec v} (lift1 (dec v) (outK (stateOf false) a0)) *
        (layerOf G dec ρ (l.map toZ) (validTail h0)).op (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i)) :=
      op_cons (g := .prep false v) (l := l.map toZ) h0 (validTail h0) ρ o' a'
    have e1 : (layerOf G dec ρ (.prep x v :: l) h).op o1 a1 = embedOp {dec v} (lift1 (dec v) (outK (stateOf x) a0)) *
        (layerOf G dec ρ l (validTail h)).op o a := op_cons (g := .prep x v) h (validTail h) ρ o1 a1
    have hc := hProd_commute {dec v} (lift1 (dec v) (outK (stateOf false) a0)) (hSites dec l) (hSites_disjoint h)
    rw [e0, e1, ← h1]
    cases x
    · change hProd (hSites dec l) * _ = _
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    · change hProd (dec v :: hSites dec l) * _ = _
      rw [hProd_cons, ← hM_prep, Matrix.mul_assoc, ← Matrix.mul_assoc (hProd (hSites dec l)), hc]
      simp only [Matrix.mul_assoc]

/-- **The measurements**: Hadamard gates before the measurement of `Z`. -/
lemma meas_hada : ∀ (l : List Gate) (h : LayerValid G dec l) (h0 : LayerValid G dec (l.map toZ)) (_ : ∀ g ∈ l, ∃ x v r, g = .m1 x v r)
    (ρ : ℕ → ZMod 2) (o' : (layerOf G dec ρ (l.map toZ) h0).Out) (a' : (layerOf G dec ρ (l.map toZ) h0).KIdx),
    ∃ (o : (layerOf G dec ρ l h).Out) (a : (layerOf G dec ρ l h).KIdx),
      (layerOf G dec ρ (l.map toZ) h0).op o' a' * hProd (hSites dec l) = hProd (hSites dec l) * (layerOf G dec ρ l h).op o a ∧
        ∀ ρ₀, record (l.map toZ) (fun i => (o' i).val) ρ₀ = record l (fun i => (o i).val) ρ₀
  | [], _, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, rfl, fun _ => rfl⟩
  | g :: l, h, h0, hp, ρ, o', a' => by
    obtain ⟨x, v, r, rfl⟩ := hp g List.mem_cons_self
    obtain ⟨o, a, h1, h2⟩ := meas_hada l (validTail h) (validTail h0) (fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')) ρ
      (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i))
    let o0 : Fin 2 := o' (0 : Fin ((l.map toZ).length + 1))
    let o1 : (layerOf G dec ρ (.m1 x v r :: l) h).Out :=
      Fin.cons (α := fun i : Fin (l.length + 1) => Fin (gateOp dec ρ ((Gate.m1 x v r :: l).get i)).nOut) o0 o
    let a1 : (layerOf G dec ρ (.m1 x v r :: l) h).KIdx :=
      Fin.cons (α := fun i : Fin (l.length + 1) => Fin (gateOp dec ρ ((Gate.m1 x v r :: l).get i)).nKr) (0 : Fin 1) a
    refine ⟨o1, a1, ?_, fun ρ₀ => ?_⟩
    · have e0 : (layerOf G dec ρ ((Gate.m1 x v r :: l).map toZ) h0).op o' a' =
          embedOp {dec v} ((1 / 2 : ℂ) • (1 + zs ((o0 : ℕ) : ZMod 2) • pauliOp (allP false ({dec v} : Finset V)))) *
          (layerOf G dec ρ (l.map toZ) (validTail h0)).op (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i)) :=
        op_cons (g := .m1 false v r) (l := l.map toZ) h0 (validTail h0) ρ o' a'
      have e1 : (layerOf G dec ρ (.m1 x v r :: l) h).op o1 a1 =
          embedOp {dec v} ((1 / 2 : ℂ) • (1 + zs ((o0 : ℕ) : ZMod 2) • pauliOp (allP x ({dec v} : Finset V)))) *
          (layerOf G dec ρ l (validTail h)).op o a := op_cons (g := .m1 x v r) h (validTail h) ρ o1 a1
      have hc := hProd_commute {dec v} ((1 / 2 : ℂ) • (1 + zs ((o0 : ℕ) : ZMod 2) • pauliOp (allP x ({dec v} : Finset V)))) (hSites dec l)
        (hSites_disjoint h)
      rw [e0, e1]
      cases x
      · change _ * hProd (hSites dec l) = hProd (hSites dec l) * _
        rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]
      · change _ * hProd (dec v :: hSites dec l) = hProd (dec v :: hSites dec l) * _
        have hc' : hM (dec v) * (layerOf G dec ρ (l.map toZ) (validTail h0)).op (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i)) =
            (layerOf G dec ρ (l.map toZ) (validTail h0)).op (fun i => o' (Fin.succ i)) (fun i => a' (Fin.succ i)) * hM (dec v) := by
          refine (Commute.list_prod_right _ _ fun x hx => ?_).eq
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
          refine embed_commute ?_ _ _
          change Disjoint ({dec v} : Finset V) (gateOp dec ρ ((l.map toZ).get i)).sites
          rw [gateOp_sites]
          exact (List.pairwise_cons.mp h0.disj).1 _ (List.get_mem _ i)
        rw [hProd_cons, Matrix.mul_assoc, ← Matrix.mul_assoc _ (hM (dec v)), ← hc', Matrix.mul_assoc (hM (dec v)), h1, ← Matrix.mul_assoc,
          measZ_hM]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (hProd (hSites dec l)), hc]
        simp only [Matrix.mul_assoc]
    · change Function.update (record (l.map toZ) (fun i => (o' (Fin.succ i)).val) ρ₀) r ((o0 : ℕ) : ZMod 2) =
        Function.update (record l (fun i => (o i).val) ρ₀) r ((o0 : ℕ) : ZMod 2)
      rw [h2]

/-! ### Circuits -/

variable {R : Type}

/-- The layers of a list followed by a circuit that depends on the registers. -/
noncomputable def before (G : SimpleGraph V) (dec : ℕ → V) (E : (ℕ → ZMod 2) → GTree V (HwLocal G) R) :
    (P : List (List Gate)) → (∀ l ∈ P, LayerValid G dec l) → (ℕ → ZMod 2) → GTree V (HwLocal G) R
  | [], _, ρ => E ρ
  | l :: P, h, ρ => GTree.step (layerOf G dec ρ l (h l List.mem_cons_self)) fun o =>
      before G dec E P (fun l' hl => h l' (List.mem_cons_of_mem _ hl)) (record l (fun i => (o i).val) ρ)

lemma progTree_append (rep : (ℕ → ZMod 2) → R) (P' : List (List Gate)) (h' : ∀ l ∈ P', LayerValid G dec l) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (h : ∀ l ∈ P ++ P', LayerValid G dec l) (ρ : ℕ → ZMod 2),
      progTree G dec rep (P ++ P') h ρ = before G dec (progTree G dec rep P' h') P hP ρ
  | [], _, _, _ => rfl
  | l :: P, hP, h, ρ => by
    refine congrArg (GTree.step (layerOf G dec ρ l (h l List.mem_cons_self))) (funext fun o => ?_)
    exact progTree_append rep P' h' P _ _ _

/-- Every trajectory of `T'` belongs to a trajectory of `T` with the same report, whose operator is followed by `U`. -/
def Covers (U : Op V) (T' T : GTree V (HwLocal G) R) : Prop :=
  ∀ β' : T'.Traj, ∃ β : T.Traj, T'.op β' = U * T.op β ∧ T'.report β' = T.report β

lemma Covers.before {U : Op V} {E' E : (ℕ → ZMod 2) → GTree V (HwLocal G) R} (h : ∀ ρ, Covers U (E' ρ) (E ρ)) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2),
      Covers U (Explicit.before G dec E' P hP ρ) (Explicit.before G dec E P hP ρ)
  | [], _, ρ => h ρ
  | l :: P, hP, ρ => by
    rintro ⟨o, a, β'⟩
    obtain ⟨β, h1, h2⟩ := Covers.before h P (fun l' hl => hP l' (List.mem_cons_of_mem _ hl)) (record l (fun i => (o i).val) ρ) β'
    refine ⟨⟨o, a, β⟩, ?_, h2⟩
    change _ * (layerOf G dec ρ l _).op o a = U * (_ * (layerOf G dec ρ l _).op o a)
    rw [h1, Matrix.mul_assoc]

/-- The last two layers: Hadamard gates and measurements of `Z`. -/
noncomputable def readZ (rep : (ℕ → ZMod 2) → R) (meas : List Gate) (h : LayerValid G dec meas) (ρ : ℕ → ZMod 2) : GTree V (HwLocal G) R :=
  GTree.step (hLayer G (hSites dec meas) (hSites_nodup h)) fun _ =>
    GTree.step (layerOf G dec ρ (meas.map toZ) (toZ_valid h)) fun o => GTree.stop (rep (record (meas.map toZ) (fun i => (o i).val) ρ))

/-- **The circuit with explicit Hadamard gates** for a program with a first layer `pre` of preparations, the layers `mid`, and a last layer `meas`
of measurements: the qubits of `pre` are prepared in `|0⟩`, Hadamard gates turn some of them into `|+⟩`, and before the measurements of `Z` Hadamard
gates act on the qubits that the program measures in the `X` basis. -/
noncomputable def hTree (rep : (ℕ → ZMod 2) → R) (pre : List Gate) (mid : List (List Gate)) (meas : List Gate) (hpre : LayerValid G dec pre)
    (hmid : ∀ l ∈ mid, LayerValid G dec l) (hmeas : LayerValid G dec meas) : GTree V (HwLocal G) R :=
  GTree.step (layerOf G dec 0 (pre.map toZ) (toZ_valid hpre)) fun _ =>
    GTree.step (hLayer G (hSites dec pre) (hSites_nodup hpre)) fun _ => before G dec (readZ rep meas hmeas) mid hmid 0

/-- The operators of the circuit with explicit Hadamard gates are those of the program, followed by the Hadamard gates before the measurements. -/
theorem hTree_covers (rep : (ℕ → ZMod 2) → R) {pre meas : List Gate} {mid : List (List Gate)} (hpre : LayerValid G dec pre)
    (hmid : ∀ l ∈ mid, LayerValid G dec l) (hmeas : LayerValid G dec meas) (h : ∀ l ∈ pre :: (mid ++ [meas]), LayerValid G dec l)
    (hp : ∀ g ∈ pre, ∃ x v, g = .prep x v) (hm : ∀ g ∈ meas, ∃ x v r, g = .m1 x v r) :
    Covers (hProd (hSites dec meas)) (hTree rep pre mid meas hpre hmid hmeas) (progTree G dec rep (pre :: (mid ++ [meas])) h 0) := by
  have hmeas' : ∀ l ∈ [meas], LayerValid G dec l := fun l hl => (List.mem_singleton.mp hl) ▸ hmeas
  have h1 : progTree G dec rep (pre :: (mid ++ [meas])) h 0 =
      GTree.step (layerOf G dec 0 pre hpre) fun _ => before G dec (progTree G dec rep [meas] hmeas') mid hmid 0 := by
    refine congrArg (GTree.step (layerOf G dec 0 pre hpre)) (funext fun o => ?_)
    refine (progTree_append rep [meas] hmeas' mid hmid _ _).trans ?_
    rw [record_of_noMeas pre _ 0 fun g hg => by obtain ⟨x, v, rfl⟩ := hp g hg; rfl]
  have h2 : ∀ ρ, Covers (hProd (hSites dec meas)) (readZ rep meas hmeas ρ) (progTree G dec rep [meas] hmeas' ρ) := by
    rintro ρ ⟨o₁, a₁, o', a', u⟩
    obtain ⟨o, a, h3, h4⟩ := meas_hada meas hmeas (toZ_valid hmeas) hm ρ o' a'
    refine ⟨⟨o, a, ()⟩, ?_, congrArg rep (h4 ρ)⟩
    change ((1 : Op V) * (layerOf G dec ρ (meas.map toZ) (toZ_valid hmeas)).op o' a') * (hLayer G (hSites dec meas) (hSites_nodup hmeas)).op o₁ a₁ =
      hProd (hSites dec meas) * ((1 : Op V) * (layerOf G dec ρ meas hmeas).op o a)
    rw [hLayer_op, Matrix.one_mul, Matrix.one_mul, h3]
  rw [h1]
  rintro ⟨o', a', o₁, a₁, β'⟩
  obtain ⟨β, h3, h4⟩ := Covers.before h2 mid hmid 0 β'
  obtain ⟨o, a, h5⟩ := prep_hada pre hpre (toZ_valid hpre) hp 0 o' a'
  refine ⟨⟨o, a, β⟩, ?_, h4⟩
  change ((before G dec (readZ rep meas hmeas) mid hmid 0).op β' * (hLayer G (hSites dec pre) (hSites_nodup hpre)).op o₁ a₁) *
      (layerOf G dec 0 (pre.map toZ) (toZ_valid hpre)).op o' a' =
    hProd (hSites dec meas) * ((before G dec (progTree G dec rep [meas] hmeas') mid hmid 0).op β * (layerOf G dec 0 pre hpre).op o a)
  rw [h3, hLayer_op, ← h5]
  simp only [Matrix.mul_assoc]

/-! ### Operators on discarded qubits -/

section Discarded

variable {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V}

/-- The rows of `U * A` for a fixed output of the data qubits are combinations of the rows of `A` for the same output. -/
def OnAnc (pos : D ↪ V) (U : Op V) : Prop :=
  ∃ u : (Anc pos → Fin 2) → (Anc pos → Fin 2) → ℂ, ∀ (A : Matrix (V → Fin 2) (D → Fin 2) ℂ) x b y,
    (U * A) (fullCfg pos x b) y = ∑ b', u b b' * A (fullCfg pos x b') y

lemma OnAnc.one : OnAnc pos (1 : Op V) := by
  classical
  refine ⟨fun b b' => if b = b' then 1 else 0, fun A x b y => ?_⟩
  rw [Matrix.one_mul]
  simp

lemma OnAnc.mul {U U' : Op V} (h : OnAnc pos U) (h' : OnAnc pos U') : OnAnc pos (U * U') := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  refine ⟨fun b b' => ∑ d, u b d * u' d b', fun A x b y => ?_⟩
  rw [Matrix.mul_assoc, hu]
  simp only [hu', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma OnAnc.hada {v : V} (hv : ∀ q, pos q ≠ v) : OnAnc pos (hM v) := by
  classical
  refine ⟨fun b b' => ∑ t : Fin 2, if b' = Function.update b ⟨v, hv⟩ t then IntrinsicCost.hada (b ⟨v, hv⟩) t else 0, fun A x b y => ?_⟩
  have h1 : ∀ t, Function.update (fullCfg pos x b) v t = fullCfg pos x (Function.update b ⟨v, hv⟩ t) := by
    intro t
    funext w
    by_cases hw : ∃ q, pos q = w
    · obtain ⟨q, rfl⟩ := hw
      rw [Function.update_of_ne (hv q), fullCfg_data, fullCfg_data]
    · push Not at hw
      have e1 : fullCfg pos x (Function.update b ⟨v, hv⟩ t) w = Function.update b ⟨v, hv⟩ t ⟨w, hw⟩ := fullCfg_anc pos x _ ⟨w, hw⟩
      rw [e1]
      by_cases hvw : w = v
      · subst hvw
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hvw, Function.update_of_ne fun h' => hvw (congrArg Subtype.val h')]
        exact fullCfg_anc pos x b ⟨w, hw⟩
  rw [act_h]
  have e2 : fullCfg pos x b v = b ⟨v, hv⟩ := fullCfg_anc pos x b ⟨v, hv⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h1, e2, Finset.sum_eq_single (Function.update b ⟨v, hv⟩ t)]
  · rw [if_pos rfl]
  · intro b' _ hb'
    rw [if_neg hb', zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

lemma OnAnc.hProd : ∀ {vs : List V}, (∀ v ∈ vs, ∀ q, pos q ≠ v) → OnAnc pos (Explicit.hProd vs)
  | [], _ => OnAnc.one
  | v :: vs, h => by
    rw [hProd_cons]
    exact (OnAnc.hada (h v List.mem_cons_self)).mul (OnAnc.hProd fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- Operators on discarded qubits before the end do not change the measured checks. -/
theorem exact_of_covers {C : PauliList D} (hC : C.Commuting) {U : Op V} (hU : OnAnc pos U) {T' T : GTree V (HwLocal G) (Fin C.r → ZMod 2)}
    (h : Covers U T' T) (hex : (zeroStart pos T).IsExact C) : (zeroStart pos T').IsExact C := by
  obtain ⟨u, hu⟩ := hU
  refine exact_of_prop C hC _ fun β' => ?_
  obtain ⟨β, h1, h2⟩ := h β'.2.1
  choose z hz using fun b' : Anc pos → Fin 2 => CheckP10.t35_K_prop C hC _ hex (β'.1, β, b')
  refine ⟨∑ b', u β'.2.2 b' * z b', ?_⟩
  ext x y
  have h3 : (zeroStart pos T').K β' x y = ∑ b', u β'.2.2 b' * (zeroStart pos T).K (β'.1, β, b') x y := by
    rw [zeroStart_K, h1, Matrix.mul_assoc, hu]
    exact Finset.sum_congr rfl fun b' _ => by rw [zeroStart_K]
  have h4 : ∀ b', (zeroStart pos T).K (β'.1, β, b') x y = z b' * C.proj ((zeroStart pos T').report β') x y := by
    intro b'
    have h5 : (zeroStart pos T).report (β'.1, β, b') = (zeroStart pos T').report β' := h2.symm
    rw [hz b', h5]
    rfl
  rw [h3]
  change _ = (∑ b', u β'.2.2 b' * z b') * C.proj ((zeroStart pos T').report β') x y
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b' _ => by rw [h4, mul_assoc]

/-- **Exactness with explicit Hadamard gates.**  The qubits that the program measures at the end are not data qubits. -/
theorem hadamard_exact {C : PauliList D} (hC : C.Commuting) (rep : (ℕ → ZMod 2) → Fin C.r → ZMod 2) {pre meas : List Gate} {mid : List (List Gate)}
    (hpre : LayerValid G dec pre) (hmid : ∀ l ∈ mid, LayerValid G dec l) (hmeas : LayerValid G dec meas)
    (h : ∀ l ∈ pre :: (mid ++ [meas]), LayerValid G dec l) (hp : ∀ g ∈ pre, ∃ x v, g = .prep x v) (hm : ∀ g ∈ meas, ∃ x v r, g = .m1 x v r)
    (hd : ∀ v ∈ hSites dec meas, ∀ q, pos q ≠ v) (hex : (zeroStart pos (progTree G dec rep (pre :: (mid ++ [meas])) h 0)).IsExact C) :
    (zeroStart pos (hTree rep pre mid meas hpre hmid hmeas)).IsExact C :=
  exact_of_covers hC (OnAnc.hProd hd) (hTree_covers rep hpre hmid hmeas h hp hm) hex

end Discarded

/-! ### Layer counts -/

lemma before_layers {E : (ℕ → ZMod 2) → GTree V (HwLocal G) R} {n : ℕ} (hE : ∀ ρ (β : (E ρ).Traj), (E ρ).layers β = n) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2) (β : (before G dec E P hP ρ).Traj),
      (before G dec E P hP ρ).layers β = (P.countP fun l => !l.isEmpty) + n
  | [], _, ρ, β => (hE ρ β).trans (Nat.zero_add n).symm
  | l :: P, hP, ρ, ⟨o, _, β⟩ => by
    have ih := before_layers hE P (fun l' hl => hP l' (List.mem_cons_of_mem _ hl)) (record l (fun i => (o i).val) ρ) β
    change (if 0 < l.length then 1 else 0) + (before G dec E P _ _).layers β = _
    rw [ih, List.countP_cons]
    cases l with
    | nil => simp
    | cons g l => simp; omega

lemma before_layersWith (Q : QOp V → Prop) (f : Gate → Bool)
    (hQ : ∀ (g : Gate) (ρ : ℕ → ZMod 2), g.Legal G dec → (Q (gateOp dec ρ g) ↔ f g = true)) {E : (ℕ → ZMod 2) → GTree V (HwLocal G) R} {n : ℕ}
    (hE : ∀ ρ (β : (E ρ).Traj), (E ρ).layersWith Q β = n) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2) (β : (before G dec E P hP ρ).Traj),
      (before G dec E P hP ρ).layersWith Q β = (P.countP fun l => l.any f) + n
  | [], _, ρ, β => (hE ρ β).trans (Nat.zero_add n).symm
  | l :: P, hP, ρ, ⟨o, _, β⟩ => by
    classical
    have ih := before_layersWith Q f hQ hE P (fun l' hl => hP l' (List.mem_cons_of_mem _ hl)) (record l (fun i => (o i).val) ρ) β
    have hl := hP l List.mem_cons_self
    change (if ∃ i : Fin l.length, Q (gateOp dec ρ (l.get i)) then 1 else 0) + (before G dec E P _ _).layersWith Q β = _
    rw [ih, List.countP_cons]
    have h1 : (∃ i : Fin l.length, Q (gateOp dec ρ (l.get i))) ↔ l.any f = true := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨l.get i, List.get_mem l i, (hQ _ _ (hl.legal _ (List.get_mem l i))).mp hi⟩
      · rintro ⟨g, hg, hfg⟩
        obtain ⟨i, rfl⟩ := List.get_of_mem hg
        exact ⟨i, (hQ _ _ (hl.legal _ hg)).mpr hfg⟩
    rw [if_congr h1 rfl rfl]
    omega

lemma before_allPrims (Q : QOp V → Prop) {E : (ℕ → ZMod 2) → GTree V (HwLocal G) R} (hE : ∀ ρ, (E ρ).AllPrims Q) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (_ : ∀ l ∈ P, ∀ g ∈ l, ∀ ρ, Q (gateOp dec ρ g)) (ρ : ℕ → ZMod 2),
      (before G dec E P hP ρ).AllPrims Q
  | [], _, _, ρ => hE ρ
  | l :: P, _, h, ρ => ⟨fun i => h l List.mem_cons_self _ (List.get_mem l i) ρ, fun _ =>
      before_allPrims Q hE P _ (fun l' hl => h l' (List.mem_cons_of_mem _ hl)) _⟩

lemma before_preparedFirst {E : (ℕ → ZMod 2) → GTree V (HwLocal G) R} (hE : ∀ ρ S, PreparedFirst (E ρ) S) :
    ∀ (P : List (List Gate)) (hP : ∀ l ∈ P, LayerValid G dec l) (ρ : ℕ → ZMod 2) (S : Finset V), Prepared dec P S →
      PreparedFirst (before G dec E P hP ρ) S
  | [], _, ρ, S, _ => hE ρ S
  | l :: P, hl, ρ, S, h => by
    classical
    refine ⟨fun (i : Fin l.length) hi => ?_, fun o => ?_⟩
    · have h1 := (hl l List.mem_cons_self).legal _ (List.get_mem l i)
      have h2 := (h1.isTwo_iff ρ).mp hi
      change (gateOp dec ρ (l.get i)).sites ⊆ S
      rw [gateOp_sites]
      exact h.1 _ (List.get_mem l i) h2
    · refine preparedFirst_mono _ ?_ (before_preparedFirst hE P _ _ _ h.2)
      refine Finset.union_subset_union_right fun v hv => ?_
      obtain ⟨x, a, h1, h2⟩ := mem_prepSites hv
      obtain ⟨i, hi⟩ := List.get_of_mem h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, ?_⟩
      · change (gateOp dec ρ (l.get i)).sites = {v}
        rw [hi, ← h2]
        rfl
      · change IsPreparation (gateOp dec ρ (l.get i))
        rw [hi]
        exact prepOp_isPreparation x (dec a)

/-- A Hadamard gate acts on one qubit. -/
lemma hOp_card (v : V) : (hOp v).sites.card = 1 := Finset.card_singleton v

lemma not_two_of_card {p : QOp V} (h : p.sites.card = 1) : ¬ p.IsTwoQubit ∧ ¬ p.IsCNOT := by
  have h1 : ¬ p.IsTwoQubit := fun h2 => by
    have h3 : p.sites.card = 2 := h2
    omega
  exact ⟨h1, fun h2 => h1 h2.1⟩

lemma readZ_layers (rep : (ℕ → ZMod 2) → R) {meas : List Gate} (h : LayerValid G dec meas) (h1 : hSites dec meas ≠ []) (h2 : meas ≠ []) (ρ : ℕ → ZMod 2)
    (β : (readZ rep meas h ρ).Traj) : (readZ rep meas h ρ).layers β = 2 := by
  obtain ⟨o, a, o', a', u⟩ := β
  change (if 0 < (hSites dec meas).length then 1 else 0) + ((if 0 < (meas.map toZ).length then 1 else 0) + 0) = 2
  rw [if_pos (List.length_pos_iff.mpr h1), if_pos (by rw [List.length_map]; exact List.length_pos_iff.mpr h2)]

lemma toZ_card {ρ : ℕ → ZMod 2} {l : List Gate} (hl : (∀ g ∈ l, ∃ x v, g = .prep x v) ∨ ∀ g ∈ l, ∃ x v r, g = .m1 x v r) (i : Fin (l.map toZ).length) :
    (gateOp dec ρ ((l.map toZ).get i)).sites.card = 1 := by
  obtain ⟨g, hg, hg'⟩ := List.mem_map.mp (List.get_mem (l.map toZ) i)
  rw [← hg']
  rcases hl with hl | hl
  · obtain ⟨x, v, rfl⟩ := hl g hg
    exact Finset.card_singleton _
  · obtain ⟨x, v, r, rfl⟩ := hl g hg
    exact Finset.card_singleton _

lemma readZ_layersWith (rep : (ℕ → ZMod 2) → R) {meas : List Gate} (h : LayerValid G dec meas) (hm : ∀ g ∈ meas, ∃ x v r, g = .m1 x v r)
    {Q : QOp V → Prop} (hQ : ∀ p : QOp V, p.sites.card = 1 → ¬ Q p) (ρ : ℕ → ZMod 2) (β : (readZ rep meas h ρ).Traj) :
    (readZ rep meas h ρ).layersWith Q β = 0 := by
  classical
  obtain ⟨o, a, o', a', u⟩ := β
  change (if ∃ i : Fin (hSites dec meas).length, Q (hOp ((hSites dec meas).get i)) then 1 else 0) +
    ((if ∃ i : Fin (meas.map toZ).length, Q (gateOp dec ρ ((meas.map toZ).get i)) then 1 else 0) + 0) = 0
  rw [if_neg fun ⟨i, hi⟩ => hQ _ (hOp_card _) hi, if_neg fun ⟨i, hi⟩ => hQ _ (toZ_card (Or.inr hm) i) hi]

lemma readZ_allPrims (rep : (ℕ → ZMod 2) → R) {meas : List Gate} (h : LayerValid G dec meas) {Q : QOp V → Prop} (h1 : ∀ v, Q (hOp v))
    (h2 : ∀ ρ, ∀ i : Fin (meas.map toZ).length, Q (gateOp dec ρ ((meas.map toZ).get i))) (ρ : ℕ → ZMod 2) : (readZ rep meas h ρ).AllPrims Q :=
  ⟨fun _ => h1 _, fun _ => ⟨fun i => h2 ρ i, fun _ => trivial⟩⟩

lemma readZ_prepared (rep : (ℕ → ZMod 2) → R) {meas : List Gate} (h : LayerValid G dec meas) (hm : ∀ g ∈ meas, ∃ x v r, g = .m1 x v r)
    (ρ : ℕ → ZMod 2) (S : Finset V) : PreparedFirst (readZ rep meas h ρ) S :=
  ⟨fun _ hi => absurd hi (not_two_of_card (hOp_card _)).1, fun _ =>
    ⟨fun i hi => absurd hi (not_two_of_card (toZ_card (Or.inr hm) i)).1, fun _ => trivial⟩⟩

section Counts

variable {D : Type} [Fintype D] [DecidableEq D] {pos : D ↪ V}

/-- **Layer counts with explicit Hadamard gates.**  If the layers between the first and the last one consist of CNOT gates, and some qubit is prepared
in `|+⟩` and some qubit is measured in the `X` basis, then all operations are preparations of `|0⟩`, Hadamard gates, CNOT gates and measurements of `Z`;
the numbers of layers with CNOT gates and with two-qubit gates are those of the program, and four more layers surround them. -/
theorem hadamard_counts (rep : (ℕ → ZMod 2) → R) {pre meas : List Gate} {mid : List (List Gate)} (hpre : LayerValid G dec pre)
    (hmid : ∀ l ∈ mid, LayerValid G dec l) (hmeas : LayerValid G dec meas) (hp : ∀ g ∈ pre, ∃ x v, g = .prep x v)
    (hm : ∀ g ∈ meas, ∃ x v r, g = .m1 x v r) (hc : ∀ l ∈ mid, ∀ g ∈ l, g.isCx = true) (h1 : hSites dec pre ≠ []) (h2 : hSites dec meas ≠ [])
    (hprep : Prepared dec mid (Finset.univ.map pos ∪ prepSites dec pre)) :
    let c := zeroStart pos (hTree rep pre mid meas hpre hmid hmeas)
    c.AllPrims BasicGate ∧ CountsPreparation c ∧ c.worstLayersWith QOp.IsCNOT = (mid.countP fun l => l.any Gate.isCx) ∧
      c.T2 = (mid.countP fun l => l.any Gate.isTwo) ∧ c.depth = (mid.countP fun l => !l.isEmpty) + 4 := by
  intro c
  have hne : ∀ {l : List Gate}, hSites dec l ≠ [] → l ≠ [] := by
    rintro l h rfl
    exact h rfl
  obtain ⟨β₀, hβ₀⟩ := exists_K_ne_zero c
  have hsup : ∀ (f : c.FTraj → ℕ) (m : ℕ), (∀ β, f β = m) → (Finset.univ.filter fun β => c.K β ≠ 0).sup f = m := by
    intro f m hf
    refine le_antisymm (Finset.sup_le fun β _ => (hf β).le) ?_
    rw [← hf β₀]
    exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀⟩)
  have hbasicP : ∀ ρ, ∀ i : Fin (pre.map toZ).length, BasicGate (gateOp dec ρ ((pre.map toZ).get i)) := by
    intro ρ i
    obtain ⟨g, hg, hg'⟩ := List.mem_map.mp (List.get_mem (pre.map toZ) i)
    rw [← hg']
    obtain ⟨x, v, rfl⟩ := hp g hg
    exact Or.inl ⟨dec v, rfl⟩
  have hbasicM : ∀ ρ, ∀ i : Fin (meas.map toZ).length, BasicGate (gateOp dec ρ ((meas.map toZ).get i)) := by
    intro ρ i
    obtain ⟨g, hg, hg'⟩ := List.mem_map.mp (List.get_mem (meas.map toZ) i)
    rw [← hg']
    obtain ⟨x, v, r, rfl⟩ := hm g hg
    exact Or.inr (Or.inr (Or.inr ⟨dec v, rfl⟩))
  have hbasicC : ∀ l ∈ mid, ∀ g ∈ l, ∀ ρ, BasicGate (gateOp dec ρ g) := by
    intro l hl g hg ρ
    exact Or.inr (Or.inr (Or.inl (((hmid l hl).legal g hg).isCx_iff ρ |>.mpr (hc l hl g hg))))
  have hwith : ∀ (Q : QOp V → Prop) (f : Gate → Bool), (∀ p : QOp V, p.sites.card = 1 → ¬ Q p) →
      (∀ (g : Gate) (ρ : ℕ → ZMod 2), g.Legal G dec → (Q (gateOp dec ρ g) ↔ f g = true)) → ∀ β : c.tree.Traj,
        c.tree.layersWith Q β = mid.countP fun l => l.any f := by
    classical
    rintro Q f hQ1 hQ ⟨o, a, o₁, a₁, β⟩
    change (if ∃ i : Fin (pre.map toZ).length, Q (gateOp dec 0 ((pre.map toZ).get i)) then 1 else 0) +
      ((if ∃ i : Fin (hSites dec pre).length, Q (hOp ((hSites dec pre).get i)) then 1 else 0) +
        (before G dec (readZ rep meas hmeas) mid hmid 0).layersWith Q β) = _
    rw [if_neg fun ⟨i, hi⟩ => hQ1 _ (toZ_card (Or.inl hp) i) hi, if_neg fun ⟨i, hi⟩ => hQ1 _ (hOp_card _) hi,
      before_layersWith Q f hQ (readZ_layersWith rep hmeas hm hQ1) mid hmid 0 β]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => hbasicP 0 i, fun _ => ⟨fun i => Or.inr (Or.inl ⟨_, rfl⟩), fun _ => ?_⟩⟩
    exact before_allPrims BasicGate (readZ_allPrims rep hmeas (fun v => Or.inr (Or.inl ⟨v, rfl⟩)) hbasicM) mid hmid hbasicC 0
  · classical
    refine ⟨fun i hi => absurd hi (not_two_of_card (toZ_card (Or.inl hp) i)).1, fun o => ?_⟩
    refine ⟨fun i hi => absurd hi (not_two_of_card (hOp_card _)).1, fun o' => ?_⟩
    refine preparedFirst_mono _ ?_ (before_preparedFirst (readZ_prepared rep hmeas hm) mid hmid 0 _ hprep)
    refine (Finset.union_subset_union_right fun v hv => ?_).trans Finset.subset_union_left
    obtain ⟨x, a, h3, h4⟩ := mem_prepSites hv
    obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_map.mpr ⟨_, h3, rfl⟩ : toZ (.prep x a) ∈ pre.map toZ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_, ?_⟩
    · change (gateOp dec 0 ((pre.map toZ).get i)).sites = {v}
      rw [hi, ← h4]
      rfl
    · change IsPreparation (gateOp dec 0 ((pre.map toZ).get i))
      rw [hi]
      exact prepOp_isPreparation false (dec a)
  · unfold HwCircuit.worstLayersWith
    convert hsup (fun β => c.tree.layersWith QOp.IsCNOT β.2.1) _ fun β => ?_
    exact hwith _ _ (fun p hp => (not_two_of_card hp).2) (fun g ρ hg => hg.isCx_iff ρ) β.2.1
  · unfold HwCircuit.T2 HwCircuit.worstLayersWith
    convert hsup (fun β => c.tree.layersWith QOp.IsTwoQubit β.2.1) _ fun β => ?_
    exact hwith _ _ (fun p hp => (not_two_of_card hp).1) (fun g ρ hg => hg.isTwo_iff ρ) β.2.1
  · unfold HwCircuit.depth
    convert hsup (fun β => c.tree.layers β.2.1) _ fun β => ?_
    obtain ⟨k, ⟨o, a, o₁, a₁, β⟩, b⟩ := β
    change (if 0 < (pre.map toZ).length then 1 else 0) + ((if 0 < (hSites dec pre).length then 1 else 0) +
      (before G dec (readZ rep meas hmeas) mid hmid 0).layers β) = _
    rw [if_pos (List.length_pos_iff.mpr h1), if_pos (by rw [List.length_map]; exact List.length_pos_iff.mpr (hne h1)),
      before_layers (fun ρ β => readZ_layers rep hmeas h2 (hne h2) ρ β) mid hmid 0 β]
    omega

end Counts

end Gates

/-! ### Interleaved schedules -/

section Balanced

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V} {r T : ℕ}
  {H : Fin r → D → ZMod 2}

/-- **Interleaved schedules with explicit Hadamard gates.**  A schedule with `T` nonempty layers and even overlaps, for commuting checks with at least
one `X` check, gives an exact circuit that only prepares `|0⟩`, only measures `Z`, and has `T` layers of CNOT gates and depth `T + 4`: direct
preparation and readout in the basis of the check save two layers. -/
theorem balanced_hadamard (S : Schedule H T) (kind : Fin r → Bool) (E : CheckSites G pos H) {N : ℕ} (cd : Coding V N) (σ : Fin r → ZMod 2)
    (hC : (cssCode kind H σ).Commuting) (hb : S.Balanced kind) (hX : ∃ j, kind j = false) (hT : ∀ t : Fin T, ∃ j q, H j q ≠ 0 ∧ S.time j q = t) :
    ∃ c : HwCircuit G pos (Fin (cssCode kind H σ).r → ZMod 2), c.IsExact (cssCode kind H σ) ∧ c.AllPrims BasicGate ∧ CountsPreparation c ∧
      c.worstLayersWith QOp.IsCNOT = T ∧ c.T2 = T ∧ c.depth = T + 4 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hX
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) j₀.2
  have hpre := prepL_valid kind E cd
  have hmeas := measL_valid kind E cd
  have hmid : ∀ l ∈ S.cxLayers kind E cd, LayerValid G cd.dec l := fun l hl => by
    obtain ⟨t, -, rfl⟩ := S.cxLayers_mem kind E cd hl
    exact cxL_valid S kind E cd t
  have hp : ∀ g ∈ prepL kind E cd (List.finRange r), ∃ x v, g = .prep x v := fun g hg => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨_, _, rfl⟩
  have hm : ∀ g ∈ measL kind E cd (List.finRange r), ∃ x v k, g = .m1 x v k := fun g hg => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨_, _, _, rfl⟩
  have hc : ∀ l ∈ S.cxLayers kind E cd, ∀ g ∈ l, g.isCx = true := fun l hl g hg => by
    obtain ⟨t, -, rfl⟩ := S.cxLayers_mem kind E cd hl
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
    rfl
  have h1 : hSites cd.dec (prepL kind E cd (List.finRange r)) ≠ [] := by
    refine List.ne_nil_of_mem (a := cd.dec (cd.enc (E.anc j₀))) (List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩, ?_⟩)
    rw [hj₀]
    rfl
  have h2 : hSites cd.dec (measL kind E cd (List.finRange r)) ≠ [] := by
    refine List.ne_nil_of_mem (a := cd.dec (cd.enc (E.anc j₀))) (List.mem_filterMap.mpr ⟨_, List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩, ?_⟩)
    rw [hj₀]
    rfl
  have hd : ∀ v ∈ hSites cd.dec (measL kind E cd (List.finRange r)), ∀ q, pos q ≠ v := by
    intro v hv q
    obtain ⟨g, hg, hv'⟩ := List.mem_filterMap.mp hv
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    have h3 : v ∈ ({cd.dec (cd.enc (E.anc j))} : Finset V) := hSite_mem hv'
    rw [Finset.mem_singleton.mp h3, cd.dec_enc]
    exact E.anc_ne j q
  have hprep : Prepared cd.dec (S.cxLayers kind E cd) (Finset.univ.map pos ∪ prepSites cd.dec (prepL kind E cd (List.finRange r))) := by
    have h3 : ∀ (P P' : List (List Gate)) (U : Finset V), Prepared cd.dec (P ++ P') U → Prepared cd.dec P U := by
      intro P P'
      induction P with
      | nil => intro _ _; exact trivial
      | cons l P ih => intro U h; exact ⟨h.1, ih _ h.2⟩
    exact h3 _ _ _ (S.prog_prepared kind E cd).2
  have hex := S.exact_of_balanced kind E cd σ hC hb
  have hcount : ∀ f : Gate → Bool, (∀ c t, f (.cx c t) = true) → ((S.cxLayers kind E cd).countP fun l => l.any f) = T := by
    intro f hf
    rw [List.countP_congr fun l hl => by rw [S.cxLayers_any kind E cd f hf l hl], S.cxLayers_count kind E cd,
      Finset.filter_true_of_mem fun t _ => ?_, Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, q, h4, h5⟩ := hT t
    exact ⟨(j, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, by rw [h5]⟩⟩
  have hcount' : ((S.cxLayers kind E cd).countP fun l => !l.isEmpty) = T := by
    refine (List.countP_congr fun l hl => ?_).trans (hcount Gate.isCx fun _ _ => rfl)
    rw [S.cxLayers_any kind E cd _ (fun _ _ => rfl) l hl]
  obtain ⟨h3, h4, h5, h6, h7⟩ := hadamard_counts (pos := pos) (fun ρ (j : Fin r) => ρ j.val + σ j) hpre hmid hmeas hp hm hc h1 h2 hprep
  refine ⟨_, hadamard_exact hC (fun ρ (j : Fin r) => ρ j.val + σ j) hpre hmid hmeas (S.prog_valid kind E cd) hp hm hd hex, h3, h4, ?_, ?_, ?_⟩
  · exact h5.trans (hcount _ fun _ _ => rfl)
  · exact h6.trans (hcount _ fun _ _ => rfl)
  · exact h7.trans (by rw [hcount'])

end Balanced

/-! ### Surface codes -/

/-- **The rotated patch with explicit Hadamard gates**: four layers of CNOT gates and depth eight, instead of depth six with direct preparation and
readout in the basis of each check (`patch_circuit`). -/
theorem patch_hadamard {h w : ℕ} (hh : 1 < h) (hw : 1 < w) (σ : Fin (Fintype.card (Cell h w)) → ZMod 2) :
    ∃ c : HwCircuit (tanner (patch h w σ)) (tannerPos (patch h w σ)) (Fin (patch h w σ).r → ZMod 2),
      c.IsExact (patch h w σ) ∧ c.AllPrims BasicGate ∧ CountsPreparation c ∧ c.worstLayersWith QOp.IsCNOT = 4 ∧ c.T2 = 4 ∧ c.depth = 8 := by
  have hne : Nonempty (Fin h × Fin w) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hT : ∀ t : Fin 4, ∃ j q, patchRow h w j q ≠ 0 ∧ (patchSchedule h w).time j q = t := by
    intro t
    have h0 : Kept h w 1 1 := Or.inl ⟨one_pos, hh, one_pos, hw⟩
    let a : Fin (Fintype.card (Cell h w)) := (patchCell h w).symm ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), h0⟩
    have ha : (patchCell h w a).1 = (⟨1, by omega⟩, ⟨1, by omega⟩) := congrArg Subtype.val ((patchCell h w).apply_symm_apply _)
    have ht := t.2
    have hd : patchRow h w a (⟨(t : ℕ) / 2, by omega⟩, ⟨(t : ℕ) % 2, by omega⟩) ≠ 0 := by
      rw [patchRow_ne_zero, ha]
      dsimp only
      omega
    refine ⟨a, _, hd, Fin.ext ?_⟩
    change (patchTime _ _ : ℕ) = _
    rw [patchTime_val hd, ha]
    dsimp only
    omega
  have hX : ∃ j, patchKind h w j = false := by
    have h0 : Kept h w 0 1 := Or.inr (Or.inl ⟨Or.inl rfl, one_pos, hw, rfl⟩)
    refine ⟨(patchCell h w).symm ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), h0⟩, ?_⟩
    unfold patchKind
    rw [Equiv.apply_symm_apply]
    exact decide_eq_false (show ¬ (0 + 1) % 2 = 0 by decide)
  exact balanced_hadamard (patchSchedule h w) (patchKind h w) (tannerSites (patchKind h w) (patchRow h w) σ) (codingOf _) σ (patch_commuting σ)
    (patch_balanced h w) hX hT

/-- The gate joins check `j` and data qubit `q`. -/
def joins (n j q : ℕ) : Gate → Bool
  | .cx c t => (Nat.beq c (n + j) && Nat.beq t q) || (Nat.beq c q && Nat.beq t (n + j))
  | _ => false

/-- The layer of CNOT gates in which the archived program has the gate of check `j` and data qubit `q`. -/
def layerIn (n : ℕ) (P : List (List Gate)) (j q : ℕ) : Fin 4 := Fin.ofNat 4 ((P.tail).findIdx fun l => l.any (joins n j q))

/-- The CNOT gate of check `j` and data qubit `q`: the check qubit is the control for an `X` check and the target for a `Z` check. -/
def isGate (n : ℕ) (hx : List ℕ) (j q : ℕ) : Gate → Bool
  | .cx c t => bif Nat.beq (hx.getD j 0) 0 then Nat.beq c q && Nat.beq t (n + j) else Nat.beq c (n + j) && Nat.beq t q
  | _ => false

/-- The archived circuit of the `[[9,1,3]]` code as a schedule. -/
def schedule3 : Schedule (maskRow Surface3.hx Surface3.hz 9 8) 4 where
  time := fun j q => layerIn 9 Surface3.prog j q
  check_inj := by decide +kernel
  data_inj := by decide +kernel

/-- The archived circuit of the `[[25,1,5]]` code as a schedule. -/
def schedule5 : Schedule (maskRow Surface5.hx Surface5.hz 25 24) 4 where
  time := fun j q => layerIn 25 Surface5.prog j q
  check_inj := by decide +kernel
  data_inj := by decide +kernel

/-- The schedules have the gates of the archived circuits in the same layers, and the archived circuits have no other CNOT gates. -/
lemma archived_gates :
    ((∀ (j : Fin 8) (q : Fin 9), maskRow Surface3.hx Surface3.hz 9 8 j q ≠ 0 →
        (Surface3.prog.getD ((schedule3.time j q : ℕ) + 1) []).any (isGate 9 Surface3.hx j q) = true) ∧
      (Finset.univ.filter fun p : Fin 8 × Fin 9 => maskRow Surface3.hx Surface3.hz 9 8 p.1 p.2 ≠ 0).card =
        (Surface3.prog.map fun l => l.countP Gate.isCx).sum) ∧
    (∀ (j : Fin 24) (q : Fin 25), maskRow Surface5.hx Surface5.hz 25 24 j q ≠ 0 →
        (Surface5.prog.getD ((schedule5.time j q : ℕ) + 1) []).any (isGate 25 Surface5.hx j q) = true) ∧
      (Finset.univ.filter fun p : Fin 24 × Fin 25 => maskRow Surface5.hx Surface5.hz 25 24 p.1 p.2 ≠ 0).card =
        (Surface5.prog.map fun l => l.countP Gate.isCx).sum := by
  decide +kernel

lemma balanced3 : schedule3.Balanced (maskKind Surface3.hx 8) := by
  unfold Schedule.Balanced Schedule.early
  decide +kernel

lemma balanced5 : schedule5.Balanced (maskKind Surface5.hx 24) := by
  unfold Schedule.Balanced Schedule.early
  decide +kernel

/-- **The archived circuits of the surface codes with explicit Hadamard gates.**  With the CNOT gates of the archived circuits, the preparation of `|0⟩`,
the measurement of `Z` and two layers of Hadamard gates, the extraction circuits of the `[[9,1,3]]` and the `[[25,1,5]]` codes on their Tanner graphs
have depth eight. -/
theorem surface_hadamard :
    (∀ σ : Fin 8 → ZMod 2, ∃ c : HwCircuit (tanner (maskCode 9 8 Surface3.hx Surface3.hz σ)) (tannerPos (maskCode 9 8 Surface3.hx Surface3.hz σ))
        (Fin (maskCode 9 8 Surface3.hx Surface3.hz σ).r → ZMod 2),
      c.IsExact (maskCode 9 8 Surface3.hx Surface3.hz σ) ∧ c.AllPrims BasicGate ∧ CountsPreparation c ∧ c.worstLayersWith QOp.IsCNOT = 4 ∧ c.T2 = 4 ∧
        c.depth = 8) ∧
    ∀ σ : Fin 24 → ZMod 2, ∃ c : HwCircuit (tanner (maskCode 25 24 Surface5.hx Surface5.hz σ)) (tannerPos (maskCode 25 24 Surface5.hx Surface5.hz σ))
        (Fin (maskCode 25 24 Surface5.hx Surface5.hz σ).r → ZMod 2),
      c.IsExact (maskCode 25 24 Surface5.hx Surface5.hz σ) ∧ c.AllPrims BasicGate ∧ CountsPreparation c ∧ c.worstLayersWith QOp.IsCNOT = 4 ∧ c.T2 = 4 ∧
        c.depth = 8 := by
  constructor
  · intro σ
    exact balanced_hadamard schedule3 (maskKind Surface3.hx 8) (tannerSites (maskKind Surface3.hx 8) (maskRow Surface3.hx Surface3.hz 9 8) σ)
      (codingOf _) σ (Surface3.row σ).commuting balanced3 (by decide +kernel) (by decide +kernel)
  · intro σ
    exact balanced_hadamard schedule5 (maskKind Surface5.hx 24) (tannerSites (maskKind Surface5.hx 24) (maskRow Surface5.hx Surface5.hz 25 24) σ)
      (codingOf _) σ (Surface5.row σ).commuting balanced5 (by decide +kernel) (by decide +kernel)

end C3.Explicit
