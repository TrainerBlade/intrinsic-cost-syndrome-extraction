import C3.New.PlaneSums

/-!
# The surface code on a square with a square hole

The code of Appendix C 2 for every `L ≥ 1`: the retained faces are the unit squares of `[0, 3L]²` outside the central
square of side `L`.  Data qubits are the edges `(0, i, j)` from `(i, j)` to `(i + 1, j)` and `(1, i, j)` from `(i, j)` to
`(i, j + 1)`.

* `cq`, `cv`, `cf`: integer coordinates of edges, vertices and faces, with `hor_iff`, `ver_iff`, `vert_iff`, `face_iff`.
* `annulus L`: the code as a `BlockCode`; every edge has one black end, the checks have weight at most four, vertex and face
  checks commute, and the retained checks are independent.
* `card_annQ`, `card_annV`, `card_annF`, `card_retained`: `16 L² + 8 L` edges, `8 L² + 8 L` vertices, `8 L²` faces.
* `loop`, `dpath`: `L + 1` disjoint loops around the hole and `L + 1` disjoint paths of dual edges from the hole to the
  outside.  `loop_move`, `path_move`: all loops, and all paths, have the same overlap with an operator that commutes with
  the face checks, or with the vertex checks.
* `annulus_X`, `annulus_Z`, `annulus_distance_ge`: the distance is at least `L + 1`.
-/

set_option linter.unusedSectionVars false

namespace C3.Annulus

open IntrinsicCutCost Matrix IntrinsicCost

section Coordinates

variable {L : ℕ}

/-- Coordinates of the data qubits. -/
def cq (q : AnnQ L) : Fin 2 × ℤ × ℤ := (q.1.1, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ))

/-- Coordinates of the vertices. -/
def cv (v : AnnV L) : ℤ × ℤ := (((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ))

/-- Coordinates of the faces. -/
def cf (f : AnnF L) : ℤ × ℤ := (((f.1.1 : ℕ) : ℤ), ((f.1.2 : ℕ) : ℤ))

lemma cq_inj : Function.Injective (cq (L := L)) := by
  rintro ⟨⟨o, i, j⟩, h⟩ ⟨⟨o', i', j'⟩, h'⟩ he
  have h1 : (o, ((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) = (o', ((i' : ℕ) : ℤ), ((j' : ℕ) : ℤ)) := he
  rw [Prod.mk.injEq, Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj, ← Fin.ext_iff, ← Fin.ext_iff] at h1
  obtain ⟨rfl, rfl, rfl⟩ := h1
  rfl

lemma cv_inj : Function.Injective (cv (L := L)) := by
  rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ he
  have h1 : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) = (((i' : ℕ) : ℤ), ((j' : ℕ) : ℤ)) := he
  rw [Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj, ← Fin.ext_iff, ← Fin.ext_iff] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

lemma cf_inj : Function.Injective (cf (L := L)) := by
  rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ he
  have h1 : (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) = (((i' : ℕ) : ℤ), ((j' : ℕ) : ℤ)) := he
  rw [Prod.mk.injEq, Nat.cast_inj, Nat.cast_inj, ← Fin.ext_iff, ← Fin.ext_iff] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

/-- The horizontal edges of the patch. -/
def HorE (L : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i < 3 * L ∧ 0 ≤ j ∧ j ≤ 3 * L ∧ ¬ (L ≤ i ∧ i < 2 * L ∧ L < j ∧ j < 2 * L)

/-- The vertical edges of the patch. -/
def VerE (L : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i ≤ 3 * L ∧ 0 ≤ j ∧ j < 3 * L ∧ ¬ (L < i ∧ i < 2 * L ∧ L ≤ j ∧ j < 2 * L)

/-- The vertices of the patch. -/
def VertE (L : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i ≤ 3 * L ∧ 0 ≤ j ∧ j ≤ 3 * L ∧ ¬ (L < i ∧ i < 2 * L ∧ L < j ∧ j < 2 * L)

/-- The faces of the patch. -/
def FaceE (L : ℕ) (i j : ℤ) : Prop :=
  0 ≤ i ∧ i < 3 * L ∧ 0 ≤ j ∧ j < 3 * L ∧ ¬ (L ≤ i ∧ i < 2 * L ∧ L ≤ j ∧ j < 2 * L)

lemma annFace_iff {i j : ℕ} : annFace L i j = true ↔ i < 3 * L ∧ j < 3 * L ∧ ¬ (L ≤ i ∧ i < 2 * L ∧ L ≤ j ∧ j < 2 * L) := by
  unfold annFace
  exact decide_eq_true_iff

lemma hor_iff (hL : 1 ≤ L) (i j : ℤ) : HorE L i j ↔ ∃ q : AnnQ L, cq q = (0, i, j) := by
  have key : ∀ a b : Fin (3 * L + 1), annEdgeB L ((0 : Fin 2), a, b) = true ↔ HorE L ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
    intro a b
    have h1 : annEdgeB L ((0 : Fin 2), a, b) = (annFace L a b || (decide (1 ≤ (b : ℕ)) && annFace L a (b - 1))) := rfl
    rw [h1, Bool.or_eq_true, Bool.and_eq_true, annFace_iff, annFace_iff, decide_eq_true_iff]
    unfold HorE
    have := a.2
    have := b.2
    omega
  constructor
  · intro h
    have h2 := h
    unfold HorE at h2
    refine ⟨⟨((0 : Fin 2), ⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩), (key _ _).mpr ?_⟩, ?_⟩
    · change HorE L (i.toNat : ℤ) (j.toNat : ℤ)
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
      exact h
    · change ((0 : Fin 2), (i.toNat : ℤ), (j.toNat : ℤ)) = _
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
  · rintro ⟨⟨⟨o, a, b⟩, h⟩, he⟩
    have h1 : (o, ((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (0, i, j) := he
    rw [Prod.mk.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact (key a b).mp h

lemma ver_iff (hL : 1 ≤ L) (i j : ℤ) : VerE L i j ↔ ∃ q : AnnQ L, cq q = (1, i, j) := by
  have key : ∀ a b : Fin (3 * L + 1), annEdgeB L ((1 : Fin 2), a, b) = true ↔ VerE L ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
    intro a b
    have h1 : annEdgeB L ((1 : Fin 2), a, b) = (annFace L a b || (decide (1 ≤ (a : ℕ)) && annFace L (a - 1) b)) := rfl
    rw [h1, Bool.or_eq_true, Bool.and_eq_true, annFace_iff, annFace_iff, decide_eq_true_iff]
    unfold VerE
    have := a.2
    have := b.2
    omega
  constructor
  · intro h
    have h2 := h
    unfold VerE at h2
    refine ⟨⟨((1 : Fin 2), ⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩), (key _ _).mpr ?_⟩, ?_⟩
    · change VerE L (i.toNat : ℤ) (j.toNat : ℤ)
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
      exact h
    · change ((1 : Fin 2), (i.toNat : ℤ), (j.toNat : ℤ)) = _
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
  · rintro ⟨⟨⟨o, a, b⟩, h⟩, he⟩
    have h1 : (o, ((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (1, i, j) := he
    rw [Prod.mk.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact (key a b).mp h

lemma vert_iff (hL : 1 ≤ L) (i j : ℤ) : VertE L i j ↔ ∃ v : AnnV L, cv v = (i, j) := by
  have key : ∀ a b : Fin (3 * L + 1), annVertB L a b = true ↔ VertE L ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
    intro a b
    unfold annVertB
    simp only [Bool.or_eq_true, Bool.and_eq_true, annFace_iff, decide_eq_true_iff]
    unfold VertE
    have := a.2
    have := b.2
    omega
  constructor
  · intro h
    have h2 := h
    unfold VertE at h2
    refine ⟨⟨(⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩), (key _ _).mpr ?_⟩, ?_⟩
    · change VertE L (i.toNat : ℤ) (j.toNat : ℤ)
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
      exact h
    · change ((i.toNat : ℤ), (j.toNat : ℤ)) = _
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
  · rintro ⟨⟨⟨a, b⟩, h⟩, he⟩
    have h1 : (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (i, j) := he
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact (key a b).mp h

lemma face_iff (i j : ℤ) : FaceE L i j ↔ ∃ f : AnnF L, cf f = (i, j) := by
  have key : ∀ a b : Fin (3 * L), annFace L a b = true ↔ FaceE L ((a : ℕ) : ℤ) ((b : ℕ) : ℤ) := by
    intro a b
    rw [annFace_iff]
    unfold FaceE
    have := a.2
    have := b.2
    omega
  constructor
  · intro h
    have h2 := h
    unfold FaceE at h2
    refine ⟨⟨(⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩), (key _ _).mpr ?_⟩, ?_⟩
    · change FaceE L (i.toNat : ℤ) (j.toNat : ℤ)
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
      exact h
    · change ((i.toNat : ℤ), (j.toNat : ℤ)) = _
      rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
  · rintro ⟨⟨⟨a, b⟩, h⟩, he⟩
    have h1 : (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (i, j) := he
    rw [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact (key a b).mp h

/-- Every data qubit is a horizontal or a vertical edge. -/
lemma q_cases (hL : 1 ≤ L) (q : AnnQ L) : (∃ i j, HorE L i j ∧ cq q = (0, i, j)) ∨ ∃ i j, VerE L i j ∧ cq q = (1, i, j) := by
  rcases fin2_cases q.1.1 with h | h
  · refine Or.inl ⟨((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ), (hor_iff hL _ _).mpr ⟨q, ?_⟩, ?_⟩ <;>
      exact congrArg (fun o => (o, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ))) h
  · refine Or.inr ⟨((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ), (ver_iff hL _ _).mpr ⟨q, ?_⟩, ?_⟩ <;>
      exact congrArg (fun o => (o, ((q.1.2.1 : ℕ) : ℤ), ((q.1.2.2 : ℕ) : ℤ))) h

/-- The incidence of a vertex and an edge in the model. -/
lemma incident_star (v : AnnV L) (q : AnnQ L) [Decidable (annIncident (v.1.1 : ℕ) (v.1.2 : ℕ) q)] :
    (if annIncident (v.1.1 : ℕ) (v.1.2 : ℕ) q then (1 : ZMod 2) else 0) = vstar (cv v) (cq q) := by
  obtain ⟨⟨o, i, j⟩, h⟩ := q
  obtain ⟨⟨a, b⟩, h'⟩ := v
  rcases fin2_cases o with rfl | rfl
  · refine Eq.trans ?_ (vstar_hor _ _ _).symm
    have h1 : annIncident (L := L) (a : ℕ) (b : ℕ) ⟨((0 : Fin 2), i, j), h⟩ ↔ ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) + 1 = a ∧ (j : ℕ) = b) :=
      Iff.rfl
    rw [if_congr h1 rfl rfl]
    change _ = (if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) then (1 : ZMod 2) else 0) +
      if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ) + 1, ((j : ℕ) : ℤ)) then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | omega
  · refine Eq.trans ?_ (vstar_ver _ _ _).symm
    have h1 : annIncident (L := L) (a : ℕ) (b : ℕ) ⟨((1 : Fin 2), i, j), h⟩ ↔ ((i : ℕ) = a ∧ (j : ℕ) = b) ∨ ((i : ℕ) = a ∧ (j : ℕ) + 1 = b) :=
      Iff.rfl
    rw [if_congr h1 rfl rfl]
    change _ = (if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) then (1 : ZMod 2) else 0) +
      if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ) + 1) then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | omega

/-- The incidence of a face and an edge in the model. -/
lemma onFace_box (f : AnnF L) (q : AnnQ L) [Decidable (annOnFace (f.1.1 : ℕ) (f.1.2 : ℕ) q)] :
    (if annOnFace (f.1.1 : ℕ) (f.1.2 : ℕ) q then (1 : ZMod 2) else 0) = vbox (cf f) (cq q) := by
  obtain ⟨⟨o, i, j⟩, h⟩ := q
  obtain ⟨⟨a, b⟩, h'⟩ := f
  rcases fin2_cases o with rfl | rfl
  · refine Eq.trans ?_ (vbox_hor _ _ _).symm
    have h1 : annOnFace (L := L) (a : ℕ) (b : ℕ) ⟨((0 : Fin 2), i, j), h⟩ ↔ (i : ℕ) = a ∧ ((j : ℕ) = b ∨ (j : ℕ) = b + 1) := Iff.rfl
    rw [if_congr h1 rfl rfl]
    change _ = (if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) then (1 : ZMod 2) else 0) +
      if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ) - 1) then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | omega
  · refine Eq.trans ?_ (vbox_ver _ _ _).symm
    have h1 : annOnFace (L := L) (a : ℕ) (b : ℕ) ⟨((1 : Fin 2), i, j), h⟩ ↔ (j : ℕ) = b ∧ ((i : ℕ) = a ∨ (i : ℕ) = a + 1) := Iff.rfl
    rw [if_congr h1 rfl rfl]
    change _ = (if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ), ((j : ℕ) : ℤ)) then (1 : ZMod 2) else 0) +
      if (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) = (((i : ℕ) : ℤ) - 1, ((j : ℕ) : ℤ)) then 1 else 0
    simp only [Prod.mk.injEq]
    split_ifs <;> first | rfl | omega

/-! ### The ends of an edge -/

lemma isBlack_iff (v : AnnV L) : IsBlack v ↔ ((cv v).1 + (cv v).2) % 2 = 0 := by
  change ((v.1.1 : ℕ) + (v.1.2 : ℕ)) % 2 = 0 ↔ (((v.1.1 : ℕ) : ℤ) + ((v.1.2 : ℕ) : ℤ)) % 2 = 0
  omega

lemma isW0_iff (v : AnnV L) : IsW0 v ↔ cv v = (1, 0) := by
  change (v.1.1 : ℕ) = 1 ∧ (v.1.2 : ℕ) = 0 ↔ (((v.1.1 : ℕ) : ℤ), ((v.1.2 : ℕ) : ℤ)) = (1, 0)
  rw [Prod.mk.injEq]
  omega

/-- Every edge has one black end and one white end. -/
lemma exists_ends (hL : 1 ≤ L) (q : AnnQ L) : ∃ s t : AnnV L, IsBlack s ∧ ¬ IsBlack t ∧
    ∀ p, vstar p (cq q) = (if p = cv s then 1 else 0) + if p = cv t then 1 else 0 := by
  have key : ∀ (a b a' b' : ℤ), VertE L a b → VertE L a' b' → (a + b + 1 = a' + b' ∨ a' + b' + 1 = a + b) →
      (∀ p, vstar p (cq q) = (if p = (a, b) then 1 else 0) + if p = (a', b') then 1 else 0) →
      ∃ s t : AnnV L, IsBlack s ∧ ¬ IsBlack t ∧ ∀ p, vstar p (cq q) = (if p = cv s then 1 else 0) + if p = cv t then 1 else 0 := by
    intro a b a' b' h1 h2 h3 h4
    obtain ⟨s, hs⟩ := (vert_iff hL _ _).mp h1
    obtain ⟨t, ht⟩ := (vert_iff hL _ _).mp h2
    by_cases h5 : (a + b) % 2 = 0
    · refine ⟨s, t, (isBlack_iff s).mpr ?_, fun h => ?_, fun p => ?_⟩
      · rw [hs]
        exact h5
      · rw [isBlack_iff, ht] at h
        have h6 : (a' + b') % 2 = 0 := h
        omega
      · rw [hs, ht]
        exact h4 p
    · refine ⟨t, s, (isBlack_iff t).mpr ?_, fun h => ?_, fun p => ?_⟩
      · rw [ht]
        change (a' + b') % 2 = 0
        omega
      · rw [isBlack_iff, hs] at h
        exact h5 h
      · rw [hs, ht, h4 p]
        exact add_comm _ _
  rcases q_cases hL q with ⟨i, j, h, he⟩ | ⟨i, j, h, he⟩
  · unfold HorE at h
    refine key i j (i + 1) j (by unfold VertE; omega) (by unfold VertE; omega) (by omega) fun p => ?_
    rw [he, vstar_hor]
  · unfold VerE at h
    refine key i j i (j + 1) (by unfold VertE; omega) (by unfold VertE; omega) (by omega) fun p => ?_
    rw [he, vstar_ver]

/-- The black end of an edge. -/
noncomputable def blackEnd (hL : 1 ≤ L) (q : AnnQ L) : AnnBlack L := ⟨(exists_ends hL q).choose, (exists_ends hL q).choose_spec.choose_spec.1⟩

/-- The white end of an edge. -/
noncomputable def whiteEnd (hL : 1 ≤ L) (q : AnnQ L) : AnnV L := (exists_ends hL q).choose_spec.choose

lemma whiteEnd_white (hL : 1 ≤ L) (q : AnnQ L) : ¬ IsBlack (whiteEnd hL q) := (exists_ends hL q).choose_spec.choose_spec.2.1

lemma vstar_ends (hL : 1 ≤ L) (q : AnnQ L) (v : AnnV L) :
    vstar (cv v) (cq q) = (if v = (blackEnd hL q).1 then 1 else 0) + if v = whiteEnd hL q then 1 else 0 := by
  rw [(exists_ends hL q).choose_spec.choose_spec.2.2 (cv v)]
  congr 1
  · exact if_congr_two cv_inj.eq_iff
  · exact if_congr_two cv_inj.eq_iff

lemma vstar_black (hL : 1 ≤ L) (q : AnnQ L) (b : AnnBlack L) : vstar (cv b.1) (cq q) = if blackEnd hL q = b then 1 else 0 := by
  rw [vstar_ends hL, if_neg (fun h => whiteEnd_white hL q (h ▸ b.2) : ¬ b.1 = whiteEnd hL q), add_zero]
  exact if_congr_two ⟨fun h => (Subtype.ext h).symm, fun h => by rw [h]⟩

lemma vstar_white (hL : 1 ≤ L) (q : AnnQ L) (w : AnnV L) (hw : ¬ IsBlack w) :
    vstar (cv w) (cq q) = if w = whiteEnd hL q then 1 else 0 := by
  rw [vstar_ends hL, if_neg (fun h => hw (h ▸ (blackEnd hL q).2) : ¬ w = (blackEnd hL q).1), zero_add]

lemma vstar_ne {p : ℤ × ℤ} {e : Fin 2 × ℤ × ℤ} (h : vstar p e ≠ 0) :
    e = (0, p.1, p.2) ∨ e = (0, p.1 - 1, p.2) ∨ e = (1, p.1, p.2) ∨ e = (1, p.1, p.2 - 1) := by
  by_contra h1
  push Not at h1
  refine h ?_
  unfold vstar
  rw [if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2.1, if_neg h1.2.2.2]
  rfl

lemma vbox_ne {p : ℤ × ℤ} {e : Fin 2 × ℤ × ℤ} (h : vbox p e ≠ 0) :
    e = (0, p.1, p.2) ∨ e = (0, p.1, p.2 + 1) ∨ e = (1, p.1, p.2) ∨ e = (1, p.1 + 1, p.2) := by
  by_contra h1
  push Not at h1
  refine h ?_
  unfold vbox
  rw [if_neg h1.1, if_neg h1.2.1, if_neg h1.2.2.1, if_neg h1.2.2.2]
  rfl

/-- At most four edges have a given property that holds only for four coordinates. -/
lemma card_four (P : AnnQ L → Prop) [DecidablePred P] (a b c d : Fin 2 × ℤ × ℤ) (h : ∀ q, P q → cq q = a ∨ cq q = b ∨ cq q = c ∨ cq q = d) :
    (Finset.univ.filter P).card ≤ 4 := by
  refine (Finset.card_le_card_of_injOn (t := {a, b, c, d}) cq (fun q hq => ?_) cq_inj.injOn).trans Finset.card_le_four
  have h1 := h q (Finset.mem_filter.mp hq).2
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact h1

/-- The overlap of a vertex and a retained face is even. -/
lemma vertex_face (hL : 1 ≤ L) (p : ℤ × ℤ) (f : AnnF L) : ∑ q : AnnQ L, vstar p (cq q) * vbox (cf f) (cq q) = 0 := by
  rw [sum_vbox cq_inj]
  have hf : FaceE L (cf f).1 (cf f).2 := (face_iff _ _).mpr ⟨f, rfl⟩
  unfold FaceE at hf
  obtain ⟨q1, h1⟩ := (hor_iff hL (cf f).1 (cf f).2).mp (by unfold HorE; omega)
  obtain ⟨q2, h2⟩ := (hor_iff hL (cf f).1 ((cf f).2 + 1)).mp (by unfold HorE; omega)
  obtain ⟨q3, h3⟩ := (ver_iff hL (cf f).1 (cf f).2).mp (by unfold VerE; omega)
  obtain ⟨q4, h4⟩ := (ver_iff hL ((cf f).1 + 1) (cf f).2).mp (by unfold VerE; omega)
  rw [← h1, ← h2, ← h3, ← h4, ext0_apply cq_inj, ext0_apply cq_inj, ext0_apply cq_inj, ext0_apply cq_inj, h1, h2, h3, h4]
  exact star_box p _ _

/-! ### Independence -/

lemma eq_of_add_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b
  decide

/-- A function that is constant along the edges is constant on the patch. -/
lemma connected (P : ℤ × ℤ → ZMod 2) (hH : ∀ i j, HorE L i j → P (i, j) = P (i + 1, j)) (hV : ∀ i j, VerE L i j → P (i, j) = P (i, j + 1))
    {i j : ℤ} (h : VertE L i j) : P (i, j) = P (0, 0) := by
  have row : ∀ (n : ℕ) (j : ℤ), (n : ℤ) ≤ 3 * L → (0 ≤ j ∧ j ≤ L ∨ 2 * L ≤ j ∧ j ≤ 3 * L) → P ((n : ℤ), j) = P (0, j) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro j hn hj
      rw [← ih j (by push_cast at hn; omega) hj, hH (n : ℤ) j (by unfold HorE; push_cast at hn; omega)]
      norm_cast
  have col : ∀ (n : ℕ) (i : ℤ), (n : ℤ) ≤ 3 * L → (0 ≤ i ∧ i ≤ L ∨ 2 * L ≤ i ∧ i ≤ 3 * L) → P (i, (n : ℤ)) = P (i, 0) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro i hn hi
      rw [← ih i (by push_cast at hn; omega) hi, hV i (n : ℤ) (by unfold VerE; push_cast at hn; omega)]
      norm_cast
  unfold VertE at h
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h.2.2.1
  by_cases h1 : 0 ≤ (a : ℤ) ∧ (a : ℤ) ≤ L ∨ 2 * L ≤ (a : ℤ) ∧ (a : ℤ) ≤ 3 * L
  · rw [col b a (by omega) h1, row a 0 (by omega) (by omega)]
  · rw [row a b (by omega) (by omega), col b 0 (by omega) (by omega)]

/-- A set of faces without boundary is empty. -/
lemma no_boundary (G : ℤ × ℤ → ZMod 2) (hG : ∀ i j, ¬ FaceE L i j → G (i, j) = 0)
    (hV : ∀ i j, VerE L i j → G (i, j) = G (i - 1, j)) (i j : ℤ) : G (i, j) = 0 := by
  have key : ∀ (n : ℕ) (j : ℤ), G ((n : ℤ), j) = 0 := by
    intro n
    induction n with
    | zero =>
      intro j
      by_cases h : FaceE L ((0 : ℕ) : ℤ) j
      · rw [hV _ _ (by unfold FaceE at h; unfold VerE; omega)]
        exact hG _ _ (by unfold FaceE; omega)
      · exact hG _ _ h
    | succ n ih =>
      intro j
      by_cases h : FaceE L ((n + 1 : ℕ) : ℤ) j
      · rw [hV _ _ (by unfold FaceE at h; unfold VerE; omega), ← ih j]
        congr 2
        push_cast
        ring
      · exact hG _ _ h
  by_cases h : 0 ≤ i
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact key a j
  · exact hG _ _ (by unfold FaceE; omega)

lemma cb_inj : Function.Injective fun b : AnnBlack L => cv b.1 := cv_inj.comp Subtype.val_injective

lemma cw_inj : Function.Injective fun w : AnnWhiteRet L => cv w.1 := cv_inj.comp Subtype.val_injective

/-- **The surface code on the square annulus.** -/
noncomputable def annulus (L : ℕ) (hL : 1 ≤ L) : BlockCode (AnnQ L) (AnnBlack L) (AnnWhiteRet L) (AnnF L) where
  own := blackEnd hL
  white := fun w q => vstar (cv w.1) (cq q)
  face := fun f q => vbox (cf f) (cq q)
  block_pos := by
    intro b
    have h1 : VertE L (cv b.1).1 (cv b.1).2 := (vert_iff hL _ _).mpr ⟨b.1, rfl⟩
    unfold VertE at h1
    have h2 : ∃ q : AnnQ L, vstar (cv b.1) (cq q) = 1 := by
      by_cases h : HorE L (cv b.1).1 (cv b.1).2
      · obtain ⟨q, hq⟩ := (hor_iff hL _ _).mp h
        refine ⟨q, ?_⟩
        rw [hq, vstar_hor, if_pos rfl, if_neg, add_zero]
        intro h3
        have h4 := congrArg Prod.fst h3
        dsimp only at h4
        omega
      · obtain ⟨q, hq⟩ := (hor_iff hL ((cv b.1).1 - 1) (cv b.1).2).mp (by unfold HorE at h ⊢; omega)
        refine ⟨q, ?_⟩
        rw [hq, vstar_hor, if_neg, if_pos, zero_add]
        · exact Prod.ext (by dsimp only; ring) rfl
        · intro h3
          have h4 := congrArg Prod.fst h3
          dsimp only at h4
          omega
    obtain ⟨q, hq⟩ := h2
    refine ⟨q, ?_⟩
    rw [vstar_black hL] at hq
    by_contra h3
    rw [if_neg h3] at hq
    exact zero_ne_one hq
  block_le := by
    intro b
    refine card_four _ _ _ _ _ fun q hq => vstar_ne (p := cv b.1) ?_
    rw [vstar_black hL, if_pos hq]
    exact one_ne_zero
  white_le := fun w => card_four _ _ _ _ _ fun q hq => vstar_ne hq
  face_le := fun f => card_four _ _ _ _ _ fun q hq => vbox_ne hq
  white_at := by
    intro q
    refine Finset.card_le_one.mpr fun w hw w' hw' => ?_
    have key : ∀ w : AnnWhiteRet L, vstar (cv w.1) (cq q) ≠ 0 → w.1 = whiteEnd hL q := fun w h => by
      by_contra h1
      rw [vstar_white hL q w.1 w.2.1, if_neg h1] at h
      exact h rfl
    exact Subtype.ext ((key w (Finset.mem_filter.mp hw).2).trans (key w' (Finset.mem_filter.mp hw').2).symm)
  face_at := by
    intro q
    have key : ∃ a b : ℤ × ℤ, ∀ f : AnnF L, vbox (cf f) (cq q) ≠ 0 → cf f = a ∨ cf f = b := by
      rcases q_cases hL q with ⟨i, j, -, he⟩ | ⟨i, j, -, he⟩
      · refine ⟨(i, j), (i, j - 1), fun f h => ?_⟩
        by_contra h1
        push Not at h1
        rw [he, vbox_hor, if_neg h1.1, if_neg h1.2] at h
        exact h rfl
      · refine ⟨(i, j), (i - 1, j), fun f h => ?_⟩
        by_contra h1
        push Not at h1
        rw [he, vbox_ver, if_neg h1.1, if_neg h1.2] at h
        exact h rfl
    obtain ⟨a, b, h⟩ := key
    refine (Finset.card_le_card_of_injOn (t := {a, b}) cf (fun f hf => ?_) cf_inj.injOn).trans Finset.card_le_two
    have h1 := h f (Finset.mem_filter.mp hf).2
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact h1
  black_face := by
    intro b f
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (vertex_face hL (cv b.1) f)
    rw [vstar_black hL, ite_mul, one_mul, zero_mul]
  white_face := fun w f => vertex_face hL (cv w.1) f
  indepX := by
    intro β γ h
    have h1 : ∀ q : AnnQ L, cobd (ext0 (fun b : AnnBlack L => cv b.1) β) (cq q) + cobd (ext0 (fun w : AnnWhiteRet L => cv w.1) γ) (cq q) = 0 := by
      intro q
      rw [← sum_ends cb_inj, ← sum_ends cw_inj, ← h q]
      congr 1
      rw [Finset.sum_eq_single (blackEnd hL q), vstar_black hL, if_pos rfl, mul_one]
      · intro b _ hb
        rw [vstar_black hL, if_neg (Ne.symm hb), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    let P : ℤ × ℤ → ZMod 2 := fun p => ext0 (fun b : AnnBlack L => cv b.1) β p + ext0 (fun w : AnnWhiteRet L => cv w.1) γ p
    have hW0 : P (1, 0) = 0 := by
      change ext0 (fun b : AnnBlack L => cv b.1) β (1, 0) + ext0 (fun w : AnnWhiteRet L => cv w.1) γ (1, 0) = 0
      rw [ext0_zero, ext0_zero, add_zero]
      · exact fun w hw => w.2.2 ((isW0_iff w.1).mpr hw)
      · intro b hb
        have h2 := (isBlack_iff b.1).mp b.2
        rw [hb] at h2
        exact absurd h2 (by decide)
    have hP : ∀ i j, VertE L i j → P (i, j) = 0 := by
      have h2 : ∀ i j, VertE L i j → P (i, j) = P (0, 0) := by
        intro i j hij
        refine connected P (fun a b hab => ?_) (fun a b hab => ?_) hij
        · obtain ⟨q, hq⟩ := (hor_iff hL _ _).mp hab
          have h3 := h1 q
          rw [hq] at h3
          refine eq_of_add_zero (Eq.trans ?_ h3)
          change _ = (ext0 (fun b : AnnBlack L => cv b.1) β (a, b) + ext0 (fun b : AnnBlack L => cv b.1) β (a + 1, b)) +
            (ext0 (fun w : AnnWhiteRet L => cv w.1) γ (a, b) + ext0 (fun w : AnnWhiteRet L => cv w.1) γ (a + 1, b))
          exact add_add_add_comm _ _ _ _
        · obtain ⟨q, hq⟩ := (ver_iff hL _ _).mp hab
          have h3 := h1 q
          rw [hq] at h3
          refine eq_of_add_zero (Eq.trans ?_ h3)
          change _ = (ext0 (fun b : AnnBlack L => cv b.1) β (a, b) + ext0 (fun b : AnnBlack L => cv b.1) β (a, b + 1)) +
            (ext0 (fun w : AnnWhiteRet L => cv w.1) γ (a, b) + ext0 (fun w : AnnWhiteRet L => cv w.1) γ (a, b + 1))
          exact add_add_add_comm _ _ _ _
      intro i j hij
      rw [h2 i j hij, ← h2 1 0 (by unfold VertE; omega), hW0]
    constructor
    · funext b
      have h2 := hP _ _ ((vert_iff hL _ _).mpr ⟨b.1, rfl⟩)
      change ext0 (fun b : AnnBlack L => cv b.1) β (cv b.1) + ext0 (fun w : AnnWhiteRet L => cv w.1) γ (cv b.1) = 0 at h2
      rw [ext0_apply cb_inj β b, ext0_zero, add_zero] at h2
      · exact h2
      · intro w hw
        exact w.2.1 (cv_inj hw ▸ b.2)
    · funext w
      have h2 := hP _ _ ((vert_iff hL _ _).mpr ⟨w.1, rfl⟩)
      change ext0 (fun b : AnnBlack L => cv b.1) β (cv w.1) + ext0 (fun w : AnnWhiteRet L => cv w.1) γ (cv w.1) = 0 at h2
      rw [ext0_apply cw_inj γ w, ext0_zero, zero_add] at h2
      · exact h2
      · intro b hb
        exact w.2.1 (cv_inj hb ▸ b.2)
  indepZ := by
    intro γ h
    have h1 : ∀ q : AnnQ L, bd (ext0 cf γ) (cq q) = 0 := fun q => by rw [← sum_sides cf_inj, h q]
    funext f
    have h2 := no_boundary (L := L) (ext0 cf γ) (fun i j hij => ext0_zero _ fun f hf => hij ((face_iff _ _).mpr ⟨f, hf⟩))
      (fun i j hij => by
        obtain ⟨q, hq⟩ := (ver_iff hL _ _).mp hij
        have h3 := h1 q
        rw [hq] at h3
        exact eq_of_add_zero h3) (cf f).1 (cf f).2
    rw [← ext0_apply cf_inj γ f]
    exact h2

/-! ### Counts -/

lemma card_coords {ι P : Type} [Fintype ι] {c : ι → P} (hc : Function.Injective c) (S : Finset P) (h : ∀ p, p ∈ S ↔ ∃ i, c i = p) :
    Fintype.card ι = S.card := by
  rw [← Finset.card_univ, ← Finset.card_map ⟨c, hc⟩]
  congr 1
  ext p
  rw [h p, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]

/-- `n = 16 L² + 8 L` data qubits. -/
theorem card_annQ (hL : 1 ≤ L) : Fintype.card (AnnQ L) = 16 * L ^ 2 + 8 * L := by
  let SH : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) (3 * L) ×ˢ Finset.Icc (0 : ℤ) (3 * L)) \ (Finset.Ico (L : ℤ) (2 * L) ×ˢ Finset.Ioo (L : ℤ) (2 * L))
  let SV : Finset (ℤ × ℤ) := (Finset.Icc (0 : ℤ) (3 * L) ×ˢ Finset.Ico (0 : ℤ) (3 * L)) \ (Finset.Ioo (L : ℤ) (2 * L) ×ˢ Finset.Ico (L : ℤ) (2 * L))
  have hH : ∀ i j, (i, j) ∈ SH ↔ HorE L i j := by
    intro i j
    simp only [SH, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo]
    unfold HorE
    omega
  have hV : ∀ i j, (i, j) ∈ SV ↔ VerE L i j := by
    intro i j
    simp only [SV, Finset.mem_sdiff, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo]
    unfold VerE
    omega
  have h1 : Fintype.card (AnnQ L) = (({(0 : Fin 2)} ×ˢ SH) ∪ ({(1 : Fin 2)} ×ˢ SV)).card := by
    refine card_coords cq_inj _ fun ⟨o, i, j⟩ => ?_
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton]
    dsimp only
    rw [hH, hV]
    rcases fin2_cases o with rfl | rfl
    · rw [hor_iff hL]
      simp
    · rw [ver_iff hL]
      simp
  have hdis : Disjoint (({(0 : Fin 2)} : Finset (Fin 2)) ×ˢ SH) (({(1 : Fin 2)} : Finset (Fin 2)) ×ˢ SV) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
    have h3 := Finset.mem_singleton.mp (Finset.mem_product.mp hx').1
    exact zero_ne_one (h2.symm.trans h3)
  have hcH : SH.card = 8 * L ^ 2 + 4 * L := by
    rw [Finset.card_sdiff_of_subset]
    · rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Icc, Int.card_Ico, Int.card_Ioo]
      obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
      rw [show (3 * ((n + 1 : ℕ) : ℤ) - 0).toNat = 3 * n + 3 by omega, show (3 * ((n + 1 : ℕ) : ℤ) + 1 - 0).toNat = 3 * n + 4 by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).toNat = n + 1 by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1).toNat = n by omega]
      refine Nat.sub_eq_of_eq_add ?_
      ring
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo] at h ⊢
      omega
  have hcV : SV.card = 8 * L ^ 2 + 4 * L := by
    rw [Finset.card_sdiff_of_subset]
    · rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Icc, Int.card_Ico, Int.card_Ioo]
      obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
      rw [show (3 * ((n + 1 : ℕ) : ℤ) - 0).toNat = 3 * n + 3 by omega, show (3 * ((n + 1 : ℕ) : ℤ) + 1 - 0).toNat = 3 * n + 4 by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).toNat = n + 1 by omega,
        show (2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1).toNat = n by omega]
      refine Nat.sub_eq_of_eq_add ?_
      ring
    · intro ⟨i, j⟩ h
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc, Finset.mem_Ioo] at h ⊢
      omega
  rw [h1, Finset.card_union_of_disjoint hdis, Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton, hcH, hcV]
  ring

/-- `8 L² + 8 L` vertices. -/
theorem card_annV (hL : 1 ≤ L) : Fintype.card (AnnV L) = 8 * L ^ 2 + 8 * L := by
  have h1 : Fintype.card (AnnV L) = ((Finset.Icc (0 : ℤ) (3 * L) ×ˢ Finset.Icc (0 : ℤ) (3 * L)) \
      (Finset.Ioo (L : ℤ) (2 * L) ×ˢ Finset.Ioo (L : ℤ) (2 * L))).card := by
    refine card_coords cv_inj _ fun ⟨i, j⟩ => ?_
    rw [← vert_iff hL]
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo]
    unfold VertE
    omega
  rw [h1, Finset.card_sdiff_of_subset]
  · rw [Finset.card_product, Finset.card_product, Int.card_Icc, Int.card_Ioo]
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    rw [show (3 * ((n + 1 : ℕ) : ℤ) + 1 - 0).toNat = 3 * n + 4 by omega,
      show (2 * ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) - 1).toNat = n by omega]
    refine Nat.sub_eq_of_eq_add ?_
    ring
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo] at h ⊢
    omega

/-- `8 L²` faces. -/
theorem card_annF : Fintype.card (AnnF L) = 8 * L ^ 2 := by
  have h1 : Fintype.card (AnnF L) = ((Finset.Ico (0 : ℤ) (3 * L) ×ˢ Finset.Ico (0 : ℤ) (3 * L)) \
      (Finset.Ico (L : ℤ) (2 * L) ×ˢ Finset.Ico (L : ℤ) (2 * L))).card := by
    refine card_coords cf_inj _ fun ⟨i, j⟩ => ?_
    rw [← face_iff]
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Ico]
    unfold FaceE
    omega
  rw [h1, Finset.card_sdiff_of_subset]
  · rw [Finset.card_product, Finset.card_product, Int.card_Ico, Int.card_Ico]
    rw [show (3 * (L : ℤ) - 0).toNat = 3 * L by omega, show (2 * (L : ℤ) - (L : ℤ)).toNat = L by omega]
    refine Nat.sub_eq_of_eq_add ?_
    ring
  · intro ⟨i, j⟩ h
    simp only [Finset.mem_product, Finset.mem_Ico] at h ⊢
    omega

/-- The retained vertices are the black vertices and the retained white vertices. -/
noncomputable def retained (L : ℕ) : AnnBlack L ⊕ AnnWhiteRet L ≃ AnnVRet L :=
  Equiv.ofBijective (Sum.elim (fun b => ⟨b.1, fun h => by
      have h1 : ((b.1.1.1 : ℕ) + (b.1.1.2 : ℕ)) % 2 = 0 := b.2
      have h2 : (b.1.1.1 : ℕ) = 1 ∧ (b.1.1.2 : ℕ) = 0 := h
      omega⟩) fun w => ⟨w.1, w.2.2⟩) (by
    constructor
    · rintro (b | w) (b' | w') h
      · have h1 : b.1 = b'.1 := congrArg (fun x : AnnVRet L => x.1) h
        exact congrArg Sum.inl (Subtype.ext h1)
      · have h1 : b.1 = w'.1 := congrArg Subtype.val h
        exact absurd (h1 ▸ b.2) w'.2.1
      · have h1 : w.1 = b'.1 := congrArg Subtype.val h
        exact absurd (h1 ▸ b'.2) w.2.1
      · have h1 : w.1 = w'.1 := congrArg (fun x : AnnVRet L => x.1) h
        exact congrArg Sum.inr (Subtype.ext h1)
    · intro v
      by_cases h : IsBlack v.1
      · exact ⟨.inl ⟨v.1, h⟩, rfl⟩
      · exact ⟨.inr ⟨v.1, h, v.2⟩, rfl⟩)

theorem card_retained (hL : 1 ≤ L) : Fintype.card (AnnBlack L) + Fintype.card (AnnWhiteRet L) + 1 = 8 * L ^ 2 + 8 * L := by
  rw [← Fintype.card_sum, Fintype.card_congr (retained L), Fintype.card_subtype_compl, card_annV hL]
  have h1 : Fintype.card {v : AnnV L // IsW0 v} = 1 := by
    obtain ⟨v, hv⟩ := (vert_iff hL 1 0).mp (by unfold VertE; omega)
    refine Fintype.card_eq_one_iff.mpr ⟨⟨v, (isW0_iff v).mpr hv⟩, fun w => Subtype.ext (cv_inj ?_)⟩
    rw [hv]
    exact (isW0_iff w.1).mp w.2
  rw [h1]
  have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  omega

theorem card_annulus (hL : 1 ≤ L) :
    Fintype.card (AnnQ L) = Fintype.card (AnnBlack L) + Fintype.card (AnnWhiteRet L) + Fintype.card (AnnF L) + 1 := by
  have := card_retained hL
  rw [card_annQ hL, card_annF]
  omega

/-! ### Loops around the hole -/

/-- The indicator of a square. -/
def sqr (lo hi : ℤ) (p : ℤ × ℤ) : ZMod 2 := if lo ≤ p.1 ∧ p.1 < hi ∧ lo ≤ p.2 ∧ p.2 < hi then 1 else 0

/-- The loop around the hole at distance `r`. -/
def loop (L r : ℕ) : Fin 2 × ℤ × ℤ → ZMod 2 := bd (sqr (L - r) (2 * L + r))

lemma loop_hor (r : ℕ) (i j : ℤ) : loop L r (0, i, j) =
    if (L : ℤ) - r ≤ i ∧ i < 2 * L + r ∧ (j = L - r ∨ j = 2 * L + r) then 1 else 0 := by
  change (if (L : ℤ) - r ≤ i ∧ i < 2 * L + r ∧ (L : ℤ) - r ≤ j ∧ j < 2 * L + r then (1 : ZMod 2) else 0) +
    (if (L : ℤ) - r ≤ i ∧ i < 2 * L + r ∧ (L : ℤ) - r ≤ j - 1 ∧ j - 1 < 2 * L + r then (1 : ZMod 2) else 0) = _
  split_ifs <;> first | rfl | omega

lemma loop_ver (r : ℕ) (i j : ℤ) : loop L r (1, i, j) =
    if (L : ℤ) - r ≤ j ∧ j < 2 * L + r ∧ (i = L - r ∨ i = 2 * L + r) then 1 else 0 := by
  change (if (L : ℤ) - r ≤ i ∧ i < 2 * L + r ∧ (L : ℤ) - r ≤ j ∧ j < 2 * L + r then (1 : ZMod 2) else 0) +
    (if (L : ℤ) - r ≤ i - 1 ∧ i - 1 < 2 * L + r ∧ (L : ℤ) - r ≤ j ∧ j < 2 * L + r then (1 : ZMod 2) else 0) = _
  split_ifs <;> first | rfl | omega

/-- The loops lie in the patch. -/
lemma loop_off (hL : 1 ≤ L) {r : ℕ} (hr : r ≤ L) (e : Fin 2 × ℤ × ℤ) (h : ∀ q : AnnQ L, cq q ≠ e) : loop L r e = 0 := by
  obtain ⟨o, i, j⟩ := e
  rcases fin2_cases o with rfl | rfl
  · rw [loop_hor, if_neg]
    intro h1
    obtain ⟨q, hq⟩ := (hor_iff hL i j).mp (by unfold HorE; omega)
    exact h q hq
  · rw [loop_ver, if_neg]
    intro h1
    obtain ⟨q, hq⟩ := (ver_iff hL i j).mp (by unfold VerE; omega)
    exact h q hq

/-- A loop commutes with every vertex check. -/
lemma loop_star (hL : 1 ≤ L) {r : ℕ} (hr : r ≤ L) (p : ℤ × ℤ) : ∑ q : AnnQ L, loop L r (cq q) * vstar p (cq q) = 0 := by
  rw [sum_vstar cq_inj, ext0_comp cq_inj _ (loop_off hL hr), ext0_comp cq_inj _ (loop_off hL hr), ext0_comp cq_inj _ (loop_off hL hr),
    ext0_comp cq_inj _ (loop_off hL hr)]
  exact bd_star _ _ _

/-- The sum of the face checks in a set of retained faces. -/
lemma sum_region (S : ℤ × ℤ → ZMod 2) (hS : ∀ i j, ¬ FaceE L i j → S (i, j) = 0) (e : Fin 2 × ℤ × ℤ) :
    ∑ f : AnnF L, S (cf f) * vbox (cf f) e = bd S e := by
  rw [sum_sides cf_inj]
  have h1 : ext0 cf (fun f : AnnF L => S (cf f)) = S := by
    funext p
    exact ext0_comp cf_inj S (fun p hp => hS p.1 p.2 fun h => by
      obtain ⟨f, hf⟩ := (face_iff _ _).mp h
      exact hp f hf) p
  rw [h1]

/-- **All loops have the same overlap** with an operator that commutes with the face checks. -/
lemma loop_move {r : ℕ} (hr : r ≤ L) (x : AnnQ L → ZMod 2) (hx : ∀ f : AnnF L, ∑ q, vbox (cf f) (cq q) * x q = 0) :
    ∑ q, loop L r (cq q) * x q = ∑ q, loop L 0 (cq q) * x q := by
  refine eq_of_add_zero ?_
  let S : ℤ × ℤ → ZMod 2 := fun p => sqr (L - r) (2 * L + r) p + sqr (L - (0 : ℕ)) (2 * L + (0 : ℕ)) p
  have hS : ∀ i j, ¬ FaceE L i j → S (i, j) = 0 := by
    intro i j h
    change (if (L : ℤ) - r ≤ i ∧ i < 2 * L + r ∧ (L : ℤ) - r ≤ j ∧ j < 2 * L + r then (1 : ZMod 2) else 0) +
      (if (L : ℤ) - (0 : ℕ) ≤ i ∧ i < 2 * L + (0 : ℕ) ∧ (L : ℤ) - (0 : ℕ) ≤ j ∧ j < 2 * L + (0 : ℕ) then (1 : ZMod 2) else 0) = 0
    unfold FaceE at h
    split_ifs <;> first | rfl | omega
  have h1 : ∀ e, bd S e = loop L r e + loop L 0 e := by
    rintro ⟨o, i, j⟩
    rcases fin2_cases o with rfl | rfl <;> exact add_add_add_comm _ _ _ _
  rw [← Finset.sum_add_distrib]
  calc ∑ q, (loop L r (cq q) * x q + loop L 0 (cq q) * x q) = ∑ q, ∑ f : AnnF L, S (cf f) * (vbox (cf f) (cq q) * x q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← add_mul, ← h1, ← sum_region S hS, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
    _ = ∑ f : AnnF L, S (cf f) * ∑ q, vbox (cf f) (cq q) * x q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun f _ => by rw [hx, mul_zero]

/-! ### Paths from the hole to the outside -/

/-- Paths of dual edges from the hole to the outer boundary: `L` paths to the left and one path to the bottom. -/
def dpath (L : ℕ) : Option (Fin L) → Fin 2 × ℤ × ℤ → ZMod 2
  | none => fun e => if e.1 = 0 ∧ e.2.1 = L ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ L then 1 else 0
  | some j => fun e => if e.1 = 1 ∧ e.2.2 = L + (j : ℕ) ∧ 0 ≤ e.2.1 ∧ e.2.1 ≤ L then 1 else 0

/-- The sum of the vertex checks in a set of vertices. -/
lemma sum_vertices (hL : 1 ≤ L) (T : ℤ × ℤ → ZMod 2) (q : AnnQ L) : ∑ v : AnnV L, T (cv v) * vstar (cv v) (cq q) = cobd T (cq q) := by
  rw [sum_ends cv_inj]
  rcases q_cases hL q with ⟨i, j, h, he⟩ | ⟨i, j, h, he⟩
  · unfold HorE at h
    obtain ⟨s, hs⟩ := (vert_iff hL i j).mp (by unfold VertE; omega)
    obtain ⟨t, ht⟩ := (vert_iff hL (i + 1) j).mp (by unfold VertE; omega)
    rw [he]
    change ext0 cv (fun v : AnnV L => T (cv v)) (i, j) + ext0 cv (fun v : AnnV L => T (cv v)) (i + 1, j) = T (i, j) + T (i + 1, j)
    rw [← hs, ← ht, ext0_apply cv_inj, ext0_apply cv_inj]
  · unfold VerE at h
    obtain ⟨s, hs⟩ := (vert_iff hL i j).mp (by unfold VertE; omega)
    obtain ⟨t, ht⟩ := (vert_iff hL i (j + 1)).mp (by unfold VertE; omega)
    rw [he]
    change ext0 cv (fun v : AnnV L => T (cv v)) (i, j) + ext0 cv (fun v : AnnV L => T (cv v)) (i, j + 1) = T (i, j) + T (i, j + 1)
    rw [← hs, ← ht, ext0_apply cv_inj, ext0_apply cv_inj]

/-- An operator that commutes with the retained vertex checks commutes with all vertex checks. -/
lemma all_vertices (hL : 1 ≤ L) (z : AnnQ L → ZMod 2) (hz : ∀ v : AnnV L, ¬ IsW0 v → ∑ q, vstar (cv v) (cq q) * z q = 0) (v : AnnV L) :
    ∑ q, vstar (cv v) (cq q) * z q = 0 := by
  by_cases hv : IsW0 v
  · have h1 : ∑ v : AnnV L, ∑ q, vstar (cv v) (cq q) * z q = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← Finset.sum_mul]
      have h2 := sum_vertices hL (fun _ => 1) q
      simp only [one_mul] at h2
      rw [h2]
      have h3 : cobd (fun _ => 1) (cq q) = 0 := by
        unfold cobd
        split_ifs <;> exact (by decide : (1 : ZMod 2) + 1 = 0)
      rw [h3, zero_mul]
    rw [← h1]
    symm
    refine Finset.sum_eq_single v (fun u _ hu => hz u fun h => hu (cv_inj ?_)) fun h => absurd (Finset.mem_univ _) h
    rw [(isW0_iff u).mp h, (isW0_iff v).mp hv]
  · exact hz v hv

/-- **All paths have the same overlap** with an operator that commutes with the vertex checks. -/
lemma path_move (hL : 1 ≤ L) (o : Option (Fin L)) (z : AnnQ L → ZMod 2) (hz : ∀ v : AnnV L, ∑ q, vstar (cv v) (cq q) * z q = 0) :
    ∑ q, dpath L o (cq q) * z q = ∑ q, dpath L none (cq q) * z q := by
  cases o with
  | none => rfl
  | some j =>
    refine eq_of_add_zero ?_
    let T : ℤ × ℤ → ZMod 2 := fun p => if p.1 ≤ L ∧ p.2 ≤ L + (j : ℕ) then 1 else 0
    have h1 : ∀ q : AnnQ L, cobd T (cq q) = dpath L (some j) (cq q) + dpath L none (cq q) := by
      intro q
      have hj := j.2
      rcases q_cases hL q with ⟨a, b, h, he⟩ | ⟨a, b, h, he⟩
      · unfold HorE at h
        rw [he]
        change (if a ≤ L ∧ b ≤ L + (j : ℕ) then (1 : ZMod 2) else 0) + (if a + 1 ≤ L ∧ b ≤ L + (j : ℕ) then (1 : ZMod 2) else 0) =
          (if (0 : Fin 2) = 1 ∧ b = L + (j : ℕ) ∧ 0 ≤ a ∧ a ≤ L then (1 : ZMod 2) else 0) +
          (if (0 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L then (1 : ZMod 2) else 0)
        rw [if_neg (fun h => zero_ne_one h.1 : ¬ ((0 : Fin 2) = 1 ∧ b = L + (j : ℕ) ∧ 0 ≤ a ∧ a ≤ L)), zero_add,
          if_congr (and_iff_right (rfl : (0 : Fin 2) = 0)) rfl rfl]
        split_ifs <;> first | rfl | omega
      · unfold VerE at h
        rw [he]
        change (if a ≤ L ∧ b ≤ L + (j : ℕ) then (1 : ZMod 2) else 0) + (if a ≤ L ∧ b + 1 ≤ L + (j : ℕ) then (1 : ZMod 2) else 0) =
          (if (1 : Fin 2) = 1 ∧ b = L + (j : ℕ) ∧ 0 ≤ a ∧ a ≤ L then (1 : ZMod 2) else 0) +
          (if (1 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L then (1 : ZMod 2) else 0)
        rw [if_neg (fun h => one_ne_zero h.1 : ¬ ((1 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L)), add_zero,
          if_congr (and_iff_right (rfl : (1 : Fin 2) = 1)) rfl rfl]
        split_ifs <;> first | rfl | omega
    rw [← Finset.sum_add_distrib]
    calc ∑ q, (dpath L (some j) (cq q) * z q + dpath L none (cq q) * z q) =
        ∑ q, ∑ v : AnnV L, T (cv v) * (vstar (cv v) (cq q) * z q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← add_mul, ← h1, ← sum_vertices hL T, Finset.sum_mul]
          exact Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
      _ = ∑ v : AnnV L, T (cv v) * ∑ q, vstar (cv v) (cq q) * z q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun f _ => by rw [hz, mul_zero]

/-- The path to the bottom lies in the patch. -/
lemma dpath_off (hL : 1 ≤ L) (e : Fin 2 × ℤ × ℤ) (h : ∀ q : AnnQ L, cq q ≠ e) : dpath L none e = 0 := by
  refine if_neg fun h1 => ?_
  obtain ⟨o, i, j⟩ := e
  obtain ⟨rfl, h2⟩ : o = 0 ∧ i = L ∧ 0 ≤ j ∧ j ≤ L := h1
  obtain ⟨q, hq⟩ := (hor_iff hL i j).mp (by unfold HorE; omega)
  exact h q hq

/-- The path to the bottom commutes with the face checks. -/
lemma dpath_face (hL : 1 ≤ L) (f : AnnF L) : ∑ q : AnnQ L, dpath L none (cq q) * vbox (cf f) (cq q) = 0 := by
  rw [sum_vbox cq_inj, ext0_comp cq_inj _ (dpath_off hL), ext0_comp cq_inj _ (dpath_off hL), ext0_comp cq_inj _ (dpath_off hL),
    ext0_comp cq_inj _ (dpath_off hL)]
  have hf : FaceE L (cf f).1 (cf f).2 := (face_iff _ _).mpr ⟨f, rfl⟩
  unfold FaceE at hf
  generalize (cf f).1 = a at hf ⊢
  generalize (cf f).2 = b at hf ⊢
  change (if (0 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L then (1 : ZMod 2) else 0) +
    (if (0 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b + 1 ∧ b + 1 ≤ L then (1 : ZMod 2) else 0) +
    (if (1 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L then (1 : ZMod 2) else 0) +
    (if (1 : Fin 2) = 0 ∧ a + 1 = L ∧ 0 ≤ b ∧ b ≤ L then (1 : ZMod 2) else 0) = 0
  rw [if_neg (fun h => one_ne_zero h.1 : ¬ ((1 : Fin 2) = 0 ∧ a = L ∧ 0 ≤ b ∧ b ≤ L)),
    if_neg (fun h => one_ne_zero h.1 : ¬ ((1 : Fin 2) = 0 ∧ a + 1 = L ∧ 0 ≤ b ∧ b ≤ L)), add_zero, add_zero,
    if_congr (and_iff_right (rfl : (0 : Fin 2) = 0)) rfl rfl, if_congr (and_iff_right (rfl : (0 : Fin 2) = 0)) rfl rfl]
  split_ifs <;> first | rfl | omega

/-- The path to the bottom meets the boundary of the hole once. -/
lemma loop_dpath (hL : 1 ≤ L) : ∑ q : AnnQ L, loop L 0 (cq q) * dpath L none (cq q) = 1 := by
  obtain ⟨q0, h0⟩ := (hor_iff hL L L).mp (by unfold HorE; omega)
  rw [Finset.sum_eq_single q0]
  · rw [h0, loop_hor, if_pos (by push_cast; omega), one_mul]
    exact if_pos ⟨rfl, rfl, Int.natCast_nonneg L, le_refl (L : ℤ)⟩
  · intro q _ hq
    by_cases h1 : dpath L none (cq q) = 0
    · rw [h1, mul_zero]
    · have h2 : (cq q).1 = 0 ∧ (cq q).2.1 = L ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L := by
        by_contra h3
        exact h1 (if_neg h3)
      have h3 : cq q = (0, (L : ℤ), (cq q).2.2) := Prod.ext h2.1 (Prod.ext h2.2.1 rfl)
      have h4 : (cq q).2.2 ≠ L := fun h => hq (cq_inj (by rw [h0, h3, h]))
      rw [h3, loop_hor, if_neg (by push_cast; omega), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The distance -/

lemma rowX_eq (hL : 1 ≤ L) (i : AnnBlack L ⊕ AnnWhiteRet L) (q : AnnQ L) :
    (annulus L hL).rowX i q = vstar (cv (Sum.elim (fun b => b.1) (fun w => w.1) i)) (cq q) := by
  rcases i with b | w
  · exact (vstar_black hL q b).symm
  · rfl

/-- **Products of X.**  An operator that commutes with the face checks is a product of vertex checks or has weight at least
`L + 1`. -/
theorem annulus_X (hL : 1 ≤ L) (x : AnnQ L → ZMod 2) (hx : ∀ f, ∑ q, (annulus L hL).face f q * x q = 0) :
    (∃ (β : AnnBlack L → ZMod 2) (γ : AnnWhiteRet L → ZMod 2), ∀ q, x q = β ((annulus L hL).own q) + ∑ w, γ w * (annulus L hL).white w q) ∨
      L + 1 ≤ (Finset.univ.filter fun q => x q ≠ 0).card := by
  by_cases h : ∑ q, loop L 0 (cq q) * x q = 0
  · refine Or.inl ((annulus L hL).memX (card_annulus hL) (fun q => dpath L none (cq q)) (fun q => loop L 0 (cq q)) (fun f => ?_) (fun i => ?_)
      ?_ x hx h)
    · refine Eq.trans (Finset.sum_congr rfl fun q _ => mul_comm _ _) (dpath_face hL f)
    · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv (Sum.elim (fun b => b.1) (fun w => w.1) i)))
      rw [rowX_eq hL]
    · rw [loop_dpath hL]
      exact one_ne_zero
  · refine Or.inr (le_trans (le_of_eq (Fintype.card_fin (L + 1)).symm) (many_hits x (fun (r : Fin (L + 1)) q => loop L r (cq q)) (fun q r r' h1 h2 => ?_)
      fun r => ?_))
    · refine Fin.ext ?_
      have hr := r.2
      have hr' := r'.2
      rcases q_cases hL q with ⟨i, j, -, he⟩ | ⟨i, j, -, he⟩
      · rw [he, loop_hor] at h1 h2
        have h3 := of_not_not fun h3 => h1 (if_neg h3)
        have h4 := of_not_not fun h4 => h2 (if_neg h4)
        omega
      · rw [he, loop_ver] at h1 h2
        have h3 := of_not_not fun h3 => h1 (if_neg h3)
        have h4 := of_not_not fun h4 => h2 (if_neg h4)
        omega
    · rw [loop_move (Nat.lt_succ_iff.mp r.2) x hx]
      exact h

/-- **Products of Z.**  An operator that commutes with the vertex checks is a product of face checks or has weight at least
`L + 1`. -/
theorem annulus_Z (hL : 1 ≤ L) (z : AnnQ L → ZMod 2) (hz : ∀ i, ∑ q, (annulus L hL).rowX i q * z q = 0) :
    (∃ γ : AnnF L → ZMod 2, ∀ q, z q = ∑ f, γ f * (annulus L hL).face f q) ∨ L + 1 ≤ (Finset.univ.filter fun q => z q ≠ 0).card := by
  have hz' : ∀ v : AnnV L, ∑ q, vstar (cv v) (cq q) * z q = 0 := by
    refine all_vertices hL z fun v hv => ?_
    obtain ⟨i, hi⟩ := (retained L).surjective ⟨v, hv⟩
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hz i)
    rw [rowX_eq hL]
    have h1 : Sum.elim (fun b => b.1) (fun w => w.1) i = v := by
      have h2 : (retained L i).1 = v := congrArg (fun x : AnnVRet L => x.1) hi
      refine Eq.trans ?_ h2
      rcases i with b | w <;> rfl
    rw [h1]
  by_cases h : ∑ q, dpath L none (cq q) * z q = 0
  · refine Or.inl ((annulus L hL).memZ (card_annulus hL) (fun q => dpath L none (cq q)) (fun q => loop L 0 (cq q)) (dpath_face hL) (fun i => ?_)
      ?_ z hz h)
    · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (loop_star hL (Nat.zero_le L) (cv (Sum.elim (fun b => b.1) (fun w => w.1) i)))
      rw [rowX_eq hL]
      exact mul_comm _ _
    · refine fun h1 => one_ne_zero ((loop_dpath hL).symm.trans (Eq.trans (Finset.sum_congr rfl fun q _ => mul_comm _ _) h1))
  · refine Or.inr (le_trans (le_of_eq ?_) (many_hits z (fun (o : Option (Fin L)) q => dpath L o (cq q)) (fun q o o' h1 h2 => ?_) fun o => ?_))
    · rw [Fintype.card_option, Fintype.card_fin]
    · have key : ∀ o : Option (Fin L), dpath L o (cq q) ≠ 0 → match o with
          | none => (cq q).1 = 0
          | some j => (cq q).1 = 1 ∧ (cq q).2.2 = L + (j : ℕ) := by
        intro o ho
        cases o with
        | none => exact (of_not_not fun h3 => ho (if_neg h3) : (cq q).1 = 0 ∧ (cq q).2.1 = L ∧ 0 ≤ (cq q).2.2 ∧ (cq q).2.2 ≤ L).1
        | some j =>
          have h3 : (cq q).1 = 1 ∧ (cq q).2.2 = L + (j : ℕ) ∧ 0 ≤ (cq q).2.1 ∧ (cq q).2.1 ≤ L := of_not_not fun h3 => ho (if_neg h3)
          exact ⟨h3.1, h3.2.1⟩
      have h3 := key o h1
      have h4 := key o' h2
      cases o with
      | none =>
        cases o' with
        | none => rfl
        | some j => exact absurd (h3.symm.trans h4.1) zero_ne_one
      | some j =>
        cases o' with
        | none => exact absurd (h4.symm.trans h3.1) zero_ne_one
        | some j' =>
          have h5 := h3.2.symm.trans h4.2
          exact congrArg some (Fin.ext (by omega))
    · rw [path_move hL o z hz']
      exact h

/-- **The distance is at least `L + 1`.** -/
theorem annulus_distance_ge (hL : 1 ≤ L) : ((L + 1 : ℕ) : ℕ∞) ≤ ((annulus L hL).list Eq).distance := by
  refine (annulus L hL).distance_ge (L + 1) (annulus_X hL) fun z hb hw => annulus_Z hL z fun i => ?_
  rcases i with b | w
  · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (hb b)
    change (if (annulus L hL).own q = b then (1 : ZMod 2) else 0) * z q = _
    rw [ite_mul, one_mul, zero_mul]
  · exact hw w

end Coordinates

end C3.Annulus
