import C3.New.BellChains

/-!
# Tiles, routing qubits and paths

The tiles of Appendix E have `4 × 4` sites.  The site `(0, 0)` holds a data qubit, and the five routing qubits `N`, `E`, `S`, `W`, `T` lie at
`(0, 2)`, `(2, 3)`, `(3, 2)`, `(2, 0)` and `(0, 1)`.  `way α β` is a path of at most four edges between two of them that avoids `(0, 0)`:
three exchanges move the state at `α` to a neighbor of `β`.  `tile_round` turns such routes in distinct tiles into the CNOT gates from `α` to
`β`, in `9 + 1 + 9` layers.

`rowAt` and `colAt` describe the path of a pair of data qubits: horizontally from the tile of the first one to the column `κ`, vertically to the
row of the second one, and horizontally to its tile.
-/

set_option linter.unusedSectionVars false

namespace C3.Slots

open IntrinsicCutCost Matrix IntrinsicCost C3.Symplectic
open C3.Fixed (Op Route)

/-! ### Inside a tile -/

/-- The routing qubits of a tile. -/
inductive Port
  | N | E | S | W | T
  deriving DecidableEq

instance : Fintype Port where
  elems := {.N, .E, .S, .W, .T}
  complete := by
    intro x
    cases x <;> decide

/-- A site of a tile, by row and column. -/
abbrev Cell := Fin 4 × Fin 4

/-- The sites of the routing qubits. -/
def Port.cell : Port → Cell
  | N => (0, 2)
  | E => (2, 3)
  | S => (3, 2)
  | W => (2, 0)
  | T => (0, 1)

lemma cell_injective : Function.Injective Port.cell := by decide

lemma cell_ne_data : ∀ α : Port, α.cell ≠ (0, 0) := by decide

/-- The way of a state from the routing qubit `α` to a neighbor of `β`, by at most three exchanges. -/
def way : Port → Port → Fin 4 → Cell
  | .N, .E => ![(0, 2), (1, 2), (2, 2), (2, 2)]
  | .N, .S => ![(0, 2), (1, 2), (2, 2), (2, 2)]
  | .N, .W => ![(0, 2), (1, 2), (1, 1), (2, 1)]
  | .N, .T => ![(0, 2), (0, 2), (0, 2), (0, 2)]
  | .E, .N => ![(2, 3), (2, 2), (1, 2), (1, 2)]
  | .E, .S => ![(2, 3), (2, 2), (2, 2), (2, 2)]
  | .E, .W => ![(2, 3), (2, 2), (2, 1), (2, 1)]
  | .E, .T => ![(2, 3), (2, 2), (2, 1), (1, 1)]
  | .S, .N => ![(3, 2), (2, 2), (1, 2), (1, 2)]
  | .S, .E => ![(3, 2), (2, 2), (2, 2), (2, 2)]
  | .S, .W => ![(3, 2), (2, 2), (2, 1), (2, 1)]
  | .S, .T => ![(3, 2), (2, 2), (2, 1), (1, 1)]
  | .W, .N => ![(2, 0), (2, 1), (1, 1), (1, 2)]
  | .W, .E => ![(2, 0), (2, 1), (2, 2), (2, 2)]
  | .W, .S => ![(2, 0), (2, 1), (2, 2), (2, 2)]
  | .W, .T => ![(2, 0), (2, 1), (1, 1), (1, 1)]
  | .T, .N => ![(0, 1), (0, 1), (0, 1), (0, 1)]
  | .T, .E => ![(0, 1), (1, 1), (1, 2), (2, 2)]
  | .T, .S => ![(0, 1), (1, 1), (1, 2), (2, 2)]
  | .T, .W => ![(0, 1), (1, 1), (2, 1), (2, 1)]
  | α, _ => fun _ => α.cell

/-- Neighbors in a tile. -/
def Near (l l' : Cell) : Prop :=
  (l.1.val + 1 = l'.1.val ∨ l'.1.val + 1 = l.1.val) ∧ l.2 = l'.2 ∨ l.1 = l'.1 ∧ (l.2.val + 1 = l'.2.val ∨ l'.2.val + 1 = l.2.val)

instance : DecidableRel Near := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **Any two routing qubits of a tile are connected by a path of at most four edges through its ancilla qubits.** -/
lemma way_path : ∀ α β : Port, α ≠ β → way α β 0 = α.cell ∧
    (∀ k : Fin 3, way α β k.castSucc = way α β k.succ ∨ Near (way α β k.castSucc) (way α β k.succ)) ∧
    Near (way α β 3) β.cell ∧ ∀ k, way α β k ≠ β.cell ∧ way α β k ≠ (0, 0) := by decide

/-- The `k`-th exchange on the way from `α` to `β`. -/
def mv (α β : Port) (k : Fin 3) (l : Cell) : Cell :=
  if l = way α β k.castSucc then way α β k.succ else if l = way α β k.succ then way α β k.castSucc else l

set_option maxRecDepth 4000 in
lemma mv_mv : ∀ (α β : Port) (k : Fin 3) (l : Cell), mv α β k (mv α β k l) = l := by decide +kernel

set_option maxRecDepth 4000 in
lemma mv_near : ∀ (α β : Port) (k : Fin 3) (l : Cell), mv α β k l = l ∨ Near l (mv α β k l) := by decide +kernel

/-- No exchange moves the data qubit. -/
lemma mv_data : ∀ (α β : Port) (k : Fin 3), mv α β k (0, 0) = (0, 0) := by decide +kernel

lemma mv_back : ∀ α β : Port, α ≠ β → mv α β 0 (mv α β 1 (mv α β 2 (way α β 3))) = α.cell ∧ mv α β 0 (mv α β 1 (mv α β 2 β.cell)) = β.cell := by
  decide +kernel

/-! ### One round of the preparation in all tiles -/

section Round

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Q : Type} {κ : Type} [Fintype κ]

open Classical in
/-- The `k`-th exchange in every tile that holds a pair. -/
noncomputable def moves (tl : κ → Q) (pa pb : κ → Port) (k : Fin 3) (x : Q × Cell) : Q × Cell :=
  if h : ∃ j, tl j = x.1 then (x.1, mv (pa h.choose) (pb h.choose) k x.2) else x

lemma moves_apply {tl : κ → Q} (htl : Function.Injective tl) (pa pb : κ → Port) (k : Fin 3) (j : κ) (l : Cell) :
    moves tl pa pb k (tl j, l) = (tl j, mv (pa j) (pb j) k l) := by
  have h : ∃ j', tl j' = (tl j, l).1 := ⟨j, rfl⟩
  unfold moves
  rw [dif_pos h, htl h.choose_spec]

lemma moves_involutive (tl : κ → Q) (pa pb : κ → Port) (k : Fin 3) : Function.Involutive (moves tl pa pb k) := by
  classical
  intro x
  by_cases h : ∃ j, tl j = x.1
  · have h1 : moves tl pa pb k x = (x.1, mv (pa h.choose) (pb h.choose) k x.2) := dif_pos h
    rw [h1]
    refine (dif_pos h).trans ?_
    exact Prod.ext rfl (mv_mv (pa h.choose) (pb h.choose) k x.2)
  · have h1 : moves tl pa pb k x = x := dif_neg h
    rw [h1, h1]

/-- **One round of CNOT gates in distinct tiles**: the state at the first routing qubit is moved next to the second one, a CNOT gate acts, and the
exchanges are undone.  Each exchange takes three layers of CNOT gates. -/
theorem tile_round (tl : κ → Q) (htl : Function.Injective tl) (pa pb : κ → Port) (hp : ∀ j, pa j ≠ pb j) (σ : Q × Cell ↪ V)
    (hσ : ∀ t l l', Near l l' → G.Adj (σ (t, l)) (σ (t, l'))) :
    Impl G (detM (addF (fun j => σ (tl j, (pa j).cell)) fun j => σ (tl j, (pb j).cell))) 19 := by
  classical
  let H : SimpleGraph (Q × Cell) := G.comap σ
  let τ := moves tl pa pb
  have hτ : ∀ k, Function.Involutive (τ k) := moves_involutive tl pa pb
  have hadj : ∀ k x, τ k x = x ∨ H.Adj x (τ k x) := by
    intro k x
    by_cases h : ∃ j, tl j = x.1
    · have h1 : τ k x = (x.1, mv (pa h.choose) (pb h.choose) k x.2) := dif_pos h
      rw [h1]
      rcases mv_near (pa h.choose) (pb h.choose) k x.2 with h2 | h2
      · exact Or.inl (Prod.ext rfl h2)
      · exact Or.inr (hσ _ _ _ h2)
    · exact Or.inl (dif_neg h)
  have r1 : Route H 3 (((id ∘ τ 0) ∘ τ 1) ∘ τ 2) :=
    ((Route.nil.round (τ 0) (hτ 0) (hadj 0)).round (τ 1) (hτ 1) (hadj 1)).round (τ 2) (hτ 2) (hadj 2)
  have r2 : Route H 3 (((id ∘ τ 2) ∘ τ 1) ∘ τ 0) :=
    ((Route.nil.round (τ 2) (hτ 2) (hadj 2)).round (τ 1) (hτ 1) (hadj 1)).round (τ 0) (hτ 0) (hadj 0)
  obtain ⟨F, hF, hF1, hF2⟩ := r1.map σ fun _ _ h => h
  obtain ⟨F', hF', hF1', hF2'⟩ := r2.map σ fun _ _ h => h
  have hFF : ∀ v, F (F' v) = v := by
    intro v
    by_cases hv : v ∈ Set.range σ
    · obtain ⟨x, rfl⟩ := hv
      rw [hF1', hF1]
      change σ (τ 0 (τ 1 (τ 2 (τ 2 (τ 1 (τ 0 x)))))) = σ x
      rw [hτ 2, hτ 1, hτ 0]
    · rw [hF2' v hv, hF2 v hv]
  have hFF' : ∀ v, F' (F v) = v := by
    intro v
    by_cases hv : v ∈ Set.range σ
    · obtain ⟨x, rfl⟩ := hv
      rw [hF1, hF1']
      change σ (τ 2 (τ 1 (τ 0 (τ 0 (τ 1 (τ 2 x)))))) = σ x
      rw [hτ 0, hτ 1, hτ 2]
    · rw [hF2 v hv, hF2' v hv]
  let c : κ → V := fun j => σ (tl j, way (pa j) (pb j) 3)
  let b : κ → V := fun j => σ (tl j, (pb j).cell)
  have hc : ∀ j, F (c j) = σ (tl j, (pa j).cell) := by
    intro j
    refine (hF1 _).trans (congrArg σ ?_)
    change moves tl pa pb 0 (moves tl pa pb 1 (moves tl pa pb 2 (tl j, way (pa j) (pb j) 3))) = _
    rw [moves_apply htl, moves_apply htl, moves_apply htl, (mv_back _ _ (hp j)).1]
  have hb : ∀ j, F (b j) = b j := by
    intro j
    refine (hF1 _).trans (congrArg σ ?_)
    change moves tl pa pb 0 (moves tl pa pb 1 (moves tl pa pb 2 (tl j, (pb j).cell))) = _
    rw [moves_apply htl, moves_apply htl, moves_apply htl, (mv_back _ _ (hp j)).2]
  have hci : Function.Injective c := fun i j h => htl (congrArg Prod.fst (σ.injective h))
  have hbi : Function.Injective b := fun i j h => htl (congrArg Prod.fst (σ.injective h))
  have hcb : ∀ i j, c i ≠ b j := by
    intro i j h
    have h1 := σ.injective h
    have h2 : i = j := htl (congrArg Prod.fst h1)
    subst h2
    exact ((way_path _ _ (hp i)).2.2.2 3).1 (congrArg Prod.snd h1)
  have hcn : ∀ j, G.Adj (c j) (b j) := fun j => hσ _ _ _ (way_path _ _ (hp j)).2.2.1
  refine ((((Impl.route hF).comp (Impl.cnots c b hci hbi hcb hcn)).comp (Impl.route hF')).mono (by omega)).congr ?_
  rw [detM_mul, detM_mul]
  congr 1
  funext z
  funext v
  change z (F (F' v)) + (∑ j, if b j = F' v then z (F (c j)) else 0) = z v + ∑ j, if σ (tl j, (pb j).cell) = v then z (σ (tl j, (pa j).cell)) else 0
  rw [hFF]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · have h1 := congrArg F h
    rwa [hb, hFF] at h1
  · have h1 : b j = v := h
    calc b j = F' (F (b j)) := (hFF' _).symm
      _ = F' v := by rw [hb, h1]

end Round

/-! ### Paths of tiles -/

/-- The distance of two rows or columns. -/
def dst (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- The position after `k` steps from `x` toward `y`. -/
def tow (x y k : ℕ) : ℕ := if x ≤ y then (if x + k ≤ y then x + k else y) else if y + k ≤ x then x - k else y

lemma tow_zero (x y : ℕ) : tow x y 0 = x := by
  unfold tow
  split_ifs <;> omega

lemma tow_end {x y k : ℕ} (h : dst x y ≤ k) : tow x y k = y := by
  unfold dst at h
  unfold tow
  split_ifs <;> omega

lemma tow_inj {x y k k' : ℕ} (hk : k ≤ dst x y) (hk' : k' ≤ dst x y) (h : tow x y k = tow x y k') : k = k' := by
  unfold dst at hk hk'
  unfold tow at h
  split_ifs at h <;> omega

lemma tow_succ {x y k : ℕ} (h : k < dst x y) : tow x y (k + 1) = tow x y k + 1 ∨ tow x y k = tow x y (k + 1) + 1 := by
  unfold dst at h
  unfold tow
  split_ifs <;> omega

lemma tow_lt {x y k q : ℕ} (hx : x < q) (hy : y < q) : tow x y k < q := by
  unfold tow
  split_ifs <;> omega

lemma dst_eq_zero {x y : ℕ} (h : x = y) : dst x y = 0 := by
  unfold dst
  omega

section Path

variable (r₁ s₁ r₂ s₂ κ : ℕ)

/-- The number of steps of the path. -/
def len : ℕ := dst s₁ κ + dst r₁ r₂ + dst κ s₂

/-- The path from the tile `(r₁, s₁)` along its row to the column `κ`, along this column to the row `r₂`, and along this row to `(r₂, s₂)`. -/
def tileAt (k : ℕ) : ℕ × ℕ :=
  (tow r₁ r₂ (k - dst s₁ κ), if k ≤ dst s₁ κ + dst r₁ r₂ then tow s₁ κ k else tow κ s₂ (k - dst s₁ κ - dst r₁ r₂))

variable {r₁ s₁ r₂ s₂ κ}

lemma tileAt_A {k : ℕ} (h : k ≤ dst s₁ κ) : tileAt r₁ s₁ r₂ s₂ κ k = (r₁, tow s₁ κ k) := by
  unfold tileAt
  rw [Nat.sub_eq_zero_of_le h, tow_zero, if_pos (by omega)]

lemma tileAt_B {k : ℕ} (h : k ≤ dst r₁ r₂) : tileAt r₁ s₁ r₂ s₂ κ (dst s₁ κ + k) = (tow r₁ r₂ k, κ) := by
  unfold tileAt
  rw [Nat.add_sub_cancel_left, if_pos (by omega), tow_end (x := s₁) (y := κ) (by omega)]

lemma tileAt_C (k : ℕ) : tileAt r₁ s₁ r₂ s₂ κ (dst s₁ κ + dst r₁ r₂ + k) = (r₂, tow κ s₂ k) := by
  unfold tileAt
  have e1 : dst s₁ κ + dst r₁ r₂ + k - dst s₁ κ = dst r₁ r₂ + k := by omega
  rw [e1, tow_end (by omega)]
  split_ifs with h
  · have h1 : k = 0 := by omega
    subst h1
    rw [tow_zero, tow_end (by omega)]
  · congr 2
    omega

/-- The three parts of a path. -/
lemma parts (r₁ s₁ r₂ κ k : ℕ) : k ≤ dst s₁ κ ∨ (∃ j, j ≤ dst r₁ r₂ ∧ k = dst s₁ κ + j) ∨ ∃ j, k = dst s₁ κ + dst r₁ r₂ + j := by
  by_cases h1 : k ≤ dst s₁ κ
  · exact Or.inl h1
  · by_cases h2 : k ≤ dst s₁ κ + dst r₁ r₂
    · exact Or.inr (Or.inl ⟨k - dst s₁ κ, by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨k - (dst s₁ κ + dst r₁ r₂), by omega⟩)

lemma tileAt_zero : tileAt r₁ s₁ r₂ s₂ κ 0 = (r₁, s₁) := by
  rw [tileAt_A (Nat.zero_le _), tow_zero]

lemma tileAt_len : tileAt r₁ s₁ r₂ s₂ κ (len r₁ s₁ r₂ s₂ κ) = (r₂, s₂) := by
  unfold len
  rw [tileAt_C, tow_end (le_refl _)]

lemma tileAt_lt {q k : ℕ} (h1 : r₁ < q) (h2 : s₁ < q) (h3 : r₂ < q) (h4 : s₂ < q) (h5 : κ < q) :
    (tileAt r₁ s₁ r₂ s₂ κ k).1 < q ∧ (tileAt r₁ s₁ r₂ s₂ κ k).2 < q := by
  unfold tileAt
  refine ⟨tow_lt h1 h3, ?_⟩
  change (if _ then _ else _) < q
  split_ifs
  · exact tow_lt h2 h5
  · exact tow_lt h5 h4

/-- Two tiles that share a side. -/
def Next (P P' : ℕ × ℕ) : Prop :=
  (P'.1 = P.1 ∧ (P'.2 = P.2 + 1 ∨ P.2 = P'.2 + 1)) ∨ (P'.2 = P.2 ∧ (P'.1 = P.1 + 1 ∨ P.1 = P'.1 + 1))

lemma Next.symm {P P' : ℕ × ℕ} (h : Next P P') : Next P' P := by
  unfold Next at *
  omega

lemma tileAt_next {k : ℕ} (hk : k < len r₁ s₁ r₂ s₂ κ) : Next (tileAt r₁ s₁ r₂ s₂ κ k) (tileAt r₁ s₁ r₂ s₂ κ (k + 1)) := by
  unfold len at hk
  by_cases h1 : k < dst s₁ κ
  · rw [tileAt_A (by omega), tileAt_A (by omega)]
    exact Or.inl ⟨rfl, tow_succ h1⟩
  · by_cases h2 : k < dst s₁ κ + dst r₁ r₂
    · obtain ⟨j, rfl⟩ : ∃ j, k = dst s₁ κ + j := ⟨k - dst s₁ κ, by omega⟩
      rw [tileAt_B (by omega), Nat.add_assoc, tileAt_B (by omega)]
      exact Or.inr ⟨rfl, tow_succ (by omega)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = dst s₁ κ + dst r₁ r₂ + j := ⟨k - (dst s₁ κ + dst r₁ r₂), by omega⟩
      rw [tileAt_C, Nat.add_assoc, tileAt_C]
      exact Or.inl ⟨rfl, tow_succ (by omega)⟩

/-- **A path visits every tile at most once.**  For two data qubits in the same row, `κ` is the column of the first one. -/
lemma tileAt_inj (hκ : r₁ = r₂ → κ = s₁) {k k' : ℕ} (hk : k ≤ len r₁ s₁ r₂ s₂ κ) (hk' : k' ≤ len r₁ s₁ r₂ s₂ κ)
    (h : tileAt r₁ s₁ r₂ s₂ κ k = tileAt r₁ s₁ r₂ s₂ κ k') : k = k' := by
  unfold len at hk hk'
  by_cases hr : r₁ = r₂
  · have e1 := dst_eq_zero (hκ hr).symm
    have e2 := dst_eq_zero hr
    have h1 := tileAt_C (r₁ := r₁) (s₁ := s₁) (r₂ := r₂) (s₂ := s₂) (κ := κ) k
    have h2 := tileAt_C (r₁ := r₁) (s₁ := s₁) (r₂ := r₂) (s₂ := s₂) (κ := κ) k'
    simp only [e1, e2, Nat.zero_add] at h1 h2
    rw [h1, h2] at h
    exact tow_inj (by omega) (by omega) (congrArg Prod.snd h)
  · -- it is enough to consider `k ≤ k'`
    have key : ∀ k k' : ℕ, k ≤ k' → k' ≤ dst s₁ κ + dst r₁ r₂ + dst κ s₂ → tileAt r₁ s₁ r₂ s₂ κ k = tileAt r₁ s₁ r₂ s₂ κ k' → k = k' := by
      intro k k' hle hk' h
      rcases parts r₁ s₁ r₂ κ k with h1 | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
      · rcases parts r₁ s₁ r₂ κ k' with h2 | ⟨j', hj', rfl⟩ | ⟨j', rfl⟩
        · rw [tileAt_A h1, tileAt_A h2] at h
          exact tow_inj h1 h2 (congrArg Prod.snd h)
        · rw [tileAt_A h1, tileAt_B hj'] at h
          have h3 : tow r₁ r₂ 0 = tow r₁ r₂ j' := (tow_zero _ _).trans (congrArg Prod.fst h)
          have h4 := tow_inj (Nat.zero_le _) hj' h3
          have h5 : tow s₁ κ k = tow s₁ κ (dst s₁ κ) := (congrArg Prod.snd h).trans (tow_end (le_refl _)).symm
          have h6 := tow_inj h1 (le_refl _) h5
          omega
        · rw [tileAt_A h1, tileAt_C] at h
          exact absurd (congrArg Prod.fst h) hr
      · rcases parts r₁ s₁ r₂ κ k' with h2 | ⟨j', hj', rfl⟩ | ⟨j', rfl⟩
        · have h3 : j = 0 := by omega
          subst h3
          omega
        · rw [tileAt_B hj, tileAt_B hj'] at h
          have := tow_inj hj hj' (congrArg Prod.fst h)
          omega
        · rw [tileAt_B hj, tileAt_C] at h
          have h3 : tow r₁ r₂ j = tow r₁ r₂ (dst r₁ r₂) := (congrArg Prod.fst h).trans (tow_end (le_refl _)).symm
          have h4 := tow_inj hj (le_refl _) h3
          have h5 : tow κ s₂ 0 = tow κ s₂ j' := (tow_zero _ _).trans (congrArg Prod.snd h)
          have h6 := tow_inj (Nat.zero_le _) (by omega) h5
          omega
      · rcases parts r₁ s₁ r₂ κ k' with h2 | ⟨j', hj', rfl⟩ | ⟨j', rfl⟩
        · omega
        · omega
        · rw [tileAt_C, tileAt_C] at h
          have := tow_inj (by omega) (by omega) (congrArg Prod.snd h)
          omega
    rcases le_total k k' with hle | hle
    · exact key k k' hle hk' h
    · exact (key k' k hle hk h.symm).symm

/-- Outside its two rows a path runs along its own column. -/
lemma tileAt_col {k : ℕ} (hk : k ≤ len r₁ s₁ r₂ s₂ κ) (h1 : (tileAt r₁ s₁ r₂ s₂ κ k).1 ≠ r₁) (h2 : (tileAt r₁ s₁ r₂ s₂ κ k).1 ≠ r₂) :
    0 < k ∧ k < len r₁ s₁ r₂ s₂ κ ∧ r₁ ≠ r₂ ∧ (tileAt r₁ s₁ r₂ s₂ κ k).2 = κ ∧ (tileAt r₁ s₁ r₂ s₂ κ (k - 1)).2 = κ ∧
      (tileAt r₁ s₁ r₂ s₂ κ (k + 1)).2 = κ := by
  unfold len at *
  rcases parts r₁ s₁ r₂ κ k with h | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
  · rw [tileAt_A h] at h1
    exact absurd rfl h1
  · rw [tileAt_B hj] at h1 h2 ⊢
    have h3 : j ≠ 0 := by
      rintro rfl
      exact h1 (tow_zero _ _)
    have h4 : j ≠ dst r₁ r₂ := by
      rintro rfl
      exact h2 (tow_end (le_refl _))
    have e1 : dst s₁ κ + j - 1 = dst s₁ κ + (j - 1) := by omega
    have e2 : dst s₁ κ + j + 1 = dst s₁ κ + (j + 1) := by omega
    rw [e1, e2, tileAt_B (by omega), tileAt_B (by omega)]
    refine ⟨by omega, by omega, fun h => ?_, rfl, rfl, rfl⟩
    rw [dst_eq_zero h] at hj
    omega
  · rw [tileAt_C] at h2
    exact absurd rfl h2

/-- In its two rows, and away from its own column, a path runs horizontally. -/
lemma tileAt_row (hκ : r₁ = r₂ → κ = s₁) {k : ℕ} (hk : k ≤ len r₁ s₁ r₂ s₂ κ) (h1 : (tileAt r₁ s₁ r₂ s₂ κ k).1 = r₁ ∨ (tileAt r₁ s₁ r₂ s₂ κ k).1 = r₂)
    (h2 : (tileAt r₁ s₁ r₂ s₂ κ k).2 ≠ κ ∨ r₁ = r₂) :
    (k < len r₁ s₁ r₂ s₂ κ → (tileAt r₁ s₁ r₂ s₂ κ (k + 1)).2 ≠ (tileAt r₁ s₁ r₂ s₂ κ k).2) ∧
      (0 < k → (tileAt r₁ s₁ r₂ s₂ κ (k - 1)).2 ≠ (tileAt r₁ s₁ r₂ s₂ κ k).2) := by
  -- a horizontal step
  have hstep : ∀ {x y k : ℕ}, k < dst x y → tow x y (k + 1) ≠ tow x y k := fun h => by
    have := tow_succ h
    omega
  by_cases hr : r₁ = r₂
  · have e1 := dst_eq_zero (hκ hr).symm
    have e2 := dst_eq_zero hr
    have e3 : ∀ j, tileAt r₁ s₁ r₂ s₂ κ j = (r₂, tow κ s₂ j) := by
      intro j
      have h1 := tileAt_C (r₁ := r₁) (s₁ := s₁) (r₂ := r₂) (s₂ := s₂) (κ := κ) j
      simpa only [e1, e2, Nat.zero_add] using h1
    unfold len at *
    rw [e3, e3, e3]
    refine ⟨fun h => hstep (by omega), fun h => ?_⟩
    have h3 := hstep (x := κ) (y := s₂) (k := k - 1) (by omega)
    rw [Nat.sub_add_cancel h] at h3
    exact h3.symm
  · have h2' := h2.resolve_right hr
    unfold len at *
    rcases parts r₁ s₁ r₂ κ k with h | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
    · rw [tileAt_A h] at h2' ⊢
      have h3 : k ≠ dst s₁ κ := by
        rintro rfl
        exact h2' (tow_end (le_refl _))
      rw [tileAt_A (by omega), tileAt_A (by omega)]
      refine ⟨fun _ => hstep (by omega), fun h0 => ?_⟩
      have h4 := hstep (x := s₁) (y := κ) (k := k - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h4
      exact h4.symm
    · rw [tileAt_B hj] at h2'
      exact absurd rfl h2'
    · rw [tileAt_C] at h2' ⊢
      have h3 : j ≠ 0 := by
        rintro rfl
        exact h2' (tow_zero _ _)
      have e1 : dst s₁ κ + dst r₁ r₂ + j - 1 = dst s₁ κ + dst r₁ r₂ + (j - 1) := by omega
      rw [e1, tileAt_C, Nat.add_assoc (dst s₁ κ + dst r₁ r₂) j 1, tileAt_C]
      refine ⟨fun _ => hstep (by omega), fun _ => ?_⟩
      have h4 := hstep (x := κ) (y := s₂) (k := j - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h4
      exact h4.symm

end Path

/-! ### Sides of tiles -/

/-- The routing qubit of the tile `P` on the side of the tile `P'`. -/
def side (P P' : ℕ × ℕ) : Port := if P.2 < P'.2 then .E else if P'.2 < P.2 then .W else if P.1 < P'.1 then .S else .N

lemma side_ne_T (P P' : ℕ × ℕ) : side P P' ≠ .T := by
  unfold side
  split_ifs <;> decide

lemma side_inj {P P' P'' : ℕ × ℕ} (h : Next P P') (h' : Next P P'') (hs : side P P' = side P P'') : P' = P'' := by
  unfold side at hs
  unfold Next at h h'
  refine Prod.ext ?_ ?_ <;> split_ifs at hs <;> omega

/-- A vertical step uses the routing qubits `N` and `S`, a horizontal one `E` and `W`. -/
lemma side_vert {P P' : ℕ × ℕ} (h : P'.2 = P.2) : side P P' = .N ∨ side P P' = .S := by
  unfold side
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma side_hor {P P' : ℕ × ℕ} (h : P'.2 ≠ P.2) : side P P' = .E ∨ side P P' = .W := by
  unfold side
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega
  · omega

/-! ### Tiles of the grid -/

section Grid

variable {a b q : ℕ}

/-- The site of a cell of a tile. -/
def tileSite (hqa : 4 * q ≤ a) (hqb : 4 * q ≤ b) : (Fin q × Fin q) × Cell ↪ Fin a × Fin b where
  toFun x := (⟨4 * x.1.1.val + x.2.1.val, by omega⟩, ⟨4 * x.1.2.val + x.2.2.val, by omega⟩)
  inj' := by
    rintro ⟨⟨R, S⟩, ⟨r, s⟩⟩ ⟨⟨R', S'⟩, ⟨r', s'⟩⟩ h
    have h1 := congrArg (fun v : Fin a × Fin b => v.1.val) h
    have h2 := congrArg (fun v : Fin a × Fin b => v.2.val) h
    simp only at h1 h2
    refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega

variable (hqa : 4 * q ≤ a) (hqb : 4 * q ≤ b)

lemma tileSite_near (t : Fin q × Fin q) (l l' : Cell) (h : Near l l') :
    (gridGraph a b).Adj (tileSite hqa hqb (t, l)) (tileSite hqa hqb (t, l')) := by
  refine gridGraph_adj_iff.mpr ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · change 4 * t.1.val + l.1.val + 1 = 4 * t.1.val + l'.1.val ∨ 4 * t.1.val + l'.1.val + 1 = 4 * t.1.val + l.1.val
      omega
    · exact Fin.ext (by change 4 * t.2.val + l.2.val = 4 * t.2.val + l'.2.val; rw [h2])
  · refine Or.inr ⟨?_, ?_⟩
    · change 4 * t.2.val + l.2.val + 1 = 4 * t.2.val + l'.2.val ∨ 4 * t.2.val + l'.2.val + 1 = 4 * t.2.val + l.2.val
      omega
    · exact Fin.ext (by change 4 * t.1.val + l.1.val = 4 * t.1.val + l'.1.val; rw [h1])

/-- **Facing routing qubits of adjacent tiles are nearest neighbors.** -/
lemma tileSite_face (P P' : Fin q × Fin q) (h : Next (P.1.val, P.2.val) (P'.1.val, P'.2.val)) :
    (gridGraph a b).Adj (tileSite hqa hqb (P, (side (P.1.val, P.2.val) (P'.1.val, P'.2.val)).cell))
      (tileSite hqa hqb (P', (side (P'.1.val, P'.2.val) (P.1.val, P.2.val)).cell)) := by
  refine gridGraph_adj_iff.mpr ?_
  unfold Next at h
  simp only at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have e1 : side (P.1.val, P.2.val) (P'.1.val, P'.2.val) = .E := if_pos (by change P.2.val < P'.2.val; omega)
    have e2 : side (P'.1.val, P'.2.val) (P.1.val, P.2.val) = .W :=
      (if_neg (by change ¬ P'.2.val < P.2.val; omega)).trans (if_pos (by change P.2.val < P'.2.val; omega))
    rw [e1, e2]
    exact Or.inr ⟨Or.inl (by change 4 * P.2.val + 3 + 1 = 4 * P'.2.val + 0; omega), Fin.ext (by change 4 * P.1.val + 2 = 4 * P'.1.val + 2; omega)⟩
  · have e1 : side (P.1.val, P.2.val) (P'.1.val, P'.2.val) = .W :=
      (if_neg (by change ¬ P.2.val < P'.2.val; omega)).trans (if_pos (by change P'.2.val < P.2.val; omega))
    have e2 : side (P'.1.val, P'.2.val) (P.1.val, P.2.val) = .E := if_pos (by change P'.2.val < P.2.val; omega)
    rw [e1, e2]
    exact Or.inr ⟨Or.inr (by change 4 * P'.2.val + 3 + 1 = 4 * P.2.val + 0; omega), Fin.ext (by change 4 * P.1.val + 2 = 4 * P'.1.val + 2; omega)⟩
  · have e1 : side (P.1.val, P.2.val) (P'.1.val, P'.2.val) = .S :=
      (if_neg (by change ¬ P.2.val < P'.2.val; omega)).trans
        ((if_neg (by change ¬ P'.2.val < P.2.val; omega)).trans (if_pos (by change P.1.val < P'.1.val; omega)))
    have e2 : side (P'.1.val, P'.2.val) (P.1.val, P.2.val) = .N :=
      (if_neg (by change ¬ P'.2.val < P.2.val; omega)).trans
        ((if_neg (by change ¬ P.2.val < P'.2.val; omega)).trans (if_neg (by change ¬ P'.1.val < P.1.val; omega)))
    rw [e1, e2]
    exact Or.inl ⟨Or.inl (by change 4 * P.1.val + 3 + 1 = 4 * P'.1.val + 0; omega), Fin.ext (by change 4 * P.2.val + 2 = 4 * P'.2.val + 2; omega)⟩
  · have e1 : side (P.1.val, P.2.val) (P'.1.val, P'.2.val) = .N :=
      (if_neg (by change ¬ P.2.val < P'.2.val; omega)).trans
        ((if_neg (by change ¬ P'.2.val < P.2.val; omega)).trans (if_neg (by change ¬ P.1.val < P'.1.val; omega)))
    have e2 : side (P'.1.val, P'.2.val) (P.1.val, P.2.val) = .S :=
      (if_neg (by change ¬ P'.2.val < P.2.val; omega)).trans
        ((if_neg (by change ¬ P.2.val < P'.2.val; omega)).trans (if_pos (by change P'.1.val < P.1.val; omega)))
    rw [e1, e2]
    exact Or.inl ⟨Or.inr (by change 4 * P'.1.val + 3 + 1 = 4 * P.1.val + 0; omega), Fin.ext (by change 4 * P.2.val + 2 = 4 * P'.2.val + 2; omega)⟩

end Grid

end C3.Slots
