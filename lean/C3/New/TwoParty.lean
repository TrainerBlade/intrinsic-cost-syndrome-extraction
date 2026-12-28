import C3.New.Registers
import C3.New.ResourceState

/-!
# Two parties that share Bell pairs or apply operations across the bipartition

* `Proto`: the protocols of Definition 8, for any number of parties.  Bell pairs between parties and arbitrary product states of
  the other ancilla qubits at the start; arbitrary operations of one party on any number of its qubits; two-qubit operations
  between parties, on the endpoints of a given edge when the edges are specified.  An endpoint may be a data qubit.
* `count_run`, `rank_general`, `lower`: the lower bounds, for every branch and every division of the parties.
* `permLayer`, `relocate`: every party can move its qubits at no cost, in particular from the endpoints of the edges to storage.
* `interaction_required`: Theorem 9 for arbitrary commuting lists of signed checks.
-/

set_option linter.unusedSectionVars false

namespace C3.TwoParty

open IntrinsicCutCost IntrinsicCost Matrix Finset C3.Locc CheckP10

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P] {own : D → P} {anc : P → ℕ}
  {R : Type} {ok : QOp (NQ D P anc) → Prop}

/-! ### Rank across a division of the parties -/

open Classical in
/-- An operation between two parties is a two-qubit operation, and an operation of one party has no bound on its size. -/
lemma layer_rank (hok : ∀ p, ok p → NetOk own anc none p) (S : Finset P) (k : ℕ) (hk : k = 1 ∨ k = 2) (L : GLayer (NQ D P anc) ok)
    (hr : ∀ i, (L.prim i).Crosses (zone own anc S) → k = 1 → (L.prim i).IsRankTwo) (o : L.Out) (α : L.KIdx) :
    t35_SR (zone own anc S) ((2 ^ k) ^ (univ.filter fun i => (L.prim i).Crosses (zone own anc S)).card) (L.op o α) := by
  classical
  let b := fun i => if (L.prim i).Crosses (zone own anc S) then (2 : ℕ) ^ k else 1
  suffices h : ∀ i, t35_SR (zone own anc S) (b i) (embedOp (L.prim i).sites ((L.prim i).kraus (o i) (α i))) by
    have hh := t35_SR_list (zone own anc S) L.m _ b h
    simp only [b, Finset.prod_ite, Finset.prod_const, one_pow, mul_one] at hh
    exact hh
  intro i
  set p := L.prim i with hp
  by_cases hc : p.Crosses (zone own anc S)
  · have hb : b i = 2 ^ k := if_pos hc
    rw [hb]
    rcases hok _ (L.prim_ok i) with ⟨party, h⟩ | ⟨h2, -, -⟩
    · obtain ⟨u, hu, v, hv, hu', hv'⟩ := hc
      exact absurd (mem_zone.mpr (show nOwner own v ∈ S by rw [h v hv, ← h u hu]; exact mem_zone.mp hu')) hv'
    · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
      have he : HwLocal (⊤ : SimpleGraph (NQ D P anc)) p := Or.inr ⟨x, y, by simpa using hxy, hs⟩
      rcases hk with rfl | rfl
      · exact f1_SR_prim2 _ _ p he hc (hr i hc rfl) _ _
      · have hh := t35_SR_prim _ (zone own anc S) p he (p.kraus (o i) (α i))
        rwa [if_pos hc] at hh
  · have hb : b i = 1 := if_neg hc
    rw [hb]
    by_cases h : ∃ x ∈ p.sites, x ∈ zone own anc S
    · obtain ⟨x, hx, hx'⟩ := h
      refine t35_SR_in _ _ (fun y hy => ?_) _
      by_contra hy'
      exact hc ⟨x, hx, y, hy, hx', hy'⟩
    · push Not at h
      exact t35_SR_out _ _ h _

/-- **The factor of every operation.**  On every branch, the Schmidt rank grows at most by the factor 4 at a two-qubit operation
across the division, and at most by the factor 2 if all of them are CNOT gates, CZ gates or two-qubit Pauli measurements. -/
theorem count_run (hok : ∀ p, ok p → NetOk own anc none p) (S : Finset P) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∀ T : GTree (NQ D P anc) ok R, T.AllPrims (fun p => p.Crosses (zone own anc S) → k = 1 → p.IsRankTwo) → ∀ β : T.Traj,
      t35_SR (zone own anc S) ((2 ^ k) ^ T.countWith (fun p => p.Crosses (zone own anc S)) β) (T.op β)
  | GTree.stop _, _, _ => by simpa [GTree.op, GTree.countWith] using t35_SR_one (zone own anc S)
  | GTree.step L next, h, ⟨o, α, β⟩ => by
      have hh := t35_SR_mul (zone own anc S) (count_run hok S k hk (next o) (h.2 o) β) (layer_rank hok S k hk L h.1 o α)
      simp only [GTree.op, GTree.countWith, pow_add]
      rw [Nat.mul_comm]
      exact hh
  | GTree.coin _ _ _ next, h, ⟨i, β⟩ => t35_SR_smul _ _ (count_run hok S k hk (next i) (h i) β)

/-- The operator on the data qubits of a branch whose operator on all qubits has rank `r` across a division, for a shared state of
rank `m`. -/
theorem rank_general (S : Finset P) {m r : ℕ} {ψ : (NAnc P anc → Fin 2) → ℂ} (hψ : Split S m ψ)
    {M : Matrix (NQ D P anc → Fin 2) (NQ D P anc → Fin 2) ℂ} (hM : t35_SR (zone own anc S) r M) (b : NAnc P anc → Fin 2) :
    (cutMatrix (dataOf own S) (vecOp fun x y => ∑ a, M (Sum.elim x b) (Sum.elim y a) * ψ a)).rank ≤ r * m := by
  classical
  set Q := zone own anc S with hQ
  set U := dataOf own S with hU
  set W := ancOf anc S with hW
  obtain ⟨A, B, hAB⟩ := hM
  obtain ⟨f, g, hf, hg, hfg⟩ := hψ
  let P1 : (↥U → Fin 2) → (NAnc P anc → Fin 2) → (↥Q → Fin 2) := fun x w => restrictCfg Q (Sum.elim (glueCfg U x fun _ => 0) w)
  let P2 : ({q : D // q ∉ U} → Fin 2) → (NAnc P anc → Fin 2) → ({q : NQ D P anc // q ∉ Q} → Fin 2) :=
    fun x w => t35_rV Q (Sum.elim (glueCfg U (fun _ => 0) x) w)
  have h1 : ∀ x y w w', (∀ v : NAnc P anc, v.1 ∈ S → w v = w' v) →
      restrictCfg Q (Sum.elim (glueCfg U x y) w) = P1 x w' := by
    intro x y w w' hw
    funext ⟨q, hq⟩
    rcases q with d | v
    · have h2 : d ∈ U := mem_dataOf.mpr (show own d ∈ S from mem_zone.mp hq)
      simp only [P1, restrictCfg, Sum.elim_inl, glueCfg, dif_pos h2]
    · exact hw v (mem_zone.mp hq)
  have h2 : ∀ x y w w', (∀ v : NAnc P anc, v.1 ∉ S → w v = w' v) →
      t35_rV Q (Sum.elim (glueCfg U x y) w) = P2 y w' := by
    intro x y w w' hw
    funext ⟨q, hq⟩
    rcases q with d | v
    · have h2 : d ∉ U := fun h => hq (mem_zone.mpr (show own d ∈ S from mem_dataOf.mp h))
      simp only [P2, t35_rV, Sum.elim_inl, glueCfg, dif_neg h2]
    · exact hw v fun h => hq (mem_zone.mpr h)
  have h3 : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2) (v : NAnc P anc), v.1 ∈ S →
      glueCfg W a1 a2 v = glueCfg W a1 (fun _ => 0) v := by
    intro a1 a2 v hv
    have h4 : v ∈ W := mem_ancOf.mpr hv
    simp only [glueCfg, dif_pos h4]
  have h3' : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2) (v : NAnc P anc), v.1 ∉ S →
      glueCfg W a1 a2 v = glueCfg W (fun _ => 0) a2 v := by
    intro a1 a2 v hv
    have h4 : v ∉ W := fun h => hv (mem_ancOf.mp h)
    simp only [glueCfg, dif_neg h4]
  let u : Fin r × Fin m → (↥U → Fin 2) × (↥U → Fin 2) → ℂ := fun i p =>
    ∑ a1 : ↥W → Fin 2, A i.1 (P1 p.1 b) (P1 p.2 (glueCfg W a1 fun _ => 0)) * f i.2 (glueCfg W a1 fun _ => 0)
  let v : Fin r × Fin m → ({q : D // q ∉ U} → Fin 2) × ({q : D // q ∉ U} → Fin 2) → ℂ := fun i p =>
    ∑ a2 : {w : NAnc P anc // w ∉ W} → Fin 2, B i.1 (P2 p.1 b) (P2 p.2 (glueCfg W (fun _ => 0) a2)) * g i.2 (glueCfg W (fun _ => 0) a2)
  have h5 : cutMatrix U (vecOp fun x y => ∑ a, M (Sum.elim x b) (Sum.elim y a) * ψ a) = ∑ i, Matrix.vecMulVec (u i) (v i) := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [cutMatrix, vecOp, Matrix.vecMulVec_apply]
    rw [← (t35_split W).symm.sum_comp, Fintype.sum_prod_type]
    have h6 : ∀ (a1 : ↥W → Fin 2) (a2 : {w : NAnc P anc // w ∉ W} → Fin 2),
        M (Sum.elim (glueCfg U p.1 q.1) b) (Sum.elim (glueCfg U p.2 q.2) ((t35_split W).symm (a1, a2))) *
          ψ ((t35_split W).symm (a1, a2)) =
        ∑ i : Fin r × Fin m, (A i.1 (P1 p.1 b) (P1 p.2 (glueCfg W a1 fun _ => 0)) * f i.2 (glueCfg W a1 fun _ => 0)) *
          (B i.1 (P2 q.1 b) (P2 q.2 (glueCfg W (fun _ => 0) a2)) * g i.2 (glueCfg W (fun _ => 0) a2)) := by
      intro a1 a2
      change M (Sum.elim (glueCfg U p.1 q.1) b) (Sum.elim (glueCfg U p.2 q.2) (glueCfg W a1 a2)) * ψ (glueCfg W a1 a2) = _
      rw [hAB, hfg, Matrix.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [hf i _ _ (h3 a1 a2), hg i _ _ (h3' a1 a2)]
      change A j (restrictCfg Q _) (restrictCfg Q _) * B j (t35_rV Q _) (t35_rV Q _) * _ = _
      rw [h1 p.1 q.1 b b fun _ _ => rfl, h1 p.2 q.2 _ _ (h3 a1 a2), h2 p.1 q.1 b b fun _ _ => rfl, h2 p.2 q.2 _ _ (h3' a1 a2)]
      ring
    simp only [h6, u, v, Finset.sum_mul_sum]
    calc ∑ a1, ∑ a2, ∑ i, _ = ∑ a1, ∑ i, ∑ a2, _ := sum_congr rfl fun a1 _ => Finset.sum_comm
      _ = ∑ i, ∑ a1, ∑ a2, _ := Finset.sum_comm
  rw [h5]
  refine (t35_rank_sum_le univ _ fun i => Matrix.rank_vecMulVec_le _ _).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### Mixtures of shared states -/

section Mix

variable {κ : Type} [Fintype κ]

/-- The tree of operations measures the checks `C` exactly when the ancilla qubits start in the mixture of the states `Ψ i`. -/
def ExtractsMix (C : PauliList D) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2)) (Ψ : κ → (NAnc P anc → Fin 2) → ℂ) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ univ.filter (fun β : κ × T.Traj × (NAnc P anc → Fin 2) => T.report β.2.1 = s),
      runK T (Ψ β.1) β.2 * ρ * (runK T (Ψ β.1) β.2)ᴴ = C.proj s * ρ * C.proj s

/-- Every branch of an exact protocol acts as a multiple of the projector for the reported syndrome. -/
theorem scalar_of_mix {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (Ψ : κ → (NAnc P anc → Fin 2) → ℂ) (hex : ExtractsMix C T Ψ) (β : κ × T.Traj × (NAnc P anc → Fin 2)) :
    ∃ c : ℂ, runK T (Ψ β.1) β.2 = c • C.proj (T.report β.2.1) := by
  classical
  set S := univ.filter fun β' : κ × T.Traj × (NAnc P anc → Fin 2) => T.report β'.2.1 = T.report β.2.1
  have h : ∀ ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ,
      ∑ β' : S, runK T (Ψ β'.1.1) β'.1.2 * ρ * (runK T (Ψ β'.1.1) β'.1.2)ᴴ =
        C.proj (T.report β.2.1) * ρ * (C.proj (T.report β.2.1))ᴴ := by
    intro ρ
    rw [t35_proj_herm C hC, ← hex (T.report β.2.1) ρ]
    exact Finset.sum_coe_sort S fun β' => runK T (Ψ β'.1) β'.2 * ρ * (runK T (Ψ β'.1) β'.2)ᴴ
  exact t35_kraus_prop (fun β' : S => runK T (Ψ β'.1.1) β'.1.2) (C.proj (T.report β.2.1)) h
    ⟨β, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- Some branch of an exact protocol occurs. -/
theorem exists_branch_mix {C : PauliList D} (hC : C.Commuting) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (Ψ : κ → (NAnc P anc → Fin 2) → ℂ) (hex : ExtractsMix C T Ψ) : ∃ β : κ × T.Traj × (NAnc P anc → Fin 2), runK T (Ψ β.1) β.2 ≠ 0 := by
  classical
  obtain ⟨-, -, -, h1⟩ := list_rank C hC
  have h2 : ∃ s, C.proj s ≠ 0 := by
    by_contra h
    push Not at h
    simp only [h, sum_const_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s, hs⟩ := h2
  by_contra hcon
  push Not at hcon
  have h3 := hex s 1
  rw [Finset.sum_eq_zero, Matrix.mul_one, IntrinsicCost.Upstream.Corollary39.r36_proj_idem C hC] at h3
  · exact hs h3.symm
  · intro β _
    rw [hcon β, Matrix.zero_mul, Matrix.zero_mul]

/-- **Interaction that every branch needs.**  Across every division `S` of the parties, a branch that occurs uses the initial
entanglement and the operations between the two sides, and `χ` is at most the number of qubits that they can supply. -/
theorem lower {C : PauliList D} (hC : C.Commuting) (hok : ∀ p, ok p → NetOk own anc none p) (S : Finset P) (k : ℕ)
    (hk : k = 1 ∨ k = 2) (T : GTree (NQ D P anc) ok (Fin C.r → ZMod 2))
    (hT : T.AllPrims fun p => p.Crosses (zone own anc S) → k = 1 → p.IsRankTwo) (Ψ : κ → (NAnc P anc → Fin 2) → ℂ)
    (hex : ExtractsMix C T Ψ) {m : ℕ} (β : κ × T.Traj × (NAnc P anc → Fin 2)) (hm : Split S (2 ^ m) (Ψ β.1))
    (hβ : runK T (Ψ β.1) β.2 ≠ 0) :
    chi C.space (dataOf own S : Set D) ≤ m + k * T.countWith (fun p => p.Crosses (zone own anc S)) β.2.1 := by
  obtain ⟨c, hc⟩ := scalar_of_mix hC T Ψ hex β
  have h1 : c ≠ 0 := by
    rintro rfl
    exact hβ (by rw [hc, zero_smul])
  have h2 : C.proj (T.report β.2.1) ≠ 0 := by
    intro h
    exact hβ (by rw [hc, h, smul_zero])
  have h3 : (cutMatrix (dataOf own S) (vecOp (runK T (Ψ β.1) β.2))).rank ≤ _ :=
    rank_general S hm (count_run hok S k hk T hT β.2.1) β.2.2
  rw [hc, t35_cut_smul, t35_rank_smul c h1, list_cut_rank C hC _ h2, ← pow_mul, ← pow_add] at h3
  have h4 := (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
  omega

end Mix

/-! ### The model -/

/-- The names of the qubits: the data qubits, and the ancilla qubits of every party with a number. -/
abbrev Site (D P : Type) := D ⊕ (Σ _ : P, ℕ)

/-- The name of a qubit. -/
def site : NQ D P anc → Site D P
  | Sum.inl q => Sum.inl q
  | Sum.inr w => Sum.inr ⟨w.1, w.2.val⟩

/-- **The allowed operations.**  Any operation of one party on any number of its qubits, or a two-qubit operation on qubits of two
parties.  When the edges `E` are specified, an operation of the second kind acts on the endpoints of one of them. -/
def EdgeOk (own : D → P) (anc : P → ℕ) (E : Option (Set (Site D P × Site D P))) (p : QOp (NQ D P anc)) : Prop :=
  (∃ v : P, ∀ x ∈ p.sites, nOwner own x = v) ∨
  (p.sites.card = 2 ∧ NCrossing own p ∧ ∀ E', E = some E' → ∃ x y : NQ D P anc, (site x, site y) ∈ E' ∧ p.sites = {x, y})

lemma edge_ok_net {E : Option (Set (Site D P × Site D P))} (p : QOp (NQ D P anc)) (h : EdgeOk own anc E p) :
    NetOk own anc none p := by
  rcases h with h | ⟨h1, h2, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, trivial⟩

/-- **The protocols of Definition 8**, for any number of parties.  Every party holds its data qubits and any number of ancilla
qubits.  At the start, some pairs of ancilla qubits of different parties are in the Bell state, every other ancilla qubit is in any
state of its own (a mixture `∑ₖ |φₖ⟩⟨φₖ|` given by the vectors `vec w k`), and nothing depends on the input.  Later operations may
depend on all earlier outcomes and on classical random numbers. -/
structure Proto (own : D → P) (E : Option (Set (Site D P × Site D P))) (R : Type) where
  /-- The number of ancilla qubits of every party. -/
  anc : P → ℕ
  /-- The number of Bell pairs. -/
  nBell : ℕ
  /-- The two qubits of every pair. -/
  bell : Fin nBell → NAnc P anc × NAnc P anc
  /-- All these qubits are distinct. -/
  bell_inj : Function.Injective fun x : Fin nBell × Bool => if x.2 then (bell x.1).1 else (bell x.1).2
  /-- Every pair is shared by two parties. -/
  bell_cross : ∀ j, (bell j).1.1 ≠ (bell j).2.1
  /-- The number of terms of the state of another ancilla qubit. -/
  terms : {w : NAnc P anc // ¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w} → ℕ
  /-- The vectors of these terms. -/
  vec : (w : {w : NAnc P anc // ¬ ∃ j, (bell j).1 = w ∨ (bell j).2 = w}) → Fin (terms w) → Fin 2 → ℂ
  /-- The states are normalized. -/
  vec_norm : ∀ w, ∑ k, ∑ b, ‖vec w k b‖ ^ 2 = 1
  /-- The operations. -/
  tree : GTree (NQ D P anc) (EdgeOk own anc E) R

namespace Proto

variable {E : Option (Set (Site D P × Site D P))} (π : Proto own E R)

/-- The ancilla qubits that are not in a pair. -/
abbrev Rest := {w : NAnc P π.anc // ¬ ∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w}

/-- The choice of a term for every other ancilla qubit. -/
abbrev Term := (w : π.Rest) → Fin (π.terms w)

noncomputable instance : Fintype π.Rest := Fintype.ofFinite _

/-- The initial state of the ancilla qubits, for one choice of the terms. -/
noncomputable def start (t : π.Term) (a : NAnc P π.anc → Fin 2) : ℂ :=
  (∏ j, if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) * ∏ w : π.Rest, π.vec w (t w) (a w.1)

/-- The branches: a term of the initial state, the outcomes, and a final state of the ancilla qubits, which are discarded. -/
abbrev Branch := π.Term × π.tree.Traj × (NAnc P π.anc → Fin 2)

/-- The operator of a branch on the data qubits. -/
noncomputable def K (β : π.Branch) : Matrix (D → Fin 2) (D → Fin 2) ℂ := runK π.tree (π.start β.1) β.2

/-- The report of a branch. -/
def report (β : π.Branch) : R := π.tree.report β.2.1

/-- The protocol performs the ideal measurement of the checks and leaves every data qubit in its position. -/
def IsExact (C : PauliList D) (π : Proto own E (Fin C.r → ZMod 2)) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ univ.filter (fun β => π.report β = s), π.K β * ρ * (π.K β)ᴴ = C.proj s * ρ * C.proj s

/-- The number of operations between two parties on a branch. -/
noncomputable def crossCount (β : π.Branch) : ℕ := π.tree.countWith (NCrossing own) β.2.1

/-- The number of layers with an operation between two parties on a branch. -/
noncomputable def crossLayers (β : π.Branch) : ℕ := π.tree.layersWith (NCrossing own) β.2.1

/-- All operations between two parties satisfy `Q`. -/
def AllCross (Q : QOp (NQ D P π.anc) → Prop) : Prop := π.tree.AllPrims fun p => NCrossing own p → Q p

/-- A pair is shared across the division `S`. -/
def Divided (S : Finset P) (j : Fin π.nBell) : Prop := ¬ ((π.bell j).1.1 ∈ S ↔ (π.bell j).2.1 ∈ S)

instance (S : Finset P) (j : Fin π.nBell) : Decidable (π.Divided S j) := by
  unfold Divided
  infer_instance

/-- The initial state has the Schmidt rank of the pairs that are shared across a division, for every state of the other qubits. -/
theorem start_split (S : Finset P) (t : π.Term) : Split S (2 ^ (univ.filter fun j => π.Divided S j).card) (π.start t) := by
  classical
  have h1 : ∀ j, Split S (if π.Divided S j then 2 else 1) fun a : NAnc P π.anc → Fin 2 =>
      if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
    intro j
    by_cases h : π.Divided S j
    · rw [if_pos h]
      set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have key : ∀ u v : NAnc P π.anc, u.1 ∈ S → v.1 ∉ S →
          Split S 2 fun a : NAnc P π.anc → Fin 2 => if a u = a v then c else 0 := by
        intro u v hu hv
        refine ⟨fun t a => if a u = t then c else 0, fun t a => if a v = t then 1 else 0,
          fun t a a' h => by beta_reduce; rw [h u hu], fun t a a' h => by beta_reduce; rw [h v hv], fun a => ?_⟩
        beta_reduce
        rw [Finset.sum_eq_single (a v)]
        · rw [if_pos (rfl : a v = a v), mul_one]
        · intro t _ ht
          rw [if_neg (Ne.symm ht), mul_zero]
        · exact fun h => absurd (mem_univ _) h
      by_cases h2 : (π.bell j).1.1 ∈ S
      · exact key _ _ h2 fun h3 => h ⟨fun _ => h3, fun _ => h2⟩
      · have h3 : (π.bell j).2.1 ∈ S := by
          by_contra h4
          exact h ⟨fun h5 => absurd h5 h2, fun h5 => absurd h5 h4⟩
        have h4 := key _ _ h3 h2
        convert h4 using 2
        exact if_congr eq_comm rfl rfl
    · rw [if_neg h]
      by_cases h2 : (π.bell j).1.1 ∈ S
      · have h3 : (π.bell j).2.1 ∈ S := (not_not.mp h).mp h2
        exact Split.inside fun a a' h => by rw [h _ h2, h _ h3]
      · have h3 : (π.bell j).2.1 ∉ S := fun h4 => h2 ((not_not.mp h).mpr h4)
        exact Split.outside fun a a' h => by rw [h _ h2, h _ h3]
  have h2 : ∀ w : π.Rest, Split S 1 fun a : NAnc P π.anc → Fin 2 => π.vec w (t w) (a w.1) := by
    intro w
    by_cases h : w.1.1 ∈ S
    · exact Split.inside fun a a' h' => by rw [h' w.1 h]
    · exact Split.outside fun a a' h' => by rw [h' w.1 h]
  have h3 := (Split.prod univ _ _ h1).mul (Split.prod univ _ _ h2)
  rw [Finset.prod_const_one, mul_one, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h3
  exact h3

/-- **The lower bound for every division of the parties**, on every branch that occurs, with any initial states of the other ancilla
qubits, any edges, and Bell pairs and operations between the parties at the same time. -/
theorem lower {C : PauliList D} (hC : C.Commuting) (π : Proto own E (Fin C.r → ZMod 2)) (hex : π.IsExact C) (S : Finset P) (k : ℕ)
    (hk : k = 1 ∨ k = 2) (hT : π.tree.AllPrims fun p => p.Crosses (zone own π.anc S) → k = 1 → p.IsRankTwo) (β : π.Branch)
    (hβ : π.K β ≠ 0) :
    chi C.space (dataOf own S : Set D) ≤ (univ.filter fun j => π.Divided S j).card +
      k * π.tree.countWith (fun p => p.Crosses (zone own π.anc S)) β.2.1 :=
  C3.TwoParty.lower hC (fun p => edge_ok_net p) S k hk π.tree hT π.start hex β (π.start_split S β.1) hβ

end Proto

end C3.TwoParty
