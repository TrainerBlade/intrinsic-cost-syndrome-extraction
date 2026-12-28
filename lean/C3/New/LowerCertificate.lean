import C3.New.FastRank
import C3.New.LayerCapacity
import C3.New.CssCode
import IntrinsicCost.Main.AnyGenerators

/-!
# Depth bounds from weights on several regions

This is the lemma of the supplementary section on combined bounds for several regions, with a test
that the kernel evaluates.  Weights on regions and potentials on sites are feasible if on every edge
the weights of the regions that it leaves are at most the sum of the two potentials.  Then the
weighted sum of the cut costs bounds the number of layers with two-qubit operations
(`weights_lower`), with one bound for operator Schmidt rank at most two and one for arbitrary
operations when every edge has an ancilla qubit as an endpoint.

The check list may be dependent.  `to_independent` passes from an exact circuit for any commuting
signed list to an exact circuit for independent generators of the same binary space with the same
layers.
-/

namespace C3

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### Dependent lists -/

section Recast

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  {G : SimpleGraph V} {pos : D ↪ V} {R R' : Type}

/-- The same circuit with other reports. -/
def recast (φ : R → R') (c : HwCircuit G pos R) : HwCircuit G pos R' where
  ancK := c.ancK
  ancVec := c.ancVec
  anc_norm := c.anc_norm
  tree := relabel φ c.tree

/-- The trajectories do not change. -/
def recastTraj (φ : R → R') (c : HwCircuit G pos R) : c.FTraj ≃ (recast φ c).FTraj :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (relabelTraj φ c.tree) (Equiv.refl _))

omit [DecidableEq D] in
lemma recast_K (φ : R → R') (c : HwCircuit G pos R) (β : c.FTraj) :
    (recast φ c).K (recastTraj φ c β) = c.K β := by
  obtain ⟨k, β, b⟩ := β
  ext x y
  change ∑ a : Anc pos → Fin 2, (relabel φ c.tree).op (relabelTraj φ c.tree β)
    (fullCfg pos x b) (fullCfg pos y a) * ∏ w, c.ancVec w (k w) (a w) = _
  rw [relabel_op]
  rfl

omit [Fintype V] [Fintype D] [DecidableEq D] in
lemma recast_report (φ : R → R') (c : HwCircuit G pos R) (β : c.FTraj) :
    (recast φ c).report (recastTraj φ c β) = φ (c.report β) := relabel_report φ c.tree β.2.1

omit [Fintype V] in
lemma relabel_layersWith {ok : QOp V → Prop} (f : R → R') (P : QOp V → Prop) :
    ∀ (T : GTree V ok R) (β : T.Traj),
      (relabel f T).layersWith P (relabelTraj f T β) = T.layersWith P β
  | GTree.stop _, _ => rfl
  | GTree.step L next, ⟨o, a, β⟩ => by
      classical
      exact congrArg ((if ∃ i, P (L.prim i) then 1 else 0) + ·) (relabel_layersWith f P (next o) β)
  | GTree.coin _ _ _ next, ⟨i, β⟩ => relabel_layersWith f P (next i) β

lemma recast_worst (φ : R → R') (c : HwCircuit G pos R) (P : QOp V → Prop) :
    (recast φ c).worstLayersWith P = c.worstLayersWith P := by
  classical
  unfold HwCircuit.worstLayersWith
  have h3 : (Finset.univ.filter fun β : (recast φ c).FTraj => (recast φ c).K β ≠ 0) =
      (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).map (recastTraj φ c).toEmbedding := by
    ext β
    obtain ⟨β, rfl⟩ := (recastTraj φ c).surjective β
    simp [recast_K]
  have h4 : ((Finset.univ.filter fun β : (recast φ c).FTraj => (recast φ c).K β ≠ 0).sup
      fun β => (recast φ c).tree.layersWith P β.2.1) =
      (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).sup fun β => c.tree.layersWith P β.2.1 := by
    rw [h3, Finset.sup_map]
    exact Finset.sup_congr rfl fun β _ => relabel_layersWith φ P c.tree β.2.1
  convert h4

/-- Relabelling keeps a circuit exact if the reports of the nonzero projectors correspond. -/
theorem recast_exact {B C : PauliList D} (φ : (Fin B.r → ZMod 2) → Fin C.r → ZMod 2)
    (c : HwCircuit G pos (Fin B.r → ZMod 2)) (hex : c.IsExact B)
    (h1 : ∀ s, B.proj s ≠ 0 → B.proj s = C.proj (φ s))
    (h2 : ∀ s', C.proj s' ≠ 0 →
      ∃ s, φ s = s' ∧ B.proj s ≠ 0 ∧ ∀ s₁, φ s₁ = s' → B.proj s₁ ≠ 0 → s₁ = s) :
    (recast φ c).IsExact C := by
  classical
  intro s' ρ
  have h3 : ∑ β ∈ Finset.univ.filter (fun β => (recast φ c).report β = s'),
      (recast φ c).K β * ρ * ((recast φ c).K β)ᴴ =
      ∑ s ∈ Finset.univ.filter (fun s => φ s = s'), B.proj s * ρ * B.proj s := by
    rw [Finset.sum_filter, ← (recastTraj φ c).sum_comp]
    simp only [recast_K, recast_report]
    rw [← Finset.sum_filter]
    have h4 : ∀ s, B.proj s * ρ * B.proj s =
        ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), c.K β * ρ * (c.K β)ᴴ :=
      fun s => (hex s ρ).symm
    simp only [h4]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun β => φ (c.report β) = s')
      (t := Finset.univ.filter fun s => φ s = s') (g := c.report)]
    · refine Finset.sum_congr rfl fun s hs => Finset.sum_congr ?_ fun _ _ => rfl
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, hs], h⟩⟩
    · intro β hβ
      simpa using hβ
  refine h3.trans ?_
  by_cases h0 : C.proj s' = 0
  · rw [h0, Matrix.zero_mul, Matrix.zero_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    have h5 : B.proj s = 0 := by
      by_contra hne
      apply hne
      rw [h1 s hne, (Finset.mem_filter.mp hs).2, h0]
    rw [h5, Matrix.zero_mul, Matrix.zero_mul]
  · obtain ⟨s, h5, h6, h7⟩ := h2 s' h0
    rw [Finset.sum_eq_single s]
    · rw [h1 s h6, h5]
    · intro s₁ hs₁ hne
      have h8 : B.proj s₁ = 0 := by
        by_contra h9
        exact hne (h7 s₁ (Finset.mem_filter.mp hs₁).2 h9)
      rw [h8, Matrix.zero_mul, Matrix.zero_mul]
    · intro hs
      exact (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h5⟩)).elim

/-- The list with the signs changed by `t`. -/
def shiftSign (C : PauliList D) (t : Fin C.r → ZMod 2) : PauliList D where
  r := C.r
  bin := C.bin
  sign := fun j => C.sign j + t j

lemma shiftSign_proj (C : PauliList D) (t s : Fin C.r → ZMod 2) :
    (shiftSign C t).proj s = C.proj (s + t) := by
  change (List.ofFn fun j : Fin C.r => fac (shiftSign C t) j (s j)).prod =
    (List.ofFn fun j : Fin C.r => fac C j (s j + t j)).prod
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  unfold fac
  congr 2
  change zs (s j) • (zs (C.sign j + t j) • pauliOp (C.bin j)) =
    zs (s j + t j) • (zs (C.sign j) • pauliOp (C.bin j))
  rw [smul_smul, smul_smul, zs_add, zs_add]
  congr 1
  ring

/-- **From any commuting list to independent generators.** -/
theorem to_independent (C : PauliList D) (hC : C.Commuting)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ∃ (C' : PauliList D) (c' : HwCircuit G pos (Fin C'.r → ZMod 2)), C'.Commuting ∧ C'.Indep ∧
      C'.space = C.space ∧ c'.IsExact C' ∧ c'.T2 = c.T2 ∧ ∀ P, c.AllPrims P → c'.AllPrims P := by
  classical
  obtain ⟨β, hβ⟩ := exists_K_ne_zero c
  obtain ⟨z, hz⟩ := CheckP10.t35_K_prop C hC c hex β
  set t := c.report β
  have hne : C.proj t ≠ 0 := fun h => hβ (by rw [hz, h, smul_zero])
  have htt : ∀ s : Fin C.r → ZMod 2, s + t + t = s := fun s => by
    funext j
    change s j + t j + t j = s j
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let B := shiftSign C t
  have hB : B.Commuting := hC
  have hproj : ∀ s : Fin C.r → ZMod 2, B.proj s = C.proj (s + t) := shiftSign_proj C t
  have hV : B.Valid := fun h => hne (by
    have h1 := (hproj 0).symm.trans h
    rwa [zero_add] at h1)
  let f : (Fin C.r → ZMod 2) → Fin B.r → ZMod 2 := fun s j => s j + t j
  let c₁ : HwCircuit G pos (Fin B.r → ZMod 2) := recast f c
  have h1 : c₁.IsExact B := by
    refine recast_exact (B := C) (C := B) f c hex (fun s _ => ?_) fun s' hs' => ?_
    · refine Eq.trans ?_ (hproj (s + t)).symm
      rw [htt]
    · let s : Fin C.r → ZMod 2 := s'
      have hs'' : C.proj (s + t) ≠ 0 := fun h => hs' ((hproj s).trans h)
      exact ⟨s + t, htt s, hs'', fun s₁ (h : s₁ + t = s) _ => by rw [← h, htt]⟩
  obtain ⟨C', hC', hI, hg⟩ := exists_independent hB hV
  obtain ⟨φ, -, h2, h3⟩ := proj_transfer hB hC' hg
  refine ⟨C', recast φ c₁, hC', hI, ?_, recast_exact φ c₁ h1 h2 h3, ?_, fun P hP => ?_⟩
  · rw [← space_eq hg]
    rfl
  · exact (recast_worst φ c₁ _).trans (recast_worst f c _)
  · exact relabel_allPrims _ _ (relabel_allPrims _ _ hP)

/-- **The bound from weights on several regions.**  `w` are the weights of the regions and `y` the
potentials of the sites, both scaled to natural numbers.  If the weighted sum of the cut costs is
larger than `t` times the sum of the potentials, then an exact circuit has more than `t` layers with
two-qubit operations when these have operator Schmidt rank at most two, and `2 T₂ - 2 > t` for
arbitrary operations on a graph whose edges all have an ancilla qubit as an endpoint. -/
theorem weights_lower (C : PauliList D) (hC : C.Commuting) {ι : Type*}
    [Fintype ι] (P : ι → V → Bool) (w : ι → ℕ) (y : V → ℕ)
    (hfeas : ∀ u v, G.Adj u v → ∑ i, w i * (cutE (P i) u v).toNat ≤ y u + y v) (t : ℕ)
    (ht : t * ∑ v, y v < ∑ i, w i * chi C.space (dataIn pos (reg (P i)) : Set D))
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ((c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → t + 1 ≤ c.T2) ∧
      (AncillaEdges G pos → t + 3 ≤ 2 * c.T2) := by
  obtain ⟨C', c', hC', hI, hS, hex', hT, hP⟩ := to_independent C hC c hex
  obtain ⟨β, hβ⟩ := CheckP10.t35_exists_nonzero C' hC' hI c' hex'
  have hT' := branch_two_le_T2 c' β hβ
  rw [layersWith_eq, hT] at hT'
  have key : ∀ cs, (∀ L : Finset V, chi C'.space (dataIn pos L : Set D) ≤
      wsum (crossIn L) (layerList c'.tree β.2.1) cs) →
        t + 1 ≤ wsum twoIn (layerList c'.tree β.2.1) cs := by
    intro cs h
    have h1 := weighted_cut P w y hfeas _ cs
      (fun i => chi C.space (dataIn pos (reg (P i)) : Set D)) fun i => by rw [← hS]; exact h _
    by_contra hcon
    have h2 : wsum twoIn (layerList c'.tree β.2.1) cs * ∑ v, y v ≤ t * ∑ v, y v :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨fun hr => ?_, fun hG => ?_⟩
  · exact (key _ (chi_le_all C' hC' hI c' hex' (hP _ hr) β hβ)).trans hT'
  · have h1 := key _ (chi_le_gen hG C' hC' hI c' hex' β hβ)
    rw [wsum_cGen] at h1
    omega

end Recast

/-! ### Evaluation -/

section Eval

/-- The weights of the regions that contain exactly one of the sites `u` and `v`. -/
def cutSum : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], _, _, a => a
  | p :: l, u, v, a => cond (Bool.xor (bitB p.1 u) (bitB p.1 v))
      (force (Nat.add a p.2) fun a' => cutSum l u v a') (cutSum l u v a)

/-- The potential of a site, stored with `b` bits per site. -/
def pot (b Y v : ℕ) : ℕ := Nat.mod (Nat.shiftRight Y (Nat.mul b v)) (Nat.pow 2 b)

/-- The sum of the potentials of the sites below the first argument. -/
def potSum (b Y : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | v + 1, a => force (Nat.add a (pot b Y v)) fun a' => potSum b Y v a'

/-- The rows of a CSS list with the `X` part in the first and the `Z` part in the last `n` bits. -/
def joinRows (n : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: xs, z :: zs => Nat.lor (Nat.mod x (Nat.pow 2 n)) (Nat.shiftLeft z n) :: joinRows n xs zs
  | _, _ => []

/-- The weighted sum of the cut costs. -/
def costSum (cost : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | p :: l, a => force (Nat.add a (Nat.mul p.2 (cost p.1))) fun a' => costSum cost l a'

/-- A set of data qubits as a set of `X` and `Z` bits. -/
def twice (n m : ℕ) : ℕ := force (Nat.mod m (Nat.pow 2 n)) fun d => Nat.lor d (Nat.shiftLeft d n)

/-- The test of a lower bound certificate.  `all` runs over the edges of the graph, `L` is the list
of regions with their weights, and `Y` contains the potentials with `b` bits per site.  `ρ` is the
rank of the list `rows`. -/
def lowCheck (all : (ℕ → ℕ → Bool) → Bool) (N n ρ b Y t : ℕ) (rows : List ℕ) (L : List (ℕ × ℕ)) :
    Bool :=
  cond (all fun u v => Nat.ble (cutSum L u v 0) (Nat.add (pot b Y u) (pot b Y v)))
    (force (packR (Nat.add n n) rows) fun T => force (ones (Nat.add n n) rows.length) fun O =>
      Nat.ble (Nat.succ (Nat.mul t (potSum b Y N 0)))
        (costSum (fun m => costN (Nat.add n n) rows.length ρ T O (twice n m)) L 0)) false

lemma cutSum_eq (u v : ℕ) : ∀ (L : List (ℕ × ℕ)) (a : ℕ), cutSum L u v a =
    a + ∑ i : Fin L.length, (L.get i).2 *
      ((L.get i).1.testBit u ^^ (L.get i).1.testBit v).toNat
  | [], a => by simp [cutSum]
  | p :: l, a => by
    have h0 : ∑ i : Fin (p :: l).length, ((p :: l).get i).2 *
        (((p :: l).get i).1.testBit u ^^ ((p :: l).get i).1.testBit v).toNat =
        p.2 * (p.1.testBit u ^^ p.1.testBit v).toNat + ∑ i : Fin l.length, (l.get i).2 *
          ((l.get i).1.testBit u ^^ (l.get i).1.testBit v).toNat := Fin.sum_univ_succ _
    rw [h0]
    unfold cutSum
    rw [bitB_eq, bitB_eq]
    cases h : p.1.testBit u ^^ p.1.testBit v
    · rw [cond_false, cutSum_eq u v l a]
      simp
    · rw [cond_true, force_eq, cutSum_eq u v l]
      change a + p.2 + _ = _
      simp [add_assoc]

lemma potSum_eq (b Y : ℕ) : ∀ N a, potSum b Y N a = a + ∑ v ∈ Finset.range N, pot b Y v
  | 0, a => by simp [potSum]
  | N + 1, a => by
    unfold potSum
    rw [force_eq, potSum_eq b Y N, Finset.sum_range_succ]
    change a + pot b Y N + _ = _
    ring

lemma costSum_eq (cost : ℕ → ℕ) : ∀ (L : List (ℕ × ℕ)) (a : ℕ), costSum cost L a =
    a + ∑ i : Fin L.length, (L.get i).2 * cost (L.get i).1
  | [], a => by simp [costSum]
  | p :: l, a => by
    have h0 : ∑ i : Fin (p :: l).length, ((p :: l).get i).2 * cost ((p :: l).get i).1 =
        p.2 * cost p.1 + ∑ i : Fin l.length, (l.get i).2 * cost (l.get i).1 := Fin.sum_univ_succ _
    rw [h0]
    unfold costSum
    rw [force_eq, costSum_eq cost l]
    change a + p.2 * cost p.1 + _ = _
    ring

lemma joinRows_length (n : ℕ) : ∀ hx hz : List ℕ, hx.length = hz.length →
    (joinRows n hx hz).length = hx.length
  | [], [], _ => rfl
  | x :: xs, z :: zs, h => by
    simp only [joinRows, List.length_cons] at h ⊢
    rw [joinRows_length n xs zs (by omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma joinRows_get (n : ℕ) : ∀ (hx hz : List ℕ) (j : ℕ), j < hx.length → hx.length = hz.length →
    (joinRows n hx hz).getD j 0 = (hx.getD j 0 % 2 ^ n) ||| ((hz.getD j 0) <<< n)
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, z :: zs, 0, _, _ => rfl
  | x :: xs, z :: zs, j + 1, h, hl => by
    simp only [List.length_cons] at h hl
    exact joinRows_get n xs zs j (by omega) (by omega)

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

/-- The position of an `X` or `Z` bit. -/
def pairCode (n : ℕ) (e : D → ℕ) (k : D × Fin 2) : ℕ := k.2.1 * n + e k.1

omit [Fintype D] [DecidableEq D] in
lemma pairCode_surj {n : ℕ} {e : D → ℕ} (he : ∀ i < n, ∃ q, e q = i) :
    ∀ q < n + n, ∃ k, pairCode n e k = q := by
  intro q hq
  by_cases h : q < n
  · obtain ⟨d, hd⟩ := he q h
    exact ⟨(d, 0), by simp [pairCode, hd]⟩
  · obtain ⟨d, hd⟩ := he (q - n) (by omega)
    exact ⟨(d, 1), by simp only [pairCode, hd, Fin.isValue, Fin.val_one, one_mul]; omega⟩

omit [Fintype D] [DecidableEq D] in
lemma pairCode_lt {n : ℕ} {e : D → ℕ} (hlt : ∀ q, e q < n) (k : D × Fin 2) :
    pairCode n e k < n + n := by
  have h4 := hlt k.1
  have h5 := k.2.2
  unfold pairCode
  have h6 : k.2.1 * n ≤ 1 * n := Nat.mul_le_mul_right _ (by omega)
  omega

omit [Fintype D] [DecidableEq D] in
/-- The bits of a joined pair of masks. -/
lemma testBit_join {n : ℕ} {e : D → ℕ} (hlt : ∀ q, e q < n) (x z : ℕ) (k : D × Fin 2) :
    ((x % 2 ^ n) ||| (z <<< n)).testBit (pairCode n e k) =
      if k.2 = 0 then x.testBit (e k.1) else z.testBit (e k.1) := by
  obtain ⟨d, b⟩ := k
  have hd := hlt d
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rcases fin2_cases b with rfl | rfl
  · have h1 : ¬ n ≤ e d := by omega
    simp [pairCode, h1, hd]
  · simp [pairCode]

omit [DecidableEq D] in
/-- The vector of a check of a CSS list in terms of its two masks. -/
lemma css_bin {n : ℕ} {e : D → ℕ} (hlt : ∀ q, e q < n) (kind : Fin r → Bool)
    (H : Fin r → D → ZMod 2) (σ : Fin r → ZMod 2) (hx hz : List ℕ) (hlx : hx.length = r)
    (hlz : hz.length = r)
    (hX : ∀ j : Fin r, kind j = false → H j = vecOf e (hx.getD j 0) ∧ hx.getD j 0 ≠ 0 ∧
      hz.getD j 0 = 0)
    (hZ : ∀ j : Fin r, kind j = true → H j = vecOf e (hz.getD j 0) ∧ hz.getD j 0 ≠ 0 ∧
      hx.getD j 0 = 0) (j : Fin r) :
    (cssCode kind H σ).bin j = vecOf (pairCode n e) ((joinRows n hx hz).getD j 0) := by
  have hj := j.2
  rw [joinRows_get n hx hz j (by omega) (by omega)]
  funext k
  unfold vecOf
  rw [testBit_join hlt]
  obtain ⟨d, b⟩ := k
  change (if b = (bif kind j then 1 else 0) then H j d else 0) = _
  cases hk : kind j
  · obtain ⟨h1, -, h2⟩ := hX j hk
    rw [h1, h2]
    rcases fin2_cases b with rfl | rfl <;> simp [vecOf]
  · obtain ⟨h1, -, h2⟩ := hZ j hk
    rw [h1, h2]
    rcases fin2_cases b with rfl | rfl <;> simp [vecOf]

lemma getD_get (l : List ℕ) (j : ℕ) (h : j < l.length) : l.getD j 0 = l.get ⟨j, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

omit [DecidableEq D] in
/-- The rank of the list and the number of logical qubits. -/
theorem css_k {n : ℕ} {e : D → ℕ} (he : ∀ i < n, ∃ q, e q = i)
    (hcard : Fintype.card D = n) (C : PauliList D) (rows : List ℕ) (hl : rows.length = C.r)
    (hbin : ∀ j : Fin C.r, C.bin j = vecOf (pairCode n e) (rows.getD j 0)) (hn : 0 < n)
    (hlt : ∀ q, e q < n) {ρ : ℕ} (hr : rankN (n + n) rows = ρ) :
    Module.finrank (ZMod 2) C.space = ρ ∧ C.k = n - ρ := by
  have h1 : C.space = spanL (pairCode n e) rows := by
    rw [spanL_eq_range]
    unfold PauliList.space
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [hbin j, getD_get rows j (by omega)]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, by omega⟩, ?_⟩
      rw [hbin, getD_get rows i i.2]
  have h2 := finrank_of_rankN (S := n + n) (by omega) (pairCode_lt hlt) (pairCode_surj he) rows
  rw [← h1, hr] at h2
  refine ⟨h2, ?_⟩
  unfold PauliList.k
  rw [h2, hcard]

/-- The cut cost of a region from the packed rows. -/
theorem regionCost_eq {n : ℕ} (hn : 0 < n) {e : D → ℕ} (hlt : ∀ q, e q < n)
    (he : ∀ i < n, ∃ q, e q = i) (C : PauliList D) (rows : List ℕ) (hl : rows.length = C.r)
    (hbin : ∀ j : Fin C.r, C.bin j = vecOf (pairCode n e) (rows.getD j 0)) {ρ : ℕ}
    (hr : rankN (n + n) rows = ρ) (m : ℕ) (U : Finset D)
    (hU : ∀ q, q ∈ U ↔ m.testBit (e q) = true) :
    costN (n + n) rows.length ρ (packR (n + n) rows) (ones (n + n) rows.length) (twice n m) =
      chi C.space (U : Set D) := by
  classical
  have h1 : ∀ k : D × Fin 2, (twice n m).testBit (pairCode n e k) = decide (k.1 ∈ U) := by
    intro k
    unfold twice
    rw [force_eq]
    have h := testBit_join hlt m (m % 2 ^ n) k
    refine h.trans ?_
    have h3 : (m % 2 ^ n).testBit (e k.1) = m.testBit (e k.1) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (hlt k.1), Bool.true_and]
    rw [h3, ite_self]
    rcases h4 : m.testBit (e k.1) with _ | _
    · rw [decide_eq_false]
      rw [hU, h4]; simp
    · rw [decide_eq_true ((hU _).mpr h4)]
  rw [hl]
  exact chi_of_prank (by omega) (pairCode_lt hlt) (pairCode_surj he) C.bin rows hl hbin U _ h1 hr

/-- **Soundness of the lower bound test.** -/
theorem lower_of_check {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {pos : D ↪ V}
    {N n : ℕ} (hn : 0 < n) (cd : Coding V N) (hlt : ∀ q, cd.enc (pos q) < n)
    (he : ∀ i < n, ∃ q, cd.enc (pos q) = i) (C : PauliList D) (hC : C.Commuting) (rows : List ℕ)
    (hl : rows.length = C.r)
    (hbin : ∀ j : Fin C.r, C.bin j = vecOf (pairCode n fun q => cd.enc (pos q)) (rows.getD j 0))
    {ρ : ℕ} (hr : rankN (n + n) rows = ρ) (all : (ℕ → ℕ → Bool) → Bool)
    (hall : ∀ f, all f = true → ∀ u v, G.Adj u v → f (cd.enc u) (cd.enc v) = true ∨
      f (cd.enc v) (cd.enc u) = true)
    {b Y t : ℕ} {L : List (ℕ × ℕ)} (h : lowCheck all N n ρ b Y t rows L = true)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    ((c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → t + 1 ≤ c.T2) ∧
      (AncillaEdges G pos → t + 3 ≤ 2 * c.T2) := by
  classical
  unfold lowCheck at h
  rw [cond_and] at h
  obtain ⟨h1, h2⟩ := h
  rw [force_eq, force_eq] at h2
  have h2' : t * potSum b Y N 0 < costSum (fun m => costN (n + n) rows.length ρ
    (packR (n + n) rows) (ones (n + n) rows.length) (twice n m)) L 0 := ble_succ.mp h2
  have hsum : ∑ v, pot b Y (cd.enc v) = ∑ i ∈ Finset.range N, pot b Y i :=
    sum_range_eq cd.enc (fun u v h => by rw [← cd.dec_enc u, h, cd.dec_enc]) cd.enc_lt
      (fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩) _
  refine weights_lower C hC (fun (i : Fin L.length) v => (L.get i).1.testBit (cd.enc v))
    (fun i => (L.get i).2) (fun v => pot b Y (cd.enc v)) (fun u v huv => ?_) t ?_ c hex
  · have h3 : ∀ u v, Nat.ble (cutSum L (cd.enc u) (cd.enc v) 0)
        (Nat.add (pot b Y (cd.enc u)) (pot b Y (cd.enc v))) = true →
        ∑ i : Fin L.length, (L.get i).2 * (cutE (fun v => (L.get i).1.testBit (cd.enc v)) u v).toNat ≤
          pot b Y (cd.enc u) + pot b Y (cd.enc v) := by
      intro u v h
      have h4 := Nat.le_of_ble_eq_true h
      rw [cutSum_eq, zero_add] at h4
      exact h4
    rcases hall _ h1 u v huv with h4 | h4
    · exact h3 u v h4
    · have h5 := h3 v u h4
      rw [add_comm]
      refine le_trans (le_of_eq ?_) h5
      exact Finset.sum_congr rfl fun i _ => by rw [cutE_symm]
  · rw [hsum]
    rw [potSum_eq, zero_add, costSum_eq, zero_add] at h2'
    refine lt_of_lt_of_le h2' (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (le_of_eq ?_))
    refine regionCost_eq hn hlt he C rows hl hbin hr _ _ fun q => ?_
    unfold dataIn reg
    simp

end Eval

end C3
