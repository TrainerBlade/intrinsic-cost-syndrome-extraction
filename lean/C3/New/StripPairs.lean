import C3.New.LegBlocks

/-!
# The numbers of pairs that can exclude a schedule

Appendix F, "Finite calculation".  Only pairs `(A,B)` with `λ(A,B) > |A △ B|` can exclude an assignment.  For the strips at
the end of a patch the number of these pairs does not depend on the length of the patch, and it is the same for both colorings:
`23 226` for the `3 × 3` patch, `23 389` for patches with a side of length three and `2 287` for patches with a side of
length four, with `|A △ B| ≤ 2` for side three and `|A △ B| ≤ 1` for side four.
-/

set_option linter.unusedSectionVars false

namespace C3.Legs

open IntrinsicCutCost IntrinsicCost Matrix Conventions
open scoped symmDiff

/-- The numbers below `2 ^ n` with at most `s` bits. -/
def fewBits (n s : ℕ) : List ℕ := (List.range (2 ^ n)).filter fun x => Nat.ble (pc n x 0) s

/-- The pairs `(A, A xor x)` with `x` in the list that need more legs than `x` has bits, added to `c`.  `R` gives the
number `λ(A,B) + |A| + |B|`. -/
def pairRow (n : ℕ) (R : ℕ → ℕ → ℕ) (A : ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | x :: xs, c => force (Nat.xor A x) fun B =>
      force (cond (Nat.ble (Nat.succ (pc n x (pc n A (pc n B 0)))) (R A B)) (Nat.succ c) c) fun c' => pairRow n R A xs c'

/-- All pairs with `A < k`. -/
def pairCount (n : ℕ) (R : ℕ → ℕ → ℕ) (xs : List ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | A + 1, c => force (pairRow n R A xs c) fun c' => pairCount n R xs A c'

/-- The condition for one pair of masks. -/
def Heavy (n : ℕ) (R : ℕ → ℕ → ℕ) (A x : ℕ) : Prop := pc n x 0 + (pc n A 0 + pc n (A ^^^ x) 0) < R A (A ^^^ x)

instance (n : ℕ) (R : ℕ → ℕ → ℕ) (A x : ℕ) : Decidable (Heavy n R A x) := by unfold Heavy; infer_instance

lemma pairRow_eq (n : ℕ) (R : ℕ → ℕ → ℕ) (A : ℕ) : ∀ (xs : List ℕ) (c : ℕ),
    pairRow n R A xs c = c + (xs.filter fun x => decide (Heavy n R A x)).length
  | [], c => rfl
  | x :: xs, c => by
    unfold pairRow
    rw [force_eq, force_eq, pairRow_eq n R A xs]
    have h1 : Nat.ble (Nat.succ (pc n x (pc n A (pc n (Nat.xor A x) 0)))) (R A (Nat.xor A x)) = decide (Heavy n R A x) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, pc_add n x, pc_add n A]
      exact ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
    rw [h1]
    by_cases h : Heavy n R A x
    · rw [decide_eq_true h, cond_true, List.filter_cons_of_pos (by rw [decide_eq_true_eq]; exact h), List.length_cons]
      omega
    · rw [decide_eq_false h, cond_false, List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h)]

lemma pairCount_eq (n : ℕ) (R : ℕ → ℕ → ℕ) (xs : List ℕ) : ∀ (k c : ℕ), pairCount n R xs k c =
    c + ∑ A ∈ Finset.range k, (xs.filter fun x => decide (Heavy n R A x)).length
  | 0, c => rfl
  | k + 1, c => by
    unfold pairCount
    rw [force_eq, pairCount_eq n R xs k, pairRow_eq, Finset.sum_range_succ]
    omega

section Strip

variable {D : Type} [Fintype D] [DecidableEq D] {C : PauliList D} {n q : ℕ} {wide : List ℕ} {dq : ℕ → D} {cq : ℕ → Fin C.r}

lemma dSet_inj (hS : Strip C n q wide dq cq) {X Y : ℕ} (hX : X < 2 ^ n) (hY : Y < 2 ^ n) (h : dSet n dq X = dSet n dq Y) : X = Y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · rw [Bool.eq_iff_iff, ← mem_data hS hi, ← mem_data hS hi, h]
  · rw [testBit_high hX (by omega), testBit_high hY (by omega)]

lemma exists_dSet (hS : Strip C n q wide dq cq) {A : Finset D} (hA : ∀ d ∈ A, ∃ i < n, d = dq i) : ∃ X < 2 ^ n, A = dSet n dq X := by
  classical
  refine ⟨maskOf (fun i => decide (dq i ∈ A)) n, ?_, ?_⟩
  · refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [testBit_maskOf, decide_eq_false (by omega), Bool.false_and]
  · ext d
    constructor
    · intro hd
      obtain ⟨i, hi, rfl⟩ := hA d hd
      rw [mem_data hS hi, testBit_maskOf, decide_eq_true hi, Bool.true_and, decide_eq_true_eq]
      exact hd
    · intro hd
      obtain ⟨i, hi, h1, rfl⟩ := (mem_dSet n dq).mp hd
      rw [testBit_maskOf, decide_eq_true hi, Bool.true_and, decide_eq_true_eq] at h1
      exact h1

/-- **The number of pairs in a strip that can exclude a schedule.** -/
theorem pairs_card (hS : Strip C n q wide dq cq) {R : ℕ → ℕ → ℕ}
    (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n, demand C.space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) = R A B)
    (s : ℕ) {xs : List ℕ} (hxs : fewBits n s = xs) {N : ℕ} (hN : pairCount n R xs (2 ^ n) 0 = N) :
    ((Finset.univ : Finset (Finset D × Finset D)).filter fun P => (∀ d ∈ P.1 ∪ P.2, ∃ i < n, d = dq i) ∧ (P.1 ∆ P.2).card ≤ s ∧
      (P.1 ∆ P.2).card < demand C.space P.1 P.2).card = N := by
  classical
  have hmem : ∀ x, x ∈ xs ↔ x < 2 ^ n ∧ pc n x 0 ≤ s := fun x => by
    rw [← hxs]
    unfold fewBits
    rw [List.mem_filter, List.mem_range]
    exact and_congr_right fun _ => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  have hnodup : xs.Nodup := by
    rw [← hxs]
    exact List.Nodup.filter _ List.nodup_range
  let W : Finset (ℕ × ℕ) := (Finset.range (2 ^ n)).sigma (fun A => (xs.filter fun x => decide (Heavy n R A x)).toFinset) |>.map
    ⟨fun y => (y.1, y.2), fun y y' h => by
      obtain ⟨a, b⟩ := y
      obtain ⟨a', b'⟩ := y'
      obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
      dsimp only at h1 h2
      subst h1
      subst h2
      rfl⟩
  have hW : W.card = N := by
    rw [Finset.card_map, Finset.card_sigma, ← hN, pairCount_eq, zero_add]
    exact Finset.sum_congr rfl fun A _ => List.toFinset_card_of_nodup (hnodup.filter _)
  have hWmem : ∀ y : ℕ × ℕ, y ∈ W ↔ y.1 < 2 ^ n ∧ (y.2 < 2 ^ n ∧ pc n y.2 0 ≤ s) ∧ Heavy n R y.1 y.2 := by
    rintro ⟨A, x⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨A', x'⟩, h1, h2⟩
      obtain ⟨h3, h4⟩ := Prod.mk.injEq _ _ _ _ ▸ h2
      dsimp only at h3 h4
      subst h3
      subst h4
      rw [Finset.mem_sigma, Finset.mem_range, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1
      exact ⟨h1.1, (hmem _).mp h1.2.1, h1.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨A, x⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_range, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨h1, (hmem _).mpr h2, h3⟩
  rw [← hW]
  symm
  have hxor : ∀ A < 2 ^ n, ∀ x < 2 ^ n, A ^^^ x < 2 ^ n := fun A hA x hx => Nat.xor_lt_two_pow hA hx
  have hback : ∀ A x : ℕ, A ^^^ (A ^^^ x) = x := fun A x => by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  refine Finset.card_bij (fun y _ => (dSet n dq y.1, dSet n dq (y.1 ^^^ y.2))) (fun y hy => ?_) (fun y hy y' hy' h => ?_) fun P hP => ?_
  · obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := (hWmem y).mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d hd => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hd with h | h
      · obtain ⟨i, hi, -, rfl⟩ := (mem_dSet n dq).mp h
        exact ⟨i, hi, rfl⟩
      · obtain ⟨i, hi, -, rfl⟩ := (mem_dSet n dq).mp h
        exact ⟨i, hi, rfl⟩
    · rw [symmDiff_data hS, card_data hS, hback]
      exact h3
    · rw [symmDiff_data hS, card_data hS, hback]
      have h5 := hrank y.1 h1 (y.1 ^^^ y.2) (hxor _ h1 _ h2)
      unfold Heavy at h4
      change pc n y.2 0 < demand C.space (dSet n dq y.1) (dSet n dq (y.1 ^^^ y.2))
      omega
  · obtain ⟨h1, ⟨h2, -⟩, -⟩ := (hWmem y).mp hy
    obtain ⟨h1', ⟨h2', -⟩, -⟩ := (hWmem y').mp hy'
    obtain ⟨h3, h4⟩ := Prod.mk.injEq _ _ _ _ ▸ h
    have h5 := dSet_inj hS h1 h1' h3
    have h6 := dSet_inj hS (hxor _ h1 _ h2) (hxor _ h1' _ h2') h4
    refine Prod.ext h5 ?_
    rw [← hback y.1 y.2, h6, h5, hback]
  · obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp hP
    obtain ⟨X, hX, h4⟩ := exists_dSet hS (A := P.1) fun d hd => h1 d (Finset.mem_union_left _ hd)
    obtain ⟨Y, hY, h5⟩ := exists_dSet hS (A := P.2) fun d hd => h1 d (Finset.mem_union_right _ hd)
    have h6 := hrank X hX Y hY
    rw [h4, h5, symmDiff_data hS, card_data hS] at h2 h3
    refine ⟨(X, X ^^^ Y), (hWmem _).mpr ⟨hX, ⟨hxor _ hX _ hY, h2⟩, ?_⟩, ?_⟩
    · unfold Heavy
      dsimp only
      rw [hback]
      omega
    · dsimp only
      rw [hback]
      exact Prod.ext h4.symm h5.symm

end Strip

/-! ### The four counts -/

/-- The sets of at most two of nine data qubits. -/
def nineTwo : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 64, 65, 66, 68, 72, 80, 96, 128, 129,
    130, 132, 136, 144, 160, 192, 256, 257, 258, 260, 264, 272, 288, 320, 384]

/-- The sets of at most one of eight data qubits. -/
def eightOne : List ℕ := [0, 1, 2, 4, 8, 16, 32, 64, 128]

lemma fewBits_nine : fewBits 9 2 = nineTwo := by decide +kernel

lemma fewBits_eight : fewBits 8 1 = eightOne := by decide +kernel

/-- The checks of the `3 × 3` patch on the inputs. -/
def inSquare : List ℕ := [3, 7077888, 54, 9437184, 18874368, 216, 113246208, 384]

/-- The checks on the outputs. -/
def outSquare : List ℕ := [1536, 3623878656, 27648, 4831838208, 9663676416, 110592, 57982058496, 196608]

/-- The table of the `3 × 3` patch. -/
def tableSquare : ℕ :=
  0x6868686768686827686868676868682768686867686868276868686628282826686868276767672668686827676767266868682767666625282828262726262468686867686868276747474667474706686868662828282667474745270707056868682767676726674747066646460528282826272626242707070506050503686868676868682768686867686868276848484768484807684848462808080668686827474747066868682747474706684848074746460528080806070606046868686768686827674747466747470668484846280808066646464426060604686868274747470667474706464545042808080607060604260606040504040268686867686868276868686768686827684848476848480768484846280808066868682747474706686868274747470668484807474646052808080607060604686868676868682767474746674747066848484628080806664646442606060468686827474747066747470646454504280808060706060426060604050404026767676667676726272727262727272567474706664646052707070526060604676767264646460527272725060606046646460545444403260606040504040227272726272727252606060526060604270707052606060425050503240404022727272506060604260606040504040226060604050404022404040203020200

/-- All numbers `λ(A,B)` of the `3 × 3` patch. -/
theorem quickSquare (A : ℕ) (hA : A < 2 ^ 9) (B : ℕ) (hB : B < 2 ^ 9) :
    rankAt 9 18 LegsSquare.rows (ones (4 * 9) 18) A B = quick tableSquare A B := by
  refine rankAt_eq_quick (R₁ := inSquare) (R₂ := outSquare) (g₁ := 37449) (g₂ := 941359104) (by norm_num) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A hA B hB
  · rw [← LegsSquare.rows_eq]
    decide +kernel
  · decide +kernel

lemma count_square : pairCount 9 (quick tableSquare) nineTwo (2 ^ 9) 0 = 23226 := by decide +kernel

/-- The checks of the strip at the end of a patch with side three on the inputs. -/
def inThree : List ℕ := [3, 4, 7077888, 54, 9437184, 18874368, 216, 113246208, 288, 384]

/-- The checks on the outputs. -/
def outThree : List ℕ := [1536, 2048, 3623878656, 27648, 4831838208, 9663676416, 110592, 57982058496, 147456, 196608]

/-- The table of the strip at the end of a patch with side three. -/
def tableThree : ℕ :=
  0x4a4a4a49494949084a4a4a49494949084a4a4a49494949084a4a4a48090909074a4a4a09484848074a4a4a09484848074a494908484747060a090907080707054a4a4a494949490849484847484747064a4a4a480909090749484846080707054a4a4a094848480749484807474646050a0909070807070508070705060505034a4a4a49494949084a4a4a49494949084a494948494848074a4949470908080649494908474747064949490847474706494848074746460509080806070606044a4a4a494949490849484847484747064a49494709080806484747450706060449494908474747064847470646454504090808060706060407060604050404024a4a4a49494949084a4a4a49494949084a494948494848074a4949470908080649494908474747064949490847474706494848074746460509080806070606044a4a4a494949490849484847484747064a49494709080806484747450706060449494908474747064847470646454504090808060706060407060604050404024949494848484807090909080808080649484807474646050908080607060604484848074646460508080806060606044746460545444403070606040504040209090908080808060807070607060604090808060706060407060604050404020808080606060604070606040504040207060604050404020504040203020200

/-- All numbers `λ(A,B)` of the strip at the end of a patch with side three. -/
theorem quickThree (A : ℕ) (hA : A < 2 ^ 9) (B : ℕ) (hB : B < 2 ^ 9) :
    rankAt 9 22 LegsThree.rows (ones (4 * 9) 22) A B = quick tableThree A B := by
  refine rankAt_eq_quick (R₁ := inThree) (R₂ := outThree) (g₁ := 0) (g₂ := 941359104) (by norm_num) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A hA B hB
  · rw [← LegsThree.rows_eq]
    decide +kernel
  · decide +kernel

lemma count_three : pairCount 9 (quick tableThree) nineTwo (2 ^ 9) 0 = 23389 := by decide +kernel

/-- The checks of the strip at the end of a patch with four rows on the inputs. -/
def inFour : List ℕ := [3, 983040, 10, 1310720, 60, 2621440, 15728640, 160, 192]

/-- The checks on the outputs. -/
def outFour : List ℕ := [768, 251658240, 2560, 335544320, 15360, 671088640, 4026531840, 40960, 49152]

/-- The table of the strip at the end of a patch with four rows. -/
def tableFour : ℕ :=
  0x49494908494949084948480709080806494949084848480709080806080707054949490809090907484747060807070509090907080707050807070506050503494949084949490849484807090808064949490848474706090808060706060448484807080808064746460507060604080808060706060407060604050404024949490849494908494848070908080649494908484747060908080607060604484848070808080647464605070606040808080607060604070606040504040208080806080808060807070507060604080808060706060407060604050404020707070506060604060505030504040206060604050404020504040203020200

/-- All numbers `λ(A,B)` of the strip at the end of a patch with four rows. -/
theorem quickFour (A : ℕ) (hA : A < 2 ^ 8) (B : ℕ) (hB : B < 2 ^ 8) :
    rankAt 8 20 LegsFour.rows (ones (4 * 8) 20) A B = quick tableFour A B := by
  refine rankAt_eq_quick (R₁ := inFour) (R₂ := outFour) (g₁ := 0) (g₂ := 50528256) (by norm_num) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A hA B hB
  · rw [← LegsFour.rows_eq]
    decide +kernel
  · decide +kernel

lemma count_four : pairCount 8 (quick tableFour) eightOne (2 ^ 8) 0 = 2287 := by decide +kernel

/-- The checks of the strip at the end of a patch with four columns on the inputs. -/
def inFourT : List ℕ := [2, 327680, 15, 655360, 3932160, 40, 5242880, 240, 10485760, 128]

/-- The checks on the outputs. -/
def outFourT : List ℕ := [512, 83886080, 3840, 167772160, 1006632960, 10240, 1342177280, 61440, 2684354560, 32768]

/-- The table of the strip at the end of a patch with four columns. -/
def tableFourT : ℕ :=
  0x4a4a49094a4909084a0a48080a0808064a4a49094a4909084a0a48080a0808064a4a49094a48090749094707090707050a0a09080a08080609080706080606044a4a49094a4909084a0a48080a080806494948084947080648084606080606040a0a09080a0808060908070608060604080807060806060407060504060404024949480849480807490947070907070509090807090807060908070608060604484847074846070547074505070505030808070608060604070605040604040209090807090807060908070608060604080807060806060407060504060404020808070608060604070605040604040206060504060404020504030204020200

/-- All numbers `λ(A,B)` of the strip at the end of a patch with four columns. -/
theorem quickFourT (A : ℕ) (hA : A < 2 ^ 8) (B : ℕ) (hB : B < 2 ^ 8) :
    rankAt 8 22 LegsFourT.rows (ones (4 * 8) 22) A B = quick tableFourT A B := by
  refine rankAt_eq_quick (R₁ := inFourT) (R₂ := outFourT) (g₁ := 0) (g₂ := 50528256) (by norm_num) ?_ ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A hA B hB
  · rw [← LegsFourT.rows_eq]
    decide +kernel
  · decide +kernel

lemma count_four' : pairCount 8 (quick tableFourT) eightOne (2 ^ 8) 0 = 2287 := by decide +kernel

section Patch

variable {h w : ℕ} (σ : Fin (Fintype.card (Cell h w)) → ZMod 2)

/-- The pairs of subsets of the data qubits with property `P` that differ in at most `s` elements and need more legs than
`|A △ B|`. -/
noncomputable def pairsIn (P : Fin h × Fin w → Prop) (s : ℕ) : Finset (Finset (Fin h × Fin w) × Finset (Fin h × Fin w)) := by
  classical
  exact Finset.univ.filter fun Q => (∀ d ∈ Q.1 ∪ Q.2, P d) ∧ (Q.1 ∆ Q.2).card ≤ s ∧ (Q.1 ∆ Q.2).card < demand (patch h w σ).space Q.1 Q.2

lemma pairsIn_card {n q : ℕ} {wide : List ℕ} {dq : ℕ → Fin h × Fin w} {cq : ℕ → Fin (patch h w σ).r}
    (hS : Strip (patch h w σ) n q wide dq cq)
    {R : ℕ → ℕ → ℕ} (hrank : ∀ A < 2 ^ n, ∀ B < 2 ^ n,
      demand (patch h w σ).space (dSet n dq A) (dSet n dq B) + (pc n A 0 + pc n B 0) = R A B)
    (s : ℕ) {xs : List ℕ} (hxs : fewBits n s = xs) {N : ℕ} (hN : pairCount n R xs (2 ^ n) 0 = N)
    {P : Fin h × Fin w → Prop} (hP : ∀ d, P d ↔ ∃ i < n, d = dq i) :
    (pairsIn σ P s).card = N := by
  classical
  have h1 : P = fun d => ∃ i < n, d = dq i := funext fun d => propext (hP d)
  subst h1
  have h2 := pairs_card hS hrank s hxs hN
  unfold pairsIn
  convert h2

/-- **The `3 × 3` patch: `23 226` pairs.** -/
theorem square_pairs (hh : h = 3) (hw : w = 3) : (pairsIn σ (fun _ => True) 2).card = 23226 := by
  obtain ⟨-, -, hS, hrank⟩ := square_numbers σ hh hw
  refine pairsIn_card σ hS (fun A hA B hB => (hrank A hA B hB).trans (quickSquare A hA B hB))
    2 fewBits_nine count_square fun d => ⟨fun _ => ?_, fun _ => trivial⟩
  subst hh
  subst hw
  revert d
  decide +kernel

/-- **Patches with three rows: `23 389` pairs** in the first three columns, for every `w ≥ 4`. -/
theorem three_rows_pairs (hh : h = 3) (hw : 4 ≤ w) : (pairsIn σ (fun d => (d.2 : ℕ) < 3) 2).card = 23389 := by
  obtain ⟨hS, hrank⟩ := three_rows_numbers σ hh hw
  refine pairsIn_card σ hS (fun A hA B hB => (hrank A hA B hB).trans (quickThree A hA B hB))
    2 fewBits_nine count_three fun d => ⟨fun hd => ⟨3 * d.1 + d.2, ?_, ?_⟩, ?_⟩
  · have := d.1.2
    omega
  · have h1 := d.1.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (d.1 : ℕ) = (3 * (d.1 : ℕ) + d.2) / 3 % h
      rw [show (3 * (d.1 : ℕ) + d.2) / 3 = d.1 by omega, Nat.mod_eq_of_lt h1]
    · change (d.2 : ℕ) = (3 * (d.1 : ℕ) + d.2) % 3 % w
      rw [show (3 * (d.1 : ℕ) + d.2) % 3 = d.2 by omega, Nat.mod_eq_of_lt d.2.2]
  · rintro ⟨i, hi, rfl⟩
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

/-- **Patches with three columns: `23 389` pairs** in the first three rows, for every `h ≥ 4`. -/
theorem three_columns_pairs (hh : 4 ≤ h) (hw : w = 3) : (pairsIn σ (fun d => (d.1 : ℕ) < 3) 2).card = 23389 := by
  obtain ⟨hS, hrank⟩ := three_columns_numbers σ hh hw
  refine pairsIn_card σ hS (fun A hA B hB => (hrank A hA B hB).trans (quickThree A hA B hB))
    2 fewBits_nine count_three fun d => ⟨fun hd => ⟨3 * (2 - d.2) + d.1, ?_, ?_⟩, ?_⟩
  · omega
  · have h1 := d.2.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (d.1 : ℕ) = (3 * (2 - (d.2 : ℕ)) + d.1) % 3 % h
      rw [show (3 * (2 - (d.2 : ℕ)) + d.1) % 3 = d.1 by omega, Nat.mod_eq_of_lt d.1.2]
    · change (d.2 : ℕ) = (2 - (3 * (2 - (d.2 : ℕ)) + d.1) / 3) % w
      rw [show 2 - (3 * (2 - (d.2 : ℕ)) + d.1) / 3 = d.2 by omega, Nat.mod_eq_of_lt h1]
  · rintro ⟨i, hi, rfl⟩
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

/-- **Patches with four rows: `2 287` pairs** in the first two columns, for every `w ≥ 4`. -/
theorem four_rows_pairs (hh : h = 4) (hw : 4 ≤ w) : (pairsIn σ (fun d => (d.2 : ℕ) < 2) 1).card = 2287 := by
  obtain ⟨hS, hrank⟩ := four_rows_numbers σ hh hw
  refine pairsIn_card σ hS (fun A hA B hB => (hrank A hA B hB).trans (quickFour A hA B hB))
    1 fewBits_eight count_four fun d => ⟨fun hd => ⟨2 * d.1 + d.2, ?_, ?_⟩, ?_⟩
  · have := d.1.2
    omega
  · have h1 := d.1.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (d.1 : ℕ) = (2 * (d.1 : ℕ) + d.2) / 2 % h
      rw [show (2 * (d.1 : ℕ) + d.2) / 2 = d.1 by omega, Nat.mod_eq_of_lt h1]
    · change (d.2 : ℕ) = (2 * (d.1 : ℕ) + d.2) % 2 % w
      rw [show (2 * (d.1 : ℕ) + d.2) % 2 = d.2 by omega, Nat.mod_eq_of_lt d.2.2]
  · rintro ⟨i, hi, rfl⟩
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

/-- **Patches with four columns: `2 287` pairs** in the first two rows, for every `h ≥ 4`. -/
theorem four_columns_pairs (hh : 4 ≤ h) (hw : w = 4) : (pairsIn σ (fun d => (d.1 : ℕ) < 2) 1).card = 2287 := by
  obtain ⟨hS, hrank⟩ := four_columns_numbers σ hh hw
  refine pairsIn_card σ hS (fun A hA B hB => (hrank A hA B hB).trans (quickFourT A hA B hB))
    1 fewBits_eight count_four' fun d => ⟨fun hd => ⟨2 * d.2 + d.1, ?_, ?_⟩, ?_⟩
  · have := d.2.2
    omega
  · have h1 := d.2.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (d.1 : ℕ) = (2 * (d.2 : ℕ) + d.1) % 2 % h
      rw [show (2 * (d.2 : ℕ) + d.1) % 2 = d.1 by omega, Nat.mod_eq_of_lt d.1.2]
    · change (d.2 : ℕ) = (2 * (d.2 : ℕ) + d.1) / 2 % w
      rw [show (2 * (d.2 : ℕ) + d.1) / 2 = d.2 by omega, Nat.mod_eq_of_lt h1]
  · rintro ⟨i, hi, rfl⟩
    exact lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by norm_num))

end Patch

end C3.Legs
