import C3.New.RowGrid45
import C3.New.RowGrid58
import C3.New.LowerCertificate
import C3.New.SignedLists

/-!
# The archived weights on the two grids with attached qubits (supplement, section S4)

The archive contains rational weights of regions and sites for the lower bound of Lemma S1.  They have the ratio `b = 37/5` for the
45-qubit code and `b = 194/25` for the 58-qubit code, so they give eight layers with two-qubit operations for operator Schmidt rank at
most two and five layers for arbitrary operations.  Theorem 18 gives more, 11 and 7.

Data of `evidence/finite-evidence/circuits/published-circuit-study/results/`:

* `hgp45-grid/cut-certificate.json`, SHA-256
  `a7146faecac553e68153c5e423dd93e7b499d8056f0e8a122f19a6165b77061d`
* `hgp58-grid/cut-certificate.json`, SHA-256
  `588f412572d6751bdc9da0bd081381cfbece74746673bada7ac8e3d7e5062b4f`
* the edges are those of `definition.json` in the same directories (checksums in `RowGrid45` and `RowGrid58`).

All weights are multiplied by the common denominator, 40 or 50.  The site with the number `i` is the site `i` of the archive.
-/

set_option linter.unusedSectionVars false

namespace C3.GridWeights

open IntrinsicCutCost Matrix IntrinsicCost

/-! ### The test -/

/-- The test of archived weights: on every edge, the weights of the regions that it leaves sum to at most the two potentials; the sum of
the potentials is `S` and the weighted sum of the cut costs is `T`. -/
def weightCheck (E : List (ℕ × ℕ)) (N n ρ b Y S T : ℕ) (rows : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (E.all fun p => Nat.ble (cutSum L p.1 p.2 0) (Nat.add (pot b Y p.1) (pot b Y p.2))) &&
    (Nat.beq (potSum b Y N 0) S &&
      force (packR (Nat.add n n) rows) fun P => force (ones (Nat.add n n) rows.length) fun O =>
        Nat.beq (costSum (fun m => costN (Nat.add n n) rows.length ρ P O (twice n m)) L 0) T)

section Sound

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] {G : SimpleGraph V} {pos : D ↪ V}

/-- **Soundness of the test.** -/
theorem weights_of_check {N n : ℕ} (hn : 0 < n) (cd : Coding V N) (hlt : ∀ q, cd.enc (pos q) < n)
    (he : ∀ i < n, ∃ q, cd.enc (pos q) = i) (C : PauliList D) (rows : List ℕ) (hl : rows.length = C.r)
    (hbin : ∀ j : Fin C.r, C.bin j = vecOf (pairCode n fun q => cd.enc (pos q)) (rows.getD j 0)) {ρ : ℕ}
    (hr : rankN (n + n) rows = ρ) {E : List (ℕ × ℕ)}
    (hE : ∀ u v, G.Adj u v → (cd.enc u, cd.enc v) ∈ E ∨ (cd.enc v, cd.enc u) ∈ E) {b Y S T : ℕ} {L : List (ℕ × ℕ)}
    (h : weightCheck E N n ρ b Y S T rows L = true) :
    (∀ u v, G.Adj u v → ∑ i : Fin L.length, (L.get i).2 * (cutE (fun v => (L.get i).1.testBit (cd.enc v)) u v).toNat ≤
        pot b Y (cd.enc u) + pot b Y (cd.enc v)) ∧
      ∑ v, pot b Y (cd.enc v) = S ∧
      ∑ i : Fin L.length, (L.get i).2 *
        chi C.space (dataIn pos (reg fun v => (L.get i).1.testBit (cd.enc v)) : Set D) = T := by
  classical
  unfold weightCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true, force_eq, force_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun u v huv => ?_, ?_, ?_⟩
  · have h4 : ∀ u v, (cd.enc u, cd.enc v) ∈ E →
        ∑ i : Fin L.length, (L.get i).2 * (cutE (fun v => (L.get i).1.testBit (cd.enc v)) u v).toNat ≤
          pot b Y (cd.enc u) + pot b Y (cd.enc v) := by
      intro u v huv
      have h5 := Nat.le_of_ble_eq_true (List.all_eq_true.mp h1 _ huv)
      rw [cutSum_eq, zero_add] at h5
      exact h5
    rcases hE u v huv with h5 | h5
    · exact h4 u v h5
    · have h6 := h4 v u h5
      rw [add_comm]
      refine le_trans (le_of_eq ?_) h6
      exact Finset.sum_congr rfl fun i _ => by rw [cutE_symm]
  · have h4 := Nat.eq_of_beq_eq_true h2
    rw [potSum_eq, zero_add] at h4
    rw [← h4]
    exact sum_range_eq cd.enc (fun u v h => by rw [← cd.dec_enc u, h, cd.dec_enc]) cd.enc_lt
      (fun i hi => ⟨cd.dec i, cd.enc_dec i hi⟩) _
  · have h4 := Nat.eq_of_beq_eq_true h3
    rw [costSum_eq, zero_add] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Eq.symm ?_)
    refine regionCost_eq hn hlt he C rows hl hbin hr _ _ fun q => ?_
    unfold dataIn reg
    simp

end Sound

/-! ### The data -/

/-- The archived regions as masks of sites, with their weights times 40. -/
def regions45 : List (ℕ × ℕ) :=
  [(0x2, 1), (0x8, 1), (0x20, 1), (0x40, 1), (0x100, 1), (0x400, 1), (0x2000, 1), (0x8000, 1), (0x20000, 1), (0x40000, 1),
    (0x100000, 1), (0x400000, 1), (0x2000000, 1), (0x8000000, 1), (0x20000000, 1), (0x40000000, 1), (0x100000000, 1),
    (0x400000000, 1), (0x2000000000, 1), (0x8000000000, 1), (0x20000000000, 1), (0x80000000000, 1),
    (0x3fe0003800000000000003f, 1), (0x7fffe001f8000000000000fff, 1), (0xffffffe00ff800000000003ffff, 1),
    (0x1ffffffffe07ff8000000000ffffff, 1), (0x3ffffffffffe3fff800000003fffffff, 1), (0x7fffffffffffffffff8000000fffffffff, 1),
    (0xffffffffffffffffffff8007e07fffffffff, 1), (0x1ffffffffffffffffffffff81ffe3ffffffffff, 1),
    (0x201008040201008040200000208200041041041, 1), (0x6030180c06030180c06000006186000c30c30c3, 1),
    (0xe070381c0e070381c0e00000e38e001c71c71c7, 1), (0x1e0f0783c1e0f0783c1e00001e79e003cf3cf3cf, 1),
    (0x3e1f0f87c3e1f0f87c3e00003efbe007df7df7df, 1), (0x7e3f1f8fc7e3f1f8fc7e00007fffe00fffffffff, 1),
    (0xfe7f3f9fcfe7f3f9fcfe4924ffffe49fffffffff, 1), (0x1feff7fbfdfeff7fbfdfedb6dffffedbfffffffff, 1)]

/-- The archived potentials times 40, one bit for each site. -/
def potentials45 : ℕ := 0x15555555555555555555400000000000000000000

/-- The archived edges of the connectivity graph. -/
def edges45 : List (ℕ × ℕ) :=
  [(0, 81), (81, 90), (81, 82), (1, 82), (82, 91), (82, 83), (2, 83), (83, 92), (83, 84), (3, 84), (84, 93), (84, 85), (4, 85),
    (85, 94), (85, 86), (5, 86), (86, 95), (86, 87), (63, 87), (87, 96), (87, 88), (64, 88), (88, 97), (88, 89), (65, 89),
    (89, 98), (6, 90), (90, 99), (90, 91), (7, 91), (91, 100), (91, 92), (8, 92), (92, 101), (92, 93), (9, 93), (93, 102),
    (93, 94), (10, 94), (94, 103), (94, 95), (11, 95), (95, 104), (95, 96), (66, 96), (96, 105), (96, 97), (67, 97), (97, 106),
    (97, 98), (68, 98), (98, 107), (12, 99), (99, 108), (99, 100), (13, 100), (100, 109), (100, 101), (14, 101), (101, 110),
    (101, 102), (15, 102), (102, 111), (102, 103), (16, 103), (103, 112), (103, 104), (17, 104), (104, 113), (104, 105),
    (69, 105), (105, 114), (105, 106), (70, 106), (106, 115), (106, 107), (71, 107), (107, 116), (18, 108), (108, 117),
    (108, 109), (19, 109), (109, 118), (109, 110), (20, 110), (110, 119), (110, 111), (21, 111), (111, 120), (111, 112),
    (22, 112), (112, 121), (112, 113), (23, 113), (113, 122), (113, 114), (72, 114), (114, 123), (114, 115), (73, 115),
    (115, 124), (115, 116), (74, 116), (116, 125), (24, 117), (117, 126), (117, 118), (25, 118), (118, 127), (118, 119),
    (26, 119), (119, 128), (119, 120), (27, 120), (120, 129), (120, 121), (28, 121), (121, 130), (121, 122), (29, 122),
    (122, 131), (122, 123), (75, 123), (123, 132), (123, 124), (76, 124), (124, 133), (124, 125), (77, 125), (125, 134),
    (30, 126), (126, 135), (126, 127), (31, 127), (127, 136), (127, 128), (32, 128), (128, 137), (128, 129), (33, 129),
    (129, 138), (129, 130), (34, 130), (130, 139), (130, 131), (35, 131), (131, 140), (131, 132), (78, 132), (132, 141),
    (132, 133), (79, 133), (133, 142), (133, 134), (80, 134), (134, 143), (45, 135), (135, 144), (135, 136), (46, 136),
    (136, 145), (136, 137), (47, 137), (137, 146), (137, 138), (48, 138), (138, 147), (138, 139), (49, 139), (139, 148),
    (139, 140), (50, 140), (140, 149), (140, 141), (36, 141), (141, 150), (141, 142), (37, 142), (142, 151), (142, 143),
    (38, 143), (143, 152), (51, 144), (144, 153), (144, 145), (52, 145), (145, 154), (145, 146), (53, 146), (146, 155),
    (146, 147), (54, 147), (147, 156), (147, 148), (55, 148), (148, 157), (148, 149), (56, 149), (149, 158), (149, 150),
    (39, 150), (150, 159), (150, 151), (40, 151), (151, 160), (151, 152), (41, 152), (152, 161), (57, 153), (153, 154),
    (58, 154), (154, 155), (59, 155), (155, 156), (60, 156), (156, 157), (61, 157), (157, 158), (62, 158), (158, 159),
    (42, 159), (159, 160), (43, 160), (160, 161), (44, 161)]

/-- The archived regions as masks of sites, with their weights times 50. -/
def regions58 : List (ℕ × ℕ) :=
  [(0x1, 1), (0x4, 1), (0x10, 1), (0x40, 1), (0x100, 1), (0x400, 1), (0x1000, 1), (0x4000, 1), (0x10000, 1), (0x40000, 1),
    (0x100000, 1), (0x400000, 1), (0x1000000, 1), (0x4000000, 1), (0x10000000, 1), (0x40000000, 1), (0x100000000, 1),
    (0x400000000, 1), (0x1000000000, 1), (0x4000000000, 1), (0x10000000000, 1), (0x40000000000, 1), (0x100000000000, 1),
    (0x400000000000, 1), (0x1000000000000, 1), (0x2000000000000, 1), (0x8000000000000, 1), (0x20000000000000, 1),
    (0x80000000000000, 1), (0x200000000000000, 1), (0x3ff000038000000000000000007f, 1), (0xfffff0001f80000000000000003fff, 1),
    (0x3fffffff000ff800000000000001fffff, 1), (0xffffffffff007ff8000000000000fffffff, 1),
    (0x3ffffffffffff03fff800000000007ffffffff, 1), (0xfffffffffffffff1ffff8000000003ffffffffff, 1),
    (0x3ffffffffffffffffffffff80000001ffffffffffff, 1), (0xfffffffffffffffffffffffff8001fc0fffffffffffff, 1),
    (0x3fffffffffffffffffffffffffff80fffc7fffffffffffff, 1), (0x401004010040100401004010000001020400040810204081, 1),
    (0xc0300c0300c0300c0300c030000003060c000c183060c183, 1), (0x1c0701c0701c0701c0701c0700000070e1c001c3870e1c387, 1),
    (0x3c0f03c0f03c0f03c0f03c0f000000f1e3c003c78f1e3c78f, 1), (0x7c1f07c1f07c1f07c1f07c1f000001f3e7c007cf9f3e7cf9f, 1),
    (0xfc3f0fc3f0fc3f0fc3f0fc3f000003f7efc00fdfbf7efdfbf, 1), (0x1fc7f1fc7f1fc7f1fc7f1fc7f000007ffffc01ffffffffffff, 1),
    (0x3fcff3fcff3fcff3fcff3fcff24924fffffc93ffffffffffff, 1), (0x7fdff7fdff7fdff7fdff7fdff6db6dfffffdb7ffffffffffff, 1)]

/-- The archived potentials times 50, one bit for each site. -/
def potentials58 : ℕ := 0xaa955aa955aa955aa955aa9550000000000000000000000000

/-- The archived edges of the connectivity graph. -/
def edges58 : List (ℕ × ℕ) :=
  [(0, 100), (100, 110), (100, 101), (1, 101), (101, 111), (101, 102), (2, 102), (102, 112), (102, 103), (3, 103), (103, 113),
    (103, 104), (4, 104), (104, 114), (104, 105), (5, 105), (105, 115), (105, 106), (6, 106), (106, 116), (106, 107), (79, 107),
    (107, 117), (107, 108), (80, 108), (108, 118), (108, 109), (81, 109), (109, 119), (7, 110), (110, 120), (110, 111),
    (8, 111), (111, 121), (111, 112), (9, 112), (112, 122), (112, 113), (10, 113), (113, 123), (113, 114), (11, 114),
    (114, 124), (114, 115), (12, 115), (115, 125), (115, 116), (13, 116), (116, 126), (116, 117), (82, 117), (117, 127),
    (117, 118), (83, 118), (118, 128), (118, 119), (84, 119), (119, 129), (14, 120), (120, 130), (120, 121), (15, 121),
    (121, 131), (121, 122), (16, 122), (122, 132), (122, 123), (17, 123), (123, 133), (123, 124), (18, 124), (124, 134),
    (124, 125), (19, 125), (125, 135), (125, 126), (20, 126), (126, 136), (126, 127), (85, 127), (127, 137), (127, 128),
    (86, 128), (128, 138), (128, 129), (87, 129), (129, 139), (21, 130), (130, 140), (130, 131), (22, 131), (131, 141),
    (131, 132), (23, 132), (132, 142), (132, 133), (24, 133), (133, 143), (133, 134), (25, 134), (134, 144), (134, 135),
    (26, 135), (135, 145), (135, 136), (27, 136), (136, 146), (136, 137), (88, 137), (137, 147), (137, 138), (89, 138),
    (138, 148), (138, 139), (90, 139), (139, 149), (28, 140), (140, 150), (140, 141), (29, 141), (141, 151), (141, 142),
    (30, 142), (142, 152), (142, 143), (31, 143), (143, 153), (143, 144), (32, 144), (144, 154), (144, 145), (33, 145),
    (145, 155), (145, 146), (34, 146), (146, 156), (146, 147), (91, 147), (147, 157), (147, 148), (92, 148), (148, 158),
    (148, 149), (93, 149), (149, 159), (35, 150), (150, 160), (150, 151), (36, 151), (151, 161), (151, 152), (37, 152),
    (152, 162), (152, 153), (38, 153), (153, 163), (153, 154), (39, 154), (154, 164), (154, 155), (40, 155), (155, 165),
    (155, 156), (41, 156), (156, 166), (156, 157), (94, 157), (157, 167), (157, 158), (95, 158), (158, 168), (158, 159),
    (96, 159), (159, 169), (42, 160), (160, 170), (160, 161), (43, 161), (161, 171), (161, 162), (44, 162), (162, 172),
    (162, 163), (45, 163), (163, 173), (163, 164), (46, 164), (164, 174), (164, 165), (47, 165), (165, 175), (165, 166),
    (48, 166), (166, 176), (166, 167), (97, 167), (167, 177), (167, 168), (98, 168), (168, 178), (168, 169), (99, 169),
    (169, 179), (58, 170), (170, 180), (170, 171), (59, 171), (171, 181), (171, 172), (60, 172), (172, 182), (172, 173),
    (61, 173), (173, 183), (173, 174), (62, 174), (174, 184), (174, 175), (63, 175), (175, 185), (175, 176), (64, 176),
    (176, 186), (176, 177), (49, 177), (177, 187), (177, 178), (50, 178), (178, 188), (178, 179), (51, 179), (179, 189),
    (65, 180), (180, 190), (180, 181), (66, 181), (181, 191), (181, 182), (67, 182), (182, 192), (182, 183), (68, 183),
    (183, 193), (183, 184), (69, 184), (184, 194), (184, 185), (70, 185), (185, 195), (185, 186), (71, 186), (186, 196),
    (186, 187), (52, 187), (187, 197), (187, 188), (53, 188), (188, 198), (188, 189), (54, 189), (189, 199), (72, 190),
    (190, 191), (73, 191), (191, 192), (74, 192), (192, 193), (75, 193), (193, 194), (76, 194), (194, 195), (77, 195),
    (195, 196), (78, 196), (196, 197), (55, 197), (197, 198), (56, 198), (198, 199), (57, 199)]

/-! ### The two codes -/

/-- The packed rows are the checks. -/
lemma grid_bin (ℓ : ℕ) {n : ℕ} {e : HD ℓ → ℕ} (hlt : ∀ q, e q < n) (hx hz : List ℕ) (hl : hx.length = 3 * ℓ + ℓ * 3)
    (hok : okRows hx hz = true) (hkind : ∀ j, hgpKind ℓ j = Nat.beq (hx.getD j 0) 0)
    (hH : ∀ j q, hgpRow ℓ j q = vecOf e (hx.getD j 0 ||| hz.getD j 0) q) (σ : Fin (3 * ℓ + ℓ * 3) → ZMod 2)
    (j : Fin (3 * ℓ + ℓ * 3)) : (hgpS ℓ σ).bin j = vecOf (pairCode n e) ((joinRows n hx hz).getD j 0) := by
  obtain ⟨h1, h2⟩ := okRows_sound hok
  refine css_bin hlt (hgpKind ℓ) (hgpRow ℓ) σ hx hz hl (h1.symm.trans hl) (fun j hj => ?_) (fun j hj => ?_) j
  · rw [hkind] at hj
    have h3 : hx.getD j 0 ≠ 0 := Nat.ne_of_beq_eq_false hj
    rcases h2 j (by omega) with h4 | h4
    · exact absurd h4.1 h3
    · refine ⟨funext fun q => ?_, h4⟩
      rw [hH, h4.2, Nat.or_zero]
  · rw [hkind] at hj
    have h3 : hx.getD j 0 = 0 := Nat.eq_of_beq_eq_true hj
    rcases h2 j (by omega) with h4 | h4
    · refine ⟨funext fun q => ?_, h4.2, h4.1⟩
      rw [hH, h4.1, Nat.zero_or]
    · exact absurd h3 h4.1

/-- The archived edges are the edges of the grid with attached qubits. -/
lemma edges_45 : (∀ u v, (attachedGrid 9).Adj u v →
      (gridCoding6.enc u, gridCoding6.enc v) ∈ edges45 ∨ (gridCoding6.enc v, gridCoding6.enc u) ∈ edges45) ∧
    ∀ p ∈ edges45, (attachedGrid 9).Adj (gridCoding6.dec p.1) (gridCoding6.dec p.2) :=
  ⟨attached_edges (fun _ _ h => h.symm) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

lemma edges_58 : (∀ u v, (attachedGrid 10).Adj u v →
      (gridCoding7.enc u, gridCoding7.enc v) ∈ edges58 ∨ (gridCoding7.enc v, gridCoding7.enc u) ∈ edges58) ∧
    ∀ p ∈ edges58, (attachedGrid 10).Adj (gridCoding7.dec p.1) (gridCoding7.dec p.2) :=
  ⟨attached_edges (fun _ _ h => h.symm) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

lemma check_45 : rankN (45 + 45) (joinRows 45 Grid45.hx Grid45.hz) = 36 ∧
    weightCheck edges45 162 45 36 1 potentials45 40 296 (joinRows 45 Grid45.hx Grid45.hz) regions45 = true := by decide +kernel

lemma check_58 : rankN (58 + 58) (joinRows 58 Grid58.hx Grid58.hz) = 42 ∧
    weightCheck edges58 200 58 42 1 potentials58 50 388 (joinRows 58 Grid58.hx Grid58.hz) regions58 = true := by decide +kernel

/-- The regions of the first certificate. -/
def region45 (i : Fin regions45.length) (v : GridSite 9) : Bool := (regions45.get i).1.testBit (gridCoding6.enc v)

/-- The weight of a region, times 40. -/
def weight45 (i : Fin regions45.length) : ℕ := (regions45.get i).2

/-- The weight of a site, times 40. -/
def site45 (v : GridSite 9) : ℕ := pot 1 potentials45 (gridCoding6.enc v)

/-- The regions of the second certificate. -/
def region58 (i : Fin regions58.length) (v : GridSite 10) : Bool := (regions58.get i).1.testBit (gridCoding7.enc v)

/-- The weight of a region, times 50. -/
def weight58 (i : Fin regions58.length) : ℕ := (regions58.get i).2

/-- The weight of a site, times 50. -/
def site58 (v : GridSite 10) : ℕ := pot 1 potentials58 (gridCoding7.enc v)

/-- **The archived weights for the 45-qubit code have the ratio `b = 37/5`.**  They are feasible on every edge of the grid with attached
qubits, and every exact circuit has at least eight layers with two-qubit operations if these have operator Schmidt rank at most two, and at
least five for arbitrary operations. -/
theorem weights_45 (σ : Fin (3 * 6 + 6 * 3) → ZMod 2) :
    (∀ u v, (attachedGrid 9).Adj u v → ∑ i, weight45 i * (cutE (region45 i) u v).toNat ≤ site45 u + site45 v) ∧
      ((∑ i, weight45 i * chi (hgpS 6 σ).space (dataIn (hgpPos 6) (reg (region45 i)) : Set (HD 6)) : ℕ) : ℚ) /
        ((∑ v, site45 v : ℕ) : ℚ) = 37 / 5 ∧
      ∀ c : HwCircuit (attachedGrid 9) (hgpPos 6) (Fin (hgpS 6 σ).r → ZMod 2), c.IsExact (hgpS 6 σ) →
        ((c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → 8 ≤ c.T2) ∧ 5 ≤ c.T2 := by
  have hs : ∀ i : Fin 45, ∃ q, gridCoding6.enc (hgpPos 6 q) = i := by decide +kernel
  have hlt : ∀ q, gridCoding6.enc (hgpPos 6 q) < 45 := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := weights_of_check (n := 45) (pos := hgpPos 6) (by norm_num) gridCoding6 hlt (fun i hi => hs ⟨i, hi⟩) (hgpS 6 σ)
    (joinRows 45 Grid45.hx Grid45.hz) rfl
    (grid_bin 6 hlt Grid45.hx Grid45.hz rfl (by decide +kernel) Grid45.checks.1 Grid45.checks.2 σ) check_45.1 edges_45.1 check_45.2
  have h2' : ∑ v, site45 v = 40 := h2
  have h3' : ∑ i, weight45 i * chi (hgpS 6 σ).space (dataIn (hgpPos 6) (reg (region45 i)) : Set (HD 6)) = 296 := h3
  refine ⟨h1, ?_, fun c hex => ?_⟩
  · rw [h2', h3']
    norm_num
  · have h4 := weights_lower (hgpS 6 σ) (commuting_of_space (hgp_commuting 6) (hgpS_space 6 σ)) region45 weight45 site45 h1 7
      (by rw [h2', h3']; norm_num) c hex
    have h5 := h4.2 (attached_ancilla 6)
    exact ⟨h4.1, by omega⟩

/-- **The archived weights for the 58-qubit code have the ratio `b = 194/25`**, with the same consequences. -/
theorem weights_58 (σ : Fin (3 * 7 + 7 * 3) → ZMod 2) :
    (∀ u v, (attachedGrid 10).Adj u v → ∑ i, weight58 i * (cutE (region58 i) u v).toNat ≤ site58 u + site58 v) ∧
      ((∑ i, weight58 i * chi (hgpS 7 σ).space (dataIn (hgpPos 7) (reg (region58 i)) : Set (HD 7)) : ℕ) : ℚ) /
        ((∑ v, site58 v : ℕ) : ℚ) = 194 / 25 ∧
      ∀ c : HwCircuit (attachedGrid 10) (hgpPos 7) (Fin (hgpS 7 σ).r → ZMod 2), c.IsExact (hgpS 7 σ) →
        ((c.AllPrims fun p => p.IsTwoQubit → RankLE 2 p) → 8 ≤ c.T2) ∧ 5 ≤ c.T2 := by
  have hs : ∀ i : Fin 58, ∃ q, gridCoding7.enc (hgpPos 7 q) = i := by decide +kernel
  have hlt : ∀ q, gridCoding7.enc (hgpPos 7 q) < 58 := by decide +kernel
  obtain ⟨h1, h2, h3⟩ := weights_of_check (n := 58) (pos := hgpPos 7) (by norm_num) gridCoding7 hlt (fun i hi => hs ⟨i, hi⟩) (hgpS 7 σ)
    (joinRows 58 Grid58.hx Grid58.hz) rfl
    (grid_bin 7 hlt Grid58.hx Grid58.hz rfl (by decide +kernel) Grid58.checks.1 Grid58.checks.2 σ) check_58.1 edges_58.1 check_58.2
  have h2' : ∑ v, site58 v = 50 := h2
  have h3' : ∑ i, weight58 i * chi (hgpS 7 σ).space (dataIn (hgpPos 7) (reg (region58 i)) : Set (HD 7)) = 388 := h3
  refine ⟨h1, ?_, fun c hex => ?_⟩
  · rw [h2', h3']
    norm_num
  · have h4 := weights_lower (hgpS 7 σ) (commuting_of_space (hgp_commuting 7) (hgpS_space 7 σ)) region58 weight58 site58 h1 7
      (by rw [h2', h3']; norm_num) c hex
    have h5 := h4.2 (attached_ancilla 7)
    exact ⟨h4.1, by omega⟩

end C3.GridWeights
