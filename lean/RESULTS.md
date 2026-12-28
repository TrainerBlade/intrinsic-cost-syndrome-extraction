# Where to find a result

[Replay instructions](README.md) · [Declaration index](DECLARATIONS.md) · [arXiv v3](https://arxiv.org/abs/2609.39705v3)

The paper numbers link to the first page of each statement in v3. The names link to the Lean declarations. Read the full type for the precise hypotheses. The six definitions specify models. The other 33 entries have proofs within those models. Several entries require multiple declarations.

**Start here.** [Cost of a cut](#t09) · [Adaptive lower bound](#t13) · [Quantum Tanner codes](#t22) · [Grid depth](#t25) · [Without feedforward](#t38) · [Open existence problem](#x22) · [Table S1](#table-s1)

## Models and cut costs

| ID | Paper | Statement | Model or proof |
|---|---|---|---|
| <a id="d01"></a>D01 | [Definition 1](https://arxiv.org/pdf/2609.39705v3#page=6) | Connectivity graph and boundary | [`IntrinsicCutCost.edgeBoundary`](upstream/Definitions/hex_60/hex_71/Def_IntrinsicCutCost_Circuit.lean#L266) · [`C3.mem_boundary_iff`](C3/New/CircuitModel.lean#L40) · [`C3.card_boundary`](C3/New/CircuitModel.lean#L52) |
| <a id="d02"></a>D02 | [Definition 2](https://arxiv.org/pdf/2609.39705v3#page=6) | Exact syndrome extraction circuit | [`IntrinsicCutCost.HwCircuit.IsExact`](upstream/Definitions/hex_60/hex_71/Def_IntrinsicCutCost_Circuit.lean#L326) · [`C3.exact_iff_states`](C3/New/CircuitModel.lean#L668) · [`C3.exact_iff_reference`](C3/New/CircuitModel.lean#L690) |
| <a id="r03"></a>R03 | [Remark 3](https://arxiv.org/pdf/2609.39705v3#page=7) | Testing each joint eigenspace suffices | [`C3.state_tests_iff`](C3/New/FrameTransfer.lean#L546) · [`C3.frame_tests_iff`](C3/New/FrameTransfer.lean#L506) |
| <a id="l04"></a>L04 | [Lemma 4](https://arxiv.org/pdf/2609.39705v3#page=7) | Minimum number of generators that act on both sides | [`C3.minimum_generators`](C3/New/CutFormulas.lean#L157) |
| <a id="l05"></a>L05 | [Lemma 5](https://arxiv.org/pdf/2609.39705v3#page=8) | Rank formula | [`C3.rank_formula`](C3/New/CutFormulas.lean#L181) |
| <a id="l06"></a>L06 | [Lemma 6](https://arxiv.org/pdf/2609.39705v3#page=8) | Mutual information of code states and correctable sets | [`C3.mutual_information`](C3/New/CutFormulas.lean#L341) |
| <a id="l07"></a>L07 | [Lemma 7](https://arxiv.org/pdf/2609.39705v3#page=8) | Schmidt coefficients of the projector onto a joint eigenspace | [`C3.projector_schmidt`](C3/New/CutFormulas.lean#L448) |
| <a id="d08"></a>D08 | [Definition 8](https://arxiv.org/pdf/2609.39705v3#page=9) | Stabilizer measurement by two parties | [`C3.TwoParty.Proto`](C3/New/TwoParty.lean#L238) · [`C3.TwoParty.Proto.lower`](C3/New/TwoParty.lean#L349) · [`C3.TwoParty.ofNet_exact`](C3/New/ProductStart.lean#L344) · [`C3.TwoParty.toNet_exact`](C3/New/ProductStart.lean#L357) |
| <a id="t09"></a>T09 | [Theorem 9](https://arxiv.org/pdf/2609.39705v3#page=9) | Interaction required across a bipartition | [`C3.TwoParty.interaction_required`](C3/New/InteractionTheorem.lean#L1014) |
| <a id="c10"></a>C10 | [Corollary 10](https://arxiv.org/pdf/2609.39705v3#page=10) | Error with missing Bell pairs | [`C3.TwoParty.missing_pairs_optimal`](C3/New/MissingPairs.lean#L673) |
| <a id="l11"></a>L11 | [Lemma 11](https://arxiv.org/pdf/2609.39705v3#page=11) | Optimal choice among the given checks of the gross code | [`C3.CutTable.proposition_4_1`](C3/New/GrossCut.lean#L309) |
| <a id="l12"></a>L12 | [Lemma 12](https://arxiv.org/pdf/2609.39705v3#page=12) | Bell pairs on the edges of a tree | [`C3.Tree.tree_iff`](C3/New/TreeNetwork.lean#L239) |

## Circuit bounds and constructions

| ID | Paper | Statement | Model or proof |
|---|---|---|---|
| <a id="t13"></a>T13 | [Theorem 13](https://arxiv.org/pdf/2609.39705v3#page=13) | Bound for adaptive circuits at every region | [`C3.theorem_13`](C3/AdaptiveCut.lean#L62) · [`C3.theorem_13_list`](C3/New/SignedLists.lean#L375) · [`C3.no_circuit`](C3/New/SignedLists.lean#L395) |
| <a id="r14"></a>R14 | [Remark 14](https://arxiv.org/pdf/2609.39705v3#page=14) | Operator Schmidt rank of common operations | [`C3.remark_14`](C3/New/Remark14.lean#L23) |
| <a id="c15"></a>C15 | [Corollary 15](https://arxiv.org/pdf/2609.39705v3#page=14) | Approximate circuits | [`C3.corollary_15`](C3/New/Approximate.lean#L88) · [`C3.corollary_15_diamond`](C3/New/Approximate.lean#L142) |
| <a id="t16"></a>T16 | [Theorem 16](https://arxiv.org/pdf/2609.39705v3#page=15) | Four layers on the rotated surface code | [`C3.theorem_16`](C3/New/Theorem16.lean#L362) · [`C3.patch_circuit`](C3/New/PatchCode.lean#L484) |
| <a id="l17"></a>L17 | [Lemma 17](https://arxiv.org/pdf/2609.39705v3#page=16) | Operations on discarded qubits in the last layer | [`C3.lemma_17`](C3/New/TerminalLayer.lean#L840) |
| <a id="t18"></a>T18 | [Theorem 18](https://arxiv.org/pdf/2609.39705v3#page=18) | Square grids with attached qubits | [`C3.theorem_18`](C3/New/Theorem18.lean#L170) |
| <a id="d19"></a>D19 | [Definition 19](https://arxiv.org/pdf/2609.39705v3#page=20) | Clifford circuits | [`IntrinsicCutCost.HwCircuit.IsCliffordCircuit`](upstream/Definitions/hex_b3/hex_18/Def_IntrinsicCutCost_Clifford.lean#L49) · [`C3.Schedule.separated_dbt`](C3/New/SeparatedCircuit.lean#L1266) · [`C3.direct_dbt`](C3/New/DirectMeasurements.lean#L331) |
| <a id="t20"></a>T20 | [Theorem 20](https://arxiv.org/pdf/2609.39705v3#page=20) | Expansion on the data qubits and constant circuit depth | [`C3.Annulus.theorem_5_1`](C3/New/AnnulusTheorem.lean#L482) |
| <a id="c21"></a>C21 | [Corollary 21](https://arxiv.org/pdf/2609.39705v3#page=21) | Counterexample to the depth bound for local-expander codes | [`C3.Annulus.corollary_5_3`](C3/New/AnnulusTheorem.lean#L523) · [`C3.Annulus.count_bound_fails`](C3/New/AnnulusCuts.lean#L228) |
| <a id="t22"></a>T22 | [Theorem 22](https://arxiv.org/pdf/2609.39705v3#page=22) | Intrinsic cost and entanglement entropy of small sets | [`C3.Tanner.theorem_22`](C3/New/VolumeLaw.lean#L382) · [`C3.Tanner.volume_law_explicit`](C3/New/VolumeLaw.lean#L196) |
| <a id="c23"></a>C23 | [Corollary 23](https://arxiv.org/pdf/2609.39705v3#page=23) | Depth bound at a region for quantum Tanner codes | [`C3.Tanner.corollary_23`](C3/New/TannerCorollaries.lean#L106) |
| <a id="r24"></a>R24 | [Remark 24](https://arxiv.org/pdf/2609.39705v3#page=23) | Edge expansion of the graph on the data qubits | [`C3.Tanner.remark_24_tanner`](C3/New/TannerCorollaries.lean#L200) · [`C3.Annulus.converse_fails`](C3/New/AnnulusCuts.lean#L253) |
| <a id="t25"></a>T25 | [Theorem 25](https://arxiv.org/pdf/2609.39705v3#page=24) | Optimal depth on a square grid for asymptotically good codes | [`IntrinsicCost.theorem_25`](IntrinsicCost/Main/Theorem25.lean#L166) · [`IntrinsicCost.theorem_25_counted`](IntrinsicCost/Main/CountedPreparation.lean#L306) · [`C3Check.counted_grid_product`](C3/CountedGridCheck.lean#L28) · [`C3.Grid.grid_law`](C3/New/GridLaw.lean#L76) |
| <a id="t26"></a>T26 | [Theorem 26](https://arxiv.org/pdf/2609.39705v3#page=25) | Adaptive circuit on a square grid for every number of sites | [`IntrinsicCost.grid_extraction`](IntrinsicCost/Extraction/GridCompiler.lean#L134) · [`C3.Grid.rectangle_counted`](C3/New/GridLaw.lean#L36) |

## Appendices and supplement

| ID | Paper | Statement | Model or proof |
|---|---|---|---|
| <a id="l27"></a>L27 | [Lemma 27](https://arxiv.org/pdf/2609.39705v3#page=30) | Exact extraction from a test of each joint eigenspace | [`C3.sector_iff`](C3/New/SectorTests.lean#L279) · [`C3.sector_reference`](C3/New/SectorTests.lean#L333) · [`C3.frame_kraus`](C3/New/FrameTransfer.lean#L513) |
| <a id="l28"></a>L28 | [Lemma 28](https://arxiv.org/pdf/2609.39705v3#page=34) | Normal form for a bipartition | [`C3.NormalForm.lemma_B_1`](C3/New/NormalForm.lean#L790) · [`C3.NormalForm.signed_normal_form`](C3/New/NormalForm.lean#L1024) |
| <a id="l29"></a>L29 | [Lemma 29](https://arxiv.org/pdf/2609.39705v3#page=36) | Expander graphs of bounded degree | [`C3.expander_supply`](C3/New/Expanders.lean#L302) |
| <a id="l30"></a>L30 | [Lemma 30](https://arxiv.org/pdf/2609.39705v3#page=36) | Vertices replaced by complete graphs | [`C3.expansion_blowup`](C3/New/DepthBounds.lean#L30) |
| <a id="c31"></a>C31 | [Corollary 31](https://arxiv.org/pdf/2609.39705v3#page=38) | Several patches with holes | [`C3.Annulus.several_patches`](C3/New/AnnulusPatches.lean#L364) |
| <a id="c32"></a>C32 | [Corollary 32](https://arxiv.org/pdf/2609.39705v3#page=44) | Depth bound for square arrays with edges of bounded length | [`C3.array_depth`](C3/New/DepthBounds.lean#L114) |
| <a id="d33"></a>D33 | [Definition 33](https://arxiv.org/pdf/2609.39705v3#page=45) | Separator size | [`IntrinsicCutCost.HasWeightedSeparators`](upstream/Definitions/hex_ed/hex_d5/Def_IntrinsicCutCost_Separator.lean#L38) |
| <a id="d34"></a>D34 | [Definition 34](https://arxiv.org/pdf/2609.39705v3#page=45) | Intrinsic cost in a range of set sizes | [`IntrinsicCutCost.HasParams`](upstream/Definitions/hex_ed/hex_d5/Def_IntrinsicCutCost_Separator.lean#L47) |
| <a id="t35"></a>T35 | [Theorem 35](https://arxiv.org/pdf/2609.39705v3#page=45) | Depth bound from separators | [`C3.separator_depth`](C3/New/DepthBounds.lean#L105) · [`C3.separator_scaling`](C3/New/DepthBounds.lean#L238) |
| <a id="c36"></a>C36 | [Corollary 36](https://arxiv.org/pdf/2609.39705v3#page=45) | Connectivity graphs that exclude a fixed minor | [`C3.minor_free_depth`](C3/New/DepthBounds.lean#L160) · [`C3.minor_free_scaling`](C3/New/DepthBounds.lean#L256) |
| <a id="c37"></a>C37 | [Corollary 37](https://arxiv.org/pdf/2609.39705v3#page=46) | Quantum Tanner codes on connectivity graphs that exclude a fixed minor | [`C3.Tanner.corollary_37`](C3/New/TannerCorollaries.lean#L150) · [`C3.Tanner.corollary_37_scaling`](C3/New/TannerCorollaries.lean#L168) |
| <a id="t38"></a>T38 | [Theorem 38](https://arxiv.org/pdf/2609.39705v3#page=49) | Depth without classical feedforward | [`C3.Fixed.no_feedforward_lower`](C3/New/NoFeedforward.lean#L105) · [`C3.Fixed.theorem_38_isTheta`](C3/New/Theorem38.lean#L291) · [`C3.Fixed.theorem_38_counted`](C3/New/GridReview.lean#L158) |
| <a id="ls1"></a>LS1 | [Lemma S1](https://arxiv.org/pdf/2609.39705v3#page=59) | Weighted sum of the bounds for individual regions | [`C3.lemma_S1`](C3/New/RankBounds.lean#L414) · [`C3.lemma_S1_rank_two`](C3/New/RankBounds.lean#L442) · [`C3.lemma_S1_list`](C3/New/ListReview.lean#L23) · [`C3.lemma_S1_rank_two_list`](C3/New/ListReview.lean#L42) |

## Reading the hypotheses

- **T09 and C10.** The cut cost χ counts the minimum number of shared Bell pairs for exact extraction. For arbitrary input data and initially unentangled ancillas, the optimal crossing counts are χ for CNOTs and ⌈χ/2⌉ for unrestricted two-site operations. For layers, the matching size of the allowed links matters. C10 treats squared reference fidelity and half the diamond norm.
- **T13 and LS1.** Use the `_list` variants when a generating list can have relations. A positive cut cost with no boundary rules out exact extraction. T13 bounds the crossing operations on each history of nonzero probability. LS1 states the resulting weighted bound on circuit depth in two-qubit layers.
- **D19, T20, C21 and C31.** The annular examples give explicit schedules in the specified circuit model. [The additional DBT predicate](upstream/Definitions/hex_b3/hex_18/Def_IntrinsicCutCost_Clifford.lean#L81) restricts preparation, return of ancillas, data measurements and reported parities. It does not impose a parity restriction on every adaptive control. The concrete schedules use single-bit Pauli controls. Identifying a formal predicate with another paper’s intended conventions requires a separate comparison.
- **T22, C23, R24 and C37.** Given the component-code hypotheses and a qualifying complex, the bounds hold for that member. T22 supplies constants uniform over those members. Its small-set conclusion includes correctability, a lower bound on χ and an entropy bound for every pure code state. The existence of the required family is a separate problem below.
- **T25.** Fix positive rate and relative distance bounds and bounded generator weight and incidence. For sufficiently large codes on full squares with N ≥ n, the optimal exact depth over placements scales as Θ(max(1, n/√N)). The lower bound holds for every placement. The upper bound supplies one. The counted version includes ancilla preparation. This theorem is independent of X22.
- **T26.** The upper bound takes a commuting list of checks with nonempty supports, bounded weight and bounded incidence. It applies to full grids of bounded aspect ratio with N ≥ n ≥ 1. The main proof uses measurement-based fan-out. The separate [X26](#x26) construction checks the teleported CNOT approach in Appendix E.
- **T38.** Once the independent random seed is fixed, the schedule cannot adapt to measurement outcomes. The physical output must already be corrected, with no pending Pauli frame. The square-grid asymptotic statement uses N ≥ 2n under the family hypotheses. It also covers final-layer readout.

## X22

**Open in Lean.** Appendix D asks for a member with both generator orders for every odd prime power p and every even j > 2. The first generators have order greater than two. The second generators have order two. The [target definitions](C3/New/X22Targets.lean#L20) distinguish this from merely finding unbounded indices.

```lean
∀ p : ℕ, IsPrimePow p → Odd p → C3.X22.AtEven p
```

Any proof of this type would establish the existence statement. For the explicit candidate in this project it suffices to prove

```lean
∀ p : ℕ, IsPrimePow p → Odd p → C3.X22.SplitGoal p
```

For each index one needs a specialization whose unnormalized adjacency operator on the group has nonconstant spectrum bounded in absolute value by 2√p. The identification of the cited generators and the equivalence with generation plus the quotient estimate are proved. The quotient route still requires both generation and the sharp spectral estimate on the quotient. A direct bound on the full group would also establish generation. An unbounded subsequence would prove a weaker conclusion. Numerical tests at finitely many indices prove neither statement.

**Reductions.** [`C3.X22.identification`](C3/New/X22Cited.lean#L957) · [`C3.X22.Data.spectral_iff_lattice`](C3/New/X22CitedLattice.lean#L406) · [`C3.X22.SplitGoal.even`](C3/New/X22Targets.lean#L66) · [`C3.X22.AtEven.unbounded`](C3/New/X22Targets.lean#L71) · [`C3.Tanner.infinite_family`](C3/New/ComponentExistence.lean#L615)

## X26

**Appendix E.** Follow the tile round, disjoint batches, matching schedules and full compiler through the depth calculation. The counted version includes preparation.

[`C3.Slots.tile_round`](C3/New/TilePaths.lean#L131) · [`C3.Slots.tile_batch`](C3/New/TileBatches.lean#L283) · [`C3.Slots.tile_matching`](C3/New/GridMatchings.lean#L151) · [`C3.Slots.grid_circuit`](C3/New/GridDepth.lean#L196) · [`C3.Slots.grid_depth`](C3/New/GridDepth.lean#L207) · [`C3.Slots.grid_circuit_counted`](C3/New/GridReview.lean#L345)

## Table S1

The entries link to the formal row certificates for the finite layouts. A circuit witness establishes an upper bound. Equality requires the matching lower bound in the stated gate model. Some distances are cited inputs. These checks do not certify a noise threshold or a fault-tolerant circuit distance. See the [numerical table](../checks/table-s1.csv) and the [separate finite tests](../README.md#reproduce-the-calculations).

| ID | Layout | Registered checks |
|---|---|---|
| <a id="tab01"></a>TAB01 | Rotated patch, side 3 | [`C3.surface3_row`](C3/New/SurfaceTable.lean#L85) |
| <a id="tab02"></a>TAB02 | Rotated patch, side 5 | [`C3.surface5_row`](C3/New/SurfaceTable.lean#L99) |
| <a id="tab03"></a>TAB03 | BB 72 | [`C3.Bb72.row`](C3/New/RowBb72.lean#L199) · [`C3.bb72_minimum`](C3/New/BicycleCodes.lean#L317) |
| <a id="tab04"></a>TAB04 | BB 108 | [`C3.Bb108.row`](C3/New/RowBb108.lean#L274) · [`C3.bb108_minimum`](C3/New/BicycleCodes.lean#L322) |
| <a id="tab05"></a>TAB05 | Split 72 | [`C3.Split72.row`](C3/New/RowSplit72.lean#L552) · [`C3.Split72.degree`](C3/New/RowSplit72.lean#L566) |
| <a id="tab06"></a>TAB06 | HGP 45 | [`C3.Hgp45.row`](C3/New/RowHgp45.lean#L122) · [`C3.Hgp45.strings_eq`](C3/New/Hgp45Schedule.lean#L46) · [`C3.Hgp45.matching_sizes`](C3/New/Hgp45Schedule.lean#L49) · [`C3.Hgp45.overlaps`](C3/New/Hgp45Schedule.lean#L57) |
| <a id="tab07"></a>TAB07 | HGP 45, attached grid | [`C3.Grid45.row`](C3/New/RowGrid45.lean#L893) · [`C3.Hgp45.grid_groups`](C3/New/Hgp45Schedule.lean#L72) |
| <a id="tab08"></a>TAB08 | HGP 58 | [`C3.Hgp58.row`](C3/New/RowHgp58.lean#L145) |
| <a id="tab09"></a>TAB09 | HGP 58, attached grid | [`C3.Grid58.row`](C3/New/RowGrid58.lean#L1183) · [`C3.Hgp45.grid_groups`](C3/New/Hgp45Schedule.lean#L72) |
| <a id="tab10"></a>TAB10 | LP 40 | [`C3.Lp40.row`](C3/New/RowLp40.lean#L116) |
| <a id="tab11"></a>TAB11 | Quantum Tanner 60 | [`C3.Qt60.row`](C3/New/RowQt60.lean#L156) |
| <a id="tab12"></a>TAB12 | Quantum Tanner 144 | [`C3.Qt144.row`](C3/New/RowQt144.lean#L438) |
| <a id="tab13"></a>TAB13 | Color 19 | [`C3.Color19.row`](C3/New/RowColor19.lean#L82) |
| <a id="tab14"></a>TAB14 | Color 37 | [`C3.Color37.row`](C3/New/RowColor37.lean#L110) |
| <a id="tab15"></a>TAB15 | Steane 7 | [`C3.Steane7.row`](C3/New/RowSteane7.lean#L69) |

## Additional arguments

These are internal IDs for unnumbered arguments, illustrations and checks. Each link gives a starting point. The [declaration index](DECLARATIONS.md) lists the rest by ID. X32 denotes the comparison with the manuscript, which is a review task. X22 and X26 have their own sections above.

| ID | Argument | One entry point |
|---|---|---|
| X01 | Five-qubit example and outcome statistics | [`C3.Generators.five_qubits`](C3/New/FiveQubits.lean#L837) |
| X02 | Generator relations, references and Pauli frames | [`C3.proj_rank`](C3/New/SignedLists.lean#L59) |
| X03 | Conventions for cut invariants | [`C3.Conventions.constraint_rank`](C3/New/Conventions.lean#L140) |
| X04 | Sequential parity protocol | [`C3.Parity.parity_run`](C3/New/ParityProtocol.lean#L691) |
| X05 | Bell measurement with limited resources | [`C3.Generators.bell_measurement`](C3/New/FiveQubits.lean#L818) |
| X06 | Trace norm and reference tests | [`C3.pass_bounds`](C3/New/Approximate.lean#L56) |
| X07 | Table I checks | [`C3.Surface.surface_circuits`](C3/New/SurfaceTwelve.lean#L338) |
| X08 | CSS and torus calculations | [`C3.CutTable.css_cut`](C3/New/CssCut.lean#L119) |
| X09 | Mitten checks | [`C3.Mitten.mitten_codes`](C3/New/MittenLarge.lean#L32) |
| X10 | Balanced cut witnesses | [`C3.CutTable.gross_search`](C3/New/OtherCuts.lean#L43) |
| X11 | State preparation from extraction | [`C3.Resource.state_of_extraction`](C3/New/ResourceState.lean#L637) |
| X12 | Four modules on a cycle | [`C3.Cycle.four_modules`](C3/New/FourCycle.lean#L660) |
| X13 | Operator rank, matchings and expected bounds | [`C3.chi_le_logRank`](C3/New/BranchRank.lean#L106) |
| X14 | Rotated-patch cuts | [`C3.patch_two_cuts`](C3/New/PatchCuts.lean#L542) |
| X15 | Leg counting | [`C3.Legs.legRank_proj`](C3/New/LegRank.lean#L429) |
| X16 | Local constraints | [`C3.Legs.star_legs`](C3/New/LocalStar.lean#L175) |
| X17 | Patch normalizers | [`C3.Legs.patch_normalizer`](C3/New/PatchLegs.lean#L126) |
| X18 | Restricted patch schedules | [`C3.patch_depth_six`](C3/New/PatchDepth.lean#L339) |
| X19 | Attached-grid cuts | [`C3.comparison_45`](C3/New/GridComparison.lean#L116) |
| X20 | Annular construction | [`C3.Annulus.card_annQ`](C3/New/Annulus.lean#L547) |
| X21 | Crossing counts for particular generator lists | [`C3.Generators.path_example`](C3/New/GeneratorExamples.lean#L584) |
| X23 | Separator specializations | [`C3.Tanner.VolumeLaw.params`](C3/New/TannerCorollaries.lean#L69) |
| X24 | Clique constructions and weighted partitions | [`C3.Clique.partition_depth`](C3/New/WeightedPartition.lean#L431) |
| X25 | Grid bounds and preparation | [`IntrinsicCost.finite_lower_bound_ceil`](IntrinsicCost/LowerBound/Grid.lean#L311) |
| X27 | Fixed circuits and light cones | [`C3.Fixed.FixedCircuit.exact_at`](C3/New/FixedCircuit.lean#L414) |
| X28 | Unitary routing and final readout | [`C3.Fixed.final_readout`](C3/New/Theorem38.lean#L33) |
| X29 | Frame corrections | [`C3.Slots.framed_schedule`](C3/New/FrameTracking.lean#L512) |
| X30 | Circuit verification from schedules | [`C3.circuit_of_check`](C3/New/CircuitCertificate.lean#L590) |
| X31 | Finite rotated-patch instances | [`C3.Surface3.four_le`](C3/New/SurfaceTable.lean#L38) · [`C3.Surface5.four_le`](C3/New/SurfaceTable.lean#L72) |
| X33 | Padding and the scope of volume laws | [`C3.Padded.good_without_volume_law`](C3/New/PaddedCodes.lean#L329) |
| X34 | Matching bound | [`C3.boundary_cover`](C3/New/OneRegion.lean#L105) |
| X35 | Syndrome-only and state-only variants | [`C3.Generators.bell_outcome_only`](C3/New/BellBasis.lean#L493) |
| X36 | Postmeasurement pairs | [`C3.LocalPairs.measured_state_pairs`](C3/New/LocalBellPairs.lean#L158) |
| X37 | Earlier bipartite bounds | [`C3.Earlier.discrimination`](C3/New/EarlierBounds.lean#L244) |
| X38 | Presentation changes and depth | [`C3.same_layers`](C3/New/SmallRemarks.lean#L55) |
| X39 | Supplemental weights | [`C3.GridWeights.weights_45`](C3/New/ArchivedWeights.lean#L242) |
| X40 | Normal form and related observations | [`C3.NormalForm.pair_cost`](C3/New/NormalFormStates.lean#L109) |
