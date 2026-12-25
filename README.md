# AI4Math — Formalized Analytic Number Theory & Combinatorics in Lean 4

<p align="center">
  <b>English</b> | <a href="README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/Verified%20Proofs-503%20(142,244%20lines)-brightgreen.svg" />
  <img alt="Upstream" src="https://img.shields.io/badge/Upstream%20Merged-383%20Proofs-informational.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/Axioms-Standard%20Only%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** is a curated, machine-checked Lean 4.36.0 library of **503 formally verified theorems and lemmas** (**142,244 lines**, `0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) spanning **analytic & algebraic number theory, extremal combinatorics, graph theory, Latin squares, communication complexity, and Diophantine approximation**, authored by **Yihao Yang** (`qubyyang`) using a coordinated human-in-the-loop multi-agent workflow (**Antigravity Hub** + **Codex CLI Worker Pool**).

- **383 proofs merged upstream** under `qubyyang` onto `origin/main` of the collaborative formalization repository (`130,537` lines, **0 verification strikes**, across **13 research desks**):
  - **Goldbach (`Conjectures.Goldbach.*`)**: **159** merged proofs (`42,992` lines)
  - **Erdős Problems (`Conjectures.Erdos.*`)**: **44** merged proofs (`21,216` lines)
  - **MOLS(10) (`Conjectures.MolsTen.*`)**: **30** merged proofs (`11,755` lines)
  - **Lonely Runner (`Conjectures.LonelyRunner.*`)**: **7** merged proofs (`18,573` lines)
  - **Vizing's Conjecture (`Conjectures.Vizing.*`)**: **7** merged proofs (`6,417` lines)
  - **Tutte's 5-Flow Conjecture (`Conjectures.FiveFlow.*`)**: **6** merged proofs (`6,479` lines)
  - **Log-Rank Conjecture (`Conjectures.LogRank.*`)**: **2** merged proofs (`1,473` lines)
  - **BSD (`Conjectures.Bsd.*`)**: **102** merged proofs (`19,536` lines)
  - **Twin Primes (`Conjectures.TwinPrimes.*`)**: **1** merged proof (`392` lines)
  - **Center Manuscripts (`Conjectures.CenterManuscripts.*`)**: **16** merged proofs (`1,434` lines)
  - **Open Problems from Research Papers (`Conjectures.PaperProblems.*`)**: **7** merged proofs (`126` lines)
  - **Perfect one-factorization of K₆₄ (`Conjectures.PerfectFactorsSixtyFour.*`)**: **1** merged proof (`129` lines)
  - **3n+1 (Collatz) (`Conjectures.Collatz.*`)**: **1** merged proof (`15` lines)
- **120 additional independently verified proofs** authored and locally verified under Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only, `0` strikes; `11,707` lines).
- **366 standalone Mathlib-only proofs** (`Comm. Deps = 0`) + **137 community-dependent proofs**.

---

## Research Desks & Mathematical Themes Covered

1. **Goldbach Programme — Analytic, Sieve & Algebraic Number Theory (`159` merged + `120` independently verified)**
   - **Fixed-Even Sieve & Analytic Bounds**: Multiple-interval upper sieve (`FixedEvenGoldbachMultipleIntervalUpperSieve`, 2,011 lines), progression absolute Ramanujan tail (`FixedEvenProgressionAbsoluteRamanujanTail`, 1,122 lines), two-root sieve central interval error, inverse-phase separable cost, right-half-plane separated sample uniqueness, and small cubic simplex trace bounds.
   - **Alpoge–Wang, Mellin Contours & RH Explicit Formula**: Weighted Chebyshev $\theta$-discrepancy under RH (`AlpogeLiuChenButheWeightedThetaDiscrepancy`, 941 lines), Laplace major-arc approximation, Mellin interior/exterior bounds, log-derivative anchor budget, and concentrated zero-kernel derivatives.
   - **Sieve Theory, Chen's Theorem & Additive Combinatorics**: Pascadi $5/8$ Chen $1+2$ constant boost (`SynthPascadi5over8Chen1plus2ConstantBoost`, 1,723 lines), Selberg–Hooley pointwise divisor bound (`DivisorApSelbergHooleyPointwise`, 1,927 lines), dyadic $2^k$ energy, Linnik $2^k$ decay, and 28 standalone algebraic number theory / unit-sum proofs.
   - **HPZ Finite Combinatorial & Extremal Batch (17 proofs, 6,325 lines)**: Fiber counts and ratio bounds (`Hpz49sRatio`, `Hpz78sCount`), pin/dual/tariff flow reductions (`Hpz79aPin`, `Hpz79aDual`, `Hpz79aTariff`), price and path reductions (`Hpz79vPrices`), grid and paired-trace bounds (`Hpz80aGrid`, `Hpz80aPaired`), support-gap and leaf-polynomial degree bounds (`Hpz80sGap`, `Hpz80sLeaves`), weighted jump/slack/block packing (`Hpz81aJump`, `Hpz81aSlack`, `Hpz81aBlocks`), and split/cut/history reductions (`Hpz75aSplit`, `Hpz75mHistory`, `Hpz77sCut`, `Hpz77sSplit`).
   - **Zp / Tm / Explorep & BSD-Closure Transport Batch (46 proofs, 11,164 lines)**: `Zp*` moment, leakage and spectrum bounds, `Tm*` guard-trial, bounded-revisit and descending-clock reductions, `Explorep*` pole and zero-height transfer lemmas, `RoughCenteredUnitCovarianceAtOverlappingModuli`, and the `BsdClosure*` place/radcom seed infrastructure.
   - **Finite-dimensional linear algebra and moments**. `Cond2FiniteRankExpansion` gives a determinant expansion. `Cond2ColumnMoment` and `Cond2SubsetVariance` cover column moments and subset variance.
   - **Lattice counterexample**. A construction on the five-element lattice $N_5$ refutes `L-goldbach-bsd-closure-radcom-cones-staircase`. The file resides in `Conjectures.Cuts` and counts toward the original Goldbach desk.
2. **Erdős Problems — Smooth Triples, Sidon Sets & Tuza's Conjecture (`44` merged proofs, `21,216` lines)**
   - **Tuza's Conjecture**: Critical edge subgraph (`TuzaCriticalEdgeSubgraph`, 5,843 lines across 4 modules), block triple lift (1,380 lines), unsupported pair exchange (1,098 lines), and anchored support dichotomy (1,040 lines).
   - **Consecutive Smooth Triples**: Poisson curve witness (`SmoothTriplesPoissonCurveWitness`, 1,319 lines), cofactor Euler product (`SmoothTriplesCofactorEulerProduct`, 1,314 lines), Rankin divisor tail, short lag window, and small row mass.
   - **Infinite Sidon Sets**: Exact full-window extension state, adaptive moduli residue energy, two-block conflict retention, and logarithmic prefix density (`SidonExtensionImpliesLogarithmicPrefixDensity`).
   - **Hgt2 counting lemmas**. Shift moments on finite groups, cross energy, and marked derivatives.
3. **Mutually Orthogonal Latin Squares of Order 10 — MOLS(10) (`30` merged proofs, `11,755` lines)**
   - **S4 / S3 / UU Orbit & Branch Elimination**: Order-4 Latin dichotomy, even-cyclic transversal obstruction, array isotopy invariance, BC reindexing bridge, cyclic & Klein orbit reductions (`UuCyclicOrbitReduction`, `UuKleinOrbitReduction`, `UuBranchEliminator`), $S_3$ extremal orbit reduction, 21-regime classification, $\mathbb{Z}_3$ transversal confinement, far-trace & Gale–Ryser elimination, and explicit far-graph/matching laws.
4. **Lonely Runner Conjecture (`7` merged proofs, `18,573` lines)**
   - Large-prime common shift measure (`LargePrimeCommonShiftMeasure`, 7,967 lines across 6 modules), same-slope enlarged arc measure (`SameSlopeEnlargedArcMeasure`, 3,249 lines), two-support relation components (2,296 lines), exact overlap exceptions (1,572 lines), primitive speed strong gap count, and terminal CRT velocity recovery.
5. **Vizing's Conjecture — Cartesian Product Domination (`7` merged proofs, `6,417` lines)**
   - Simultaneous labels on shared-edge blocks (`SimultaneousLabelsOnSharedEdgeBlocks`, 2,119 lines), pointwise limited bound and trimming (1,338 lines), strict product domination bound (941 lines), rook residual 53 all-partners bound (`RookResidualFiftyThreeAllPartners`, 566 lines), truncated incidence charge inequalities, and eight-row static bounds.
6. **Tutte's 5-Flow Conjecture (`6` merged proofs, `6,479` lines)**
   - Cubic splitting reduction (`CubicSplittingReduction`), 3- and 4-cut reduction (`ThreeAndFourCutReduction`), Jaeger oddness-2 elimination, oddness-4 bad 6-cut, cyclic 7-cut conditional eliminator (`CyclicSevenConditionalEliminator`), and oddness-6 frontier endpoint (`OddnessSixFrontierEndpoint`).
7. **Log-Rank Conjecture — Communication Complexity (`2` merged proofs, `1,473` lines)**
   - Sudakov–Tomon / Lovett–Meka protocol reduction (`SzProtocol`) and $\mu$-simulation (`MuSimulate`).
8. **BSD — Birch–Swinnerton-Dyer Closure Infrastructure (`102` merged proofs, `19,536` lines)**
   - Restriction-family closure exports: `ClosureCohIsrf`, `ClosureCohRhoRf`, `ClosureP15RestrictionTheory`, and the `ClosureC08CoreTrMulV2` / `ClosureC08CoreTrSupV2` / `ClosureC08CoreTrTrV2` / `ClosureC08OrbitLeIffV2` transport lemmas supporting the analytic BSD closure programme.
   - The `ClosureP15Rf*` family transports multiplication, defect, bounds, and periods. Other modules cover stages C13 and C15 and elliptic curve towers.
9. **Twin Primes — Polynomial Quotient Unit Counting and Haar Index (`1` merged proof, `392` lines)**
   - `Fqgl2Gamma0HaarIndex`: CRT decomposition and local-factor counting for the $\Gamma_0$ Haar index in polynomial quotient rings.
10. **Center Manuscripts (`16` merged proofs, `1,434` lines)**
   - Enlarging the support of units in number fields, a conditional construction of projective candidates for cubics, uniqueness of residue maps, local denominator precision, coset witnesses, and factorial periods.
11. **Open Problems from Research Papers (`7` merged proofs, `126` lines)**
   - Explicit witnesses for a Giuga-type identity at 19 prescribed values, and finite-group lemmas on the class equation, conjugacy class sizes and centralizer indices.
12. **Perfect one-factorization of K₆₄ (`1` merged proof, `129` lines)**
   - The K₂₈ case constructs 27 perfect matchings that partition the edges and verifies that the union of any two distinct matchings is connected.
13. **3n+1 (Collatz) (`1` merged proof, `15` lines)**
   - For odd n, 3n + 1 is divisible by 4 exactly when n is 1 modulo 4. When n is 3 modulo 4, (3n + 1)/2 is odd.

---

## Multi-Agent Proof Engineering Architecture

Our workflow pairs an **Antigravity Coordinator Hub** (running on a 5-minute patrol schedule across **22 live desks**) with a parallel **Codex CLI worker pool** (`gpt-6.2-sol`). Independently verified proofs pass strict local Lean 4.36.0 checks (`-DwarningAsError=true`, standard axioms only, `< 90 KB`) with **0 verification strikes**. See [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) for the full technical write-up, and our two companion arXiv preprints by **Yihao Yang**:
- **Paper 1 (`cs.LO` / `cs.AI` / `math.NT`)**: *Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **Paper 2 (`math.NT` / `cs.LO`)**: *Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4* (all 28 standalone Mathlib-only proofs) — [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## Proof Catalogue (503 Proofs, 142,244 Lines)

The complete machine-readable catalogue of all 503 verified proofs (including gap IDs, line counts, helper modules, community imports, and upstream commit SHAs) is maintained in [`manifest.json`](manifest.json).

### A. Merged Upstream onto `origin/main` by `qubyyang` (383 Proofs, 130,537 Lines)

| # | Desk | Lean Module | Lines | Comm. Deps | Upstream Commit |
|---:|---|---|---:|---:|---|
| 1 | Lonely Runner | [`LargePrimeCommonShiftMeasure`](lean/Conjectures/LonelyRunner/LargePrimeCommonShiftMeasure.lean) | 7,967 | 2 | `2ca3217f3` |
| 2 | Erdős | [`TuzaCriticalEdgeSubgraph`](lean/Conjectures/Erdos/TuzaCriticalEdgeSubgraph.lean) | 5,843 | 0 | `b22983ec4` |
| 3 | Lonely Runner | [`SameSlopeEnlargedArcMeasure`](lean/Conjectures/LonelyRunner/SameSlopeEnlargedArcMeasure.lean) | 3,249 | 0 | `320cd2324` |
| 4 | BSD | [`ShaV3OpsTheory`](lean/Conjectures/Bsd/ShaV3OpsTheory.lean) | 2,375 | 1 | `7b0bb12b2` |
| 5 | Lonely Runner | [`TwoSupportRelationComponents`](lean/Conjectures/LonelyRunner/TwoSupportRelationComponents.lean) | 2,296 | 0 | `b3ecfb09e` |
| 6 | Vizing | [`SimultaneousLabelsOnSharedEdgeBlocks`](lean/Conjectures/Vizing/SimultaneousLabelsOnSharedEdgeBlocks.lean) | 2,119 | 0 | `77c0975af` |
| 7 | Goldbach | [`FixedEvenGoldbachMultipleIntervalUpperSieve`](lean/Conjectures/Goldbach/FixedEvenGoldbachMultipleIntervalUpperSieve.lean) | 2,011 | 0 | `dda406fbf` |
| 8 | 5-Flow | [`OddnessSixFrontierEndpoint`](lean/Conjectures/FiveFlow/OddnessSixFrontierEndpoint.lean) | 1,950 | 2 | `a3406d825` |
| 9 | BSD | [`ClosureErHwContinuedScoresTheory`](lean/Conjectures/Bsd/ClosureErHwContinuedScoresTheory.lean) | 1,795 | 1 | `96759b45c` |
| 10 | Goldbach | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` |
| 11 | 5-Flow | [`ThreeAndFourCutReduction`](lean/Conjectures/FiveFlow/ThreeAndFourCutReduction.lean) | 1,699 | 0 | `5be5dfaa5` |
| 12 | Lonely Runner | [`ExactOverlapExceptionsAndEqualityWitnesses`](lean/Conjectures/LonelyRunner/ExactOverlapExceptionsAndEqualityWitnesses.lean) | 1,572 | 0 | `1204759ad` |
| 13 | MOLS(10) | [`S3ExtremalBranchEliminator`](lean/Conjectures/MolsTen/S3ExtremalBranchEliminator.lean) | 1,445 | 0 | `e7a027b89` |
| 14 | MOLS(10) | [`UuKleinOrbitReduction`](lean/Conjectures/MolsTen/UuKleinOrbitReduction.lean) | 1,425 | 0 | `089c7be87` |
| 15 | Erdős | [`TuzaBlockTripleLift`](lean/Conjectures/Erdos/TuzaBlockTripleLift.lean) | 1,380 | 0 | `1ddca63d4` |
| 16 | Vizing | [`PointwiseLimitedBoundAndTrimming`](lean/Conjectures/Vizing/PointwiseLimitedBoundAndTrimming.lean) | 1,338 | 0 | `4b5a35792` |
| 17 | Erdős | [`SmoothTriplesPoissonCurveWitness`](lean/Conjectures/Erdos/SmoothTriplesPoissonCurveWitness.lean) | 1,319 | 0 | `8b7d91444` |
| 18 | Erdős | [`SmoothTriplesCofactorEulerProduct`](lean/Conjectures/Erdos/SmoothTriplesCofactorEulerProduct.lean) | 1,314 | 0 | `a4e4aea07` |
| 19 | Lonely Runner | [`PrimitiveSpeedStrongGapCount`](lean/Conjectures/LonelyRunner/PrimitiveSpeedStrongGapCount.lean) | 1,262 | 0 | `5d55b5619` |
| 20 | Lonely Runner | [`TerminalCrtVelocityRecovery`](lean/Conjectures/LonelyRunner/TerminalCrtVelocityRecovery.lean) | 1,248 | 0 | `0b6647f5e` |
| 21 | 5-Flow | [`CyclicSevenConditionalEliminator`](lean/Conjectures/FiveFlow/CyclicSevenConditionalEliminator.lean) | 1,153 | 1 | `b8812c3f1` |
| 22 | Goldbach | [`FixedEvenProgressionAbsoluteRamanujanTail`](lean/Conjectures/Goldbach/FixedEvenProgressionAbsoluteRamanujanTail.lean) | 1,122 | 0 | `0b2391f48` |
| 23 | Erdős | [`TuzaUnsupportedPairExchange`](lean/Conjectures/Erdos/TuzaUnsupportedPairExchange.lean) | 1,098 | 0 | `54abf0775` |
| 24 | MOLS(10) | [`UuCyclicOrbitReduction`](lean/Conjectures/MolsTen/UuCyclicOrbitReduction.lean) | 1,096 | 0 | `8089231b8` |
| 25 | Erdős | [`TuzaAnchoredSupportDichotomy`](lean/Conjectures/Erdos/TuzaAnchoredSupportDichotomy.lean) | 1,040 | 0 | `7bdba7d47` |
| 26 | Goldbach | [`AlpogeRouteRatiosSqrtMellinIntegratedInterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinIntegratedInterior.lean) | 1,035 | 6 | `30f876133` |
| 27 | Goldbach | [`AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox.lean) | 1,008 | 3 | `32549dda4` |
| 28 | Goldbach | [`AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget.lean) | 1,003 | 2 | `8e8ced90c` |
| 29 | Lonely Runner | [`EqualResidueSafeMeasure`](lean/Conjectures/LonelyRunner/EqualResidueSafeMeasure.lean) | 979 | 0 | `d0102b826` |
| 30 | Goldbach | [`FixedEvenTwoRootSieveCentralIntervalError`](lean/Conjectures/Goldbach/FixedEvenTwoRootSieveCentralIntervalError.lean) | 953 | 0 | `bc6ae7350` |
| 31 | MOLS(10) | [`S3TwentyoneRegimeClassification`](lean/Conjectures/MolsTen/S3TwentyoneRegimeClassification.lean) | 942 | 0 | `6f001c3d3` |
| 32 | Goldbach | [`AlpogeLiuChenButheWeightedThetaDiscrepancy`](lean/Conjectures/Goldbach/AlpogeLiuChenButheWeightedThetaDiscrepancy.lean) | 941 | 2 | `732b463d0` |
| 33 | Vizing | [`StrictProductDominationBound`](lean/Conjectures/Vizing/StrictProductDominationBound.lean) | 941 | 11 | `9336c11eb` |
| 34 | Erdős | [`TuzaUnexposedCliquePeeling`](lean/Conjectures/Erdos/TuzaUnexposedCliquePeeling.lean) | 932 | 0 | `00f39c450` |
| 35 | Goldbach | [`TmSingleGuardTrial`](lean/Conjectures/Goldbach/TmSingleGuardTrial.lean) | 928 | 0 | `40ea9c99e` |
| 36 | Goldbach | [`TmBoundedRevisitStateRatio`](lean/Conjectures/Goldbach/TmBoundedRevisitStateRatio.lean) | 918 | 0 | `acc876bc2` |
| 37 | Goldbach | [`RoughCenteredUnitCovarianceAtOverlappingModuli`](lean/Conjectures/Goldbach/RoughCenteredUnitCovarianceAtOverlappingModuli.lean) | 905 | 0 | `bb72ad6be` |
| 38 | Goldbach | [`TmBoundedRevisitShortFailure`](lean/Conjectures/Goldbach/TmBoundedRevisitShortFailure.lean) | 904 | 0 | `d79f9b9f1` |
| 39 | MOLS(10) | [`S3TriplePairVerticalEliminator`](lean/Conjectures/MolsTen/S3TriplePairVerticalEliminator.lean) | 894 | 0 | `58e9199b0` |
| 40 | Goldbach | [`AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean) | 890 | 5 | `2b7c1cddb` |
| 41 | 5-Flow | [`JaegerOddnessTwoElimination`](lean/Conjectures/FiveFlow/JaegerOddnessTwoElimination.lean) | 878 | 0 | `01fc8d1c5` |
| 42 | MOLS(10) | [`S3TriplePairFourOrbitReduction`](lean/Conjectures/MolsTen/S3TriplePairFourOrbitReduction.lean) | 869 | 0 | `61a04f03b` |
| 43 | BSD | [`ClosureBook2TransportTheory`](lean/Conjectures/Bsd/ClosureBook2TransportTheory.lean) | 852 | 1 | `23e8bfcd5` |
| 44 | Goldbach | [`TmDescendingPhaseSweep`](lean/Conjectures/Goldbach/TmDescendingPhaseSweep.lean) | 851 | 0 | `388aaa362` |
| 45 | Log-Rank | [`SzProtocol`](lean/Conjectures/LogRank/SzProtocol.lean) | 822 | 1 | `2b175b8bd` |
| 46 | Goldbach | [`FixedEvenRightHalfPlaneSeparatedSampleUniqueness`](lean/Conjectures/Goldbach/FixedEvenRightHalfPlaneSeparatedSampleUniqueness.lean) | 799 | 0 | `e2f297b70` |
| 47 | Goldbach | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` |
| 48 | Goldbach | [`FixedEvenAllSmallCubicSimplexTraceBound`](lean/Conjectures/Goldbach/FixedEvenAllSmallCubicSimplexTraceBound.lean) | 765 | 0 | `40f82dc6c` |
| 49 | BSD | [`ClosureC04RfTransport`](lean/Conjectures/Bsd/ClosureC04RfTransport.lean) | 760 | 1 | `d33890a58` |
| 50 | BSD | [`TransHwSsSpectralEnergy`](lean/Conjectures/Bsd/TransHwSsSpectralEnergy.lean) | 732 | 1 | `d4df5e57f` |
| 51 | Erdős | [`TuzaOppositeEdgeResilience`](lean/Conjectures/Erdos/TuzaOppositeEdgeResilience.lean) | 723 | 0 | `c5f69bfc7` |
| 52 | Goldbach | [`TmDescendingCoprimeClock`](lean/Conjectures/Goldbach/TmDescendingCoprimeClock.lean) | 715 | 0 | `8a7fbde71` |
| 53 | Erdős | [`SmoothTriplesRankinDivisorTail`](lean/Conjectures/Erdos/SmoothTriplesRankinDivisorTail.lean) | 687 | 0 | `95804ef54` |
| 54 | MOLS(10) | [`S3Z3TransversalConfinement`](lean/Conjectures/MolsTen/S3Z3TransversalConfinement.lean) | 685 | 0 | `5a7a3d57e` |
| 55 | Goldbach | [`FixedEvenInversePhaseSeparableCost`](lean/Conjectures/Goldbach/FixedEvenInversePhaseSeparableCost.lean) | 669 | 0 | `84b3073ae` |
| 56 | Log-Rank | [`MuSimulate`](lean/Conjectures/LogRank/MuSimulate.lean) | 651 | 0 | `09b664214` |
| 57 | Goldbach | [`Hpz80sLeaves`](lean/Conjectures/Goldbach/Hpz80sLeaves.lean) | 647 | 0 | `99d1c5a7e` |
| 58 | Goldbach | [`Hpz79vPrices`](lean/Conjectures/Goldbach/Hpz79vPrices.lean) | 642 | 0 | `fdf36b475` |
| 59 | Goldbach | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` |
| 60 | BSD | [`WavecWordgridGroupValid`](lean/Conjectures/Bsd/WavecWordgridGroupValid.lean) | 610 | 1 | `7ed5dac4b` |
| 61 | Goldbach | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` |
| 62 | Erdős | [`TuzaMinimalPathDeletion`](lean/Conjectures/Erdos/TuzaMinimalPathDeletion.lean) | 578 | 0 | `1993b21e8` |
| 63 | Goldbach | [`FixedEvenRatiosModelHalfResidue`](lean/Conjectures/Goldbach/FixedEvenRatiosModelHalfResidue.lean) | 577 | 0 | `69b0990dc` |
| 64 | Goldbach | [`Hpz79aTariff`](lean/Conjectures/Goldbach/Hpz79aTariff.lean) | 570 | 0 | `dee14fd1c` |
| 65 | Vizing | [`RookResidualFiftyThreeAllPartners`](lean/Conjectures/Vizing/RookResidualFiftyThreeAllPartners.lean) | 566 | 0 | `9d2fce9b7` |
| 66 | Vizing | [`TruncatedIncidenceChargeInequalities`](lean/Conjectures/Vizing/TruncatedIncidenceChargeInequalities.lean) | 561 | 0 | `e2228e990` |
| 67 | MOLS(10) | [`S4UuUnmarkedMatchingLaw`](lean/Conjectures/MolsTen/S4UuUnmarkedMatchingLaw.lean) | 555 | 0 | `dfb9f0220` |
| 68 | MOLS(10) | [`S3TriplePairStabilizerNormalization`](lean/Conjectures/MolsTen/S3TriplePairStabilizerNormalization.lean) | 546 | 0 | `ef1c92c99` |
| 69 | Goldbach | [`Hpz79aDual`](lean/Conjectures/Goldbach/Hpz79aDual.lean) | 544 | 0 | `7bbf703df` |
| 70 | Goldbach | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` |
| 71 | 5-Flow | [`OddnessFourBadSixCut`](lean/Conjectures/FiveFlow/OddnessFourBadSixCut.lean) | 536 | 0 | `5d9c70bcd` |
| 72 | Goldbach | [`Hpz80sGap`](lean/Conjectures/Goldbach/Hpz80sGap.lean) | 534 | 0 | `2a46aa0aa` |
| 73 | Erdős | [`TuzaOneSharedLinkRingReduction`](lean/Conjectures/Erdos/TuzaOneSharedLinkRingReduction.lean) | 508 | 0 | `61a2feb9f` |
| 74 | BSD | [`ClosureVmarkRayMarklex`](lean/Conjectures/Bsd/ClosureVmarkRayMarklex.lean) | 500 | 1 | `7ee050a2c` |
| 75 | MOLS(10) | [`S3ExtremalOrbitReduction`](lean/Conjectures/MolsTen/S3ExtremalOrbitReduction.lean) | 486 | 0 | `11786bb2f` |
| 76 | BSD (refutation) | [`Refute766da88780a8981fdf056be9`](lean/Conjectures/Cuts/Refute766da88780a8981fdf056be9.lean) | 486 | 1 | `f53870b5e` |
| 77 | Goldbach | [`Hpz81aJump`](lean/Conjectures/Goldbach/Hpz81aJump.lean) | 482 | 0 | `ec917bc85` |
| 78 | Goldbach | [`Hpz77sCut`](lean/Conjectures/Goldbach/Hpz77sCut.lean) | 482 | 0 | `53bbc401b` |
| 79 | Goldbach | [`BsdClosurePlaceApiDifflog`](lean/Conjectures/Goldbach/BsdClosurePlaceApiDifflog.lean) | 469 | 1 | `a1574549a` |
| 80 | BSD | [`ClosureHwTWidthScoreVol`](lean/Conjectures/Bsd/ClosureHwTWidthScoreVol.lean) | 462 | 1 | `f6aed688a` |
| 81 | Vizing | [`EightRowsForSharedEdgeStaticBounds`](lean/Conjectures/Vizing/EightRowsForSharedEdgeStaticBounds.lean) | 461 | 0 | `e8ed3086d` |
| 82 | BSD | [`ClosureP15RfCrossV2`](lean/Conjectures/Bsd/ClosureP15RfCrossV2.lean) | 460 | 1 | `3b09eb2a0` |
| 83 | Goldbach | [`FixedEvenCausalEnergyUniform`](lean/Conjectures/Goldbach/FixedEvenCausalEnergyUniform.lean) | 454 | 0 | `369b6e9c0` |
| 84 | Center Manuscripts | [`FieldDoubleCosetTest`](lean/Conjectures/CenterManuscripts/FieldDoubleCosetTest.lean) | 434 | 1 | `14733ae0d` |
| 85 | Vizing | [`RelativeCostsForACliqueAndTwins`](lean/Conjectures/Vizing/RelativeCostsForACliqueAndTwins.lean) | 431 | 0 | `aa5aab75b` |
| 86 | MOLS(10) | [`S3TriplePairForcedFarAndArms`](lean/Conjectures/MolsTen/S3TriplePairForcedFarAndArms.lean) | 420 | 0 | `7e44e65d3` |
| 87 | Erdős | [`SidonExtensionImpliesLogarithmicPrefixDensity`](lean/Conjectures/Erdos/SidonExtensionImpliesLogarithmicPrefixDensity.lean) | 418 | 0 | `e5f44d059` |
| 88 | Goldbach | [`TmTwoOrbitsSparseArithmeticWitness`](lean/Conjectures/Goldbach/TmTwoOrbitsSparseArithmeticWitness.lean) | 407 | 0 | `7f5abae5e` |
| 89 | BSD | [`ShaV3CohomToRational`](lean/Conjectures/Bsd/ShaV3CohomToRational.lean) | 402 | 1 | `d471782e8` |
| 90 | BSD | [`ClosureP15RfSharpV2`](lean/Conjectures/Bsd/ClosureP15RfSharpV2.lean) | 401 | 1 | `751939ed1` |
| 91 | BSD | [`WavefC09WeaverLink`](lean/Conjectures/Bsd/WavefC09WeaverLink.lean) | 399 | 1 | `46edb90ab` |
| 92 | Twin Primes | [`Fqgl2Gamma0HaarIndex`](lean/Conjectures/TwinPrimes/Fqgl2Gamma0HaarIndex.lean) | 392 | 0 | `3154cafcc` |
| 93 | Goldbach | [`PortCharTwoShiftedSquarefullDegreeTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSquarefullDegreeTail.lean) | 385 | 0 | `e75fe4395` |
| 94 | MOLS(10) | [`S3FarTraceAndGaleRyser`](lean/Conjectures/MolsTen/S3FarTraceAndGaleRyser.lean) | 383 | 0 | `9cf02de13` |
| 95 | Goldbach | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` |
| 96 | BSD | [`ClosureShaDelayHnTheory`](lean/Conjectures/Bsd/ClosureShaDelayHnTheory.lean) | 363 | 1 | `df295963d` |
| 97 | Goldbach | [`TmGuardedGapReturn`](lean/Conjectures/Goldbach/TmGuardedGapReturn.lean) | 362 | 0 | `f0e4abecc` |
| 98 | MOLS(10) | [`S4SxExplicitFarGraph`](lean/Conjectures/MolsTen/S4SxExplicitFarGraph.lean) | 344 | 0 | `f818ef974` |
| 99 | BSD | [`ClosurePenSteps`](lean/Conjectures/Bsd/ClosurePenSteps.lean) | 342 | 1 | `95cff0860` |
| 100 | Erdős | [`SidonAdaptiveModuliResidueEnergy`](lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) | 340 | 0 | `8575b5100` |
| 101 | Goldbach | [`Hpz79aPin`](lean/Conjectures/Goldbach/Hpz79aPin.lean) | 340 | 0 | `92bb84b40` |
| 102 | Goldbach | [`BsdClosurePlaceDiscrLb`](lean/Conjectures/Goldbach/BsdClosurePlaceDiscrLb.lean) | 329 | 1 | `1fb47098a` |
| 103 | BSD | [`WavecRouteWeaveUnivIso`](lean/Conjectures/Bsd/WavecRouteWeaveUnivIso.lean) | 329 | 1 | `b6876f393` |
| 104 | BSD | [`ClosureP15RfPeriodV2`](lean/Conjectures/Bsd/ClosureP15RfPeriodV2.lean) | 324 | 1 | `800229ba3` |
| 105 | Goldbach | [`FixedEvenPoissonBoundaryModulus`](lean/Conjectures/Goldbach/FixedEvenPoissonBoundaryModulus.lean) | 323 | 0 | `2a64011cc` |
| 106 | Goldbach | [`Hpz81aBlocks`](lean/Conjectures/Goldbach/Hpz81aBlocks.lean) | 322 | 0 | `735b2c881` |
| 107 | Goldbach | [`ExplorepEZeroHeightTransport`](lean/Conjectures/Goldbach/ExplorepEZeroHeightTransport.lean) | 321 | 0 | `d4a7ed8c8` |
| 108 | Goldbach | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` |
| 109 | BSD | [`ClosureShaCrossTheory`](lean/Conjectures/Bsd/ClosureShaCrossTheory.lean) | 313 | 1 | `efd8e07dc` |
| 110 | Goldbach | [`Hpz77sSplit`](lean/Conjectures/Goldbach/Hpz77sSplit.lean) | 312 | 0 | `8dbd1fb32` |
| 111 | Goldbach | [`BsdClosurePlaceExistsUniformInt`](lean/Conjectures/Goldbach/BsdClosurePlaceExistsUniformInt.lean) | 311 | 1 | `d3168274d` |
| 112 | Center Manuscripts | [`FieldSingularPointDecision`](lean/Conjectures/CenterManuscripts/FieldSingularPointDecision.lean) | 311 | 1 | `a0bd8b9d1` |
| 113 | Goldbach | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` |
| 114 | BSD | [`ClosureP15RfBaseV2`](lean/Conjectures/Bsd/ClosureP15RfBaseV2.lean) | 308 | 1 | `09043f607` |
| 115 | Erdős | [`TuzaLinkMatchingStrictStep`](lean/Conjectures/Erdos/TuzaLinkMatchingStrictStep.lean) | 307 | 0 | `b4a72ba28` |
| 116 | Goldbach | [`BsdClosurePlaceLePadRadius`](lean/Conjectures/Goldbach/BsdClosurePlaceLePadRadius.lean) | 303 | 1 | `366f9d092` |
| 117 | MOLS(10) | [`S4UuForcedFarStructure`](lean/Conjectures/MolsTen/S4UuForcedFarStructure.lean) | 302 | 0 | `4c0bd57d1` |
| 118 | Goldbach | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` |
| 119 | BSD | [`LowerP317EncArrowCoherence`](lean/Conjectures/Bsd/LowerP317EncArrowCoherence.lean) | 298 | 2 | `d6a9d9f2c` |
| 120 | BSD | [`ClosureShaRebuildTheory`](lean/Conjectures/Bsd/ClosureShaRebuildTheory.lean) | 297 | 1 | `0b84b372e` |
| 121 | Goldbach | [`Cond2CubicPlateau`](lean/Conjectures/Goldbach/Cond2CubicPlateau.lean) | 291 | 0 | `1ce7da58c` |
| 122 | Goldbach | [`Hpz81aSlack`](lean/Conjectures/Goldbach/Hpz81aSlack.lean) | 287 | 0 | `06067ab87` |
| 123 | BSD | [`ShaAvImpossibleV2OpsTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV2OpsTheory.lean) | 280 | 1 | `d0d79601c` |
| 124 | Erdős | [`Hgt2ThreeLastSites`](lean/Conjectures/Erdos/Hgt2ThreeLastSites.lean) | 278 | 0 | `d6607ce1a` |
| 125 | Goldbach | [`BsdClosurePlaceUnramIffInertia`](lean/Conjectures/Goldbach/BsdClosurePlaceUnramIffInertia.lean) | 277 | 1 | `57ce7f4e0` |
| 126 | Goldbach | [`AtgRampThinLayer`](lean/Conjectures/Goldbach/AtgRampThinLayer.lean) | 273 | 0 | `f4532885b` |
| 127 | Erdős | [`Hgt2PartQuotaEnergy`](lean/Conjectures/Erdos/Hgt2PartQuotaEnergy.lean) | 265 | 0 | `3e7ac2f4b` |
| 128 | 5-Flow | [`CubicSplittingReduction`](lean/Conjectures/FiveFlow/CubicSplittingReduction.lean) | 263 | 0 | `47e62a295` |
| 129 | BSD (refutation) | [`Refute3ecca1482e14b493cec48cb1`](lean/Conjectures/Cuts/Refute3ecca1482e14b493cec48cb1.lean) | 263 | 4 | `dc1e27e6b` |
| 130 | Goldbach | [`Hpz78sCount`](lean/Conjectures/Goldbach/Hpz78sCount.lean) | 261 | 0 | `9cc013bde` |
| 131 | Goldbach | [`PortBinaryPolyCompatibleTupleLcmCardinality`](lean/Conjectures/Goldbach/PortBinaryPolyCompatibleTupleLcmCardinality.lean) | 260 | 0 | `bd1f14f14` |
| 132 | BSD | [`UpperAbLedgerClutchBudget`](lean/Conjectures/Bsd/UpperAbLedgerClutchBudget.lean) | 259 | 1 | `b6de157e6` |
| 133 | Erdős | [`TuzaAnchoredLinkInduction`](lean/Conjectures/Erdos/TuzaAnchoredLinkInduction.lean) | 257 | 0 | `72a2e4a00` |
| 134 | Goldbach | [`ExplorepFMissingSampleAlias`](lean/Conjectures/Goldbach/ExplorepFMissingSampleAlias.lean) | 255 | 0 | `ce0fed9cd` |
| 135 | Goldbach | [`BsdClosurePlacePadFrobSpec`](lean/Conjectures/Goldbach/BsdClosurePlacePadFrobSpec.lean) | 255 | 1 | `85d56234c` |
| 136 | Goldbach | [`FixedEvenCauchyPowersCancellation`](lean/Conjectures/Goldbach/FixedEvenCauchyPowersCancellation.lean) | 244 | 0 | `3f6e7ae4f` |
| 137 | Goldbach | [`AlpogeOddCenterSeriesIdentity`](lean/Conjectures/Goldbach/AlpogeOddCenterSeriesIdentity.lean) | 240 | 0 | `9451ed7bd` |
| 138 | BSD | [`ClosureHwBudgetsSlackDeliver`](lean/Conjectures/Bsd/ClosureHwBudgetsSlackDeliver.lean) | 239 | 2 | `1ad084136` |
| 139 | Goldbach | [`ZpMomentTail`](lean/Conjectures/Goldbach/ZpMomentTail.lean) | 237 | 0 | `945fc1760` |
| 140 | Goldbach | [`Hpz80aPaired`](lean/Conjectures/Goldbach/Hpz80aPaired.lean) | 236 | 0 | `f4270db2e` |
| 141 | Goldbach | [`ExplorepEZeroHeightBridge`](lean/Conjectures/Goldbach/ExplorepEZeroHeightBridge.lean) | 235 | 0 | `7425683c0` |
| 142 | Erdős | [`Hgt2SingletonSupport`](lean/Conjectures/Erdos/Hgt2SingletonSupport.lean) | 231 | 0 | `16ebb9739` |
| 143 | BSD | [`ClosureShaPrimerTheory`](lean/Conjectures/Bsd/ClosureShaPrimerTheory.lean) | 227 | 1 | `dd9fb5dbf` |
| 144 | BSD | [`ShaV3CrossTheory`](lean/Conjectures/Bsd/ShaV3CrossTheory.lean) | 225 | 1 | `74ff6f53e` |
| 145 | BSD | [`WavecWordgridReindexTransport`](lean/Conjectures/Bsd/WavecWordgridReindexTransport.lean) | 223 | 1 | `e4f26c8b1` |
| 146 | Erdős | [`SmoothTriplesSmallRowMass`](lean/Conjectures/Erdos/SmoothTriplesSmallRowMass.lean) | 222 | 0 | `178ca8056` |
| 147 | Goldbach | [`ZpBandPayment`](lean/Conjectures/Goldbach/ZpBandPayment.lean) | 220 | 0 | `5c3d927a8` |
| 148 | Erdős | [`Hgt2PairedRepresentatives`](lean/Conjectures/Erdos/Hgt2PairedRepresentatives.lean) | 219 | 0 | `a254e3cc5` |
| 149 | Goldbach | [`ExplorepFFirstPoleZero`](lean/Conjectures/Goldbach/ExplorepFFirstPoleZero.lean) | 217 | 0 | `f7903b61f` |
| 150 | Goldbach | [`Hpz80aGrid`](lean/Conjectures/Goldbach/Hpz80aGrid.lean) | 215 | 0 | `62d12b440` |
| 151 | Erdős | [`TuzaTwoStarRelease`](lean/Conjectures/Erdos/TuzaTwoStarRelease.lean) | 210 | 0 | `907dfa4e1` |
| 152 | Erdős | [`TuzaSeparatedSharedLinksRingReduction`](lean/Conjectures/Erdos/TuzaSeparatedSharedLinksRingReduction.lean) | 209 | 0 | `4f2736b8e` |
| 153 | Goldbach | [`PortCharTwoShiftedSmoothSquarefreeRankinTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSmoothSquarefreeRankinTail.lean) | 209 | 0 | `ba7075ce6` |
| 154 | Goldbach | [`ZpSpectrumSurvival`](lean/Conjectures/Goldbach/ZpSpectrumSurvival.lean) | 208 | 0 | `c3cbbedcb` |
| 155 | Goldbach | [`Cond2ExteriorMajor`](lean/Conjectures/Goldbach/Cond2ExteriorMajor.lean) | 203 | 0 | `f80254cfb` |
| 156 | Goldbach | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` |
| 157 | Goldbach | [`BsdClosurePlacePadcongrExt`](lean/Conjectures/Goldbach/BsdClosurePlacePadcongrExt.lean) | 198 | 1 | `bcf6d4f78` |
| 158 | BSD | [`WavecInterchangeUnzipLaws`](lean/Conjectures/Bsd/WavecInterchangeUnzipLaws.lean) | 197 | 1 | `79074c751` |
| 159 | Erdős | [`SidonTwoBlockConflictRetention`](lean/Conjectures/Erdos/SidonTwoBlockConflictRetention.lean) | 192 | 0 | `c7694c141` |
| 160 | Goldbach | [`ZpLeakageMaximum`](lean/Conjectures/Goldbach/ZpLeakageMaximum.lean) | 192 | 0 | `2a2d11c33` |
| 161 | Goldbach | [`LiLiuMixedClosure`](lean/Conjectures/Goldbach/LiLiuMixedClosure.lean) | 191 | 0 | `f692220a5` |
| 162 | BSD | [`ClosureP15RfIsTapeV2`](lean/Conjectures/Bsd/ClosureP15RfIsTapeV2.lean) | 190 | 1 | `cb66e759a` |
| 163 | Goldbach | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` |
| 164 | MOLS(10) | [`S4CyclicTwoBlockerExclusion`](lean/Conjectures/MolsTen/S4CyclicTwoBlockerExclusion.lean) | 186 | 0 | `824ed810d` |
| 165 | MOLS(10) | [`S4SingletonDeficitBound`](lean/Conjectures/MolsTen/S4SingletonDeficitBound.lean) | 185 | 0 | `b39a85c40` |
| 166 | Goldbach | [`Cond2CollisionSecond`](lean/Conjectures/Goldbach/Cond2CollisionSecond.lean) | 185 | 0 | `13d3776c4` |
| 167 | Goldbach | [`ZpMomentInversion`](lean/Conjectures/Goldbach/ZpMomentInversion.lean) | 183 | 0 | `51d03b687` |
| 168 | BSD | [`ClosureHwGGaussianUpgrade`](lean/Conjectures/Bsd/ClosureHwGGaussianUpgrade.lean) | 183 | 1 | `d0e4b5a65` |
| 169 | BSD | [`UpperSsBalletPerfV4`](lean/Conjectures/Bsd/UpperSsBalletPerfV4.lean) | 183 | 1 | `ab0bb6301` |
| 170 | Goldbach | [`Red2RoughMobiusLeastFactorStrict`](lean/Conjectures/Goldbach/Red2RoughMobiusLeastFactorStrict.lean) | 179 | 0 | `6ccaccbf7` |
| 171 | Erdős | [`Hgt2CrossUnionPolynomial`](lean/Conjectures/Erdos/Hgt2CrossUnionPolynomial.lean) | 178 | 0 | `75235f4fd` |
| 172 | Goldbach | [`AtgRampStability`](lean/Conjectures/Goldbach/AtgRampStability.lean) | 178 | 0 | `c37033b08` |
| 173 | BSD (refutation) | [`Refute5d824f05e83f12b28fab79ff`](lean/Conjectures/Cuts/Refute5d824f05e83f12b28fab79ff.lean) | 176 | 1 | `0fe62ed8c` |
| 174 | Goldbach | [`Hpz75mHistory`](lean/Conjectures/Goldbach/Hpz75mHistory.lean) | 171 | 0 | `d138eaa60` |
| 175 | BSD | [`ClosureC15Stage`](lean/Conjectures/Bsd/ClosureC15Stage.lean) | 166 | 1 | `7aba13c8e` |
| 176 | Erdős | [`Hgt2PartPriceOrder`](lean/Conjectures/Erdos/Hgt2PartPriceOrder.lean) | 166 | 0 | `a4ce20de3` |
| 177 | Erdős | [`Hgt2HalfVertexMix`](lean/Conjectures/Erdos/Hgt2HalfVertexMix.lean) | 164 | 0 | `6034b5424` |
| 178 | Goldbach | [`BsdClosureRadcomVarSpansLipAt`](lean/Conjectures/Goldbach/BsdClosureRadcomVarSpansLipAt.lean) | 162 | 0 | `255ed8b48` |
| 179 | Goldbach | [`Hpz49sRatio`](lean/Conjectures/Goldbach/Hpz49sRatio.lean) | 158 | 0 | `a4da996e3` |
| 180 | Goldbach | [`ExplorepFSquarePoleResidue`](lean/Conjectures/Goldbach/ExplorepFSquarePoleResidue.lean) | 157 | 0 | `5ad661736` |
| 181 | Erdős | [`Hgt2TwoClassPacking`](lean/Conjectures/Erdos/Hgt2TwoClassPacking.lean) | 156 | 0 | `6ccfe8254` |
| 182 | Erdős | [`Hgt2PartialClassMatching`](lean/Conjectures/Erdos/Hgt2PartialClassMatching.lean) | 153 | 0 | `4f95279a0` |
| 183 | Erdős | [`SmoothTriplesShortLagWindow`](lean/Conjectures/Erdos/SmoothTriplesShortLagWindow.lean) | 150 | 0 | `ca154c3eb` |
| 184 | Goldbach | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` |
| 185 | Erdős | [`Hgt2FixedTableAvoidance`](lean/Conjectures/Erdos/Hgt2FixedTableAvoidance.lean) | 147 | 0 | `949b3eb60` |
| 186 | Erdős | [`Hgt2WalshSliceMass`](lean/Conjectures/Erdos/Hgt2WalshSliceMass.lean) | 147 | 0 | `306ca267b` |
| 187 | BSD | [`ClosureShaArchTheory`](lean/Conjectures/Bsd/ClosureShaArchTheory.lean) | 146 | 1 | `3d2e881b1` |
| 188 | Goldbach | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` |
| 189 | Goldbach | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` |
| 190 | Goldbach | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` |
| 191 | Goldbach | [`Cond2BinomialWindow`](lean/Conjectures/Goldbach/Cond2BinomialWindow.lean) | 137 | 0 | `f6052a73c` |
| 192 | Goldbach | [`Cond2NewtonLayers`](lean/Conjectures/Goldbach/Cond2NewtonLayers.lean) | 137 | 0 | `fb83dbdfe` |
| 193 | BSD | [`ClosureErDownFinishHwTests`](lean/Conjectures/Bsd/ClosureErDownFinishHwTests.lean) | 136 | 1 | `fabea3aaa` |
| 194 | BSD | [`ClosureHwEnSysIntegral`](lean/Conjectures/Bsd/ClosureHwEnSysIntegral.lean) | 136 | 1 | `978846604` |
| 195 | BSD | [`ClosureShaAssemblyImpossible`](lean/Conjectures/Bsd/ClosureShaAssemblyImpossible.lean) | 135 | 1 | `5ae328483` |
| 196 | Erdős | [`Hgt2ThirdCluster`](lean/Conjectures/Erdos/Hgt2ThirdCluster.lean) | 134 | 0 | `a622e30af` |
| 197 | BSD (refutation) | [`Refute12f19224c73147ad541fba2b`](lean/Conjectures/Cuts/Refute12f19224c73147ad541fba2b.lean) | 132 | 1 | `f7d4c98ca` |
| 198 | Erdős | [`Hgt2SwitchCorrelation`](lean/Conjectures/Erdos/Hgt2SwitchCorrelation.lean) | 131 | 0 | `086e218e7` |
| 199 | Erdős | [`Hgt2SharedCoordinates`](lean/Conjectures/Erdos/Hgt2SharedCoordinates.lean) | 130 | 0 | `a9c0938f9` |
| 200 | Goldbach | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` |
| 201 | Perfect one-factorization of K₆₄ | [`K28PerfectOneFactorization`](lean/Conjectures/PerfectFactorsSixtyFour/K28PerfectOneFactorization.lean) | 129 | 0 | `d28313333` |
| 202 | Erdős | [`E1191QuadraticResiduePacking`](lean/Conjectures/Erdos/E1191QuadraticResiduePacking.lean) | 128 | 0 | `6caf5a38d` |
| 203 | Goldbach | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` |
| 204 | BSD | [`ClosureHwClutchAllocationScores`](lean/Conjectures/Bsd/ClosureHwClutchAllocationScores.lean) | 127 | 2 | `c1b6801de` |
| 205 | Erdős | [`SidonExactExtensionStateForAFullWindow`](lean/Conjectures/Erdos/SidonExactExtensionStateForAFullWindow.lean) | 123 | 0 | `0f73f0e86` |
| 206 | Goldbach (refutation) | [`Refuteea5b8db6a9abddd7f52a862a`](lean/Conjectures/Cuts/Refuteea5b8db6a9abddd7f52a862a.lean) | 123 | 0 | `8a723a94c` |
| 207 | Erdős | [`Hgt2TripleLaw`](lean/Conjectures/Erdos/Hgt2TripleLaw.lean) | 123 | 0 | `0e5c94ed1` |
| 208 | Goldbach | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` |
| 209 | Goldbach | [`Hpz75aSplit`](lean/Conjectures/Goldbach/Hpz75aSplit.lean) | 122 | 0 | `8555db995` |
| 210 | BSD | [`ClosureErCouponsAndChoreo`](lean/Conjectures/Bsd/ClosureErCouponsAndChoreo.lean) | 122 | 1 | `223ae3cec` |
| 211 | MOLS(10) | [`S4ArrayIsotopyInvariance`](lean/Conjectures/MolsTen/S4ArrayIsotopyInvariance.lean) | 121 | 0 | `a45c8c6be` |
| 212 | Erdős | [`Hgt2CrossEnergy`](lean/Conjectures/Erdos/Hgt2CrossEnergy.lean) | 121 | 0 | `061d92e91` |
| 213 | BSD | [`WavefC09EnergyTransfer`](lean/Conjectures/Bsd/WavefC09EnergyTransfer.lean) | 121 | 1 | `6ef729feb` |
| 214 | BSD | [`ClosureErVfProducerRun`](lean/Conjectures/Bsd/ClosureErVfProducerRun.lean) | 117 | 1 | `430497f67` |
| 215 | BSD | [`BridgeUpperRankUpperRational`](lean/Conjectures/Bsd/BridgeUpperRankUpperRational.lean) | 117 | 6 | `3d2372385` |
| 216 | Goldbach | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` |
| 217 | MOLS(10) | [`S4BcReindexingBridge`](lean/Conjectures/MolsTen/S4BcReindexingBridge.lean) | 116 | 0 | `399b7e44e` |
| 218 | Center Manuscripts | [`CuspSquareCoefficients`](lean/Conjectures/CenterManuscripts/CuspSquareCoefficients.lean) | 116 | 0 | `d02ddb810` |
| 219 | MOLS(10) | [`S4Order4LatinDichotomy`](lean/Conjectures/MolsTen/S4Order4LatinDichotomy.lean) | 115 | 0 | `bca427a00` |
| 220 | MOLS(10) | [`UuBranchEliminator`](lean/Conjectures/MolsTen/UuBranchEliminator.lean) | 112 | 3 | `65e15fd86` |
| 221 | Goldbach | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` |
| 222 | MOLS(10) | [`S4CyclicVxExclusion`](lean/Conjectures/MolsTen/S4CyclicVxExclusion.lean) | 107 | 0 | `227e382aa` |
| 223 | MOLS(10) | [`S4UnmarkedLevelTwoFar`](lean/Conjectures/MolsTen/S4UnmarkedLevelTwoFar.lean) | 107 | 0 | `4e7604514` |
| 224 | BSD | [`ClosureBook2PageTransportTheory`](lean/Conjectures/Bsd/ClosureBook2PageTransportTheory.lean) | 107 | 1 | `2441023bd` |
| 225 | Erdős | [`Hgt2ParallelLabels`](lean/Conjectures/Erdos/Hgt2ParallelLabels.lean) | 103 | 0 | `57ad94911` |
| 226 | Goldbach | [`Cond2SubsetVariance`](lean/Conjectures/Goldbach/Cond2SubsetVariance.lean) | 103 | 0 | `df71226fe` |
| 227 | BSD | [`LowerP277C06StageGlue`](lean/Conjectures/Bsd/LowerP277C06StageGlue.lean) | 99 | 3 | `3ccbca8d1` |
| 228 | Goldbach | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` |
| 229 | Goldbach | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` |
| 230 | Erdős | [`E66IntervalExceptionBudget`](lean/Conjectures/Erdos/E66IntervalExceptionBudget.lean) | 97 | 0 | `c2b71de37` |
| 231 | MOLS(10) | [`S4IndexedFarTraceLaw`](lean/Conjectures/MolsTen/S4IndexedFarTraceLaw.lean) | 97 | 0 | `ee4efb967` |
| 232 | Goldbach | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` |
| 233 | Goldbach | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` |
| 234 | Goldbach | [`Cond2MarkedTail`](lean/Conjectures/Goldbach/Cond2MarkedTail.lean) | 95 | 0 | `db2bc01ba` |
| 235 | Goldbach | [`PortWangSquarefreeOccupationFactorialCount`](lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) | 94 | 0 | `4b7de3ff8` |
| 236 | Erdős | [`Hgt2LayerKraft`](lean/Conjectures/Erdos/Hgt2LayerKraft.lean) | 94 | 0 | `08646babc` |
| 237 | BSD | [`ClosureVmarkCopairApi`](lean/Conjectures/Bsd/ClosureVmarkCopairApi.lean) | 94 | 1 | `100c43021` |
| 238 | Goldbach | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` |
| 239 | BSD | [`ClosureRcSqSweepEuler`](lean/Conjectures/Bsd/ClosureRcSqSweepEuler.lean) | 90 | 1 | `fbbc16f62` |
| 240 | Erdős | [`Hgt2MarkedDerivative`](lean/Conjectures/Erdos/Hgt2MarkedDerivative.lean) | 88 | 0 | `f842fa5a8` |
| 241 | BSD | [`ClosureErBalletPerformanceOfRun`](lean/Conjectures/Bsd/ClosureErBalletPerformanceOfRun.lean) | 88 | 1 | `be13c3972` |
| 242 | Goldbach | [`PortRestoreSmallPrimeChains`](lean/Conjectures/Goldbach/PortRestoreSmallPrimeChains.lean) | 86 | 0 | `00253619b` |
| 243 | BSD | [`ClosureShaActivationTheory`](lean/Conjectures/Bsd/ClosureShaActivationTheory.lean) | 85 | 1 | `f5fe3f60d` |
| 244 | Goldbach | [`AtgBoundedVaughanTransfer`](lean/Conjectures/Goldbach/AtgBoundedVaughanTransfer.lean) | 85 | 1 | `3d8790e98` |
| 245 | Goldbach | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` |
| 246 | Goldbach | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` |
| 247 | BSD | [`ClosureMegaEndpointSlope`](lean/Conjectures/Bsd/ClosureMegaEndpointSlope.lean) | 84 | 1 | `593742a1f` |
| 248 | BSD | [`ClosureHwGaussianStripRewardClipcov`](lean/Conjectures/Bsd/ClosureHwGaussianStripRewardClipcov.lean) | 84 | 2 | `47a1c91c7` |
| 249 | Goldbach | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` |
| 250 | Goldbach | [`Cond2RowPaths`](lean/Conjectures/Goldbach/Cond2RowPaths.lean) | 81 | 0 | `18d393985` |
| 251 | BSD | [`ClosureC13Stage`](lean/Conjectures/Bsd/ClosureC13Stage.lean) | 78 | 1 | `1efb20be8` |
| 252 | Center Manuscripts | [`SexticNormObstruction`](lean/Conjectures/CenterManuscripts/SexticNormObstruction.lean) | 78 | 0 | `7a3ce8769` |
| 253 | Goldbach | [`AtgGramCorrection`](lean/Conjectures/Goldbach/AtgGramCorrection.lean) | 78 | 0 | `3b3c89a50` |
| 254 | BSD | [`WaveeP347OrientationAlign`](lean/Conjectures/Bsd/WaveeP347OrientationAlign.lean) | 78 | 4 | `03ab7ccda` |
| 255 | Center Manuscripts | [`IntegralChartPoleWitness`](lean/Conjectures/CenterManuscripts/IntegralChartPoleWitness.lean) | 77 | 0 | `a6c294c99` |
| 256 | Goldbach | [`AtgSpikeDirection`](lean/Conjectures/Goldbach/AtgSpikeDirection.lean) | 77 | 0 | `b19e629d8` |
| 257 | Goldbach | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` |
| 258 | Center Manuscripts | [`PrimeProductFactors`](lean/Conjectures/CenterManuscripts/PrimeProductFactors.lean) | 76 | 0 | `da20242e2` |
| 259 | BSD (refutation) | [`Refute07b41162db335725683e28cb`](lean/Conjectures/Cuts/Refute07b41162db335725683e28cb.lean) | 75 | 1 | `7cffbc64a` |
| 260 | Goldbach | [`AtgRoughPrimePowers`](lean/Conjectures/Goldbach/AtgRoughPrimePowers.lean) | 75 | 0 | `5d2b8e4c7` |
| 261 | Goldbach | [`ExplorepEZeroHeightCosine`](lean/Conjectures/Goldbach/ExplorepEZeroHeightCosine.lean) | 72 | 0 | `0fafbad80` |
| 262 | BSD | [`ClosureErParticlePin`](lean/Conjectures/Bsd/ClosureErParticlePin.lean) | 71 | 1 | `4cb5d7d3d` |
| 263 | Goldbach | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` |
| 264 | Erdős | [`E66PeriodicMeshBoundaryIncrement`](lean/Conjectures/Erdos/E66PeriodicMeshBoundaryIncrement.lean) | 70 | 0 | `a432d96a1` |
| 265 | BSD | [`LowerP277C07CrossingTheory`](lean/Conjectures/Bsd/LowerP277C07CrossingTheory.lean) | 69 | 3 | `6afd64a15` |
| 266 | MOLS(10) | [`LatinRectangleLastRow`](lean/Conjectures/MolsTen/LatinRectangleLastRow.lean) | 69 | 0 | `4169dec47` |
| 267 | Goldbach | [`BsdClosureRadcomSeedC08`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC08.lean) | 68 | 0 | `7b33c9c13` |
| 268 | Goldbach | [`Cond2WeightedVolume`](lean/Conjectures/Goldbach/Cond2WeightedVolume.lean) | 66 | 0 | `3572e5b62` |
| 269 | BSD | [`ClosureHwWinRearEnergyConvex`](lean/Conjectures/Bsd/ClosureHwWinRearEnergyConvex.lean) | 65 | 1 | `2f77f5d12` |
| 270 | BSD | [`ClosureC08CoreTrTrV2`](lean/Conjectures/Bsd/ClosureC08CoreTrTrV2.lean) | 64 | 2 | `9b75f7d2b` |
| 271 | BSD | [`ShaAvMxP281GlueMxTheory`](lean/Conjectures/Bsd/ShaAvMxP281GlueMxTheory.lean) | 64 | 4 | `71f6a21b4` |
| 272 | BSD | [`ClosureC08CoreTrMulV2`](lean/Conjectures/Bsd/ClosureC08CoreTrMulV2.lean) | 63 | 2 | `1dd4f4e9f` |
| 273 | BSD | [`ClosureC08CoreTrSupV2`](lean/Conjectures/Bsd/ClosureC08CoreTrSupV2.lean) | 63 | 2 | `5ae83454a` |
| 274 | Goldbach | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` |
| 275 | Goldbach | [`LiLiuMixedLocalSpectrum`](lean/Conjectures/Goldbach/LiLiuMixedLocalSpectrum.lean) | 62 | 0 | `4f79cd811` |
| 276 | BSD | [`WavebC15StageAssembly`](lean/Conjectures/Bsd/WavebC15StageAssembly.lean) | 60 | 1 | `169410115` |
| 277 | BSD | [`MapIsoAddatorTotal`](lean/Conjectures/Bsd/MapIsoAddatorTotal.lean) | 59 | 1 | `10a8470ad` |
| 278 | BSD | [`LowerP277C07RawThm`](lean/Conjectures/Bsd/LowerP277C07RawThm.lean) | 59 | 1 | `66c728738` |
| 279 | Goldbach | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` |
| 280 | BSD | [`BridgeUpperErRadialDeficit`](lean/Conjectures/Bsd/BridgeUpperErRadialDeficit.lean) | 57 | 4 | `328e7bd6f` |
| 281 | Goldbach | [`ZpFactorGap`](lean/Conjectures/Goldbach/ZpFactorGap.lean) | 56 | 0 | `37ae35273` |
| 282 | Goldbach | [`ExplorepGReciprocalHeight`](lean/Conjectures/Goldbach/ExplorepGReciprocalHeight.lean) | 56 | 0 | `1539b2b09` |
| 283 | Goldbach | [`Cond2FiniteRankExpansion`](lean/Conjectures/Goldbach/Cond2FiniteRankExpansion.lean) | 56 | 0 | `3e1904370` |
| 284 | Goldbach | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` |
| 285 | BSD | [`ShaV3ArchTheory`](lean/Conjectures/Bsd/ShaV3ArchTheory.lean) | 55 | 1 | `bee88568a` |
| 286 | Goldbach | [`Cond2TiedPrefixes`](lean/Conjectures/Goldbach/Cond2TiedPrefixes.lean) | 54 | 0 | `4f79ddc65` |
| 287 | Goldbach | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` |
| 288 | Goldbach | [`Cond2ColumnMoment`](lean/Conjectures/Goldbach/Cond2ColumnMoment.lean) | 53 | 0 | `a64526be9` |
| 289 | Center Manuscripts | [`QuarticNormObstruction`](lean/Conjectures/CenterManuscripts/QuarticNormObstruction.lean) | 53 | 0 | `62fe23247` |
| 290 | Goldbach | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` |
| 291 | BSD | [`LowerP277C07RebaseTheory`](lean/Conjectures/Bsd/LowerP277C07RebaseTheory.lean) | 51 | 3 | `5dbc968b6` |
| 292 | Goldbach | [`AtgKernelSections`](lean/Conjectures/Goldbach/AtgKernelSections.lean) | 50 | 0 | `a8721b923` |
| 293 | BSD | [`ClosureVmarkAxesClosed`](lean/Conjectures/Bsd/ClosureVmarkAxesClosed.lean) | 50 | 1 | `3f09b291d` |
| 294 | Goldbach | [`ExplorepGFactorExit`](lean/Conjectures/Goldbach/ExplorepGFactorExit.lean) | 49 | 0 | `c9618d41d` |
| 295 | BSD | [`ShaAvStarComparisonZeroRight`](lean/Conjectures/Bsd/ShaAvStarComparisonZeroRight.lean) | 49 | 2 | `41d0c8115` |
| 296 | Goldbach | [`BsdClosureRadcomEnergyFclosed`](lean/Conjectures/Goldbach/BsdClosureRadcomEnergyFclosed.lean) | 48 | 0 | `b0a667087` |
| 297 | Center Manuscripts | [`CubicProjectiveCandidates`](lean/Conjectures/CenterManuscripts/CubicProjectiveCandidates.lean) | 48 | 0 | `c6f12790b` |
| 298 | BSD | [`ClosureC08OrbitLeIffV2`](lean/Conjectures/Bsd/ClosureC08OrbitLeIffV2.lean) | 47 | 2 | `2c39a766c` |
| 299 | Goldbach | [`Cond2ExteriorKernel`](lean/Conjectures/Goldbach/Cond2ExteriorKernel.lean) | 47 | 0 | `12c876c83` |
| 300 | Center Manuscripts | [`HighResidueMapUnique`](lean/Conjectures/CenterManuscripts/HighResidueMapUnique.lean) | 47 | 0 | `5a473a0ff` |
| 301 | BSD | [`ClosureVmarkShorteningDetect`](lean/Conjectures/Bsd/ClosureVmarkShorteningDetect.lean) | 47 | 1 | `89993fb7c` |
| 302 | Goldbach | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` |
| 303 | BSD | [`ClosureEctowerRenwidthStandardRenOn`](lean/Conjectures/Bsd/ClosureEctowerRenwidthStandardRenOn.lean) | 46 | 1 | `601ec6357` |
| 304 | Center Manuscripts | [`SurfaceDegreeDescent`](lean/Conjectures/CenterManuscripts/SurfaceDegreeDescent.lean) | 45 | 1 | `2304375e4` |
| 305 | BSD | [`PatchUpperV2DownFinishAndUpperChain`](lean/Conjectures/Bsd/PatchUpperV2DownFinishAndUpperChain.lean) | 44 | 8 | `c81a7b5b2` |
| 306 | Erdős | [`Hgt2ShiftMoment`](lean/Conjectures/Erdos/Hgt2ShiftMoment.lean) | 43 | 0 | `9805c58c9` |
| 307 | BSD | [`UpperSsPasBoardPackV2`](lean/Conjectures/Bsd/UpperSsPasBoardPackV2.lean) | 42 | 1 | `aa4b04d87` |
| 308 | Goldbach | [`BsdClosureRadcomSeedC02Book`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC02Book.lean) | 41 | 0 | `b02209cdf` |
| 309 | Goldbach | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` |
| 310 | BSD | [`ClosureHwFlatsPressDiag`](lean/Conjectures/Bsd/ClosureHwFlatsPressDiag.lean) | 39 | 1 | `af4bf7d29` |
| 311 | MOLS(10) | [`S4EvenCyclicNoTransversal`](lean/Conjectures/MolsTen/S4EvenCyclicNoTransversal.lean) | 36 | 0 | `2689b8ddf` |
| 312 | BSD | [`MegaC10Spine`](lean/Conjectures/Bsd/MegaC10Spine.lean) | 36 | 1 | `38fc8857a` |
| 313 | BSD (refutation) | [`Refute9de72aa48bbb7e14c3cce89d`](lean/Conjectures/Cuts/Refute9de72aa48bbb7e14c3cce89d.lean) | 36 | 1 | `ffaf4181f` |
| 314 | Center Manuscripts | [`ChenWeylNormalization`](lean/Conjectures/CenterManuscripts/ChenWeylNormalization.lean) | 36 | 0 | `152fcb28a` |
| 315 | Goldbach | [`BsdClosureRadcomSeedC07`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC07.lean) | 35 | 0 | `a702298c0` |
| 316 | BSD | [`ClosureP15RfIsCrossV2`](lean/Conjectures/Bsd/ClosureP15RfIsCrossV2.lean) | 35 | 1 | `dd6b70dfb` |
| 317 | Open Problems from Research Papers | [`MarkelDistinctClassSizeGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassSizeGeThree.lean) | 35 | 0 | `d1537be95` |
| 318 | Goldbach | [`ExplorepGCycleApex`](lean/Conjectures/Goldbach/ExplorepGCycleApex.lean) | 34 | 0 | `7569cb164` |
| 319 | Center Manuscripts | [`LocalFactorialPeriod`](lean/Conjectures/CenterManuscripts/LocalFactorialPeriod.lean) | 34 | 0 | `f646790bd` |
| 320 | BSD | [`LowerP277C07StageGlue`](lean/Conjectures/Bsd/LowerP277C07StageGlue.lean) | 34 | 3 | `2d9975ec6` |
| 321 | Goldbach | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` |
| 322 | BSD | [`ShaAvImpossibleV1ShowTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV1ShowTheory.lean) | 33 | 1 | `b90ec3d60` |
| 323 | MOLS(10) | [`MolsUpperBound`](lean/Conjectures/MolsTen/MolsUpperBound.lean) | 33 | 0 | `eeb64a2a3` |
| 324 | BSD | [`ClosureC04ProvidepacerSlowGrowth`](lean/Conjectures/Bsd/ClosureC04ProvidepacerSlowGrowth.lean) | 32 | 1 | `a33e00c0c` |
| 325 | Goldbach | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` |
| 326 | Goldbach | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` |
| 327 | BSD | [`ClosureP15RfIsCrossTotal`](lean/Conjectures/Bsd/ClosureP15RfIsCrossTotal.lean) | 29 | 1 | `5fb233c5c` |
| 328 | Goldbach | [`BsdClosureRadcomTwoCores`](lean/Conjectures/Goldbach/BsdClosureRadcomTwoCores.lean) | 28 | 0 | `1fa7f5117` |
| 329 | Goldbach | [`BsdClosureSeedProductionPnt`](lean/Conjectures/Goldbach/BsdClosureSeedProductionPnt.lean) | 28 | 0 | `9f60dcb94` |
| 330 | BSD | [`ClosureHwBudgetsDivert`](lean/Conjectures/Bsd/ClosureHwBudgetsDivert.lean) | 27 | 1 | `3fe2d473c` |
| 331 | Open Problems from Research Papers | [`GiugaPrescribedEightFactorValues`](lean/Conjectures/PaperProblems/GiugaPrescribedEightFactorValues.lean) | 27 | 0 | `e54aa426e` |
| 332 | MOLS(10) | [`TransversalPartitionMate`](lean/Conjectures/MolsTen/TransversalPartitionMate.lean) | 27 | 0 | `4ee8018fd` |
| 333 | Goldbach | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` |
| 334 | Goldbach | [`BsdClosureRadcomExpMulLe`](lean/Conjectures/Goldbach/BsdClosureRadcomExpMulLe.lean) | 26 | 0 | `d38aa252e` |
| 335 | BSD | [`BridgeLowerEcMrpC11C13ToShort`](lean/Conjectures/Bsd/BridgeLowerEcMrpC11C13ToShort.lean) | 26 | 1 | `0c7d8e60b` |
| 336 | Center Manuscripts | [`ChenDyadicRestriction`](lean/Conjectures/CenterManuscripts/ChenDyadicRestriction.lean) | 26 | 0 | `cd92e2c02` |
| 337 | Open Problems from Research Papers | [`MarkelDistinctInvertingPowers`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingPowers.lean) | 25 | 0 | `7d0483b56` |
| 338 | MOLS(10) | [`NoOrthogonalPairOrderTwo`](lean/Conjectures/MolsTen/NoOrthogonalPairOrderTwo.lean) | 22 | 0 | `32c50c23f` |
| 339 | BSD | [`ClosureMegaMixReturnsThm`](lean/Conjectures/Bsd/ClosureMegaMixReturnsThm.lean) | 21 | 1 | `99b27e41c` |
| 340 | Center Manuscripts | [`LocalDenominatorPrecision`](lean/Conjectures/CenterManuscripts/LocalDenominatorPrecision.lean) | 20 | 0 | `d4e76e0a2` |
| 341 | Center Manuscripts | [`LocalCosetWitnessBound`](lean/Conjectures/CenterManuscripts/LocalCosetWitnessBound.lean) | 20 | 0 | `5849d2800` |
| 342 | BSD (refutation) | [`Refute692898810d69e8d2783c6428`](lean/Conjectures/Cuts/Refute692898810d69e8d2783c6428.lean) | 20 | 1 | `951372864` |
| 343 | Open Problems from Research Papers | [`GiugaPrescribedSmallValues`](lean/Conjectures/PaperProblems/GiugaPrescribedSmallValues.lean) | 20 | 0 | `1c63eb631` |
| 344 | BSD | [`ClosureMegaMixTransferApi`](lean/Conjectures/Bsd/ClosureMegaMixTransferApi.lean) | 19 | 1 | `7249e97bd` |
| 345 | BSD | [`ClosureMegaMixComparisonThm`](lean/Conjectures/Bsd/ClosureMegaMixComparisonThm.lean) | 19 | 1 | `33a9af781` |
| 346 | BSD | [`ClosureMegaMixConstruction`](lean/Conjectures/Bsd/ClosureMegaMixConstruction.lean) | 19 | 1 | `4eecddd2e` |
| 347 | Goldbach | [`BsdClosureRadcomSeedC03bCoh`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03bCoh.lean) | 18 | 0 | `fae2e91b1` |
| 348 | Goldbach | [`BsdClosureRadcomSeedC03aCat`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03aCat.lean) | 17 | 0 | `380662fdb` |
| 349 | Goldbach | [`BsdClosureRadcomSeedEcTowerA`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerA.lean) | 17 | 0 | `6c0a2fc26` |
| 350 | BSD | [`ClosureEctowerStandardDoubledOfZeroDiagonal`](lean/Conjectures/Bsd/ClosureEctowerStandardDoubledOfZeroDiagonal.lean) | 17 | 1 | `008b82a2f` |
| 351 | BSD | [`ShaV3DescentAndReduceToSeed`](lean/Conjectures/Bsd/ShaV3DescentAndReduceToSeed.lean) | 17 | 1 | `f89e5b992` |
| 352 | MOLS(10) | [`AbelianOrthomorphismMate`](lean/Conjectures/MolsTen/AbelianOrthomorphismMate.lean) | 17 | 0 | `03e08cbd5` |
| 353 | Goldbach | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` |
| 354 | BSD | [`WavecChartColumnsWeave`](lean/Conjectures/Bsd/WavecChartColumnsWeave.lean) | 15 | 1 | `0f56b058c` |
| 355 | BSD (refutation) | [`Refute1cbb3d9ab52e56b8eb16aa9d`](lean/Conjectures/Cuts/Refute1cbb3d9ab52e56b8eb16aa9d.lean) | 15 | 1 | `0788aba2a` |
| 356 | 3n+1 (Collatz) | [`SyracuseValuationResidues`](lean/Conjectures/Collatz/SyracuseValuationResidues.lean) | 15 | 0 | `3fd8550d5` |
| 357 | Goldbach | [`BsdClosureRadcomSeedEcTowerB`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerB.lean) | 14 | 0 | `eb390be5e` |
| 358 | Center Manuscripts | [`UnitEnlargeSupport`](lean/Conjectures/CenterManuscripts/UnitEnlargeSupport.lean) | 13 | 0 | `3f97cddf3` |
| 359 | Goldbach | [`LiouvilleDoubleSquareFactorInvariant`](lean/Conjectures/Goldbach/LiouvilleDoubleSquareFactorInvariant.lean) | 13 | 0 | `cbab10eb5` |
| 360 | MOLS(10) | [`NormalizedSecondRowDerangement`](lean/Conjectures/MolsTen/NormalizedSecondRowDerangement.lean) | 13 | 0 | `7a4a4c921` |
| 361 | Goldbach | [`BsdClosureRadcomDerivRightShift`](lean/Conjectures/Goldbach/BsdClosureRadcomDerivRightShift.lean) | 12 | 0 | `32afe6cbf` |
| 362 | Goldbach | [`BsdClosureEcSlopeOfNe`](lean/Conjectures/Goldbach/BsdClosureEcSlopeOfNe.lean) | 12 | 0 | `bffe10dbf` |
| 363 | Goldbach | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` |
| 364 | Goldbach | [`LiouvilleCubeEqualsSelf`](lean/Conjectures/Goldbach/LiouvilleCubeEqualsSelf.lean) | 11 | 0 | `34865f1a6` |
| 365 | Goldbach | [`LiouvilleSquareCofactorInvariant`](lean/Conjectures/Goldbach/LiouvilleSquareCofactorInvariant.lean) | 10 | 0 | `08e201aed` |
| 366 | Goldbach | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` |
| 367 | Goldbach | [`LiouvilleFourthPowerUnitSign`](lean/Conjectures/Goldbach/LiouvilleFourthPowerUnitSign.lean) | 9 | 0 | `4b3e3236a` |
| 368 | Goldbach | [`LiouvilleSquaredSquareSign`](lean/Conjectures/Goldbach/LiouvilleSquaredSquareSign.lean) | 9 | 0 | `f6e7d9a04` |
| 369 | Goldbach | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` |
| 370 | Goldbach | [`BsdClosureRadcomAleLe`](lean/Conjectures/Goldbach/BsdClosureRadcomAleLe.lean) | 8 | 0 | `5356311a3` |
| 371 | BSD | [`ClosureP15RfBound`](lean/Conjectures/Bsd/ClosureP15RfBound.lean) | 8 | 1 | `9c8e31ca8` |
| 372 | BSD | [`LowerP277C08SplitSpineGlue`](lean/Conjectures/Bsd/LowerP277C08SplitSpineGlue.lean) | 8 | 3 | `e57c99f3e` |
| 373 | Open Problems from Research Papers | [`MarkelClassSizeBounds`](lean/Conjectures/PaperProblems/MarkelClassSizeBounds.lean) | 8 | 0 | `47433b123` |
| 374 | Goldbach | [`BsdClosureRadcomAleOfEps`](lean/Conjectures/Goldbach/BsdClosureRadcomAleOfEps.lean) | 6 | 0 | `c03b3016e` |
| 375 | BSD | [`ClosureCohRhoRf`](lean/Conjectures/Bsd/ClosureCohRhoRf.lean) | 6 | 1 | `edf7868ee` |
| 376 | BSD | [`ClosureCohIsrf`](lean/Conjectures/Bsd/ClosureCohIsrf.lean) | 6 | 1 | `6a584102f` |
| 377 | BSD | [`ClosureP15RestrictionTheory`](lean/Conjectures/Bsd/ClosureP15RestrictionTheory.lean) | 6 | 1 | `a69f1174a` |
| 378 | BSD | [`ClosureP15RfDefect`](lean/Conjectures/Bsd/ClosureP15RfDefect.lean) | 6 | 1 | `a0c56977f` |
| 379 | BSD | [`ClosureP15RfMult`](lean/Conjectures/Bsd/ClosureP15RfMult.lean) | 6 | 1 | `0082dc34b` |
| 380 | BSD | [`ClosureP15RfRho`](lean/Conjectures/Bsd/ClosureP15RfRho.lean) | 6 | 1 | `18bf2badc` |
| 381 | Goldbach | [`SquaresModEightValues`](lean/Conjectures/Goldbach/SquaresModEightValues.lean) | 6 | 0 | `7529db734` |
| 382 | Open Problems from Research Papers | [`MarkelClassEquation`](lean/Conjectures/PaperProblems/MarkelClassEquation.lean) | 6 | 0 | `61093e77d` |
| 383 | Open Problems from Research Papers | [`MarkelClassSizeCentralizerIndex`](lean/Conjectures/PaperProblems/MarkelClassSizeCentralizerIndex.lean) | 5 | 0 | `24f6010f3` |

### B. Independently Verified Proofs — Top 25 by Size (120 Total, 11,707 Lines)

All 120 proofs pass Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only). See [`manifest.json`](manifest.json) for the full list of all 120 modules.

| # | Lean Module | Lines | Comm. Deps |
|---:|---|---:|---:|
| 1 | [`DivisorApSelbergHooleyPointwise`](lean/Conjectures/Goldbach/DivisorApSelbergHooleyPointwise.lean) | 1,927 | 5 |
| 2 | [`ShortIntervalMajorArcTruncatedConvolution`](lean/Conjectures/Goldbach/ShortIntervalMajorArcTruncatedConvolution.lean) | 994 | 3 |
| 3 | [`SynthLichtmanPascadiParametricGoldbachUpperBound`](lean/Conjectures/Goldbach/SynthLichtmanPascadiParametricGoldbachUpperBound.lean) | 812 | 2 |
| 4 | [`LittlewoodZetaIntegratedMultiplicity`](lean/Conjectures/Goldbach/LittlewoodZetaIntegratedMultiplicity.lean) | 523 | 2 |
| 5 | [`ExploreDyadic2kZeroPairInterferencePositivityReduction`](lean/Conjectures/Goldbach/ExploreDyadic2kZeroPairInterferencePositivityReduction.lean) | 438 | 0 |
| 6 | [`RoughFourthBand204`](lean/Conjectures/Goldbach/RoughFourthBand204.lean) | 333 | 1 |
| 7 | [`SynthQuasiRh3over4FullBinaryExceptionalSqrt`](lean/Conjectures/Goldbach/SynthQuasiRh3over4FullBinaryExceptionalSqrt.lean) | 330 | 0 |
| 8 | [`ExploreVaughanType1Type2ExponentialSumSplit`](lean/Conjectures/Goldbach/ExploreVaughanType1Type2ExponentialSumSplit.lean) | 256 | 0 |
| 9 | [`ExploreParametricMajorArcL4ExceptionalBound`](lean/Conjectures/Goldbach/ExploreParametricMajorArcL4ExceptionalBound.lean) | 179 | 0 |
| 10 | [`AnfCesaroChebyshevToGoldbachBridge`](lean/Conjectures/Goldbach/AnfCesaroChebyshevToGoldbachBridge.lean) | 174 | 0 |
| 11 | [`AntZneg5TwoThreeIrreducibleNotPrime`](lean/Conjectures/Goldbach/AntZneg5TwoThreeIrreducibleNotPrime.lean) | 166 | 0 |
| 12 | [`SynthShortIntervalPerelliPintzMinorArcExceptionalReduction`](lean/Conjectures/Goldbach/SynthShortIntervalPerelliPintzMinorArcExceptionalReduction.lean) | 163 | 0 |
| 13 | [`ExploreTau3ExactTripleFactorizationCount`](lean/Conjectures/Goldbach/ExploreTau3ExactTripleFactorizationCount.lean) | 152 | 0 |
| 14 | [`SynthHalaszPretentiousDistanceTriangleInequality`](lean/Conjectures/Goldbach/SynthHalaszPretentiousDistanceTriangleInequality.lean) | 141 | 0 |
| 15 | [`AnfCesaroBhowmikRuzsaInverseTheorem`](lean/Conjectures/Goldbach/AnfCesaroBhowmikRuzsaInverseTheorem.lean) | 139 | 2 |
| 16 | [`AntZneg5EveryPrimeElementOddNorm`](lean/Conjectures/Goldbach/AntZneg5EveryPrimeElementOddNorm.lean) | 130 | 0 |
| 17 | [`AntOkTwoOrThreeUnitsAtMostOneNormTwo`](lean/Conjectures/Goldbach/AntOkTwoOrThreeUnitsAtMostOneNormTwo.lean) | 127 | 0 |
| 18 | [`AntCycloCohenQuotientCompleteNonTwoPower`](lean/Conjectures/Goldbach/AntCycloCohenQuotientCompleteNonTwoPower.lean) | 123 | 0 |
| 19 | [`ExploreRichertWeightedSumToPrLowerBound`](lean/Conjectures/Goldbach/ExploreRichertWeightedSumToPrLowerBound.lean) | 121 | 0 |
| 20 | [`ExploreSieveUpperLowerGapToBilinearDeficit`](lean/Conjectures/Goldbach/ExploreSieveUpperLowerGapToBilinearDeficit.lean) | 121 | 0 |
| 21 | [`ExploreB49RestrictedSumsetDiagonalSplitIdentity`](lean/Conjectures/Goldbach/ExploreB49RestrictedSumsetDiagonalSplitIdentity.lean) | 118 | 0 |
| 22 | [`SynthB47RuzsaDistanceSymmetryAndTriangle`](lean/Conjectures/Goldbach/SynthB47RuzsaDistanceSymmetryAndTriangle.lean) | 112 | 0 |
| 23 | [`ExploreKloostermanSumModulusChineseFactorization`](lean/Conjectures/Goldbach/ExploreKloostermanSumModulusChineseFactorization.lean) | 110 | 0 |
| 24 | [`ExploreBilinearType2CauchySchwarzWeylTransfer`](lean/Conjectures/Goldbach/ExploreBilinearType2CauchySchwarzWeylTransfer.lean) | 109 | 0 |
| 25 | [`SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor`](lean/Conjectures/Goldbach/SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor.lean) | 101 | 0 |

---

## Reproducing Verification

All files target **Lean 4.36.0** and the pinned Mathlib version of the upstream collaborative formalization repository (`https://www.goldbach.tech/`).

Run these commands from the upstream checkout’s `lean/` directory. Some merged files trigger Lean lint or deprecation warnings. Add `-DwarningAsError=true` to reproduce the stricter checks for independently verified proofs.

- **Standalone Mathlib-only proofs (`Comm. Deps = 0`, 366 proofs)**:
  ```bash
  lake env lean path/to/AI4Math/lean/Conjectures/<Desk>/<Module>.lean
  ```
- **Community-dependent proofs (`Comm. Deps > 0`, 137 proofs)**:
  Copy the module into `lean/Conjectures/<Desk>/` of an upstream checkout at or after the corresponding commit SHA in [`manifest.json`](manifest.json) and run:
  ```bash
  lake env lean Conjectures/<Desk>/<Module>.lean
  ```

---

## License, Attribution & Citation

- **Author**: Yihao Yang (`albert-yyh@163.com`, GitHub: [`qubyyang`](https://github.com/qubyyang))
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE))
- **Citation**: See [`CITATION.cff`](CITATION.cff) and [`paper/main.pdf`](paper/main.pdf)
