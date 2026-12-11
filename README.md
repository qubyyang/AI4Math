# AI4Math — Formalized Analytic & Algebraic Number Theory in Lean 4

<p align="center">
  <b>English</b> | <a href="README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/Verified%20Proofs-170%20(25,082%20lines)-brightgreen.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/Axioms-Standard%20Only%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** is a curated, machine-checked Lean 4.36.0 library of **170 formally verified theorems and lemmas** (**25,082 lines**, `0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) in **analytic and algebraic number theory**, authored by **Yihao Yang** (`qubyyang`) as part of the collaborative Goldbach conjecture formalization programme using a coordinated human-in-the-loop multi-agent workflow (**Antigravity** + **Codex CLI**).

- **50 proofs merged upstream** under `qubyyang` onto `origin/main` of the Goldbach collaborative formalization repository (`13,375` lines).
- **120 additional independently verified proofs** authored and locally verified under Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only, `0` strikes; `11,707` lines), including 30 additional direct submissions confirmed `proved=True` by upstream CI.
- **152 standalone Mathlib-only proofs** (`Comm. Deps = 0`) + **18 community-dependent proofs**.

---

## Research Themes Covered

The 170 verified modules span six core pillars around the binary/ternary Goldbach problems and their algebraic generalizations:

1. **Alpoge–Wang, Mellin Contours & RH Explicit Formula (`8,327` lines across 13 proofs)**
   - Weighted Chebyshev $\theta$-discrepancy under RH (`AlpogeLiuChenButheWeightedThetaDiscrepancy`, 941 lines), Laplace major-arc approximation, concentrated zero-kernel derivative, fixed zero-window Mellin budget, reflected parity $\beta$-collapse, log-derivative anchor budget, single-conductor main bound, pruned singular-series grid, interior critical constant certificate, low-Farey Poisson / determinant fiber budgets, and integrated interior/exterior Mellin bounds.
2. **Sieve Theory, Chen's Theorem & Divisor Bounds (`5,494` lines across 20 proofs)**
   - Pascadi's $5/8$ triply well-factorable Chen $1+2$ constant boost (`SynthPascadi5over8Chen1plus2ConstantBoost`, 1,723 lines), Selberg–Hooley pointwise bound for $\tau(n)$ in arithmetic progressions (`DivisorApSelbergHooleyPointwise`, 1,927 lines), Lichtman–Pascadi parametric Goldbach upper bound, and fourth-band rough-number semiprime upper bound.
3. **Additive Combinatorics, Dyadic $2^k$, Linnik & Energy Bounds (`5,482` lines across 73 proofs)**
   - Dyadic $2^k$ level-set minor-arc $L^2$ energy, cubic Gowers 8-vertex difference law, Linnik $2^k$ exponential-decay exceptional bound, Erdős–Fuchs variance doubling, Freiman $3k-4$ vs. additive energy dichotomy, Plünnecke–Ruzsa / Ruzsa triangle distance, BKT finite-field sum-product dichotomy, Szemerédi–Trotter & Elekes incidence bounds, and $\tau_3$ triple-factorization bounds.
4. **Circle Method, Zeta Zeros & Analytic Estimates (`3,323` lines across 25 proofs)**
   - Short-interval major-arc truncated Goldbach $L^2$ convolution (`ShortIntervalMajorArcTruncatedConvolution`, 994 lines), Littlewood's integrated Riemann–von Mangoldt remainder with exact analytic multiplicity `analyticOrderNatAt` (`LittlewoodZetaIntegratedMultiplicity`, 523 lines), Ramanujan singular series $L^2$ second moment, Halász–Daboussi minor-arc parity closure, Dirichlet hyperbola identity, Voronoi dispersion, Kusmin–Landau / Erdős–Turán discrepancy, and Deligne / Dusart / Ingham spectral gates.
5. **Algebraic Number Theory & Unit-Sum / Cyclotomic Goldbach (`1,793` lines across 28 standalone proofs)**
   - Cohen global binary, ternary, and two-or-three unit-sum characterizations in rings of integers $\mathcal{O}_K$ (`AntOkCohenGlobalBinaryUnitSumIff`, `AntOkCohenGlobalTernaryUnitSumIff`, `AntOkTwoOrThreeUnitsAtMostOneNormTwo`), prime-power unit-sum criteria, Lemos–Araujo half-integer monic polynomial irreducibles (`AntOkpolyLemosAraujoHalfIntegerMonic`), cyclotomic quotient unit-sum completeness for all non-$2$-power conductors (`AntCycloCohenQuotientCompleteNonTwoPower`), and quadratic ring $\mathbb{Z}[\sqrt{-5}], \mathbb{Z}[\sqrt{-2}]$ parity obstructions.
6. **Additive Number Theory, Cesàro Averages & Sparse Sets (`663` lines across 11 proofs)**
   - RH-scale Cesàro average Goldbach (`AnfCesaroAverageGoldbachRhScaleOpen`, 326 lines), Bhowmik–Ruzsa inverse theorem (`AnfCesaroBhowmikRuzsaInverseTheorem`, 139 lines), Chebyshev-to-Goldbach Cesàro bridge, missing-digit carry & Tolev integer-exponent obstructions, and `minp` double-counting coverage bounds.

---

## Multi-Agent Proof Engineering Architecture

Our workflow pairs a **Coordinator** (running on a 5-minute patrol schedule) with a heterogeneous pool of **5 Antigravity subagents** and **5 Codex CLI workers**, enforcing strict formal verification gates at every stage with **0 verification strikes**. See [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) for the full technical write-up, and our two companion arXiv preprints by **Yihao Yang**:
- **Paper 1 (`cs.LO` / `cs.AI` / `math.NT`)**: *Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **Paper 2 (`math.NT` / `cs.LO`)**: *Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4* (all 28 standalone Mathlib-only proofs) — [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## Proof Catalogue (170 Proofs, 25,082 Lines)

The complete machine-readable catalogue of all 170 verified proofs (including gap IDs, line counts, community imports, and upstream commit SHAs) is maintained in [`manifest.json`](manifest.json).

### A. Merged Upstream onto `origin/main` by `qubyyang` (50 Proofs, 13,375 Lines)

| # | Lean Module | Lines | Comm. Deps | Upstream Commit | Area |
|---:|---|---:|---:|---|---|
| 1 | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` | Algebraic NT / Unit-sum |
| 2 | [`AlpogeRouteRatiosSqrtMellinIntegratedInterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinIntegratedInterior.lean) | 1,035 | 6 | `30f876133` | Alpoge–Wang / Mellin / RH |
| 3 | [`AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox.lean) | 1,008 | 3 | `32549dda4` | Alpoge–Wang / Mellin / RH |
| 4 | [`AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget.lean) | 1,003 | 2 | `8e8ced90c` | Alpoge–Wang / Mellin / RH |
| 5 | [`AlpogeLiuChenButheWeightedThetaDiscrepancy`](lean/Conjectures/Goldbach/AlpogeLiuChenButheWeightedThetaDiscrepancy.lean) | 941 | 2 | `732b463d0` | Alpoge–Wang / Mellin / RH |
| 6 | [`AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean) | 890 | 5 | `2b7c1cddb` | Alpoge–Wang / Mellin / RH |
| 7 | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` | Alpoge–Wang / Mellin / RH |
| 8 | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` | Alpoge–Wang / Mellin / RH |
| 9 | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` | Alpoge–Wang / Mellin / RH |
| 10 | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` | Alpoge–Wang / Mellin / RH |
| 11 | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` | Alpoge–Wang / Mellin / RH |
| 12 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` | Additive combinatorics / Energy |
| 13 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` | Algebraic NT / Unit-sum |
| 14 | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` | Algebraic NT / Unit-sum |
| 15 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` | Algebraic NT / Unit-sum |
| 16 | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` | Circle method / Zeta / Analytic |
| 17 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` | Algebraic NT / Unit-sum |
| 18 | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` | Additive combinatorics / Energy |
| 19 | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` | Additive combinatorics / Energy |
| 20 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` | Additive combinatorics / Energy |
| 21 | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` | Additive combinatorics / Energy |
| 22 | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` | Circle method / Zeta / Analytic |
| 23 | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` | Algebraic NT / Unit-sum |
| 24 | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` | Circle method / Zeta / Analytic |
| 25 | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` | Additive combinatorics / Energy |
| 26 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` | Alpoge–Wang / Mellin / RH |
| 27 | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` | Additive combinatorics / Energy |
| 28 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` | Additive combinatorics / Energy |
| 29 | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` | Additive combinatorics / Energy |
| 30 | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` | Additive combinatorics / Energy |
| 31 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` | Additive combinatorics / Energy |
| 32 | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` | Sieve / Chen / Divisor |
| 33 | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` | Circle method / Zeta / Analytic |
| 34 | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` | Additive combinatorics / Energy |
| 35 | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` | Circle method / Zeta / Analytic |
| 36 | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` | Additive combinatorics / Energy |
| 37 | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` | Circle method / Zeta / Analytic |
| 38 | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` | Circle method / Zeta / Analytic |
| 39 | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` | Sieve / Chen / Divisor |
| 40 | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` | Sieve / Chen / Divisor |
| 41 | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` | Additive combinatorics / Energy |
| 42 | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` | Additive combinatorics / Energy |
| 43 | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` | Sieve / Chen / Divisor |
| 44 | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` | Algebraic NT / Unit-sum |
| 45 | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` | Additive NT / Cesàro & sparse |
| 46 | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` | Additive NT / Cesàro & sparse |
| 47 | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` | Additive combinatorics / Energy |
| 48 | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` | Sieve / Chen / Divisor |
| 49 | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` | Additive combinatorics / Energy |
| 50 | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` | Sieve / Chen / Divisor |

### B. Independently Verified Proofs — Top 25 by Size (120 Total, 11,707 Lines)

All 120 proofs (including 30 additional direct submissions confirmed `proved=True` by upstream CI and 90 locally verified proofs) pass Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only). See [`manifest.json`](manifest.json) for the full list of all 120 modules.

| # | Lean Module | Lines | Comm. Deps | Area |
|---:|---|---:|---:|---|
| 1 | [`DivisorApSelbergHooleyPointwise`](lean/Conjectures/Goldbach/DivisorApSelbergHooleyPointwise.lean) | 1,927 | 5 | Sieve / Chen / Divisor |
| 2 | [`ShortIntervalMajorArcTruncatedConvolution`](lean/Conjectures/Goldbach/ShortIntervalMajorArcTruncatedConvolution.lean) | 994 | 3 | Circle method / Zeta / Analytic |
| 3 | [`SynthLichtmanPascadiParametricGoldbachUpperBound`](lean/Conjectures/Goldbach/SynthLichtmanPascadiParametricGoldbachUpperBound.lean) | 812 | 2 | Sieve / Chen / Divisor |
| 4 | [`LittlewoodZetaIntegratedMultiplicity`](lean/Conjectures/Goldbach/LittlewoodZetaIntegratedMultiplicity.lean) | 523 | 2 | Circle method / Zeta / Analytic |
| 5 | [`ExploreDyadic2kZeroPairInterferencePositivityReduction`](lean/Conjectures/Goldbach/ExploreDyadic2kZeroPairInterferencePositivityReduction.lean) | 438 | 0 | Additive combinatorics / Energy |
| 6 | [`RoughFourthBand204`](lean/Conjectures/Goldbach/RoughFourthBand204.lean) | 333 | 1 | Sieve / Chen / Divisor |
| 7 | [`SynthQuasiRh3over4FullBinaryExceptionalSqrt`](lean/Conjectures/Goldbach/SynthQuasiRh3over4FullBinaryExceptionalSqrt.lean) | 330 | 0 | Additive combinatorics / Energy |
| 8 | [`ExploreVaughanType1Type2ExponentialSumSplit`](lean/Conjectures/Goldbach/ExploreVaughanType1Type2ExponentialSumSplit.lean) | 256 | 0 | Additive combinatorics / Energy |
| 9 | [`ExploreParametricMajorArcL4ExceptionalBound`](lean/Conjectures/Goldbach/ExploreParametricMajorArcL4ExceptionalBound.lean) | 179 | 0 | Circle method / Zeta / Analytic |
| 10 | [`AnfCesaroChebyshevToGoldbachBridge`](lean/Conjectures/Goldbach/AnfCesaroChebyshevToGoldbachBridge.lean) | 174 | 0 | Additive NT / Cesàro & sparse |
| 11 | [`AntZneg5TwoThreeIrreducibleNotPrime`](lean/Conjectures/Goldbach/AntZneg5TwoThreeIrreducibleNotPrime.lean) | 166 | 0 | Algebraic NT / Unit-sum |
| 12 | [`SynthShortIntervalPerelliPintzMinorArcExceptionalReduction`](lean/Conjectures/Goldbach/SynthShortIntervalPerelliPintzMinorArcExceptionalReduction.lean) | 163 | 0 | Circle method / Zeta / Analytic |
| 13 | [`ExploreTau3ExactTripleFactorizationCount`](lean/Conjectures/Goldbach/ExploreTau3ExactTripleFactorizationCount.lean) | 152 | 0 | Additive combinatorics / Energy |
| 14 | [`SynthHalaszPretentiousDistanceTriangleInequality`](lean/Conjectures/Goldbach/SynthHalaszPretentiousDistanceTriangleInequality.lean) | 141 | 0 | Circle method / Zeta / Analytic |
| 15 | [`AnfCesaroBhowmikRuzsaInverseTheorem`](lean/Conjectures/Goldbach/AnfCesaroBhowmikRuzsaInverseTheorem.lean) | 139 | 2 | Additive NT / Cesàro & sparse |
| 16 | [`AntZneg5EveryPrimeElementOddNorm`](lean/Conjectures/Goldbach/AntZneg5EveryPrimeElementOddNorm.lean) | 130 | 0 | Algebraic NT / Unit-sum |
| 17 | [`AntOkTwoOrThreeUnitsAtMostOneNormTwo`](lean/Conjectures/Goldbach/AntOkTwoOrThreeUnitsAtMostOneNormTwo.lean) | 127 | 0 | Algebraic NT / Unit-sum |
| 18 | [`AntCycloCohenQuotientCompleteNonTwoPower`](lean/Conjectures/Goldbach/AntCycloCohenQuotientCompleteNonTwoPower.lean) | 123 | 0 | Algebraic NT / Unit-sum |
| 19 | [`ExploreRichertWeightedSumToPrLowerBound`](lean/Conjectures/Goldbach/ExploreRichertWeightedSumToPrLowerBound.lean) | 121 | 0 | Additive combinatorics / Energy |
| 20 | [`ExploreSieveUpperLowerGapToBilinearDeficit`](lean/Conjectures/Goldbach/ExploreSieveUpperLowerGapToBilinearDeficit.lean) | 121 | 0 | Sieve / Chen / Divisor |
| 21 | [`ExploreB49RestrictedSumsetDiagonalSplitIdentity`](lean/Conjectures/Goldbach/ExploreB49RestrictedSumsetDiagonalSplitIdentity.lean) | 118 | 0 | Additive combinatorics / Energy |
| 22 | [`SynthB47RuzsaDistanceSymmetryAndTriangle`](lean/Conjectures/Goldbach/SynthB47RuzsaDistanceSymmetryAndTriangle.lean) | 112 | 0 | Additive combinatorics / Energy |
| 23 | [`ExploreKloostermanSumModulusChineseFactorization`](lean/Conjectures/Goldbach/ExploreKloostermanSumModulusChineseFactorization.lean) | 110 | 0 | Additive combinatorics / Energy |
| 24 | [`ExploreBilinearType2CauchySchwarzWeylTransfer`](lean/Conjectures/Goldbach/ExploreBilinearType2CauchySchwarzWeylTransfer.lean) | 109 | 0 | Additive combinatorics / Energy |
| 25 | [`SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor`](lean/Conjectures/Goldbach/SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor.lean) | 101 | 0 | Additive combinatorics / Energy |

---

## Reproducing Verification

All files target **Lean 4.36.0** and the pinned Mathlib version of the upstream Goldbach formalization repository (`https://www.goldbach.tech/`).

- **Standalone Mathlib-only proofs (`Comm. Deps = 0`, 152 files)**:
  ```bash
  lake env lean -DwarningAsError=true path/to/AI4Math/lean/Conjectures/Goldbach/<Module>.lean
  ```
- **Community-dependent proofs (`Comm. Deps > 0`, 18 files)**:
  Copy the file into `lean/Conjectures/Goldbach/` of an upstream Goldbach checkout at or after the corresponding commit SHA in [`manifest.json`](manifest.json) and run:
  ```bash
  lake env lean -DwarningAsError=true lean/Conjectures/Goldbach/<Module>.lean
  ```

---

## License, Attribution & Citation

- **Author**: Yihao Yang (`albert-yyh@163.com`, GitHub: [`qubyyang`](https://github.com/qubyyang))
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE))
- **Citation**: See [`CITATION.cff`](CITATION.cff) and [`paper/main.pdf`](paper/main.pdf)
