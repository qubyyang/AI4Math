# AI4Math — Formalized Analytic Number Theory & Combinatorics in Lean 4

<p align="center">
  <b>English</b> | <a href="README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/Verified%20Proofs-1121%20(188,172%20lines)-brightgreen.svg" />
  <img alt="Upstream" src="https://img.shields.io/badge/Upstream%20Merged-1001%20Proofs-informational.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/Axioms-Standard%20Only%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** is a curated, machine-checked Lean 4.36.0 library of **1121 formally verified theorems and lemmas** (**188,172 lines**, `0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) spanning **analytic & algebraic number theory, extremal combinatorics, graph theory, Latin squares, communication complexity, and Diophantine approximation**, authored by **Yihao Yang** (`qubyyang`) using a coordinated human-in-the-loop multi-agent workflow (**Antigravity Hub** + **Codex CLI Worker Pool**).

- **1001 proofs merged upstream** under `qubyyang` onto `origin/main` of the collaborative formalization repository (`176,465` lines, **0 verification strikes**, across **30 research desks**):
  - **Goldbach (`Conjectures.Goldbach.*`)**: **240** merged proofs (`46,384` lines)
  - **Erdős Problems (`Conjectures.Erdos.*`)**: **44** merged proofs (`21,216` lines)
  - **MOLS(10) (`Conjectures.MolsTen.*`)**: **104** merged proofs (`13,884` lines)
  - **Lonely Runner (`Conjectures.LonelyRunner.*`)**: **8** merged proofs (`18,616` lines)
  - **Vizing's Conjecture (`Conjectures.Vizing.*`)**: **7** merged proofs (`6,417` lines)
  - **Tutte's 5-Flow Conjecture (`Conjectures.FiveFlow.*`)**: **7** merged proofs (`6,561` lines)
  - **Log-Rank Conjecture (`Conjectures.LogRank.*`)**: **2** merged proofs (`1,473` lines)
  - **BSD (`Conjectures.Bsd.*`)**: **221** merged proofs (`26,626` lines)
  - **Twin Primes (`Conjectures.TwinPrimes.*`)**: **1** merged proof (`392` lines)
  - **Center Manuscripts (`Conjectures.CenterManuscripts.*`)**: **38** merged proofs (`2,917` lines)
  - **Open Problems from Research Papers (`Conjectures.PaperProblems.*`)**: **20** merged proofs (`724` lines)
  - **Perfect one-factorization of K₆₄ (`Conjectures.PerfectFactorsSixtyFour.*`)**: **1** merged proof (`129` lines)
  - **3n+1 (Collatz) (`Conjectures.Collatz.*`)**: **25** merged proofs (`6,249` lines)
  - **Legendre's Conjecture (`Conjectures.Legendre.*`)**: **1** merged proof (`355` lines)
  - **Prime Certificates (`Conjectures.PrimeCertificates.*`)**: **4** merged proofs (`20` lines)
  - **Open Problems from arXiv (`Conjectures.ArxivProblems.*`)**: **5** merged proofs (`159` lines)
  - **Gaussian Beal Equation (`Conjectures.GaussianBeal.*`)**: **1** merged proof (`14` lines)
  - **Generalized Ramanujan (`Conjectures.GeneralizedRamanujan.*`)**: **40** merged proofs (`1,847` lines)
  - **Langlands Program (`Conjectures.Langlands.*`)**: **12** merged proofs (`218` lines)
  - **Matrix Multiplication Rank (`Conjectures.MatmulRank.*`)**: **1** merged proof (`8` lines)
  - **Sample Compression (`Conjectures.SampleCompression.*`)**: **5** merged proofs (`352` lines)
  - **Steiner System S(4,5,21) (`Conjectures.SteinerFourFiveTwentyOne.*`)**: **14** merged proofs (`1,123` lines)
  - **PCC/AH & Zero Analysis (`Conjectures.TriangleLogSaving.*`)**: **2** merged proofs (`539` lines)
  - **Zero-Error Capacity & Covering Codes (`Conjectures.ZeroErrorCodes.*`)**: **1** merged proof (`18` lines)
  - **Goldbach's Other Conjecture (`Conjectures.GoldbachOther.*`)**: **1** merged proof (`11` lines)
  - **The Kourovka Notebook (`Conjectures.Kourovka.*`)**: **4** merged proofs (`78` lines)
  - **EDGE-Public Research Projects (`Conjectures.EdgePublic.*`)**: **23** merged proofs (`5,134` lines)
  - **Global Langlands Reciprocity & Functoriality (`Conjectures.LanglandsBridges.*`)**: **163** merged proofs (`14,371` lines)
  - **Jihao Liu · liuxiv Formalization (`Conjectures.Liuxiv.*`)**: **4** merged proofs (`485` lines)
  - **Caccetta–Häggkvist Conjecture (`Conjectures.CaccettaHaggkvist.*`)**: **2** merged proofs (`145` lines)
- **120 additional independently verified proofs** authored and locally verified under Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only, `0` strikes; `11,707` lines).
- **882 standalone Mathlib-only proofs** (`Comm. Deps = 0`) + **239 community-dependent proofs**.

---

## Research Desks & Mathematical Themes Covered

1. **Goldbach Programme — Analytic, Sieve & Algebraic Number Theory (`240` merged + `120` independently verified)**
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
3. **Mutually Orthogonal Latin Squares of Order 10 — MOLS(10) (`104` merged proofs, `13,884` lines)**
   - **S4 / S3 / UU Orbit & Branch Elimination**: Order-4 Latin dichotomy, even-cyclic transversal obstruction, array isotopy invariance, BC reindexing bridge, cyclic & Klein orbit reductions (`UuCyclicOrbitReduction`, `UuKleinOrbitReduction`, `UuBranchEliminator`), $S_3$ extremal orbit reduction, 21-regime classification, $\mathbb{Z}_3$ transversal confinement, far-trace & Gale–Ryser elimination, and explicit far-graph/matching laws.
4. **Lonely Runner Conjecture (`8` merged proofs, `18,616` lines)**
   - Large-prime common shift measure (`LargePrimeCommonShiftMeasure`, 7,967 lines across 6 modules), same-slope enlarged arc measure (`SameSlopeEnlargedArcMeasure`, 3,249 lines), two-support relation components (2,296 lines), exact overlap exceptions (1,572 lines), primitive speed strong gap count, and terminal CRT velocity recovery.
5. **Vizing's Conjecture — Cartesian Product Domination (`7` merged proofs, `6,417` lines)**
   - Simultaneous labels on shared-edge blocks (`SimultaneousLabelsOnSharedEdgeBlocks`, 2,119 lines), pointwise limited bound and trimming (1,338 lines), strict product domination bound (941 lines), rook residual 53 all-partners bound (`RookResidualFiftyThreeAllPartners`, 566 lines), truncated incidence charge inequalities, and eight-row static bounds.
6. **Tutte's 5-Flow Conjecture (`7` merged proofs, `6,561` lines)**
   - Cubic splitting reduction (`CubicSplittingReduction`), 3- and 4-cut reduction (`ThreeAndFourCutReduction`), Jaeger oddness-2 elimination, oddness-4 bad 6-cut, cyclic 7-cut conditional eliminator (`CyclicSevenConditionalEliminator`), and oddness-6 frontier endpoint (`OddnessSixFrontierEndpoint`).
7. **Log-Rank Conjecture — Communication Complexity (`2` merged proofs, `1,473` lines)**
   - Sudakov–Tomon / Lovett–Meka protocol reduction (`SzProtocol`) and $\mu$-simulation (`MuSimulate`).
8. **BSD — Birch–Swinnerton-Dyer Closure Infrastructure (`221` merged proofs, `26,626` lines)**
   - Restriction-family closure exports: `ClosureCohIsrf`, `ClosureCohRhoRf`, `ClosureP15RestrictionTheory`, and the `ClosureC08CoreTrMulV2` / `ClosureC08CoreTrSupV2` / `ClosureC08CoreTrTrV2` / `ClosureC08OrbitLeIffV2` transport lemmas supporting the analytic BSD closure programme.
   - The `ClosureP15Rf*` family transports multiplication, defect, bounds, and periods. Other modules cover stages C13 and C15 and elliptic curve towers.
9. **Twin Primes — Polynomial Quotient Unit Counting and Haar Index (`1` merged proof, `392` lines)**
   - `Fqgl2Gamma0HaarIndex`: CRT decomposition and local-factor counting for the $\Gamma_0$ Haar index in polynomial quotient rings.
10. **Center Manuscripts (`38` merged proofs, `2,917` lines)**
   - Enlarging the support of units in number fields, a conditional construction of projective candidates for cubics, uniqueness of residue maps, local denominator precision, coset witnesses, and factorial periods.
11. **Open Problems from Research Papers (`20` merged proofs, `724` lines)**
   - Explicit witnesses for a Giuga-type identity at 19 prescribed values, and finite-group lemmas on the class equation, conjugacy class sizes and centralizer indices.
12. **Perfect one-factorization of K₆₄ (`1` merged proof, `129` lines)**
   - The K₂₈ case constructs 27 perfect matchings that partition the edges and verifies that the union of any two distinct matchings is connected.
13. **3n+1 (Collatz) (`25` merged proofs, `6,249` lines)**
   - For odd n, 3n + 1 is divisible by 4 exactly when n is 1 modulo 4. When n is 3 modulo 4, (3n + 1)/2 is odd.
14. **Legendre's Conjecture (`1` merged proof, `355` lines)**
   - Proves a lower bound of X on the square-window Möbius ramp sum over divisors d with d³ ≤ X for all integers X ≥ 128 (`LiLiuRampFloor`).
15. **Prime Certificates (`4` merged proofs, `20` lines)**
   - Verifies quadratic nonresidue certificate `¬ IsSquare (73323531121654 : ZMod 139104940714063)` via Jacobi symbol evaluation (`NonresidueCert139104940714063`).
16. **Open Problems from arXiv (`5` merged proofs, `159` lines)**
   - Gives a prime-power divisibility criterion characterizing when the GCD of a finite family equals a positive integer m (`EvenBandGcdAssembly`).
17. **Gaussian Beal Equation (`1` merged proof, `14` lines)**
   - Bounds T ≤ 203739 and Gaussian integer coordinates |u|, |v| ≤ 451 whenever T¹¹ < 2¹⁹⁴ and u² + v² ≤ T (`QuarticElevenNormBound`).
18. **Generalized Ramanujan (`40` merged proofs, `1,847` lines)**
   - Foundational lemmas for quasi-split groups over function fields, covering equivariant slices, inner-product extreme weights, Whittaker tensor descent, Deligne–Weil parameter recovery, torsor layers, and tangent conjugation (`GenericSlice`, `DeligneWeilRecovery`, `TangentConjugation`).
19. **Langlands Program (`12` merged proofs, `218` lines)**
   - Group-homomorphism, Asai-representation, cocycle, and geometric-series tail lemmas (`OuterProjection`, `DiscriminantCharacter`, `AsaiSquare`, `ConeTail`), plus a counterexample refuting `L-langlands-cone-margin` stored under `Conjectures.Cuts`.
20. **Matrix Multiplication Rank (`1` merged proof, `8` lines)**
   - Shows that injective index restrictions preserve bilinear matrix-multiplication tensor certificates over any commutative ring (`RestrictionBilinearCertificate`).
21. **Sample Compression (`5` merged proofs, `352` lines)**
   - Constructs a finite menu of randomized compression laws with constant gain C > 1 at exponent a > r from per-z score bounds (`FiniteCoverMenu`).
22. **Steiner System S(4,5,21) (`14` merged proofs, `1,123` lines)**
   - Verifies that pair and triple derived residual families of a partial S(4,5,21) packing preserve cardinality and satisfy the induced intersection bounds (`PairResidualCertificate`, `TripleResidualCertificate`).
23. **PCC/AH & Zero Analysis (`2` merged proofs, `539` lines)**
   - Proves Mellin-tail integrability and decay bounds under power-saving counting laws (`Ig01TailBound`), and characterizes reflected quadratic-character parity relations modulo 8 times odd primes (`Tb03`).
24. **Zero-Error Capacity & Covering Codes (`1` merged proof, `18` lines)**
   - Certifies that the Cartesian product of independent sets forms an independent set of product cardinality in the strong graph product (`ProductIndependentSetCertificate`).
25. **Goldbach's Other Conjecture (`1` merged proof, `11` lines)**
   - Shows that excluding exceptions beyond 5777 and 5993 implies an explicit finite threshold B = 5993 above which every odd composite equals p + 2a² (`PortFiniteOfThirdException`).
26. **The Kourovka Notebook (`4` merged proofs, `78` lines)**
   - Finite-group conjugacy-class lemmas toward logarithmic class-number bounds, covering direct products, abelian groups, and element-order divisibility (`UniformLogClassBound*`).
27. **EDGE-Public Research Projects (`23` merged proofs, `5,134` lines)**
   - Harish-Chandra harmonic-analysis and Lie-theoretic descent lemmas (nilpotent Fourier stabilization, compact directions, annular bounds, short orbits, valued root descent) together with Toth finite-permutation exposure bounds (`Hc*`, `Toth*`).
28. **Global Langlands Reciprocity & Functoriality (`163` merged proofs, `14,371` lines)**
   - Formalization lemmas for Jihao Liu’s global Langlands reciprocity and functoriality over function fields, covering minor specialization, characteristic-2 square detection, Frobenius join components, exceptional contact flags, E₇/E₈ hyperplane lifts, and Hecke projection filtrations (`CommonMinorSpecialization`, `SquareDetectionInSixthPowerFrames`, `AllFurtherContactFlagsHeckeProjectionFiltration`).
29. **Jihao Liu · liuxiv Formalization (`4` merged proofs, `485` lines)**
   - Proves unique Frobenius-power polynomial expansion recovering the diagonal part of a commuting Jordan decomposition in characteristic p (`Oai158RestrictedJordan`).
30. **Caccetta–Häggkvist Conjecture (`2` merged proofs, `145` lines)**
   - Two directed-graph lemmas bound the length of a simple cycle from a shortest return path and give a dichotomy for how vertices outside a set attach to it (`ForcedReturnDichotomy`, `DeletionContactDichotomy`).

---

## Multi-Agent Proof Engineering Architecture

Our workflow pairs an **Antigravity Coordinator Hub** (running on a 5-minute patrol schedule across **22 live desks**) with a parallel **Codex CLI worker pool** (`gpt-6.2-sol`). Independently verified proofs pass strict local Lean 4.36.0 checks (`-DwarningAsError=true`, standard axioms only, `< 90 KB`) with **0 verification strikes**. See [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) for the full technical write-up, and our two companion arXiv preprints by **Yihao Yang**:
- **Paper 1 (`cs.LO` / `cs.AI` / `math.NT`)**: *Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **Paper 2 (`math.NT` / `cs.LO`)**: *Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4* (all 28 standalone Mathlib-only proofs) — [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## Proof Catalogue (1121 Proofs, 188,172 Lines)

The complete machine-readable catalogue of all 1121 verified proofs (including gap IDs, line counts, helper modules, community imports, and upstream commit SHAs) is maintained in [`manifest.json`](manifest.json).

### A. Merged Upstream onto `origin/main` by `qubyyang` (1001 Proofs, 176,465 Lines)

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
| 41 | 3n+1 (Collatz) | [`IntegerAntipodalRows`](lean/Conjectures/Collatz/IntegerAntipodalRows.lean) | 889 | 0 | `cdfe752d3` |
| 42 | 5-Flow | [`JaegerOddnessTwoElimination`](lean/Conjectures/FiveFlow/JaegerOddnessTwoElimination.lean) | 878 | 0 | `01fc8d1c5` |
| 43 | MOLS(10) | [`S3TriplePairFourOrbitReduction`](lean/Conjectures/MolsTen/S3TriplePairFourOrbitReduction.lean) | 869 | 0 | `61a04f03b` |
| 44 | BSD | [`ClosureBook2TransportTheory`](lean/Conjectures/Bsd/ClosureBook2TransportTheory.lean) | 852 | 1 | `23e8bfcd5` |
| 45 | Goldbach | [`TmDescendingPhaseSweep`](lean/Conjectures/Goldbach/TmDescendingPhaseSweep.lean) | 851 | 0 | `388aaa362` |
| 46 | Log-Rank | [`SzProtocol`](lean/Conjectures/LogRank/SzProtocol.lean) | 822 | 1 | `2b175b8bd` |
| 47 | Goldbach | [`FixedEvenRightHalfPlaneSeparatedSampleUniqueness`](lean/Conjectures/Goldbach/FixedEvenRightHalfPlaneSeparatedSampleUniqueness.lean) | 799 | 0 | `e2f297b70` |
| 48 | Goldbach | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` |
| 49 | Goldbach | [`FixedEvenAllSmallCubicSimplexTraceBound`](lean/Conjectures/Goldbach/FixedEvenAllSmallCubicSimplexTraceBound.lean) | 765 | 0 | `40f82dc6c` |
| 50 | BSD | [`ClosureC04RfTransport`](lean/Conjectures/Bsd/ClosureC04RfTransport.lean) | 760 | 1 | `d33890a58` |
| 51 | BSD | [`TransHwSsSpectralEnergy`](lean/Conjectures/Bsd/TransHwSsSpectralEnergy.lean) | 732 | 1 | `d4df5e57f` |
| 52 | Goldbach | [`RoughCentralDiscrepancyTraceAndToeplitzSharpness`](lean/Conjectures/Goldbach/RoughCentralDiscrepancyTraceAndToeplitzSharpness.lean) | 730 | 0 | `0ae385a04` |
| 53 | Erdős | [`TuzaOppositeEdgeResilience`](lean/Conjectures/Erdos/TuzaOppositeEdgeResilience.lean) | 723 | 0 | `c5f69bfc7` |
| 54 | Goldbach | [`TmDescendingCoprimeClock`](lean/Conjectures/Goldbach/TmDescendingCoprimeClock.lean) | 715 | 0 | `8a7fbde71` |
| 55 | Erdős | [`SmoothTriplesRankinDivisorTail`](lean/Conjectures/Erdos/SmoothTriplesRankinDivisorTail.lean) | 687 | 0 | `95804ef54` |
| 56 | MOLS(10) | [`S3Z3TransversalConfinement`](lean/Conjectures/MolsTen/S3Z3TransversalConfinement.lean) | 685 | 0 | `5a7a3d57e` |
| 57 | Goldbach | [`FixedEvenInversePhaseSeparableCost`](lean/Conjectures/Goldbach/FixedEvenInversePhaseSeparableCost.lean) | 669 | 0 | `84b3073ae` |
| 58 | BSD | [`UpperAirSubsP373VeloTiltPush`](lean/Conjectures/Bsd/UpperAirSubsP373VeloTiltPush.lean) | 661 | 1 | `412213b6c` |
| 59 | Log-Rank | [`MuSimulate`](lean/Conjectures/LogRank/MuSimulate.lean) | 651 | 0 | `09b664214` |
| 60 | Goldbach | [`Hpz80sLeaves`](lean/Conjectures/Goldbach/Hpz80sLeaves.lean) | 647 | 0 | `99d1c5a7e` |
| 61 | Goldbach | [`Hpz79vPrices`](lean/Conjectures/Goldbach/Hpz79vPrices.lean) | 642 | 0 | `fdf36b475` |
| 62 | Global Langlands Reciprocity & Functoriality | [`V221Part3WildInertiaDiscLifting`](lean/Conjectures/LanglandsBridges/V221Part3WildInertiaDiscLifting.lean) | 631 | 0 | `0af23bffa` |
| 63 | Goldbach | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` |
| 64 | BSD | [`WavecWordgridGroupValid`](lean/Conjectures/Bsd/WavecWordgridGroupValid.lean) | 610 | 1 | `7ed5dac4b` |
| 65 | Goldbach | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` |
| 66 | 3n+1 (Collatz) | [`DriftGrid`](lean/Conjectures/Collatz/DriftGrid.lean) | 579 | 0 | `00b1165d3` |
| 67 | Erdős | [`TuzaMinimalPathDeletion`](lean/Conjectures/Erdos/TuzaMinimalPathDeletion.lean) | 578 | 0 | `1993b21e8` |
| 68 | Goldbach | [`FixedEvenRatiosModelHalfResidue`](lean/Conjectures/Goldbach/FixedEvenRatiosModelHalfResidue.lean) | 577 | 0 | `69b0990dc` |
| 69 | Goldbach | [`Hpz79aTariff`](lean/Conjectures/Goldbach/Hpz79aTariff.lean) | 570 | 0 | `dee14fd1c` |
| 70 | Vizing | [`RookResidualFiftyThreeAllPartners`](lean/Conjectures/Vizing/RookResidualFiftyThreeAllPartners.lean) | 566 | 0 | `9d2fce9b7` |
| 71 | Vizing | [`TruncatedIncidenceChargeInequalities`](lean/Conjectures/Vizing/TruncatedIncidenceChargeInequalities.lean) | 561 | 0 | `e2228e990` |
| 72 | MOLS(10) | [`S4UuUnmarkedMatchingLaw`](lean/Conjectures/MolsTen/S4UuUnmarkedMatchingLaw.lean) | 555 | 0 | `dfb9f0220` |
| 73 | MOLS(10) | [`S3TriplePairStabilizerNormalization`](lean/Conjectures/MolsTen/S3TriplePairStabilizerNormalization.lean) | 546 | 0 | `ef1c92c99` |
| 74 | Goldbach | [`Hpz79aDual`](lean/Conjectures/Goldbach/Hpz79aDual.lean) | 544 | 0 | `7bbf703df` |
| 75 | Goldbach | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` |
| 76 | 5-Flow | [`OddnessFourBadSixCut`](lean/Conjectures/FiveFlow/OddnessFourBadSixCut.lean) | 536 | 0 | `5d9c70bcd` |
| 77 | Goldbach | [`Hpz80sGap`](lean/Conjectures/Goldbach/Hpz80sGap.lean) | 534 | 0 | `2a46aa0aa` |
| 78 | Erdős | [`TuzaOneSharedLinkRingReduction`](lean/Conjectures/Erdos/TuzaOneSharedLinkRingReduction.lean) | 508 | 0 | `61a2feb9f` |
| 79 | 3n+1 (Collatz) | [`DriftRoundedLap`](lean/Conjectures/Collatz/DriftRoundedLap.lean) | 503 | 0 | `895e26c69` |
| 80 | BSD | [`ClosureVmarkRayMarklex`](lean/Conjectures/Bsd/ClosureVmarkRayMarklex.lean) | 500 | 1 | `7ee050a2c` |
| 81 | MOLS(10) | [`S3ExtremalOrbitReduction`](lean/Conjectures/MolsTen/S3ExtremalOrbitReduction.lean) | 486 | 0 | `11786bb2f` |
| 82 | BSD (refutation) | [`Refute766da88780a8981fdf056be9`](lean/Conjectures/Cuts/Refute766da88780a8981fdf056be9.lean) | 486 | 1 | `f53870b5e` |
| 83 | Goldbach | [`Hpz81aJump`](lean/Conjectures/Goldbach/Hpz81aJump.lean) | 482 | 0 | `ec917bc85` |
| 84 | Goldbach | [`Hpz77sCut`](lean/Conjectures/Goldbach/Hpz77sCut.lean) | 482 | 0 | `53bbc401b` |
| 85 | PCC/AH & Zero Analysis | [`Tb03`](lean/Conjectures/TriangleLogSaving/Tb03.lean) | 480 | 0 | `c5df9c97c` |
| 86 | Goldbach | [`BsdClosurePlaceApiDifflog`](lean/Conjectures/Goldbach/BsdClosurePlaceApiDifflog.lean) | 469 | 1 | `a1574549a` |
| 87 | BSD | [`ClosureHwTWidthScoreVol`](lean/Conjectures/Bsd/ClosureHwTWidthScoreVol.lean) | 462 | 1 | `f6aed688a` |
| 88 | Vizing | [`EightRowsForSharedEdgeStaticBounds`](lean/Conjectures/Vizing/EightRowsForSharedEdgeStaticBounds.lean) | 461 | 0 | `e8ed3086d` |
| 89 | BSD | [`ClosureP15RfCrossV2`](lean/Conjectures/Bsd/ClosureP15RfCrossV2.lean) | 460 | 1 | `3b09eb2a0` |
| 90 | Goldbach | [`FixedEvenCausalEnergyUniform`](lean/Conjectures/Goldbach/FixedEvenCausalEnergyUniform.lean) | 454 | 0 | `369b6e9c0` |
| 91 | Global Langlands Reciprocity & Functoriality | [`CentralizerHeckeSimpleFamily`](lean/Conjectures/LanglandsBridges/CentralizerHeckeSimpleFamily.lean) | 450 | 0 | `b3f3f542a` |
| 92 | Center Manuscripts | [`FieldDoubleCosetTest`](lean/Conjectures/CenterManuscripts/FieldDoubleCosetTest.lean) | 434 | 1 | `14733ae0d` |
| 93 | Vizing | [`RelativeCostsForACliqueAndTwins`](lean/Conjectures/Vizing/RelativeCostsForACliqueAndTwins.lean) | 431 | 0 | `aa5aab75b` |
| 94 | BSD | [`ClosureHwBandSplitRewardGap`](lean/Conjectures/Bsd/ClosureHwBandSplitRewardGap.lean) | 428 | 3 | `361fad5ab` |
| 95 | MOLS(10) | [`S3TriplePairForcedFarAndArms`](lean/Conjectures/MolsTen/S3TriplePairForcedFarAndArms.lean) | 420 | 0 | `7e44e65d3` |
| 96 | Erdős | [`SidonExtensionImpliesLogarithmicPrefixDensity`](lean/Conjectures/Erdos/SidonExtensionImpliesLogarithmicPrefixDensity.lean) | 418 | 0 | `e5f44d059` |
| 97 | Goldbach | [`TmTwoOrbitsSparseArithmeticWitness`](lean/Conjectures/Goldbach/TmTwoOrbitsSparseArithmeticWitness.lean) | 407 | 0 | `7f5abae5e` |
| 98 | BSD | [`ShaV3CohomToRational`](lean/Conjectures/Bsd/ShaV3CohomToRational.lean) | 402 | 1 | `d471782e8` |
| 99 | BSD | [`ClosureP15RfSharpV2`](lean/Conjectures/Bsd/ClosureP15RfSharpV2.lean) | 401 | 1 | `751939ed1` |
| 100 | BSD | [`UpperAirSubsP373EchoSamplingFmeasure`](lean/Conjectures/Bsd/UpperAirSubsP373EchoSamplingFmeasure.lean) | 400 | 1 | `57e105742` |
| 101 | Global Langlands Reciprocity & Functoriality | [`ContactCubicReducedGraph`](lean/Conjectures/LanglandsBridges/ContactCubicReducedGraph.lean) | 400 | 0 | `d5ff67c51` |
| 102 | BSD | [`WavefC09WeaverLink`](lean/Conjectures/Bsd/WavefC09WeaverLink.lean) | 399 | 1 | `46edb90ab` |
| 103 | Twin Primes | [`Fqgl2Gamma0HaarIndex`](lean/Conjectures/TwinPrimes/Fqgl2Gamma0HaarIndex.lean) | 392 | 0 | `3154cafcc` |
| 104 | 3n+1 (Collatz) | [`ArcLiftFiniteness`](lean/Conjectures/Collatz/ArcLiftFiniteness.lean) | 389 | 0 | `61496b8ab` |
| 105 | Goldbach | [`PortCharTwoShiftedSquarefullDegreeTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSquarefullDegreeTail.lean) | 385 | 0 | `e75fe4395` |
| 106 | MOLS(10) | [`S3FarTraceAndGaleRyser`](lean/Conjectures/MolsTen/S3FarTraceAndGaleRyser.lean) | 383 | 0 | `9cf02de13` |
| 107 | EDGE-Public Research Projects | [`HcLocalAdmissibilityAndLayerStabilization`](lean/Conjectures/EdgePublic/HcLocalAdmissibilityAndLayerStabilization.lean) | 383 | 0 | `dc8c2ebf2` |
| 108 | Goldbach | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` |
| 109 | 3n+1 (Collatz) | [`MomentMovingDates`](lean/Conjectures/Collatz/MomentMovingDates.lean) | 371 | 0 | `a5af7445f` |
| 110 | EDGE-Public Research Projects | [`HcShellIntegralsAndStrongTruncation`](lean/Conjectures/EdgePublic/HcShellIntegralsAndStrongTruncation.lean) | 369 | 0 | `9799f5e20` |
| 111 | BSD | [`ClosureShaDelayHnTheory`](lean/Conjectures/Bsd/ClosureShaDelayHnTheory.lean) | 363 | 1 | `df295963d` |
| 112 | Goldbach | [`TmGuardedGapReturn`](lean/Conjectures/Goldbach/TmGuardedGapReturn.lean) | 362 | 0 | `f0e4abecc` |
| 113 | Legendre's Conjecture | [`LiLiuRampFloor`](lean/Conjectures/Legendre/LiLiuRampFloor.lean) | 355 | 0 | `3cde11498` |
| 114 | 3n+1 (Collatz) | [`ArcRepeatedRun`](lean/Conjectures/Collatz/ArcRepeatedRun.lean) | 349 | 0 | `979e1a429` |
| 115 | MOLS(10) | [`S4SxExplicitFarGraph`](lean/Conjectures/MolsTen/S4SxExplicitFarGraph.lean) | 344 | 0 | `f818ef974` |
| 116 | BSD | [`ClosurePenSteps`](lean/Conjectures/Bsd/ClosurePenSteps.lean) | 342 | 1 | `95cff0860` |
| 117 | Erdős | [`SidonAdaptiveModuliResidueEnergy`](lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) | 340 | 0 | `8575b5100` |
| 118 | Goldbach | [`Hpz79aPin`](lean/Conjectures/Goldbach/Hpz79aPin.lean) | 340 | 0 | `92bb84b40` |
| 119 | Goldbach | [`RoughEffectiveSiegelBarrierAndCharMoment`](lean/Conjectures/Goldbach/RoughEffectiveSiegelBarrierAndCharMoment.lean) | 338 | 0 | `4f7a12345` |
| 120 | EDGE-Public Research Projects | [`HcRationalCoweightsAndWeylDescent`](lean/Conjectures/EdgePublic/HcRationalCoweightsAndWeylDescent.lean) | 336 | 0 | `8c7d67505` |
| 121 | 3n+1 (Collatz) | [`ArcShiftClock`](lean/Conjectures/Collatz/ArcShiftClock.lean) | 334 | 0 | `e811b9e4d` |
| 122 | EDGE-Public Research Projects | [`HcConjugatedLatticesProbabilityProjectors`](lean/Conjectures/EdgePublic/HcConjugatedLatticesProbabilityProjectors.lean) | 330 | 0 | `70102ef46` |
| 123 | Goldbach | [`BsdClosurePlaceDiscrLb`](lean/Conjectures/Goldbach/BsdClosurePlaceDiscrLb.lean) | 329 | 1 | `1fb47098a` |
| 124 | BSD | [`WavecRouteWeaveUnivIso`](lean/Conjectures/Bsd/WavecRouteWeaveUnivIso.lean) | 329 | 1 | `b6876f393` |
| 125 | BSD | [`ClosureP15RfPeriodV2`](lean/Conjectures/Bsd/ClosureP15RfPeriodV2.lean) | 324 | 1 | `800229ba3` |
| 126 | Goldbach | [`FixedEvenPoissonBoundaryModulus`](lean/Conjectures/Goldbach/FixedEvenPoissonBoundaryModulus.lean) | 323 | 0 | `2a64011cc` |
| 127 | Goldbach | [`Hpz81aBlocks`](lean/Conjectures/Goldbach/Hpz81aBlocks.lean) | 322 | 0 | `735b2c881` |
| 128 | Global Langlands Reciprocity & Functoriality | [`ExceptionalHyperplaneEvenCohomology`](lean/Conjectures/LanglandsBridges/ExceptionalHyperplaneEvenCohomology.lean) | 322 | 0 | `31eb96ce1` |
| 129 | Goldbach | [`ExplorepEZeroHeightTransport`](lean/Conjectures/Goldbach/ExplorepEZeroHeightTransport.lean) | 321 | 0 | `d4a7ed8c8` |
| 130 | EDGE-Public Research Projects | [`HcSemisimpleSliceDescentAndDiscriminants`](lean/Conjectures/EdgePublic/HcSemisimpleSliceDescentAndDiscriminants.lean) | 320 | 0 | `cea562952` |
| 131 | 3n+1 (Collatz) | [`FourthFiniteLabelCost`](lean/Conjectures/Collatz/FourthFiniteLabelCost.lean) | 319 | 0 | `1ae9ff203` |
| 132 | Goldbach | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` |
| 133 | BSD | [`ClosureShaCrossTheory`](lean/Conjectures/Bsd/ClosureShaCrossTheory.lean) | 313 | 1 | `efd8e07dc` |
| 134 | Goldbach | [`Hpz77sSplit`](lean/Conjectures/Goldbach/Hpz77sSplit.lean) | 312 | 0 | `8dbd1fb32` |
| 135 | Goldbach | [`BsdClosurePlaceExistsUniformInt`](lean/Conjectures/Goldbach/BsdClosurePlaceExistsUniformInt.lean) | 311 | 1 | `d3168274d` |
| 136 | Center Manuscripts | [`FieldSingularPointDecision`](lean/Conjectures/CenterManuscripts/FieldSingularPointDecision.lean) | 311 | 1 | `a0bd8b9d1` |
| 137 | Goldbach | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` |
| 138 | BSD | [`ClosureP15RfBaseV2`](lean/Conjectures/Bsd/ClosureP15RfBaseV2.lean) | 308 | 1 | `09043f607` |
| 139 | Goldbach | [`RoughSzpiroPadicAndMersenneUnitary`](lean/Conjectures/Goldbach/RoughSzpiroPadicAndMersenneUnitary.lean) | 308 | 0 | `4b80b666b` |
| 140 | Erdős | [`TuzaLinkMatchingStrictStep`](lean/Conjectures/Erdos/TuzaLinkMatchingStrictStep.lean) | 307 | 0 | `b4a72ba28` |
| 141 | 3n+1 (Collatz) | [`DriftLocking`](lean/Conjectures/Collatz/DriftLocking.lean) | 305 | 0 | `3684a8fc4` |
| 142 | Goldbach | [`BsdClosurePlaceLePadRadius`](lean/Conjectures/Goldbach/BsdClosurePlaceLePadRadius.lean) | 303 | 1 | `366f9d092` |
| 143 | MOLS(10) | [`S4UuForcedFarStructure`](lean/Conjectures/MolsTen/S4UuForcedFarStructure.lean) | 302 | 0 | `4c0bd57d1` |
| 144 | EDGE-Public Research Projects | [`HcValuedRootDescentAndFiniteApartments`](lean/Conjectures/EdgePublic/HcValuedRootDescentAndFiniteApartments.lean) | 300 | 0 | `75bb3f7fa` |
| 145 | Goldbach | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` |
| 146 | BSD | [`LowerP317EncArrowCoherence`](lean/Conjectures/Bsd/LowerP317EncArrowCoherence.lean) | 298 | 2 | `d6a9d9f2c` |
| 147 | BSD | [`ClosureShaRebuildTheory`](lean/Conjectures/Bsd/ClosureShaRebuildTheory.lean) | 297 | 1 | `0b84b372e` |
| 148 | EDGE-Public Research Projects | [`TothSoftPinsAndCompleteExposure`](lean/Conjectures/EdgePublic/TothSoftPinsAndCompleteExposure.lean) | 296 | 0 | `a5028314f` |
| 149 | Goldbach | [`Cond2CubicPlateau`](lean/Conjectures/Goldbach/Cond2CubicPlateau.lean) | 291 | 0 | `1ce7da58c` |
| 150 | Goldbach | [`Hpz81aSlack`](lean/Conjectures/Goldbach/Hpz81aSlack.lean) | 287 | 0 | `06067ab87` |
| 151 | BSD | [`ShaAvImpossibleV2OpsTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV2OpsTheory.lean) | 280 | 1 | `d0d79601c` |
| 152 | Erdős | [`Hgt2ThreeLastSites`](lean/Conjectures/Erdos/Hgt2ThreeLastSites.lean) | 278 | 0 | `d6607ce1a` |
| 153 | Goldbach | [`BsdClosurePlaceUnramIffInertia`](lean/Conjectures/Goldbach/BsdClosurePlaceUnramIffInertia.lean) | 277 | 1 | `57ce7f4e0` |
| 154 | Goldbach | [`RoughLogarithmicWeightLinearSieveMasterLaw`](lean/Conjectures/Goldbach/RoughLogarithmicWeightLinearSieveMasterLaw.lean) | 277 | 0 | `477228cbe` |
| 155 | EDGE-Public Research Projects | [`HcAdjointTestCharacterDecay`](lean/Conjectures/EdgePublic/HcAdjointTestCharacterDecay.lean) | 277 | 0 | `84a13ba74` |
| 156 | EDGE-Public Research Projects | [`HcEllipticSupportAndRegularDiscriminant`](lean/Conjectures/EdgePublic/HcEllipticSupportAndRegularDiscriminant.lean) | 275 | 0 | `566082e76` |
| 157 | Center Manuscripts | [`RankMellinJets`](lean/Conjectures/CenterManuscripts/RankMellinJets.lean) | 274 | 0 | `346e17251` |
| 158 | Goldbach | [`AtgRampThinLayer`](lean/Conjectures/Goldbach/AtgRampThinLayer.lean) | 273 | 0 | `f4532885b` |
| 159 | Center Manuscripts | [`RankMomentCutoff`](lean/Conjectures/CenterManuscripts/RankMomentCutoff.lean) | 270 | 0 | `a3c35b8b8` |
| 160 | Erdős | [`Hgt2PartQuotaEnergy`](lean/Conjectures/Erdos/Hgt2PartQuotaEnergy.lean) | 265 | 0 | `3e7ac2f4b` |
| 161 | 5-Flow | [`CubicSplittingReduction`](lean/Conjectures/FiveFlow/CubicSplittingReduction.lean) | 263 | 0 | `47e62a295` |
| 162 | BSD (refutation) | [`Refute3ecca1482e14b493cec48cb1`](lean/Conjectures/Cuts/Refute3ecca1482e14b493cec48cb1.lean) | 263 | 4 | `dc1e27e6b` |
| 163 | EDGE-Public Research Projects | [`HcCentralTranslatesAndAnnularBounds`](lean/Conjectures/EdgePublic/HcCentralTranslatesAndAnnularBounds.lean) | 262 | 0 | `301ff3869` |
| 164 | Goldbach | [`Hpz78sCount`](lean/Conjectures/Goldbach/Hpz78sCount.lean) | 261 | 0 | `9cc013bde` |
| 165 | Goldbach | [`PortBinaryPolyCompatibleTupleLcmCardinality`](lean/Conjectures/Goldbach/PortBinaryPolyCompatibleTupleLcmCardinality.lean) | 260 | 0 | `bd1f14f14` |
| 166 | BSD | [`UpperAbLedgerClutchBudget`](lean/Conjectures/Bsd/UpperAbLedgerClutchBudget.lean) | 259 | 1 | `b6de157e6` |
| 167 | Erdős | [`TuzaAnchoredLinkInduction`](lean/Conjectures/Erdos/TuzaAnchoredLinkInduction.lean) | 257 | 0 | `72a2e4a00` |
| 168 | Goldbach | [`ExplorepFMissingSampleAlias`](lean/Conjectures/Goldbach/ExplorepFMissingSampleAlias.lean) | 255 | 0 | `ce0fed9cd` |
| 169 | Goldbach | [`BsdClosurePlacePadFrobSpec`](lean/Conjectures/Goldbach/BsdClosurePlacePadFrobSpec.lean) | 255 | 1 | `85d56234c` |
| 170 | BSD | [`ClosureLabelCouplingTvApi`](lean/Conjectures/Bsd/ClosureLabelCouplingTvApi.lean) | 255 | 3 | `c7a82057d` |
| 171 | 3n+1 (Collatz) | [`BridgeArcFamily`](lean/Conjectures/Collatz/BridgeArcFamily.lean) | 247 | 0 | `86fc9fde8` |
| 172 | Global Langlands Reciprocity & Functoriality | [`OppositionEquivariantCentralSection`](lean/Conjectures/LanglandsBridges/OppositionEquivariantCentralSection.lean) | 246 | 0 | `f5040ab7c` |
| 173 | Goldbach | [`FixedEvenCauchyPowersCancellation`](lean/Conjectures/Goldbach/FixedEvenCauchyPowersCancellation.lean) | 244 | 0 | `3f6e7ae4f` |
| 174 | 3n+1 (Collatz) | [`ArcLinkedEdits`](lean/Conjectures/Collatz/ArcLinkedEdits.lean) | 244 | 0 | `d137a0a3e` |
| 175 | 3n+1 (Collatz) | [`ArcLiftLogGap`](lean/Conjectures/Collatz/ArcLiftLogGap.lean) | 244 | 0 | `1220ddfa0` |
| 176 | EDGE-Public Research Projects | [`HcWallProductsAndGlobalDoubleCosetCover`](lean/Conjectures/EdgePublic/HcWallProductsAndGlobalDoubleCosetCover.lean) | 244 | 0 | `fb02850f5` |
| 177 | Goldbach | [`AlpogeOddCenterSeriesIdentity`](lean/Conjectures/Goldbach/AlpogeOddCenterSeriesIdentity.lean) | 240 | 0 | `9451ed7bd` |
| 178 | BSD | [`ClosureHwBudgetsSlackDeliver`](lean/Conjectures/Bsd/ClosureHwBudgetsSlackDeliver.lean) | 239 | 2 | `1ad084136` |
| 179 | Goldbach | [`ZpMomentTail`](lean/Conjectures/Goldbach/ZpMomentTail.lean) | 237 | 0 | `945fc1760` |
| 180 | Goldbach | [`Hpz80aPaired`](lean/Conjectures/Goldbach/Hpz80aPaired.lean) | 236 | 0 | `f4270db2e` |
| 181 | Goldbach | [`ExplorepEZeroHeightBridge`](lean/Conjectures/Goldbach/ExplorepEZeroHeightBridge.lean) | 235 | 0 | `7425683c0` |
| 182 | Global Langlands Reciprocity & Functoriality | [`PureGraphRadicalSlopeExclusion`](lean/Conjectures/LanglandsBridges/PureGraphRadicalSlopeExclusion.lean) | 232 | 0 | `fe7ebb19d` |
| 183 | Erdős | [`Hgt2SingletonSupport`](lean/Conjectures/Erdos/Hgt2SingletonSupport.lean) | 231 | 0 | `16ebb9739` |
| 184 | BSD | [`ClosureShaPrimerTheory`](lean/Conjectures/Bsd/ClosureShaPrimerTheory.lean) | 227 | 1 | `dd9fb5dbf` |
| 185 | BSD | [`ShaV3CrossTheory`](lean/Conjectures/Bsd/ShaV3CrossTheory.lean) | 225 | 1 | `74ff6f53e` |
| 186 | EDGE-Public Research Projects | [`HcLaurentRegularizationAndConstantTerm`](lean/Conjectures/EdgePublic/HcLaurentRegularizationAndConstantTerm.lean) | 225 | 0 | `34d1ff299` |
| 187 | EDGE-Public Research Projects | [`HcShortOrbitsByRationalCocharacters`](lean/Conjectures/EdgePublic/HcShortOrbitsByRationalCocharacters.lean) | 225 | 0 | `60954893f` |
| 188 | BSD | [`WavecWordgridReindexTransport`](lean/Conjectures/Bsd/WavecWordgridReindexTransport.lean) | 223 | 1 | `e4f26c8b1` |
| 189 | Erdős | [`SmoothTriplesSmallRowMass`](lean/Conjectures/Erdos/SmoothTriplesSmallRowMass.lean) | 222 | 0 | `178ca8056` |
| 190 | Goldbach | [`ZpBandPayment`](lean/Conjectures/Goldbach/ZpBandPayment.lean) | 220 | 0 | `5c3d927a8` |
| 191 | Erdős | [`Hgt2PairedRepresentatives`](lean/Conjectures/Erdos/Hgt2PairedRepresentatives.lean) | 219 | 0 | `a254e3cc5` |
| 192 | BSD | [`ShaAvStarComparisonTrans`](lean/Conjectures/Bsd/ShaAvStarComparisonTrans.lean) | 219 | 6 | `b1800d88a` |
| 193 | Goldbach | [`ExplorepFFirstPoleZero`](lean/Conjectures/Goldbach/ExplorepFFirstPoleZero.lean) | 217 | 0 | `f7903b61f` |
| 194 | Goldbach | [`Hpz80aGrid`](lean/Conjectures/Goldbach/Hpz80aGrid.lean) | 215 | 0 | `62d12b440` |
| 195 | Global Langlands Reciprocity & Functoriality | [`CentralJetLatticeAssembly`](lean/Conjectures/LanglandsBridges/CentralJetLatticeAssembly.lean) | 215 | 0 | `1957f0811` |
| 196 | Erdős | [`TuzaTwoStarRelease`](lean/Conjectures/Erdos/TuzaTwoStarRelease.lean) | 210 | 0 | `907dfa4e1` |
| 197 | Erdős | [`TuzaSeparatedSharedLinksRingReduction`](lean/Conjectures/Erdos/TuzaSeparatedSharedLinksRingReduction.lean) | 209 | 0 | `4f2736b8e` |
| 198 | Goldbach | [`PortCharTwoShiftedSmoothSquarefreeRankinTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSmoothSquarefreeRankinTail.lean) | 209 | 0 | `ba7075ce6` |
| 199 | Global Langlands Reciprocity & Functoriality | [`RamifiedContactAllRelativePositions`](lean/Conjectures/LanglandsBridges/RamifiedContactAllRelativePositions.lean) | 209 | 0 | `35c9f4e3b` |
| 200 | Goldbach | [`ZpSpectrumSurvival`](lean/Conjectures/Goldbach/ZpSpectrumSurvival.lean) | 208 | 0 | `c3cbbedcb` |
| 201 | Global Langlands Reciprocity & Functoriality | [`FourierJacobiAutomorphicCoinvariants`](lean/Conjectures/LanglandsBridges/FourierJacobiAutomorphicCoinvariants.lean) | 208 | 0 | `02dab1c77` |
| 202 | 3n+1 (Collatz) | [`IntegerDisplacement`](lean/Conjectures/Collatz/IntegerDisplacement.lean) | 206 | 0 | `372f67965` |
| 203 | EDGE-Public Research Projects | [`TothLastTestsAndOrbitCount`](lean/Conjectures/EdgePublic/TothLastTestsAndOrbitCount.lean) | 206 | 0 | `0f9d87e36` |
| 204 | Goldbach | [`Cond2ExteriorMajor`](lean/Conjectures/Goldbach/Cond2ExteriorMajor.lean) | 203 | 0 | `f80254cfb` |
| 205 | EDGE-Public Research Projects | [`HcInseparableTailAndExtraFactor`](lean/Conjectures/EdgePublic/HcInseparableTailAndExtraFactor.lean) | 203 | 0 | `b4af871fe` |
| 206 | Goldbach | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` |
| 207 | 3n+1 (Collatz) | [`BasinCycleQuantile`](lean/Conjectures/Collatz/BasinCycleQuantile.lean) | 201 | 0 | `22ffbc2b2` |
| 208 | Center Manuscripts | [`HqqSquareSufficient`](lean/Conjectures/CenterManuscripts/HqqSquareSufficient.lean) | 201 | 0 | `a2b36c080` |
| 209 | Global Langlands Reciprocity & Functoriality | [`V212Part2TraceLatticesAcrossCollisions`](lean/Conjectures/LanglandsBridges/V212Part2TraceLatticesAcrossCollisions.lean) | 200 | 0 | `b9cccfde5` |
| 210 | Goldbach | [`BsdClosurePlacePadcongrExt`](lean/Conjectures/Goldbach/BsdClosurePlacePadcongrExt.lean) | 198 | 1 | `bcf6d4f78` |
| 211 | BSD | [`WavecInterchangeUnzipLaws`](lean/Conjectures/Bsd/WavecInterchangeUnzipLaws.lean) | 197 | 1 | `79074c751` |
| 212 | Global Langlands Reciprocity & Functoriality | [`DualNumberPoleObstruction`](lean/Conjectures/LanglandsBridges/DualNumberPoleObstruction.lean) | 193 | 0 | `0318cb76c` |
| 213 | Erdős | [`SidonTwoBlockConflictRetention`](lean/Conjectures/Erdos/SidonTwoBlockConflictRetention.lean) | 192 | 0 | `c7694c141` |
| 214 | Goldbach | [`ZpLeakageMaximum`](lean/Conjectures/Goldbach/ZpLeakageMaximum.lean) | 192 | 0 | `2a2d11c33` |
| 215 | 3n+1 (Collatz) | [`ArcLiftBudget`](lean/Conjectures/Collatz/ArcLiftBudget.lean) | 192 | 0 | `5cb1497cb` |
| 216 | Goldbach | [`LiLiuMixedClosure`](lean/Conjectures/Goldbach/LiLiuMixedClosure.lean) | 191 | 0 | `f692220a5` |
| 217 | BSD | [`ClosureP15RfIsTapeV2`](lean/Conjectures/Bsd/ClosureP15RfIsTapeV2.lean) | 190 | 1 | `cb66e759a` |
| 218 | Global Langlands Reciprocity & Functoriality | [`UnitarySimultaneousHyperspecialPrescription`](lean/Conjectures/LanglandsBridges/UnitarySimultaneousHyperspecialPrescription.lean) | 189 | 0 | `900145a7e` |
| 219 | Global Langlands Reciprocity & Functoriality | [`AllFurtherContactFlagsHeckeProjectionFiltration`](lean/Conjectures/LanglandsBridges/AllFurtherContactFlagsHeckeProjectionFiltration.lean) | 189 | 0 | `06e8435ee` |
| 220 | Goldbach | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` |
| 221 | Global Langlands Reciprocity & Functoriality | [`CompactTestsUniversalModule`](lean/Conjectures/LanglandsBridges/CompactTestsUniversalModule.lean) | 187 | 0 | `3f0356a89` |
| 222 | MOLS(10) | [`S4CyclicTwoBlockerExclusion`](lean/Conjectures/MolsTen/S4CyclicTwoBlockerExclusion.lean) | 186 | 0 | `824ed810d` |
| 223 | MOLS(10) | [`S4SingletonDeficitBound`](lean/Conjectures/MolsTen/S4SingletonDeficitBound.lean) | 185 | 0 | `b39a85c40` |
| 224 | Goldbach | [`Cond2CollisionSecond`](lean/Conjectures/Goldbach/Cond2CollisionSecond.lean) | 185 | 0 | `13d3776c4` |
| 225 | Sample Compression | [`FiniteCoverMenu`](lean/Conjectures/SampleCompression/FiniteCoverMenu.lean) | 185 | 0 | `f9be17a9d` |
| 226 | Goldbach | [`ZpMomentInversion`](lean/Conjectures/Goldbach/ZpMomentInversion.lean) | 183 | 0 | `51d03b687` |
| 227 | BSD | [`ClosureHwGGaussianUpgrade`](lean/Conjectures/Bsd/ClosureHwGGaussianUpgrade.lean) | 183 | 1 | `d0e4b5a65` |
| 228 | BSD | [`UpperSsBalletPerfV4`](lean/Conjectures/Bsd/UpperSsBalletPerfV4.lean) | 183 | 1 | `ab0bb6301` |
| 229 | Global Langlands Reciprocity & Functoriality | [`SliceSocleGrowthRate`](lean/Conjectures/LanglandsBridges/SliceSocleGrowthRate.lean) | 180 | 0 | `c786b2fb8` |
| 230 | Goldbach | [`Red2RoughMobiusLeastFactorStrict`](lean/Conjectures/Goldbach/Red2RoughMobiusLeastFactorStrict.lean) | 179 | 0 | `6ccaccbf7` |
| 231 | 3n+1 (Collatz) | [`ImageLongRuns`](lean/Conjectures/Collatz/ImageLongRuns.lean) | 179 | 0 | `192f3d051` |
| 232 | EDGE-Public Research Projects | [`HcInseparableSliceAndInvariantPullback`](lean/Conjectures/EdgePublic/HcInseparableSliceAndInvariantPullback.lean) | 179 | 0 | `1f174005d` |
| 233 | Erdős | [`Hgt2CrossUnionPolynomial`](lean/Conjectures/Erdos/Hgt2CrossUnionPolynomial.lean) | 178 | 0 | `75235f4fd` |
| 234 | Goldbach | [`AtgRampStability`](lean/Conjectures/Goldbach/AtgRampStability.lean) | 178 | 0 | `c37033b08` |
| 235 | Global Langlands Reciprocity & Functoriality | [`WildTrialityImmersionObstruction`](lean/Conjectures/LanglandsBridges/WildTrialityImmersionObstruction.lean) | 177 | 0 | `c33b20eea` |
| 236 | BSD (refutation) | [`Refute5d824f05e83f12b28fab79ff`](lean/Conjectures/Cuts/Refute5d824f05e83f12b28fab79ff.lean) | 176 | 1 | `0fe62ed8c` |
| 237 | Global Langlands Reciprocity & Functoriality | [`OrthogonalSpectrumCriterion`](lean/Conjectures/LanglandsBridges/OrthogonalSpectrumCriterion.lean) | 176 | 0 | `5696dd2d3` |
| 238 | Center Manuscripts | [`HqqContactLift`](lean/Conjectures/CenterManuscripts/HqqContactLift.lean) | 175 | 0 | `7e2b027f7` |
| 239 | Goldbach | [`AiDivisorInformation`](lean/Conjectures/Goldbach/AiDivisorInformation.lean) | 173 | 0 | `1c0ebc1b2` |
| 240 | Global Langlands Reciprocity & Functoriality | [`CentralGraphLosslessProjection`](lean/Conjectures/LanglandsBridges/CentralGraphLosslessProjection.lean) | 173 | 0 | `b2586f41f` |
| 241 | Goldbach | [`Hpz75mHistory`](lean/Conjectures/Goldbach/Hpz75mHistory.lean) | 171 | 0 | `d138eaa60` |
| 242 | BSD | [`ClosureC15Stage`](lean/Conjectures/Bsd/ClosureC15Stage.lean) | 166 | 1 | `7aba13c8e` |
| 243 | Erdős | [`Hgt2PartPriceOrder`](lean/Conjectures/Erdos/Hgt2PartPriceOrder.lean) | 166 | 0 | `a4ce20de3` |
| 244 | Erdős | [`Hgt2HalfVertexMix`](lean/Conjectures/Erdos/Hgt2HalfVertexMix.lean) | 164 | 0 | `6034b5424` |
| 245 | Goldbach | [`BsdClosureRadcomVarSpansLipAt`](lean/Conjectures/Goldbach/BsdClosureRadcomVarSpansLipAt.lean) | 162 | 0 | `255ed8b48` |
| 246 | Global Langlands Reciprocity & Functoriality | [`ProjectiveTrialityTraceIntersection`](lean/Conjectures/LanglandsBridges/ProjectiveTrialityTraceIntersection.lean) | 159 | 0 | `3c3c1b944` |
| 247 | Goldbach | [`Hpz49sRatio`](lean/Conjectures/Goldbach/Hpz49sRatio.lean) | 158 | 0 | `a4da996e3` |
| 248 | Global Langlands Reciprocity & Functoriality | [`PinnedReturnRegularClosure`](lean/Conjectures/LanglandsBridges/PinnedReturnRegularClosure.lean) | 158 | 0 | `90c447cf2` |
| 249 | Goldbach | [`ExplorepFSquarePoleResidue`](lean/Conjectures/Goldbach/ExplorepFSquarePoleResidue.lean) | 157 | 0 | `5ad661736` |
| 250 | Erdős | [`Hgt2TwoClassPacking`](lean/Conjectures/Erdos/Hgt2TwoClassPacking.lean) | 156 | 0 | `6ccfe8254` |
| 251 | EDGE-Public Research Projects | [`HcNilpotentFourierTransposeStabilization`](lean/Conjectures/EdgePublic/HcNilpotentFourierTransposeStabilization.lean) | 155 | 0 | `532b181bf` |
| 252 | BSD | [`ShaAvStarEuclideanThales`](lean/Conjectures/Bsd/ShaAvStarEuclideanThales.lean) | 154 | 3 | `390010602` |
| 253 | Jihao Liu · liuxiv Formalization | [`ExceptionalWeylPrimitiveOrders`](lean/Conjectures/Liuxiv/ExceptionalWeylPrimitiveOrders.lean) | 154 | 0 | `01879dc80` |
| 254 | Erdős | [`Hgt2PartialClassMatching`](lean/Conjectures/Erdos/Hgt2PartialClassMatching.lean) | 153 | 0 | `4f95279a0` |
| 255 | Sample Compression | [`LabeledDiscountDuality`](lean/Conjectures/SampleCompression/LabeledDiscountDuality.lean) | 152 | 0 | `1826ce7da` |
| 256 | Erdős | [`SmoothTriplesShortLagWindow`](lean/Conjectures/Erdos/SmoothTriplesShortLagWindow.lean) | 150 | 0 | `ca154c3eb` |
| 257 | Goldbach | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` |
| 258 | Global Langlands Reciprocity & Functoriality | [`SquareDetectionInSixthPowerFrames`](lean/Conjectures/LanglandsBridges/SquareDetectionInSixthPowerFrames.lean) | 149 | 0 | `a07497391` |
| 259 | Erdős | [`Hgt2FixedTableAvoidance`](lean/Conjectures/Erdos/Hgt2FixedTableAvoidance.lean) | 147 | 0 | `949b3eb60` |
| 260 | Erdős | [`Hgt2WalshSliceMass`](lean/Conjectures/Erdos/Hgt2WalshSliceMass.lean) | 147 | 0 | `306ca267b` |
| 261 | EDGE-Public Research Projects | [`HcCompactDirectionsNecessaryCriterion`](lean/Conjectures/EdgePublic/HcCompactDirectionsNecessaryCriterion.lean) | 147 | 0 | `06f52f8db` |
| 262 | BSD | [`ClosureShaArchTheory`](lean/Conjectures/Bsd/ClosureShaArchTheory.lean) | 146 | 1 | `3d2e881b1` |
| 263 | Goldbach | [`LiLiuLiftedOddSplit`](lean/Conjectures/Goldbach/LiLiuLiftedOddSplit.lean) | 146 | 1 | `2adf136fa` |
| 264 | Global Langlands Reciprocity & Functoriality | [`PrincipalSectorAtLevel`](lean/Conjectures/LanglandsBridges/PrincipalSectorAtLevel.lean) | 145 | 0 | `3c1da8030` |
| 265 | Global Langlands Reciprocity & Functoriality | [`RelativeCriticalFunctionObstruction`](lean/Conjectures/LanglandsBridges/RelativeCriticalFunctionObstruction.lean) | 144 | 0 | `86de9a250` |
| 266 | BSD | [`ShaAvArenaEdgeVariance`](lean/Conjectures/Bsd/ShaAvArenaEdgeVariance.lean) | 143 | 3 | `887475a1c` |
| 267 | Goldbach | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` |
| 268 | Goldbach | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` |
| 269 | Generalized Ramanujan | [`NilpotentDoubleTrace`](lean/Conjectures/GeneralizedRamanujan/NilpotentDoubleTrace.lean) | 139 | 0 | `92294263d` |
| 270 | Global Langlands Reciprocity & Functoriality | [`NormalizedAbelOriginModel`](lean/Conjectures/LanglandsBridges/NormalizedAbelOriginModel.lean) | 139 | 0 | `2509d6fa6` |
| 271 | Goldbach | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` |
| 272 | Goldbach | [`Cond2BinomialWindow`](lean/Conjectures/Goldbach/Cond2BinomialWindow.lean) | 137 | 0 | `f6052a73c` |
| 273 | Goldbach | [`Cond2NewtonLayers`](lean/Conjectures/Goldbach/Cond2NewtonLayers.lean) | 137 | 0 | `fb83dbdfe` |
| 274 | Global Langlands Reciprocity & Functoriality | [`CommonMinorSpecialization`](lean/Conjectures/LanglandsBridges/CommonMinorSpecialization.lean) | 137 | 0 | `f9405935e` |
| 275 | Global Langlands Reciprocity & Functoriality | [`VerticalFourAxisTraceCriterion`](lean/Conjectures/LanglandsBridges/VerticalFourAxisTraceCriterion.lean) | 137 | 0 | `8d47897f6` |
| 276 | BSD | [`ClosureErDownFinishHwTests`](lean/Conjectures/Bsd/ClosureErDownFinishHwTests.lean) | 136 | 1 | `fabea3aaa` |
| 277 | BSD | [`ClosureHwEnSysIntegral`](lean/Conjectures/Bsd/ClosureHwEnSysIntegral.lean) | 136 | 1 | `978846604` |
| 278 | BSD | [`ClosureShaAssemblyImpossible`](lean/Conjectures/Bsd/ClosureShaAssemblyImpossible.lean) | 135 | 1 | `5ae328483` |
| 279 | 3n+1 (Collatz) | [`ArcPrefixCapacity`](lean/Conjectures/Collatz/ArcPrefixCapacity.lean) | 135 | 0 | `fa800ad3d` |
| 280 | Jihao Liu · liuxiv Formalization | [`CurveScatteringSimpleResidue`](lean/Conjectures/Liuxiv/CurveScatteringSimpleResidue.lean) | 135 | 0 | `68d503df8` |
| 281 | Erdős | [`Hgt2ThirdCluster`](lean/Conjectures/Erdos/Hgt2ThirdCluster.lean) | 134 | 0 | `a622e30af` |
| 282 | BSD | [`ClosureVmarkSeedReduction`](lean/Conjectures/Bsd/ClosureVmarkSeedReduction.lean) | 134 | 1 | `bb5196e59` |
| 283 | Global Langlands Reciprocity & Functoriality | [`InertUnitDescent`](lean/Conjectures/LanglandsBridges/InertUnitDescent.lean) | 134 | 0 | `6289de032` |
| 284 | BSD (refutation) | [`Refute12f19224c73147ad541fba2b`](lean/Conjectures/Cuts/Refute12f19224c73147ad541fba2b.lean) | 132 | 1 | `f7d4c98ca` |
| 285 | Erdős | [`Hgt2SwitchCorrelation`](lean/Conjectures/Erdos/Hgt2SwitchCorrelation.lean) | 131 | 0 | `086e218e7` |
| 286 | Erdős | [`Hgt2SharedCoordinates`](lean/Conjectures/Erdos/Hgt2SharedCoordinates.lean) | 130 | 0 | `a9c0938f9` |
| 287 | Goldbach | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` |
| 288 | Perfect one-factorization of K₆₄ | [`K28PerfectOneFactorization`](lean/Conjectures/PerfectFactorsSixtyFour/K28PerfectOneFactorization.lean) | 129 | 0 | `d28313333` |
| 289 | Erdős | [`E1191QuadraticResiduePacking`](lean/Conjectures/Erdos/E1191QuadraticResiduePacking.lean) | 128 | 0 | `6caf5a38d` |
| 290 | Goldbach | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` |
| 291 | BSD | [`ClosureHwClutchAllocationScores`](lean/Conjectures/Bsd/ClosureHwClutchAllocationScores.lean) | 127 | 2 | `c1b6801de` |
| 292 | BSD | [`LowerWavebMixCompareBeamV2`](lean/Conjectures/Bsd/LowerWavebMixCompareBeamV2.lean) | 124 | 1 | `0248ebb32` |
| 293 | Erdős | [`SidonExactExtensionStateForAFullWindow`](lean/Conjectures/Erdos/SidonExactExtensionStateForAFullWindow.lean) | 123 | 0 | `0f73f0e86` |
| 294 | Goldbach (refutation) | [`Refuteea5b8db6a9abddd7f52a862a`](lean/Conjectures/Cuts/Refuteea5b8db6a9abddd7f52a862a.lean) | 123 | 0 | `8a723a94c` |
| 295 | Erdős | [`Hgt2TripleLaw`](lean/Conjectures/Erdos/Hgt2TripleLaw.lean) | 123 | 0 | `0e5c94ed1` |
| 296 | Goldbach | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` |
| 297 | Goldbach | [`Hpz75aSplit`](lean/Conjectures/Goldbach/Hpz75aSplit.lean) | 122 | 0 | `8555db995` |
| 298 | BSD | [`ClosureErCouponsAndChoreo`](lean/Conjectures/Bsd/ClosureErCouponsAndChoreo.lean) | 122 | 1 | `223ae3cec` |
| 299 | MOLS(10) | [`S4ArrayIsotopyInvariance`](lean/Conjectures/MolsTen/S4ArrayIsotopyInvariance.lean) | 121 | 0 | `a45c8c6be` |
| 300 | Erdős | [`Hgt2CrossEnergy`](lean/Conjectures/Erdos/Hgt2CrossEnergy.lean) | 121 | 0 | `061d92e91` |
| 301 | BSD | [`WavefC09EnergyTransfer`](lean/Conjectures/Bsd/WavefC09EnergyTransfer.lean) | 121 | 1 | `6ef729feb` |
| 302 | Global Langlands Reciprocity & Functoriality | [`V213Part4CoherentProjectiveProjection`](lean/Conjectures/LanglandsBridges/V213Part4CoherentProjectiveProjection.lean) | 121 | 0 | `530d48a98` |
| 303 | BSD | [`ShaAvStarEuclideanBessel`](lean/Conjectures/Bsd/ShaAvStarEuclideanBessel.lean) | 120 | 3 | `76de2957e` |
| 304 | BSD | [`ClosureHwStepAggregationCauchy`](lean/Conjectures/Bsd/ClosureHwStepAggregationCauchy.lean) | 119 | 1 | `0045d9be7` |
| 305 | EDGE-Public Research Projects | [`TothKilledPropagation`](lean/Conjectures/EdgePublic/TothKilledPropagation.lean) | 119 | 0 | `507f500c3` |
| 306 | BSD | [`ClosureHwGearGainBracketUpper`](lean/Conjectures/Bsd/ClosureHwGearGainBracketUpper.lean) | 118 | 2 | `4d897c57f` |
| 307 | Center Manuscripts | [`HqqIntervalProjection`](lean/Conjectures/CenterManuscripts/HqqIntervalProjection.lean) | 118 | 0 | `4bc8815e7` |
| 308 | Generalized Ramanujan | [`GenericLocalAssembly`](lean/Conjectures/GeneralizedRamanujan/GenericLocalAssembly.lean) | 118 | 0 | `d325cd1c3` |
| 309 | Steiner System S(4,5,21) | [`TricosadMarigoldResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/TricosadMarigoldResidualCertificate.lean) | 118 | 0 | `3ddb78b91` |
| 310 | Global Langlands Reciprocity & Functoriality | [`UniformCyclicCharacterTest`](lean/Conjectures/LanglandsBridges/UniformCyclicCharacterTest.lean) | 118 | 0 | `92c8e3d17` |
| 311 | BSD | [`ClosureErVfProducerRun`](lean/Conjectures/Bsd/ClosureErVfProducerRun.lean) | 117 | 1 | `430497f67` |
| 312 | BSD | [`BridgeUpperRankUpperRational`](lean/Conjectures/Bsd/BridgeUpperRankUpperRational.lean) | 117 | 6 | `3d2372385` |
| 313 | Goldbach | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` |
| 314 | MOLS(10) | [`S4BcReindexingBridge`](lean/Conjectures/MolsTen/S4BcReindexingBridge.lean) | 116 | 0 | `399b7e44e` |
| 315 | Center Manuscripts | [`CuspSquareCoefficients`](lean/Conjectures/CenterManuscripts/CuspSquareCoefficients.lean) | 116 | 0 | `d02ddb810` |
| 316 | Global Langlands Reciprocity & Functoriality | [`HorizontalNilpotentComponentExclusion`](lean/Conjectures/LanglandsBridges/HorizontalNilpotentComponentExclusion.lean) | 116 | 0 | `7ce7a5dae` |
| 317 | MOLS(10) | [`S4Order4LatinDichotomy`](lean/Conjectures/MolsTen/S4Order4LatinDichotomy.lean) | 115 | 0 | `bca427a00` |
| 318 | 3n+1 (Collatz) | [`ArcSquareFrequency`](lean/Conjectures/Collatz/ArcSquareFrequency.lean) | 114 | 0 | `0da34c6b3` |
| 319 | MOLS(10) | [`UuBranchEliminator`](lean/Conjectures/MolsTen/UuBranchEliminator.lean) | 112 | 3 | `65e15fd86` |
| 320 | 3n+1 (Collatz) | [`ArcCeilingCount`](lean/Conjectures/Collatz/ArcCeilingCount.lean) | 112 | 0 | `e4676f226` |
| 321 | Global Langlands Reciprocity & Functoriality | [`IteratedPureStepGradedRetract`](lean/Conjectures/LanglandsBridges/IteratedPureStepGradedRetract.lean) | 111 | 0 | `229fdb006` |
| 322 | BSD | [`ClosureLabelDoobPredictableQvApi`](lean/Conjectures/Bsd/ClosureLabelDoobPredictableQvApi.lean) | 109 | 3 | `d5cea7adc` |
| 323 | BSD | [`ClosureHwLegalStepPlanckOscillatorMalusDiagonalCharge`](lean/Conjectures/Bsd/ClosureHwLegalStepPlanckOscillatorMalusDiagonalCharge.lean) | 109 | 0 | `c409a6e8f` |
| 324 | Goldbach | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` |
| 325 | Steiner System S(4,5,21) | [`HeptadecadMapleResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HeptadecadMapleResidualCertificate.lean) | 108 | 0 | `7d6f01134` |
| 326 | Generalized Ramanujan | [`UniformCuspSupport`](lean/Conjectures/GeneralizedRamanujan/UniformCuspSupport.lean) | 108 | 1 | `eddb28da8` |
| 327 | Global Langlands Reciprocity & Functoriality | [`DanusClockShiftCentralizer`](lean/Conjectures/LanglandsBridges/DanusClockShiftCentralizer.lean) | 108 | 0 | `738e7ba89` |
| 328 | MOLS(10) | [`S4CyclicVxExclusion`](lean/Conjectures/MolsTen/S4CyclicVxExclusion.lean) | 107 | 0 | `227e382aa` |
| 329 | MOLS(10) | [`S4UnmarkedLevelTwoFar`](lean/Conjectures/MolsTen/S4UnmarkedLevelTwoFar.lean) | 107 | 0 | `4e7604514` |
| 330 | BSD | [`ClosureBook2PageTransportTheory`](lean/Conjectures/Bsd/ClosureBook2PageTransportTheory.lean) | 107 | 1 | `2441023bd` |
| 331 | Global Langlands Reciprocity & Functoriality | [`ValuationSeparation`](lean/Conjectures/LanglandsBridges/ValuationSeparation.lean) | 107 | 0 | `77166249b` |
| 332 | 3n+1 (Collatz) | [`ArcAssembly`](lean/Conjectures/Collatz/ArcAssembly.lean) | 105 | 0 | `438f348b0` |
| 333 | Global Langlands Reciprocity & Functoriality | [`GysinOriginScalarCoaction`](lean/Conjectures/LanglandsBridges/GysinOriginScalarCoaction.lean) | 105 | 0 | `f4b7b3ec1` |
| 334 | Global Langlands Reciprocity & Functoriality | [`E7DisjointPairSimultaneousReturns`](lean/Conjectures/LanglandsBridges/E7DisjointPairSimultaneousReturns.lean) | 105 | 0 | `5a22f646f` |
| 335 | BSD | [`ClosureLabelEmVariationalApi`](lean/Conjectures/Bsd/ClosureLabelEmVariationalApi.lean) | 104 | 3 | `4f3f96b56` |
| 336 | Global Langlands Reciprocity & Functoriality | [`FrobeniusJoinComponents`](lean/Conjectures/LanglandsBridges/FrobeniusJoinComponents.lean) | 104 | 0 | `417a993d7` |
| 337 | Erdős | [`Hgt2ParallelLabels`](lean/Conjectures/Erdos/Hgt2ParallelLabels.lean) | 103 | 0 | `57ad94911` |
| 338 | Goldbach | [`Cond2SubsetVariance`](lean/Conjectures/Goldbach/Cond2SubsetVariance.lean) | 103 | 0 | `df71226fe` |
| 339 | Goldbach | [`BlueHeckeFiberLongCertificate`](lean/Conjectures/Goldbach/BlueHeckeFiberLongCertificate.lean) | 103 | 0 | `5d901f5da` |
| 340 | Global Langlands Reciprocity & Functoriality | [`TypeAProjectiveCommutant`](lean/Conjectures/LanglandsBridges/TypeAProjectiveCommutant.lean) | 103 | 0 | `84fb205ac` |
| 341 | Global Langlands Reciprocity & Functoriality | [`DeterminantTensorRetract`](lean/Conjectures/LanglandsBridges/DeterminantTensorRetract.lean) | 102 | 0 | `beb754b16` |
| 342 | Global Langlands Reciprocity & Functoriality | [`DanusOrthogonalCuspSection`](lean/Conjectures/LanglandsBridges/DanusOrthogonalCuspSection.lean) | 102 | 0 | `4f306da66` |
| 343 | Global Langlands Reciprocity & Functoriality | [`DanusMiddleFlagBranchCount`](lean/Conjectures/LanglandsBridges/DanusMiddleFlagBranchCount.lean) | 102 | 0 | `21aea8efa` |
| 344 | Steiner System S(4,5,21) | [`HenicosadAmberResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HenicosadAmberResidualCertificate.lean) | 101 | 0 | `c1775f6e4` |
| 345 | Jihao Liu · liuxiv Formalization | [`Oai158RestrictedJordan`](lean/Conjectures/Liuxiv/Oai158RestrictedJordan.lean) | 100 | 0 | `14894954e` |
| 346 | Steiner System S(4,5,21) | [`HexadPairedExclusionCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HexadPairedExclusionCertificate.lean) | 100 | 0 | `71d365057` |
| 347 | Global Langlands Reciprocity & Functoriality | [`LatticeTestSpan`](lean/Conjectures/LanglandsBridges/LatticeTestSpan.lean) | 100 | 0 | `0994f4aee` |
| 348 | BSD | [`LowerP277C06StageGlue`](lean/Conjectures/Bsd/LowerP277C06StageGlue.lean) | 99 | 3 | `3ccbca8d1` |
| 349 | 3n+1 (Collatz) | [`ImageFirstHitPhase`](lean/Conjectures/Collatz/ImageFirstHitPhase.lean) | 99 | 0 | `99b2689c9` |
| 350 | Global Langlands Reciprocity & Functoriality | [`InertMiddleUnipotentFibres`](lean/Conjectures/LanglandsBridges/InertMiddleUnipotentFibres.lean) | 99 | 0 | `8fca26706` |
| 351 | BSD | [`PortLeadingExistenceOfLfunctionOrderNumberField`](lean/Conjectures/Bsd/PortLeadingExistenceOfLfunctionOrderNumberField.lean) | 98 | 0 | `0a16483cc` |
| 352 | Goldbach | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` |
| 353 | Goldbach | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` |
| 354 | Erdős | [`E66IntervalExceptionBudget`](lean/Conjectures/Erdos/E66IntervalExceptionBudget.lean) | 97 | 0 | `c2b71de37` |
| 355 | MOLS(10) | [`S4IndexedFarTraceLaw`](lean/Conjectures/MolsTen/S4IndexedFarTraceLaw.lean) | 97 | 0 | `ee4efb967` |
| 356 | BSD | [`ClosureLabelBranchingProcessApi`](lean/Conjectures/Bsd/ClosureLabelBranchingProcessApi.lean) | 97 | 3 | `1e03865a8` |
| 357 | Global Langlands Reciprocity & Functoriality | [`SquareCriticalHyperplaneUniformVanishing`](lean/Conjectures/LanglandsBridges/SquareCriticalHyperplaneUniformVanishing.lean) | 97 | 0 | `69d1933da` |
| 358 | Global Langlands Reciprocity & Functoriality | [`DanusContactOpenCoordinate`](lean/Conjectures/LanglandsBridges/DanusContactOpenCoordinate.lean) | 97 | 0 | `e85349632` |
| 359 | Goldbach | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` |
| 360 | Jihao Liu · liuxiv Formalization | [`SignedWeylScatteringCocycle`](lean/Conjectures/Liuxiv/SignedWeylScatteringCocycle.lean) | 96 | 0 | `8b29a463d` |
| 361 | Goldbach | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` |
| 362 | Goldbach | [`Cond2MarkedTail`](lean/Conjectures/Goldbach/Cond2MarkedTail.lean) | 95 | 0 | `db2bc01ba` |
| 363 | Goldbach | [`RoughS0HalfEnergyZeroConvolutionAdversaryCore`](lean/Conjectures/Goldbach/RoughS0HalfEnergyZeroConvolutionAdversaryCore.lean) | 95 | 0 | `517894d4a` |
| 364 | Open Problems from Research Papers | [`MarkelDistinctProductOnePairCountEvenGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctProductOnePairCountEvenGeSix.lean) | 95 | 0 | `abb21a0d8` |
| 365 | Steiner System S(4,5,21) | [`QuadStepModeComplementResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/QuadStepModeComplementResidualCertificate.lean) | 95 | 0 | `3c1ad9ad8` |
| 366 | Global Langlands Reciprocity & Functoriality | [`DanusF4FlagChartOverlap`](lean/Conjectures/LanglandsBridges/DanusF4FlagChartOverlap.lean) | 95 | 0 | `41f35d291` |
| 367 | Goldbach | [`PortWangSquarefreeOccupationFactorialCount`](lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) | 94 | 0 | `4b7de3ff8` |
| 368 | Erdős | [`Hgt2LayerKraft`](lean/Conjectures/Erdos/Hgt2LayerKraft.lean) | 94 | 0 | `08646babc` |
| 369 | BSD | [`ClosureVmarkCopairApi`](lean/Conjectures/Bsd/ClosureVmarkCopairApi.lean) | 94 | 1 | `100c43021` |
| 370 | Global Langlands Reciprocity & Functoriality | [`DanusAdjointE7DominantInterval`](lean/Conjectures/LanglandsBridges/DanusAdjointE7DominantInterval.lean) | 94 | 0 | `78041410c` |
| 371 | BSD | [`LowerWavebMixSupportAlignV2`](lean/Conjectures/Bsd/LowerWavebMixSupportAlignV2.lean) | 93 | 1 | `d7beb04f4` |
| 372 | Steiner System S(4,5,21) | [`NamedQuintupleCrossAnchorCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/NamedQuintupleCrossAnchorCertificate.lean) | 93 | 0 | `0b6323143` |
| 373 | BSD | [`WaveeP347ChartFoldReflDelta`](lean/Conjectures/Bsd/WaveeP347ChartFoldReflDelta.lean) | 92 | 4 | `b34df49e5` |
| 374 | Global Langlands Reciprocity & Functoriality | [`DanusMinusculeHeightPlane`](lean/Conjectures/LanglandsBridges/DanusMinusculeHeightPlane.lean) | 92 | 0 | `e6b0036d4` |
| 375 | EDGE-Public Research Projects | [`HcCompoundMinorUltrametricBound`](lean/Conjectures/EdgePublic/HcCompoundMinorUltrametricBound.lean) | 92 | 0 | `e8af30276` |
| 376 | BSD | [`PortWeakLeadingShaNumberField`](lean/Conjectures/Bsd/PortWeakLeadingShaNumberField.lean) | 91 | 0 | `5ba3e368d` |
| 377 | Goldbach | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` |
| 378 | BSD | [`ClosureRcSqSweepEuler`](lean/Conjectures/Bsd/ClosureRcSqSweepEuler.lean) | 90 | 1 | `fbbc16f62` |
| 379 | MOLS(10) | [`ThirdTwentyThirdSixtyFirstMomentSixPairRigidityCertificate`](lean/Conjectures/MolsTen/ThirdTwentyThirdSixtyFirstMomentSixPairRigidityCertificate.lean) | 90 | 0 | `595981e2f` |
| 380 | Steiner System S(4,5,21) | [`FiveAvoidanceEvenResidualSqueezeCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/FiveAvoidanceEvenResidualSqueezeCertificate.lean) | 89 | 0 | `78af79518` |
| 381 | Generalized Ramanujan | [`ProfiniteDegreeNormalization`](lean/Conjectures/GeneralizedRamanujan/ProfiniteDegreeNormalization.lean) | 89 | 0 | `0957e6c59` |
| 382 | Global Langlands Reciprocity & Functoriality | [`DanusPeriodicBlockPrefix`](lean/Conjectures/LanglandsBridges/DanusPeriodicBlockPrefix.lean) | 89 | 0 | `8d54e6eec` |
| 383 | Global Langlands Reciprocity & Functoriality | [`DanusRibbonLeadingWeight`](lean/Conjectures/LanglandsBridges/DanusRibbonLeadingWeight.lean) | 89 | 0 | `354c81e0a` |
| 384 | Goldbach | [`CenteredTriangleVonmangoldtExpansion`](lean/Conjectures/Goldbach/CenteredTriangleVonmangoldtExpansion.lean) | 89 | 0 | `1bafad896` |
| 385 | Erdős | [`Hgt2MarkedDerivative`](lean/Conjectures/Erdos/Hgt2MarkedDerivative.lean) | 88 | 0 | `f842fa5a8` |
| 386 | BSD | [`ClosureErBalletPerformanceOfRun`](lean/Conjectures/Bsd/ClosureErBalletPerformanceOfRun.lean) | 88 | 1 | `be13c3972` |
| 387 | Open Problems from Research Papers | [`MarkelDistinctNonInvolutionCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctNonInvolutionCountOddGeThree.lean) | 88 | 0 | `3b35541f4` |
| 388 | Global Langlands Reciprocity & Functoriality | [`DanusOrbitGluingSupport`](lean/Conjectures/LanglandsBridges/DanusOrbitGluingSupport.lean) | 88 | 0 | `22a325364` |
| 389 | Global Langlands Reciprocity & Functoriality | [`DanusPermutationAugmentationSimple`](lean/Conjectures/LanglandsBridges/DanusPermutationAugmentationSimple.lean) | 88 | 0 | `8d4db59ad` |
| 390 | Global Langlands Reciprocity & Functoriality | [`DanusPoleJetAnnihilator`](lean/Conjectures/LanglandsBridges/DanusPoleJetAnnihilator.lean) | 87 | 0 | `510cebed7` |
| 391 | Goldbach | [`PortRestoreSmallPrimeChains`](lean/Conjectures/Goldbach/PortRestoreSmallPrimeChains.lean) | 86 | 0 | `00253619b` |
| 392 | Goldbach | [`JointshiftRoughFactorCount`](lean/Conjectures/Goldbach/JointshiftRoughFactorCount.lean) | 86 | 0 | `27923c637` |
| 393 | Global Langlands Reciprocity & Functoriality | [`DanusE6IntermediateCoroots`](lean/Conjectures/LanglandsBridges/DanusE6IntermediateCoroots.lean) | 86 | 0 | `3792008ef` |
| 394 | BSD | [`ClosureShaActivationTheory`](lean/Conjectures/Bsd/ClosureShaActivationTheory.lean) | 85 | 1 | `f5fe3f60d` |
| 395 | Goldbach | [`AtgBoundedVaughanTransfer`](lean/Conjectures/Goldbach/AtgBoundedVaughanTransfer.lean) | 85 | 1 | `3d8790e98` |
| 396 | Open Problems from Research Papers | [`MarkelDistinctNonidentityCountOddGeFive`](lean/Conjectures/PaperProblems/MarkelDistinctNonidentityCountOddGeFive.lean) | 85 | 0 | `536750398` |
| 397 | Steiner System S(4,5,21) | [`QuadModeMixedResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/QuadModeMixedResidualCertificate.lean) | 85 | 0 | `1e93e0a25` |
| 398 | Generalized Ramanujan | [`AdmissibleCommutant`](lean/Conjectures/GeneralizedRamanujan/AdmissibleCommutant.lean) | 85 | 1 | `9116a9d74` |
| 399 | Goldbach | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` |
| 400 | Goldbach | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` |
| 401 | BSD | [`ClosureMegaEndpointSlope`](lean/Conjectures/Bsd/ClosureMegaEndpointSlope.lean) | 84 | 1 | `593742a1f` |
| 402 | BSD | [`ClosureHwGaussianStripRewardClipcov`](lean/Conjectures/Bsd/ClosureHwGaussianStripRewardClipcov.lean) | 84 | 2 | `47a1c91c7` |
| 403 | Generalized Ramanujan | [`CentralWeilIntertwiner`](lean/Conjectures/GeneralizedRamanujan/CentralWeilIntertwiner.lean) | 84 | 2 | `3e9201749` |
| 404 | Caccetta–Häggkvist Conjecture | [`ForcedReturnDichotomy`](lean/Conjectures/CaccettaHaggkvist/ForcedReturnDichotomy.lean) | 84 | 0 | `35dfdb000` |
| 405 | Global Langlands Reciprocity & Functoriality | [`DanusExcursionWeightedTranspose`](lean/Conjectures/LanglandsBridges/DanusExcursionWeightedTranspose.lean) | 84 | 0 | `01452d324` |
| 406 | Goldbach | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` |
| 407 | BSD | [`PortLeadingShaNumberFieldReal`](lean/Conjectures/Bsd/PortLeadingShaNumberFieldReal.lean) | 83 | 0 | `20ed858af` |
| 408 | Global Langlands Reciprocity & Functoriality | [`MixedPositionClosedRecovery`](lean/Conjectures/LanglandsBridges/MixedPositionClosedRecovery.lean) | 83 | 0 | `4ea1b0bc2` |
| 409 | Global Langlands Reciprocity & Functoriality | [`DanusPositiveGysinDefect`](lean/Conjectures/LanglandsBridges/DanusPositiveGysinDefect.lean) | 83 | 0 | `1eaad72f1` |
| 410 | 5-Flow | [`PortOddnessSixCyclicEightOfSix`](lean/Conjectures/FiveFlow/PortOddnessSixCyclicEightOfSix.lean) | 82 | 0 | `eb2ea6caa` |
| 411 | Goldbach | [`Cond2RowPaths`](lean/Conjectures/Goldbach/Cond2RowPaths.lean) | 81 | 0 | `18d393985` |
| 412 | Generalized Ramanujan | [`AffineValuationClassification`](lean/Conjectures/GeneralizedRamanujan/AffineValuationClassification.lean) | 81 | 0 | `aef8cf9fc` |
| 413 | Global Langlands Reciprocity & Functoriality | [`GoldmanVerticalRank`](lean/Conjectures/LanglandsBridges/GoldmanVerticalRank.lean) | 81 | 0 | `c8651d2e3` |
| 414 | Global Langlands Reciprocity & Functoriality | [`DanusCubicPrincipalParts`](lean/Conjectures/LanglandsBridges/DanusCubicPrincipalParts.lean) | 81 | 0 | `707a27ad5` |
| 415 | Global Langlands Reciprocity & Functoriality | [`DanusFiniteWeilExtension`](lean/Conjectures/LanglandsBridges/DanusFiniteWeilExtension.lean) | 80 | 0 | `b03c4aad3` |
| 416 | Global Langlands Reciprocity & Functoriality | [`DanusCubicCentroidCommutation`](lean/Conjectures/LanglandsBridges/DanusCubicCentroidCommutation.lean) | 80 | 0 | `27786c487` |
| 417 | Open Problems from Research Papers | [`MarkelDistinctOrderNeTwoCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctOrderNeTwoCountOddGeThree.lean) | 79 | 0 | `75b9fd141` |
| 418 | EDGE-Public Research Projects | [`TothReturnEnergyAbsorption`](lean/Conjectures/EdgePublic/TothReturnEnergyAbsorption.lean) | 79 | 0 | `ec4c6dcb6` |
| 419 | Steiner System S(4,5,21) | [`BlockProfile`](lean/Conjectures/SteinerFourFiveTwentyOne/BlockProfile.lean) | 79 | 0 | `50f836467` |
| 420 | Global Langlands Reciprocity & Functoriality | [`DanusLogarithmicGaugeElimination`](lean/Conjectures/LanglandsBridges/DanusLogarithmicGaugeElimination.lean) | 79 | 0 | `d485fb3b7` |
| 421 | Global Langlands Reciprocity & Functoriality | [`DanusOrderedMonicExpansion`](lean/Conjectures/LanglandsBridges/DanusOrderedMonicExpansion.lean) | 79 | 0 | `92796e858` |
| 422 | BSD | [`ClosureC13Stage`](lean/Conjectures/Bsd/ClosureC13Stage.lean) | 78 | 1 | `1efb20be8` |
| 423 | Center Manuscripts | [`SexticNormObstruction`](lean/Conjectures/CenterManuscripts/SexticNormObstruction.lean) | 78 | 0 | `7a3ce8769` |
| 424 | Goldbach | [`AtgGramCorrection`](lean/Conjectures/Goldbach/AtgGramCorrection.lean) | 78 | 0 | `3b3c89a50` |
| 425 | BSD | [`WaveeP347OrientationAlign`](lean/Conjectures/Bsd/WaveeP347OrientationAlign.lean) | 78 | 4 | `03ab7ccda` |
| 426 | Center Manuscripts | [`HqqContactDivisibility`](lean/Conjectures/CenterManuscripts/HqqContactDivisibility.lean) | 78 | 0 | `7ba3299af` |
| 427 | Steiner System S(4,5,21) | [`TripleResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/TripleResidualCertificate.lean) | 78 | 0 | `2352429fe` |
| 428 | Global Langlands Reciprocity & Functoriality | [`E7MovingCartanLineOccurrence`](lean/Conjectures/LanglandsBridges/E7MovingCartanLineOccurrence.lean) | 78 | 0 | `0e60f0bb2` |
| 429 | Global Langlands Reciprocity & Functoriality | [`DanusBalancedCubicMonomials`](lean/Conjectures/LanglandsBridges/DanusBalancedCubicMonomials.lean) | 78 | 0 | `63070db82` |
| 430 | Global Langlands Reciprocity & Functoriality | [`DanusDihedralHyperspecialTwist`](lean/Conjectures/LanglandsBridges/DanusDihedralHyperspecialTwist.lean) | 78 | 0 | `7d78cc817` |
| 431 | Global Langlands Reciprocity & Functoriality | [`DanusComplementaryAxisWords`](lean/Conjectures/LanglandsBridges/DanusComplementaryAxisWords.lean) | 78 | 0 | `0a7dc8b09` |
| 432 | Center Manuscripts | [`IntegralChartPoleWitness`](lean/Conjectures/CenterManuscripts/IntegralChartPoleWitness.lean) | 77 | 0 | `a6c294c99` |
| 433 | Goldbach | [`AtgSpikeDirection`](lean/Conjectures/Goldbach/AtgSpikeDirection.lean) | 77 | 0 | `b19e629d8` |
| 434 | BSD | [`ShaAvStarValComapTpow`](lean/Conjectures/Bsd/ShaAvStarValComapTpow.lean) | 77 | 4 | `bb49c7207` |
| 435 | Goldbach | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` |
| 436 | Center Manuscripts | [`PrimeProductFactors`](lean/Conjectures/CenterManuscripts/PrimeProductFactors.lean) | 76 | 0 | `da20242e2` |
| 437 | MOLS(10) | [`EventownBound`](lean/Conjectures/MolsTen/EventownBound.lean) | 76 | 0 | `fc3030ba9` |
| 438 | BSD | [`ClosureLabelMm1BirthDeathApi`](lean/Conjectures/Bsd/ClosureLabelMm1BirthDeathApi.lean) | 76 | 3 | `f4d630877` |
| 439 | BSD | [`ClosureLabelEntropyRateMarkovApi`](lean/Conjectures/Bsd/ClosureLabelEntropyRateMarkovApi.lean) | 76 | 3 | `9312e7de3` |
| 440 | Goldbach | [`RoughShiftSidonOverlapBound`](lean/Conjectures/Goldbach/RoughShiftSidonOverlapBound.lean) | 76 | 0 | `fe93fb84b` |
| 441 | MOLS(10) | [`CobaltWillowCertificate`](lean/Conjectures/MolsTen/CobaltWillowCertificate.lean) | 76 | 0 | `51e9f2865` |
| 442 | BSD (refutation) | [`Refute07b41162db335725683e28cb`](lean/Conjectures/Cuts/Refute07b41162db335725683e28cb.lean) | 75 | 1 | `7cffbc64a` |
| 443 | Goldbach | [`AtgRoughPrimePowers`](lean/Conjectures/Goldbach/AtgRoughPrimePowers.lean) | 75 | 0 | `5d2b8e4c7` |
| 444 | MOLS(10) | [`IndigoPavilionCertificate`](lean/Conjectures/MolsTen/IndigoPavilionCertificate.lean) | 75 | 0 | `4b4886b5c` |
| 445 | Global Langlands Reciprocity & Functoriality | [`DanusConnectedFramingOrbit`](lean/Conjectures/LanglandsBridges/DanusConnectedFramingOrbit.lean) | 75 | 0 | `0777dd625` |
| 446 | BSD | [`ClosureHwLegalNoUniformCostDeltaRatio`](lean/Conjectures/Bsd/ClosureHwLegalNoUniformCostDeltaRatio.lean) | 74 | 4 | `16d46f3e1` |
| 447 | Global Langlands Reciprocity & Functoriality | [`DanusInverseWeightsCubeGap`](lean/Conjectures/LanglandsBridges/DanusInverseWeightsCubeGap.lean) | 74 | 0 | `b300b558e` |
| 448 | BSD | [`PortRankBoundsShaRational`](lean/Conjectures/Bsd/PortRankBoundsShaRational.lean) | 73 | 0 | `fac6d3b8c` |
| 449 | MOLS(10) | [`TwentiethTwentyFourthMomentTwoPairFiberRigidityCertificate`](lean/Conjectures/MolsTen/TwentiethTwentyFourthMomentTwoPairFiberRigidityCertificate.lean) | 73 | 0 | `8d05b043b` |
| 450 | Global Langlands Reciprocity & Functoriality | [`DanusSiteCochainBasisLifts`](lean/Conjectures/LanglandsBridges/DanusSiteCochainBasisLifts.lean) | 73 | 0 | `d967b4ea5` |
| 451 | Goldbach | [`ExplorepEZeroHeightCosine`](lean/Conjectures/Goldbach/ExplorepEZeroHeightCosine.lean) | 72 | 0 | `0fafbad80` |
| 452 | Goldbach | [`RedMixedMissRigidity`](lean/Conjectures/Goldbach/RedMixedMissRigidity.lean) | 72 | 1 | `28aeaf929` |
| 453 | BSD | [`ClosureErParticlePin`](lean/Conjectures/Bsd/ClosureErParticlePin.lean) | 71 | 1 | `4cb5d7d3d` |
| 454 | Global Langlands Reciprocity & Functoriality | [`DanusHistoryCoordinateFibres`](lean/Conjectures/LanglandsBridges/DanusHistoryCoordinateFibres.lean) | 71 | 0 | `8abf9366c` |
| 455 | Global Langlands Reciprocity & Functoriality | [`DanusNegativeFlagBlocks`](lean/Conjectures/LanglandsBridges/DanusNegativeFlagBlocks.lean) | 71 | 0 | `4d0d7b363` |
| 456 | Goldbach | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` |
| 457 | Erdős | [`E66PeriodicMeshBoundaryIncrement`](lean/Conjectures/Erdos/E66PeriodicMeshBoundaryIncrement.lean) | 70 | 0 | `a432d96a1` |
| 458 | BSD | [`LowerP277C07CrossingTheory`](lean/Conjectures/Bsd/LowerP277C07CrossingTheory.lean) | 69 | 3 | `6afd64a15` |
| 459 | MOLS(10) | [`LatinRectangleLastRow`](lean/Conjectures/MolsTen/LatinRectangleLastRow.lean) | 69 | 0 | `4169dec47` |
| 460 | Steiner System S(4,5,21) | [`IrregularPair`](lean/Conjectures/SteinerFourFiveTwentyOne/IrregularPair.lean) | 69 | 0 | `afe041d75` |
| 461 | Goldbach | [`BsdClosureRadcomSeedC08`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC08.lean) | 68 | 0 | `7b33c9c13` |
| 462 | Generalized Ramanujan | [`TupleGlobalConjugacy`](lean/Conjectures/GeneralizedRamanujan/TupleGlobalConjugacy.lean) | 68 | 0 | `4e21c54a2` |
| 463 | Global Langlands Reciprocity & Functoriality | [`DanusChevalleyWeightedAdjoint`](lean/Conjectures/LanglandsBridges/DanusChevalleyWeightedAdjoint.lean) | 68 | 0 | `8e50b3ead` |
| 464 | Global Langlands Reciprocity & Functoriality | [`DanusHermitianMiddleFrame`](lean/Conjectures/LanglandsBridges/DanusHermitianMiddleFrame.lean) | 68 | 0 | `dc7cf39ef` |
| 465 | Goldbach | [`Cond2WeightedVolume`](lean/Conjectures/Goldbach/Cond2WeightedVolume.lean) | 66 | 0 | `3572e5b62` |
| 466 | MOLS(10) | [`EighteenthTwentySecondMomentTwoPairFiberRigidityCertificate`](lean/Conjectures/MolsTen/EighteenthTwentySecondMomentTwoPairFiberRigidityCertificate.lean) | 66 | 0 | `04a0f552e` |
| 467 | EDGE-Public Research Projects | [`HcFiltrationCoordinateCharacterization`](lean/Conjectures/EdgePublic/HcFiltrationCoordinateCharacterization.lean) | 66 | 0 | `d03838689` |
| 468 | Global Langlands Reciprocity & Functoriality | [`DanusCentralAxisCharacterProjector`](lean/Conjectures/LanglandsBridges/DanusCentralAxisCharacterProjector.lean) | 66 | 0 | `9805f930c` |
| 469 | BSD | [`ClosureHwWinRearEnergyConvex`](lean/Conjectures/Bsd/ClosureHwWinRearEnergyConvex.lean) | 65 | 1 | `2f77f5d12` |
| 470 | Global Langlands Reciprocity & Functoriality | [`DanusE8FourthPowerSlice`](lean/Conjectures/LanglandsBridges/DanusE8FourthPowerSlice.lean) | 65 | 0 | `72f12fe9d` |
| 471 | BSD | [`ClosureC08CoreTrTrV2`](lean/Conjectures/Bsd/ClosureC08CoreTrTrV2.lean) | 64 | 2 | `9b75f7d2b` |
| 472 | BSD | [`ShaAvMxP281GlueMxTheory`](lean/Conjectures/Bsd/ShaAvMxP281GlueMxTheory.lean) | 64 | 4 | `71f6a21b4` |
| 473 | Generalized Ramanujan | [`StandardDegreeRestoration`](lean/Conjectures/GeneralizedRamanujan/StandardDegreeRestoration.lean) | 64 | 1 | `054412847` |
| 474 | Global Langlands Reciprocity & Functoriality | [`DanusContinuedResidueImage`](lean/Conjectures/LanglandsBridges/DanusContinuedResidueImage.lean) | 64 | 0 | `5026cd67d` |
| 475 | BSD | [`ClosureC08CoreTrMulV2`](lean/Conjectures/Bsd/ClosureC08CoreTrMulV2.lean) | 63 | 2 | `1dd4f4e9f` |
| 476 | BSD | [`ClosureC08CoreTrSupV2`](lean/Conjectures/Bsd/ClosureC08CoreTrSupV2.lean) | 63 | 2 | `5ae83454a` |
| 477 | MOLS(10) | [`NineteenthTwentyNinthMomentTwoPairRigidityCertificate`](lean/Conjectures/MolsTen/NineteenthTwentyNinthMomentTwoPairRigidityCertificate.lean) | 63 | 0 | `26fae536e` |
| 478 | Global Langlands Reciprocity & Functoriality | [`DanusMarkedDivisorFibre`](lean/Conjectures/LanglandsBridges/DanusMarkedDivisorFibre.lean) | 63 | 0 | `4645efba7` |
| 479 | Goldbach | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` |
| 480 | Goldbach | [`LiLiuMixedLocalSpectrum`](lean/Conjectures/Goldbach/LiLiuMixedLocalSpectrum.lean) | 62 | 0 | `4f79cd811` |
| 481 | MOLS(10) | [`CloverSlateCertificate`](lean/Conjectures/MolsTen/CloverSlateCertificate.lean) | 62 | 0 | `cd4afe75f` |
| 482 | Global Langlands Reciprocity & Functoriality | [`E8SupportedSecondaryNullReplacement`](lean/Conjectures/LanglandsBridges/E8SupportedSecondaryNullReplacement.lean) | 62 | 0 | `003f6975e` |
| 483 | Global Langlands Reciprocity & Functoriality | [`DanusAnchorSpectrumGap`](lean/Conjectures/LanglandsBridges/DanusAnchorSpectrumGap.lean) | 62 | 0 | `055e2a736` |
| 484 | Global Langlands Reciprocity & Functoriality | [`DanusGradedCyclicReduction`](lean/Conjectures/LanglandsBridges/DanusGradedCyclicReduction.lean) | 62 | 0 | `af1f40ac5` |
| 485 | Global Langlands Reciprocity & Functoriality | [`DanusStalkTruncationNilpotence`](lean/Conjectures/LanglandsBridges/DanusStalkTruncationNilpotence.lean) | 62 | 0 | `f65bc2443` |
| 486 | BSD | [`ShaAvStarMixtureEntry`](lean/Conjectures/Bsd/ShaAvStarMixtureEntry.lean) | 61 | 2 | `e4cadd719` |
| 487 | Caccetta–Häggkvist Conjecture | [`DeletionContactDichotomy`](lean/Conjectures/CaccettaHaggkvist/DeletionContactDichotomy.lean) | 61 | 0 | `9d1e233ab` |
| 488 | Global Langlands Reciprocity & Functoriality | [`DanusPrimarySandwich`](lean/Conjectures/LanglandsBridges/DanusPrimarySandwich.lean) | 61 | 0 | `7d6d11259` |
| 489 | Global Langlands Reciprocity & Functoriality | [`DanusHomothetyTracePeriods`](lean/Conjectures/LanglandsBridges/DanusHomothetyTracePeriods.lean) | 61 | 0 | `0b17bad69` |
| 490 | BSD | [`WavebC15StageAssembly`](lean/Conjectures/Bsd/WavebC15StageAssembly.lean) | 60 | 1 | `169410115` |
| 491 | BSD | [`WavebMixHmatOnsetInnerInv`](lean/Conjectures/Bsd/WavebMixHmatOnsetInnerInv.lean) | 60 | 1 | `8ccbf0056` |
| 492 | Open Problems from arXiv | [`EvenBandBlockingPairCountingSkeleton`](lean/Conjectures/ArxivProblems/EvenBandBlockingPairCountingSkeleton.lean) | 60 | 0 | `9e0705844` |
| 493 | BSD | [`PortArithmeticRankbound`](lean/Conjectures/Bsd/PortArithmeticRankbound.lean) | 60 | 0 | `833ae3259` |
| 494 | Generalized Ramanujan | [`CompactLocalIntegers`](lean/Conjectures/GeneralizedRamanujan/CompactLocalIntegers.lean) | 60 | 1 | `c73adc29a` |
| 495 | Global Langlands Reciprocity & Functoriality | [`DanusCorootEnergyKernel`](lean/Conjectures/LanglandsBridges/DanusCorootEnergyKernel.lean) | 60 | 0 | `d8a857b07` |
| 496 | Global Langlands Reciprocity & Functoriality | [`DanusAuxiliaryDualBasis`](lean/Conjectures/LanglandsBridges/DanusAuxiliaryDualBasis.lean) | 60 | 0 | `a464c5e2d` |
| 497 | Global Langlands Reciprocity & Functoriality | [`DanusPrefixJetRecords`](lean/Conjectures/LanglandsBridges/DanusPrefixJetRecords.lean) | 60 | 0 | `d17b92a0c` |
| 498 | Global Langlands Reciprocity & Functoriality | [`DanusStabilizerToralObstruction`](lean/Conjectures/LanglandsBridges/DanusStabilizerToralObstruction.lean) | 60 | 0 | `9acd842b4` |
| 499 | BSD | [`MapIsoAddatorTotal`](lean/Conjectures/Bsd/MapIsoAddatorTotal.lean) | 59 | 1 | `10a8470ad` |
| 500 | BSD | [`LowerP277C07RawThm`](lean/Conjectures/Bsd/LowerP277C07RawThm.lean) | 59 | 1 | `66c728738` |
| 501 | BSD | [`ClosureHwEllSeparationSource`](lean/Conjectures/Bsd/ClosureHwEllSeparationSource.lean) | 59 | 2 | `f0856db1d` |
| 502 | PCC/AH & Zero Analysis | [`Ig01TailBound`](lean/Conjectures/TriangleLogSaving/Ig01TailBound.lean) | 59 | 0 | `733f72428` |
| 503 | Global Langlands Reciprocity & Functoriality | [`DanusWildBlockTrace`](lean/Conjectures/LanglandsBridges/DanusWildBlockTrace.lean) | 59 | 0 | `ecbe84292` |
| 504 | Global Langlands Reciprocity & Functoriality | [`DanusInertMiddleRootGroup`](lean/Conjectures/LanglandsBridges/DanusInertMiddleRootGroup.lean) | 59 | 0 | `4fdc914ba` |
| 505 | Global Langlands Reciprocity & Functoriality | [`DanusDivisorDefectFiltration`](lean/Conjectures/LanglandsBridges/DanusDivisorDefectFiltration.lean) | 59 | 0 | `a961fe69e` |
| 506 | Global Langlands Reciprocity & Functoriality | [`DanusPairedNilpotentChart`](lean/Conjectures/LanglandsBridges/DanusPairedNilpotentChart.lean) | 59 | 0 | `1fdbf2402` |
| 507 | Global Langlands Reciprocity & Functoriality | [`DanusNormalChartClearedSaturation`](lean/Conjectures/LanglandsBridges/DanusNormalChartClearedSaturation.lean) | 59 | 0 | `7a9b35bf4` |
| 508 | Goldbach | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` |
| 509 | BSD | [`PortStripDeficitRankEleven`](lean/Conjectures/Bsd/PortStripDeficitRankEleven.lean) | 58 | 0 | `8124f4528` |
| 510 | Global Langlands Reciprocity & Functoriality | [`DanusInertiaDeterminantCut`](lean/Conjectures/LanglandsBridges/DanusInertiaDeterminantCut.lean) | 58 | 0 | `ca0a0e16f` |
| 511 | Global Langlands Reciprocity & Functoriality | [`DanusSupportedSquareHomotopy`](lean/Conjectures/LanglandsBridges/DanusSupportedSquareHomotopy.lean) | 58 | 0 | `e12d3ad0a` |
| 512 | Global Langlands Reciprocity & Functoriality | [`DanusPlanePoleScaling`](lean/Conjectures/LanglandsBridges/DanusPlanePoleScaling.lean) | 58 | 0 | `629d789c5` |
| 513 | BSD | [`BridgeUpperErRadialDeficit`](lean/Conjectures/Bsd/BridgeUpperErRadialDeficit.lean) | 57 | 4 | `328e7bd6f` |
| 514 | BSD | [`ShaAvStarApproxTmul`](lean/Conjectures/Bsd/ShaAvStarApproxTmul.lean) | 57 | 5 | `a2aeea886` |
| 515 | BSD | [`ShaAvArenaEdgeSignCounts`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignCounts.lean) | 57 | 3 | `774b665dd` |
| 516 | MOLS(10) | [`MacwilliamsCharacterOrthogonality`](lean/Conjectures/MolsTen/MacwilliamsCharacterOrthogonality.lean) | 57 | 0 | `a1715254a` |
| 517 | Goldbach | [`ZpFactorGap`](lean/Conjectures/Goldbach/ZpFactorGap.lean) | 56 | 0 | `37ae35273` |
| 518 | Goldbach | [`ExplorepGReciprocalHeight`](lean/Conjectures/Goldbach/ExplorepGReciprocalHeight.lean) | 56 | 0 | `1539b2b09` |
| 519 | Goldbach | [`Cond2FiniteRankExpansion`](lean/Conjectures/Goldbach/Cond2FiniteRankExpansion.lean) | 56 | 0 | `3e1904370` |
| 520 | MOLS(10) | [`LatinPartialTransversalHalf`](lean/Conjectures/MolsTen/LatinPartialTransversalHalf.lean) | 56 | 0 | `c92846ddb` |
| 521 | BSD | [`UpperEchoLaxOrder`](lean/Conjectures/Bsd/UpperEchoLaxOrder.lean) | 56 | 1 | `02fcc90f0` |
| 522 | Generalized Ramanujan | [`LocalCoefficientCriterion`](lean/Conjectures/GeneralizedRamanujan/LocalCoefficientCriterion.lean) | 56 | 0 | `2c1d2c0d9` |
| 523 | Generalized Ramanujan | [`SemisimpleTraceDetection`](lean/Conjectures/GeneralizedRamanujan/SemisimpleTraceDetection.lean) | 56 | 0 | `e409a1e97` |
| 524 | Global Langlands Reciprocity & Functoriality | [`DanusCubicJetDerivative`](lean/Conjectures/LanglandsBridges/DanusCubicJetDerivative.lean) | 56 | 0 | `0040a89d0` |
| 525 | Global Langlands Reciprocity & Functoriality | [`DanusOrthogonalCoevaluation`](lean/Conjectures/LanglandsBridges/DanusOrthogonalCoevaluation.lean) | 56 | 0 | `8ff8d3140` |
| 526 | Global Langlands Reciprocity & Functoriality | [`DanusSchrodingerCentralKernel`](lean/Conjectures/LanglandsBridges/DanusSchrodingerCentralKernel.lean) | 56 | 0 | `d1fe85cee` |
| 527 | Goldbach | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` |
| 528 | BSD | [`ShaV3ArchTheory`](lean/Conjectures/Bsd/ShaV3ArchTheory.lean) | 55 | 1 | `bee88568a` |
| 529 | BSD | [`ClosureLabelKlLikelihoodApi`](lean/Conjectures/Bsd/ClosureLabelKlLikelihoodApi.lean) | 55 | 3 | `2a1742ed2` |
| 530 | Center Manuscripts | [`LarkspurMarjoramSpeedwell`](lean/Conjectures/CenterManuscripts/LarkspurMarjoramSpeedwell.lean) | 55 | 0 | `19c96a290` |
| 531 | Global Langlands Reciprocity & Functoriality | [`DanusThirdOrderOrbitAlgebra`](lean/Conjectures/LanglandsBridges/DanusThirdOrderOrbitAlgebra.lean) | 55 | 0 | `96736047a` |
| 532 | Global Langlands Reciprocity & Functoriality | [`DanusReverseFlagSplitting`](lean/Conjectures/LanglandsBridges/DanusReverseFlagSplitting.lean) | 55 | 0 | `79928dbb8` |
| 533 | Global Langlands Reciprocity & Functoriality | [`DanusMarkedDivisorMultiplicity`](lean/Conjectures/LanglandsBridges/DanusMarkedDivisorMultiplicity.lean) | 55 | 0 | `977152de4` |
| 534 | Global Langlands Reciprocity & Functoriality | [`DanusEqualPairLatticeCut`](lean/Conjectures/LanglandsBridges/DanusEqualPairLatticeCut.lean) | 55 | 0 | `a81ebf6b8` |
| 535 | Global Langlands Reciprocity & Functoriality | [`DanusOddCoefficientIdeal`](lean/Conjectures/LanglandsBridges/DanusOddCoefficientIdeal.lean) | 55 | 0 | `17610167a` |
| 536 | Goldbach | [`Cond2TiedPrefixes`](lean/Conjectures/Goldbach/Cond2TiedPrefixes.lean) | 54 | 0 | `4f79ddc65` |
| 537 | MOLS(10) | [`WhistPartnerRoundCount`](lean/Conjectures/MolsTen/WhistPartnerRoundCount.lean) | 54 | 0 | `abe1a469a` |
| 538 | Goldbach | [`JointshiftCheapDensityCap`](lean/Conjectures/Goldbach/JointshiftCheapDensityCap.lean) | 54 | 1 | `78c40e847` |
| 539 | MOLS(10) | [`TwelveMomentSinglePairRigidityCertificate`](lean/Conjectures/MolsTen/TwelveMomentSinglePairRigidityCertificate.lean) | 54 | 0 | `f59151cb1` |
| 540 | Global Langlands Reciprocity & Functoriality | [`DanusCentralIsogenyCommutator`](lean/Conjectures/LanglandsBridges/DanusCentralIsogenyCommutator.lean) | 54 | 0 | `2901687fd` |
| 541 | Global Langlands Reciprocity & Functoriality | [`DanusFrameSquarePoles`](lean/Conjectures/LanglandsBridges/DanusFrameSquarePoles.lean) | 54 | 0 | `d76fa3578` |
| 542 | Goldbach | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` |
| 543 | Goldbach | [`Cond2ColumnMoment`](lean/Conjectures/Goldbach/Cond2ColumnMoment.lean) | 53 | 0 | `a64526be9` |
| 544 | Center Manuscripts | [`QuarticNormObstruction`](lean/Conjectures/CenterManuscripts/QuarticNormObstruction.lean) | 53 | 0 | `62fe23247` |
| 545 | Steiner System S(4,5,21) | [`PairResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/PairResidualCertificate.lean) | 53 | 0 | `9b851fa40` |
| 546 | BSD | [`PortRadcomTwentythreeCoefficient`](lean/Conjectures/Bsd/PortRadcomTwentythreeCoefficient.lean) | 53 | 0 | `2556e9168` |
| 547 | BSD | [`PortRadcomSixtyCoefficient`](lean/Conjectures/Bsd/PortRadcomSixtyCoefficient.lean) | 53 | 0 | `125b1266a` |
| 548 | BSD | [`PortRadcomOnehundredtwelveCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredtwelveCoefficient.lean) | 53 | 0 | `4ed9b5649` |
| 549 | BSD | [`PortRadcomOnehundredeighteenCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredeighteenCoefficient.lean) | 53 | 0 | `e3eee1586` |
| 550 | BSD | [`PortRadcomOnehundredsixtyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredsixtyfourCoefficient.lean) | 53 | 0 | `6bc4ed66b` |
| 551 | BSD | [`PortRadcomOnehundredninetyfiveCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredninetyfiveCoefficient.lean) | 53 | 0 | `13689d382` |
| 552 | BSD | [`PortRadcomTwohundredsevenCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredsevenCoefficient.lean) | 53 | 0 | `de9940311` |
| 553 | BSD | [`PortRadcomTwohundredtwentyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredtwentyfourCoefficient.lean) | 53 | 0 | `52d57aaa0` |
| 554 | Generalized Ramanujan | [`FrobeniusLiftTransport`](lean/Conjectures/GeneralizedRamanujan/FrobeniusLiftTransport.lean) | 53 | 0 | `0c6d90f29` |
| 555 | BSD | [`PortRadcomTwohundredtwentyeightCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredtwentyeightCoefficient.lean) | 53 | 0 | `30d122e34` |
| 556 | BSD | [`PortRadcomTwohundredfiftyeightCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredfiftyeightCoefficient.lean) | 53 | 0 | `27fcee648` |
| 557 | BSD | [`PortRadcomTwohundredsixtyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredsixtyfourCoefficient.lean) | 53 | 0 | `32c63100a` |
| 558 | Global Langlands Reciprocity & Functoriality | [`DanusTruncatedWeightInvertibility`](lean/Conjectures/LanglandsBridges/DanusTruncatedWeightInvertibility.lean) | 53 | 0 | `cc15ee17e` |
| 559 | Global Langlands Reciprocity & Functoriality | [`DanusSmoothDenseIrreducibility`](lean/Conjectures/LanglandsBridges/DanusSmoothDenseIrreducibility.lean) | 53 | 0 | `2196fb532` |
| 560 | Global Langlands Reciprocity & Functoriality | [`DanusFlagRegularSection`](lean/Conjectures/LanglandsBridges/DanusFlagRegularSection.lean) | 53 | 0 | `a2dbe337f` |
| 561 | Goldbach | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` |
| 562 | Goldbach | [`LiLiuRampTransfer`](lean/Conjectures/Goldbach/LiLiuRampTransfer.lean) | 52 | 0 | `0954aba83` |
| 563 | BSD | [`ShaAvStarEuclideanVarignon`](lean/Conjectures/Bsd/ShaAvStarEuclideanVarignon.lean) | 52 | 3 | `325f6ef59` |
| 564 | Global Langlands Reciprocity & Functoriality | [`DanusSphericalTangentKernel`](lean/Conjectures/LanglandsBridges/DanusSphericalTangentKernel.lean) | 52 | 0 | `10ee72d35` |
| 565 | BSD | [`LowerP277C07RebaseTheory`](lean/Conjectures/Bsd/LowerP277C07RebaseTheory.lean) | 51 | 3 | `5dbc968b6` |
| 566 | BSD | [`ShaAvStarComparisonTmul`](lean/Conjectures/Bsd/ShaAvStarComparisonTmul.lean) | 51 | 3 | `a69febdf9` |
| 567 | Goldbach | [`ParityDyadicWindowCongruenceAndPrimepow`](lean/Conjectures/Goldbach/ParityDyadicWindowCongruenceAndPrimepow.lean) | 51 | 0 | `b19a70be7` |
| 568 | MOLS(10) | [`QuartzMeadowCertificate`](lean/Conjectures/MolsTen/QuartzMeadowCertificate.lean) | 51 | 0 | `cfc7ff42d` |
| 569 | Global Langlands Reciprocity & Functoriality | [`DanusHighestStalkRestriction`](lean/Conjectures/LanglandsBridges/DanusHighestStalkRestriction.lean) | 51 | 0 | `8916a29c5` |
| 570 | Goldbach | [`AtgKernelSections`](lean/Conjectures/Goldbach/AtgKernelSections.lean) | 50 | 0 | `a8721b923` |
| 571 | BSD | [`ClosureVmarkAxesClosed`](lean/Conjectures/Bsd/ClosureVmarkAxesClosed.lean) | 50 | 1 | `3f09b291d` |
| 572 | Goldbach | [`SurplusAffinePhase`](lean/Conjectures/Goldbach/SurplusAffinePhase.lean) | 50 | 0 | `b09fe1018` |
| 573 | BSD | [`PortStrongWeakRational`](lean/Conjectures/Bsd/PortStrongWeakRational.lean) | 50 | 0 | `5bd075278` |
| 574 | Global Langlands Reciprocity & Functoriality | [`E8HyperplaneSquareAndSupportedLift`](lean/Conjectures/LanglandsBridges/E8HyperplaneSquareAndSupportedLift.lean) | 50 | 0 | `4cfe401f2` |
| 575 | Global Langlands Reciprocity & Functoriality | [`DanusRibbonDeterminantPrecision`](lean/Conjectures/LanglandsBridges/DanusRibbonDeterminantPrecision.lean) | 50 | 0 | `281e58879` |
| 576 | Goldbach | [`ExplorepGFactorExit`](lean/Conjectures/Goldbach/ExplorepGFactorExit.lean) | 49 | 0 | `c9618d41d` |
| 577 | BSD | [`ShaAvStarComparisonZeroRight`](lean/Conjectures/Bsd/ShaAvStarComparisonZeroRight.lean) | 49 | 2 | `41d0c8115` |
| 578 | Global Langlands Reciprocity & Functoriality | [`DanusSecondNormPolar`](lean/Conjectures/LanglandsBridges/DanusSecondNormPolar.lean) | 49 | 0 | `4edefbd81` |
| 579 | Global Langlands Reciprocity & Functoriality | [`DanusDominantCorootBound`](lean/Conjectures/LanglandsBridges/DanusDominantCorootBound.lean) | 49 | 0 | `92d88259b` |
| 580 | Global Langlands Reciprocity & Functoriality | [`DanusHeightHilbertProduct`](lean/Conjectures/LanglandsBridges/DanusHeightHilbertProduct.lean) | 49 | 0 | `2881d79ce` |
| 581 | Global Langlands Reciprocity & Functoriality | [`DanusEnvelopeLevelSurjection`](lean/Conjectures/LanglandsBridges/DanusEnvelopeLevelSurjection.lean) | 49 | 0 | `75049e705` |
| 582 | Global Langlands Reciprocity & Functoriality | [`DanusDeckPathDescent`](lean/Conjectures/LanglandsBridges/DanusDeckPathDescent.lean) | 49 | 0 | `25d95cfc5` |
| 583 | Global Langlands Reciprocity & Functoriality | [`DanusAdjointWindowRank`](lean/Conjectures/LanglandsBridges/DanusAdjointWindowRank.lean) | 49 | 0 | `9f7a74725` |
| 584 | Goldbach | [`PiCutOptimum`](lean/Conjectures/Goldbach/PiCutOptimum.lean) | 49 | 0 | `af8662104` |
| 585 | Goldbach | [`BsdClosureRadcomEnergyFclosed`](lean/Conjectures/Goldbach/BsdClosureRadcomEnergyFclosed.lean) | 48 | 0 | `b0a667087` |
| 586 | Center Manuscripts | [`CubicProjectiveCandidates`](lean/Conjectures/CenterManuscripts/CubicProjectiveCandidates.lean) | 48 | 0 | `c6f12790b` |
| 587 | BSD | [`ClosureHwJointFiveReduced`](lean/Conjectures/Bsd/ClosureHwJointFiveReduced.lean) | 48 | 4 | `d10eff331` |
| 588 | Generalized Ramanujan | [`SemisimpleTripleLift`](lean/Conjectures/GeneralizedRamanujan/SemisimpleTripleLift.lean) | 48 | 0 | `298dc01da` |
| 589 | Generalized Ramanujan | [`SpanningActionDescent`](lean/Conjectures/GeneralizedRamanujan/SpanningActionDescent.lean) | 48 | 0 | `99802c099` |
| 590 | Center Manuscripts | [`BrackenHeatherCombe`](lean/Conjectures/CenterManuscripts/BrackenHeatherCombe.lean) | 48 | 0 | `fd8c22d4d` |
| 591 | Global Langlands Reciprocity & Functoriality | [`DanusCubicWeightHessian`](lean/Conjectures/LanglandsBridges/DanusCubicWeightHessian.lean) | 48 | 0 | `8a62df29a` |
| 592 | Global Langlands Reciprocity & Functoriality | [`DanusJordanGraphShear`](lean/Conjectures/LanglandsBridges/DanusJordanGraphShear.lean) | 48 | 0 | `69708e0ab` |
| 593 | Global Langlands Reciprocity & Functoriality | [`DanusRelativeWeylIntegrality`](lean/Conjectures/LanglandsBridges/DanusRelativeWeylIntegrality.lean) | 48 | 0 | `75d74cb69` |
| 594 | BSD | [`ClosureC08OrbitLeIffV2`](lean/Conjectures/Bsd/ClosureC08OrbitLeIffV2.lean) | 47 | 2 | `2c39a766c` |
| 595 | Goldbach | [`Cond2ExteriorKernel`](lean/Conjectures/Goldbach/Cond2ExteriorKernel.lean) | 47 | 0 | `12c876c83` |
| 596 | Center Manuscripts | [`HighResidueMapUnique`](lean/Conjectures/CenterManuscripts/HighResidueMapUnique.lean) | 47 | 0 | `5a473a0ff` |
| 597 | BSD | [`ClosureVmarkShorteningDetect`](lean/Conjectures/Bsd/ClosureVmarkShorteningDetect.lean) | 47 | 1 | `89993fb7c` |
| 598 | BSD | [`LowerC15StageAtGlueV2`](lean/Conjectures/Bsd/LowerC15StageAtGlueV2.lean) | 47 | 2 | `af2ec2bdb` |
| 599 | Generalized Ramanujan | [`TangentConjugation`](lean/Conjectures/GeneralizedRamanujan/TangentConjugation.lean) | 47 | 0 | `bc7213116` |
| 600 | MOLS(10) | [`CedarCompassCertificate`](lean/Conjectures/MolsTen/CedarCompassCertificate.lean) | 47 | 0 | `48fb6a161` |
| 601 | Global Langlands Reciprocity & Functoriality | [`DanusGeometricFiniteImage`](lean/Conjectures/LanglandsBridges/DanusGeometricFiniteImage.lean) | 47 | 0 | `658f94e20` |
| 602 | Global Langlands Reciprocity & Functoriality | [`DanusZeroSlopePolynomialBound`](lean/Conjectures/LanglandsBridges/DanusZeroSlopePolynomialBound.lean) | 47 | 0 | `05dd4da00` |
| 603 | Global Langlands Reciprocity & Functoriality | [`DanusExceptionalQuadricNormalization`](lean/Conjectures/LanglandsBridges/DanusExceptionalQuadricNormalization.lean) | 47 | 0 | `6579272fa` |
| 604 | Global Langlands Reciprocity & Functoriality | [`DanusCentralGraphFibreProduct`](lean/Conjectures/LanglandsBridges/DanusCentralGraphFibreProduct.lean) | 47 | 0 | `6a05a6c09` |
| 605 | Global Langlands Reciprocity & Functoriality | [`DanusSocleTestSaturation`](lean/Conjectures/LanglandsBridges/DanusSocleTestSaturation.lean) | 47 | 0 | `4ec8692e6` |
| 606 | Goldbach | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` |
| 607 | BSD | [`ClosureEctowerRenwidthStandardRenOn`](lean/Conjectures/Bsd/ClosureEctowerRenwidthStandardRenOn.lean) | 46 | 1 | `601ec6357` |
| 608 | BSD | [`ShaAvStarApproxPerturb`](lean/Conjectures/Bsd/ShaAvStarApproxPerturb.lean) | 46 | 5 | `ef1946bf5` |
| 609 | Goldbach | [`SurplusAffineSplit`](lean/Conjectures/Goldbach/SurplusAffineSplit.lean) | 46 | 0 | `50768a4f8` |
| 610 | Center Manuscripts | [`AconiteBryonyCatmint`](lean/Conjectures/CenterManuscripts/AconiteBryonyCatmint.lean) | 46 | 0 | `108c9d8d8` |
| 611 | EDGE-Public Research Projects | [`HcFiltrationInversePreservation`](lean/Conjectures/EdgePublic/HcFiltrationInversePreservation.lean) | 46 | 0 | `71bf89eef` |
| 612 | Global Langlands Reciprocity & Functoriality | [`DanusSubgroupIdealStabilizer`](lean/Conjectures/LanglandsBridges/DanusSubgroupIdealStabilizer.lean) | 46 | 0 | `8358ac09c` |
| 613 | Global Langlands Reciprocity & Functoriality | [`DanusGroupedDegreeFactors`](lean/Conjectures/LanglandsBridges/DanusGroupedDegreeFactors.lean) | 46 | 1 | `f9759e836` |
| 614 | Global Langlands Reciprocity & Functoriality | [`DanusTwoPointLiftEquivalence`](lean/Conjectures/LanglandsBridges/DanusTwoPointLiftEquivalence.lean) | 46 | 0 | `4db0358dd` |
| 615 | Center Manuscripts | [`SurfaceDegreeDescent`](lean/Conjectures/CenterManuscripts/SurfaceDegreeDescent.lean) | 45 | 1 | `2304375e4` |
| 616 | MOLS(10) | [`DataProcessingKlAggregation`](lean/Conjectures/MolsTen/DataProcessingKlAggregation.lean) | 45 | 0 | `c2ef2bcac` |
| 617 | Global Langlands Reciprocity & Functoriality | [`DanusGraphKernelRotation`](lean/Conjectures/LanglandsBridges/DanusGraphKernelRotation.lean) | 45 | 0 | `b3300c48a` |
| 618 | Global Langlands Reciprocity & Functoriality | [`DanusPrincipalGradingCentralizer`](lean/Conjectures/LanglandsBridges/DanusPrincipalGradingCentralizer.lean) | 45 | 0 | `afef7a274` |
| 619 | Global Langlands Reciprocity & Functoriality | [`DanusEndpointAnnihilatorExponent`](lean/Conjectures/LanglandsBridges/DanusEndpointAnnihilatorExponent.lean) | 45 | 0 | `5a0840c19` |
| 620 | BSD | [`PatchUpperV2DownFinishAndUpperChain`](lean/Conjectures/Bsd/PatchUpperV2DownFinishAndUpperChain.lean) | 44 | 8 | `c81a7b5b2` |
| 621 | 3n+1 (Collatz) | [`SyracuseThirtySevenClassSplit`](lean/Conjectures/Collatz/SyracuseThirtySevenClassSplit.lean) | 44 | 0 | `fc2037551` |
| 622 | BSD | [`ClosureHwSImageSource`](lean/Conjectures/Bsd/ClosureHwSImageSource.lean) | 44 | 2 | `1bef04162` |
| 623 | Generalized Ramanujan | [`DifferentialVanishingFamily`](lean/Conjectures/GeneralizedRamanujan/DifferentialVanishingFamily.lean) | 44 | 0 | `23fa35d53` |
| 624 | Global Langlands Reciprocity & Functoriality | [`DanusLeviErasureCriterion`](lean/Conjectures/LanglandsBridges/DanusLeviErasureCriterion.lean) | 44 | 0 | `da39ad460` |
| 625 | Global Langlands Reciprocity & Functoriality | [`DanusCubicLoopCosetFibre`](lean/Conjectures/LanglandsBridges/DanusCubicLoopCosetFibre.lean) | 44 | 0 | `cc1a7760f` |
| 626 | Global Langlands Reciprocity & Functoriality | [`DanusCotangentTraceInvariant`](lean/Conjectures/LanglandsBridges/DanusCotangentTraceInvariant.lean) | 44 | 0 | `010b57073` |
| 627 | Global Langlands Reciprocity & Functoriality | [`DanusDoublePoleDualTest`](lean/Conjectures/LanglandsBridges/DanusDoublePoleDualTest.lean) | 44 | 0 | `84b94f5de` |
| 628 | Erdős | [`Hgt2ShiftMoment`](lean/Conjectures/Erdos/Hgt2ShiftMoment.lean) | 43 | 0 | `9805c58c9` |
| 629 | Lonely Runner | [`NineRunnerBoundedRatioCase`](lean/Conjectures/LonelyRunner/NineRunnerBoundedRatioCase.lean) | 43 | 0 | `b29c3c93f` |
| 630 | BSD | [`ClosureVmarkTransferPromoRightShard2InflateRetainDual`](lean/Conjectures/Bsd/ClosureVmarkTransferPromoRightShard2InflateRetainDual.lean) | 43 | 2 | `5afed6ae0` |
| 631 | Generalized Ramanujan | [`FiniteCharacterSeparation`](lean/Conjectures/GeneralizedRamanujan/FiniteCharacterSeparation.lean) | 43 | 0 | `f7e9bcf44` |
| 632 | Global Langlands Reciprocity & Functoriality | [`DanusCellMultiplierTranslation`](lean/Conjectures/LanglandsBridges/DanusCellMultiplierTranslation.lean) | 43 | 0 | `bf6c1da11` |
| 633 | Global Langlands Reciprocity & Functoriality | [`DanusCompactScalarImageFactor`](lean/Conjectures/LanglandsBridges/DanusCompactScalarImageFactor.lean) | 43 | 0 | `2aaecdab9` |
| 634 | BSD | [`UpperSsPasBoardPackV2`](lean/Conjectures/Bsd/UpperSsPasBoardPackV2.lean) | 42 | 1 | `aa4b04d87` |
| 635 | Generalized Ramanujan | [`WhittakerTensorDescent`](lean/Conjectures/GeneralizedRamanujan/WhittakerTensorDescent.lean) | 42 | 0 | `2a6dd91c3` |
| 636 | Center Manuscripts | [`BonesetGoldenrodSkullcap`](lean/Conjectures/CenterManuscripts/BonesetGoldenrodSkullcap.lean) | 42 | 0 | `1e2ab2e7a` |
| 637 | Global Langlands Reciprocity & Functoriality | [`DanusTrialityCorootFrames`](lean/Conjectures/LanglandsBridges/DanusTrialityCorootFrames.lean) | 42 | 0 | `020317aae` |
| 638 | Global Langlands Reciprocity & Functoriality | [`DanusHighestCorootFrameJet`](lean/Conjectures/LanglandsBridges/DanusHighestCorootFrameJet.lean) | 42 | 0 | `e9c6ce7e9` |
| 639 | Global Langlands Reciprocity & Functoriality | [`DanusLeadingHeckeVector`](lean/Conjectures/LanglandsBridges/DanusLeadingHeckeVector.lean) | 42 | 0 | `2ef7f1883` |
| 640 | Global Langlands Reciprocity & Functoriality | [`DanusUnitaryTraceOneLift`](lean/Conjectures/LanglandsBridges/DanusUnitaryTraceOneLift.lean) | 42 | 0 | `5a15e6d11` |
| 641 | Global Langlands Reciprocity & Functoriality | [`DanusCubicChartParametrization`](lean/Conjectures/LanglandsBridges/DanusCubicChartParametrization.lean) | 42 | 0 | `acdc1ccfa` |
| 642 | Goldbach | [`BsdClosureRadcomSeedC02Book`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC02Book.lean) | 41 | 0 | `b02209cdf` |
| 643 | BSD | [`ShaAvArenaEdgeSignDecomposition`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignDecomposition.lean) | 41 | 3 | `b8a9cf225` |
| 644 | BSD | [`ShaAvArenaEdgeHadamard`](lean/Conjectures/Bsd/ShaAvArenaEdgeHadamard.lean) | 41 | 3 | `91c6c67ff` |
| 645 | Global Langlands Reciprocity & Functoriality | [`DanusLeviIdealInvariants`](lean/Conjectures/LanglandsBridges/DanusLeviIdealInvariants.lean) | 41 | 0 | `874d638e0` |
| 646 | Global Langlands Reciprocity & Functoriality | [`DanusMinusculeCentralSpan`](lean/Conjectures/LanglandsBridges/DanusMinusculeCentralSpan.lean) | 41 | 0 | `bc8cb9199` |
| 647 | Global Langlands Reciprocity & Functoriality | [`DanusPathCentroid`](lean/Conjectures/LanglandsBridges/DanusPathCentroid.lean) | 41 | 0 | `834ce83b8` |
| 648 | Goldbach | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` |
| 649 | MOLS(10) | [`OrthogonalMateTransversalIff`](lean/Conjectures/MolsTen/OrthogonalMateTransversalIff.lean) | 40 | 0 | `010d14b95` |
| 650 | 3n+1 (Collatz) | [`EscapeEntropyRoot`](lean/Conjectures/Collatz/EscapeEntropyRoot.lean) | 40 | 0 | `eab9dacef` |
| 651 | Open Problems from Research Papers | [`MarkelDistinctExistsProperNontrivialSubgroup`](lean/Conjectures/PaperProblems/MarkelDistinctExistsProperNontrivialSubgroup.lean) | 40 | 0 | `d9b7f38c7` |
| 652 | MOLS(10) | [`LatinRectangleHallCondition`](lean/Conjectures/MolsTen/LatinRectangleHallCondition.lean) | 40 | 0 | `a13e4ad5a` |
| 653 | BSD | [`ShaAvStarEuclideanStewartSegment`](lean/Conjectures/Bsd/ShaAvStarEuclideanStewartSegment.lean) | 40 | 3 | `5702c31c0` |
| 654 | MOLS(10) | [`HilbertDoubleSumBound`](lean/Conjectures/MolsTen/HilbertDoubleSumBound.lean) | 40 | 0 | `e83f78f6d` |
| 655 | Generalized Ramanujan | [`TruncatedRootCoordinates`](lean/Conjectures/GeneralizedRamanujan/TruncatedRootCoordinates.lean) | 40 | 0 | `8e85994ca` |
| 656 | Global Langlands Reciprocity & Functoriality | [`DanusComplementaryDivisorTangent`](lean/Conjectures/LanglandsBridges/DanusComplementaryDivisorTangent.lean) | 40 | 0 | `a4271ae4e` |
| 657 | Global Langlands Reciprocity & Functoriality | [`DanusProductPoleBidegrees`](lean/Conjectures/LanglandsBridges/DanusProductPoleBidegrees.lean) | 40 | 0 | `0d42e529a` |
| 658 | BSD | [`ClosureHwFlatsPressDiag`](lean/Conjectures/Bsd/ClosureHwFlatsPressDiag.lean) | 39 | 1 | `af4bf7d29` |
| 659 | BSD | [`UpperEchoTwinsEquiv`](lean/Conjectures/Bsd/UpperEchoTwinsEquiv.lean) | 39 | 1 | `6911e9bca` |
| 660 | Generalized Ramanujan | [`AffineFiberOrigin`](lean/Conjectures/GeneralizedRamanujan/AffineFiberOrigin.lean) | 39 | 0 | `fc7bcb276` |
| 661 | Global Langlands Reciprocity & Functoriality | [`DanusSelfAdjointRoot`](lean/Conjectures/LanglandsBridges/DanusSelfAdjointRoot.lean) | 39 | 0 | `520e1ae2f` |
| 662 | Global Langlands Reciprocity & Functoriality | [`DanusRationalFrameKernel`](lean/Conjectures/LanglandsBridges/DanusRationalFrameKernel.lean) | 39 | 0 | `72eb3c931` |
| 663 | Global Langlands Reciprocity & Functoriality | [`DanusNormalMarkedTranslation`](lean/Conjectures/LanglandsBridges/DanusNormalMarkedTranslation.lean) | 39 | 0 | `40e7b8414` |
| 664 | Goldbach | [`ParityZmodInvolutionPolarization`](lean/Conjectures/Goldbach/ParityZmodInvolutionPolarization.lean) | 38 | 0 | `b87354914` |
| 665 | Open Problems from Research Papers | [`MarkelDistinctOrderGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctOrderGeSix.lean) | 38 | 0 | `31a8f9693` |
| 666 | Goldbach | [`SurplusAffineMarks`](lean/Conjectures/Goldbach/SurplusAffineMarks.lean) | 38 | 0 | `195795242` |
| 667 | Generalized Ramanujan | [`FaithfulBlockRetwist`](lean/Conjectures/GeneralizedRamanujan/FaithfulBlockRetwist.lean) | 38 | 1 | `30c4f4c34` |
| 668 | Global Langlands Reciprocity & Functoriality | [`DanusInvariantQuotientDescent`](lean/Conjectures/LanglandsBridges/DanusInvariantQuotientDescent.lean) | 38 | 0 | `d25cb2a5e` |
| 669 | BSD | [`ClosureHwSStepCoverFinite`](lean/Conjectures/Bsd/ClosureHwSStepCoverFinite.lean) | 37 | 1 | `53f4281c4` |
| 670 | MOLS(10) | [`HuffmanKraftExpectedLengthBound`](lean/Conjectures/MolsTen/HuffmanKraftExpectedLengthBound.lean) | 37 | 0 | `12a885184` |
| 671 | MOLS(10) | [`S4EvenCyclicNoTransversal`](lean/Conjectures/MolsTen/S4EvenCyclicNoTransversal.lean) | 36 | 0 | `2689b8ddf` |
| 672 | BSD | [`MegaC10Spine`](lean/Conjectures/Bsd/MegaC10Spine.lean) | 36 | 1 | `38fc8857a` |
| 673 | BSD (refutation) | [`Refute9de72aa48bbb7e14c3cce89d`](lean/Conjectures/Cuts/Refute9de72aa48bbb7e14c3cce89d.lean) | 36 | 1 | `ffaf4181f` |
| 674 | Center Manuscripts | [`ChenWeylNormalization`](lean/Conjectures/CenterManuscripts/ChenWeylNormalization.lean) | 36 | 0 | `152fcb28a` |
| 675 | Generalized Ramanujan | [`NeutralSimpleWitness`](lean/Conjectures/GeneralizedRamanujan/NeutralSimpleWitness.lean) | 36 | 0 | `ff4719381` |
| 676 | Open Problems from arXiv | [`EvenBandBlockingAlphaFiftyNineEightyThreeExplicit`](lean/Conjectures/ArxivProblems/EvenBandBlockingAlphaFiftyNineEightyThreeExplicit.lean) | 36 | 0 | `a295b696b` |
| 677 | BSD | [`ClosureHwFamilyMassUniformK`](lean/Conjectures/Bsd/ClosureHwFamilyMassUniformK.lean) | 36 | 2 | `801a37625` |
| 678 | MOLS(10) | [`NineteenMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/NineteenMomentRectangleRigidityCertificate.lean) | 36 | 0 | `909555ba1` |
| 679 | Generalized Ramanujan | [`CompactActionDensity`](lean/Conjectures/GeneralizedRamanujan/CompactActionDensity.lean) | 36 | 0 | `9540804d9` |
| 680 | Global Langlands Reciprocity & Functoriality | [`DanusTopCoefficientLiftIndependence`](lean/Conjectures/LanglandsBridges/DanusTopCoefficientLiftIndependence.lean) | 36 | 0 | `329acd25d` |
| 681 | Goldbach | [`BsdClosureRadcomSeedC07`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC07.lean) | 35 | 0 | `a702298c0` |
| 682 | BSD | [`ClosureP15RfIsCrossV2`](lean/Conjectures/Bsd/ClosureP15RfIsCrossV2.lean) | 35 | 1 | `dd6b70dfb` |
| 683 | Open Problems from Research Papers | [`MarkelDistinctClassSizeGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassSizeGeThree.lean) | 35 | 0 | `d1537be95` |
| 684 | BSD | [`WavefC09SkyBasicMonotone`](lean/Conjectures/Bsd/WavefC09SkyBasicMonotone.lean) | 35 | 1 | `1d90061fe` |
| 685 | BSD | [`ShaAvArenaEdgeComplement`](lean/Conjectures/Bsd/ShaAvArenaEdgeComplement.lean) | 35 | 3 | `7c604d5bc` |
| 686 | BSD | [`ClosureLabelBanditUcbApi`](lean/Conjectures/Bsd/ClosureLabelBanditUcbApi.lean) | 35 | 3 | `1b0bbaba9` |
| 687 | BSD | [`PortRadcomDistinctNine`](lean/Conjectures/Bsd/PortRadcomDistinctNine.lean) | 35 | 0 | `c804d5156` |
| 688 | Center Manuscripts | [`HeliotropeCalendulaVerbena`](lean/Conjectures/CenterManuscripts/HeliotropeCalendulaVerbena.lean) | 35 | 0 | `0305f0bd0` |
| 689 | MOLS(10) | [`ThirtyFourMomentShiftedQuantifiedCertificate`](lean/Conjectures/MolsTen/ThirtyFourMomentShiftedQuantifiedCertificate.lean) | 35 | 0 | `da568a968` |
| 690 | MOLS(10) | [`FibonacciExponentTenMomentCertificate`](lean/Conjectures/MolsTen/FibonacciExponentTenMomentCertificate.lean) | 35 | 0 | `db9594cf3` |
| 691 | Global Langlands Reciprocity & Functoriality | [`DanusHorizontalFlagLift`](lean/Conjectures/LanglandsBridges/DanusHorizontalFlagLift.lean) | 35 | 0 | `7547fd976` |
| 692 | Goldbach | [`BulkKernelHalfPeriod`](lean/Conjectures/Goldbach/BulkKernelHalfPeriod.lean) | 35 | 0 | `dd1bd6489` |
| 693 | Goldbach | [`ExplorepGCycleApex`](lean/Conjectures/Goldbach/ExplorepGCycleApex.lean) | 34 | 0 | `7569cb164` |
| 694 | Center Manuscripts | [`LocalFactorialPeriod`](lean/Conjectures/CenterManuscripts/LocalFactorialPeriod.lean) | 34 | 0 | `f646790bd` |
| 695 | BSD | [`LowerP277C07StageGlue`](lean/Conjectures/Bsd/LowerP277C07StageGlue.lean) | 34 | 3 | `2d9975ec6` |
| 696 | 3n+1 (Collatz) | [`BasinAffineStep`](lean/Conjectures/Collatz/BasinAffineStep.lean) | 34 | 0 | `9388c6fb6` |
| 697 | BSD | [`UpperPorBrakeFuel`](lean/Conjectures/Bsd/UpperPorBrakeFuel.lean) | 34 | 1 | `407274c30` |
| 698 | BSD | [`PortFullRankAssemblyRational`](lean/Conjectures/Bsd/PortFullRankAssemblyRational.lean) | 34 | 0 | `11bd206cc` |
| 699 | MOLS(10) | [`TwentyNineMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/TwentyNineMomentRectangleRigidityCertificate.lean) | 34 | 0 | `9803ae094` |
| 700 | MOLS(10) | [`ThirtyFiveMomentCompositeQuantifiedCertificate`](lean/Conjectures/MolsTen/ThirtyFiveMomentCompositeQuantifiedCertificate.lean) | 34 | 0 | `010c2eac6` |
| 701 | MOLS(10) | [`MotzkinQuantifiedMomentLatticeCertificate`](lean/Conjectures/MolsTen/MotzkinQuantifiedMomentLatticeCertificate.lean) | 34 | 0 | `e821acb3f` |
| 702 | Goldbach | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` |
| 703 | BSD | [`ShaAvImpossibleV1ShowTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV1ShowTheory.lean) | 33 | 1 | `b90ec3d60` |
| 704 | MOLS(10) | [`MolsUpperBound`](lean/Conjectures/MolsTen/MolsUpperBound.lean) | 33 | 0 | `eeb64a2a3` |
| 705 | Open Problems from Research Papers | [`MarkelDistinctTwoDvdExponent`](lean/Conjectures/PaperProblems/MarkelDistinctTwoDvdExponent.lean) | 33 | 0 | `08c5eb57e` |
| 706 | BSD | [`ShaV2WearTheory`](lean/Conjectures/Bsd/ShaV2WearTheory.lean) | 33 | 1 | `5f7a35a0a` |
| 707 | Langlands Program | [`AsaiSign`](lean/Conjectures/Langlands/AsaiSign.lean) | 33 | 0 | `47371f07a` |
| 708 | MOLS(10) | [`TribonacciFiberLanternCertificate`](lean/Conjectures/MolsTen/TribonacciFiberLanternCertificate.lean) | 33 | 0 | `069e5c93b` |
| 709 | MOLS(10) | [`SableOrchardCertificate`](lean/Conjectures/MolsTen/SableOrchardCertificate.lean) | 33 | 0 | `21abedac9` |
| 710 | Steiner System S(4,5,21) | [`PairHitFour`](lean/Conjectures/SteinerFourFiveTwentyOne/PairHitFour.lean) | 33 | 0 | `a75601dbf` |
| 711 | Global Langlands Reciprocity & Functoriality | [`DanusParabolicLatticeLift`](lean/Conjectures/LanglandsBridges/DanusParabolicLatticeLift.lean) | 33 | 0 | `7f8b1751e` |
| 712 | Global Langlands Reciprocity & Functoriality | [`DanusCoactionTwoTermExactness`](lean/Conjectures/LanglandsBridges/DanusCoactionTwoTermExactness.lean) | 33 | 0 | `f69c42844` |
| 713 | Global Langlands Reciprocity & Functoriality | [`DanusGenusOneBlockDescent`](lean/Conjectures/LanglandsBridges/DanusGenusOneBlockDescent.lean) | 33 | 0 | `c14f5d31f` |
| 714 | BSD | [`ClosureC04ProvidepacerSlowGrowth`](lean/Conjectures/Bsd/ClosureC04ProvidepacerSlowGrowth.lean) | 32 | 1 | `a33e00c0c` |
| 715 | Goldbach | [`RedFifthDefectSpectrum`](lean/Conjectures/Goldbach/RedFifthDefectSpectrum.lean) | 32 | 1 | `691a0f0cb` |
| 716 | MOLS(10) | [`ElboIdentity`](lean/Conjectures/MolsTen/ElboIdentity.lean) | 32 | 0 | `b5d5db1f9` |
| 717 | Goldbach | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` |
| 718 | Open Problems from Research Papers | [`MarkelDistinctInvertingSquare`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingSquare.lean) | 31 | 0 | `a6c76518a` |
| 719 | Open Problems from Research Papers | [`MarkelDistinctClassCountGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassCountGeThree.lean) | 31 | 0 | `924ebe387` |
| 720 | BSD | [`WavebMixReachesEmptyDetection`](lean/Conjectures/Bsd/WavebMixReachesEmptyDetection.lean) | 31 | 1 | `403acf72b` |
| 721 | Goldbach | [`LiouvilleRed2MissedTargetCertificate`](lean/Conjectures/Goldbach/LiouvilleRed2MissedTargetCertificate.lean) | 31 | 0 | `d81903a1c` |
| 722 | Generalized Ramanujan | [`WeightNormPrescription`](lean/Conjectures/GeneralizedRamanujan/WeightNormPrescription.lean) | 31 | 0 | `69a3a314e` |
| 723 | MOLS(10) | [`TwentyFiveMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/TwentyFiveMomentRectangleRigidityCertificate.lean) | 31 | 0 | `109a3e297` |
| 724 | Global Langlands Reciprocity & Functoriality | [`DanusRedundantCentralJets`](lean/Conjectures/LanglandsBridges/DanusRedundantCentralJets.lean) | 31 | 0 | `319eb0817` |
| 725 | MOLS(10) | [`HalfSubsquaresIntersectionBound`](lean/Conjectures/MolsTen/HalfSubsquaresIntersectionBound.lean) | 30 | 0 | `d86647191` |
| 726 | Generalized Ramanujan | [`JointAvoidance`](lean/Conjectures/GeneralizedRamanujan/JointAvoidance.lean) | 30 | 0 | `4b018ae45` |
| 727 | Generalized Ramanujan | [`CompactDeterminantTest`](lean/Conjectures/GeneralizedRamanujan/CompactDeterminantTest.lean) | 30 | 0 | `a8f4606eb` |
| 728 | BSD | [`PortBsd386MassDispersion`](lean/Conjectures/Bsd/PortBsd386MassDispersion.lean) | 30 | 0 | `afc2afeef` |
| 729 | Goldbach | [`BlueRoughStripSmallRadicalSecondMomentCertificate`](lean/Conjectures/Goldbach/BlueRoughStripSmallRadicalSecondMomentCertificate.lean) | 30 | 0 | `d5cc63786` |
| 730 | Open Problems from arXiv | [`EvenBandGroupedCoefficientSharpBudgetSynthesis`](lean/Conjectures/ArxivProblems/EvenBandGroupedCoefficientSharpBudgetSynthesis.lean) | 30 | 0 | `b45f247cb` |
| 731 | The Kourovka Notebook | [`UniformLogClassBoundOrderMulClassSizeDvdCard`](lean/Conjectures/Kourovka/UniformLogClassBoundOrderMulClassSizeDvdCard.lean) | 30 | 0 | `13f5648da` |
| 732 | Center Manuscripts | [`HawthornValeCipher`](lean/Conjectures/CenterManuscripts/HawthornValeCipher.lean) | 30 | 0 | `b9bfc3db0` |
| 733 | MOLS(10) | [`BellPartitionMomentTapestryCertificate`](lean/Conjectures/MolsTen/BellPartitionMomentTapestryCertificate.lean) | 30 | 0 | `f9a7db8b3` |
| 734 | BSD | [`PortArithmeticRadialOnehundredtwentyeightOnehundredtwentyninth`](lean/Conjectures/Bsd/PortArithmeticRadialOnehundredtwentyeightOnehundredtwentyninth.lean) | 30 | 0 | `74b7de483` |
| 735 | Global Langlands Reciprocity & Functoriality | [`DanusMovingRowDivisibility`](lean/Conjectures/LanglandsBridges/DanusMovingRowDivisibility.lean) | 30 | 0 | `77be5fb7d` |
| 736 | Goldbach | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` |
| 737 | BSD | [`ClosureP15RfIsCrossTotal`](lean/Conjectures/Bsd/ClosureP15RfIsCrossTotal.lean) | 29 | 1 | `5fb233c5c` |
| 738 | BSD | [`WaveeP347TransferStepInterval`](lean/Conjectures/Bsd/WaveeP347TransferStepInterval.lean) | 29 | 4 | `7db35bc84` |
| 739 | BSD | [`ClosureLabelEoqNewsvendorApi`](lean/Conjectures/Bsd/ClosureLabelEoqNewsvendorApi.lean) | 29 | 3 | `451553edd` |
| 740 | BSD | [`PortArithmeticRadialOnehundredthirteenOnehundredfourteenth`](lean/Conjectures/Bsd/PortArithmeticRadialOnehundredthirteenOnehundredfourteenth.lean) | 29 | 0 | `4ef33af33` |
| 741 | Goldbach | [`BsdClosureRadcomTwoCores`](lean/Conjectures/Goldbach/BsdClosureRadcomTwoCores.lean) | 28 | 0 | `1fa7f5117` |
| 742 | Goldbach | [`BsdClosureSeedProductionPnt`](lean/Conjectures/Goldbach/BsdClosureSeedProductionPnt.lean) | 28 | 0 | `9f60dcb94` |
| 743 | MOLS(10) | [`AzumaMartingaleVarianceIdentity`](lean/Conjectures/MolsTen/AzumaMartingaleVarianceIdentity.lean) | 28 | 0 | `e5a68b438` |
| 744 | BSD | [`ClosureLabelShamirLagrangeApi`](lean/Conjectures/Bsd/ClosureLabelShamirLagrangeApi.lean) | 28 | 3 | `8c4f5d6e6` |
| 745 | BSD | [`ClosureHwBudgetsDivert`](lean/Conjectures/Bsd/ClosureHwBudgetsDivert.lean) | 27 | 1 | `3fe2d473c` |
| 746 | Open Problems from Research Papers | [`GiugaPrescribedEightFactorValues`](lean/Conjectures/PaperProblems/GiugaPrescribedEightFactorValues.lean) | 27 | 0 | `e54aa426e` |
| 747 | MOLS(10) | [`TransversalPartitionMate`](lean/Conjectures/MolsTen/TransversalPartitionMate.lean) | 27 | 0 | `4ee8018fd` |
| 748 | BSD | [`ShaAvArenaEdgeCatalan`](lean/Conjectures/Bsd/ShaAvArenaEdgeCatalan.lean) | 27 | 3 | `1720a13a6` |
| 749 | MOLS(10) | [`EffectiveResistanceEnergyIdentity`](lean/Conjectures/MolsTen/EffectiveResistanceEnergyIdentity.lean) | 27 | 0 | `2475e7dfa` |
| 750 | Langlands Program | [`CentralQuotient`](lean/Conjectures/Langlands/CentralQuotient.lean) | 27 | 0 | `14871ab7d` |
| 751 | BSD | [`ClosureLabelOrderstatSpacingApi`](lean/Conjectures/Bsd/ClosureLabelOrderstatSpacingApi.lean) | 27 | 3 | `7b9fe5553` |
| 752 | BSD | [`PortCertifiedWeakComponent`](lean/Conjectures/Bsd/PortCertifiedWeakComponent.lean) | 27 | 0 | `49a9f978f` |
| 753 | Goldbach | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` |
| 754 | Goldbach | [`BsdClosureRadcomExpMulLe`](lean/Conjectures/Goldbach/BsdClosureRadcomExpMulLe.lean) | 26 | 0 | `d38aa252e` |
| 755 | BSD | [`BridgeLowerEcMrpC11C13ToShort`](lean/Conjectures/Bsd/BridgeLowerEcMrpC11C13ToShort.lean) | 26 | 1 | `0c7d8e60b` |
| 756 | Center Manuscripts | [`ChenDyadicRestriction`](lean/Conjectures/CenterManuscripts/ChenDyadicRestriction.lean) | 26 | 0 | `cd92e2c02` |
| 757 | BSD | [`WaveeP347TransferStepdataNormalization`](lean/Conjectures/Bsd/WaveeP347TransferStepdataNormalization.lean) | 26 | 4 | `b6d328b22` |
| 758 | BSD | [`WaveeP347TransferStepTelescoping`](lean/Conjectures/Bsd/WaveeP347TransferStepTelescoping.lean) | 26 | 4 | `d7ab5e853` |
| 759 | BSD | [`ClosureLabelCopulaFrechetApi`](lean/Conjectures/Bsd/ClosureLabelCopulaFrechetApi.lean) | 26 | 3 | `c2d0a5423` |
| 760 | Generalized Ramanujan | [`TorsorLayerCorrection`](lean/Conjectures/GeneralizedRamanujan/TorsorLayerCorrection.lean) | 26 | 0 | `f559de6fb` |
| 761 | Open Problems from Research Papers | [`MarkelDistinctProductOneThirteenthFifteenthPairOdd1`](lean/Conjectures/PaperProblems/MarkelDistinctProductOneThirteenthFifteenthPairOdd1.lean) | 26 | 0 | `dbb2a214c` |
| 762 | MOLS(10) | [`ViterbiPathProductBound`](lean/Conjectures/MolsTen/ViterbiPathProductBound.lean) | 26 | 0 | `99cd5b8fe` |
| 763 | Global Langlands Reciprocity & Functoriality | [`DanusPermutedVertexTrace`](lean/Conjectures/LanglandsBridges/DanusPermutedVertexTrace.lean) | 26 | 0 | `38a0d512f` |
| 764 | Open Problems from Research Papers | [`MarkelDistinctInvertingPowers`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingPowers.lean) | 25 | 0 | `7d0483b56` |
| 765 | Generalized Ramanujan | [`CompletionTransport`](lean/Conjectures/GeneralizedRamanujan/CompletionTransport.lean) | 25 | 1 | `035ff2397` |
| 766 | Generalized Ramanujan | [`DeligneRootGeneration`](lean/Conjectures/GeneralizedRamanujan/DeligneRootGeneration.lean) | 25 | 0 | `f0b5f4465` |
| 767 | Generalized Ramanujan | [`FiniteResidueAgreement`](lean/Conjectures/GeneralizedRamanujan/FiniteResidueAgreement.lean) | 25 | 0 | `c03b2c0ee` |
| 768 | Global Langlands Reciprocity & Functoriality | [`DanusFourOrderGraphTerm`](lean/Conjectures/LanglandsBridges/DanusFourOrderGraphTerm.lean) | 25 | 0 | `e67bb273b` |
| 769 | Open Problems from Research Papers | [`MarkelDistinctExistsOddPrimeDvd`](lean/Conjectures/PaperProblems/MarkelDistinctExistsOddPrimeDvd.lean) | 24 | 0 | `6c0966826` |
| 770 | BSD | [`WavefC09SkyVolBlockSwapBound`](lean/Conjectures/Bsd/WavefC09SkyVolBlockSwapBound.lean) | 24 | 1 | `4b6350bec` |
| 771 | BSD | [`ClosureLabelAndersonAccelerationApi`](lean/Conjectures/Bsd/ClosureLabelAndersonAccelerationApi.lean) | 24 | 3 | `b79be19da` |
| 772 | MOLS(10) | [`MerkleTreeProofCountingBound`](lean/Conjectures/MolsTen/MerkleTreeProofCountingBound.lean) | 24 | 0 | `e36359479` |
| 773 | BSD | [`ClosureLabelPaddedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelPaddedMergeSortApi.lean) | 24 | 3 | `e22671038` |
| 774 | BSD | [`W28ValidTransportPriceBoundUnifiedYkerTaylorGlobalJetHarmonic`](lean/Conjectures/Bsd/W28ValidTransportPriceBoundUnifiedYkerTaylorGlobalJetHarmonic.lean) | 24 | 2 | `b5922a8c0` |
| 775 | Generalized Ramanujan | [`DeligneWeilRecovery`](lean/Conjectures/GeneralizedRamanujan/DeligneWeilRecovery.lean) | 23 | 0 | `ca5d631af` |
| 776 | MOLS(10) | [`NoOrthogonalPairOrderTwo`](lean/Conjectures/MolsTen/NoOrthogonalPairOrderTwo.lean) | 22 | 0 | `32c50c23f` |
| 777 | BSD | [`WavebMixRestorationCoreReductionV2`](lean/Conjectures/Bsd/WavebMixRestorationCoreReductionV2.lean) | 22 | 1 | `f50581cb2` |
| 778 | BSD | [`ShaAvArenaEdgeMatching`](lean/Conjectures/Bsd/ShaAvArenaEdgeMatching.lean) | 22 | 3 | `8dbd9a554` |
| 779 | BSD | [`ShaAvArenaEdgeCovering`](lean/Conjectures/Bsd/ShaAvArenaEdgeCovering.lean) | 22 | 3 | `a7bf76e25` |
| 780 | The Kourovka Notebook | [`UniformLogClassBoundProductCard`](lean/Conjectures/Kourovka/UniformLogClassBoundProductCard.lean) | 22 | 0 | `72054af11` |
| 781 | Steiner System S(4,5,21) | [`PairCount51`](lean/Conjectures/SteinerFourFiveTwentyOne/PairCount51.lean) | 22 | 0 | `bece9af66` |
| 782 | BSD | [`ClosureMegaMixReturnsThm`](lean/Conjectures/Bsd/ClosureMegaMixReturnsThm.lean) | 21 | 1 | `99b27e41c` |
| 783 | Langlands Program | [`EllipticImage`](lean/Conjectures/Langlands/EllipticImage.lean) | 21 | 0 | `59050ef75` |
| 784 | MOLS(10) | [`PagerankStationaryConservationIdentity`](lean/Conjectures/MolsTen/PagerankStationaryConservationIdentity.lean) | 21 | 0 | `d1ad7adfd` |
| 785 | MOLS(10) | [`JacksonNetworkTrafficEquationIdentity`](lean/Conjectures/MolsTen/JacksonNetworkTrafficEquationIdentity.lean) | 21 | 0 | `d76ff1387` |
| 786 | MOLS(10) | [`GradientClippingNormScalingBound`](lean/Conjectures/MolsTen/GradientClippingNormScalingBound.lean) | 21 | 0 | `4e4d2aa2b` |
| 787 | Center Manuscripts | [`RankWeakBsdFromEntireOrderBounds`](lean/Conjectures/CenterManuscripts/RankWeakBsdFromEntireOrderBounds.lean) | 21 | 0 | `d3eb55878` |
| 788 | Center Manuscripts | [`LocalDenominatorPrecision`](lean/Conjectures/CenterManuscripts/LocalDenominatorPrecision.lean) | 20 | 0 | `d4e76e0a2` |
| 789 | Center Manuscripts | [`LocalCosetWitnessBound`](lean/Conjectures/CenterManuscripts/LocalCosetWitnessBound.lean) | 20 | 0 | `5849d2800` |
| 790 | BSD (refutation) | [`Refute692898810d69e8d2783c6428`](lean/Conjectures/Cuts/Refute692898810d69e8d2783c6428.lean) | 20 | 1 | `951372864` |
| 791 | Open Problems from Research Papers | [`GiugaPrescribedSmallValues`](lean/Conjectures/PaperProblems/GiugaPrescribedSmallValues.lean) | 20 | 0 | `1c63eb631` |
| 792 | BSD | [`LowerP317BookCompactTheoryV2`](lean/Conjectures/Bsd/LowerP317BookCompactTheoryV2.lean) | 20 | 1 | `cdc6e2249` |
| 793 | Open Problems from Research Papers | [`MarkelDistinctCommutatorNeBot`](lean/Conjectures/PaperProblems/MarkelDistinctCommutatorNeBot.lean) | 20 | 0 | `1a85a1aad` |
| 794 | Langlands Program | [`OddAlternating`](lean/Conjectures/Langlands/OddAlternating.lean) | 20 | 0 | `3d8d6ac77` |
| 795 | Generalized Ramanujan | [`DeterminantDefect`](lean/Conjectures/GeneralizedRamanujan/DeterminantDefect.lean) | 20 | 0 | `e73546cd9` |
| 796 | Generalized Ramanujan | [`DegreeResidues`](lean/Conjectures/GeneralizedRamanujan/DegreeResidues.lean) | 20 | 0 | `499a0ea17` |
| 797 | BSD | [`ClosureLabelSimpsonRuleApi`](lean/Conjectures/Bsd/ClosureLabelSimpsonRuleApi.lean) | 20 | 3 | `983168e36` |
| 798 | Goldbach | [`FocusThreeBandCostIdentity`](lean/Conjectures/Goldbach/FocusThreeBandCostIdentity.lean) | 20 | 0 | `f20b38905` |
| 799 | BSD | [`PortWeakNumberFieldOfComponents`](lean/Conjectures/Bsd/PortWeakNumberFieldOfComponents.lean) | 20 | 0 | `a40749d17` |
| 800 | BSD | [`PortCertifiedWeakRationalOrderNumberFieldShaLeadingRational`](lean/Conjectures/Bsd/PortCertifiedWeakRationalOrderNumberFieldShaLeadingRational.lean) | 20 | 0 | `2bee7b55a` |
| 801 | Global Langlands Reciprocity & Functoriality | [`DanusOppositionCentralSplitting`](lean/Conjectures/LanglandsBridges/DanusOppositionCentralSplitting.lean) | 20 | 0 | `9a7e5205b` |
| 802 | BSD | [`ClosureMegaMixTransferApi`](lean/Conjectures/Bsd/ClosureMegaMixTransferApi.lean) | 19 | 1 | `7249e97bd` |
| 803 | BSD | [`ClosureMegaMixComparisonThm`](lean/Conjectures/Bsd/ClosureMegaMixComparisonThm.lean) | 19 | 1 | `33a9af781` |
| 804 | BSD | [`ClosureMegaMixConstruction`](lean/Conjectures/Bsd/ClosureMegaMixConstruction.lean) | 19 | 1 | `4eecddd2e` |
| 805 | BSD | [`WaveeP347TransferPipelineReduction`](lean/Conjectures/Bsd/WaveeP347TransferPipelineReduction.lean) | 19 | 4 | `4e529f80e` |
| 806 | MOLS(10) | [`OddOrderGroupOrthogonalMate`](lean/Conjectures/MolsTen/OddOrderGroupOrthogonalMate.lean) | 19 | 0 | `425e073eb` |
| 807 | BSD | [`WavefC09SkyVolCalculus`](lean/Conjectures/Bsd/WavefC09SkyVolCalculus.lean) | 19 | 1 | `5138640dd` |
| 808 | BSD | [`LowerP277C07OperationTheoryV2`](lean/Conjectures/Bsd/LowerP277C07OperationTheoryV2.lean) | 19 | 1 | `4fbe5524b` |
| 809 | Langlands Program | [`AsaiConjugation`](lean/Conjectures/Langlands/AsaiConjugation.lean) | 19 | 0 | `63ed1335b` |
| 810 | BSD | [`ClosureLabelCouponCrpApi`](lean/Conjectures/Bsd/ClosureLabelCouponCrpApi.lean) | 19 | 3 | `48bb0fb6f` |
| 811 | MOLS(10) | [`WeightDecayShrinkageIdentity`](lean/Conjectures/MolsTen/WeightDecayShrinkageIdentity.lean) | 19 | 0 | `38b5a0454` |
| 812 | MOLS(10) | [`DeltaEncodingTelescopingIdentity`](lean/Conjectures/MolsTen/DeltaEncodingTelescopingIdentity.lean) | 19 | 0 | `0e61feb1a` |
| 813 | MOLS(10) | [`BatchNormalizationVarianceIdentity`](lean/Conjectures/MolsTen/BatchNormalizationVarianceIdentity.lean) | 19 | 0 | `1618a12cb` |
| 814 | MOLS(10) | [`SampleCompressionPredictorPigeonholeCertificate`](lean/Conjectures/MolsTen/SampleCompressionPredictorPigeonholeCertificate.lean) | 19 | 0 | `b8f7847c8` |
| 815 | Goldbach | [`BsdClosureRadcomSeedC03bCoh`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03bCoh.lean) | 18 | 0 | `fae2e91b1` |
| 816 | BSD | [`ClosureHwLayoutAssemblyExists`](lean/Conjectures/Bsd/ClosureHwLayoutAssemblyExists.lean) | 18 | 3 | `71f057ec7` |
| 817 | MOLS(10) | [`BloomFilterOccupancyBound`](lean/Conjectures/MolsTen/BloomFilterOccupancyBound.lean) | 18 | 0 | `d59f90093` |
| 818 | Open Problems from arXiv | [`EvenBandGcdAssembly`](lean/Conjectures/ArxivProblems/EvenBandGcdAssembly.lean) | 18 | 0 | `910f2b724` |
| 819 | Zero-Error Capacity & Covering Codes | [`ProductIndependentSetCertificate`](lean/Conjectures/ZeroErrorCodes/ProductIndependentSetCertificate.lean) | 18 | 0 | `7548f1a43` |
| 820 | BSD | [`DeltaMinNonzeroApi`](lean/Conjectures/Bsd/DeltaMinNonzeroApi.lean) | 18 | 0 | `a65eba9c6` |
| 821 | Center Manuscripts | [`DamsonSorrelThicket`](lean/Conjectures/CenterManuscripts/DamsonSorrelThicket.lean) | 18 | 0 | `6dbe78024` |
| 822 | Goldbach | [`BsdClosureRadcomSeedC03aCat`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03aCat.lean) | 17 | 0 | `380662fdb` |
| 823 | Goldbach | [`BsdClosureRadcomSeedEcTowerA`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerA.lean) | 17 | 0 | `6c0a2fc26` |
| 824 | BSD | [`ClosureEctowerStandardDoubledOfZeroDiagonal`](lean/Conjectures/Bsd/ClosureEctowerStandardDoubledOfZeroDiagonal.lean) | 17 | 1 | `008b82a2f` |
| 825 | BSD | [`ShaV3DescentAndReduceToSeed`](lean/Conjectures/Bsd/ShaV3DescentAndReduceToSeed.lean) | 17 | 1 | `f89e5b992` |
| 826 | MOLS(10) | [`AbelianOrthomorphismMate`](lean/Conjectures/MolsTen/AbelianOrthomorphismMate.lean) | 17 | 0 | `03e08cbd5` |
| 827 | BSD | [`LowerFinalHorizRealizeContract`](lean/Conjectures/Bsd/LowerFinalHorizRealizeContract.lean) | 17 | 1 | `6c5542608` |
| 828 | Langlands Program | [`ConeTail`](lean/Conjectures/Langlands/ConeTail.lean) | 17 | 0 | `5b1f11c01` |
| 829 | MOLS(10) | [`RingAllReduceCommunicationCountingIdentity`](lean/Conjectures/MolsTen/RingAllReduceCommunicationCountingIdentity.lean) | 17 | 0 | `3944d02e8` |
| 830 | BSD | [`ClosureLabelFibonacciMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelFibonacciMergeSortApi.lean) | 17 | 3 | `3ba00b992` |
| 831 | The Kourovka Notebook | [`UniformLogClassBoundAbelianLogClassBound`](lean/Conjectures/Kourovka/UniformLogClassBoundAbelianLogClassBound.lean) | 17 | 0 | `53aaa0794` |
| 832 | Goldbach | [`LiLiuWindowSignedObstructionCertificate`](lean/Conjectures/Goldbach/LiLiuWindowSignedObstructionCertificate.lean) | 17 | 0 | `0fd43aeaf` |
| 833 | Center Manuscripts | [`SlateHeronCompass`](lean/Conjectures/CenterManuscripts/SlateHeronCompass.lean) | 17 | 0 | `a909ff750` |
| 834 | Global Langlands Reciprocity & Functoriality | [`DanusStalkTensorReflection`](lean/Conjectures/LanglandsBridges/DanusStalkTensorReflection.lean) | 17 | 0 | `dd6c6264d` |
| 835 | Goldbach | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` |
| 836 | Langlands Program | [`DiscriminantCharacter`](lean/Conjectures/Langlands/DiscriminantCharacter.lean) | 16 | 0 | `da6a4c354` |
| 837 | BSD | [`ClosureLabelCrtGarnerApi`](lean/Conjectures/Bsd/ClosureLabelCrtGarnerApi.lean) | 16 | 3 | `4c58bff65` |
| 838 | MOLS(10) | [`LookaheadSlowWeightIdentity`](lean/Conjectures/MolsTen/LookaheadSlowWeightIdentity.lean) | 16 | 0 | `edca9d7e7` |
| 839 | BSD | [`ClosureLabelBronzedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBronzedMergeSortApi.lean) | 16 | 3 | `4eae77fe9` |
| 840 | BSD | [`ClosureLabelShavedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelShavedMergeSortApi.lean) | 16 | 3 | `4f014656f` |
| 841 | BSD | [`ClosureHwSignedCancellationExcess`](lean/Conjectures/Bsd/ClosureHwSignedCancellationExcess.lean) | 16 | 1 | `5cb7a1d0f` |
| 842 | BSD | [`WavecChartColumnsWeave`](lean/Conjectures/Bsd/WavecChartColumnsWeave.lean) | 15 | 1 | `0f56b058c` |
| 843 | BSD (refutation) | [`Refute1cbb3d9ab52e56b8eb16aa9d`](lean/Conjectures/Cuts/Refute1cbb3d9ab52e56b8eb16aa9d.lean) | 15 | 1 | `0788aba2a` |
| 844 | 3n+1 (Collatz) | [`SyracuseValuationResidues`](lean/Conjectures/Collatz/SyracuseValuationResidues.lean) | 15 | 0 | `3fd8550d5` |
| 845 | BSD | [`LowerFinalShortCurveAdapter`](lean/Conjectures/Bsd/LowerFinalShortCurveAdapter.lean) | 15 | 1 | `d6d7c9df9` |
| 846 | Generalized Ramanujan | [`LatticeDifference`](lean/Conjectures/GeneralizedRamanujan/LatticeDifference.lean) | 15 | 0 | `b6a1db1a8` |
| 847 | Langlands Program | [`OuterProjection`](lean/Conjectures/Langlands/OuterProjection.lean) | 15 | 0 | `2fd6d9c84` |
| 848 | BSD | [`ClosureLabelSqrtDecompositionApi`](lean/Conjectures/Bsd/ClosureLabelSqrtDecompositionApi.lean) | 15 | 3 | `358c84033` |
| 849 | BSD | [`ClosureLabelOscillatingMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelOscillatingMergeSortApi.lean) | 15 | 3 | `887c0726f` |
| 850 | MOLS(10) | [`ExponentialMovingAverageIdentity`](lean/Conjectures/MolsTen/ExponentialMovingAverageIdentity.lean) | 15 | 0 | `394177245` |
| 851 | MOLS(10) | [`FiniteElementStiffnessAssemblyIdentity`](lean/Conjectures/MolsTen/FiniteElementStiffnessAssemblyIdentity.lean) | 15 | 0 | `a903acab1` |
| 852 | Open Problems from arXiv | [`CayleyFourCoveredCasesAssemblyColoring`](lean/Conjectures/ArxivProblems/CayleyFourCoveredCasesAssemblyColoring.lean) | 15 | 3 | `3abb0b6f4` |
| 853 | BSD | [`PortCertifiedWeakRational`](lean/Conjectures/Bsd/PortCertifiedWeakRational.lean) | 15 | 0 | `622aca67e` |
| 854 | Center Manuscripts | [`CedarQuillMeadow`](lean/Conjectures/CenterManuscripts/CedarQuillMeadow.lean) | 15 | 0 | `0f67ec578` |
| 855 | Goldbach | [`BsdClosureRadcomSeedEcTowerB`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerB.lean) | 14 | 0 | `eb390be5e` |
| 856 | MOLS(10) | [`OddOrderGroupCompleteMappingExplicit`](lean/Conjectures/MolsTen/OddOrderGroupCompleteMappingExplicit.lean) | 14 | 0 | `b871126dd` |
| 857 | Langlands Program | [`AsaiSquare`](lean/Conjectures/Langlands/AsaiSquare.lean) | 14 | 0 | `45e3f20e0` |
| 858 | MOLS(10) | [`DiscreteHarmonicMaximumPrinciple`](lean/Conjectures/MolsTen/DiscreteHarmonicMaximumPrinciple.lean) | 14 | 0 | `2e6be67a3` |
| 859 | MOLS(10) | [`AstarHeuristicConsistencyBound`](lean/Conjectures/MolsTen/AstarHeuristicConsistencyBound.lean) | 14 | 0 | `e7537645b` |
| 860 | MOLS(10) | [`VolumeRenderingWeightIdentity`](lean/Conjectures/MolsTen/VolumeRenderingWeightIdentity.lean) | 14 | 0 | `b66c373ac` |
| 861 | BSD | [`ClosureLabelBrushedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBrushedMergeSortApi.lean) | 14 | 3 | `2808e9874` |
| 862 | BSD | [`ShaAvArenaEdgeFreivalds`](lean/Conjectures/Bsd/ShaAvArenaEdgeFreivalds.lean) | 14 | 3 | `b0736feb5` |
| 863 | Gaussian Beal Equation | [`QuarticElevenNormBound`](lean/Conjectures/GaussianBeal/QuarticElevenNormBound.lean) | 14 | 0 | `9c99c9ba3` |
| 864 | BSD | [`PortLfunctionRationalOfNumberField`](lean/Conjectures/Bsd/PortLfunctionRationalOfNumberField.lean) | 14 | 0 | `5d9532138` |
| 865 | Goldbach | [`FiniteMinorFixed105DstarCertificate`](lean/Conjectures/Goldbach/FiniteMinorFixed105DstarCertificate.lean) | 14 | 0 | `5394bb63b` |
| 866 | Goldbach | [`RoughGaussianOrderedCollisionUpperCertificate`](lean/Conjectures/Goldbach/RoughGaussianOrderedCollisionUpperCertificate.lean) | 14 | 0 | `9680185af` |
| 867 | Center Manuscripts | [`UnitEnlargeSupport`](lean/Conjectures/CenterManuscripts/UnitEnlargeSupport.lean) | 13 | 0 | `3f97cddf3` |
| 868 | Goldbach | [`LiouvilleDoubleSquareFactorInvariant`](lean/Conjectures/Goldbach/LiouvilleDoubleSquareFactorInvariant.lean) | 13 | 0 | `cbab10eb5` |
| 869 | MOLS(10) | [`NormalizedSecondRowDerangement`](lean/Conjectures/MolsTen/NormalizedSecondRowDerangement.lean) | 13 | 0 | `7a4a4c921` |
| 870 | MOLS(10) | [`OddOrderCompleteMapping`](lean/Conjectures/MolsTen/OddOrderCompleteMapping.lean) | 13 | 0 | `0d9d84b42` |
| 871 | MOLS(10) | [`LatinSymbolExistsUnique`](lean/Conjectures/MolsTen/LatinSymbolExistsUnique.lean) | 13 | 0 | `be765fd66` |
| 872 | MOLS(10) | [`PriceEquation`](lean/Conjectures/MolsTen/PriceEquation.lean) | 13 | 0 | `7d7b265e8` |
| 873 | Generalized Ramanujan | [`ExtremeWeight`](lean/Conjectures/GeneralizedRamanujan/ExtremeWeight.lean) | 13 | 0 | `1389f3e01` |
| 874 | Generalized Ramanujan | [`DegreeTwist`](lean/Conjectures/GeneralizedRamanujan/DegreeTwist.lean) | 13 | 0 | `b0b476bea` |
| 875 | MOLS(10) | [`ProximalPolicyClippingCertificate`](lean/Conjectures/MolsTen/ProximalPolicyClippingCertificate.lean) | 13 | 0 | `d5c33fd80` |
| 876 | MOLS(10) | [`MixtureOfExpertsRoutingCountingBound`](lean/Conjectures/MolsTen/MixtureOfExpertsRoutingCountingBound.lean) | 13 | 0 | `e092b6a68` |
| 877 | MOLS(10) | [`LdpcParityCheckDoubleCountingBound`](lean/Conjectures/MolsTen/LdpcParityCheckDoubleCountingBound.lean) | 13 | 0 | `c62dedfde` |
| 878 | MOLS(10) | [`OrthogonalLatinSquarePairBijectionCertificate`](lean/Conjectures/MolsTen/OrthogonalLatinSquarePairBijectionCertificate.lean) | 13 | 0 | `ef0cd64de` |
| 879 | MOLS(10) | [`SymbolPermutationOrthogonalityCertificate`](lean/Conjectures/MolsTen/SymbolPermutationOrthogonalityCertificate.lean) | 13 | 0 | `efc4898ea` |
| 880 | Goldbach | [`Chi4StaggeredSieveUniformMarginCertificate`](lean/Conjectures/Goldbach/Chi4StaggeredSieveUniformMarginCertificate.lean) | 13 | 0 | `17a25e2b9` |
| 881 | Goldbach | [`BsdClosureRadcomDerivRightShift`](lean/Conjectures/Goldbach/BsdClosureRadcomDerivRightShift.lean) | 12 | 0 | `32afe6cbf` |
| 882 | Goldbach | [`BsdClosureEcSlopeOfNe`](lean/Conjectures/Goldbach/BsdClosureEcSlopeOfNe.lean) | 12 | 0 | `bffe10dbf` |
| 883 | MOLS(10) | [`GradientDescentLemma`](lean/Conjectures/MolsTen/GradientDescentLemma.lean) | 12 | 0 | `0a216ca8a` |
| 884 | Generalized Ramanujan | [`OpenOrbit`](lean/Conjectures/GeneralizedRamanujan/OpenOrbit.lean) | 12 | 0 | `597fa2a52` |
| 885 | Langlands Program | [`TensorSpectrum`](lean/Conjectures/Langlands/TensorSpectrum.lean) | 12 | 0 | `22d571bd0` |
| 886 | Langlands Program | [`CocycleLaw`](lean/Conjectures/Langlands/CocycleLaw.lean) | 12 | 0 | `055b4755e` |
| 887 | Langlands Program (refutation) | [`Refute1ae7de938d8943b77b773b2a`](lean/Conjectures/Cuts/Refute1ae7de938d8943b77b773b2a.lean) | 12 | 0 | `3fbc877f2` |
| 888 | MOLS(10) | [`SpectralNormalizationScalingBound`](lean/Conjectures/MolsTen/SpectralNormalizationScalingBound.lean) | 12 | 0 | `f5537f85f` |
| 889 | MOLS(10) | [`LsmCompactionGeometricBound`](lean/Conjectures/MolsTen/LsmCompactionGeometricBound.lean) | 12 | 0 | `9e107d51f` |
| 890 | MOLS(10) | [`AdaptiveComputationHaltingBound`](lean/Conjectures/MolsTen/AdaptiveComputationHaltingBound.lean) | 12 | 0 | `459753a19` |
| 891 | Center Manuscripts | [`HqqPairedTwistsPtWitnessNe`](lean/Conjectures/CenterManuscripts/HqqPairedTwistsPtWitnessNe.lean) | 12 | 0 | `cd05982ee` |
| 892 | Goldbach | [`LiLiuMissPositiveRankCertificate`](lean/Conjectures/Goldbach/LiLiuMissPositiveRankCertificate.lean) | 12 | 0 | `829355f56` |
| 893 | Goldbach | [`BlueType2B22FarGapResidualCertificate`](lean/Conjectures/Goldbach/BlueType2B22FarGapResidualCertificate.lean) | 12 | 0 | `6a1309645` |
| 894 | Goldbach | [`TernaryWitnessPrimeMidpointInsertionCertificate`](lean/Conjectures/Goldbach/TernaryWitnessPrimeMidpointInsertionCertificate.lean) | 12 | 0 | `aa8ee0135` |
| 895 | Goldbach | [`B13NondividingResidueOuterCertificate`](lean/Conjectures/Goldbach/B13NondividingResidueOuterCertificate.lean) | 12 | 0 | `8cfeebf09` |
| 896 | Goldbach | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` |
| 897 | Goldbach | [`LiouvilleCubeEqualsSelf`](lean/Conjectures/Goldbach/LiouvilleCubeEqualsSelf.lean) | 11 | 0 | `34865f1a6` |
| 898 | BSD | [`ShaAvStarEuclideanCircumcenterpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanCircumcenterpoint.lean) | 11 | 3 | `ece6175c0` |
| 899 | Goldbach's Other Conjecture | [`PortFiniteOfThirdException`](lean/Conjectures/GoldbachOther/PortFiniteOfThirdException.lean) | 11 | 0 | `b9a48fdd7` |
| 900 | Goldbach | [`LiouvilleSquareCofactorInvariant`](lean/Conjectures/Goldbach/LiouvilleSquareCofactorInvariant.lean) | 10 | 0 | `08e201aed` |
| 901 | BSD | [`ShaAvStarEuclideanBrianchon`](lean/Conjectures/Bsd/ShaAvStarEuclideanBrianchon.lean) | 10 | 3 | `7eab994f7` |
| 902 | MOLS(10) | [`LittleLawOccupancyCounting`](lean/Conjectures/MolsTen/LittleLawOccupancyCounting.lean) | 10 | 0 | `babc5e670` |
| 903 | BSD | [`ShaAvStarEuclideanPoncelet`](lean/Conjectures/Bsd/ShaAvStarEuclideanPoncelet.lean) | 10 | 3 | `0911adbc7` |
| 904 | Goldbach | [`RoughGaussianFirstMassLowerCertificate`](lean/Conjectures/Goldbach/RoughGaussianFirstMassLowerCertificate.lean) | 10 | 0 | `a83b7492f` |
| 905 | Goldbach | [`PythagoreanShiftSharedMarginalsCertificate`](lean/Conjectures/Goldbach/PythagoreanShiftSharedMarginalsCertificate.lean) | 10 | 0 | `8a9602df3` |
| 906 | Goldbach | [`BlueCentralChenSmallFactorCapCertificate`](lean/Conjectures/Goldbach/BlueCentralChenSmallFactorCapCertificate.lean) | 10 | 0 | `341323d5d` |
| 907 | Goldbach | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` |
| 908 | Goldbach | [`LiouvilleFourthPowerUnitSign`](lean/Conjectures/Goldbach/LiouvilleFourthPowerUnitSign.lean) | 9 | 0 | `4b3e3236a` |
| 909 | Goldbach | [`LiouvilleSquaredSquareSign`](lean/Conjectures/Goldbach/LiouvilleSquaredSquareSign.lean) | 9 | 0 | `f6e7d9a04` |
| 910 | BSD | [`UpperAsmCoreAirportV1`](lean/Conjectures/Bsd/UpperAsmCoreAirportV1.lean) | 9 | 1 | `bd7ef222b` |
| 911 | MOLS(10) | [`ChebyshevSumInequality`](lean/Conjectures/MolsTen/ChebyshevSumInequality.lean) | 9 | 0 | `509f57e18` |
| 912 | Generalized Ramanujan | [`CompactReflection`](lean/Conjectures/GeneralizedRamanujan/CompactReflection.lean) | 9 | 0 | `a8b96b35d` |
| 913 | MOLS(10) | [`ShamirSecretSharingThresholdCountingBound`](lean/Conjectures/MolsTen/ShamirSecretSharingThresholdCountingBound.lean) | 9 | 0 | `776ccf6ee` |
| 914 | BSD | [`ShaAvStarEuclideanSine`](lean/Conjectures/Bsd/ShaAvStarEuclideanSine.lean) | 9 | 3 | `b24749e16` |
| 915 | BSD | [`ShaAvStarEuclideanInradius`](lean/Conjectures/Bsd/ShaAvStarEuclideanInradius.lean) | 9 | 3 | `d58c793df` |
| 916 | MOLS(10) | [`TransposeOrthogonalityCertificate`](lean/Conjectures/MolsTen/TransposeOrthogonalityCertificate.lean) | 9 | 0 | `12f3972c8` |
| 917 | The Kourovka Notebook | [`UniformLogClassBoundAbelianConjclassesCardEq`](lean/Conjectures/Kourovka/UniformLogClassBoundAbelianConjclassesCardEq.lean) | 9 | 0 | `550ca7a74` |
| 918 | Goldbach | [`SpectralPolynomialBoxCumulativeResidualCertificate`](lean/Conjectures/Goldbach/SpectralPolynomialBoxCumulativeResidualCertificate.lean) | 9 | 0 | `007d74897` |
| 919 | Goldbach | [`LinnikSinglePowerThirdSupportCertificate`](lean/Conjectures/Goldbach/LinnikSinglePowerThirdSupportCertificate.lean) | 9 | 0 | `6ab2c8060` |
| 920 | Goldbach | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` |
| 921 | Goldbach | [`BsdClosureRadcomAleLe`](lean/Conjectures/Goldbach/BsdClosureRadcomAleLe.lean) | 8 | 0 | `5356311a3` |
| 922 | BSD | [`ClosureP15RfBound`](lean/Conjectures/Bsd/ClosureP15RfBound.lean) | 8 | 1 | `9c8e31ca8` |
| 923 | BSD | [`LowerP277C08SplitSpineGlue`](lean/Conjectures/Bsd/LowerP277C08SplitSpineGlue.lean) | 8 | 3 | `e57c99f3e` |
| 924 | Open Problems from Research Papers | [`MarkelClassSizeBounds`](lean/Conjectures/PaperProblems/MarkelClassSizeBounds.lean) | 8 | 0 | `47433b123` |
| 925 | BSD | [`UpperEchoFlashResonance`](lean/Conjectures/Bsd/UpperEchoFlashResonance.lean) | 8 | 1 | `33550e3ad` |
| 926 | BSD | [`UpperAsmCoreFairwayV1`](lean/Conjectures/Bsd/UpperAsmCoreFairwayV1.lean) | 8 | 1 | `1ff852c12` |
| 927 | Generalized Ramanujan | [`GenericSlice`](lean/Conjectures/GeneralizedRamanujan/GenericSlice.lean) | 8 | 0 | `55604b871` |
| 928 | MOLS(10) | [`DouglasRachfordResidualIdentity`](lean/Conjectures/MolsTen/DouglasRachfordResidualIdentity.lean) | 8 | 0 | `fb65814e2` |
| 929 | MOLS(10) | [`DiffusionNoiseScheduleProductBound`](lean/Conjectures/MolsTen/DiffusionNoiseScheduleProductBound.lean) | 8 | 0 | `9cf45724b` |
| 930 | BSD | [`ShaAvStarEuclideanPedalpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanPedalpoint.lean) | 8 | 3 | `66bb6e311` |
| 931 | Center Manuscripts | [`HilbertRationalRankFromCertified`](lean/Conjectures/CenterManuscripts/HilbertRationalRankFromCertified.lean) | 8 | 0 | `a34a179a8` |
| 932 | Matrix Multiplication Rank | [`RestrictionBilinearCertificate`](lean/Conjectures/MatmulRank/RestrictionBilinearCertificate.lean) | 8 | 0 | `3de5d922f` |
| 933 | Open Problems from Research Papers | [`MarkelQuotientClassCountLe`](lean/Conjectures/PaperProblems/MarkelQuotientClassCountLe.lean) | 8 | 0 | `3fbe2431f` |
| 934 | MOLS(10) | [`DecisionTreeSortingLowerBound`](lean/Conjectures/MolsTen/DecisionTreeSortingLowerBound.lean) | 7 | 0 | `fedb6a060` |
| 935 | Goldbach | [`BlueDyadicRoughDampedMarginCertificate`](lean/Conjectures/Goldbach/BlueDyadicRoughDampedMarginCertificate.lean) | 7 | 0 | `80aaf6da6` |
| 936 | Goldbach | [`BsdClosureRadcomAleOfEps`](lean/Conjectures/Goldbach/BsdClosureRadcomAleOfEps.lean) | 6 | 0 | `c03b3016e` |
| 937 | BSD | [`ClosureCohRhoRf`](lean/Conjectures/Bsd/ClosureCohRhoRf.lean) | 6 | 1 | `edf7868ee` |
| 938 | BSD | [`ClosureCohIsrf`](lean/Conjectures/Bsd/ClosureCohIsrf.lean) | 6 | 1 | `6a584102f` |
| 939 | BSD | [`ClosureP15RestrictionTheory`](lean/Conjectures/Bsd/ClosureP15RestrictionTheory.lean) | 6 | 1 | `a69f1174a` |
| 940 | BSD | [`ClosureP15RfDefect`](lean/Conjectures/Bsd/ClosureP15RfDefect.lean) | 6 | 1 | `a0c56977f` |
| 941 | BSD | [`ClosureP15RfMult`](lean/Conjectures/Bsd/ClosureP15RfMult.lean) | 6 | 1 | `0082dc34b` |
| 942 | BSD | [`ClosureP15RfRho`](lean/Conjectures/Bsd/ClosureP15RfRho.lean) | 6 | 1 | `18bf2badc` |
| 943 | Goldbach | [`SquaresModEightValues`](lean/Conjectures/Goldbach/SquaresModEightValues.lean) | 6 | 0 | `7529db734` |
| 944 | Open Problems from Research Papers | [`MarkelClassEquation`](lean/Conjectures/PaperProblems/MarkelClassEquation.lean) | 6 | 0 | `61093e77d` |
| 945 | MOLS(10) | [`LawvereFixedPointTheorem`](lean/Conjectures/MolsTen/LawvereFixedPointTheorem.lean) | 6 | 0 | `50dbb31b3` |
| 946 | Prime Certificates | [`NonresidueCert139104940714063`](lean/Conjectures/PrimeCertificates/NonresidueCert139104940714063.lean) | 6 | 0 | `c2a4ef1c6` |
| 947 | MOLS(10) | [`VerletReversibilityIdentity`](lean/Conjectures/MolsTen/VerletReversibilityIdentity.lean) | 6 | 0 | `76620d0e0` |
| 948 | Prime Certificates | [`Terndet98289070630026311522646756463905514442`](lean/Conjectures/PrimeCertificates/Terndet98289070630026311522646756463905514442.lean) | 6 | 0 | `d0bad39eb` |
| 949 | MOLS(10) | [`GradientClippingNormBound`](lean/Conjectures/MolsTen/GradientClippingNormBound.lean) | 6 | 0 | `5da8d208b` |
| 950 | Goldbach | [`FrontierAntispikeShiftTransferCertificate`](lean/Conjectures/Goldbach/FrontierAntispikeShiftTransferCertificate.lean) | 6 | 0 | `5c3b4bf5c` |
| 951 | Center Manuscripts | [`HqqSeventeenPolyMergeCoeff`](lean/Conjectures/CenterManuscripts/HqqSeventeenPolyMergeCoeff.lean) | 6 | 0 | `8c7ab5b68` |
| 952 | Center Manuscripts | [`HqqPairedTwistsOkProductSquarefree`](lean/Conjectures/CenterManuscripts/HqqPairedTwistsOkProductSquarefree.lean) | 6 | 0 | `f796e6099` |
| 953 | Goldbach | [`BinaryShiftSharedExponentCertificate`](lean/Conjectures/Goldbach/BinaryShiftSharedExponentCertificate.lean) | 6 | 0 | `417e8f463` |
| 954 | Goldbach | [`Gn24BistableWallNarcissus`](lean/Conjectures/Goldbach/Gn24BistableWallNarcissus.lean) | 6 | 0 | `54c438c00` |
| 955 | Open Problems from Research Papers | [`MarkelClassSizeCentralizerIndex`](lean/Conjectures/PaperProblems/MarkelClassSizeCentralizerIndex.lean) | 5 | 0 | `24f6010f3` |
| 956 | Goldbach | [`LiLiuCentralPositiveObstructionCertificate`](lean/Conjectures/Goldbach/LiLiuCentralPositiveObstructionCertificate.lean) | 5 | 0 | `1402ad2cf` |
| 957 | Goldbach | [`B12SecondaryVaughanBilateralCertificate`](lean/Conjectures/Goldbach/B12SecondaryVaughanBilateralCertificate.lean) | 5 | 0 | `5b9ee6456` |
| 958 | Goldbach | [`BalancedChenPrimePairsCertificate`](lean/Conjectures/Goldbach/BalancedChenPrimePairsCertificate.lean) | 5 | 0 | `149695b76` |
| 959 | Goldbach | [`CubicBalancedGoldbachValuesCertificate`](lean/Conjectures/Goldbach/CubicBalancedGoldbachValuesCertificate.lean) | 5 | 0 | `c39779f9e` |
| 960 | Goldbach | [`ChenCommonPrimeTwoTargetsCertificate`](lean/Conjectures/Goldbach/ChenCommonPrimeTwoTargetsCertificate.lean) | 5 | 0 | `7d85ef71e` |
| 961 | Goldbach | [`ChenShortTargetWindowCertificate`](lean/Conjectures/Goldbach/ChenShortTargetWindowCertificate.lean) | 5 | 0 | `2842d6d33` |
| 962 | Goldbach | [`ChenTwoFactorWindowsCertificate`](lean/Conjectures/Goldbach/ChenTwoFactorWindowsCertificate.lean) | 5 | 0 | `3279fba5e` |
| 963 | Goldbach | [`BlueHeckeFiberShortDisplacementsCertificate`](lean/Conjectures/Goldbach/BlueHeckeFiberShortDisplacementsCertificate.lean) | 5 | 0 | `5cffc1fe0` |
| 964 | Goldbach | [`BlueRomanovLocalSmallShiftPairsCertificate`](lean/Conjectures/Goldbach/BlueRomanovLocalSmallShiftPairsCertificate.lean) | 5 | 0 | `4a827163f` |
| 965 | Goldbach | [`RomanovSeparatedBandSupportCertificate`](lean/Conjectures/Goldbach/RomanovSeparatedBandSupportCertificate.lean) | 5 | 0 | `b307f2563` |
| 966 | Goldbach | [`LinnikSinglePowerEscapeAtDoubleMissesCertificate`](lean/Conjectures/Goldbach/LinnikSinglePowerEscapeAtDoubleMissesCertificate.lean) | 5 | 0 | `6e6d98a87` |
| 967 | Goldbach | [`FixedWheelRenewalGapDriftCertificate`](lean/Conjectures/Goldbach/FixedWheelRenewalGapDriftCertificate.lean) | 5 | 0 | `c86b78a1a` |
| 968 | Goldbach | [`EisensteinTernaryGoldbachCertificate`](lean/Conjectures/Goldbach/EisensteinTernaryGoldbachCertificate.lean) | 5 | 0 | `9a89fe5a7` |
| 969 | Goldbach | [`PrimorialPrimitiveParityBlockEnergyCertificate`](lean/Conjectures/Goldbach/PrimorialPrimitiveParityBlockEnergyCertificate.lean) | 5 | 0 | `77c9d36fa` |
| 970 | Goldbach | [`GaussianNormPrimeAngleMinorTransferCertificate`](lean/Conjectures/Goldbach/GaussianNormPrimeAngleMinorTransferCertificate.lean) | 5 | 0 | `8470e07e0` |
| 971 | Goldbach | [`LiLiuSplitTwistedPairMassBudgetCertificate`](lean/Conjectures/Goldbach/LiLiuSplitTwistedPairMassBudgetCertificate.lean) | 5 | 0 | `d60bda85e` |
| 972 | Goldbach | [`LinnikOneCarryShortPrimeFirstMomentCertificate`](lean/Conjectures/Goldbach/LinnikOneCarryShortPrimeFirstMomentCertificate.lean) | 5 | 0 | `ed6820364` |
| 973 | Goldbach | [`Watt1995MultiplicativeExceptionalMaassLargeSieveCertificate`](lean/Conjectures/Goldbach/Watt1995MultiplicativeExceptionalMaassLargeSieveCertificate.lean) | 5 | 0 | `8e5205b1f` |
| 974 | Goldbach | [`GouModFourBalancedMultiplierDispersionCertificate`](lean/Conjectures/Goldbach/GouModFourBalancedMultiplierDispersionCertificate.lean) | 5 | 0 | `0c96420cc` |
| 975 | Goldbach | [`AntQneg7QuadrantBinaryConjectureCertificate`](lean/Conjectures/Goldbach/AntQneg7QuadrantBinaryConjectureCertificate.lean) | 5 | 0 | `501ce7241` |
| 976 | Goldbach | [`AlpogeDyadicOddZeroAdditiveWindowCertificate`](lean/Conjectures/Goldbach/AlpogeDyadicOddZeroAdditiveWindowCertificate.lean) | 5 | 0 | `5e8e6def2` |
| 977 | Goldbach | [`AlpogeDetectiveCubicTraceLowerTransferCertificate`](lean/Conjectures/Goldbach/AlpogeDetectiveCubicTraceLowerTransferCertificate.lean) | 5 | 0 | `09b6d40cc` |
| 978 | Goldbach | [`CkSqrtUnconditionalLiouvilleCertificate`](lean/Conjectures/Goldbach/CkSqrtUnconditionalLiouvilleCertificate.lean) | 5 | 0 | `907056b50` |
| 979 | Goldbach | [`AnfLemoineOddPrimesOpenCertificate`](lean/Conjectures/Goldbach/AnfLemoineOddPrimesOpenCertificate.lean) | 5 | 0 | `63ee0f384` |
| 980 | Goldbach | [`FiniteStandardMiddleTo3999999999857269825Certificate`](lean/Conjectures/Goldbach/FiniteStandardMiddleTo3999999999857269825Certificate.lean) | 5 | 0 | `f42ac83e0` |
| 981 | Goldbach | [`NtqLegFixedCertificate`](lean/Conjectures/Goldbach/NtqLegFixedCertificate.lean) | 5 | 0 | `230a7eced` |
| 982 | Goldbach | [`Gn10RamseyFusionCertificate`](lean/Conjectures/Goldbach/Gn10RamseyFusionCertificate.lean) | 5 | 0 | `650355c3e` |
| 983 | Goldbach | [`Gn25AdaptiveSecondOrderBalanceCertificate`](lean/Conjectures/Goldbach/Gn25AdaptiveSecondOrderBalanceCertificate.lean) | 5 | 0 | `d02241b20` |
| 984 | Goldbach | [`Gn37StackedGraphGenusCertificate`](lean/Conjectures/Goldbach/Gn37StackedGraphGenusCertificate.lean) | 5 | 0 | `45ae0d8a1` |
| 985 | Sample Compression | [`UniformRoundingS7LatestTightenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7LatestTightenedWinnerCertificate.lean) | 5 | 0 | `16e89a423` |
| 986 | Goldbach | [`Gn57ScaledBinaryMantissaCertificate`](lean/Conjectures/Goldbach/Gn57ScaledBinaryMantissaCertificate.lean) | 5 | 0 | `0e1d3d2f8` |
| 987 | Goldbach | [`Gs10InteriorLaneFaultCoreCertificate`](lean/Conjectures/Goldbach/Gs10InteriorLaneFaultCoreCertificate.lean) | 5 | 0 | `b8e7e06b1` |
| 988 | Goldbach | [`ExplorepDOctantPrimeFloorCertificate`](lean/Conjectures/Goldbach/ExplorepDOctantPrimeFloorCertificate.lean) | 5 | 0 | `74d6fbfef` |
| 989 | Goldbach | [`Gn06InversePermutationPatternCertificate`](lean/Conjectures/Goldbach/Gn06InversePermutationPatternCertificate.lean) | 5 | 0 | `be7536739` |
| 990 | Goldbach | [`LiouvilleCorrelationLimsupUnboundedWindowRecord`](lean/Conjectures/Goldbach/LiouvilleCorrelationLimsupUnboundedWindowRecord.lean) | 5 | 0 | `64386106c` |
| 991 | Goldbach | [`TernaryWitnessPrimeMidpointInsertionMidNote`](lean/Conjectures/Goldbach/TernaryWitnessPrimeMidpointInsertionMidNote.lean) | 5 | 0 | `d71d8547c` |
| 992 | Goldbach | [`LiuSmoothBformWeightedNote`](lean/Conjectures/Goldbach/LiuSmoothBformWeightedNote.lean) | 5 | 0 | `715cd1848` |
| 993 | Goldbach | [`TmGoldbach15BlankSearchSingletonList`](lean/Conjectures/Goldbach/TmGoldbach15BlankSearchSingletonList.lean) | 5 | 0 | `367596efa` |
| 994 | Sample Compression | [`UniformRoundingS7SharpenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7SharpenedWinnerCertificate.lean) | 5 | 0 | `85ecc5692` |
| 995 | Goldbach | [`TmGoldbach14BlankSearchOrchard`](lean/Conjectures/Goldbach/TmGoldbach14BlankSearchOrchard.lean) | 5 | 0 | `64f69e1a4` |
| 996 | Sample Compression | [`UniformRoundingS7FreshlyTightenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7FreshlyTightenedWinnerCertificate.lean) | 5 | 0 | `8adb75205` |
| 997 | Prime Certificates | [`Pellcert3145957432880439877573562749820930923`](lean/Conjectures/PrimeCertificates/Pellcert3145957432880439877573562749820930923.lean) | 4 | 0 | `0db60c968` |
| 998 | Prime Certificates | [`Pellcert1960496018625847459087726827123457296`](lean/Conjectures/PrimeCertificates/Pellcert1960496018625847459087726827123457296.lean) | 4 | 0 | `a662c94bd` |
| 999 | Center Manuscripts | [`HqqSeventeenPolyConst`](lean/Conjectures/CenterManuscripts/HqqSeventeenPolyConst.lean) | 4 | 0 | `fab244451` |
| 1000 | Center Manuscripts | [`HilbertEllipticDecidablePred`](lean/Conjectures/CenterManuscripts/HilbertEllipticDecidablePred.lean) | 4 | 0 | `2e90484e9` |
| 1001 | Goldbach | [`RoughFifthTwoPositiveWeightsSemiprimeNullCertificate`](lean/Conjectures/Goldbach/RoughFifthTwoPositiveWeightsSemiprimeNullCertificate.lean) | 4 | 0 | `d760c2d89` |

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

- **Standalone Mathlib-only proofs (`Comm. Deps = 0`, 882 proofs)**:
  ```bash
  lake env lean path/to/AI4Math/lean/Conjectures/<Desk>/<Module>.lean
  ```
- **Community-dependent proofs (`Comm. Deps > 0`, 239 proofs)**:
  Copy the module into `lean/Conjectures/<Desk>/` of an upstream checkout at or after the corresponding commit SHA in [`manifest.json`](manifest.json) and run:
  ```bash
  lake env lean Conjectures/<Desk>/<Module>.lean
  ```

---

## License, Attribution & Citation

- **Author**: Yihao Yang (`albert-yyh@163.com`, GitHub: [`qubyyang`](https://github.com/qubyyang))
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE))
- **Citation**: See [`CITATION.cff`](CITATION.cff) and [`paper/main.pdf`](paper/main.pdf)
