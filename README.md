# AI4Math — Formalized Analytic Number Theory in Lean 4

<p align="center">
  <b>English</b> | <a href="README.zh-CN.md">简体中文</a>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/Verified%20Proofs-25%20(14%2C697%20lines)-brightgreen.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/Axioms-Standard%20Only%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** is a curated, machine-checked Lean 4.36.0 library of **25 formally verified theorems and lemmas** (**14,697 lines**, `0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) in **analytic number theory**, developed as part of the collaborative Goldbach conjecture formalization programme using a coordinated human-in-the-loop multi-agent workflow (**Antigravity** + **Codex CLI**).

- **18 proofs merged upstream** under `qubyyang` into the Goldbach collaborative formalization repository (`9,940` lines).
- **7 additional independently verified proofs** authored, locally checked with Lean 4.36.0 (`-DwarningAsError=true`, standard axioms only), and submitted during the same campaign (`4,757` lines).

---

## Research Themes Covered

The 25 verified modules span five core pillars of modern analytic number theory around the binary and ternary Goldbach problems:

1. **Sieve Theory & Chen's Theorem (`4,795` lines across 4 proofs)**
   - Pascadi's $5/8$ triply well-factorable Chen $1+2$ constant boost (`SynthPascadi5over8Chen1plus2ConstantBoost`, 1,723 lines)
   - Lichtman–Pascadi parametric Goldbach upper bound (`SynthLichtmanPascadiParametricGoldbachUpperBound`, 812 lines)
   - Selberg–Hooley pointwise bound for the divisor function in arithmetic progressions (`DivisorApSelbergHooleyPointwise`, 1,927 lines)
   - Fourth-band rough-number semiprime upper bound (`RoughFourthBand204`, 333 lines)
2. **Alpoge–Wang & Mellin / Ratios Contour Estimates (`6,757` lines across 12 proofs)**
   - Laplace major-arc approximation, concentrated zero-kernel derivative, fixed zero-window Mellin budget, reflected parity $\beta$-collapse, log-derivative anchor budget, single-conductor main bound, pruned singular-series grid, interior critical constant certificate, integrated interior/exterior Mellin bounds, low-Farey scaled Poisson, and determinant fiber budget.
3. **Circle Method & Short-Interval Major Arcs (`1,010` lines across 2 proofs)**
   - Short-interval major-arc truncated Goldbach $L^2$ convolution (`ShortIntervalMajorArcTruncatedConvolution`, 994 lines)
   - Nonzero smooth compactly supported window via `ContDiffBump` (`WangNonzeroSmoothCompactWindow`, 16 lines)
4. **Riemann Zeta Zero Counting & Multiplicity (`523` lines, 1 proof)**
   - Littlewood's integrated Riemann–von Mangoldt remainder with exact analytic multiplicity `analyticOrderNatAt` (`LittlewoodZetaIntegratedMultiplicity`, 523 lines)
5. **Dyadic $2^k$, Linnik, Gowers & $\tau_3$ Additive Combinatorics (`1,612` lines across 6 proofs)**
   - Dyadic $2^k$ level-set minor-arc $L^2$ energy, cubic Gowers 8-vertex difference law, prime-power twin-constant lower bound, Type-II semiprime strip transfer, Linnik $2^k$ exponential-decay exceptional bound, and exact $\tau_3(n)$ triple-factorization covering bound.

---

## Multi-Agent Proof Engineering Architecture

Our workflow pairs a **Coordinator** with a heterogeneous pool of **5 Antigravity subagents** and **5 Codex CLI workers**, enforcing strict formal verification gates at every stage. See [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md) for the full technical write-up, including:

- **Triage-first discipline**: Separating genuine `GO` targets from mathematical or formalization barriers before writing Lean code, achieving **0 strikes** across all submissions.
- **Minimal-import fast-track**: Compiling standalone lemmas with targeted Mathlib imports in ~5s (vs. ~35–220s for full `import Mathlib`), avoiding macOS swap thrashing under parallel compilation.
- **Formalization pitfalls discovered in the wild**:
  - **`ContDiff ℝ ⊤` compact-support vacuousness**: In the pinned Mathlib version, `ContDiff ℝ ⊤` denotes real-analyticity (`WithTop ℕ∞`), which forces any compactly supported test function to be identically zero — rendering several smooth Kloosterman hypotheses vacuously uninstantiable.
  - **$\theta = 1/2$ sieve constant barriers & `Nat.card` multiplicity traps**: Explicit quantitative audits distinguishing provable $\theta = 1/2$ targets from statements requiring $\theta > 1/2$ distribution or the simple-zeros conjecture.

---

## Complete Proof Catalogue (25 Proofs, 14,697 Lines)

### A. Merged Upstream by `qubyyang` (18 Proofs, 9,940 Lines)

| # | Lean Module | Lines | Comm. Deps | Upstream Commit | Area |
|---:|---|---:|---:|---|---|
| 1 | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` | Chen $1+2$ / Pascadi $5/8$ sieve |
| 2 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` | Linnik $2^k$ exceptional set |
| 3 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` | Type-II semiprime strip transfer |
| 4 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` | Dyadic $2^k$ twin-prime constant |
| 5 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` | Cubic Gowers 8-vertex law |
| 6 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` | Dyadic $2^k$ minor-arc $L^2$ energy |
| 7 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` | Alpoge–Wang Farey Poisson |
| 8 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` | Alpoge–Wang determinant fiber |
| 9 | [`AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox.lean) | 1,008 | 3 | `32549dda4` | Ratios route: Laplace major arc |
| 10 | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` | Ratios route: zero-kernel derivative |
| 11 | [`AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean) | 890 | 5 | `2b7c1cddb` | Ratios route: Mellin zero window |
| 12 | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` | Ratios route: reflected parity |
| 13 | [`AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget.lean) | 1,003 | 2 | `8e8ced90c` | Ratios route: log-derivative anchor |
| 14 | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` | Ratios route: single conductor |
| 15 | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` | Ratios route: singular series grid |
| 16 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` | Ratios route: critical constant |
| 17 | [`AlpogeRouteRatiosSqrtMellinIntegratedInterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinIntegratedInterior.lean) | 1,035 | 6 | `30f876133` | Ratios route: Mellin interior |
| 18 | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` | Ratios route: Mellin exterior |

### B. Independently Verified Proofs (7 Proofs, 4,757 Lines)

Independently authored and locally verified under Lean 4.36.0 (`-DwarningAsError=true`, `[propext, Classical.choice, Quot.sound]` only) during the same multi-agent campaign (where a concurrent contributor's PR merged upstream):

| # | Lean Module | Lines | Comm. Deps | Area |
|---:|---|---:|---:|---|
| 19 | [`DivisorApSelbergHooleyPointwise`](lean/Conjectures/Goldbach/DivisorApSelbergHooleyPointwise.lean) | 1,927 | 5 | Divisor function in APs (Selberg–Hooley) |
| 20 | [`ShortIntervalMajorArcTruncatedConvolution`](lean/Conjectures/Goldbach/ShortIntervalMajorArcTruncatedConvolution.lean) | 994 | 3 | Short-interval major-arc truncated $L^2$ |
| 21 | [`SynthLichtmanPascadiParametricGoldbachUpperBound`](lean/Conjectures/Goldbach/SynthLichtmanPascadiParametricGoldbachUpperBound.lean) | 812 | 2 | Lichtman–Pascadi parametric upper bound |
| 22 | [`LittlewoodZetaIntegratedMultiplicity`](lean/Conjectures/Goldbach/LittlewoodZetaIntegratedMultiplicity.lean) | 523 | 2 | Littlewood integrated $S_1$ (with multiplicity) |
| 23 | [`RoughFourthBand204`](lean/Conjectures/Goldbach/RoughFourthBand204.lean) | 333 | 1 | Rough-number fourth band semiprimes |
| 24 | [`ExploreTau3ExactTripleFactorizationCount`](lean/Conjectures/Goldbach/ExploreTau3ExactTripleFactorizationCount.lean) | 152 | 0 | Exact $\tau_3(n)$ triple-factorization bound |
| 25 | [`WangNonzeroSmoothCompactWindow`](lean/Conjectures/Goldbach/WangNonzeroSmoothCompactWindow.lean) | 16 | 0 | Smooth compactly supported window (`ContDiffBump`) |

---

## Reproducing Verification

All files target **Lean 4.36.0** and the pinned Mathlib version of the upstream Goldbach formalization repository (`https://www.goldbach.tech/`).

- **Standalone Mathlib-only proofs (`Comm. Deps = 0`, 9 files)**:
  ```bash
  # Inside a Lean 4.36.0 + Mathlib checkout
  lake env lean -DwarningAsError=true path/to/AI4Math/lean/Conjectures/Goldbach/<Module>.lean
  ```
- **Community-dependent proofs (`Comm. Deps > 0`, 16 files)**:
  Copy the file into `lean/Conjectures/Goldbach/` of an upstream Goldbach checkout at or after the corresponding commit SHA in [`manifest.json`](manifest.json) and run:
  ```bash
  lake env lean -DwarningAsError=true lean/Conjectures/Goldbach/<Module>.lean
  ```

---

## Repository Structure

```text
AI4Math/
├── README.md                  # English overview & catalogue
├── README.zh-CN.md            # 简体中文完整说明
├── CITATION.cff               # GitHub citation metadata
├── LICENSE                    # Apache-2.0 License
├── NOTICE                     # Upstream & mathematical attribution
├── manifest.json              # Machine-readable metadata for all 25 proofs
├── docs/
│   └── METHODOLOGY.md         # Multi-agent architecture & formalization findings
├── paper/
│   ├── main.tex               # arXiv / AI4Math Workshop LaTeX manuscript
│   ├── references.bib         # BibTeX bibliography
│   └── Makefile               # Build PDF & arXiv submission bundle
└── lean/Conjectures/Goldbach/ # 25 verified Lean 4.36.0 proof modules
```

---

## Citation & Attribution

If you reference these formalizations or our multi-agent workflow, please cite this repository via [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{qubyyang2026ai4math,
  author       = {qubyyang},
  title        = {AI4Math: Formalized Analytic Number Theory Lemmas in Lean 4 via Multi-Agent Proof Engineering},
  year         = {2026},
  howpublished = {\url{https://github.com/qubyyang/AI4Math}},
  license      = {Apache-2.0}
}
```

- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
- **Attribution**: Problem statements and imported `Conjectures.Goldbach.*` modules originate from the Apache-2.0 Goldbach collaborative formalization project and Mathlib.
- **AI Assistance Disclosure**: Proofs were constructed using human-guided multi-agent proof-engineering workflows (Antigravity + Codex CLI) and independently machine-checked by the Lean 4.36.0 kernel.
