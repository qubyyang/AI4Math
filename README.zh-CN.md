# AI4Math — 基于 Lean 4 的解析与代数数论形式化引理库

<p align="center">
  <a href="README.md">English</a> | <b>简体中文</b>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/已验证证明-170%20条%20(25,082%20行)-brightgreen.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/公理审计-仅标准公理%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** 收录了 **170 条在 Lean 4.36.0 下严格机器验证通过的解析与代数数论定理与引理**（总计 **25,082 行**，零 `sorry`，公理审计严格限定为 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`），由 **Yihao Yang**（`qubyyang`）围绕哥德巴赫猜想协同形式化研究计划，采用人工引导的多智能体形式化证明流水线（**Antigravity** + **Codex CLI**）协同构建。

- **50 条已并入上游主干** `origin/main`（GitHub 作者 `qubyyang`，合计 `13,375` 行）。
- **120 条独立完证并通过严格核验**（Lean 4.36.0 `-DwarningAsError=true` 零报错零警告、标准公理审计通过、全程 **0 违例**，合计 `11,707` 行；其中含 30 条额外线上 CI 确认 `proved=True` 的直接提交及 90 条同期本地完证引理）。
- **152 条独立 Mathlib 模块**（`社区依赖 = 0`）+ **18 条引用社区前置模块**。

---

## 覆盖的数学专题

170 个已验证模块涵盖现代解析数论与代数数论围绕哥德巴赫问题展开的六大核心方向：

1. **Alpoge–Wang、Mellin 围道与 RH 显式公式（13 篇，共 8,327 行）**
   - RH 条件下的加权 Chebyshev $\theta$-偏差界（`AlpogeLiuChenButheWeightedThetaDiscrepancy`，941 行），以及 Laplace 主弧逼近、集中零点核导数、固定零点窗 Mellin 预算、反射奇偶 $\beta$-坍缩、对数导数锚点预算、单导子主界、剪枝奇异级数网格、内部临界常数证书、低 Farey Poisson / 行列式纤维预算与 Mellin 内外积分界。
2. **筛法理论、陈氏定理与除数界（20 篇，共 5,494 行）**
   - Pascadi $5/8$ 三重可分解陈氏 $1+2$ 常数提升（`SynthPascadi5over8Chen1plus2ConstantBoost`，1,723 行）、算术级数除数函数 Selberg–Hooley 逐点界（`DivisorApSelbergHooleyPointwise`，1,927 行）、Lichtman–Pascadi 参数化哥德巴赫上界与粗数第四频段半素数上界。
3. **加性组合、二进 $2^k$、Linnik 与能量界（73 篇，共 5,482 行）**
   - 二进 $2^k$ 水平集劣弧 $L^2$ 能量、三次 Gowers 8 顶点差分律、Linnik $2^k$ 指数衰减例外集界、Erdős–Fuchs 方差倍增、Freiman $3k-4$ 与加性能量二分、Plünnecke–Ruzsa / Ruzsa 距离三角不等式、BKT 有限域和积二分、Szemerédi–Trotter 与 Elekes 关联界，以及 $\tau_3$ 三因子分解界。
4. **圆法、$\zeta$ 零点与解析估计（25 篇，共 3,323 行）**
   - 短区间主弧截断哥德巴赫 $L^2$ 卷积（`ShortIntervalMajorArcTruncatedConvolution`，994 行）、按精确解析重数 `analyticOrderNatAt` 计数的 Littlewood 积分余项界（`LittlewoodZetaIntegratedMultiplicity`，523 行）、Ramanujan 奇异级数 $L^2$ 二阶矩、Halász–Daboussi 劣弧奇偶闭合、Dirichlet 双曲线恒等式、Voronoi 弥散、Kusmin–Landau / Erdős–Turán 偏差与 Deligne / Dusart / Ingham 谱闸门。
5. **代数数论、单位和与分圆域哥德巴赫（28 篇全独立模块，共 1,793 行）**
   - 整数环 $\mathcal{O}_K$ 上 Cohen 全局二元、三元及“二元或三元”单位和充要刻画（`AntOkCohenGlobalBinaryUnitSumIff`、`AntOkCohenGlobalTernaryUnitSumIff`、`AntOkTwoOrThreeUnitsAtMostOneNormTwo`）、素数幂单位和判定、Lemos–Araujo 半整数首一多项式不可约和（`AntOkpolyLemosAraujoHalfIntegerMonic`）、非 $2$ 次幂分圆域商环单位和完备性（`AntCycloCohenQuotientCompleteNonTwoPower`），以及 $\mathbb{Z}[\sqrt{-5}], \mathbb{Z}[\sqrt{-2}]$ 奇偶障碍。
6. **加性数论、Cesàro 平均与稀疏集（11 篇，共 663 行）**
   - RH 尺度 Cesàro 平均哥德巴赫（`AnfCesaroAverageGoldbachRhScaleOpen`，326 行）、Bhowmik–Ruzsa 逆定理（`AnfCesaroBhowmikRuzsaInverseTheorem`，139 行）、Chebyshev 到哥德巴赫 Cesàro 桥接、缺位数字进位障碍、Tolev 整数指数障碍及 `minp` 双重计数覆盖界。

---

## 多智能体形式化工程方法

我们采用**“1 名协调者（5 分钟定时巡检）+ 5 名 Antigravity 子智能体 + 5 路 Codex CLI”**的混合协作架构，全流程执行严格的形式化质量闸门，全程保持 **0 违例（0 strikes）**。完整方法论见 [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)，两篇面向 arXiv 的互补预印本论文（作者：**Yihao Yang**）均已就绪：
- **论文一（主投 `cs.LO`，交叉 `cs.AI`, `math.NT`）**：*Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **论文二（主投 `math.NT`，交叉 `cs.LO`）**：*Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4*（28 篇零社区依赖纯 Mathlib 证明）— [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## 170 条已验证证明清单（总计 25,082 行）

全部 170 条证明的完整机器可读清单（含 gap ID、代码行数、社区依赖与上游 commit SHA）见 [`manifest.json`](manifest.json)。

### A. 已并入上游主干 `origin/main`（`qubyyang`，50 篇，13,375 行）

| # | Lean 模块 | 行数 | 社区依赖 | 上游 Commit | 数学方向 |
|---:|---|---:|---:|---|---|
| 1 | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` | 代数数论 / 单位和 / 分圆域 |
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
| 12 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` | 加性组合 / 能量 / Linnik |
| 13 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` | 代数数论 / 单位和 / 分圆域 |
| 14 | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` | 代数数论 / 单位和 / 分圆域 |
| 15 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` | 代数数论 / 单位和 / 分圆域 |
| 16 | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` | 圆法 / Zeta 零点 / 解析估计 |
| 17 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` | 代数数论 / 单位和 / 分圆域 |
| 18 | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` | 加性组合 / 能量 / Linnik |
| 19 | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` | 加性组合 / 能量 / Linnik |
| 20 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` | 加性组合 / 能量 / Linnik |
| 21 | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` | 加性组合 / 能量 / Linnik |
| 22 | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` | 圆法 / Zeta 零点 / 解析估计 |
| 23 | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` | 代数数论 / 单位和 / 分圆域 |
| 24 | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` | 圆法 / Zeta 零点 / 解析估计 |
| 25 | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` | 加性组合 / 能量 / Linnik |
| 26 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` | Alpoge–Wang / Mellin / RH |
| 27 | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` | 加性组合 / 能量 / Linnik |
| 28 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` | 加性组合 / 能量 / Linnik |
| 29 | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` | 加性组合 / 能量 / Linnik |
| 30 | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` | 加性组合 / 能量 / Linnik |
| 31 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` | 加性组合 / 能量 / Linnik |
| 32 | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` | 筛法 / 陈氏定理 / 除数界 |
| 33 | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` | 圆法 / Zeta 零点 / 解析估计 |
| 34 | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` | 加性组合 / 能量 / Linnik |
| 35 | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` | 圆法 / Zeta 零点 / 解析估计 |
| 36 | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` | 加性组合 / 能量 / Linnik |
| 37 | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` | 圆法 / Zeta 零点 / 解析估计 |
| 38 | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` | 圆法 / Zeta 零点 / 解析估计 |
| 39 | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` | 筛法 / 陈氏定理 / 除数界 |
| 40 | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` | 筛法 / 陈氏定理 / 除数界 |
| 41 | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` | 加性组合 / 能量 / Linnik |
| 42 | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` | 加性组合 / 能量 / Linnik |
| 43 | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` | 筛法 / 陈氏定理 / 除数界 |
| 44 | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` | 代数数论 / 单位和 / 分圆域 |
| 45 | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` | 加性数论 / Cesàro / 稀疏集 |
| 46 | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` | 加性数论 / Cesàro / 稀疏集 |
| 47 | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` | 加性组合 / 能量 / Linnik |
| 48 | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` | 筛法 / 陈氏定理 / 除数界 |
| 49 | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` | 加性组合 / 能量 / Linnik |
| 50 | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` | 筛法 / 陈氏定理 / 除数界 |

### B. 独立完证并严格核验 — 按代码规模前 25 篇（共 120 篇，11,707 行）

全部 120 篇（含 30 条额外线上 CI 确认 `proved=True` 的直接提交及 90 条本地完证引理）均在 Lean 4.36.0 下以 `-DwarningAsError=true` 与标准公理审计 100% 通过。完整 120 篇列表见 [`manifest.json`](manifest.json)。

| # | Lean 模块 | 行数 | 社区依赖 | 数学方向 |
|---:|---|---:|---:|---|
| 1 | [`DivisorApSelbergHooleyPointwise`](lean/Conjectures/Goldbach/DivisorApSelbergHooleyPointwise.lean) | 1,927 | 5 | 筛法 / 陈氏定理 / 除数界 |
| 2 | [`ShortIntervalMajorArcTruncatedConvolution`](lean/Conjectures/Goldbach/ShortIntervalMajorArcTruncatedConvolution.lean) | 994 | 3 | 圆法 / Zeta 零点 / 解析估计 |
| 3 | [`SynthLichtmanPascadiParametricGoldbachUpperBound`](lean/Conjectures/Goldbach/SynthLichtmanPascadiParametricGoldbachUpperBound.lean) | 812 | 2 | 筛法 / 陈氏定理 / 除数界 |
| 4 | [`LittlewoodZetaIntegratedMultiplicity`](lean/Conjectures/Goldbach/LittlewoodZetaIntegratedMultiplicity.lean) | 523 | 2 | 圆法 / Zeta 零点 / 解析估计 |
| 5 | [`ExploreDyadic2kZeroPairInterferencePositivityReduction`](lean/Conjectures/Goldbach/ExploreDyadic2kZeroPairInterferencePositivityReduction.lean) | 438 | 0 | 加性组合 / 能量 / Linnik |
| 6 | [`RoughFourthBand204`](lean/Conjectures/Goldbach/RoughFourthBand204.lean) | 333 | 1 | 筛法 / 陈氏定理 / 除数界 |
| 7 | [`SynthQuasiRh3over4FullBinaryExceptionalSqrt`](lean/Conjectures/Goldbach/SynthQuasiRh3over4FullBinaryExceptionalSqrt.lean) | 330 | 0 | 加性组合 / 能量 / Linnik |
| 8 | [`ExploreVaughanType1Type2ExponentialSumSplit`](lean/Conjectures/Goldbach/ExploreVaughanType1Type2ExponentialSumSplit.lean) | 256 | 0 | 加性组合 / 能量 / Linnik |
| 9 | [`ExploreParametricMajorArcL4ExceptionalBound`](lean/Conjectures/Goldbach/ExploreParametricMajorArcL4ExceptionalBound.lean) | 179 | 0 | 圆法 / Zeta 零点 / 解析估计 |
| 10 | [`AnfCesaroChebyshevToGoldbachBridge`](lean/Conjectures/Goldbach/AnfCesaroChebyshevToGoldbachBridge.lean) | 174 | 0 | 加性数论 / Cesàro / 稀疏集 |
| 11 | [`AntZneg5TwoThreeIrreducibleNotPrime`](lean/Conjectures/Goldbach/AntZneg5TwoThreeIrreducibleNotPrime.lean) | 166 | 0 | 代数数论 / 单位和 / 分圆域 |
| 12 | [`SynthShortIntervalPerelliPintzMinorArcExceptionalReduction`](lean/Conjectures/Goldbach/SynthShortIntervalPerelliPintzMinorArcExceptionalReduction.lean) | 163 | 0 | 圆法 / Zeta 零点 / 解析估计 |
| 13 | [`ExploreTau3ExactTripleFactorizationCount`](lean/Conjectures/Goldbach/ExploreTau3ExactTripleFactorizationCount.lean) | 152 | 0 | 加性组合 / 能量 / Linnik |
| 14 | [`SynthHalaszPretentiousDistanceTriangleInequality`](lean/Conjectures/Goldbach/SynthHalaszPretentiousDistanceTriangleInequality.lean) | 141 | 0 | 圆法 / Zeta 零点 / 解析估计 |
| 15 | [`AnfCesaroBhowmikRuzsaInverseTheorem`](lean/Conjectures/Goldbach/AnfCesaroBhowmikRuzsaInverseTheorem.lean) | 139 | 2 | 加性数论 / Cesàro / 稀疏集 |
| 16 | [`AntZneg5EveryPrimeElementOddNorm`](lean/Conjectures/Goldbach/AntZneg5EveryPrimeElementOddNorm.lean) | 130 | 0 | 代数数论 / 单位和 / 分圆域 |
| 17 | [`AntOkTwoOrThreeUnitsAtMostOneNormTwo`](lean/Conjectures/Goldbach/AntOkTwoOrThreeUnitsAtMostOneNormTwo.lean) | 127 | 0 | 代数数论 / 单位和 / 分圆域 |
| 18 | [`AntCycloCohenQuotientCompleteNonTwoPower`](lean/Conjectures/Goldbach/AntCycloCohenQuotientCompleteNonTwoPower.lean) | 123 | 0 | 代数数论 / 单位和 / 分圆域 |
| 19 | [`ExploreRichertWeightedSumToPrLowerBound`](lean/Conjectures/Goldbach/ExploreRichertWeightedSumToPrLowerBound.lean) | 121 | 0 | 加性组合 / 能量 / Linnik |
| 20 | [`ExploreSieveUpperLowerGapToBilinearDeficit`](lean/Conjectures/Goldbach/ExploreSieveUpperLowerGapToBilinearDeficit.lean) | 121 | 0 | 筛法 / 陈氏定理 / 除数界 |
| 21 | [`ExploreB49RestrictedSumsetDiagonalSplitIdentity`](lean/Conjectures/Goldbach/ExploreB49RestrictedSumsetDiagonalSplitIdentity.lean) | 118 | 0 | 加性组合 / 能量 / Linnik |
| 22 | [`SynthB47RuzsaDistanceSymmetryAndTriangle`](lean/Conjectures/Goldbach/SynthB47RuzsaDistanceSymmetryAndTriangle.lean) | 112 | 0 | 加性组合 / 能量 / Linnik |
| 23 | [`ExploreKloostermanSumModulusChineseFactorization`](lean/Conjectures/Goldbach/ExploreKloostermanSumModulusChineseFactorization.lean) | 110 | 0 | 加性组合 / 能量 / Linnik |
| 24 | [`ExploreBilinearType2CauchySchwarzWeylTransfer`](lean/Conjectures/Goldbach/ExploreBilinearType2CauchySchwarzWeylTransfer.lean) | 109 | 0 | 加性组合 / 能量 / Linnik |
| 25 | [`SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor`](lean/Conjectures/Goldbach/SynthB47ErdosTetaliKfoldVsCauchyEnergyFloor.lean) | 101 | 0 | 加性组合 / 能量 / Linnik |

---

## 复现与验证方式

所有文件面向 **Lean 4.36.0** 及上游哥德巴赫形式化仓库（`https://www.goldbach.tech/`）锁定的 Mathlib 版本。

- **独立 Mathlib 模块（`社区依赖 = 0`，共 152 个文件）**：
  ```bash
  lake env lean -DwarningAsError=true path/to/AI4Math/lean/Conjectures/Goldbach/<Module>.lean
  ```
- **引用社区前置模块的文件（`社区依赖 > 0`，共 18 个文件）**：
  将对应 `.lean` 文件放入上游仓库（不早于 [`manifest.json`](manifest.json) 中记录的 commit SHA）的 `lean/Conjectures/Goldbach/` 目录后运行：
  ```bash
  lake env lean -DwarningAsError=true lean/Conjectures/Goldbach/<Module>.lean
  ```

---

## 协议与署名声明

- **作者**：Yihao Yang（`albert-yyh@163.com`，GitHub：[`qubyyang`](https://github.com/qubyyang)）
- **开源协议**：**Apache-2.0**（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）
- **AI 协作声明**：所有证明均在人工策略编排与质量审查下，通过多智能体工作流（Antigravity + Codex CLI）生成，并经 Lean 4.36.0 内核严格检验通过。
