# AI4Math — 基于 Lean 4 的解析数论与组合数学形式化引理库

<p align="center">
  <a href="README.md">English</a> | <b>简体中文</b>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/已验证证明-758%20条%20(160,838%20行)-brightgreen.svg" />
  <img alt="Upstream" src="https://img.shields.io/badge/上游合入-638%20条-informational.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/公理审计-仅标准公理%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** 收录了 **758 条在 Lean 4.36.0 下严格机器验证通过的定理与引理**（总计 **160,838 行**，零 `sorry`，公理审计严格限定为 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`），覆盖**解析与代数数论、极值组合、图论、拉丁方、通信复杂度与丢番图逼近**等研究专题，由 **Yihao Yang**（`qubyyang`）基于人工引导的多智能体形式化证明流水线（**Antigravity 调度枢纽** + **Codex CLI 工人池**）协同构建。

- **638 条已并入上游主干** `origin/main`（GitHub 作者 `qubyyang`，合计 `149,131` 行，全程 **0 违例**，覆盖 **24 个研究盘面**）：
  - **哥德巴赫计划（`Conjectures.Goldbach.*`）**：**176** 篇（`45,534` 行）
  - **Erdős 专题（`Conjectures.Erdos.*`）**：**44** 篇（`21,216` 行）
  - **10 阶正交拉丁方 MOLS(10)（`Conjectures.MolsTen.*`）**：**84** 篇（`12,892` 行）
  - **孤独跑者猜想（`Conjectures.LonelyRunner.*`）**：**8** 篇（`18,616` 行）
  - **Vizing 猜想（`Conjectures.Vizing.*`）**：**7** 篇（`6,417` 行）
  - **Tutte 5-流猜想（`Conjectures.FiveFlow.*`）**：**6** 篇（`6,479` 行）
  - **对数秩猜想 Log-Rank（`Conjectures.LogRank.*`）**：**2** 篇（`1,473` 行）
  - **BSD 猜想（`Conjectures.Bsd.*`）**：**189** 篇（`25,093` 行）
  - **孪生素数（`Conjectures.TwinPrimes.*`）**：**1** 篇（`392` 行）
  - **中心手稿（`Conjectures.CenterManuscripts.*`）**：**23** 篇（`2,558` 行）
  - **经典论文开放问题（`Conjectures.PaperProblems.*`）**：**20** 篇（`724` 行）
  - **K₆₄ 的完美 1-因子分解（`Conjectures.PerfectFactorsSixtyFour.*`）**：**1** 篇（`129` 行）
  - **3n+1（考拉兹）猜想（`Conjectures.Collatz.*`）**：**23** 篇（`4,989` 行）
  - **勒让德猜想（`Conjectures.Legendre.*`）**：**1** 篇（`355` 行）
  - **素性证书（`Conjectures.PrimeCertificates.*`）**：**4** 篇（`20` 行）
  - **arXiv 论文开放猜想（`Conjectures.ArxivProblems.*`）**：**1** 篇（`18` 行）
  - **高斯整数 Beal 方程（`Conjectures.GaussianBeal.*`）**：**1** 篇（`14` 行）
  - **广义拉马努金猜想（`Conjectures.GeneralizedRamanujan.*`）**：**28** 篇（`1,113` 行）
  - **朗兰兹纲领（`Conjectures.Langlands.*`）**：**12** 篇（`218` 行）
  - **矩阵乘法的乘法次数（`Conjectures.MatmulRank.*`）**：**1** 篇（`8` 行）
  - **样本压缩猜想（`Conjectures.SampleCompression.*`）**：**1** 篇（`185` 行）
  - **斯坦纳系 S(4,5,21)（`Conjectures.SteinerFourFiveTwentyOne.*`）**：**2** 篇（`131` 行）
  - **PCC/AH 与零点分析（`Conjectures.TriangleLogSaving.*`）**：**2** 篇（`539` 行）
  - **零错误容量与覆盖码（`Conjectures.ZeroErrorCodes.*`）**：**1** 篇（`18` 行）
- **120 条独立完证并通过严格核验**（Lean 4.36.0 `-DwarningAsError=true` 零报错零警告、标准公理审计通过、全程 **0 违例**，合计 `11,707` 行）。
- **530 条独立 Mathlib 模块**（`社区依赖 = 0`）+ **228 条引用社区前置模块**。

---

## 覆盖的研究盘面与数学专题

1. **哥德巴赫计划 — 解析数论、筛法与代数数论（上游合入 176 篇 + 独立完证 120 篇）**
   - **固定偶数筛法与解析估计**：多区间上筛（`FixedEvenGoldbachMultipleIntervalUpperSieve`，2,011 行）、算术级数绝对 Ramanujan 尾部（`FixedEvenProgressionAbsoluteRamanujanTail`，1,122 行）、双根筛中心区间误差、逆相位可分离代价、右半平面分离采样唯一性与小三次单纯形迹界。
   - **Alpoge–Wang、Mellin 围道与 RH 显式公式**：RH 条件加权 Chebyshev $\theta$-偏差界（941 行）、Laplace 主弧逼近、Mellin 内外积分界、对数导数锚点预算与集中零点核导数。
   - **筛法、陈氏定理与代数数论**：Pascadi $5/8$ 陈氏 $1+2$ 常数提升（1,723 行）、Selberg–Hooley 除数逐点界（1,927 行）、二进 $2^k$ 能量、Linnik 衰减以及 28 篇纯 Mathlib 整数环/分圆域单位和证明。
   - **HPZ 有限组合与极值批量（17 篇，6,325 行）**：纤维计数与比例界（`Hpz49sRatio`、`Hpz78sCount`）、pin/对偶/关税流约化（`Hpz79aPin`、`Hpz79aDual`、`Hpz79aTariff`）、价格与路径约化（`Hpz79vPrices`）、网格与配对迹界（`Hpz80aGrid`、`Hpz80aPaired`）、支撑间隙与叶多项式次数界（`Hpz80sGap`、`Hpz80sLeaves`）、加权跳跃/松弛/块打包（`Hpz81aJump`、`Hpz81aSlack`、`Hpz81aBlocks`）以及劈裂/割/历史约化（`Hpz75aSplit`、`Hpz75mHistory`、`Hpz77sCut`、`Hpz77sSplit`）。
   - **Zp / Tm / Explorep 与 BSD 闭包传输批量（46 篇，11,164 行）**：`Zp*` 矩、泄漏与谱界，`Tm*` 守卫试验/重访与降序时钟约化，`Explorep*` 极点与零高搬运引理，`RoughCenteredUnitCovarianceAtOverlappingModuli`，以及 `BsdClosure*` 位点与 radcom 种子基建。
   - **有限维线性代数与矩估计**：`Cond2FiniteRankExpansion` 给出行列式展开，`Cond2ColumnMoment` 和 `Cond2SubsetVariance` 处理列矩与子集方差。
   - **格论反例**：`L-goldbach-bsd-closure-radcom-cones-staircase` 的反驳在五元格 $N_5$ 上构造。源码位于 `Conjectures.Cuts`，按原题归入哥德巴赫计划。
2. **Erdős 问题 — 三连光滑数、Sidon 集与 Tuza 猜想（上游合入 44 篇，21,216 行）**
   - **Tuza 猜想**：临界边子图（`TuzaCriticalEdgeSubgraph`，4 模块共 5,843 行）、块三元提升（1,380 行）、无支撑对交换（1,098 行）与锚定支撑二分（1,040 行）。
   - **三连光滑数（Smooth Triples）**：Poisson 曲线负指数证书（`SmoothTriplesPoissonCurveWitness`，1,319 行）、余因子 Euler 乘积（`SmoothTriplesCofactorEulerProduct`，1,314 行）、Rankin 除数尾部、短延迟窗与小行质量估计。
   - **无穷 Sidon 集**：全窗口精确扩展状态、自适应模数剩余能量、双块冲突保留与对数前缀密度下界（`SidonExtensionImpliesLogarithmicPrefixDensity`）。
   - **Hgt2 计数引理**：有限群上的平移矩恒等式、交叉能量与标记导数计数。
3. **10 阶正交拉丁方 — MOLS(10)（上游合入 84 篇，12,892 行）**
   - **S4 / S3 / UU 轨道归约与分支排除**：4 阶拉丁方二分、偶循环群无截线、阵列同位不变性、BC 重标桥接、循环/Klein 轨道归约（`UuCyclicOrbitReduction`、`UuKleinOrbitReduction`、`UuBranchEliminator`）、$S_3$ 极值轨道归约、21 态分类、$\mathbb{Z}_3$ 截线约束、远迹与 Gale–Ryser 排除及显式远图/匹配律。
4. **孤独跑者猜想（Lonely Runner，上游合入 8 篇，18,616 行）**
   - 大素数公共平移测度（`LargePrimeCommonShiftMeasure`，6 模块共 7,967 行）、同斜率放大弧测度（`SameSlopeEnlargedArcMeasure`，3,249 行）、双支撑关系连通分支（2,296 行）、精确重叠例外与等号证书（1,572 行）、本原速度强间隙计数与终端 CRT 速度恢复。
5. **Vizing 猜想 — 笛卡尔积支配数（上游合入 7 篇，6,417 行）**
   - 共享边块上的同时留标（`SimultaneousLabelsOnSharedEdgeBlocks`，2,119 行）、逐点受限界与修剪（1,338 行）、严格积支配界（941 行）、53 点车图残差全搭档界（`RookResidualFiftyThreeAllPartners`，566 行）、截断关联电荷不等式与八行静态界。
6. **Tutte 5-流猜想（Five-Flow，上游合入 6 篇，6,479 行）**
   - 三次图劈裂归约（`CubicSplittingReduction`）、3-割与 4-割归约（`ThreeAndFourCutReduction`）、Jaeger 奇度 2 排除、奇度 4 坏 6-割、循环 7-割条件排除器（`CyclicSevenConditionalEliminator`）与奇度 6 前沿端点（`OddnessSixFrontierEndpoint`）。
7. **对数秩猜想 — 通信复杂度（Log-Rank，上游合入 2 篇，1,473 行）**
   - 协议归约（`SzProtocol`）与 $\mu$-模拟（`MuSimulate`）。
8. **BSD 猜想 — 闭包基础设施（上游合入 189 篇，25,093 行）**
   - 限制族闭包导出：`ClosureCohIsrf`、`ClosureCohRhoRf`、`ClosureP15RestrictionTheory`，以及 `ClosureC08CoreTrMulV2` / `ClosureC08CoreTrSupV2` / `ClosureC08CoreTrTrV2` / `ClosureC08OrbitLeIffV2` 搬运引理。
   - `ClosureP15Rf*` 系列处理限制族的乘法、缺陷、界与周期传递，另有 C13、C15 阶段及椭圆曲线塔引理。
9. **孪生素数 — 多项式商环单位计数与 Haar 指数（上游合入 1 篇，392 行）**
   - `Fqgl2Gamma0HaarIndex`：多项式商环的 CRT 分解与局部因子计数，给出 $\Gamma_0$ Haar 指数。
10. **中心手稿（上游合入 23 篇，2,558 行）**
   - 数域单位的支撑扩大、三次曲线射影候选点的条件构造、剩余映射唯一性，以及局部分母精度、陪集见证与阶乘周期。
11. **经典论文开放问题（上游合入 20 篇，724 行）**
   - 为 19 个指定值构造满足 Giuga 型恒等式的集合，并证明有限群的类方程、共轭类大小界及其与中心化子指数的关系。
12. **K₆₄ 的完美 1-因子分解（上游合入 1 篇，129 行）**
   - 在 K₂₈ 的特例中，构造 27 个完美匹配来划分全部边，并验证任意两个不同匹配的并图连通。
13. **3n+1（考拉兹）猜想（上游合入 23 篇，4,989 行）**
   - 对奇数 n，3n + 1 能被 4 整除当且仅当 n 除以 4 余 1。当 n 除以 4 余 3 时，(3n + 1)/2 是奇数。
14. **勒让德猜想（上游合入 1 篇，355 行）**
   - 证明对所有整数 X ≥ 128，在相邻平方区间 (X², (X+1)²) 上对满足 d³ ≤ X 的除数 d 求和的 Möbius 斜坡权和至少为 X（`LiLiuRampFloor`）。
15. **素性证书（上游合入 4 篇，20 行）**
   - 通过 Jacobi 符号计算验证二次非剩余证书 `¬ IsSquare (73323531121654 : ZMod 139104940714063)`（`NonresidueCert139104940714063`）。
16. **arXiv 论文开放猜想（上游合入 1 篇，18 行）**
   - 给出刻画有限族最大公约数等于正整数 m 的素数幂整除判据（`EvenBandGcdAssembly`）。
17. **高斯整数 Beal 方程（上游合入 1 篇，14 行）**
   - 当 T¹¹ < 2¹⁹⁴ 且 u² + v² ≤ T 时，证明 T ≤ 203739 及高斯整数坐标 |u|, |v| ≤ 451（`QuarticElevenNormBound`）。
18. **广义拉马努金猜想（上游合入 28 篇，1,113 行）**
   - 面向函数域上准分裂群的基础引理，涵盖等变切片、内积极值权、Whittaker 张量下降、Deligne–Weil 参数恢复、torsor 层修正与切空间共轭（`GenericSlice`、`DeligneWeilRecovery`、`TangentConjugation` 等）。
19. **朗兰兹纲领（上游合入 12 篇，218 行）**
   - 群同态、Asai 表示、上循环与几何级数尾部引理（`OuterProjection`、`DiscriminantCharacter`、`AsaiSquare`、`ConeTail` 等），以及在 `Conjectures.Cuts` 中保存的 `L-langlands-cone-margin` 反例反驳。
20. **矩阵乘法的乘法次数（上游合入 1 篇，8 行）**
   - 证明任意交换环上的双线性矩阵乘法张量证书在单射指标限制下保持不变（`RestrictionBilinearCertificate`）。
21. **样本压缩猜想（上游合入 1 篇，185 行）**
   - 由逐 z 得分下界构造有限随机压缩律菜单，在指数 a > r 处获得严格大于 1 的常数增益（`FiniteCoverMenu`）。
22. **斯坦纳系 S(4,5,21)（上游合入 2 篇，131 行）**
   - 验证部分 S(4,5,21) 装填在二元与三元诱导残差族下的基数保持及相交界（`PairResidualCertificate`、`TripleResidualCertificate`）。
23. **PCC/AH 与零点分析（上游合入 2 篇，539 行）**
   - 在幂次节省计数律下证明 Mellin 尾部可积性与衰减界（`Ig01TailBound`），并刻画模 8 乘奇素数乘积上反射二次特征的奇偶线性关系（`Tb03`）。
24. **零错误容量与覆盖码（上游合入 1 篇，18 行）**
   - 证明独立集的笛卡尔积在强图积中仍构成独立集且基数为二者之积（`ProductIndependentSetCertificate`）。

---

## 多智能体形式化工程方法

我们采用**“Antigravity 协调者枢纽（5 分钟定时巡检 22 个活跃盘面）+ 并行 Codex CLI 工人池（`gpt-6.2-sol`）”**的协同架构，对独立完证执行严格检查（Lean 4.36.0 `-DwarningAsError=true`、标准公理审计、单文件 `< 90 KB`），全程保持 **0 违例（0 strikes）**。完整方法论见 [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)，两篇面向 arXiv 的互补预印本论文（作者：**Yihao Yang**）均已就绪：
- **论文一（主投 `cs.LO`，交叉 `cs.AI`, `math.NT`）**：*Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **论文二（主投 `math.NT`，交叉 `cs.LO`）**：*Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4*（28 篇零社区依赖纯 Mathlib 证明）— [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## 758 条已验证证明清单（总计 160,838 行）

全部 758 条证明的完整机器可读清单（含 gap ID、代码行数、辅助模块、社区依赖与上游 commit SHA）见 [`manifest.json`](manifest.json)。

### A. 已并入上游主干 `origin/main`（`qubyyang`，638 篇，149,131 行）

| # | 专题盘面 | Lean 模块 | 行数 | 社区依赖 | 上游 Commit |
|---:|---|---|---:|---:|---|
| 1 | 孤独跑者 | [`LargePrimeCommonShiftMeasure`](lean/Conjectures/LonelyRunner/LargePrimeCommonShiftMeasure.lean) | 7,967 | 2 | `2ca3217f3` |
| 2 | Erdős 问题 | [`TuzaCriticalEdgeSubgraph`](lean/Conjectures/Erdos/TuzaCriticalEdgeSubgraph.lean) | 5,843 | 0 | `b22983ec4` |
| 3 | 孤独跑者 | [`SameSlopeEnlargedArcMeasure`](lean/Conjectures/LonelyRunner/SameSlopeEnlargedArcMeasure.lean) | 3,249 | 0 | `320cd2324` |
| 4 | BSD 猜想 | [`ShaV3OpsTheory`](lean/Conjectures/Bsd/ShaV3OpsTheory.lean) | 2,375 | 1 | `7b0bb12b2` |
| 5 | 孤独跑者 | [`TwoSupportRelationComponents`](lean/Conjectures/LonelyRunner/TwoSupportRelationComponents.lean) | 2,296 | 0 | `b3ecfb09e` |
| 6 | Vizing 猜想 | [`SimultaneousLabelsOnSharedEdgeBlocks`](lean/Conjectures/Vizing/SimultaneousLabelsOnSharedEdgeBlocks.lean) | 2,119 | 0 | `77c0975af` |
| 7 | 哥德巴赫 | [`FixedEvenGoldbachMultipleIntervalUpperSieve`](lean/Conjectures/Goldbach/FixedEvenGoldbachMultipleIntervalUpperSieve.lean) | 2,011 | 0 | `dda406fbf` |
| 8 | 5-流猜想 | [`OddnessSixFrontierEndpoint`](lean/Conjectures/FiveFlow/OddnessSixFrontierEndpoint.lean) | 1,950 | 2 | `a3406d825` |
| 9 | BSD 猜想 | [`ClosureErHwContinuedScoresTheory`](lean/Conjectures/Bsd/ClosureErHwContinuedScoresTheory.lean) | 1,795 | 1 | `96759b45c` |
| 10 | 哥德巴赫 | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` |
| 11 | 5-流猜想 | [`ThreeAndFourCutReduction`](lean/Conjectures/FiveFlow/ThreeAndFourCutReduction.lean) | 1,699 | 0 | `5be5dfaa5` |
| 12 | 孤独跑者 | [`ExactOverlapExceptionsAndEqualityWitnesses`](lean/Conjectures/LonelyRunner/ExactOverlapExceptionsAndEqualityWitnesses.lean) | 1,572 | 0 | `1204759ad` |
| 13 | MOLS(10) | [`S3ExtremalBranchEliminator`](lean/Conjectures/MolsTen/S3ExtremalBranchEliminator.lean) | 1,445 | 0 | `e7a027b89` |
| 14 | MOLS(10) | [`UuKleinOrbitReduction`](lean/Conjectures/MolsTen/UuKleinOrbitReduction.lean) | 1,425 | 0 | `089c7be87` |
| 15 | Erdős 问题 | [`TuzaBlockTripleLift`](lean/Conjectures/Erdos/TuzaBlockTripleLift.lean) | 1,380 | 0 | `1ddca63d4` |
| 16 | Vizing 猜想 | [`PointwiseLimitedBoundAndTrimming`](lean/Conjectures/Vizing/PointwiseLimitedBoundAndTrimming.lean) | 1,338 | 0 | `4b5a35792` |
| 17 | Erdős 问题 | [`SmoothTriplesPoissonCurveWitness`](lean/Conjectures/Erdos/SmoothTriplesPoissonCurveWitness.lean) | 1,319 | 0 | `8b7d91444` |
| 18 | Erdős 问题 | [`SmoothTriplesCofactorEulerProduct`](lean/Conjectures/Erdos/SmoothTriplesCofactorEulerProduct.lean) | 1,314 | 0 | `a4e4aea07` |
| 19 | 孤独跑者 | [`PrimitiveSpeedStrongGapCount`](lean/Conjectures/LonelyRunner/PrimitiveSpeedStrongGapCount.lean) | 1,262 | 0 | `5d55b5619` |
| 20 | 孤独跑者 | [`TerminalCrtVelocityRecovery`](lean/Conjectures/LonelyRunner/TerminalCrtVelocityRecovery.lean) | 1,248 | 0 | `0b6647f5e` |
| 21 | 5-流猜想 | [`CyclicSevenConditionalEliminator`](lean/Conjectures/FiveFlow/CyclicSevenConditionalEliminator.lean) | 1,153 | 1 | `b8812c3f1` |
| 22 | 哥德巴赫 | [`FixedEvenProgressionAbsoluteRamanujanTail`](lean/Conjectures/Goldbach/FixedEvenProgressionAbsoluteRamanujanTail.lean) | 1,122 | 0 | `0b2391f48` |
| 23 | Erdős 问题 | [`TuzaUnsupportedPairExchange`](lean/Conjectures/Erdos/TuzaUnsupportedPairExchange.lean) | 1,098 | 0 | `54abf0775` |
| 24 | MOLS(10) | [`UuCyclicOrbitReduction`](lean/Conjectures/MolsTen/UuCyclicOrbitReduction.lean) | 1,096 | 0 | `8089231b8` |
| 25 | Erdős 问题 | [`TuzaAnchoredSupportDichotomy`](lean/Conjectures/Erdos/TuzaAnchoredSupportDichotomy.lean) | 1,040 | 0 | `7bdba7d47` |
| 26 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtMellinIntegratedInterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinIntegratedInterior.lean) | 1,035 | 6 | `30f876133` |
| 27 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox.lean) | 1,008 | 3 | `32549dda4` |
| 28 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget.lean) | 1,003 | 2 | `8e8ced90c` |
| 29 | 孤独跑者 | [`EqualResidueSafeMeasure`](lean/Conjectures/LonelyRunner/EqualResidueSafeMeasure.lean) | 979 | 0 | `d0102b826` |
| 30 | 哥德巴赫 | [`FixedEvenTwoRootSieveCentralIntervalError`](lean/Conjectures/Goldbach/FixedEvenTwoRootSieveCentralIntervalError.lean) | 953 | 0 | `bc6ae7350` |
| 31 | MOLS(10) | [`S3TwentyoneRegimeClassification`](lean/Conjectures/MolsTen/S3TwentyoneRegimeClassification.lean) | 942 | 0 | `6f001c3d3` |
| 32 | 哥德巴赫 | [`AlpogeLiuChenButheWeightedThetaDiscrepancy`](lean/Conjectures/Goldbach/AlpogeLiuChenButheWeightedThetaDiscrepancy.lean) | 941 | 2 | `732b463d0` |
| 33 | Vizing 猜想 | [`StrictProductDominationBound`](lean/Conjectures/Vizing/StrictProductDominationBound.lean) | 941 | 11 | `9336c11eb` |
| 34 | Erdős 问题 | [`TuzaUnexposedCliquePeeling`](lean/Conjectures/Erdos/TuzaUnexposedCliquePeeling.lean) | 932 | 0 | `00f39c450` |
| 35 | 哥德巴赫 | [`TmSingleGuardTrial`](lean/Conjectures/Goldbach/TmSingleGuardTrial.lean) | 928 | 0 | `40ea9c99e` |
| 36 | 哥德巴赫 | [`TmBoundedRevisitStateRatio`](lean/Conjectures/Goldbach/TmBoundedRevisitStateRatio.lean) | 918 | 0 | `acc876bc2` |
| 37 | 哥德巴赫 | [`RoughCenteredUnitCovarianceAtOverlappingModuli`](lean/Conjectures/Goldbach/RoughCenteredUnitCovarianceAtOverlappingModuli.lean) | 905 | 0 | `bb72ad6be` |
| 38 | 哥德巴赫 | [`TmBoundedRevisitShortFailure`](lean/Conjectures/Goldbach/TmBoundedRevisitShortFailure.lean) | 904 | 0 | `d79f9b9f1` |
| 39 | MOLS(10) | [`S3TriplePairVerticalEliminator`](lean/Conjectures/MolsTen/S3TriplePairVerticalEliminator.lean) | 894 | 0 | `58e9199b0` |
| 40 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean) | 890 | 5 | `2b7c1cddb` |
| 41 | 5-流猜想 | [`JaegerOddnessTwoElimination`](lean/Conjectures/FiveFlow/JaegerOddnessTwoElimination.lean) | 878 | 0 | `01fc8d1c5` |
| 42 | MOLS(10) | [`S3TriplePairFourOrbitReduction`](lean/Conjectures/MolsTen/S3TriplePairFourOrbitReduction.lean) | 869 | 0 | `61a04f03b` |
| 43 | BSD 猜想 | [`ClosureBook2TransportTheory`](lean/Conjectures/Bsd/ClosureBook2TransportTheory.lean) | 852 | 1 | `23e8bfcd5` |
| 44 | 哥德巴赫 | [`TmDescendingPhaseSweep`](lean/Conjectures/Goldbach/TmDescendingPhaseSweep.lean) | 851 | 0 | `388aaa362` |
| 45 | 对数秩猜想 | [`SzProtocol`](lean/Conjectures/LogRank/SzProtocol.lean) | 822 | 1 | `2b175b8bd` |
| 46 | 哥德巴赫 | [`FixedEvenRightHalfPlaneSeparatedSampleUniqueness`](lean/Conjectures/Goldbach/FixedEvenRightHalfPlaneSeparatedSampleUniqueness.lean) | 799 | 0 | `e2f297b70` |
| 47 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` |
| 48 | 哥德巴赫 | [`FixedEvenAllSmallCubicSimplexTraceBound`](lean/Conjectures/Goldbach/FixedEvenAllSmallCubicSimplexTraceBound.lean) | 765 | 0 | `40f82dc6c` |
| 49 | BSD 猜想 | [`ClosureC04RfTransport`](lean/Conjectures/Bsd/ClosureC04RfTransport.lean) | 760 | 1 | `d33890a58` |
| 50 | BSD 猜想 | [`TransHwSsSpectralEnergy`](lean/Conjectures/Bsd/TransHwSsSpectralEnergy.lean) | 732 | 1 | `d4df5e57f` |
| 51 | 哥德巴赫 | [`RoughCentralDiscrepancyTraceAndToeplitzSharpness`](lean/Conjectures/Goldbach/RoughCentralDiscrepancyTraceAndToeplitzSharpness.lean) | 730 | 0 | `0ae385a04` |
| 52 | Erdős 问题 | [`TuzaOppositeEdgeResilience`](lean/Conjectures/Erdos/TuzaOppositeEdgeResilience.lean) | 723 | 0 | `c5f69bfc7` |
| 53 | 哥德巴赫 | [`TmDescendingCoprimeClock`](lean/Conjectures/Goldbach/TmDescendingCoprimeClock.lean) | 715 | 0 | `8a7fbde71` |
| 54 | Erdős 问题 | [`SmoothTriplesRankinDivisorTail`](lean/Conjectures/Erdos/SmoothTriplesRankinDivisorTail.lean) | 687 | 0 | `95804ef54` |
| 55 | MOLS(10) | [`S3Z3TransversalConfinement`](lean/Conjectures/MolsTen/S3Z3TransversalConfinement.lean) | 685 | 0 | `5a7a3d57e` |
| 56 | 哥德巴赫 | [`FixedEvenInversePhaseSeparableCost`](lean/Conjectures/Goldbach/FixedEvenInversePhaseSeparableCost.lean) | 669 | 0 | `84b3073ae` |
| 57 | BSD 猜想 | [`UpperAirSubsP373VeloTiltPush`](lean/Conjectures/Bsd/UpperAirSubsP373VeloTiltPush.lean) | 661 | 1 | `412213b6c` |
| 58 | 对数秩猜想 | [`MuSimulate`](lean/Conjectures/LogRank/MuSimulate.lean) | 651 | 0 | `09b664214` |
| 59 | 哥德巴赫 | [`Hpz80sLeaves`](lean/Conjectures/Goldbach/Hpz80sLeaves.lean) | 647 | 0 | `99d1c5a7e` |
| 60 | 哥德巴赫 | [`Hpz79vPrices`](lean/Conjectures/Goldbach/Hpz79vPrices.lean) | 642 | 0 | `fdf36b475` |
| 61 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` |
| 62 | BSD 猜想 | [`WavecWordgridGroupValid`](lean/Conjectures/Bsd/WavecWordgridGroupValid.lean) | 610 | 1 | `7ed5dac4b` |
| 63 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` |
| 64 | 3n+1（考拉兹）猜想 | [`DriftGrid`](lean/Conjectures/Collatz/DriftGrid.lean) | 579 | 0 | `00b1165d3` |
| 65 | Erdős 问题 | [`TuzaMinimalPathDeletion`](lean/Conjectures/Erdos/TuzaMinimalPathDeletion.lean) | 578 | 0 | `1993b21e8` |
| 66 | 哥德巴赫 | [`FixedEvenRatiosModelHalfResidue`](lean/Conjectures/Goldbach/FixedEvenRatiosModelHalfResidue.lean) | 577 | 0 | `69b0990dc` |
| 67 | 哥德巴赫 | [`Hpz79aTariff`](lean/Conjectures/Goldbach/Hpz79aTariff.lean) | 570 | 0 | `dee14fd1c` |
| 68 | Vizing 猜想 | [`RookResidualFiftyThreeAllPartners`](lean/Conjectures/Vizing/RookResidualFiftyThreeAllPartners.lean) | 566 | 0 | `9d2fce9b7` |
| 69 | Vizing 猜想 | [`TruncatedIncidenceChargeInequalities`](lean/Conjectures/Vizing/TruncatedIncidenceChargeInequalities.lean) | 561 | 0 | `e2228e990` |
| 70 | MOLS(10) | [`S4UuUnmarkedMatchingLaw`](lean/Conjectures/MolsTen/S4UuUnmarkedMatchingLaw.lean) | 555 | 0 | `dfb9f0220` |
| 71 | MOLS(10) | [`S3TriplePairStabilizerNormalization`](lean/Conjectures/MolsTen/S3TriplePairStabilizerNormalization.lean) | 546 | 0 | `ef1c92c99` |
| 72 | 哥德巴赫 | [`Hpz79aDual`](lean/Conjectures/Goldbach/Hpz79aDual.lean) | 544 | 0 | `7bbf703df` |
| 73 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` |
| 74 | 5-流猜想 | [`OddnessFourBadSixCut`](lean/Conjectures/FiveFlow/OddnessFourBadSixCut.lean) | 536 | 0 | `5d9c70bcd` |
| 75 | 哥德巴赫 | [`Hpz80sGap`](lean/Conjectures/Goldbach/Hpz80sGap.lean) | 534 | 0 | `2a46aa0aa` |
| 76 | Erdős 问题 | [`TuzaOneSharedLinkRingReduction`](lean/Conjectures/Erdos/TuzaOneSharedLinkRingReduction.lean) | 508 | 0 | `61a2feb9f` |
| 77 | 3n+1（考拉兹）猜想 | [`DriftRoundedLap`](lean/Conjectures/Collatz/DriftRoundedLap.lean) | 503 | 0 | `895e26c69` |
| 78 | BSD 猜想 | [`ClosureVmarkRayMarklex`](lean/Conjectures/Bsd/ClosureVmarkRayMarklex.lean) | 500 | 1 | `7ee050a2c` |
| 79 | MOLS(10) | [`S3ExtremalOrbitReduction`](lean/Conjectures/MolsTen/S3ExtremalOrbitReduction.lean) | 486 | 0 | `11786bb2f` |
| 80 | BSD 猜想（反驳） | [`Refute766da88780a8981fdf056be9`](lean/Conjectures/Cuts/Refute766da88780a8981fdf056be9.lean) | 486 | 1 | `f53870b5e` |
| 81 | 哥德巴赫 | [`Hpz81aJump`](lean/Conjectures/Goldbach/Hpz81aJump.lean) | 482 | 0 | `ec917bc85` |
| 82 | 哥德巴赫 | [`Hpz77sCut`](lean/Conjectures/Goldbach/Hpz77sCut.lean) | 482 | 0 | `53bbc401b` |
| 83 | PCC/AH 与零点分析 | [`Tb03`](lean/Conjectures/TriangleLogSaving/Tb03.lean) | 480 | 0 | `c5df9c97c` |
| 84 | 哥德巴赫 | [`BsdClosurePlaceApiDifflog`](lean/Conjectures/Goldbach/BsdClosurePlaceApiDifflog.lean) | 469 | 1 | `a1574549a` |
| 85 | BSD 猜想 | [`ClosureHwTWidthScoreVol`](lean/Conjectures/Bsd/ClosureHwTWidthScoreVol.lean) | 462 | 1 | `f6aed688a` |
| 86 | Vizing 猜想 | [`EightRowsForSharedEdgeStaticBounds`](lean/Conjectures/Vizing/EightRowsForSharedEdgeStaticBounds.lean) | 461 | 0 | `e8ed3086d` |
| 87 | BSD 猜想 | [`ClosureP15RfCrossV2`](lean/Conjectures/Bsd/ClosureP15RfCrossV2.lean) | 460 | 1 | `3b09eb2a0` |
| 88 | 哥德巴赫 | [`FixedEvenCausalEnergyUniform`](lean/Conjectures/Goldbach/FixedEvenCausalEnergyUniform.lean) | 454 | 0 | `369b6e9c0` |
| 89 | 中心手稿 | [`FieldDoubleCosetTest`](lean/Conjectures/CenterManuscripts/FieldDoubleCosetTest.lean) | 434 | 1 | `14733ae0d` |
| 90 | Vizing 猜想 | [`RelativeCostsForACliqueAndTwins`](lean/Conjectures/Vizing/RelativeCostsForACliqueAndTwins.lean) | 431 | 0 | `aa5aab75b` |
| 91 | BSD 猜想 | [`ClosureHwBandSplitRewardGap`](lean/Conjectures/Bsd/ClosureHwBandSplitRewardGap.lean) | 428 | 3 | `361fad5ab` |
| 92 | MOLS(10) | [`S3TriplePairForcedFarAndArms`](lean/Conjectures/MolsTen/S3TriplePairForcedFarAndArms.lean) | 420 | 0 | `7e44e65d3` |
| 93 | Erdős 问题 | [`SidonExtensionImpliesLogarithmicPrefixDensity`](lean/Conjectures/Erdos/SidonExtensionImpliesLogarithmicPrefixDensity.lean) | 418 | 0 | `e5f44d059` |
| 94 | 哥德巴赫 | [`TmTwoOrbitsSparseArithmeticWitness`](lean/Conjectures/Goldbach/TmTwoOrbitsSparseArithmeticWitness.lean) | 407 | 0 | `7f5abae5e` |
| 95 | BSD 猜想 | [`ShaV3CohomToRational`](lean/Conjectures/Bsd/ShaV3CohomToRational.lean) | 402 | 1 | `d471782e8` |
| 96 | BSD 猜想 | [`ClosureP15RfSharpV2`](lean/Conjectures/Bsd/ClosureP15RfSharpV2.lean) | 401 | 1 | `751939ed1` |
| 97 | BSD 猜想 | [`UpperAirSubsP373EchoSamplingFmeasure`](lean/Conjectures/Bsd/UpperAirSubsP373EchoSamplingFmeasure.lean) | 400 | 1 | `57e105742` |
| 98 | BSD 猜想 | [`WavefC09WeaverLink`](lean/Conjectures/Bsd/WavefC09WeaverLink.lean) | 399 | 1 | `46edb90ab` |
| 99 | 孪生素数 | [`Fqgl2Gamma0HaarIndex`](lean/Conjectures/TwinPrimes/Fqgl2Gamma0HaarIndex.lean) | 392 | 0 | `3154cafcc` |
| 100 | 3n+1（考拉兹）猜想 | [`ArcLiftFiniteness`](lean/Conjectures/Collatz/ArcLiftFiniteness.lean) | 389 | 0 | `61496b8ab` |
| 101 | 哥德巴赫 | [`PortCharTwoShiftedSquarefullDegreeTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSquarefullDegreeTail.lean) | 385 | 0 | `e75fe4395` |
| 102 | MOLS(10) | [`S3FarTraceAndGaleRyser`](lean/Conjectures/MolsTen/S3FarTraceAndGaleRyser.lean) | 383 | 0 | `9cf02de13` |
| 103 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` |
| 104 | BSD 猜想 | [`ClosureShaDelayHnTheory`](lean/Conjectures/Bsd/ClosureShaDelayHnTheory.lean) | 363 | 1 | `df295963d` |
| 105 | 哥德巴赫 | [`TmGuardedGapReturn`](lean/Conjectures/Goldbach/TmGuardedGapReturn.lean) | 362 | 0 | `f0e4abecc` |
| 106 | 勒让德猜想 | [`LiLiuRampFloor`](lean/Conjectures/Legendre/LiLiuRampFloor.lean) | 355 | 0 | `3cde11498` |
| 107 | 3n+1（考拉兹）猜想 | [`ArcRepeatedRun`](lean/Conjectures/Collatz/ArcRepeatedRun.lean) | 349 | 0 | `979e1a429` |
| 108 | MOLS(10) | [`S4SxExplicitFarGraph`](lean/Conjectures/MolsTen/S4SxExplicitFarGraph.lean) | 344 | 0 | `f818ef974` |
| 109 | BSD 猜想 | [`ClosurePenSteps`](lean/Conjectures/Bsd/ClosurePenSteps.lean) | 342 | 1 | `95cff0860` |
| 110 | Erdős 问题 | [`SidonAdaptiveModuliResidueEnergy`](lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) | 340 | 0 | `8575b5100` |
| 111 | 哥德巴赫 | [`Hpz79aPin`](lean/Conjectures/Goldbach/Hpz79aPin.lean) | 340 | 0 | `92bb84b40` |
| 112 | 哥德巴赫 | [`RoughEffectiveSiegelBarrierAndCharMoment`](lean/Conjectures/Goldbach/RoughEffectiveSiegelBarrierAndCharMoment.lean) | 338 | 0 | `4f7a12345` |
| 113 | 3n+1（考拉兹）猜想 | [`ArcShiftClock`](lean/Conjectures/Collatz/ArcShiftClock.lean) | 334 | 0 | `e811b9e4d` |
| 114 | 哥德巴赫 | [`BsdClosurePlaceDiscrLb`](lean/Conjectures/Goldbach/BsdClosurePlaceDiscrLb.lean) | 329 | 1 | `1fb47098a` |
| 115 | BSD 猜想 | [`WavecRouteWeaveUnivIso`](lean/Conjectures/Bsd/WavecRouteWeaveUnivIso.lean) | 329 | 1 | `b6876f393` |
| 116 | BSD 猜想 | [`ClosureP15RfPeriodV2`](lean/Conjectures/Bsd/ClosureP15RfPeriodV2.lean) | 324 | 1 | `800229ba3` |
| 117 | 哥德巴赫 | [`FixedEvenPoissonBoundaryModulus`](lean/Conjectures/Goldbach/FixedEvenPoissonBoundaryModulus.lean) | 323 | 0 | `2a64011cc` |
| 118 | 哥德巴赫 | [`Hpz81aBlocks`](lean/Conjectures/Goldbach/Hpz81aBlocks.lean) | 322 | 0 | `735b2c881` |
| 119 | 哥德巴赫 | [`ExplorepEZeroHeightTransport`](lean/Conjectures/Goldbach/ExplorepEZeroHeightTransport.lean) | 321 | 0 | `d4a7ed8c8` |
| 120 | 3n+1（考拉兹）猜想 | [`FourthFiniteLabelCost`](lean/Conjectures/Collatz/FourthFiniteLabelCost.lean) | 319 | 0 | `1ae9ff203` |
| 121 | 哥德巴赫 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` |
| 122 | BSD 猜想 | [`ClosureShaCrossTheory`](lean/Conjectures/Bsd/ClosureShaCrossTheory.lean) | 313 | 1 | `efd8e07dc` |
| 123 | 哥德巴赫 | [`Hpz77sSplit`](lean/Conjectures/Goldbach/Hpz77sSplit.lean) | 312 | 0 | `8dbd1fb32` |
| 124 | 哥德巴赫 | [`BsdClosurePlaceExistsUniformInt`](lean/Conjectures/Goldbach/BsdClosurePlaceExistsUniformInt.lean) | 311 | 1 | `d3168274d` |
| 125 | 中心手稿 | [`FieldSingularPointDecision`](lean/Conjectures/CenterManuscripts/FieldSingularPointDecision.lean) | 311 | 1 | `a0bd8b9d1` |
| 126 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` |
| 127 | BSD 猜想 | [`ClosureP15RfBaseV2`](lean/Conjectures/Bsd/ClosureP15RfBaseV2.lean) | 308 | 1 | `09043f607` |
| 128 | 哥德巴赫 | [`RoughSzpiroPadicAndMersenneUnitary`](lean/Conjectures/Goldbach/RoughSzpiroPadicAndMersenneUnitary.lean) | 308 | 0 | `4b80b666b` |
| 129 | Erdős 问题 | [`TuzaLinkMatchingStrictStep`](lean/Conjectures/Erdos/TuzaLinkMatchingStrictStep.lean) | 307 | 0 | `b4a72ba28` |
| 130 | 3n+1（考拉兹）猜想 | [`DriftLocking`](lean/Conjectures/Collatz/DriftLocking.lean) | 305 | 0 | `3684a8fc4` |
| 131 | 哥德巴赫 | [`BsdClosurePlaceLePadRadius`](lean/Conjectures/Goldbach/BsdClosurePlaceLePadRadius.lean) | 303 | 1 | `366f9d092` |
| 132 | MOLS(10) | [`S4UuForcedFarStructure`](lean/Conjectures/MolsTen/S4UuForcedFarStructure.lean) | 302 | 0 | `4c0bd57d1` |
| 133 | 哥德巴赫 | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` |
| 134 | BSD 猜想 | [`LowerP317EncArrowCoherence`](lean/Conjectures/Bsd/LowerP317EncArrowCoherence.lean) | 298 | 2 | `d6a9d9f2c` |
| 135 | BSD 猜想 | [`ClosureShaRebuildTheory`](lean/Conjectures/Bsd/ClosureShaRebuildTheory.lean) | 297 | 1 | `0b84b372e` |
| 136 | 哥德巴赫 | [`Cond2CubicPlateau`](lean/Conjectures/Goldbach/Cond2CubicPlateau.lean) | 291 | 0 | `1ce7da58c` |
| 137 | 哥德巴赫 | [`Hpz81aSlack`](lean/Conjectures/Goldbach/Hpz81aSlack.lean) | 287 | 0 | `06067ab87` |
| 138 | BSD 猜想 | [`ShaAvImpossibleV2OpsTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV2OpsTheory.lean) | 280 | 1 | `d0d79601c` |
| 139 | Erdős 问题 | [`Hgt2ThreeLastSites`](lean/Conjectures/Erdos/Hgt2ThreeLastSites.lean) | 278 | 0 | `d6607ce1a` |
| 140 | 哥德巴赫 | [`BsdClosurePlaceUnramIffInertia`](lean/Conjectures/Goldbach/BsdClosurePlaceUnramIffInertia.lean) | 277 | 1 | `57ce7f4e0` |
| 141 | 哥德巴赫 | [`RoughLogarithmicWeightLinearSieveMasterLaw`](lean/Conjectures/Goldbach/RoughLogarithmicWeightLinearSieveMasterLaw.lean) | 277 | 0 | `477228cbe` |
| 142 | 中心手稿 | [`RankMellinJets`](lean/Conjectures/CenterManuscripts/RankMellinJets.lean) | 274 | 0 | `346e17251` |
| 143 | 哥德巴赫 | [`AtgRampThinLayer`](lean/Conjectures/Goldbach/AtgRampThinLayer.lean) | 273 | 0 | `f4532885b` |
| 144 | 中心手稿 | [`RankMomentCutoff`](lean/Conjectures/CenterManuscripts/RankMomentCutoff.lean) | 270 | 0 | `a3c35b8b8` |
| 145 | Erdős 问题 | [`Hgt2PartQuotaEnergy`](lean/Conjectures/Erdos/Hgt2PartQuotaEnergy.lean) | 265 | 0 | `3e7ac2f4b` |
| 146 | 5-流猜想 | [`CubicSplittingReduction`](lean/Conjectures/FiveFlow/CubicSplittingReduction.lean) | 263 | 0 | `47e62a295` |
| 147 | BSD 猜想（反驳） | [`Refute3ecca1482e14b493cec48cb1`](lean/Conjectures/Cuts/Refute3ecca1482e14b493cec48cb1.lean) | 263 | 4 | `dc1e27e6b` |
| 148 | 哥德巴赫 | [`Hpz78sCount`](lean/Conjectures/Goldbach/Hpz78sCount.lean) | 261 | 0 | `9cc013bde` |
| 149 | 哥德巴赫 | [`PortBinaryPolyCompatibleTupleLcmCardinality`](lean/Conjectures/Goldbach/PortBinaryPolyCompatibleTupleLcmCardinality.lean) | 260 | 0 | `bd1f14f14` |
| 150 | BSD 猜想 | [`UpperAbLedgerClutchBudget`](lean/Conjectures/Bsd/UpperAbLedgerClutchBudget.lean) | 259 | 1 | `b6de157e6` |
| 151 | Erdős 问题 | [`TuzaAnchoredLinkInduction`](lean/Conjectures/Erdos/TuzaAnchoredLinkInduction.lean) | 257 | 0 | `72a2e4a00` |
| 152 | 哥德巴赫 | [`ExplorepFMissingSampleAlias`](lean/Conjectures/Goldbach/ExplorepFMissingSampleAlias.lean) | 255 | 0 | `ce0fed9cd` |
| 153 | 哥德巴赫 | [`BsdClosurePlacePadFrobSpec`](lean/Conjectures/Goldbach/BsdClosurePlacePadFrobSpec.lean) | 255 | 1 | `85d56234c` |
| 154 | BSD 猜想 | [`ClosureLabelCouplingTvApi`](lean/Conjectures/Bsd/ClosureLabelCouplingTvApi.lean) | 255 | 3 | `c7a82057d` |
| 155 | 3n+1（考拉兹）猜想 | [`BridgeArcFamily`](lean/Conjectures/Collatz/BridgeArcFamily.lean) | 247 | 0 | `86fc9fde8` |
| 156 | 哥德巴赫 | [`FixedEvenCauchyPowersCancellation`](lean/Conjectures/Goldbach/FixedEvenCauchyPowersCancellation.lean) | 244 | 0 | `3f6e7ae4f` |
| 157 | 3n+1（考拉兹）猜想 | [`ArcLinkedEdits`](lean/Conjectures/Collatz/ArcLinkedEdits.lean) | 244 | 0 | `d137a0a3e` |
| 158 | 3n+1（考拉兹）猜想 | [`ArcLiftLogGap`](lean/Conjectures/Collatz/ArcLiftLogGap.lean) | 244 | 0 | `1220ddfa0` |
| 159 | 哥德巴赫 | [`AlpogeOddCenterSeriesIdentity`](lean/Conjectures/Goldbach/AlpogeOddCenterSeriesIdentity.lean) | 240 | 0 | `9451ed7bd` |
| 160 | BSD 猜想 | [`ClosureHwBudgetsSlackDeliver`](lean/Conjectures/Bsd/ClosureHwBudgetsSlackDeliver.lean) | 239 | 2 | `1ad084136` |
| 161 | 哥德巴赫 | [`ZpMomentTail`](lean/Conjectures/Goldbach/ZpMomentTail.lean) | 237 | 0 | `945fc1760` |
| 162 | 哥德巴赫 | [`Hpz80aPaired`](lean/Conjectures/Goldbach/Hpz80aPaired.lean) | 236 | 0 | `f4270db2e` |
| 163 | 哥德巴赫 | [`ExplorepEZeroHeightBridge`](lean/Conjectures/Goldbach/ExplorepEZeroHeightBridge.lean) | 235 | 0 | `7425683c0` |
| 164 | Erdős 问题 | [`Hgt2SingletonSupport`](lean/Conjectures/Erdos/Hgt2SingletonSupport.lean) | 231 | 0 | `16ebb9739` |
| 165 | BSD 猜想 | [`ClosureShaPrimerTheory`](lean/Conjectures/Bsd/ClosureShaPrimerTheory.lean) | 227 | 1 | `dd9fb5dbf` |
| 166 | BSD 猜想 | [`ShaV3CrossTheory`](lean/Conjectures/Bsd/ShaV3CrossTheory.lean) | 225 | 1 | `74ff6f53e` |
| 167 | BSD 猜想 | [`WavecWordgridReindexTransport`](lean/Conjectures/Bsd/WavecWordgridReindexTransport.lean) | 223 | 1 | `e4f26c8b1` |
| 168 | Erdős 问题 | [`SmoothTriplesSmallRowMass`](lean/Conjectures/Erdos/SmoothTriplesSmallRowMass.lean) | 222 | 0 | `178ca8056` |
| 169 | 哥德巴赫 | [`ZpBandPayment`](lean/Conjectures/Goldbach/ZpBandPayment.lean) | 220 | 0 | `5c3d927a8` |
| 170 | Erdős 问题 | [`Hgt2PairedRepresentatives`](lean/Conjectures/Erdos/Hgt2PairedRepresentatives.lean) | 219 | 0 | `a254e3cc5` |
| 171 | BSD 猜想 | [`ShaAvStarComparisonTrans`](lean/Conjectures/Bsd/ShaAvStarComparisonTrans.lean) | 219 | 6 | `b1800d88a` |
| 172 | 哥德巴赫 | [`ExplorepFFirstPoleZero`](lean/Conjectures/Goldbach/ExplorepFFirstPoleZero.lean) | 217 | 0 | `f7903b61f` |
| 173 | 哥德巴赫 | [`Hpz80aGrid`](lean/Conjectures/Goldbach/Hpz80aGrid.lean) | 215 | 0 | `62d12b440` |
| 174 | Erdős 问题 | [`TuzaTwoStarRelease`](lean/Conjectures/Erdos/TuzaTwoStarRelease.lean) | 210 | 0 | `907dfa4e1` |
| 175 | Erdős 问题 | [`TuzaSeparatedSharedLinksRingReduction`](lean/Conjectures/Erdos/TuzaSeparatedSharedLinksRingReduction.lean) | 209 | 0 | `4f2736b8e` |
| 176 | 哥德巴赫 | [`PortCharTwoShiftedSmoothSquarefreeRankinTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSmoothSquarefreeRankinTail.lean) | 209 | 0 | `ba7075ce6` |
| 177 | 哥德巴赫 | [`ZpSpectrumSurvival`](lean/Conjectures/Goldbach/ZpSpectrumSurvival.lean) | 208 | 0 | `c3cbbedcb` |
| 178 | 3n+1（考拉兹）猜想 | [`IntegerDisplacement`](lean/Conjectures/Collatz/IntegerDisplacement.lean) | 206 | 0 | `372f67965` |
| 179 | 哥德巴赫 | [`Cond2ExteriorMajor`](lean/Conjectures/Goldbach/Cond2ExteriorMajor.lean) | 203 | 0 | `f80254cfb` |
| 180 | 哥德巴赫 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` |
| 181 | 3n+1（考拉兹）猜想 | [`BasinCycleQuantile`](lean/Conjectures/Collatz/BasinCycleQuantile.lean) | 201 | 0 | `22ffbc2b2` |
| 182 | 中心手稿 | [`HqqSquareSufficient`](lean/Conjectures/CenterManuscripts/HqqSquareSufficient.lean) | 201 | 0 | `a2b36c080` |
| 183 | 哥德巴赫 | [`BsdClosurePlacePadcongrExt`](lean/Conjectures/Goldbach/BsdClosurePlacePadcongrExt.lean) | 198 | 1 | `bcf6d4f78` |
| 184 | BSD 猜想 | [`WavecInterchangeUnzipLaws`](lean/Conjectures/Bsd/WavecInterchangeUnzipLaws.lean) | 197 | 1 | `79074c751` |
| 185 | Erdős 问题 | [`SidonTwoBlockConflictRetention`](lean/Conjectures/Erdos/SidonTwoBlockConflictRetention.lean) | 192 | 0 | `c7694c141` |
| 186 | 哥德巴赫 | [`ZpLeakageMaximum`](lean/Conjectures/Goldbach/ZpLeakageMaximum.lean) | 192 | 0 | `2a2d11c33` |
| 187 | 3n+1（考拉兹）猜想 | [`ArcLiftBudget`](lean/Conjectures/Collatz/ArcLiftBudget.lean) | 192 | 0 | `5cb1497cb` |
| 188 | 哥德巴赫 | [`LiLiuMixedClosure`](lean/Conjectures/Goldbach/LiLiuMixedClosure.lean) | 191 | 0 | `f692220a5` |
| 189 | BSD 猜想 | [`ClosureP15RfIsTapeV2`](lean/Conjectures/Bsd/ClosureP15RfIsTapeV2.lean) | 190 | 1 | `cb66e759a` |
| 190 | 哥德巴赫 | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` |
| 191 | MOLS(10) | [`S4CyclicTwoBlockerExclusion`](lean/Conjectures/MolsTen/S4CyclicTwoBlockerExclusion.lean) | 186 | 0 | `824ed810d` |
| 192 | MOLS(10) | [`S4SingletonDeficitBound`](lean/Conjectures/MolsTen/S4SingletonDeficitBound.lean) | 185 | 0 | `b39a85c40` |
| 193 | 哥德巴赫 | [`Cond2CollisionSecond`](lean/Conjectures/Goldbach/Cond2CollisionSecond.lean) | 185 | 0 | `13d3776c4` |
| 194 | 样本压缩猜想 | [`FiniteCoverMenu`](lean/Conjectures/SampleCompression/FiniteCoverMenu.lean) | 185 | 0 | `f9be17a9d` |
| 195 | 哥德巴赫 | [`ZpMomentInversion`](lean/Conjectures/Goldbach/ZpMomentInversion.lean) | 183 | 0 | `51d03b687` |
| 196 | BSD 猜想 | [`ClosureHwGGaussianUpgrade`](lean/Conjectures/Bsd/ClosureHwGGaussianUpgrade.lean) | 183 | 1 | `d0e4b5a65` |
| 197 | BSD 猜想 | [`UpperSsBalletPerfV4`](lean/Conjectures/Bsd/UpperSsBalletPerfV4.lean) | 183 | 1 | `ab0bb6301` |
| 198 | 哥德巴赫 | [`Red2RoughMobiusLeastFactorStrict`](lean/Conjectures/Goldbach/Red2RoughMobiusLeastFactorStrict.lean) | 179 | 0 | `6ccaccbf7` |
| 199 | 3n+1（考拉兹）猜想 | [`ImageLongRuns`](lean/Conjectures/Collatz/ImageLongRuns.lean) | 179 | 0 | `192f3d051` |
| 200 | Erdős 问题 | [`Hgt2CrossUnionPolynomial`](lean/Conjectures/Erdos/Hgt2CrossUnionPolynomial.lean) | 178 | 0 | `75235f4fd` |
| 201 | 哥德巴赫 | [`AtgRampStability`](lean/Conjectures/Goldbach/AtgRampStability.lean) | 178 | 0 | `c37033b08` |
| 202 | BSD 猜想（反驳） | [`Refute5d824f05e83f12b28fab79ff`](lean/Conjectures/Cuts/Refute5d824f05e83f12b28fab79ff.lean) | 176 | 1 | `0fe62ed8c` |
| 203 | 中心手稿 | [`HqqContactLift`](lean/Conjectures/CenterManuscripts/HqqContactLift.lean) | 175 | 0 | `7e2b027f7` |
| 204 | 哥德巴赫 | [`AiDivisorInformation`](lean/Conjectures/Goldbach/AiDivisorInformation.lean) | 173 | 0 | `1c0ebc1b2` |
| 205 | 哥德巴赫 | [`Hpz75mHistory`](lean/Conjectures/Goldbach/Hpz75mHistory.lean) | 171 | 0 | `d138eaa60` |
| 206 | BSD 猜想 | [`ClosureC15Stage`](lean/Conjectures/Bsd/ClosureC15Stage.lean) | 166 | 1 | `7aba13c8e` |
| 207 | Erdős 问题 | [`Hgt2PartPriceOrder`](lean/Conjectures/Erdos/Hgt2PartPriceOrder.lean) | 166 | 0 | `a4ce20de3` |
| 208 | Erdős 问题 | [`Hgt2HalfVertexMix`](lean/Conjectures/Erdos/Hgt2HalfVertexMix.lean) | 164 | 0 | `6034b5424` |
| 209 | 哥德巴赫 | [`BsdClosureRadcomVarSpansLipAt`](lean/Conjectures/Goldbach/BsdClosureRadcomVarSpansLipAt.lean) | 162 | 0 | `255ed8b48` |
| 210 | 哥德巴赫 | [`Hpz49sRatio`](lean/Conjectures/Goldbach/Hpz49sRatio.lean) | 158 | 0 | `a4da996e3` |
| 211 | 哥德巴赫 | [`ExplorepFSquarePoleResidue`](lean/Conjectures/Goldbach/ExplorepFSquarePoleResidue.lean) | 157 | 0 | `5ad661736` |
| 212 | Erdős 问题 | [`Hgt2TwoClassPacking`](lean/Conjectures/Erdos/Hgt2TwoClassPacking.lean) | 156 | 0 | `6ccfe8254` |
| 213 | BSD 猜想 | [`ShaAvStarEuclideanThales`](lean/Conjectures/Bsd/ShaAvStarEuclideanThales.lean) | 154 | 3 | `390010602` |
| 214 | Erdős 问题 | [`Hgt2PartialClassMatching`](lean/Conjectures/Erdos/Hgt2PartialClassMatching.lean) | 153 | 0 | `4f95279a0` |
| 215 | Erdős 问题 | [`SmoothTriplesShortLagWindow`](lean/Conjectures/Erdos/SmoothTriplesShortLagWindow.lean) | 150 | 0 | `ca154c3eb` |
| 216 | 哥德巴赫 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` |
| 217 | Erdős 问题 | [`Hgt2FixedTableAvoidance`](lean/Conjectures/Erdos/Hgt2FixedTableAvoidance.lean) | 147 | 0 | `949b3eb60` |
| 218 | Erdős 问题 | [`Hgt2WalshSliceMass`](lean/Conjectures/Erdos/Hgt2WalshSliceMass.lean) | 147 | 0 | `306ca267b` |
| 219 | BSD 猜想 | [`ClosureShaArchTheory`](lean/Conjectures/Bsd/ClosureShaArchTheory.lean) | 146 | 1 | `3d2e881b1` |
| 220 | 哥德巴赫 | [`LiLiuLiftedOddSplit`](lean/Conjectures/Goldbach/LiLiuLiftedOddSplit.lean) | 146 | 1 | `2adf136fa` |
| 221 | BSD 猜想 | [`ShaAvArenaEdgeVariance`](lean/Conjectures/Bsd/ShaAvArenaEdgeVariance.lean) | 143 | 3 | `887475a1c` |
| 222 | 哥德巴赫 | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` |
| 223 | 哥德巴赫 | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` |
| 224 | 广义拉马努金猜想 | [`NilpotentDoubleTrace`](lean/Conjectures/GeneralizedRamanujan/NilpotentDoubleTrace.lean) | 139 | 0 | `92294263d` |
| 225 | 哥德巴赫 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` |
| 226 | 哥德巴赫 | [`Cond2BinomialWindow`](lean/Conjectures/Goldbach/Cond2BinomialWindow.lean) | 137 | 0 | `f6052a73c` |
| 227 | 哥德巴赫 | [`Cond2NewtonLayers`](lean/Conjectures/Goldbach/Cond2NewtonLayers.lean) | 137 | 0 | `fb83dbdfe` |
| 228 | BSD 猜想 | [`ClosureErDownFinishHwTests`](lean/Conjectures/Bsd/ClosureErDownFinishHwTests.lean) | 136 | 1 | `fabea3aaa` |
| 229 | BSD 猜想 | [`ClosureHwEnSysIntegral`](lean/Conjectures/Bsd/ClosureHwEnSysIntegral.lean) | 136 | 1 | `978846604` |
| 230 | BSD 猜想 | [`ClosureShaAssemblyImpossible`](lean/Conjectures/Bsd/ClosureShaAssemblyImpossible.lean) | 135 | 1 | `5ae328483` |
| 231 | 3n+1（考拉兹）猜想 | [`ArcPrefixCapacity`](lean/Conjectures/Collatz/ArcPrefixCapacity.lean) | 135 | 0 | `fa800ad3d` |
| 232 | Erdős 问题 | [`Hgt2ThirdCluster`](lean/Conjectures/Erdos/Hgt2ThirdCluster.lean) | 134 | 0 | `a622e30af` |
| 233 | BSD 猜想 | [`ClosureVmarkSeedReduction`](lean/Conjectures/Bsd/ClosureVmarkSeedReduction.lean) | 134 | 1 | `bb5196e59` |
| 234 | BSD 猜想（反驳） | [`Refute12f19224c73147ad541fba2b`](lean/Conjectures/Cuts/Refute12f19224c73147ad541fba2b.lean) | 132 | 1 | `f7d4c98ca` |
| 235 | Erdős 问题 | [`Hgt2SwitchCorrelation`](lean/Conjectures/Erdos/Hgt2SwitchCorrelation.lean) | 131 | 0 | `086e218e7` |
| 236 | Erdős 问题 | [`Hgt2SharedCoordinates`](lean/Conjectures/Erdos/Hgt2SharedCoordinates.lean) | 130 | 0 | `a9c0938f9` |
| 237 | 哥德巴赫 | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` |
| 238 | K₆₄ 的完美 1-因子分解 | [`K28PerfectOneFactorization`](lean/Conjectures/PerfectFactorsSixtyFour/K28PerfectOneFactorization.lean) | 129 | 0 | `d28313333` |
| 239 | Erdős 问题 | [`E1191QuadraticResiduePacking`](lean/Conjectures/Erdos/E1191QuadraticResiduePacking.lean) | 128 | 0 | `6caf5a38d` |
| 240 | 哥德巴赫 | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` |
| 241 | BSD 猜想 | [`ClosureHwClutchAllocationScores`](lean/Conjectures/Bsd/ClosureHwClutchAllocationScores.lean) | 127 | 2 | `c1b6801de` |
| 242 | BSD 猜想 | [`LowerWavebMixCompareBeamV2`](lean/Conjectures/Bsd/LowerWavebMixCompareBeamV2.lean) | 124 | 1 | `0248ebb32` |
| 243 | Erdős 问题 | [`SidonExactExtensionStateForAFullWindow`](lean/Conjectures/Erdos/SidonExactExtensionStateForAFullWindow.lean) | 123 | 0 | `0f73f0e86` |
| 244 | 哥德巴赫（反驳） | [`Refuteea5b8db6a9abddd7f52a862a`](lean/Conjectures/Cuts/Refuteea5b8db6a9abddd7f52a862a.lean) | 123 | 0 | `8a723a94c` |
| 245 | Erdős 问题 | [`Hgt2TripleLaw`](lean/Conjectures/Erdos/Hgt2TripleLaw.lean) | 123 | 0 | `0e5c94ed1` |
| 246 | 哥德巴赫 | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` |
| 247 | 哥德巴赫 | [`Hpz75aSplit`](lean/Conjectures/Goldbach/Hpz75aSplit.lean) | 122 | 0 | `8555db995` |
| 248 | BSD 猜想 | [`ClosureErCouponsAndChoreo`](lean/Conjectures/Bsd/ClosureErCouponsAndChoreo.lean) | 122 | 1 | `223ae3cec` |
| 249 | MOLS(10) | [`S4ArrayIsotopyInvariance`](lean/Conjectures/MolsTen/S4ArrayIsotopyInvariance.lean) | 121 | 0 | `a45c8c6be` |
| 250 | Erdős 问题 | [`Hgt2CrossEnergy`](lean/Conjectures/Erdos/Hgt2CrossEnergy.lean) | 121 | 0 | `061d92e91` |
| 251 | BSD 猜想 | [`WavefC09EnergyTransfer`](lean/Conjectures/Bsd/WavefC09EnergyTransfer.lean) | 121 | 1 | `6ef729feb` |
| 252 | BSD 猜想 | [`ShaAvStarEuclideanBessel`](lean/Conjectures/Bsd/ShaAvStarEuclideanBessel.lean) | 120 | 3 | `76de2957e` |
| 253 | BSD 猜想 | [`ClosureHwStepAggregationCauchy`](lean/Conjectures/Bsd/ClosureHwStepAggregationCauchy.lean) | 119 | 1 | `0045d9be7` |
| 254 | BSD 猜想 | [`ClosureHwGearGainBracketUpper`](lean/Conjectures/Bsd/ClosureHwGearGainBracketUpper.lean) | 118 | 2 | `4d897c57f` |
| 255 | 中心手稿 | [`HqqIntervalProjection`](lean/Conjectures/CenterManuscripts/HqqIntervalProjection.lean) | 118 | 0 | `4bc8815e7` |
| 256 | 广义拉马努金猜想 | [`GenericLocalAssembly`](lean/Conjectures/GeneralizedRamanujan/GenericLocalAssembly.lean) | 118 | 0 | `d325cd1c3` |
| 257 | BSD 猜想 | [`ClosureErVfProducerRun`](lean/Conjectures/Bsd/ClosureErVfProducerRun.lean) | 117 | 1 | `430497f67` |
| 258 | BSD 猜想 | [`BridgeUpperRankUpperRational`](lean/Conjectures/Bsd/BridgeUpperRankUpperRational.lean) | 117 | 6 | `3d2372385` |
| 259 | 哥德巴赫 | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` |
| 260 | MOLS(10) | [`S4BcReindexingBridge`](lean/Conjectures/MolsTen/S4BcReindexingBridge.lean) | 116 | 0 | `399b7e44e` |
| 261 | 中心手稿 | [`CuspSquareCoefficients`](lean/Conjectures/CenterManuscripts/CuspSquareCoefficients.lean) | 116 | 0 | `d02ddb810` |
| 262 | MOLS(10) | [`S4Order4LatinDichotomy`](lean/Conjectures/MolsTen/S4Order4LatinDichotomy.lean) | 115 | 0 | `bca427a00` |
| 263 | 3n+1（考拉兹）猜想 | [`ArcSquareFrequency`](lean/Conjectures/Collatz/ArcSquareFrequency.lean) | 114 | 0 | `0da34c6b3` |
| 264 | MOLS(10) | [`UuBranchEliminator`](lean/Conjectures/MolsTen/UuBranchEliminator.lean) | 112 | 3 | `65e15fd86` |
| 265 | 3n+1（考拉兹）猜想 | [`ArcCeilingCount`](lean/Conjectures/Collatz/ArcCeilingCount.lean) | 112 | 0 | `e4676f226` |
| 266 | BSD 猜想 | [`ClosureLabelDoobPredictableQvApi`](lean/Conjectures/Bsd/ClosureLabelDoobPredictableQvApi.lean) | 109 | 3 | `d5cea7adc` |
| 267 | 哥德巴赫 | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` |
| 268 | MOLS(10) | [`S4CyclicVxExclusion`](lean/Conjectures/MolsTen/S4CyclicVxExclusion.lean) | 107 | 0 | `227e382aa` |
| 269 | MOLS(10) | [`S4UnmarkedLevelTwoFar`](lean/Conjectures/MolsTen/S4UnmarkedLevelTwoFar.lean) | 107 | 0 | `4e7604514` |
| 270 | BSD 猜想 | [`ClosureBook2PageTransportTheory`](lean/Conjectures/Bsd/ClosureBook2PageTransportTheory.lean) | 107 | 1 | `2441023bd` |
| 271 | 3n+1（考拉兹）猜想 | [`ArcAssembly`](lean/Conjectures/Collatz/ArcAssembly.lean) | 105 | 0 | `438f348b0` |
| 272 | BSD 猜想 | [`ClosureLabelEmVariationalApi`](lean/Conjectures/Bsd/ClosureLabelEmVariationalApi.lean) | 104 | 3 | `4f3f96b56` |
| 273 | Erdős 问题 | [`Hgt2ParallelLabels`](lean/Conjectures/Erdos/Hgt2ParallelLabels.lean) | 103 | 0 | `57ad94911` |
| 274 | 哥德巴赫 | [`Cond2SubsetVariance`](lean/Conjectures/Goldbach/Cond2SubsetVariance.lean) | 103 | 0 | `df71226fe` |
| 275 | BSD 猜想 | [`LowerP277C06StageGlue`](lean/Conjectures/Bsd/LowerP277C06StageGlue.lean) | 99 | 3 | `3ccbca8d1` |
| 276 | 3n+1（考拉兹）猜想 | [`ImageFirstHitPhase`](lean/Conjectures/Collatz/ImageFirstHitPhase.lean) | 99 | 0 | `99b2689c9` |
| 277 | 哥德巴赫 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` |
| 278 | 哥德巴赫 | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` |
| 279 | Erdős 问题 | [`E66IntervalExceptionBudget`](lean/Conjectures/Erdos/E66IntervalExceptionBudget.lean) | 97 | 0 | `c2b71de37` |
| 280 | MOLS(10) | [`S4IndexedFarTraceLaw`](lean/Conjectures/MolsTen/S4IndexedFarTraceLaw.lean) | 97 | 0 | `ee4efb967` |
| 281 | BSD 猜想 | [`ClosureLabelBranchingProcessApi`](lean/Conjectures/Bsd/ClosureLabelBranchingProcessApi.lean) | 97 | 3 | `1e03865a8` |
| 282 | 哥德巴赫 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` |
| 283 | 哥德巴赫 | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` |
| 284 | 哥德巴赫 | [`Cond2MarkedTail`](lean/Conjectures/Goldbach/Cond2MarkedTail.lean) | 95 | 0 | `db2bc01ba` |
| 285 | 哥德巴赫 | [`RoughS0HalfEnergyZeroConvolutionAdversaryCore`](lean/Conjectures/Goldbach/RoughS0HalfEnergyZeroConvolutionAdversaryCore.lean) | 95 | 0 | `517894d4a` |
| 286 | 经典论文开放问题 | [`MarkelDistinctProductOnePairCountEvenGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctProductOnePairCountEvenGeSix.lean) | 95 | 0 | `abb21a0d8` |
| 287 | 哥德巴赫 | [`PortWangSquarefreeOccupationFactorialCount`](lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) | 94 | 0 | `4b7de3ff8` |
| 288 | Erdős 问题 | [`Hgt2LayerKraft`](lean/Conjectures/Erdos/Hgt2LayerKraft.lean) | 94 | 0 | `08646babc` |
| 289 | BSD 猜想 | [`ClosureVmarkCopairApi`](lean/Conjectures/Bsd/ClosureVmarkCopairApi.lean) | 94 | 1 | `100c43021` |
| 290 | BSD 猜想 | [`LowerWavebMixSupportAlignV2`](lean/Conjectures/Bsd/LowerWavebMixSupportAlignV2.lean) | 93 | 1 | `d7beb04f4` |
| 291 | BSD 猜想 | [`WaveeP347ChartFoldReflDelta`](lean/Conjectures/Bsd/WaveeP347ChartFoldReflDelta.lean) | 92 | 4 | `b34df49e5` |
| 292 | 哥德巴赫 | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` |
| 293 | BSD 猜想 | [`ClosureRcSqSweepEuler`](lean/Conjectures/Bsd/ClosureRcSqSweepEuler.lean) | 90 | 1 | `fbbc16f62` |
| 294 | Erdős 问题 | [`Hgt2MarkedDerivative`](lean/Conjectures/Erdos/Hgt2MarkedDerivative.lean) | 88 | 0 | `f842fa5a8` |
| 295 | BSD 猜想 | [`ClosureErBalletPerformanceOfRun`](lean/Conjectures/Bsd/ClosureErBalletPerformanceOfRun.lean) | 88 | 1 | `be13c3972` |
| 296 | 经典论文开放问题 | [`MarkelDistinctNonInvolutionCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctNonInvolutionCountOddGeThree.lean) | 88 | 0 | `3b35541f4` |
| 297 | 哥德巴赫 | [`PortRestoreSmallPrimeChains`](lean/Conjectures/Goldbach/PortRestoreSmallPrimeChains.lean) | 86 | 0 | `00253619b` |
| 298 | BSD 猜想 | [`ClosureShaActivationTheory`](lean/Conjectures/Bsd/ClosureShaActivationTheory.lean) | 85 | 1 | `f5fe3f60d` |
| 299 | 哥德巴赫 | [`AtgBoundedVaughanTransfer`](lean/Conjectures/Goldbach/AtgBoundedVaughanTransfer.lean) | 85 | 1 | `3d8790e98` |
| 300 | 经典论文开放问题 | [`MarkelDistinctNonidentityCountOddGeFive`](lean/Conjectures/PaperProblems/MarkelDistinctNonidentityCountOddGeFive.lean) | 85 | 0 | `536750398` |
| 301 | 哥德巴赫 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` |
| 302 | 哥德巴赫 | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` |
| 303 | BSD 猜想 | [`ClosureMegaEndpointSlope`](lean/Conjectures/Bsd/ClosureMegaEndpointSlope.lean) | 84 | 1 | `593742a1f` |
| 304 | BSD 猜想 | [`ClosureHwGaussianStripRewardClipcov`](lean/Conjectures/Bsd/ClosureHwGaussianStripRewardClipcov.lean) | 84 | 2 | `47a1c91c7` |
| 305 | 哥德巴赫 | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` |
| 306 | 哥德巴赫 | [`Cond2RowPaths`](lean/Conjectures/Goldbach/Cond2RowPaths.lean) | 81 | 0 | `18d393985` |
| 307 | 广义拉马努金猜想 | [`AffineValuationClassification`](lean/Conjectures/GeneralizedRamanujan/AffineValuationClassification.lean) | 81 | 0 | `aef8cf9fc` |
| 308 | 经典论文开放问题 | [`MarkelDistinctOrderNeTwoCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctOrderNeTwoCountOddGeThree.lean) | 79 | 0 | `75b9fd141` |
| 309 | BSD 猜想 | [`ClosureC13Stage`](lean/Conjectures/Bsd/ClosureC13Stage.lean) | 78 | 1 | `1efb20be8` |
| 310 | 中心手稿 | [`SexticNormObstruction`](lean/Conjectures/CenterManuscripts/SexticNormObstruction.lean) | 78 | 0 | `7a3ce8769` |
| 311 | 哥德巴赫 | [`AtgGramCorrection`](lean/Conjectures/Goldbach/AtgGramCorrection.lean) | 78 | 0 | `3b3c89a50` |
| 312 | BSD 猜想 | [`WaveeP347OrientationAlign`](lean/Conjectures/Bsd/WaveeP347OrientationAlign.lean) | 78 | 4 | `03ab7ccda` |
| 313 | 中心手稿 | [`HqqContactDivisibility`](lean/Conjectures/CenterManuscripts/HqqContactDivisibility.lean) | 78 | 0 | `7ba3299af` |
| 314 | 斯坦纳系 S(4,5,21) | [`TripleResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/TripleResidualCertificate.lean) | 78 | 0 | `2352429fe` |
| 315 | 中心手稿 | [`IntegralChartPoleWitness`](lean/Conjectures/CenterManuscripts/IntegralChartPoleWitness.lean) | 77 | 0 | `a6c294c99` |
| 316 | 哥德巴赫 | [`AtgSpikeDirection`](lean/Conjectures/Goldbach/AtgSpikeDirection.lean) | 77 | 0 | `b19e629d8` |
| 317 | BSD 猜想 | [`ShaAvStarValComapTpow`](lean/Conjectures/Bsd/ShaAvStarValComapTpow.lean) | 77 | 4 | `bb49c7207` |
| 318 | 哥德巴赫 | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` |
| 319 | 中心手稿 | [`PrimeProductFactors`](lean/Conjectures/CenterManuscripts/PrimeProductFactors.lean) | 76 | 0 | `da20242e2` |
| 320 | MOLS(10) | [`EventownBound`](lean/Conjectures/MolsTen/EventownBound.lean) | 76 | 0 | `fc3030ba9` |
| 321 | BSD 猜想 | [`ClosureLabelMm1BirthDeathApi`](lean/Conjectures/Bsd/ClosureLabelMm1BirthDeathApi.lean) | 76 | 3 | `f4d630877` |
| 322 | BSD 猜想 | [`ClosureLabelEntropyRateMarkovApi`](lean/Conjectures/Bsd/ClosureLabelEntropyRateMarkovApi.lean) | 76 | 3 | `9312e7de3` |
| 323 | 哥德巴赫 | [`RoughShiftSidonOverlapBound`](lean/Conjectures/Goldbach/RoughShiftSidonOverlapBound.lean) | 76 | 0 | `fe93fb84b` |
| 324 | BSD 猜想（反驳） | [`Refute07b41162db335725683e28cb`](lean/Conjectures/Cuts/Refute07b41162db335725683e28cb.lean) | 75 | 1 | `7cffbc64a` |
| 325 | 哥德巴赫 | [`AtgRoughPrimePowers`](lean/Conjectures/Goldbach/AtgRoughPrimePowers.lean) | 75 | 0 | `5d2b8e4c7` |
| 326 | BSD 猜想 | [`ClosureHwLegalNoUniformCostDeltaRatio`](lean/Conjectures/Bsd/ClosureHwLegalNoUniformCostDeltaRatio.lean) | 74 | 4 | `16d46f3e1` |
| 327 | 哥德巴赫 | [`ExplorepEZeroHeightCosine`](lean/Conjectures/Goldbach/ExplorepEZeroHeightCosine.lean) | 72 | 0 | `0fafbad80` |
| 328 | 哥德巴赫 | [`RedMixedMissRigidity`](lean/Conjectures/Goldbach/RedMixedMissRigidity.lean) | 72 | 1 | `28aeaf929` |
| 329 | BSD 猜想 | [`ClosureErParticlePin`](lean/Conjectures/Bsd/ClosureErParticlePin.lean) | 71 | 1 | `4cb5d7d3d` |
| 330 | 哥德巴赫 | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` |
| 331 | Erdős 问题 | [`E66PeriodicMeshBoundaryIncrement`](lean/Conjectures/Erdos/E66PeriodicMeshBoundaryIncrement.lean) | 70 | 0 | `a432d96a1` |
| 332 | BSD 猜想 | [`LowerP277C07CrossingTheory`](lean/Conjectures/Bsd/LowerP277C07CrossingTheory.lean) | 69 | 3 | `6afd64a15` |
| 333 | MOLS(10) | [`LatinRectangleLastRow`](lean/Conjectures/MolsTen/LatinRectangleLastRow.lean) | 69 | 0 | `4169dec47` |
| 334 | 哥德巴赫 | [`BsdClosureRadcomSeedC08`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC08.lean) | 68 | 0 | `7b33c9c13` |
| 335 | 广义拉马努金猜想 | [`TupleGlobalConjugacy`](lean/Conjectures/GeneralizedRamanujan/TupleGlobalConjugacy.lean) | 68 | 0 | `4e21c54a2` |
| 336 | 哥德巴赫 | [`Cond2WeightedVolume`](lean/Conjectures/Goldbach/Cond2WeightedVolume.lean) | 66 | 0 | `3572e5b62` |
| 337 | BSD 猜想 | [`ClosureHwWinRearEnergyConvex`](lean/Conjectures/Bsd/ClosureHwWinRearEnergyConvex.lean) | 65 | 1 | `2f77f5d12` |
| 338 | BSD 猜想 | [`ClosureC08CoreTrTrV2`](lean/Conjectures/Bsd/ClosureC08CoreTrTrV2.lean) | 64 | 2 | `9b75f7d2b` |
| 339 | BSD 猜想 | [`ShaAvMxP281GlueMxTheory`](lean/Conjectures/Bsd/ShaAvMxP281GlueMxTheory.lean) | 64 | 4 | `71f6a21b4` |
| 340 | BSD 猜想 | [`ClosureC08CoreTrMulV2`](lean/Conjectures/Bsd/ClosureC08CoreTrMulV2.lean) | 63 | 2 | `1dd4f4e9f` |
| 341 | BSD 猜想 | [`ClosureC08CoreTrSupV2`](lean/Conjectures/Bsd/ClosureC08CoreTrSupV2.lean) | 63 | 2 | `5ae83454a` |
| 342 | 哥德巴赫 | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` |
| 343 | 哥德巴赫 | [`LiLiuMixedLocalSpectrum`](lean/Conjectures/Goldbach/LiLiuMixedLocalSpectrum.lean) | 62 | 0 | `4f79cd811` |
| 344 | BSD 猜想 | [`ShaAvStarMixtureEntry`](lean/Conjectures/Bsd/ShaAvStarMixtureEntry.lean) | 61 | 2 | `e4cadd719` |
| 345 | BSD 猜想 | [`WavebC15StageAssembly`](lean/Conjectures/Bsd/WavebC15StageAssembly.lean) | 60 | 1 | `169410115` |
| 346 | BSD 猜想 | [`WavebMixHmatOnsetInnerInv`](lean/Conjectures/Bsd/WavebMixHmatOnsetInnerInv.lean) | 60 | 1 | `8ccbf0056` |
| 347 | BSD 猜想 | [`MapIsoAddatorTotal`](lean/Conjectures/Bsd/MapIsoAddatorTotal.lean) | 59 | 1 | `10a8470ad` |
| 348 | BSD 猜想 | [`LowerP277C07RawThm`](lean/Conjectures/Bsd/LowerP277C07RawThm.lean) | 59 | 1 | `66c728738` |
| 349 | BSD 猜想 | [`ClosureHwEllSeparationSource`](lean/Conjectures/Bsd/ClosureHwEllSeparationSource.lean) | 59 | 2 | `f0856db1d` |
| 350 | PCC/AH 与零点分析 | [`Ig01TailBound`](lean/Conjectures/TriangleLogSaving/Ig01TailBound.lean) | 59 | 0 | `733f72428` |
| 351 | 哥德巴赫 | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` |
| 352 | BSD 猜想 | [`BridgeUpperErRadialDeficit`](lean/Conjectures/Bsd/BridgeUpperErRadialDeficit.lean) | 57 | 4 | `328e7bd6f` |
| 353 | BSD 猜想 | [`ShaAvStarApproxTmul`](lean/Conjectures/Bsd/ShaAvStarApproxTmul.lean) | 57 | 5 | `a2aeea886` |
| 354 | BSD 猜想 | [`ShaAvArenaEdgeSignCounts`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignCounts.lean) | 57 | 3 | `774b665dd` |
| 355 | MOLS(10) | [`MacwilliamsCharacterOrthogonality`](lean/Conjectures/MolsTen/MacwilliamsCharacterOrthogonality.lean) | 57 | 0 | `a1715254a` |
| 356 | 哥德巴赫 | [`ZpFactorGap`](lean/Conjectures/Goldbach/ZpFactorGap.lean) | 56 | 0 | `37ae35273` |
| 357 | 哥德巴赫 | [`ExplorepGReciprocalHeight`](lean/Conjectures/Goldbach/ExplorepGReciprocalHeight.lean) | 56 | 0 | `1539b2b09` |
| 358 | 哥德巴赫 | [`Cond2FiniteRankExpansion`](lean/Conjectures/Goldbach/Cond2FiniteRankExpansion.lean) | 56 | 0 | `3e1904370` |
| 359 | MOLS(10) | [`LatinPartialTransversalHalf`](lean/Conjectures/MolsTen/LatinPartialTransversalHalf.lean) | 56 | 0 | `c92846ddb` |
| 360 | BSD 猜想 | [`UpperEchoLaxOrder`](lean/Conjectures/Bsd/UpperEchoLaxOrder.lean) | 56 | 1 | `02fcc90f0` |
| 361 | 广义拉马努金猜想 | [`LocalCoefficientCriterion`](lean/Conjectures/GeneralizedRamanujan/LocalCoefficientCriterion.lean) | 56 | 0 | `2c1d2c0d9` |
| 362 | 哥德巴赫 | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` |
| 363 | BSD 猜想 | [`ShaV3ArchTheory`](lean/Conjectures/Bsd/ShaV3ArchTheory.lean) | 55 | 1 | `bee88568a` |
| 364 | BSD 猜想 | [`ClosureLabelKlLikelihoodApi`](lean/Conjectures/Bsd/ClosureLabelKlLikelihoodApi.lean) | 55 | 3 | `2a1742ed2` |
| 365 | 哥德巴赫 | [`Cond2TiedPrefixes`](lean/Conjectures/Goldbach/Cond2TiedPrefixes.lean) | 54 | 0 | `4f79ddc65` |
| 366 | MOLS(10) | [`WhistPartnerRoundCount`](lean/Conjectures/MolsTen/WhistPartnerRoundCount.lean) | 54 | 0 | `abe1a469a` |
| 367 | 哥德巴赫 | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` |
| 368 | 哥德巴赫 | [`Cond2ColumnMoment`](lean/Conjectures/Goldbach/Cond2ColumnMoment.lean) | 53 | 0 | `a64526be9` |
| 369 | 中心手稿 | [`QuarticNormObstruction`](lean/Conjectures/CenterManuscripts/QuarticNormObstruction.lean) | 53 | 0 | `62fe23247` |
| 370 | 斯坦纳系 S(4,5,21) | [`PairResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/PairResidualCertificate.lean) | 53 | 0 | `9b851fa40` |
| 371 | 哥德巴赫 | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` |
| 372 | 哥德巴赫 | [`LiLiuRampTransfer`](lean/Conjectures/Goldbach/LiLiuRampTransfer.lean) | 52 | 0 | `0954aba83` |
| 373 | BSD 猜想 | [`ShaAvStarEuclideanVarignon`](lean/Conjectures/Bsd/ShaAvStarEuclideanVarignon.lean) | 52 | 3 | `325f6ef59` |
| 374 | BSD 猜想 | [`LowerP277C07RebaseTheory`](lean/Conjectures/Bsd/LowerP277C07RebaseTheory.lean) | 51 | 3 | `5dbc968b6` |
| 375 | BSD 猜想 | [`ShaAvStarComparisonTmul`](lean/Conjectures/Bsd/ShaAvStarComparisonTmul.lean) | 51 | 3 | `a69febdf9` |
| 376 | 哥德巴赫 | [`ParityDyadicWindowCongruenceAndPrimepow`](lean/Conjectures/Goldbach/ParityDyadicWindowCongruenceAndPrimepow.lean) | 51 | 0 | `b19a70be7` |
| 377 | 哥德巴赫 | [`AtgKernelSections`](lean/Conjectures/Goldbach/AtgKernelSections.lean) | 50 | 0 | `a8721b923` |
| 378 | BSD 猜想 | [`ClosureVmarkAxesClosed`](lean/Conjectures/Bsd/ClosureVmarkAxesClosed.lean) | 50 | 1 | `3f09b291d` |
| 379 | 哥德巴赫 | [`SurplusAffinePhase`](lean/Conjectures/Goldbach/SurplusAffinePhase.lean) | 50 | 0 | `b09fe1018` |
| 380 | 哥德巴赫 | [`ExplorepGFactorExit`](lean/Conjectures/Goldbach/ExplorepGFactorExit.lean) | 49 | 0 | `c9618d41d` |
| 381 | BSD 猜想 | [`ShaAvStarComparisonZeroRight`](lean/Conjectures/Bsd/ShaAvStarComparisonZeroRight.lean) | 49 | 2 | `41d0c8115` |
| 382 | 哥德巴赫 | [`BsdClosureRadcomEnergyFclosed`](lean/Conjectures/Goldbach/BsdClosureRadcomEnergyFclosed.lean) | 48 | 0 | `b0a667087` |
| 383 | 中心手稿 | [`CubicProjectiveCandidates`](lean/Conjectures/CenterManuscripts/CubicProjectiveCandidates.lean) | 48 | 0 | `c6f12790b` |
| 384 | BSD 猜想 | [`ClosureHwJointFiveReduced`](lean/Conjectures/Bsd/ClosureHwJointFiveReduced.lean) | 48 | 4 | `d10eff331` |
| 385 | 广义拉马努金猜想 | [`SemisimpleTripleLift`](lean/Conjectures/GeneralizedRamanujan/SemisimpleTripleLift.lean) | 48 | 0 | `298dc01da` |
| 386 | 广义拉马努金猜想 | [`SpanningActionDescent`](lean/Conjectures/GeneralizedRamanujan/SpanningActionDescent.lean) | 48 | 0 | `99802c099` |
| 387 | BSD 猜想 | [`ClosureC08OrbitLeIffV2`](lean/Conjectures/Bsd/ClosureC08OrbitLeIffV2.lean) | 47 | 2 | `2c39a766c` |
| 388 | 哥德巴赫 | [`Cond2ExteriorKernel`](lean/Conjectures/Goldbach/Cond2ExteriorKernel.lean) | 47 | 0 | `12c876c83` |
| 389 | 中心手稿 | [`HighResidueMapUnique`](lean/Conjectures/CenterManuscripts/HighResidueMapUnique.lean) | 47 | 0 | `5a473a0ff` |
| 390 | BSD 猜想 | [`ClosureVmarkShorteningDetect`](lean/Conjectures/Bsd/ClosureVmarkShorteningDetect.lean) | 47 | 1 | `89993fb7c` |
| 391 | BSD 猜想 | [`LowerC15StageAtGlueV2`](lean/Conjectures/Bsd/LowerC15StageAtGlueV2.lean) | 47 | 2 | `af2ec2bdb` |
| 392 | 广义拉马努金猜想 | [`TangentConjugation`](lean/Conjectures/GeneralizedRamanujan/TangentConjugation.lean) | 47 | 0 | `bc7213116` |
| 393 | 哥德巴赫 | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` |
| 394 | BSD 猜想 | [`ClosureEctowerRenwidthStandardRenOn`](lean/Conjectures/Bsd/ClosureEctowerRenwidthStandardRenOn.lean) | 46 | 1 | `601ec6357` |
| 395 | BSD 猜想 | [`ShaAvStarApproxPerturb`](lean/Conjectures/Bsd/ShaAvStarApproxPerturb.lean) | 46 | 5 | `ef1946bf5` |
| 396 | 哥德巴赫 | [`SurplusAffineSplit`](lean/Conjectures/Goldbach/SurplusAffineSplit.lean) | 46 | 0 | `50768a4f8` |
| 397 | 中心手稿 | [`SurfaceDegreeDescent`](lean/Conjectures/CenterManuscripts/SurfaceDegreeDescent.lean) | 45 | 1 | `2304375e4` |
| 398 | MOLS(10) | [`DataProcessingKlAggregation`](lean/Conjectures/MolsTen/DataProcessingKlAggregation.lean) | 45 | 0 | `c2ef2bcac` |
| 399 | BSD 猜想 | [`PatchUpperV2DownFinishAndUpperChain`](lean/Conjectures/Bsd/PatchUpperV2DownFinishAndUpperChain.lean) | 44 | 8 | `c81a7b5b2` |
| 400 | 3n+1（考拉兹）猜想 | [`SyracuseThirtySevenClassSplit`](lean/Conjectures/Collatz/SyracuseThirtySevenClassSplit.lean) | 44 | 0 | `fc2037551` |
| 401 | BSD 猜想 | [`ClosureHwSImageSource`](lean/Conjectures/Bsd/ClosureHwSImageSource.lean) | 44 | 2 | `1bef04162` |
| 402 | 广义拉马努金猜想 | [`DifferentialVanishingFamily`](lean/Conjectures/GeneralizedRamanujan/DifferentialVanishingFamily.lean) | 44 | 0 | `23fa35d53` |
| 403 | Erdős 问题 | [`Hgt2ShiftMoment`](lean/Conjectures/Erdos/Hgt2ShiftMoment.lean) | 43 | 0 | `9805c58c9` |
| 404 | 孤独跑者 | [`NineRunnerBoundedRatioCase`](lean/Conjectures/LonelyRunner/NineRunnerBoundedRatioCase.lean) | 43 | 0 | `b29c3c93f` |
| 405 | BSD 猜想 | [`ClosureVmarkTransferPromoRightShard2InflateRetainDual`](lean/Conjectures/Bsd/ClosureVmarkTransferPromoRightShard2InflateRetainDual.lean) | 43 | 2 | `5afed6ae0` |
| 406 | BSD 猜想 | [`UpperSsPasBoardPackV2`](lean/Conjectures/Bsd/UpperSsPasBoardPackV2.lean) | 42 | 1 | `aa4b04d87` |
| 407 | 广义拉马努金猜想 | [`WhittakerTensorDescent`](lean/Conjectures/GeneralizedRamanujan/WhittakerTensorDescent.lean) | 42 | 0 | `2a6dd91c3` |
| 408 | 哥德巴赫 | [`BsdClosureRadcomSeedC02Book`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC02Book.lean) | 41 | 0 | `b02209cdf` |
| 409 | BSD 猜想 | [`ShaAvArenaEdgeSignDecomposition`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignDecomposition.lean) | 41 | 3 | `b8a9cf225` |
| 410 | BSD 猜想 | [`ShaAvArenaEdgeHadamard`](lean/Conjectures/Bsd/ShaAvArenaEdgeHadamard.lean) | 41 | 3 | `91c6c67ff` |
| 411 | 哥德巴赫 | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` |
| 412 | MOLS(10) | [`OrthogonalMateTransversalIff`](lean/Conjectures/MolsTen/OrthogonalMateTransversalIff.lean) | 40 | 0 | `010d14b95` |
| 413 | 3n+1（考拉兹）猜想 | [`EscapeEntropyRoot`](lean/Conjectures/Collatz/EscapeEntropyRoot.lean) | 40 | 0 | `eab9dacef` |
| 414 | 经典论文开放问题 | [`MarkelDistinctExistsProperNontrivialSubgroup`](lean/Conjectures/PaperProblems/MarkelDistinctExistsProperNontrivialSubgroup.lean) | 40 | 0 | `d9b7f38c7` |
| 415 | MOLS(10) | [`LatinRectangleHallCondition`](lean/Conjectures/MolsTen/LatinRectangleHallCondition.lean) | 40 | 0 | `a13e4ad5a` |
| 416 | BSD 猜想 | [`ShaAvStarEuclideanStewartSegment`](lean/Conjectures/Bsd/ShaAvStarEuclideanStewartSegment.lean) | 40 | 3 | `5702c31c0` |
| 417 | MOLS(10) | [`HilbertDoubleSumBound`](lean/Conjectures/MolsTen/HilbertDoubleSumBound.lean) | 40 | 0 | `e83f78f6d` |
| 418 | 广义拉马努金猜想 | [`TruncatedRootCoordinates`](lean/Conjectures/GeneralizedRamanujan/TruncatedRootCoordinates.lean) | 40 | 0 | `8e85994ca` |
| 419 | BSD 猜想 | [`ClosureHwFlatsPressDiag`](lean/Conjectures/Bsd/ClosureHwFlatsPressDiag.lean) | 39 | 1 | `af4bf7d29` |
| 420 | BSD 猜想 | [`UpperEchoTwinsEquiv`](lean/Conjectures/Bsd/UpperEchoTwinsEquiv.lean) | 39 | 1 | `6911e9bca` |
| 421 | 广义拉马努金猜想 | [`AffineFiberOrigin`](lean/Conjectures/GeneralizedRamanujan/AffineFiberOrigin.lean) | 39 | 0 | `fc7bcb276` |
| 422 | 哥德巴赫 | [`ParityZmodInvolutionPolarization`](lean/Conjectures/Goldbach/ParityZmodInvolutionPolarization.lean) | 38 | 0 | `b87354914` |
| 423 | 经典论文开放问题 | [`MarkelDistinctOrderGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctOrderGeSix.lean) | 38 | 0 | `31a8f9693` |
| 424 | 哥德巴赫 | [`SurplusAffineMarks`](lean/Conjectures/Goldbach/SurplusAffineMarks.lean) | 38 | 0 | `195795242` |
| 425 | 广义拉马努金猜想 | [`FaithfulBlockRetwist`](lean/Conjectures/GeneralizedRamanujan/FaithfulBlockRetwist.lean) | 38 | 1 | `30c4f4c34` |
| 426 | BSD 猜想 | [`ClosureHwSStepCoverFinite`](lean/Conjectures/Bsd/ClosureHwSStepCoverFinite.lean) | 37 | 1 | `53f4281c4` |
| 427 | MOLS(10) | [`HuffmanKraftExpectedLengthBound`](lean/Conjectures/MolsTen/HuffmanKraftExpectedLengthBound.lean) | 37 | 0 | `12a885184` |
| 428 | MOLS(10) | [`S4EvenCyclicNoTransversal`](lean/Conjectures/MolsTen/S4EvenCyclicNoTransversal.lean) | 36 | 0 | `2689b8ddf` |
| 429 | BSD 猜想 | [`MegaC10Spine`](lean/Conjectures/Bsd/MegaC10Spine.lean) | 36 | 1 | `38fc8857a` |
| 430 | BSD 猜想（反驳） | [`Refute9de72aa48bbb7e14c3cce89d`](lean/Conjectures/Cuts/Refute9de72aa48bbb7e14c3cce89d.lean) | 36 | 1 | `ffaf4181f` |
| 431 | 中心手稿 | [`ChenWeylNormalization`](lean/Conjectures/CenterManuscripts/ChenWeylNormalization.lean) | 36 | 0 | `152fcb28a` |
| 432 | 广义拉马努金猜想 | [`NeutralSimpleWitness`](lean/Conjectures/GeneralizedRamanujan/NeutralSimpleWitness.lean) | 36 | 0 | `ff4719381` |
| 433 | 哥德巴赫 | [`BsdClosureRadcomSeedC07`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC07.lean) | 35 | 0 | `a702298c0` |
| 434 | BSD 猜想 | [`ClosureP15RfIsCrossV2`](lean/Conjectures/Bsd/ClosureP15RfIsCrossV2.lean) | 35 | 1 | `dd6b70dfb` |
| 435 | 经典论文开放问题 | [`MarkelDistinctClassSizeGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassSizeGeThree.lean) | 35 | 0 | `d1537be95` |
| 436 | BSD 猜想 | [`WavefC09SkyBasicMonotone`](lean/Conjectures/Bsd/WavefC09SkyBasicMonotone.lean) | 35 | 1 | `1d90061fe` |
| 437 | BSD 猜想 | [`ShaAvArenaEdgeComplement`](lean/Conjectures/Bsd/ShaAvArenaEdgeComplement.lean) | 35 | 3 | `7c604d5bc` |
| 438 | BSD 猜想 | [`ClosureLabelBanditUcbApi`](lean/Conjectures/Bsd/ClosureLabelBanditUcbApi.lean) | 35 | 3 | `1b0bbaba9` |
| 439 | 哥德巴赫 | [`ExplorepGCycleApex`](lean/Conjectures/Goldbach/ExplorepGCycleApex.lean) | 34 | 0 | `7569cb164` |
| 440 | 中心手稿 | [`LocalFactorialPeriod`](lean/Conjectures/CenterManuscripts/LocalFactorialPeriod.lean) | 34 | 0 | `f646790bd` |
| 441 | BSD 猜想 | [`LowerP277C07StageGlue`](lean/Conjectures/Bsd/LowerP277C07StageGlue.lean) | 34 | 3 | `2d9975ec6` |
| 442 | 3n+1（考拉兹）猜想 | [`BasinAffineStep`](lean/Conjectures/Collatz/BasinAffineStep.lean) | 34 | 0 | `9388c6fb6` |
| 443 | BSD 猜想 | [`UpperPorBrakeFuel`](lean/Conjectures/Bsd/UpperPorBrakeFuel.lean) | 34 | 1 | `407274c30` |
| 444 | 哥德巴赫 | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` |
| 445 | BSD 猜想 | [`ShaAvImpossibleV1ShowTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV1ShowTheory.lean) | 33 | 1 | `b90ec3d60` |
| 446 | MOLS(10) | [`MolsUpperBound`](lean/Conjectures/MolsTen/MolsUpperBound.lean) | 33 | 0 | `eeb64a2a3` |
| 447 | 经典论文开放问题 | [`MarkelDistinctTwoDvdExponent`](lean/Conjectures/PaperProblems/MarkelDistinctTwoDvdExponent.lean) | 33 | 0 | `08c5eb57e` |
| 448 | BSD 猜想 | [`ShaV2WearTheory`](lean/Conjectures/Bsd/ShaV2WearTheory.lean) | 33 | 1 | `5f7a35a0a` |
| 449 | 朗兰兹纲领 | [`AsaiSign`](lean/Conjectures/Langlands/AsaiSign.lean) | 33 | 0 | `47371f07a` |
| 450 | BSD 猜想 | [`ClosureC04ProvidepacerSlowGrowth`](lean/Conjectures/Bsd/ClosureC04ProvidepacerSlowGrowth.lean) | 32 | 1 | `a33e00c0c` |
| 451 | 哥德巴赫 | [`RedFifthDefectSpectrum`](lean/Conjectures/Goldbach/RedFifthDefectSpectrum.lean) | 32 | 1 | `691a0f0cb` |
| 452 | MOLS(10) | [`ElboIdentity`](lean/Conjectures/MolsTen/ElboIdentity.lean) | 32 | 0 | `b5d5db1f9` |
| 453 | 哥德巴赫 | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` |
| 454 | 经典论文开放问题 | [`MarkelDistinctInvertingSquare`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingSquare.lean) | 31 | 0 | `a6c76518a` |
| 455 | 经典论文开放问题 | [`MarkelDistinctClassCountGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassCountGeThree.lean) | 31 | 0 | `924ebe387` |
| 456 | BSD 猜想 | [`WavebMixReachesEmptyDetection`](lean/Conjectures/Bsd/WavebMixReachesEmptyDetection.lean) | 31 | 1 | `403acf72b` |
| 457 | MOLS(10) | [`HalfSubsquaresIntersectionBound`](lean/Conjectures/MolsTen/HalfSubsquaresIntersectionBound.lean) | 30 | 0 | `d86647191` |
| 458 | 广义拉马努金猜想 | [`JointAvoidance`](lean/Conjectures/GeneralizedRamanujan/JointAvoidance.lean) | 30 | 0 | `4b018ae45` |
| 459 | 广义拉马努金猜想 | [`CompactDeterminantTest`](lean/Conjectures/GeneralizedRamanujan/CompactDeterminantTest.lean) | 30 | 0 | `a8f4606eb` |
| 460 | 哥德巴赫 | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` |
| 461 | BSD 猜想 | [`ClosureP15RfIsCrossTotal`](lean/Conjectures/Bsd/ClosureP15RfIsCrossTotal.lean) | 29 | 1 | `5fb233c5c` |
| 462 | BSD 猜想 | [`WaveeP347TransferStepInterval`](lean/Conjectures/Bsd/WaveeP347TransferStepInterval.lean) | 29 | 4 | `7db35bc84` |
| 463 | BSD 猜想 | [`ClosureLabelEoqNewsvendorApi`](lean/Conjectures/Bsd/ClosureLabelEoqNewsvendorApi.lean) | 29 | 3 | `451553edd` |
| 464 | 哥德巴赫 | [`BsdClosureRadcomTwoCores`](lean/Conjectures/Goldbach/BsdClosureRadcomTwoCores.lean) | 28 | 0 | `1fa7f5117` |
| 465 | 哥德巴赫 | [`BsdClosureSeedProductionPnt`](lean/Conjectures/Goldbach/BsdClosureSeedProductionPnt.lean) | 28 | 0 | `9f60dcb94` |
| 466 | MOLS(10) | [`AzumaMartingaleVarianceIdentity`](lean/Conjectures/MolsTen/AzumaMartingaleVarianceIdentity.lean) | 28 | 0 | `e5a68b438` |
| 467 | BSD 猜想 | [`ClosureLabelShamirLagrangeApi`](lean/Conjectures/Bsd/ClosureLabelShamirLagrangeApi.lean) | 28 | 3 | `8c4f5d6e6` |
| 468 | BSD 猜想 | [`ClosureHwBudgetsDivert`](lean/Conjectures/Bsd/ClosureHwBudgetsDivert.lean) | 27 | 1 | `3fe2d473c` |
| 469 | 经典论文开放问题 | [`GiugaPrescribedEightFactorValues`](lean/Conjectures/PaperProblems/GiugaPrescribedEightFactorValues.lean) | 27 | 0 | `e54aa426e` |
| 470 | MOLS(10) | [`TransversalPartitionMate`](lean/Conjectures/MolsTen/TransversalPartitionMate.lean) | 27 | 0 | `4ee8018fd` |
| 471 | BSD 猜想 | [`ShaAvArenaEdgeCatalan`](lean/Conjectures/Bsd/ShaAvArenaEdgeCatalan.lean) | 27 | 3 | `1720a13a6` |
| 472 | MOLS(10) | [`EffectiveResistanceEnergyIdentity`](lean/Conjectures/MolsTen/EffectiveResistanceEnergyIdentity.lean) | 27 | 0 | `2475e7dfa` |
| 473 | 朗兰兹纲领 | [`CentralQuotient`](lean/Conjectures/Langlands/CentralQuotient.lean) | 27 | 0 | `14871ab7d` |
| 474 | BSD 猜想 | [`ClosureLabelOrderstatSpacingApi`](lean/Conjectures/Bsd/ClosureLabelOrderstatSpacingApi.lean) | 27 | 3 | `7b9fe5553` |
| 475 | 哥德巴赫 | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` |
| 476 | 哥德巴赫 | [`BsdClosureRadcomExpMulLe`](lean/Conjectures/Goldbach/BsdClosureRadcomExpMulLe.lean) | 26 | 0 | `d38aa252e` |
| 477 | BSD 猜想 | [`BridgeLowerEcMrpC11C13ToShort`](lean/Conjectures/Bsd/BridgeLowerEcMrpC11C13ToShort.lean) | 26 | 1 | `0c7d8e60b` |
| 478 | 中心手稿 | [`ChenDyadicRestriction`](lean/Conjectures/CenterManuscripts/ChenDyadicRestriction.lean) | 26 | 0 | `cd92e2c02` |
| 479 | BSD 猜想 | [`WaveeP347TransferStepdataNormalization`](lean/Conjectures/Bsd/WaveeP347TransferStepdataNormalization.lean) | 26 | 4 | `b6d328b22` |
| 480 | BSD 猜想 | [`WaveeP347TransferStepTelescoping`](lean/Conjectures/Bsd/WaveeP347TransferStepTelescoping.lean) | 26 | 4 | `d7ab5e853` |
| 481 | BSD 猜想 | [`ClosureLabelCopulaFrechetApi`](lean/Conjectures/Bsd/ClosureLabelCopulaFrechetApi.lean) | 26 | 3 | `c2d0a5423` |
| 482 | 广义拉马努金猜想 | [`TorsorLayerCorrection`](lean/Conjectures/GeneralizedRamanujan/TorsorLayerCorrection.lean) | 26 | 0 | `f559de6fb` |
| 483 | 经典论文开放问题 | [`MarkelDistinctProductOneThirteenthFifteenthPairOdd1`](lean/Conjectures/PaperProblems/MarkelDistinctProductOneThirteenthFifteenthPairOdd1.lean) | 26 | 0 | `dbb2a214c` |
| 484 | MOLS(10) | [`ViterbiPathProductBound`](lean/Conjectures/MolsTen/ViterbiPathProductBound.lean) | 26 | 0 | `99cd5b8fe` |
| 485 | 经典论文开放问题 | [`MarkelDistinctInvertingPowers`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingPowers.lean) | 25 | 0 | `7d0483b56` |
| 486 | 广义拉马努金猜想 | [`CompletionTransport`](lean/Conjectures/GeneralizedRamanujan/CompletionTransport.lean) | 25 | 1 | `035ff2397` |
| 487 | 广义拉马努金猜想 | [`DeligneRootGeneration`](lean/Conjectures/GeneralizedRamanujan/DeligneRootGeneration.lean) | 25 | 0 | `f0b5f4465` |
| 488 | 经典论文开放问题 | [`MarkelDistinctExistsOddPrimeDvd`](lean/Conjectures/PaperProblems/MarkelDistinctExistsOddPrimeDvd.lean) | 24 | 0 | `6c0966826` |
| 489 | BSD 猜想 | [`WavefC09SkyVolBlockSwapBound`](lean/Conjectures/Bsd/WavefC09SkyVolBlockSwapBound.lean) | 24 | 1 | `4b6350bec` |
| 490 | BSD 猜想 | [`ClosureLabelAndersonAccelerationApi`](lean/Conjectures/Bsd/ClosureLabelAndersonAccelerationApi.lean) | 24 | 3 | `b79be19da` |
| 491 | MOLS(10) | [`MerkleTreeProofCountingBound`](lean/Conjectures/MolsTen/MerkleTreeProofCountingBound.lean) | 24 | 0 | `e36359479` |
| 492 | BSD 猜想 | [`ClosureLabelPaddedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelPaddedMergeSortApi.lean) | 24 | 3 | `e22671038` |
| 493 | 广义拉马努金猜想 | [`DeligneWeilRecovery`](lean/Conjectures/GeneralizedRamanujan/DeligneWeilRecovery.lean) | 23 | 0 | `ca5d631af` |
| 494 | MOLS(10) | [`NoOrthogonalPairOrderTwo`](lean/Conjectures/MolsTen/NoOrthogonalPairOrderTwo.lean) | 22 | 0 | `32c50c23f` |
| 495 | BSD 猜想 | [`WavebMixRestorationCoreReductionV2`](lean/Conjectures/Bsd/WavebMixRestorationCoreReductionV2.lean) | 22 | 1 | `f50581cb2` |
| 496 | BSD 猜想 | [`ShaAvArenaEdgeMatching`](lean/Conjectures/Bsd/ShaAvArenaEdgeMatching.lean) | 22 | 3 | `8dbd9a554` |
| 497 | BSD 猜想 | [`ShaAvArenaEdgeCovering`](lean/Conjectures/Bsd/ShaAvArenaEdgeCovering.lean) | 22 | 3 | `a7bf76e25` |
| 498 | BSD 猜想 | [`ClosureMegaMixReturnsThm`](lean/Conjectures/Bsd/ClosureMegaMixReturnsThm.lean) | 21 | 1 | `99b27e41c` |
| 499 | 朗兰兹纲领 | [`EllipticImage`](lean/Conjectures/Langlands/EllipticImage.lean) | 21 | 0 | `59050ef75` |
| 500 | MOLS(10) | [`PagerankStationaryConservationIdentity`](lean/Conjectures/MolsTen/PagerankStationaryConservationIdentity.lean) | 21 | 0 | `d1ad7adfd` |
| 501 | MOLS(10) | [`JacksonNetworkTrafficEquationIdentity`](lean/Conjectures/MolsTen/JacksonNetworkTrafficEquationIdentity.lean) | 21 | 0 | `d76ff1387` |
| 502 | MOLS(10) | [`GradientClippingNormScalingBound`](lean/Conjectures/MolsTen/GradientClippingNormScalingBound.lean) | 21 | 0 | `4e4d2aa2b` |
| 503 | 中心手稿 | [`LocalDenominatorPrecision`](lean/Conjectures/CenterManuscripts/LocalDenominatorPrecision.lean) | 20 | 0 | `d4e76e0a2` |
| 504 | 中心手稿 | [`LocalCosetWitnessBound`](lean/Conjectures/CenterManuscripts/LocalCosetWitnessBound.lean) | 20 | 0 | `5849d2800` |
| 505 | BSD 猜想（反驳） | [`Refute692898810d69e8d2783c6428`](lean/Conjectures/Cuts/Refute692898810d69e8d2783c6428.lean) | 20 | 1 | `951372864` |
| 506 | 经典论文开放问题 | [`GiugaPrescribedSmallValues`](lean/Conjectures/PaperProblems/GiugaPrescribedSmallValues.lean) | 20 | 0 | `1c63eb631` |
| 507 | BSD 猜想 | [`LowerP317BookCompactTheoryV2`](lean/Conjectures/Bsd/LowerP317BookCompactTheoryV2.lean) | 20 | 1 | `cdc6e2249` |
| 508 | 经典论文开放问题 | [`MarkelDistinctCommutatorNeBot`](lean/Conjectures/PaperProblems/MarkelDistinctCommutatorNeBot.lean) | 20 | 0 | `1a85a1aad` |
| 509 | 朗兰兹纲领 | [`OddAlternating`](lean/Conjectures/Langlands/OddAlternating.lean) | 20 | 0 | `3d8d6ac77` |
| 510 | 广义拉马努金猜想 | [`DeterminantDefect`](lean/Conjectures/GeneralizedRamanujan/DeterminantDefect.lean) | 20 | 0 | `e73546cd9` |
| 511 | 广义拉马努金猜想 | [`DegreeResidues`](lean/Conjectures/GeneralizedRamanujan/DegreeResidues.lean) | 20 | 0 | `499a0ea17` |
| 512 | BSD 猜想 | [`ClosureLabelSimpsonRuleApi`](lean/Conjectures/Bsd/ClosureLabelSimpsonRuleApi.lean) | 20 | 3 | `983168e36` |
| 513 | 哥德巴赫 | [`FocusThreeBandCostIdentity`](lean/Conjectures/Goldbach/FocusThreeBandCostIdentity.lean) | 20 | 0 | `f20b38905` |
| 514 | BSD 猜想 | [`PortWeakNumberFieldOfComponents`](lean/Conjectures/Bsd/PortWeakNumberFieldOfComponents.lean) | 20 | 0 | `a40749d17` |
| 515 | BSD 猜想 | [`ClosureMegaMixTransferApi`](lean/Conjectures/Bsd/ClosureMegaMixTransferApi.lean) | 19 | 1 | `7249e97bd` |
| 516 | BSD 猜想 | [`ClosureMegaMixComparisonThm`](lean/Conjectures/Bsd/ClosureMegaMixComparisonThm.lean) | 19 | 1 | `33a9af781` |
| 517 | BSD 猜想 | [`ClosureMegaMixConstruction`](lean/Conjectures/Bsd/ClosureMegaMixConstruction.lean) | 19 | 1 | `4eecddd2e` |
| 518 | BSD 猜想 | [`WaveeP347TransferPipelineReduction`](lean/Conjectures/Bsd/WaveeP347TransferPipelineReduction.lean) | 19 | 4 | `4e529f80e` |
| 519 | MOLS(10) | [`OddOrderGroupOrthogonalMate`](lean/Conjectures/MolsTen/OddOrderGroupOrthogonalMate.lean) | 19 | 0 | `425e073eb` |
| 520 | BSD 猜想 | [`WavefC09SkyVolCalculus`](lean/Conjectures/Bsd/WavefC09SkyVolCalculus.lean) | 19 | 1 | `5138640dd` |
| 521 | BSD 猜想 | [`LowerP277C07OperationTheoryV2`](lean/Conjectures/Bsd/LowerP277C07OperationTheoryV2.lean) | 19 | 1 | `4fbe5524b` |
| 522 | 朗兰兹纲领 | [`AsaiConjugation`](lean/Conjectures/Langlands/AsaiConjugation.lean) | 19 | 0 | `63ed1335b` |
| 523 | BSD 猜想 | [`ClosureLabelCouponCrpApi`](lean/Conjectures/Bsd/ClosureLabelCouponCrpApi.lean) | 19 | 3 | `48bb0fb6f` |
| 524 | MOLS(10) | [`WeightDecayShrinkageIdentity`](lean/Conjectures/MolsTen/WeightDecayShrinkageIdentity.lean) | 19 | 0 | `38b5a0454` |
| 525 | MOLS(10) | [`DeltaEncodingTelescopingIdentity`](lean/Conjectures/MolsTen/DeltaEncodingTelescopingIdentity.lean) | 19 | 0 | `0e61feb1a` |
| 526 | MOLS(10) | [`BatchNormalizationVarianceIdentity`](lean/Conjectures/MolsTen/BatchNormalizationVarianceIdentity.lean) | 19 | 0 | `1618a12cb` |
| 527 | MOLS(10) | [`SampleCompressionPredictorPigeonholeCertificate`](lean/Conjectures/MolsTen/SampleCompressionPredictorPigeonholeCertificate.lean) | 19 | 0 | `b8f7847c8` |
| 528 | 哥德巴赫 | [`BsdClosureRadcomSeedC03bCoh`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03bCoh.lean) | 18 | 0 | `fae2e91b1` |
| 529 | BSD 猜想 | [`ClosureHwLayoutAssemblyExists`](lean/Conjectures/Bsd/ClosureHwLayoutAssemblyExists.lean) | 18 | 3 | `71f057ec7` |
| 530 | MOLS(10) | [`BloomFilterOccupancyBound`](lean/Conjectures/MolsTen/BloomFilterOccupancyBound.lean) | 18 | 0 | `d59f90093` |
| 531 | arXiv 论文开放猜想 | [`EvenBandGcdAssembly`](lean/Conjectures/ArxivProblems/EvenBandGcdAssembly.lean) | 18 | 0 | `910f2b724` |
| 532 | 零错误容量与覆盖码 | [`ProductIndependentSetCertificate`](lean/Conjectures/ZeroErrorCodes/ProductIndependentSetCertificate.lean) | 18 | 0 | `7548f1a43` |
| 533 | 哥德巴赫 | [`BsdClosureRadcomSeedC03aCat`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03aCat.lean) | 17 | 0 | `380662fdb` |
| 534 | 哥德巴赫 | [`BsdClosureRadcomSeedEcTowerA`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerA.lean) | 17 | 0 | `6c0a2fc26` |
| 535 | BSD 猜想 | [`ClosureEctowerStandardDoubledOfZeroDiagonal`](lean/Conjectures/Bsd/ClosureEctowerStandardDoubledOfZeroDiagonal.lean) | 17 | 1 | `008b82a2f` |
| 536 | BSD 猜想 | [`ShaV3DescentAndReduceToSeed`](lean/Conjectures/Bsd/ShaV3DescentAndReduceToSeed.lean) | 17 | 1 | `f89e5b992` |
| 537 | MOLS(10) | [`AbelianOrthomorphismMate`](lean/Conjectures/MolsTen/AbelianOrthomorphismMate.lean) | 17 | 0 | `03e08cbd5` |
| 538 | BSD 猜想 | [`LowerFinalHorizRealizeContract`](lean/Conjectures/Bsd/LowerFinalHorizRealizeContract.lean) | 17 | 1 | `6c5542608` |
| 539 | 朗兰兹纲领 | [`ConeTail`](lean/Conjectures/Langlands/ConeTail.lean) | 17 | 0 | `5b1f11c01` |
| 540 | MOLS(10) | [`RingAllReduceCommunicationCountingIdentity`](lean/Conjectures/MolsTen/RingAllReduceCommunicationCountingIdentity.lean) | 17 | 0 | `3944d02e8` |
| 541 | BSD 猜想 | [`ClosureLabelFibonacciMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelFibonacciMergeSortApi.lean) | 17 | 3 | `3ba00b992` |
| 542 | 哥德巴赫 | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` |
| 543 | 朗兰兹纲领 | [`DiscriminantCharacter`](lean/Conjectures/Langlands/DiscriminantCharacter.lean) | 16 | 0 | `da6a4c354` |
| 544 | BSD 猜想 | [`ClosureLabelCrtGarnerApi`](lean/Conjectures/Bsd/ClosureLabelCrtGarnerApi.lean) | 16 | 3 | `4c58bff65` |
| 545 | MOLS(10) | [`LookaheadSlowWeightIdentity`](lean/Conjectures/MolsTen/LookaheadSlowWeightIdentity.lean) | 16 | 0 | `edca9d7e7` |
| 546 | BSD 猜想 | [`ClosureLabelBronzedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBronzedMergeSortApi.lean) | 16 | 3 | `4eae77fe9` |
| 547 | BSD 猜想 | [`ClosureLabelShavedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelShavedMergeSortApi.lean) | 16 | 3 | `4f014656f` |
| 548 | BSD 猜想 | [`WavecChartColumnsWeave`](lean/Conjectures/Bsd/WavecChartColumnsWeave.lean) | 15 | 1 | `0f56b058c` |
| 549 | BSD 猜想（反驳） | [`Refute1cbb3d9ab52e56b8eb16aa9d`](lean/Conjectures/Cuts/Refute1cbb3d9ab52e56b8eb16aa9d.lean) | 15 | 1 | `0788aba2a` |
| 550 | 3n+1（考拉兹）猜想 | [`SyracuseValuationResidues`](lean/Conjectures/Collatz/SyracuseValuationResidues.lean) | 15 | 0 | `3fd8550d5` |
| 551 | BSD 猜想 | [`LowerFinalShortCurveAdapter`](lean/Conjectures/Bsd/LowerFinalShortCurveAdapter.lean) | 15 | 1 | `d6d7c9df9` |
| 552 | 广义拉马努金猜想 | [`LatticeDifference`](lean/Conjectures/GeneralizedRamanujan/LatticeDifference.lean) | 15 | 0 | `b6a1db1a8` |
| 553 | 朗兰兹纲领 | [`OuterProjection`](lean/Conjectures/Langlands/OuterProjection.lean) | 15 | 0 | `2fd6d9c84` |
| 554 | BSD 猜想 | [`ClosureLabelSqrtDecompositionApi`](lean/Conjectures/Bsd/ClosureLabelSqrtDecompositionApi.lean) | 15 | 3 | `358c84033` |
| 555 | BSD 猜想 | [`ClosureLabelOscillatingMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelOscillatingMergeSortApi.lean) | 15 | 3 | `887c0726f` |
| 556 | MOLS(10) | [`ExponentialMovingAverageIdentity`](lean/Conjectures/MolsTen/ExponentialMovingAverageIdentity.lean) | 15 | 0 | `394177245` |
| 557 | MOLS(10) | [`FiniteElementStiffnessAssemblyIdentity`](lean/Conjectures/MolsTen/FiniteElementStiffnessAssemblyIdentity.lean) | 15 | 0 | `a903acab1` |
| 558 | 哥德巴赫 | [`BsdClosureRadcomSeedEcTowerB`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerB.lean) | 14 | 0 | `eb390be5e` |
| 559 | MOLS(10) | [`OddOrderGroupCompleteMappingExplicit`](lean/Conjectures/MolsTen/OddOrderGroupCompleteMappingExplicit.lean) | 14 | 0 | `b871126dd` |
| 560 | 朗兰兹纲领 | [`AsaiSquare`](lean/Conjectures/Langlands/AsaiSquare.lean) | 14 | 0 | `45e3f20e0` |
| 561 | MOLS(10) | [`DiscreteHarmonicMaximumPrinciple`](lean/Conjectures/MolsTen/DiscreteHarmonicMaximumPrinciple.lean) | 14 | 0 | `2e6be67a3` |
| 562 | MOLS(10) | [`AstarHeuristicConsistencyBound`](lean/Conjectures/MolsTen/AstarHeuristicConsistencyBound.lean) | 14 | 0 | `e7537645b` |
| 563 | MOLS(10) | [`VolumeRenderingWeightIdentity`](lean/Conjectures/MolsTen/VolumeRenderingWeightIdentity.lean) | 14 | 0 | `b66c373ac` |
| 564 | BSD 猜想 | [`ClosureLabelBrushedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBrushedMergeSortApi.lean) | 14 | 3 | `2808e9874` |
| 565 | BSD 猜想 | [`ShaAvArenaEdgeFreivalds`](lean/Conjectures/Bsd/ShaAvArenaEdgeFreivalds.lean) | 14 | 3 | `b0736feb5` |
| 566 | 高斯整数 Beal 方程 | [`QuarticElevenNormBound`](lean/Conjectures/GaussianBeal/QuarticElevenNormBound.lean) | 14 | 0 | `9c99c9ba3` |
| 567 | 中心手稿 | [`UnitEnlargeSupport`](lean/Conjectures/CenterManuscripts/UnitEnlargeSupport.lean) | 13 | 0 | `3f97cddf3` |
| 568 | 哥德巴赫 | [`LiouvilleDoubleSquareFactorInvariant`](lean/Conjectures/Goldbach/LiouvilleDoubleSquareFactorInvariant.lean) | 13 | 0 | `cbab10eb5` |
| 569 | MOLS(10) | [`NormalizedSecondRowDerangement`](lean/Conjectures/MolsTen/NormalizedSecondRowDerangement.lean) | 13 | 0 | `7a4a4c921` |
| 570 | MOLS(10) | [`OddOrderCompleteMapping`](lean/Conjectures/MolsTen/OddOrderCompleteMapping.lean) | 13 | 0 | `0d9d84b42` |
| 571 | MOLS(10) | [`LatinSymbolExistsUnique`](lean/Conjectures/MolsTen/LatinSymbolExistsUnique.lean) | 13 | 0 | `be765fd66` |
| 572 | MOLS(10) | [`PriceEquation`](lean/Conjectures/MolsTen/PriceEquation.lean) | 13 | 0 | `7d7b265e8` |
| 573 | 广义拉马努金猜想 | [`ExtremeWeight`](lean/Conjectures/GeneralizedRamanujan/ExtremeWeight.lean) | 13 | 0 | `1389f3e01` |
| 574 | 广义拉马努金猜想 | [`DegreeTwist`](lean/Conjectures/GeneralizedRamanujan/DegreeTwist.lean) | 13 | 0 | `b0b476bea` |
| 575 | MOLS(10) | [`ProximalPolicyClippingCertificate`](lean/Conjectures/MolsTen/ProximalPolicyClippingCertificate.lean) | 13 | 0 | `d5c33fd80` |
| 576 | MOLS(10) | [`MixtureOfExpertsRoutingCountingBound`](lean/Conjectures/MolsTen/MixtureOfExpertsRoutingCountingBound.lean) | 13 | 0 | `e092b6a68` |
| 577 | MOLS(10) | [`LdpcParityCheckDoubleCountingBound`](lean/Conjectures/MolsTen/LdpcParityCheckDoubleCountingBound.lean) | 13 | 0 | `c62dedfde` |
| 578 | MOLS(10) | [`OrthogonalLatinSquarePairBijectionCertificate`](lean/Conjectures/MolsTen/OrthogonalLatinSquarePairBijectionCertificate.lean) | 13 | 0 | `ef0cd64de` |
| 579 | MOLS(10) | [`SymbolPermutationOrthogonalityCertificate`](lean/Conjectures/MolsTen/SymbolPermutationOrthogonalityCertificate.lean) | 13 | 0 | `efc4898ea` |
| 580 | 哥德巴赫 | [`BsdClosureRadcomDerivRightShift`](lean/Conjectures/Goldbach/BsdClosureRadcomDerivRightShift.lean) | 12 | 0 | `32afe6cbf` |
| 581 | 哥德巴赫 | [`BsdClosureEcSlopeOfNe`](lean/Conjectures/Goldbach/BsdClosureEcSlopeOfNe.lean) | 12 | 0 | `bffe10dbf` |
| 582 | MOLS(10) | [`GradientDescentLemma`](lean/Conjectures/MolsTen/GradientDescentLemma.lean) | 12 | 0 | `0a216ca8a` |
| 583 | 广义拉马努金猜想 | [`OpenOrbit`](lean/Conjectures/GeneralizedRamanujan/OpenOrbit.lean) | 12 | 0 | `597fa2a52` |
| 584 | 朗兰兹纲领 | [`TensorSpectrum`](lean/Conjectures/Langlands/TensorSpectrum.lean) | 12 | 0 | `22d571bd0` |
| 585 | 朗兰兹纲领 | [`CocycleLaw`](lean/Conjectures/Langlands/CocycleLaw.lean) | 12 | 0 | `055b4755e` |
| 586 | 朗兰兹纲领（反驳） | [`Refute1ae7de938d8943b77b773b2a`](lean/Conjectures/Cuts/Refute1ae7de938d8943b77b773b2a.lean) | 12 | 0 | `3fbc877f2` |
| 587 | MOLS(10) | [`SpectralNormalizationScalingBound`](lean/Conjectures/MolsTen/SpectralNormalizationScalingBound.lean) | 12 | 0 | `f5537f85f` |
| 588 | MOLS(10) | [`LsmCompactionGeometricBound`](lean/Conjectures/MolsTen/LsmCompactionGeometricBound.lean) | 12 | 0 | `9e107d51f` |
| 589 | MOLS(10) | [`AdaptiveComputationHaltingBound`](lean/Conjectures/MolsTen/AdaptiveComputationHaltingBound.lean) | 12 | 0 | `459753a19` |
| 590 | 哥德巴赫 | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` |
| 591 | 哥德巴赫 | [`LiouvilleCubeEqualsSelf`](lean/Conjectures/Goldbach/LiouvilleCubeEqualsSelf.lean) | 11 | 0 | `34865f1a6` |
| 592 | BSD 猜想 | [`ShaAvStarEuclideanCircumcenterpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanCircumcenterpoint.lean) | 11 | 3 | `ece6175c0` |
| 593 | 哥德巴赫 | [`LiouvilleSquareCofactorInvariant`](lean/Conjectures/Goldbach/LiouvilleSquareCofactorInvariant.lean) | 10 | 0 | `08e201aed` |
| 594 | BSD 猜想 | [`ShaAvStarEuclideanBrianchon`](lean/Conjectures/Bsd/ShaAvStarEuclideanBrianchon.lean) | 10 | 3 | `7eab994f7` |
| 595 | MOLS(10) | [`LittleLawOccupancyCounting`](lean/Conjectures/MolsTen/LittleLawOccupancyCounting.lean) | 10 | 0 | `babc5e670` |
| 596 | BSD 猜想 | [`ShaAvStarEuclideanPoncelet`](lean/Conjectures/Bsd/ShaAvStarEuclideanPoncelet.lean) | 10 | 3 | `0911adbc7` |
| 597 | 哥德巴赫 | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` |
| 598 | 哥德巴赫 | [`LiouvilleFourthPowerUnitSign`](lean/Conjectures/Goldbach/LiouvilleFourthPowerUnitSign.lean) | 9 | 0 | `4b3e3236a` |
| 599 | 哥德巴赫 | [`LiouvilleSquaredSquareSign`](lean/Conjectures/Goldbach/LiouvilleSquaredSquareSign.lean) | 9 | 0 | `f6e7d9a04` |
| 600 | BSD 猜想 | [`UpperAsmCoreAirportV1`](lean/Conjectures/Bsd/UpperAsmCoreAirportV1.lean) | 9 | 1 | `bd7ef222b` |
| 601 | MOLS(10) | [`ChebyshevSumInequality`](lean/Conjectures/MolsTen/ChebyshevSumInequality.lean) | 9 | 0 | `509f57e18` |
| 602 | 广义拉马努金猜想 | [`CompactReflection`](lean/Conjectures/GeneralizedRamanujan/CompactReflection.lean) | 9 | 0 | `a8b96b35d` |
| 603 | MOLS(10) | [`ShamirSecretSharingThresholdCountingBound`](lean/Conjectures/MolsTen/ShamirSecretSharingThresholdCountingBound.lean) | 9 | 0 | `776ccf6ee` |
| 604 | BSD 猜想 | [`ShaAvStarEuclideanSine`](lean/Conjectures/Bsd/ShaAvStarEuclideanSine.lean) | 9 | 3 | `b24749e16` |
| 605 | BSD 猜想 | [`ShaAvStarEuclideanInradius`](lean/Conjectures/Bsd/ShaAvStarEuclideanInradius.lean) | 9 | 3 | `d58c793df` |
| 606 | MOLS(10) | [`TransposeOrthogonalityCertificate`](lean/Conjectures/MolsTen/TransposeOrthogonalityCertificate.lean) | 9 | 0 | `12f3972c8` |
| 607 | 哥德巴赫 | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` |
| 608 | 哥德巴赫 | [`BsdClosureRadcomAleLe`](lean/Conjectures/Goldbach/BsdClosureRadcomAleLe.lean) | 8 | 0 | `5356311a3` |
| 609 | BSD 猜想 | [`ClosureP15RfBound`](lean/Conjectures/Bsd/ClosureP15RfBound.lean) | 8 | 1 | `9c8e31ca8` |
| 610 | BSD 猜想 | [`LowerP277C08SplitSpineGlue`](lean/Conjectures/Bsd/LowerP277C08SplitSpineGlue.lean) | 8 | 3 | `e57c99f3e` |
| 611 | 经典论文开放问题 | [`MarkelClassSizeBounds`](lean/Conjectures/PaperProblems/MarkelClassSizeBounds.lean) | 8 | 0 | `47433b123` |
| 612 | BSD 猜想 | [`UpperEchoFlashResonance`](lean/Conjectures/Bsd/UpperEchoFlashResonance.lean) | 8 | 1 | `33550e3ad` |
| 613 | BSD 猜想 | [`UpperAsmCoreFairwayV1`](lean/Conjectures/Bsd/UpperAsmCoreFairwayV1.lean) | 8 | 1 | `1ff852c12` |
| 614 | 广义拉马努金猜想 | [`GenericSlice`](lean/Conjectures/GeneralizedRamanujan/GenericSlice.lean) | 8 | 0 | `55604b871` |
| 615 | MOLS(10) | [`DouglasRachfordResidualIdentity`](lean/Conjectures/MolsTen/DouglasRachfordResidualIdentity.lean) | 8 | 0 | `fb65814e2` |
| 616 | MOLS(10) | [`DiffusionNoiseScheduleProductBound`](lean/Conjectures/MolsTen/DiffusionNoiseScheduleProductBound.lean) | 8 | 0 | `9cf45724b` |
| 617 | BSD 猜想 | [`ShaAvStarEuclideanPedalpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanPedalpoint.lean) | 8 | 3 | `66bb6e311` |
| 618 | 中心手稿 | [`HilbertRationalRankFromCertified`](lean/Conjectures/CenterManuscripts/HilbertRationalRankFromCertified.lean) | 8 | 0 | `a34a179a8` |
| 619 | 矩阵乘法的乘法次数 | [`RestrictionBilinearCertificate`](lean/Conjectures/MatmulRank/RestrictionBilinearCertificate.lean) | 8 | 0 | `3de5d922f` |
| 620 | 经典论文开放问题 | [`MarkelQuotientClassCountLe`](lean/Conjectures/PaperProblems/MarkelQuotientClassCountLe.lean) | 8 | 0 | `3fbe2431f` |
| 621 | MOLS(10) | [`DecisionTreeSortingLowerBound`](lean/Conjectures/MolsTen/DecisionTreeSortingLowerBound.lean) | 7 | 0 | `fedb6a060` |
| 622 | 哥德巴赫 | [`BsdClosureRadcomAleOfEps`](lean/Conjectures/Goldbach/BsdClosureRadcomAleOfEps.lean) | 6 | 0 | `c03b3016e` |
| 623 | BSD 猜想 | [`ClosureCohRhoRf`](lean/Conjectures/Bsd/ClosureCohRhoRf.lean) | 6 | 1 | `edf7868ee` |
| 624 | BSD 猜想 | [`ClosureCohIsrf`](lean/Conjectures/Bsd/ClosureCohIsrf.lean) | 6 | 1 | `6a584102f` |
| 625 | BSD 猜想 | [`ClosureP15RestrictionTheory`](lean/Conjectures/Bsd/ClosureP15RestrictionTheory.lean) | 6 | 1 | `a69f1174a` |
| 626 | BSD 猜想 | [`ClosureP15RfDefect`](lean/Conjectures/Bsd/ClosureP15RfDefect.lean) | 6 | 1 | `a0c56977f` |
| 627 | BSD 猜想 | [`ClosureP15RfMult`](lean/Conjectures/Bsd/ClosureP15RfMult.lean) | 6 | 1 | `0082dc34b` |
| 628 | BSD 猜想 | [`ClosureP15RfRho`](lean/Conjectures/Bsd/ClosureP15RfRho.lean) | 6 | 1 | `18bf2badc` |
| 629 | 哥德巴赫 | [`SquaresModEightValues`](lean/Conjectures/Goldbach/SquaresModEightValues.lean) | 6 | 0 | `7529db734` |
| 630 | 经典论文开放问题 | [`MarkelClassEquation`](lean/Conjectures/PaperProblems/MarkelClassEquation.lean) | 6 | 0 | `61093e77d` |
| 631 | MOLS(10) | [`LawvereFixedPointTheorem`](lean/Conjectures/MolsTen/LawvereFixedPointTheorem.lean) | 6 | 0 | `50dbb31b3` |
| 632 | 素性证书 | [`NonresidueCert139104940714063`](lean/Conjectures/PrimeCertificates/NonresidueCert139104940714063.lean) | 6 | 0 | `c2a4ef1c6` |
| 633 | MOLS(10) | [`VerletReversibilityIdentity`](lean/Conjectures/MolsTen/VerletReversibilityIdentity.lean) | 6 | 0 | `76620d0e0` |
| 634 | 素性证书 | [`Terndet98289070630026311522646756463905514442`](lean/Conjectures/PrimeCertificates/Terndet98289070630026311522646756463905514442.lean) | 6 | 0 | `d0bad39eb` |
| 635 | MOLS(10) | [`GradientClippingNormBound`](lean/Conjectures/MolsTen/GradientClippingNormBound.lean) | 6 | 0 | `5da8d208b` |
| 636 | 经典论文开放问题 | [`MarkelClassSizeCentralizerIndex`](lean/Conjectures/PaperProblems/MarkelClassSizeCentralizerIndex.lean) | 5 | 0 | `24f6010f3` |
| 637 | 素性证书 | [`Pellcert3145957432880439877573562749820930923`](lean/Conjectures/PrimeCertificates/Pellcert3145957432880439877573562749820930923.lean) | 4 | 0 | `0db60c968` |
| 638 | 素性证书 | [`Pellcert1960496018625847459087726827123457296`](lean/Conjectures/PrimeCertificates/Pellcert1960496018625847459087726827123457296.lean) | 4 | 0 | `a662c94bd` |

### B. 独立完证并严格核验 — 按代码规模前 25 篇（共 120 篇，11,707 行）

全部 120 篇均在 Lean 4.36.0 下以 `-DwarningAsError=true` 与标准公理审计 100% 通过。完整 120 篇列表见 [`manifest.json`](manifest.json)。

| # | Lean 模块 | 行数 | 社区依赖 |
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

## 复现验证

所有文件均面向 **Lean 4.36.0** 与上游协同形式化仓库（`https://www.goldbach.tech/`）锁定的 Mathlib 版本。

请在上游仓库的 `lean/` 目录中执行下列命令。部分合入文件含有 Lean 风格或弃用警告。复现独立完证的严格检查时，另加 `-DwarningAsError=true`。

- **独立 Mathlib 模块（`社区依赖 = 0`，共 530 篇）**：
  ```bash
  lake env lean path/to/AI4Math/lean/Conjectures/<Desk>/<Module>.lean
  ```
- **依赖社区前置模块（`社区依赖 > 0`，共 228 篇）**：
  将文件复制至上游仓库对应 commit（见 [`manifest.json`](manifest.json)）或更新版本的 `lean/Conjectures/<Desk>/` 目录后运行：
  ```bash
  lake env lean Conjectures/<Desk>/<Module>.lean
  ```

---

## 开源协议、作者与引用

- **作者**：Yihao Yang（`albert-yyh@163.com`，GitHub：[`qubyyang`](https://github.com/qubyyang)）
- **协议**：Apache-2.0（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）
- **引用**：见 [`CITATION.cff`](CITATION.cff) 与 [`paper/main.pdf`](paper/main.pdf)
