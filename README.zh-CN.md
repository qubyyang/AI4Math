# AI4Math — 基于 Lean 4 的解析数论与组合数学形式化引理库

<p align="center">
  <a href="README.md">English</a> | <b>简体中文</b>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/已验证证明-1212%20条%20(194,727%20行)-brightgreen.svg" />
  <img alt="Upstream" src="https://img.shields.io/badge/上游合入-1092%20条-informational.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/公理审计-仅标准公理%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** 收录了 **1212 条在 Lean 4.36.0 下严格机器验证通过的定理与引理**（总计 **194,727 行**，零 `sorry`，公理审计严格限定为 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`），覆盖**解析与代数数论、极值组合、图论、拉丁方、通信复杂度与丢番图逼近**等研究专题，由 **Yihao Yang**（`qubyyang`）基于人工引导的多智能体形式化证明流水线（**Antigravity 调度枢纽** + **Codex CLI 工人池**）协同构建。

- **1092 条已并入上游主干** `origin/main`（GitHub 作者 `qubyyang`，合计 `183,020` 行，全程 **0 违例**，覆盖 **32 个研究盘面**）：
  - **哥德巴赫计划（`Conjectures.Goldbach.*`）**：**272** 篇（`47,890` 行）
  - **Erdős 专题（`Conjectures.Erdos.*`）**：**44** 篇（`21,216` 行）
  - **10 阶正交拉丁方 MOLS(10)（`Conjectures.MolsTen.*`）**：**104** 篇（`13,884` 行）
  - **孤独跑者猜想（`Conjectures.LonelyRunner.*`）**：**8** 篇（`18,616` 行）
  - **Vizing 猜想（`Conjectures.Vizing.*`）**：**7** 篇（`6,417` 行）
  - **Tutte 5-流猜想（`Conjectures.FiveFlow.*`）**：**7** 篇（`6,561` 行）
  - **对数秩猜想 Log-Rank（`Conjectures.LogRank.*`）**：**2** 篇（`1,473` 行）
  - **BSD 猜想（`Conjectures.Bsd.*`）**：**221** 篇（`26,626` 行）
  - **孪生素数（`Conjectures.TwinPrimes.*`）**：**1** 篇（`392` 行）
  - **中心手稿（`Conjectures.CenterManuscripts.*`）**：**38** 篇（`2,917` 行）
  - **经典论文开放问题（`Conjectures.PaperProblems.*`）**：**20** 篇（`724` 行）
  - **K₆₄ 的完美 1-因子分解（`Conjectures.PerfectFactorsSixtyFour.*`）**：**1** 篇（`129` 行）
  - **3n+1（考拉兹）猜想（`Conjectures.Collatz.*`）**：**25** 篇（`6,249` 行）
  - **勒让德猜想（`Conjectures.Legendre.*`）**：**1** 篇（`355` 行）
  - **素性证书（`Conjectures.PrimeCertificates.*`）**：**4** 篇（`20` 行）
  - **arXiv 论文开放猜想（`Conjectures.ArxivProblems.*`）**：**5** 篇（`159` 行）
  - **高斯整数 Beal 方程（`Conjectures.GaussianBeal.*`）**：**1** 篇（`14` 行）
  - **广义拉马努金猜想（`Conjectures.GeneralizedRamanujan.*`）**：**40** 篇（`1,847` 行）
  - **朗兰兹纲领（`Conjectures.Langlands.*`）**：**12** 篇（`218` 行）
  - **矩阵乘法的乘法次数（`Conjectures.MatmulRank.*`）**：**1** 篇（`8` 行）
  - **样本压缩猜想（`Conjectures.SampleCompression.*`）**：**6** 篇（`542` 行）
  - **斯坦纳系 S(4,5,21)（`Conjectures.SteinerFourFiveTwentyOne.*`）**：**31** 篇（`1,606` 行）
  - **PCC/AH 与零点分析（`Conjectures.TriangleLogSaving.*`）**：**2** 篇（`539` 行）
  - **零错误容量与覆盖码（`Conjectures.ZeroErrorCodes.*`）**：**1** 篇（`18` 行）
  - **哥德巴赫的另一猜想（`Conjectures.GoldbachOther.*`）**：**1** 篇（`11` 行）
  - **Kourovka 群论问题集（`Conjectures.Kourovka.*`）**：**4** 篇（`78` 行）
  - **EDGE-Public 项目群（`Conjectures.EdgePublic.*`）**：**24** 篇（`5,653` 行）
  - **函数域整体朗兰兹互反律与函子性（`Conjectures.LanglandsBridges.*`）**：**170** 篇（`15,756` 行）
  - **刘济豪 liuxiv 论文形式化（`Conjectures.Liuxiv.*`）**：**4** 篇（`485` 行）
  - **Caccetta–Häggkvist 猜想（`Conjectures.CaccettaHaggkvist.*`）**：**2** 篇（`145` 行）
  - **正方形有理距离点问题（`Conjectures.RationalDistanceSquare.*`）**：**29** 篇（`1,987` 行）
  - **Elliott–Halberstam 矩方法前沿（`Conjectures.EhMomentFrontier.*`）**：**4** 篇（`485` 行）
- **120 条独立完证并通过严格核验**（Lean 4.36.0 `-DwarningAsError=true` 零报错零警告、标准公理审计通过、全程 **0 违例**，合计 `11,707` 行）。
- **972 条独立 Mathlib 模块**（`社区依赖 = 0`）+ **240 条引用社区前置模块**。

---

## 覆盖的研究盘面与数学专题

1. **哥德巴赫计划 — 解析数论、筛法与代数数论（上游合入 272 篇 + 独立完证 120 篇）**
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
3. **10 阶正交拉丁方 — MOLS(10)（上游合入 104 篇，13,884 行）**
   - **S4 / S3 / UU 轨道归约与分支排除**：4 阶拉丁方二分、偶循环群无截线、阵列同位不变性、BC 重标桥接、循环/Klein 轨道归约（`UuCyclicOrbitReduction`、`UuKleinOrbitReduction`、`UuBranchEliminator`）、$S_3$ 极值轨道归约、21 态分类、$\mathbb{Z}_3$ 截线约束、远迹与 Gale–Ryser 排除及显式远图/匹配律。
4. **孤独跑者猜想（Lonely Runner，上游合入 8 篇，18,616 行）**
   - 大素数公共平移测度（`LargePrimeCommonShiftMeasure`，6 模块共 7,967 行）、同斜率放大弧测度（`SameSlopeEnlargedArcMeasure`，3,249 行）、双支撑关系连通分支（2,296 行）、精确重叠例外与等号证书（1,572 行）、本原速度强间隙计数与终端 CRT 速度恢复。
5. **Vizing 猜想 — 笛卡尔积支配数（上游合入 7 篇，6,417 行）**
   - 共享边块上的同时留标（`SimultaneousLabelsOnSharedEdgeBlocks`，2,119 行）、逐点受限界与修剪（1,338 行）、严格积支配界（941 行）、53 点车图残差全搭档界（`RookResidualFiftyThreeAllPartners`，566 行）、截断关联电荷不等式与八行静态界。
6. **Tutte 5-流猜想（Five-Flow，上游合入 7 篇，6,561 行）**
   - 三次图劈裂归约（`CubicSplittingReduction`）、3-割与 4-割归约（`ThreeAndFourCutReduction`）、Jaeger 奇度 2 排除、奇度 4 坏 6-割、循环 7-割条件排除器（`CyclicSevenConditionalEliminator`）与奇度 6 前沿端点（`OddnessSixFrontierEndpoint`）。
7. **对数秩猜想 — 通信复杂度（Log-Rank，上游合入 2 篇，1,473 行）**
   - 协议归约（`SzProtocol`）与 $\mu$-模拟（`MuSimulate`）。
8. **BSD 猜想 — 闭包基础设施（上游合入 221 篇，26,626 行）**
   - 限制族闭包导出：`ClosureCohIsrf`、`ClosureCohRhoRf`、`ClosureP15RestrictionTheory`，以及 `ClosureC08CoreTrMulV2` / `ClosureC08CoreTrSupV2` / `ClosureC08CoreTrTrV2` / `ClosureC08OrbitLeIffV2` 搬运引理。
   - `ClosureP15Rf*` 系列处理限制族的乘法、缺陷、界与周期传递，另有 C13、C15 阶段及椭圆曲线塔引理。
9. **孪生素数 — 多项式商环单位计数与 Haar 指数（上游合入 1 篇，392 行）**
   - `Fqgl2Gamma0HaarIndex`：多项式商环的 CRT 分解与局部因子计数，给出 $\Gamma_0$ Haar 指数。
10. **中心手稿（上游合入 38 篇，2,917 行）**
   - 数域单位的支撑扩大、三次曲线射影候选点的条件构造、剩余映射唯一性，以及局部分母精度、陪集见证与阶乘周期。
11. **经典论文开放问题（上游合入 20 篇，724 行）**
   - 为 19 个指定值构造满足 Giuga 型恒等式的集合，并证明有限群的类方程、共轭类大小界及其与中心化子指数的关系。
12. **K₆₄ 的完美 1-因子分解（上游合入 1 篇，129 行）**
   - 在 K₂₈ 的特例中，构造 27 个完美匹配来划分全部边，并验证任意两个不同匹配的并图连通。
13. **3n+1（考拉兹）猜想（上游合入 25 篇，6,249 行）**
   - 对奇数 n，3n + 1 能被 4 整除当且仅当 n 除以 4 余 1。当 n 除以 4 余 3 时，(3n + 1)/2 是奇数。
14. **勒让德猜想（上游合入 1 篇，355 行）**
   - 证明对所有整数 X ≥ 128，在相邻平方区间 (X², (X+1)²) 上对满足 d³ ≤ X 的除数 d 求和的 Möbius 斜坡权和至少为 X（`LiLiuRampFloor`）。
15. **素性证书（上游合入 4 篇，20 行）**
   - 通过 Jacobi 符号计算验证二次非剩余证书 `¬ IsSquare (73323531121654 : ZMod 139104940714063)`（`NonresidueCert139104940714063`）。
16. **arXiv 论文开放猜想（上游合入 5 篇，159 行）**
   - 给出刻画有限族最大公约数等于正整数 m 的素数幂整除判据（`EvenBandGcdAssembly`）。
17. **高斯整数 Beal 方程（上游合入 1 篇，14 行）**
   - 当 T¹¹ < 2¹⁹⁴ 且 u² + v² ≤ T 时，证明 T ≤ 203739 及高斯整数坐标 |u|, |v| ≤ 451（`QuarticElevenNormBound`）。
18. **广义拉马努金猜想（上游合入 40 篇，1,847 行）**
   - 面向函数域上准分裂群的基础引理，涵盖等变切片、内积极值权、Whittaker 张量下降、Deligne–Weil 参数恢复、torsor 层修正与切空间共轭（`GenericSlice`、`DeligneWeilRecovery`、`TangentConjugation` 等）。
19. **朗兰兹纲领（上游合入 12 篇，218 行）**
   - 群同态、Asai 表示、上循环与几何级数尾部引理（`OuterProjection`、`DiscriminantCharacter`、`AsaiSquare`、`ConeTail` 等），以及在 `Conjectures.Cuts` 中保存的 `L-langlands-cone-margin` 反例反驳。
20. **矩阵乘法的乘法次数（上游合入 1 篇，8 行）**
   - 证明任意交换环上的双线性矩阵乘法张量证书在单射指标限制下保持不变（`RestrictionBilinearCertificate`）。
21. **样本压缩猜想（上游合入 6 篇，542 行）**
   - 由逐 z 得分下界构造有限随机压缩律菜单，在指数 a > r 处获得严格大于 1 的常数增益（`FiniteCoverMenu`）。
22. **斯坦纳系 S(4,5,21)（上游合入 31 篇，1,606 行）**
   - 验证部分 S(4,5,21) 装填在二元与三元诱导残差族下的基数保持及相交界（`PairResidualCertificate`、`TripleResidualCertificate`）。
23. **PCC/AH 与零点分析（上游合入 2 篇，539 行）**
   - 在幂次节省计数律下证明 Mellin 尾部可积性与衰减界（`Ig01TailBound`），并刻画模 8 乘奇素数乘积上反射二次特征的奇偶线性关系（`Tb03`）。
24. **零错误容量与覆盖码（上游合入 1 篇，18 行）**
   - 证明独立集的笛卡尔积在强图积中仍构成独立集且基数为二者之积（`ProductIndependentSetCertificate`）。
25. **哥德巴赫的另一猜想（上游合入 1 篇，11 行）**
   - 证明若除 5777 与 5993 外无其他反例，则存在显式阈值 B = 5993 使所有更大的奇合数均可表为 p + 2a²（`PortFiniteOfThirdException`）。
26. **Kourovka 群论问题集（上游合入 4 篇，78 行）**
   - 面向有限群共轭类数对数下界的基础引理，涵盖直积群、阿贝尔群及元素阶与共轭类大小乘积整除群阶（`UniformLogClassBound*`）。
27. **EDGE-Public 项目群（上游合入 24 篇，5,653 行）**
   - 围绕 EDGE-Public 公开预印稿的 Harish-Chandra 调和分析与李理论下降引理（幂零 Fourier 稳定化、紧致方向、环域界、短轨道与赋值根下降）以及有限置换暴露界（`Hc*`、`Toth*`）。
28. **函数域整体朗兰兹互反律与函子性（上游合入 170 篇，15,756 行）**
   - 面向刘济豪《函数域上的整体朗兰兹互反律与函子性》的形式化引理，涵盖子式特化、特征 2 平方判定、Frobenius 连通分量、例外接触旗、E₇/E₈ 超平面提升与 Hecke 投影滤层（`CommonMinorSpecialization`、`SquareDetectionInSixthPowerFrames`、`AllFurtherContactFlagsHeckeProjectionFiltration` 等）。
29. **刘济豪 liuxiv 论文形式化（上游合入 4 篇，485 行）**
   - 证明特征 p 下可交换 Jordan 分解的对角部分可由 Frobenius 幂次唯一线性表出（`Oai158RestrictedJordan`）。
30. **Caccetta–Häggkvist 猜想（上游合入 2 篇，145 行）**
   - 两条有向图引理分别由最短回程路径导出简单有向圈的长度界，并给出集合外顶点与该集合相接的二分结论（`ForcedReturnDichotomy`、`DeletionContactDichotomy`）。
31. **正方形有理距离点问题（上游合入 29 篇，1,987 行）**
   - 围绕到单位正方形四个顶点的有理距离，给出本原整数形式和同余条件，并排除竖直中线上的点（`PrimitiveModel`、`NormalizeResidues`、`Midline`）。
32. **Elliott–Halberstam 矩方法前沿（上游合入 4 篇，485 行）**
   - 相关引理给出对数 Möbius 权的调和余项恒等式，按导子分解字符正交和，并证明反演核严格凸。大筛组装引理由局部化 Plancherel 与窄窗射影比较推出无对数损失的上界（`YounglogfreeMainAssembly`）。

---

## 多智能体形式化工程方法

我们采用**“Antigravity 协调者枢纽（5 分钟定时巡检 22 个活跃盘面）+ 并行 Codex CLI 工人池（`gpt-6.2-sol`）”**的协同架构，对独立完证执行严格检查（Lean 4.36.0 `-DwarningAsError=true`、标准公理审计、单文件 `< 90 KB`），全程保持 **0 违例（0 strikes）**。完整方法论见 [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)，两篇面向 arXiv 的互补预印本论文（作者：**Yihao Yang**）均已就绪：
- **论文一（主投 `cs.LO`，交叉 `cs.AI`, `math.NT`）**：*Multi-Agent Formalization of Analytic and Algebraic Number Theory Lemmas for the Goldbach Programme in Lean 4* — [`paper/main.pdf`](paper/main.pdf) | [`paper/arxiv-submission.tar.gz`](paper/arxiv-submission.tar.gz)
- **论文二（主投 `math.NT`，交叉 `cs.LO`）**：*Formalizing Generalized Goldbach and Unit-Sum Theorems in Rings of Integers and Polynomial Rings in Lean 4*（28 篇零社区依赖纯 Mathlib 证明）— [`paper-algebraic/main.pdf`](paper-algebraic/main.pdf) | [`paper-algebraic/arxiv-submission.tar.gz`](paper-algebraic/arxiv-submission.tar.gz)

---

## 1212 条已验证证明清单（总计 194,727 行）

全部 1212 条证明的完整机器可读清单（含 gap ID、代码行数、辅助模块、社区依赖与上游 commit SHA）见 [`manifest.json`](manifest.json)。

### A. 已并入上游主干 `origin/main`（`qubyyang`，1092 篇，183,020 行）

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
| 41 | 3n+1（考拉兹）猜想 | [`IntegerAntipodalRows`](lean/Conjectures/Collatz/IntegerAntipodalRows.lean) | 889 | 0 | `cdfe752d3` |
| 42 | 5-流猜想 | [`JaegerOddnessTwoElimination`](lean/Conjectures/FiveFlow/JaegerOddnessTwoElimination.lean) | 878 | 0 | `01fc8d1c5` |
| 43 | MOLS(10) | [`S3TriplePairFourOrbitReduction`](lean/Conjectures/MolsTen/S3TriplePairFourOrbitReduction.lean) | 869 | 0 | `61a04f03b` |
| 44 | BSD 猜想 | [`ClosureBook2TransportTheory`](lean/Conjectures/Bsd/ClosureBook2TransportTheory.lean) | 852 | 1 | `23e8bfcd5` |
| 45 | 哥德巴赫 | [`TmDescendingPhaseSweep`](lean/Conjectures/Goldbach/TmDescendingPhaseSweep.lean) | 851 | 0 | `388aaa362` |
| 46 | 对数秩猜想 | [`SzProtocol`](lean/Conjectures/LogRank/SzProtocol.lean) | 822 | 1 | `2b175b8bd` |
| 47 | 哥德巴赫 | [`FixedEvenRightHalfPlaneSeparatedSampleUniqueness`](lean/Conjectures/Goldbach/FixedEvenRightHalfPlaneSeparatedSampleUniqueness.lean) | 799 | 0 | `e2f297b70` |
| 48 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` |
| 49 | 哥德巴赫 | [`FixedEvenAllSmallCubicSimplexTraceBound`](lean/Conjectures/Goldbach/FixedEvenAllSmallCubicSimplexTraceBound.lean) | 765 | 0 | `40f82dc6c` |
| 50 | BSD 猜想 | [`ClosureC04RfTransport`](lean/Conjectures/Bsd/ClosureC04RfTransport.lean) | 760 | 1 | `d33890a58` |
| 51 | BSD 猜想 | [`TransHwSsSpectralEnergy`](lean/Conjectures/Bsd/TransHwSsSpectralEnergy.lean) | 732 | 1 | `d4df5e57f` |
| 52 | 哥德巴赫 | [`RoughCentralDiscrepancyTraceAndToeplitzSharpness`](lean/Conjectures/Goldbach/RoughCentralDiscrepancyTraceAndToeplitzSharpness.lean) | 730 | 0 | `0ae385a04` |
| 53 | Erdős 问题 | [`TuzaOppositeEdgeResilience`](lean/Conjectures/Erdos/TuzaOppositeEdgeResilience.lean) | 723 | 0 | `c5f69bfc7` |
| 54 | 哥德巴赫 | [`TmDescendingCoprimeClock`](lean/Conjectures/Goldbach/TmDescendingCoprimeClock.lean) | 715 | 0 | `8a7fbde71` |
| 55 | Erdős 问题 | [`SmoothTriplesRankinDivisorTail`](lean/Conjectures/Erdos/SmoothTriplesRankinDivisorTail.lean) | 687 | 0 | `95804ef54` |
| 56 | MOLS(10) | [`S3Z3TransversalConfinement`](lean/Conjectures/MolsTen/S3Z3TransversalConfinement.lean) | 685 | 0 | `5a7a3d57e` |
| 57 | 哥德巴赫 | [`FixedEvenInversePhaseSeparableCost`](lean/Conjectures/Goldbach/FixedEvenInversePhaseSeparableCost.lean) | 669 | 0 | `84b3073ae` |
| 58 | BSD 猜想 | [`UpperAirSubsP373VeloTiltPush`](lean/Conjectures/Bsd/UpperAirSubsP373VeloTiltPush.lean) | 661 | 1 | `412213b6c` |
| 59 | 对数秩猜想 | [`MuSimulate`](lean/Conjectures/LogRank/MuSimulate.lean) | 651 | 0 | `09b664214` |
| 60 | 哥德巴赫 | [`Hpz80sLeaves`](lean/Conjectures/Goldbach/Hpz80sLeaves.lean) | 647 | 0 | `99d1c5a7e` |
| 61 | 哥德巴赫 | [`Hpz79vPrices`](lean/Conjectures/Goldbach/Hpz79vPrices.lean) | 642 | 0 | `fdf36b475` |
| 62 | 函数域整体朗兰兹互反律与函子性 | [`V221Part3WildInertiaDiscLifting`](lean/Conjectures/LanglandsBridges/V221Part3WildInertiaDiscLifting.lean) | 631 | 0 | `0af23bffa` |
| 63 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` |
| 64 | BSD 猜想 | [`WavecWordgridGroupValid`](lean/Conjectures/Bsd/WavecWordgridGroupValid.lean) | 610 | 1 | `7ed5dac4b` |
| 65 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` |
| 66 | 3n+1（考拉兹）猜想 | [`DriftGrid`](lean/Conjectures/Collatz/DriftGrid.lean) | 579 | 0 | `00b1165d3` |
| 67 | Erdős 问题 | [`TuzaMinimalPathDeletion`](lean/Conjectures/Erdos/TuzaMinimalPathDeletion.lean) | 578 | 0 | `1993b21e8` |
| 68 | 哥德巴赫 | [`FixedEvenRatiosModelHalfResidue`](lean/Conjectures/Goldbach/FixedEvenRatiosModelHalfResidue.lean) | 577 | 0 | `69b0990dc` |
| 69 | 哥德巴赫 | [`Hpz79aTariff`](lean/Conjectures/Goldbach/Hpz79aTariff.lean) | 570 | 0 | `dee14fd1c` |
| 70 | Vizing 猜想 | [`RookResidualFiftyThreeAllPartners`](lean/Conjectures/Vizing/RookResidualFiftyThreeAllPartners.lean) | 566 | 0 | `9d2fce9b7` |
| 71 | Vizing 猜想 | [`TruncatedIncidenceChargeInequalities`](lean/Conjectures/Vizing/TruncatedIncidenceChargeInequalities.lean) | 561 | 0 | `e2228e990` |
| 72 | MOLS(10) | [`S4UuUnmarkedMatchingLaw`](lean/Conjectures/MolsTen/S4UuUnmarkedMatchingLaw.lean) | 555 | 0 | `dfb9f0220` |
| 73 | MOLS(10) | [`S3TriplePairStabilizerNormalization`](lean/Conjectures/MolsTen/S3TriplePairStabilizerNormalization.lean) | 546 | 0 | `ef1c92c99` |
| 74 | 哥德巴赫 | [`Hpz79aDual`](lean/Conjectures/Goldbach/Hpz79aDual.lean) | 544 | 0 | `7bbf703df` |
| 75 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` |
| 76 | 5-流猜想 | [`OddnessFourBadSixCut`](lean/Conjectures/FiveFlow/OddnessFourBadSixCut.lean) | 536 | 0 | `5d9c70bcd` |
| 77 | 哥德巴赫 | [`Hpz80sGap`](lean/Conjectures/Goldbach/Hpz80sGap.lean) | 534 | 0 | `2a46aa0aa` |
| 78 | EDGE-Public 项目群 | [`GeoStationarySectionMoment`](lean/Conjectures/EdgePublic/GeoStationarySectionMoment.lean) | 519 | 0 | `7aa30574a` |
| 79 | Erdős 问题 | [`TuzaOneSharedLinkRingReduction`](lean/Conjectures/Erdos/TuzaOneSharedLinkRingReduction.lean) | 508 | 0 | `61a2feb9f` |
| 80 | 3n+1（考拉兹）猜想 | [`DriftRoundedLap`](lean/Conjectures/Collatz/DriftRoundedLap.lean) | 503 | 0 | `895e26c69` |
| 81 | BSD 猜想 | [`ClosureVmarkRayMarklex`](lean/Conjectures/Bsd/ClosureVmarkRayMarklex.lean) | 500 | 1 | `7ee050a2c` |
| 82 | MOLS(10) | [`S3ExtremalOrbitReduction`](lean/Conjectures/MolsTen/S3ExtremalOrbitReduction.lean) | 486 | 0 | `11786bb2f` |
| 83 | BSD 猜想（反驳） | [`Refute766da88780a8981fdf056be9`](lean/Conjectures/Cuts/Refute766da88780a8981fdf056be9.lean) | 486 | 1 | `f53870b5e` |
| 84 | 哥德巴赫 | [`Hpz81aJump`](lean/Conjectures/Goldbach/Hpz81aJump.lean) | 482 | 0 | `ec917bc85` |
| 85 | 哥德巴赫 | [`Hpz77sCut`](lean/Conjectures/Goldbach/Hpz77sCut.lean) | 482 | 0 | `53bbc401b` |
| 86 | PCC/AH 与零点分析 | [`Tb03`](lean/Conjectures/TriangleLogSaving/Tb03.lean) | 480 | 0 | `c5df9c97c` |
| 87 | 哥德巴赫 | [`BsdClosurePlaceApiDifflog`](lean/Conjectures/Goldbach/BsdClosurePlaceApiDifflog.lean) | 469 | 1 | `a1574549a` |
| 88 | BSD 猜想 | [`ClosureHwTWidthScoreVol`](lean/Conjectures/Bsd/ClosureHwTWidthScoreVol.lean) | 462 | 1 | `f6aed688a` |
| 89 | Vizing 猜想 | [`EightRowsForSharedEdgeStaticBounds`](lean/Conjectures/Vizing/EightRowsForSharedEdgeStaticBounds.lean) | 461 | 0 | `e8ed3086d` |
| 90 | BSD 猜想 | [`ClosureP15RfCrossV2`](lean/Conjectures/Bsd/ClosureP15RfCrossV2.lean) | 460 | 1 | `3b09eb2a0` |
| 91 | 哥德巴赫 | [`FixedEvenCausalEnergyUniform`](lean/Conjectures/Goldbach/FixedEvenCausalEnergyUniform.lean) | 454 | 0 | `369b6e9c0` |
| 92 | 函数域整体朗兰兹互反律与函子性 | [`CentralizerHeckeSimpleFamily`](lean/Conjectures/LanglandsBridges/CentralizerHeckeSimpleFamily.lean) | 450 | 0 | `b3f3f542a` |
| 93 | 中心手稿 | [`FieldDoubleCosetTest`](lean/Conjectures/CenterManuscripts/FieldDoubleCosetTest.lean) | 434 | 1 | `14733ae0d` |
| 94 | Vizing 猜想 | [`RelativeCostsForACliqueAndTwins`](lean/Conjectures/Vizing/RelativeCostsForACliqueAndTwins.lean) | 431 | 0 | `aa5aab75b` |
| 95 | BSD 猜想 | [`ClosureHwBandSplitRewardGap`](lean/Conjectures/Bsd/ClosureHwBandSplitRewardGap.lean) | 428 | 3 | `361fad5ab` |
| 96 | MOLS(10) | [`S3TriplePairForcedFarAndArms`](lean/Conjectures/MolsTen/S3TriplePairForcedFarAndArms.lean) | 420 | 0 | `7e44e65d3` |
| 97 | Erdős 问题 | [`SidonExtensionImpliesLogarithmicPrefixDensity`](lean/Conjectures/Erdos/SidonExtensionImpliesLogarithmicPrefixDensity.lean) | 418 | 0 | `e5f44d059` |
| 98 | 哥德巴赫 | [`TmTwoOrbitsSparseArithmeticWitness`](lean/Conjectures/Goldbach/TmTwoOrbitsSparseArithmeticWitness.lean) | 407 | 0 | `7f5abae5e` |
| 99 | BSD 猜想 | [`ShaV3CohomToRational`](lean/Conjectures/Bsd/ShaV3CohomToRational.lean) | 402 | 1 | `d471782e8` |
| 100 | BSD 猜想 | [`ClosureP15RfSharpV2`](lean/Conjectures/Bsd/ClosureP15RfSharpV2.lean) | 401 | 1 | `751939ed1` |
| 101 | BSD 猜想 | [`UpperAirSubsP373EchoSamplingFmeasure`](lean/Conjectures/Bsd/UpperAirSubsP373EchoSamplingFmeasure.lean) | 400 | 1 | `57e105742` |
| 102 | 函数域整体朗兰兹互反律与函子性 | [`ContactCubicReducedGraph`](lean/Conjectures/LanglandsBridges/ContactCubicReducedGraph.lean) | 400 | 0 | `d5ff67c51` |
| 103 | BSD 猜想 | [`WavefC09WeaverLink`](lean/Conjectures/Bsd/WavefC09WeaverLink.lean) | 399 | 1 | `46edb90ab` |
| 104 | 孪生素数 | [`Fqgl2Gamma0HaarIndex`](lean/Conjectures/TwinPrimes/Fqgl2Gamma0HaarIndex.lean) | 392 | 0 | `3154cafcc` |
| 105 | 3n+1（考拉兹）猜想 | [`ArcLiftFiniteness`](lean/Conjectures/Collatz/ArcLiftFiniteness.lean) | 389 | 0 | `61496b8ab` |
| 106 | 哥德巴赫 | [`PortCharTwoShiftedSquarefullDegreeTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSquarefullDegreeTail.lean) | 385 | 0 | `e75fe4395` |
| 107 | MOLS(10) | [`S3FarTraceAndGaleRyser`](lean/Conjectures/MolsTen/S3FarTraceAndGaleRyser.lean) | 383 | 0 | `9cf02de13` |
| 108 | EDGE-Public 项目群 | [`HcLocalAdmissibilityAndLayerStabilization`](lean/Conjectures/EdgePublic/HcLocalAdmissibilityAndLayerStabilization.lean) | 383 | 0 | `dc8c2ebf2` |
| 109 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` |
| 110 | 3n+1（考拉兹）猜想 | [`MomentMovingDates`](lean/Conjectures/Collatz/MomentMovingDates.lean) | 371 | 0 | `a5af7445f` |
| 111 | EDGE-Public 项目群 | [`HcShellIntegralsAndStrongTruncation`](lean/Conjectures/EdgePublic/HcShellIntegralsAndStrongTruncation.lean) | 369 | 0 | `9799f5e20` |
| 112 | BSD 猜想 | [`ClosureShaDelayHnTheory`](lean/Conjectures/Bsd/ClosureShaDelayHnTheory.lean) | 363 | 1 | `df295963d` |
| 113 | 哥德巴赫 | [`TmGuardedGapReturn`](lean/Conjectures/Goldbach/TmGuardedGapReturn.lean) | 362 | 0 | `f0e4abecc` |
| 114 | 勒让德猜想 | [`LiLiuRampFloor`](lean/Conjectures/Legendre/LiLiuRampFloor.lean) | 355 | 0 | `3cde11498` |
| 115 | 3n+1（考拉兹）猜想 | [`ArcRepeatedRun`](lean/Conjectures/Collatz/ArcRepeatedRun.lean) | 349 | 0 | `979e1a429` |
| 116 | MOLS(10) | [`S4SxExplicitFarGraph`](lean/Conjectures/MolsTen/S4SxExplicitFarGraph.lean) | 344 | 0 | `f818ef974` |
| 117 | BSD 猜想 | [`ClosurePenSteps`](lean/Conjectures/Bsd/ClosurePenSteps.lean) | 342 | 1 | `95cff0860` |
| 118 | Erdős 问题 | [`SidonAdaptiveModuliResidueEnergy`](lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) | 340 | 0 | `8575b5100` |
| 119 | 哥德巴赫 | [`Hpz79aPin`](lean/Conjectures/Goldbach/Hpz79aPin.lean) | 340 | 0 | `92bb84b40` |
| 120 | 哥德巴赫 | [`RoughEffectiveSiegelBarrierAndCharMoment`](lean/Conjectures/Goldbach/RoughEffectiveSiegelBarrierAndCharMoment.lean) | 338 | 0 | `4f7a12345` |
| 121 | EDGE-Public 项目群 | [`HcRationalCoweightsAndWeylDescent`](lean/Conjectures/EdgePublic/HcRationalCoweightsAndWeylDescent.lean) | 336 | 0 | `8c7d67505` |
| 122 | 3n+1（考拉兹）猜想 | [`ArcShiftClock`](lean/Conjectures/Collatz/ArcShiftClock.lean) | 334 | 0 | `e811b9e4d` |
| 123 | EDGE-Public 项目群 | [`HcConjugatedLatticesProbabilityProjectors`](lean/Conjectures/EdgePublic/HcConjugatedLatticesProbabilityProjectors.lean) | 330 | 0 | `70102ef46` |
| 124 | 哥德巴赫 | [`BsdClosurePlaceDiscrLb`](lean/Conjectures/Goldbach/BsdClosurePlaceDiscrLb.lean) | 329 | 1 | `1fb47098a` |
| 125 | BSD 猜想 | [`WavecRouteWeaveUnivIso`](lean/Conjectures/Bsd/WavecRouteWeaveUnivIso.lean) | 329 | 1 | `b6876f393` |
| 126 | BSD 猜想 | [`ClosureP15RfPeriodV2`](lean/Conjectures/Bsd/ClosureP15RfPeriodV2.lean) | 324 | 1 | `800229ba3` |
| 127 | 哥德巴赫 | [`FixedEvenPoissonBoundaryModulus`](lean/Conjectures/Goldbach/FixedEvenPoissonBoundaryModulus.lean) | 323 | 0 | `2a64011cc` |
| 128 | 哥德巴赫 | [`Hpz81aBlocks`](lean/Conjectures/Goldbach/Hpz81aBlocks.lean) | 322 | 0 | `735b2c881` |
| 129 | 函数域整体朗兰兹互反律与函子性 | [`ExceptionalHyperplaneEvenCohomology`](lean/Conjectures/LanglandsBridges/ExceptionalHyperplaneEvenCohomology.lean) | 322 | 0 | `31eb96ce1` |
| 130 | 哥德巴赫 | [`ExplorepEZeroHeightTransport`](lean/Conjectures/Goldbach/ExplorepEZeroHeightTransport.lean) | 321 | 0 | `d4a7ed8c8` |
| 131 | EDGE-Public 项目群 | [`HcSemisimpleSliceDescentAndDiscriminants`](lean/Conjectures/EdgePublic/HcSemisimpleSliceDescentAndDiscriminants.lean) | 320 | 0 | `cea562952` |
| 132 | 3n+1（考拉兹）猜想 | [`FourthFiniteLabelCost`](lean/Conjectures/Collatz/FourthFiniteLabelCost.lean) | 319 | 0 | `1ae9ff203` |
| 133 | 哥德巴赫 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` |
| 134 | BSD 猜想 | [`ClosureShaCrossTheory`](lean/Conjectures/Bsd/ClosureShaCrossTheory.lean) | 313 | 1 | `efd8e07dc` |
| 135 | 哥德巴赫 | [`Hpz77sSplit`](lean/Conjectures/Goldbach/Hpz77sSplit.lean) | 312 | 0 | `8dbd1fb32` |
| 136 | 哥德巴赫 | [`BsdClosurePlaceExistsUniformInt`](lean/Conjectures/Goldbach/BsdClosurePlaceExistsUniformInt.lean) | 311 | 1 | `d3168274d` |
| 137 | 中心手稿 | [`FieldSingularPointDecision`](lean/Conjectures/CenterManuscripts/FieldSingularPointDecision.lean) | 311 | 1 | `a0bd8b9d1` |
| 138 | 哥德巴赫 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` |
| 139 | BSD 猜想 | [`ClosureP15RfBaseV2`](lean/Conjectures/Bsd/ClosureP15RfBaseV2.lean) | 308 | 1 | `09043f607` |
| 140 | 哥德巴赫 | [`RoughSzpiroPadicAndMersenneUnitary`](lean/Conjectures/Goldbach/RoughSzpiroPadicAndMersenneUnitary.lean) | 308 | 0 | `4b80b666b` |
| 141 | Erdős 问题 | [`TuzaLinkMatchingStrictStep`](lean/Conjectures/Erdos/TuzaLinkMatchingStrictStep.lean) | 307 | 0 | `b4a72ba28` |
| 142 | 3n+1（考拉兹）猜想 | [`DriftLocking`](lean/Conjectures/Collatz/DriftLocking.lean) | 305 | 0 | `3684a8fc4` |
| 143 | 哥德巴赫 | [`BsdClosurePlaceLePadRadius`](lean/Conjectures/Goldbach/BsdClosurePlaceLePadRadius.lean) | 303 | 1 | `366f9d092` |
| 144 | MOLS(10) | [`S4UuForcedFarStructure`](lean/Conjectures/MolsTen/S4UuForcedFarStructure.lean) | 302 | 0 | `4c0bd57d1` |
| 145 | EDGE-Public 项目群 | [`HcValuedRootDescentAndFiniteApartments`](lean/Conjectures/EdgePublic/HcValuedRootDescentAndFiniteApartments.lean) | 300 | 0 | `75bb3f7fa` |
| 146 | 哥德巴赫 | [`AntOkpolyLemosAraujoHalfIntegerMonic`](lean/Conjectures/Goldbach/AntOkpolyLemosAraujoHalfIntegerMonic.lean) | 298 | 0 | `f10348a45` |
| 147 | BSD 猜想 | [`LowerP317EncArrowCoherence`](lean/Conjectures/Bsd/LowerP317EncArrowCoherence.lean) | 298 | 2 | `d6a9d9f2c` |
| 148 | BSD 猜想 | [`ClosureShaRebuildTheory`](lean/Conjectures/Bsd/ClosureShaRebuildTheory.lean) | 297 | 1 | `0b84b372e` |
| 149 | EDGE-Public 项目群 | [`TothSoftPinsAndCompleteExposure`](lean/Conjectures/EdgePublic/TothSoftPinsAndCompleteExposure.lean) | 296 | 0 | `a5028314f` |
| 150 | 哥德巴赫 | [`Cond2CubicPlateau`](lean/Conjectures/Goldbach/Cond2CubicPlateau.lean) | 291 | 0 | `1ce7da58c` |
| 151 | 哥德巴赫 | [`Hpz81aSlack`](lean/Conjectures/Goldbach/Hpz81aSlack.lean) | 287 | 0 | `06067ab87` |
| 152 | BSD 猜想 | [`ShaAvImpossibleV2OpsTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV2OpsTheory.lean) | 280 | 1 | `d0d79601c` |
| 153 | Erdős 问题 | [`Hgt2ThreeLastSites`](lean/Conjectures/Erdos/Hgt2ThreeLastSites.lean) | 278 | 0 | `d6607ce1a` |
| 154 | 哥德巴赫 | [`BsdClosurePlaceUnramIffInertia`](lean/Conjectures/Goldbach/BsdClosurePlaceUnramIffInertia.lean) | 277 | 1 | `57ce7f4e0` |
| 155 | 哥德巴赫 | [`RoughLogarithmicWeightLinearSieveMasterLaw`](lean/Conjectures/Goldbach/RoughLogarithmicWeightLinearSieveMasterLaw.lean) | 277 | 0 | `477228cbe` |
| 156 | EDGE-Public 项目群 | [`HcAdjointTestCharacterDecay`](lean/Conjectures/EdgePublic/HcAdjointTestCharacterDecay.lean) | 277 | 0 | `84a13ba74` |
| 157 | EDGE-Public 项目群 | [`HcEllipticSupportAndRegularDiscriminant`](lean/Conjectures/EdgePublic/HcEllipticSupportAndRegularDiscriminant.lean) | 275 | 0 | `566082e76` |
| 158 | 中心手稿 | [`RankMellinJets`](lean/Conjectures/CenterManuscripts/RankMellinJets.lean) | 274 | 0 | `346e17251` |
| 159 | 哥德巴赫 | [`AtgRampThinLayer`](lean/Conjectures/Goldbach/AtgRampThinLayer.lean) | 273 | 0 | `f4532885b` |
| 160 | 中心手稿 | [`RankMomentCutoff`](lean/Conjectures/CenterManuscripts/RankMomentCutoff.lean) | 270 | 0 | `a3c35b8b8` |
| 161 | Erdős 问题 | [`Hgt2PartQuotaEnergy`](lean/Conjectures/Erdos/Hgt2PartQuotaEnergy.lean) | 265 | 0 | `3e7ac2f4b` |
| 162 | 5-流猜想 | [`CubicSplittingReduction`](lean/Conjectures/FiveFlow/CubicSplittingReduction.lean) | 263 | 0 | `47e62a295` |
| 163 | BSD 猜想（反驳） | [`Refute3ecca1482e14b493cec48cb1`](lean/Conjectures/Cuts/Refute3ecca1482e14b493cec48cb1.lean) | 263 | 4 | `dc1e27e6b` |
| 164 | EDGE-Public 项目群 | [`HcCentralTranslatesAndAnnularBounds`](lean/Conjectures/EdgePublic/HcCentralTranslatesAndAnnularBounds.lean) | 262 | 0 | `301ff3869` |
| 165 | 哥德巴赫 | [`Hpz78sCount`](lean/Conjectures/Goldbach/Hpz78sCount.lean) | 261 | 0 | `9cc013bde` |
| 166 | 函数域整体朗兰兹互反律与函子性 | [`V3OccurPartialFrobeniusOrbitSupertrace`](lean/Conjectures/LanglandsBridges/V3OccurPartialFrobeniusOrbitSupertrace.lean) | 261 | 0 | `9041de70d` |
| 167 | 哥德巴赫 | [`PortBinaryPolyCompatibleTupleLcmCardinality`](lean/Conjectures/Goldbach/PortBinaryPolyCompatibleTupleLcmCardinality.lean) | 260 | 0 | `bd1f14f14` |
| 168 | BSD 猜想 | [`UpperAbLedgerClutchBudget`](lean/Conjectures/Bsd/UpperAbLedgerClutchBudget.lean) | 259 | 1 | `b6de157e6` |
| 169 | Erdős 问题 | [`TuzaAnchoredLinkInduction`](lean/Conjectures/Erdos/TuzaAnchoredLinkInduction.lean) | 257 | 0 | `72a2e4a00` |
| 170 | 哥德巴赫 | [`ExplorepFMissingSampleAlias`](lean/Conjectures/Goldbach/ExplorepFMissingSampleAlias.lean) | 255 | 0 | `ce0fed9cd` |
| 171 | 哥德巴赫 | [`BsdClosurePlacePadFrobSpec`](lean/Conjectures/Goldbach/BsdClosurePlacePadFrobSpec.lean) | 255 | 1 | `85d56234c` |
| 172 | BSD 猜想 | [`ClosureLabelCouplingTvApi`](lean/Conjectures/Bsd/ClosureLabelCouplingTvApi.lean) | 255 | 3 | `c7a82057d` |
| 173 | 3n+1（考拉兹）猜想 | [`BridgeArcFamily`](lean/Conjectures/Collatz/BridgeArcFamily.lean) | 247 | 0 | `86fc9fde8` |
| 174 | 函数域整体朗兰兹互反律与函子性 | [`OppositionEquivariantCentralSection`](lean/Conjectures/LanglandsBridges/OppositionEquivariantCentralSection.lean) | 246 | 0 | `f5040ab7c` |
| 175 | 哥德巴赫 | [`FixedEvenCauchyPowersCancellation`](lean/Conjectures/Goldbach/FixedEvenCauchyPowersCancellation.lean) | 244 | 0 | `3f6e7ae4f` |
| 176 | 3n+1（考拉兹）猜想 | [`ArcLinkedEdits`](lean/Conjectures/Collatz/ArcLinkedEdits.lean) | 244 | 0 | `d137a0a3e` |
| 177 | 3n+1（考拉兹）猜想 | [`ArcLiftLogGap`](lean/Conjectures/Collatz/ArcLiftLogGap.lean) | 244 | 0 | `1220ddfa0` |
| 178 | EDGE-Public 项目群 | [`HcWallProductsAndGlobalDoubleCosetCover`](lean/Conjectures/EdgePublic/HcWallProductsAndGlobalDoubleCosetCover.lean) | 244 | 0 | `fb02850f5` |
| 179 | 哥德巴赫 | [`AlpogeOddCenterSeriesIdentity`](lean/Conjectures/Goldbach/AlpogeOddCenterSeriesIdentity.lean) | 240 | 0 | `9451ed7bd` |
| 180 | BSD 猜想 | [`ClosureHwBudgetsSlackDeliver`](lean/Conjectures/Bsd/ClosureHwBudgetsSlackDeliver.lean) | 239 | 2 | `1ad084136` |
| 181 | 哥德巴赫 | [`ZpMomentTail`](lean/Conjectures/Goldbach/ZpMomentTail.lean) | 237 | 0 | `945fc1760` |
| 182 | 哥德巴赫 | [`Hpz80aPaired`](lean/Conjectures/Goldbach/Hpz80aPaired.lean) | 236 | 0 | `f4270db2e` |
| 183 | 哥德巴赫 | [`ExplorepEZeroHeightBridge`](lean/Conjectures/Goldbach/ExplorepEZeroHeightBridge.lean) | 235 | 0 | `7425683c0` |
| 184 | 函数域整体朗兰兹互反律与函子性 | [`V4RecPinnedLeviCentralCocharacters`](lean/Conjectures/LanglandsBridges/V4RecPinnedLeviCentralCocharacters.lean) | 233 | 0 | `dfa49ab84` |
| 185 | 函数域整体朗兰兹互反律与函子性 | [`PureGraphRadicalSlopeExclusion`](lean/Conjectures/LanglandsBridges/PureGraphRadicalSlopeExclusion.lean) | 232 | 0 | `fe7ebb19d` |
| 186 | Erdős 问题 | [`Hgt2SingletonSupport`](lean/Conjectures/Erdos/Hgt2SingletonSupport.lean) | 231 | 0 | `16ebb9739` |
| 187 | 函数域整体朗兰兹互反律与函子性 | [`V3TraceFrobeniusAffineDescent`](lean/Conjectures/LanglandsBridges/V3TraceFrobeniusAffineDescent.lean) | 230 | 0 | `8e20d7023` |
| 188 | 函数域整体朗兰兹互反律与函子性 | [`V4ChartFramedRestrictionEquations`](lean/Conjectures/LanglandsBridges/V4ChartFramedRestrictionEquations.lean) | 230 | 0 | `0442b60ba` |
| 189 | BSD 猜想 | [`ClosureShaPrimerTheory`](lean/Conjectures/Bsd/ClosureShaPrimerTheory.lean) | 227 | 1 | `dd9fb5dbf` |
| 190 | BSD 猜想 | [`ShaV3CrossTheory`](lean/Conjectures/Bsd/ShaV3CrossTheory.lean) | 225 | 1 | `74ff6f53e` |
| 191 | EDGE-Public 项目群 | [`HcLaurentRegularizationAndConstantTerm`](lean/Conjectures/EdgePublic/HcLaurentRegularizationAndConstantTerm.lean) | 225 | 0 | `34d1ff299` |
| 192 | EDGE-Public 项目群 | [`HcShortOrbitsByRationalCocharacters`](lean/Conjectures/EdgePublic/HcShortOrbitsByRationalCocharacters.lean) | 225 | 0 | `60954893f` |
| 193 | BSD 猜想 | [`WavecWordgridReindexTransport`](lean/Conjectures/Bsd/WavecWordgridReindexTransport.lean) | 223 | 1 | `e4f26c8b1` |
| 194 | Erdős 问题 | [`SmoothTriplesSmallRowMass`](lean/Conjectures/Erdos/SmoothTriplesSmallRowMass.lean) | 222 | 0 | `178ca8056` |
| 195 | 哥德巴赫 | [`ZpBandPayment`](lean/Conjectures/Goldbach/ZpBandPayment.lean) | 220 | 0 | `5c3d927a8` |
| 196 | Erdős 问题 | [`Hgt2PairedRepresentatives`](lean/Conjectures/Erdos/Hgt2PairedRepresentatives.lean) | 219 | 0 | `a254e3cc5` |
| 197 | BSD 猜想 | [`ShaAvStarComparisonTrans`](lean/Conjectures/Bsd/ShaAvStarComparisonTrans.lean) | 219 | 6 | `b1800d88a` |
| 198 | 哥德巴赫 | [`ExplorepFFirstPoleZero`](lean/Conjectures/Goldbach/ExplorepFFirstPoleZero.lean) | 217 | 0 | `f7903b61f` |
| 199 | 哥德巴赫 | [`Hpz80aGrid`](lean/Conjectures/Goldbach/Hpz80aGrid.lean) | 215 | 0 | `62d12b440` |
| 200 | 函数域整体朗兰兹互反律与函子性 | [`CentralJetLatticeAssembly`](lean/Conjectures/LanglandsBridges/CentralJetLatticeAssembly.lean) | 215 | 0 | `1957f0811` |
| 201 | 正方形有理距离点问题 | [`Midline`](lean/Conjectures/RationalDistanceSquare/Midline.lean) | 214 | 0 | `06e3ca404` |
| 202 | Erdős 问题 | [`TuzaTwoStarRelease`](lean/Conjectures/Erdos/TuzaTwoStarRelease.lean) | 210 | 0 | `907dfa4e1` |
| 203 | Erdős 问题 | [`TuzaSeparatedSharedLinksRingReduction`](lean/Conjectures/Erdos/TuzaSeparatedSharedLinksRingReduction.lean) | 209 | 0 | `4f2736b8e` |
| 204 | 哥德巴赫 | [`PortCharTwoShiftedSmoothSquarefreeRankinTail`](lean/Conjectures/Goldbach/PortCharTwoShiftedSmoothSquarefreeRankinTail.lean) | 209 | 0 | `ba7075ce6` |
| 205 | 函数域整体朗兰兹互反律与函子性 | [`RamifiedContactAllRelativePositions`](lean/Conjectures/LanglandsBridges/RamifiedContactAllRelativePositions.lean) | 209 | 0 | `35c9f4e3b` |
| 206 | 哥德巴赫 | [`ZpSpectrumSurvival`](lean/Conjectures/Goldbach/ZpSpectrumSurvival.lean) | 208 | 0 | `c3cbbedcb` |
| 207 | 函数域整体朗兰兹互反律与函子性 | [`FourierJacobiAutomorphicCoinvariants`](lean/Conjectures/LanglandsBridges/FourierJacobiAutomorphicCoinvariants.lean) | 208 | 0 | `02dab1c77` |
| 208 | 3n+1（考拉兹）猜想 | [`IntegerDisplacement`](lean/Conjectures/Collatz/IntegerDisplacement.lean) | 206 | 0 | `372f67965` |
| 209 | EDGE-Public 项目群 | [`TothLastTestsAndOrbitCount`](lean/Conjectures/EdgePublic/TothLastTestsAndOrbitCount.lean) | 206 | 0 | `0f9d87e36` |
| 210 | 哥德巴赫 | [`Cond2ExteriorMajor`](lean/Conjectures/Goldbach/Cond2ExteriorMajor.lean) | 203 | 0 | `f80254cfb` |
| 211 | EDGE-Public 项目群 | [`HcInseparableTailAndExtraFactor`](lean/Conjectures/EdgePublic/HcInseparableTailAndExtraFactor.lean) | 203 | 0 | `b4af871fe` |
| 212 | 哥德巴赫 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` |
| 213 | 3n+1（考拉兹）猜想 | [`BasinCycleQuantile`](lean/Conjectures/Collatz/BasinCycleQuantile.lean) | 201 | 0 | `22ffbc2b2` |
| 214 | 中心手稿 | [`HqqSquareSufficient`](lean/Conjectures/CenterManuscripts/HqqSquareSufficient.lean) | 201 | 0 | `a2b36c080` |
| 215 | 函数域整体朗兰兹互反律与函子性 | [`V212Part2TraceLatticesAcrossCollisions`](lean/Conjectures/LanglandsBridges/V212Part2TraceLatticesAcrossCollisions.lean) | 200 | 0 | `b9cccfde5` |
| 216 | 哥德巴赫 | [`BsdClosurePlacePadcongrExt`](lean/Conjectures/Goldbach/BsdClosurePlacePadcongrExt.lean) | 198 | 1 | `bcf6d4f78` |
| 217 | BSD 猜想 | [`WavecInterchangeUnzipLaws`](lean/Conjectures/Bsd/WavecInterchangeUnzipLaws.lean) | 197 | 1 | `79074c751` |
| 218 | 函数域整体朗兰兹互反律与函子性 | [`DualNumberPoleObstruction`](lean/Conjectures/LanglandsBridges/DualNumberPoleObstruction.lean) | 193 | 0 | `0318cb76c` |
| 219 | Erdős 问题 | [`SidonTwoBlockConflictRetention`](lean/Conjectures/Erdos/SidonTwoBlockConflictRetention.lean) | 192 | 0 | `c7694c141` |
| 220 | 哥德巴赫 | [`ZpLeakageMaximum`](lean/Conjectures/Goldbach/ZpLeakageMaximum.lean) | 192 | 0 | `2a2d11c33` |
| 221 | 3n+1（考拉兹）猜想 | [`ArcLiftBudget`](lean/Conjectures/Collatz/ArcLiftBudget.lean) | 192 | 0 | `5cb1497cb` |
| 222 | 哥德巴赫 | [`LiLiuMixedClosure`](lean/Conjectures/Goldbach/LiLiuMixedClosure.lean) | 191 | 0 | `f692220a5` |
| 223 | BSD 猜想 | [`ClosureP15RfIsTapeV2`](lean/Conjectures/Bsd/ClosureP15RfIsTapeV2.lean) | 190 | 1 | `cb66e759a` |
| 224 | 样本压缩猜想 | [`LinearTestOmission`](lean/Conjectures/SampleCompression/LinearTestOmission.lean) | 190 | 0 | `b335a6ac0` |
| 225 | 函数域整体朗兰兹互反律与函子性 | [`UnitarySimultaneousHyperspecialPrescription`](lean/Conjectures/LanglandsBridges/UnitarySimultaneousHyperspecialPrescription.lean) | 189 | 0 | `900145a7e` |
| 226 | 函数域整体朗兰兹互反律与函子性 | [`AllFurtherContactFlagsHeckeProjectionFiltration`](lean/Conjectures/LanglandsBridges/AllFurtherContactFlagsHeckeProjectionFiltration.lean) | 189 | 0 | `06e8435ee` |
| 227 | 哥德巴赫 | [`ExploreRamanujanSingularSeriesL2SecondMoment`](lean/Conjectures/Goldbach/ExploreRamanujanSingularSeriesL2SecondMoment.lean) | 188 | 0 | `ac9ab1830` |
| 228 | 函数域整体朗兰兹互反律与函子性 | [`CompactTestsUniversalModule`](lean/Conjectures/LanglandsBridges/CompactTestsUniversalModule.lean) | 187 | 0 | `3f0356a89` |
| 229 | 哥德巴赫 | [`AllqHankelTail`](lean/Conjectures/Goldbach/AllqHankelTail.lean) | 187 | 0 | `79113dcaa` |
| 230 | MOLS(10) | [`S4CyclicTwoBlockerExclusion`](lean/Conjectures/MolsTen/S4CyclicTwoBlockerExclusion.lean) | 186 | 0 | `824ed810d` |
| 231 | MOLS(10) | [`S4SingletonDeficitBound`](lean/Conjectures/MolsTen/S4SingletonDeficitBound.lean) | 185 | 0 | `b39a85c40` |
| 232 | 哥德巴赫 | [`Cond2CollisionSecond`](lean/Conjectures/Goldbach/Cond2CollisionSecond.lean) | 185 | 0 | `13d3776c4` |
| 233 | 样本压缩猜想 | [`FiniteCoverMenu`](lean/Conjectures/SampleCompression/FiniteCoverMenu.lean) | 185 | 0 | `f9be17a9d` |
| 234 | 哥德巴赫 | [`ZpMomentInversion`](lean/Conjectures/Goldbach/ZpMomentInversion.lean) | 183 | 0 | `51d03b687` |
| 235 | BSD 猜想 | [`ClosureHwGGaussianUpgrade`](lean/Conjectures/Bsd/ClosureHwGGaussianUpgrade.lean) | 183 | 1 | `d0e4b5a65` |
| 236 | BSD 猜想 | [`UpperSsBalletPerfV4`](lean/Conjectures/Bsd/UpperSsBalletPerfV4.lean) | 183 | 1 | `ab0bb6301` |
| 237 | 函数域整体朗兰兹互反律与函子性 | [`SliceSocleGrowthRate`](lean/Conjectures/LanglandsBridges/SliceSocleGrowthRate.lean) | 180 | 0 | `c786b2fb8` |
| 238 | 哥德巴赫 | [`Red2RoughMobiusLeastFactorStrict`](lean/Conjectures/Goldbach/Red2RoughMobiusLeastFactorStrict.lean) | 179 | 0 | `6ccaccbf7` |
| 239 | 3n+1（考拉兹）猜想 | [`ImageLongRuns`](lean/Conjectures/Collatz/ImageLongRuns.lean) | 179 | 0 | `192f3d051` |
| 240 | EDGE-Public 项目群 | [`HcInseparableSliceAndInvariantPullback`](lean/Conjectures/EdgePublic/HcInseparableSliceAndInvariantPullback.lean) | 179 | 0 | `1f174005d` |
| 241 | Erdős 问题 | [`Hgt2CrossUnionPolynomial`](lean/Conjectures/Erdos/Hgt2CrossUnionPolynomial.lean) | 178 | 0 | `75235f4fd` |
| 242 | 哥德巴赫 | [`AtgRampStability`](lean/Conjectures/Goldbach/AtgRampStability.lean) | 178 | 0 | `c37033b08` |
| 243 | 函数域整体朗兰兹互反律与函子性 | [`WildTrialityImmersionObstruction`](lean/Conjectures/LanglandsBridges/WildTrialityImmersionObstruction.lean) | 177 | 0 | `c33b20eea` |
| 244 | BSD 猜想（反驳） | [`Refute5d824f05e83f12b28fab79ff`](lean/Conjectures/Cuts/Refute5d824f05e83f12b28fab79ff.lean) | 176 | 1 | `0fe62ed8c` |
| 245 | 函数域整体朗兰兹互反律与函子性 | [`OrthogonalSpectrumCriterion`](lean/Conjectures/LanglandsBridges/OrthogonalSpectrumCriterion.lean) | 176 | 0 | `5696dd2d3` |
| 246 | 中心手稿 | [`HqqContactLift`](lean/Conjectures/CenterManuscripts/HqqContactLift.lean) | 175 | 0 | `7e2b027f7` |
| 247 | 哥德巴赫 | [`AiDivisorInformation`](lean/Conjectures/Goldbach/AiDivisorInformation.lean) | 173 | 0 | `1c0ebc1b2` |
| 248 | 函数域整体朗兰兹互反律与函子性 | [`CentralGraphLosslessProjection`](lean/Conjectures/LanglandsBridges/CentralGraphLosslessProjection.lean) | 173 | 0 | `b2586f41f` |
| 249 | 哥德巴赫 | [`Hpz75mHistory`](lean/Conjectures/Goldbach/Hpz75mHistory.lean) | 171 | 0 | `d138eaa60` |
| 250 | BSD 猜想 | [`ClosureC15Stage`](lean/Conjectures/Bsd/ClosureC15Stage.lean) | 166 | 1 | `7aba13c8e` |
| 251 | Erdős 问题 | [`Hgt2PartPriceOrder`](lean/Conjectures/Erdos/Hgt2PartPriceOrder.lean) | 166 | 0 | `a4ce20de3` |
| 252 | Erdős 问题 | [`Hgt2HalfVertexMix`](lean/Conjectures/Erdos/Hgt2HalfVertexMix.lean) | 164 | 0 | `6034b5424` |
| 253 | 函数域整体朗兰兹互反律与函子性 | [`V3UnitarySimultaneousWildTwist`](lean/Conjectures/LanglandsBridges/V3UnitarySimultaneousWildTwist.lean) | 164 | 0 | `e9bcdffc2` |
| 254 | 哥德巴赫 | [`AllqCubicJet`](lean/Conjectures/Goldbach/AllqCubicJet.lean) | 163 | 0 | `fcdd8132d` |
| 255 | 哥德巴赫 | [`BsdClosureRadcomVarSpansLipAt`](lean/Conjectures/Goldbach/BsdClosureRadcomVarSpansLipAt.lean) | 162 | 0 | `255ed8b48` |
| 256 | 函数域整体朗兰兹互反律与函子性 | [`ProjectiveTrialityTraceIntersection`](lean/Conjectures/LanglandsBridges/ProjectiveTrialityTraceIntersection.lean) | 159 | 0 | `3c3c1b944` |
| 257 | 哥德巴赫 | [`Hpz49sRatio`](lean/Conjectures/Goldbach/Hpz49sRatio.lean) | 158 | 0 | `a4da996e3` |
| 258 | 函数域整体朗兰兹互反律与函子性 | [`PinnedReturnRegularClosure`](lean/Conjectures/LanglandsBridges/PinnedReturnRegularClosure.lean) | 158 | 0 | `90c447cf2` |
| 259 | 哥德巴赫 | [`ExplorepFSquarePoleResidue`](lean/Conjectures/Goldbach/ExplorepFSquarePoleResidue.lean) | 157 | 0 | `5ad661736` |
| 260 | Erdős 问题 | [`Hgt2TwoClassPacking`](lean/Conjectures/Erdos/Hgt2TwoClassPacking.lean) | 156 | 0 | `6ccfe8254` |
| 261 | EDGE-Public 项目群 | [`HcNilpotentFourierTransposeStabilization`](lean/Conjectures/EdgePublic/HcNilpotentFourierTransposeStabilization.lean) | 155 | 0 | `532b181bf` |
| 262 | 正方形有理距离点问题 | [`PrimitiveModel`](lean/Conjectures/RationalDistanceSquare/PrimitiveModel.lean) | 155 | 0 | `af176f00f` |
| 263 | BSD 猜想 | [`ShaAvStarEuclideanThales`](lean/Conjectures/Bsd/ShaAvStarEuclideanThales.lean) | 154 | 3 | `390010602` |
| 264 | 刘济豪 liuxiv 论文形式化 | [`ExceptionalWeylPrimitiveOrders`](lean/Conjectures/Liuxiv/ExceptionalWeylPrimitiveOrders.lean) | 154 | 0 | `01879dc80` |
| 265 | Erdős 问题 | [`Hgt2PartialClassMatching`](lean/Conjectures/Erdos/Hgt2PartialClassMatching.lean) | 153 | 0 | `4f95279a0` |
| 266 | Elliott–Halberstam 矩方法前沿 | [`YounglogfreeKernelCurvature`](lean/Conjectures/EhMomentFrontier/YounglogfreeKernelCurvature.lean) | 153 | 0 | `b30864c88` |
| 267 | 样本压缩猜想 | [`LabeledDiscountDuality`](lean/Conjectures/SampleCompression/LabeledDiscountDuality.lean) | 152 | 0 | `1826ce7da` |
| 268 | 正方形有理距离点问题 | [`QuarticFactorSplit`](lean/Conjectures/RationalDistanceSquare/QuarticFactorSplit.lean) | 151 | 0 | `336fd3e27` |
| 269 | Erdős 问题 | [`SmoothTriplesShortLagWindow`](lean/Conjectures/Erdos/SmoothTriplesShortLagWindow.lean) | 150 | 0 | `ca154c3eb` |
| 270 | 哥德巴赫 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` |
| 271 | 函数域整体朗兰兹互反律与函子性 | [`SquareDetectionInSixthPowerFrames`](lean/Conjectures/LanglandsBridges/SquareDetectionInSixthPowerFrames.lean) | 149 | 0 | `a07497391` |
| 272 | Erdős 问题 | [`Hgt2FixedTableAvoidance`](lean/Conjectures/Erdos/Hgt2FixedTableAvoidance.lean) | 147 | 0 | `949b3eb60` |
| 273 | Erdős 问题 | [`Hgt2WalshSliceMass`](lean/Conjectures/Erdos/Hgt2WalshSliceMass.lean) | 147 | 0 | `306ca267b` |
| 274 | EDGE-Public 项目群 | [`HcCompactDirectionsNecessaryCriterion`](lean/Conjectures/EdgePublic/HcCompactDirectionsNecessaryCriterion.lean) | 147 | 0 | `06f52f8db` |
| 275 | BSD 猜想 | [`ClosureShaArchTheory`](lean/Conjectures/Bsd/ClosureShaArchTheory.lean) | 146 | 1 | `3d2e881b1` |
| 276 | 哥德巴赫 | [`LiLiuLiftedOddSplit`](lean/Conjectures/Goldbach/LiLiuLiftedOddSplit.lean) | 146 | 1 | `2adf136fa` |
| 277 | Elliott–Halberstam 矩方法前沿 | [`YounglogfreeMertensBalance`](lean/Conjectures/EhMomentFrontier/YounglogfreeMertensBalance.lean) | 146 | 0 | `148571e7d` |
| 278 | 函数域整体朗兰兹互反律与函子性 | [`PrincipalSectorAtLevel`](lean/Conjectures/LanglandsBridges/PrincipalSectorAtLevel.lean) | 145 | 0 | `3c1da8030` |
| 279 | 函数域整体朗兰兹互反律与函子性 | [`RelativeCriticalFunctionObstruction`](lean/Conjectures/LanglandsBridges/RelativeCriticalFunctionObstruction.lean) | 144 | 0 | `86de9a250` |
| 280 | BSD 猜想 | [`ShaAvArenaEdgeVariance`](lean/Conjectures/Bsd/ShaAvArenaEdgeVariance.lean) | 143 | 3 | `887475a1c` |
| 281 | 哥德巴赫 | [`SynthB47PrimeGapEnergyToPositiveDensityGoldbach`](lean/Conjectures/Goldbach/SynthB47PrimeGapEnergyToPositiveDensityGoldbach.lean) | 141 | 0 | `2acd16ac8` |
| 282 | 哥德巴赫 | [`SynthFkmPolyaVinogradovPrimeTracePowerSaving`](lean/Conjectures/Goldbach/SynthFkmPolyaVinogradovPrimeTracePowerSaving.lean) | 141 | 0 | `4f181d51e` |
| 283 | 函数域整体朗兰兹互反律与函子性 | [`V4GlobalReductiveHopfPresentation`](lean/Conjectures/LanglandsBridges/V4GlobalReductiveHopfPresentation.lean) | 140 | 1 | `b5defec31` |
| 284 | 广义拉马努金猜想 | [`NilpotentDoubleTrace`](lean/Conjectures/GeneralizedRamanujan/NilpotentDoubleTrace.lean) | 139 | 0 | `92294263d` |
| 285 | 函数域整体朗兰兹互反律与函子性 | [`NormalizedAbelOriginModel`](lean/Conjectures/LanglandsBridges/NormalizedAbelOriginModel.lean) | 139 | 0 | `2509d6fa6` |
| 286 | 哥德巴赫 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` |
| 287 | 哥德巴赫 | [`Cond2BinomialWindow`](lean/Conjectures/Goldbach/Cond2BinomialWindow.lean) | 137 | 0 | `f6052a73c` |
| 288 | 哥德巴赫 | [`Cond2NewtonLayers`](lean/Conjectures/Goldbach/Cond2NewtonLayers.lean) | 137 | 0 | `fb83dbdfe` |
| 289 | 函数域整体朗兰兹互反律与函子性 | [`CommonMinorSpecialization`](lean/Conjectures/LanglandsBridges/CommonMinorSpecialization.lean) | 137 | 0 | `f9405935e` |
| 290 | 函数域整体朗兰兹互反律与函子性 | [`VerticalFourAxisTraceCriterion`](lean/Conjectures/LanglandsBridges/VerticalFourAxisTraceCriterion.lean) | 137 | 0 | `8d47897f6` |
| 291 | BSD 猜想 | [`ClosureErDownFinishHwTests`](lean/Conjectures/Bsd/ClosureErDownFinishHwTests.lean) | 136 | 1 | `fabea3aaa` |
| 292 | BSD 猜想 | [`ClosureHwEnSysIntegral`](lean/Conjectures/Bsd/ClosureHwEnSysIntegral.lean) | 136 | 1 | `978846604` |
| 293 | BSD 猜想 | [`ClosureShaAssemblyImpossible`](lean/Conjectures/Bsd/ClosureShaAssemblyImpossible.lean) | 135 | 1 | `5ae328483` |
| 294 | 3n+1（考拉兹）猜想 | [`ArcPrefixCapacity`](lean/Conjectures/Collatz/ArcPrefixCapacity.lean) | 135 | 0 | `fa800ad3d` |
| 295 | 刘济豪 liuxiv 论文形式化 | [`CurveScatteringSimpleResidue`](lean/Conjectures/Liuxiv/CurveScatteringSimpleResidue.lean) | 135 | 0 | `68d503df8` |
| 296 | Erdős 问题 | [`Hgt2ThirdCluster`](lean/Conjectures/Erdos/Hgt2ThirdCluster.lean) | 134 | 0 | `a622e30af` |
| 297 | BSD 猜想 | [`ClosureVmarkSeedReduction`](lean/Conjectures/Bsd/ClosureVmarkSeedReduction.lean) | 134 | 1 | `bb5196e59` |
| 298 | 函数域整体朗兰兹互反律与函子性 | [`InertUnitDescent`](lean/Conjectures/LanglandsBridges/InertUnitDescent.lean) | 134 | 0 | `6289de032` |
| 299 | BSD 猜想（反驳） | [`Refute12f19224c73147ad541fba2b`](lean/Conjectures/Cuts/Refute12f19224c73147ad541fba2b.lean) | 132 | 1 | `f7d4c98ca` |
| 300 | Erdős 问题 | [`Hgt2SwitchCorrelation`](lean/Conjectures/Erdos/Hgt2SwitchCorrelation.lean) | 131 | 0 | `086e218e7` |
| 301 | Erdős 问题 | [`Hgt2SharedCoordinates`](lean/Conjectures/Erdos/Hgt2SharedCoordinates.lean) | 130 | 0 | `a9c0938f9` |
| 302 | 哥德巴赫 | [`SynthB47AnnulusVsSquarefreeParityJointSurvival`](lean/Conjectures/Goldbach/SynthB47AnnulusVsSquarefreeParityJointSurvival.lean) | 129 | 0 | `174371050` |
| 303 | K₆₄ 的完美 1-因子分解 | [`K28PerfectOneFactorization`](lean/Conjectures/PerfectFactorsSixtyFour/K28PerfectOneFactorization.lean) | 129 | 0 | `d28313333` |
| 304 | Erdős 问题 | [`E1191QuadraticResiduePacking`](lean/Conjectures/Erdos/E1191QuadraticResiduePacking.lean) | 128 | 0 | `6caf5a38d` |
| 305 | 哥德巴赫 | [`SynthDirichletHyperbolaExactFiniteIdentity`](lean/Conjectures/Goldbach/SynthDirichletHyperbolaExactFiniteIdentity.lean) | 127 | 0 | `63cc32c8c` |
| 306 | BSD 猜想 | [`ClosureHwClutchAllocationScores`](lean/Conjectures/Bsd/ClosureHwClutchAllocationScores.lean) | 127 | 2 | `c1b6801de` |
| 307 | 函数域整体朗兰兹互反律与函子性 | [`V3LeviSplitCentralPeriodBound`](lean/Conjectures/LanglandsBridges/V3LeviSplitCentralPeriodBound.lean) | 127 | 0 | `7c413c4ae` |
| 308 | BSD 猜想 | [`LowerWavebMixCompareBeamV2`](lean/Conjectures/Bsd/LowerWavebMixCompareBeamV2.lean) | 124 | 1 | `0248ebb32` |
| 309 | Erdős 问题 | [`SidonExactExtensionStateForAFullWindow`](lean/Conjectures/Erdos/SidonExactExtensionStateForAFullWindow.lean) | 123 | 0 | `0f73f0e86` |
| 310 | 哥德巴赫（反驳） | [`Refuteea5b8db6a9abddd7f52a862a`](lean/Conjectures/Cuts/Refuteea5b8db6a9abddd7f52a862a.lean) | 123 | 0 | `8a723a94c` |
| 311 | Erdős 问题 | [`Hgt2TripleLaw`](lean/Conjectures/Erdos/Hgt2TripleLaw.lean) | 123 | 0 | `0e5c94ed1` |
| 312 | 正方形有理距离点问题 | [`SparseSplit`](lean/Conjectures/RationalDistanceSquare/SparseSplit.lean) | 123 | 0 | `3fbaa1643` |
| 313 | 哥德巴赫 | [`AntZneg5OddClassZeroBinaryPrimeSums`](lean/Conjectures/Goldbach/AntZneg5OddClassZeroBinaryPrimeSums.lean) | 122 | 0 | `0c179c152` |
| 314 | 哥德巴赫 | [`Hpz75aSplit`](lean/Conjectures/Goldbach/Hpz75aSplit.lean) | 122 | 0 | `8555db995` |
| 315 | BSD 猜想 | [`ClosureErCouponsAndChoreo`](lean/Conjectures/Bsd/ClosureErCouponsAndChoreo.lean) | 122 | 1 | `223ae3cec` |
| 316 | MOLS(10) | [`S4ArrayIsotopyInvariance`](lean/Conjectures/MolsTen/S4ArrayIsotopyInvariance.lean) | 121 | 0 | `a45c8c6be` |
| 317 | Erdős 问题 | [`Hgt2CrossEnergy`](lean/Conjectures/Erdos/Hgt2CrossEnergy.lean) | 121 | 0 | `061d92e91` |
| 318 | BSD 猜想 | [`WavefC09EnergyTransfer`](lean/Conjectures/Bsd/WavefC09EnergyTransfer.lean) | 121 | 1 | `6ef729feb` |
| 319 | 函数域整体朗兰兹互反律与函子性 | [`V213Part4CoherentProjectiveProjection`](lean/Conjectures/LanglandsBridges/V213Part4CoherentProjectiveProjection.lean) | 121 | 0 | `530d48a98` |
| 320 | BSD 猜想 | [`ShaAvStarEuclideanBessel`](lean/Conjectures/Bsd/ShaAvStarEuclideanBessel.lean) | 120 | 3 | `76de2957e` |
| 321 | BSD 猜想 | [`ClosureHwStepAggregationCauchy`](lean/Conjectures/Bsd/ClosureHwStepAggregationCauchy.lean) | 119 | 1 | `0045d9be7` |
| 322 | EDGE-Public 项目群 | [`TothKilledPropagation`](lean/Conjectures/EdgePublic/TothKilledPropagation.lean) | 119 | 0 | `507f500c3` |
| 323 | BSD 猜想 | [`ClosureHwGearGainBracketUpper`](lean/Conjectures/Bsd/ClosureHwGearGainBracketUpper.lean) | 118 | 2 | `4d897c57f` |
| 324 | 中心手稿 | [`HqqIntervalProjection`](lean/Conjectures/CenterManuscripts/HqqIntervalProjection.lean) | 118 | 0 | `4bc8815e7` |
| 325 | 广义拉马努金猜想 | [`GenericLocalAssembly`](lean/Conjectures/GeneralizedRamanujan/GenericLocalAssembly.lean) | 118 | 0 | `d325cd1c3` |
| 326 | 斯坦纳系 S(4,5,21) | [`TricosadMarigoldResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/TricosadMarigoldResidualCertificate.lean) | 118 | 0 | `3ddb78b91` |
| 327 | 函数域整体朗兰兹互反律与函子性 | [`UniformCyclicCharacterTest`](lean/Conjectures/LanglandsBridges/UniformCyclicCharacterTest.lean) | 118 | 0 | `92c8e3d17` |
| 328 | BSD 猜想 | [`ClosureErVfProducerRun`](lean/Conjectures/Bsd/ClosureErVfProducerRun.lean) | 117 | 1 | `430497f67` |
| 329 | BSD 猜想 | [`BridgeUpperRankUpperRational`](lean/Conjectures/Bsd/BridgeUpperRankUpperRational.lean) | 117 | 6 | `3d2372385` |
| 330 | 哥德巴赫 | [`SynthB48BalasubramanianHoheiselUnifiedWindowGate`](lean/Conjectures/Goldbach/SynthB48BalasubramanianHoheiselUnifiedWindowGate.lean) | 116 | 0 | `43cd6b3a2` |
| 331 | MOLS(10) | [`S4BcReindexingBridge`](lean/Conjectures/MolsTen/S4BcReindexingBridge.lean) | 116 | 0 | `399b7e44e` |
| 332 | 中心手稿 | [`CuspSquareCoefficients`](lean/Conjectures/CenterManuscripts/CuspSquareCoefficients.lean) | 116 | 0 | `d02ddb810` |
| 333 | 函数域整体朗兰兹互反律与函子性 | [`HorizontalNilpotentComponentExclusion`](lean/Conjectures/LanglandsBridges/HorizontalNilpotentComponentExclusion.lean) | 116 | 0 | `7ce7a5dae` |
| 334 | MOLS(10) | [`S4Order4LatinDichotomy`](lean/Conjectures/MolsTen/S4Order4LatinDichotomy.lean) | 115 | 0 | `bca427a00` |
| 335 | 3n+1（考拉兹）猜想 | [`ArcSquareFrequency`](lean/Conjectures/Collatz/ArcSquareFrequency.lean) | 114 | 0 | `0da34c6b3` |
| 336 | 哥德巴赫 | [`AsymptoticSieveRoughDivisorFactorProfile`](lean/Conjectures/Goldbach/AsymptoticSieveRoughDivisorFactorProfile.lean) | 113 | 0 | `e436988e3` |
| 337 | MOLS(10) | [`UuBranchEliminator`](lean/Conjectures/MolsTen/UuBranchEliminator.lean) | 112 | 3 | `65e15fd86` |
| 338 | 3n+1（考拉兹）猜想 | [`ArcCeilingCount`](lean/Conjectures/Collatz/ArcCeilingCount.lean) | 112 | 0 | `e4676f226` |
| 339 | 函数域整体朗兰兹互反律与函子性 | [`IteratedPureStepGradedRetract`](lean/Conjectures/LanglandsBridges/IteratedPureStepGradedRetract.lean) | 111 | 0 | `229fdb006` |
| 340 | BSD 猜想 | [`ClosureLabelDoobPredictableQvApi`](lean/Conjectures/Bsd/ClosureLabelDoobPredictableQvApi.lean) | 109 | 3 | `d5cea7adc` |
| 341 | BSD 猜想 | [`ClosureHwLegalStepPlanckOscillatorMalusDiagonalCharge`](lean/Conjectures/Bsd/ClosureHwLegalStepPlanckOscillatorMalusDiagonalCharge.lean) | 109 | 0 | `c409a6e8f` |
| 342 | 哥德巴赫 | [`ExploreB47SumVsDifferenceEnergyExactIdentity`](lean/Conjectures/Goldbach/ExploreB47SumVsDifferenceEnergyExactIdentity.lean) | 108 | 0 | `d11082087` |
| 343 | 斯坦纳系 S(4,5,21) | [`HeptadecadMapleResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HeptadecadMapleResidualCertificate.lean) | 108 | 0 | `7d6f01134` |
| 344 | 广义拉马努金猜想 | [`UniformCuspSupport`](lean/Conjectures/GeneralizedRamanujan/UniformCuspSupport.lean) | 108 | 1 | `eddb28da8` |
| 345 | 函数域整体朗兰兹互反律与函子性 | [`DanusClockShiftCentralizer`](lean/Conjectures/LanglandsBridges/DanusClockShiftCentralizer.lean) | 108 | 0 | `738e7ba89` |
| 346 | MOLS(10) | [`S4CyclicVxExclusion`](lean/Conjectures/MolsTen/S4CyclicVxExclusion.lean) | 107 | 0 | `227e382aa` |
| 347 | MOLS(10) | [`S4UnmarkedLevelTwoFar`](lean/Conjectures/MolsTen/S4UnmarkedLevelTwoFar.lean) | 107 | 0 | `4e7604514` |
| 348 | BSD 猜想 | [`ClosureBook2PageTransportTheory`](lean/Conjectures/Bsd/ClosureBook2PageTransportTheory.lean) | 107 | 1 | `2441023bd` |
| 349 | 函数域整体朗兰兹互反律与函子性 | [`ValuationSeparation`](lean/Conjectures/LanglandsBridges/ValuationSeparation.lean) | 107 | 0 | `77166249b` |
| 350 | 3n+1（考拉兹）猜想 | [`ArcAssembly`](lean/Conjectures/Collatz/ArcAssembly.lean) | 105 | 0 | `438f348b0` |
| 351 | 函数域整体朗兰兹互反律与函子性 | [`GysinOriginScalarCoaction`](lean/Conjectures/LanglandsBridges/GysinOriginScalarCoaction.lean) | 105 | 0 | `f4b7b3ec1` |
| 352 | 函数域整体朗兰兹互反律与函子性 | [`E7DisjointPairSimultaneousReturns`](lean/Conjectures/LanglandsBridges/E7DisjointPairSimultaneousReturns.lean) | 105 | 0 | `5a22f646f` |
| 353 | BSD 猜想 | [`ClosureLabelEmVariationalApi`](lean/Conjectures/Bsd/ClosureLabelEmVariationalApi.lean) | 104 | 3 | `4f3f96b56` |
| 354 | 函数域整体朗兰兹互反律与函子性 | [`FrobeniusJoinComponents`](lean/Conjectures/LanglandsBridges/FrobeniusJoinComponents.lean) | 104 | 0 | `417a993d7` |
| 355 | Erdős 问题 | [`Hgt2ParallelLabels`](lean/Conjectures/Erdos/Hgt2ParallelLabels.lean) | 103 | 0 | `57ad94911` |
| 356 | 哥德巴赫 | [`Cond2SubsetVariance`](lean/Conjectures/Goldbach/Cond2SubsetVariance.lean) | 103 | 0 | `df71226fe` |
| 357 | 哥德巴赫 | [`BlueHeckeFiberLongCertificate`](lean/Conjectures/Goldbach/BlueHeckeFiberLongCertificate.lean) | 103 | 0 | `5d901f5da` |
| 358 | 函数域整体朗兰兹互反律与函子性 | [`TypeAProjectiveCommutant`](lean/Conjectures/LanglandsBridges/TypeAProjectiveCommutant.lean) | 103 | 0 | `84fb205ac` |
| 359 | 函数域整体朗兰兹互反律与函子性 | [`DeterminantTensorRetract`](lean/Conjectures/LanglandsBridges/DeterminantTensorRetract.lean) | 102 | 0 | `beb754b16` |
| 360 | 函数域整体朗兰兹互反律与函子性 | [`DanusOrthogonalCuspSection`](lean/Conjectures/LanglandsBridges/DanusOrthogonalCuspSection.lean) | 102 | 0 | `4f306da66` |
| 361 | 函数域整体朗兰兹互反律与函子性 | [`DanusMiddleFlagBranchCount`](lean/Conjectures/LanglandsBridges/DanusMiddleFlagBranchCount.lean) | 102 | 0 | `21aea8efa` |
| 362 | 哥德巴赫 | [`RoughFifthComplementMinfacBand`](lean/Conjectures/Goldbach/RoughFifthComplementMinfacBand.lean) | 102 | 0 | `fb99b9743` |
| 363 | 斯坦纳系 S(4,5,21) | [`HenicosadAmberResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HenicosadAmberResidualCertificate.lean) | 101 | 0 | `c1775f6e4` |
| 364 | 刘济豪 liuxiv 论文形式化 | [`Oai158RestrictedJordan`](lean/Conjectures/Liuxiv/Oai158RestrictedJordan.lean) | 100 | 0 | `14894954e` |
| 365 | 斯坦纳系 S(4,5,21) | [`HexadPairedExclusionCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/HexadPairedExclusionCertificate.lean) | 100 | 0 | `71d365057` |
| 366 | 函数域整体朗兰兹互反律与函子性 | [`LatticeTestSpan`](lean/Conjectures/LanglandsBridges/LatticeTestSpan.lean) | 100 | 0 | `0994f4aee` |
| 367 | BSD 猜想 | [`LowerP277C06StageGlue`](lean/Conjectures/Bsd/LowerP277C06StageGlue.lean) | 99 | 3 | `3ccbca8d1` |
| 368 | 3n+1（考拉兹）猜想 | [`ImageFirstHitPhase`](lean/Conjectures/Collatz/ImageFirstHitPhase.lean) | 99 | 0 | `99b2689c9` |
| 369 | 函数域整体朗兰兹互反律与函子性 | [`InertMiddleUnipotentFibres`](lean/Conjectures/LanglandsBridges/InertMiddleUnipotentFibres.lean) | 99 | 0 | `8fca26706` |
| 370 | BSD 猜想 | [`PortLeadingExistenceOfLfunctionOrderNumberField`](lean/Conjectures/Bsd/PortLeadingExistenceOfLfunctionOrderNumberField.lean) | 98 | 0 | `0a16483cc` |
| 371 | 哥德巴赫 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` |
| 372 | 哥德巴赫 | [`SynthFreiman3k4VsAdditiveEnergyDichotomy`](lean/Conjectures/Goldbach/SynthFreiman3k4VsAdditiveEnergyDichotomy.lean) | 97 | 0 | `815eb2ec2` |
| 373 | Erdős 问题 | [`E66IntervalExceptionBudget`](lean/Conjectures/Erdos/E66IntervalExceptionBudget.lean) | 97 | 0 | `c2b71de37` |
| 374 | MOLS(10) | [`S4IndexedFarTraceLaw`](lean/Conjectures/MolsTen/S4IndexedFarTraceLaw.lean) | 97 | 0 | `ee4efb967` |
| 375 | BSD 猜想 | [`ClosureLabelBranchingProcessApi`](lean/Conjectures/Bsd/ClosureLabelBranchingProcessApi.lean) | 97 | 3 | `1e03865a8` |
| 376 | 函数域整体朗兰兹互反律与函子性 | [`SquareCriticalHyperplaneUniformVanishing`](lean/Conjectures/LanglandsBridges/SquareCriticalHyperplaneUniformVanishing.lean) | 97 | 0 | `69d1933da` |
| 377 | 函数域整体朗兰兹互反律与函子性 | [`DanusContactOpenCoordinate`](lean/Conjectures/LanglandsBridges/DanusContactOpenCoordinate.lean) | 97 | 0 | `e85349632` |
| 378 | 哥德巴赫 | [`SieveParityU4BeurlingComplementExclusion`](lean/Conjectures/Goldbach/SieveParityU4BeurlingComplementExclusion.lean) | 97 | 0 | `3767509e2` |
| 379 | 哥德巴赫 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` |
| 380 | 刘济豪 liuxiv 论文形式化 | [`SignedWeylScatteringCocycle`](lean/Conjectures/Liuxiv/SignedWeylScatteringCocycle.lean) | 96 | 0 | `8b29a463d` |
| 381 | 正方形有理距离点问题 | [`FiveSecondStep`](lean/Conjectures/RationalDistanceSquare/FiveSecondStep.lean) | 96 | 0 | `62e137b75` |
| 382 | 哥德巴赫 | [`SynthSingularSeriesUpperBoundViaPrimorialLoglog`](lean/Conjectures/Goldbach/SynthSingularSeriesUpperBoundViaPrimorialLoglog.lean) | 95 | 0 | `0cc7226e3` |
| 383 | 哥德巴赫 | [`Cond2MarkedTail`](lean/Conjectures/Goldbach/Cond2MarkedTail.lean) | 95 | 0 | `db2bc01ba` |
| 384 | 哥德巴赫 | [`RoughS0HalfEnergyZeroConvolutionAdversaryCore`](lean/Conjectures/Goldbach/RoughS0HalfEnergyZeroConvolutionAdversaryCore.lean) | 95 | 0 | `517894d4a` |
| 385 | 经典论文开放问题 | [`MarkelDistinctProductOnePairCountEvenGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctProductOnePairCountEvenGeSix.lean) | 95 | 0 | `abb21a0d8` |
| 386 | 斯坦纳系 S(4,5,21) | [`QuadStepModeComplementResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/QuadStepModeComplementResidualCertificate.lean) | 95 | 0 | `3c1ad9ad8` |
| 387 | 函数域整体朗兰兹互反律与函子性 | [`DanusF4FlagChartOverlap`](lean/Conjectures/LanglandsBridges/DanusF4FlagChartOverlap.lean) | 95 | 0 | `41f35d291` |
| 388 | Elliott–Halberstam 矩方法前沿 | [`YounglogfreeConductors`](lean/Conjectures/EhMomentFrontier/YounglogfreeConductors.lean) | 95 | 0 | `63c4af1e5` |
| 389 | 哥德巴赫 | [`PortWangSquarefreeOccupationFactorialCount`](lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) | 94 | 0 | `4b7de3ff8` |
| 390 | Erdős 问题 | [`Hgt2LayerKraft`](lean/Conjectures/Erdos/Hgt2LayerKraft.lean) | 94 | 0 | `08646babc` |
| 391 | BSD 猜想 | [`ClosureVmarkCopairApi`](lean/Conjectures/Bsd/ClosureVmarkCopairApi.lean) | 94 | 1 | `100c43021` |
| 392 | 函数域整体朗兰兹互反律与函子性 | [`DanusAdjointE7DominantInterval`](lean/Conjectures/LanglandsBridges/DanusAdjointE7DominantInterval.lean) | 94 | 0 | `78041410c` |
| 393 | BSD 猜想 | [`LowerWavebMixSupportAlignV2`](lean/Conjectures/Bsd/LowerWavebMixSupportAlignV2.lean) | 93 | 1 | `d7beb04f4` |
| 394 | 斯坦纳系 S(4,5,21) | [`NamedQuintupleCrossAnchorCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/NamedQuintupleCrossAnchorCertificate.lean) | 93 | 0 | `0b6323143` |
| 395 | BSD 猜想 | [`WaveeP347ChartFoldReflDelta`](lean/Conjectures/Bsd/WaveeP347ChartFoldReflDelta.lean) | 92 | 4 | `b34df49e5` |
| 396 | 函数域整体朗兰兹互反律与函子性 | [`DanusMinusculeHeightPlane`](lean/Conjectures/LanglandsBridges/DanusMinusculeHeightPlane.lean) | 92 | 0 | `e6b0036d4` |
| 397 | EDGE-Public 项目群 | [`HcCompoundMinorUltrametricBound`](lean/Conjectures/EdgePublic/HcCompoundMinorUltrametricBound.lean) | 92 | 0 | `e8af30276` |
| 398 | BSD 猜想 | [`PortWeakLeadingShaNumberField`](lean/Conjectures/Bsd/PortWeakLeadingShaNumberField.lean) | 91 | 0 | `5ba3e368d` |
| 399 | Elliott–Halberstam 矩方法前沿 | [`YounglogfreeMainAssembly`](lean/Conjectures/EhMomentFrontier/YounglogfreeMainAssembly.lean) | 91 | 0 | `ad64a9c3f` |
| 400 | 哥德巴赫 | [`SynthShiftedPrimeRichertKuhnGoldbachP2Density`](lean/Conjectures/Goldbach/SynthShiftedPrimeRichertKuhnGoldbachP2Density.lean) | 90 | 0 | `e8b5b5e70` |
| 401 | BSD 猜想 | [`ClosureRcSqSweepEuler`](lean/Conjectures/Bsd/ClosureRcSqSweepEuler.lean) | 90 | 1 | `fbbc16f62` |
| 402 | MOLS(10) | [`ThirdTwentyThirdSixtyFirstMomentSixPairRigidityCertificate`](lean/Conjectures/MolsTen/ThirdTwentyThirdSixtyFirstMomentSixPairRigidityCertificate.lean) | 90 | 0 | `595981e2f` |
| 403 | 斯坦纳系 S(4,5,21) | [`FiveAvoidanceEvenResidualSqueezeCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/FiveAvoidanceEvenResidualSqueezeCertificate.lean) | 89 | 0 | `78af79518` |
| 404 | 广义拉马努金猜想 | [`ProfiniteDegreeNormalization`](lean/Conjectures/GeneralizedRamanujan/ProfiniteDegreeNormalization.lean) | 89 | 0 | `0957e6c59` |
| 405 | 函数域整体朗兰兹互反律与函子性 | [`DanusPeriodicBlockPrefix`](lean/Conjectures/LanglandsBridges/DanusPeriodicBlockPrefix.lean) | 89 | 0 | `8d54e6eec` |
| 406 | 函数域整体朗兰兹互反律与函子性 | [`DanusRibbonLeadingWeight`](lean/Conjectures/LanglandsBridges/DanusRibbonLeadingWeight.lean) | 89 | 0 | `354c81e0a` |
| 407 | 哥德巴赫 | [`CenteredTriangleVonmangoldtExpansion`](lean/Conjectures/Goldbach/CenteredTriangleVonmangoldtExpansion.lean) | 89 | 0 | `1bafad896` |
| 408 | 正方形有理距离点问题 | [`EdgeIntegralQuartic`](lean/Conjectures/RationalDistanceSquare/EdgeIntegralQuartic.lean) | 89 | 0 | `4d9f80be0` |
| 409 | 正方形有理距离点问题 | [`EdgeSquareClass`](lean/Conjectures/RationalDistanceSquare/EdgeSquareClass.lean) | 89 | 0 | `8d75b177b` |
| 410 | Erdős 问题 | [`Hgt2MarkedDerivative`](lean/Conjectures/Erdos/Hgt2MarkedDerivative.lean) | 88 | 0 | `f842fa5a8` |
| 411 | BSD 猜想 | [`ClosureErBalletPerformanceOfRun`](lean/Conjectures/Bsd/ClosureErBalletPerformanceOfRun.lean) | 88 | 1 | `be13c3972` |
| 412 | 经典论文开放问题 | [`MarkelDistinctNonInvolutionCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctNonInvolutionCountOddGeThree.lean) | 88 | 0 | `3b35541f4` |
| 413 | 函数域整体朗兰兹互反律与函子性 | [`DanusOrbitGluingSupport`](lean/Conjectures/LanglandsBridges/DanusOrbitGluingSupport.lean) | 88 | 0 | `22a325364` |
| 414 | 函数域整体朗兰兹互反律与函子性 | [`DanusPermutationAugmentationSimple`](lean/Conjectures/LanglandsBridges/DanusPermutationAugmentationSimple.lean) | 88 | 0 | `8d4db59ad` |
| 415 | 函数域整体朗兰兹互反律与函子性 | [`DanusPoleJetAnnihilator`](lean/Conjectures/LanglandsBridges/DanusPoleJetAnnihilator.lean) | 87 | 0 | `510cebed7` |
| 416 | 哥德巴赫 | [`PortRestoreSmallPrimeChains`](lean/Conjectures/Goldbach/PortRestoreSmallPrimeChains.lean) | 86 | 0 | `00253619b` |
| 417 | 哥德巴赫 | [`JointshiftRoughFactorCount`](lean/Conjectures/Goldbach/JointshiftRoughFactorCount.lean) | 86 | 0 | `27923c637` |
| 418 | 函数域整体朗兰兹互反律与函子性 | [`DanusE6IntermediateCoroots`](lean/Conjectures/LanglandsBridges/DanusE6IntermediateCoroots.lean) | 86 | 0 | `3792008ef` |
| 419 | BSD 猜想 | [`ClosureShaActivationTheory`](lean/Conjectures/Bsd/ClosureShaActivationTheory.lean) | 85 | 1 | `f5fe3f60d` |
| 420 | 哥德巴赫 | [`AtgBoundedVaughanTransfer`](lean/Conjectures/Goldbach/AtgBoundedVaughanTransfer.lean) | 85 | 1 | `3d8790e98` |
| 421 | 经典论文开放问题 | [`MarkelDistinctNonidentityCountOddGeFive`](lean/Conjectures/PaperProblems/MarkelDistinctNonidentityCountOddGeFive.lean) | 85 | 0 | `536750398` |
| 422 | 斯坦纳系 S(4,5,21) | [`QuadModeMixedResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/QuadModeMixedResidualCertificate.lean) | 85 | 0 | `1e93e0a25` |
| 423 | 广义拉马努金猜想 | [`AdmissibleCommutant`](lean/Conjectures/GeneralizedRamanujan/AdmissibleCommutant.lean) | 85 | 1 | `9116a9d74` |
| 424 | 哥德巴赫 | [`Sparsej4CyclicEnergy`](lean/Conjectures/Goldbach/Sparsej4CyclicEnergy.lean) | 85 | 0 | `61579c671` |
| 425 | 哥德巴赫 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` |
| 426 | 哥德巴赫 | [`SynthErdosRenyiVsGoldbachDensitySieveFloor`](lean/Conjectures/Goldbach/SynthErdosRenyiVsGoldbachDensitySieveFloor.lean) | 84 | 0 | `845e0ce4c` |
| 427 | BSD 猜想 | [`ClosureMegaEndpointSlope`](lean/Conjectures/Bsd/ClosureMegaEndpointSlope.lean) | 84 | 1 | `593742a1f` |
| 428 | BSD 猜想 | [`ClosureHwGaussianStripRewardClipcov`](lean/Conjectures/Bsd/ClosureHwGaussianStripRewardClipcov.lean) | 84 | 2 | `47a1c91c7` |
| 429 | 广义拉马努金猜想 | [`CentralWeilIntertwiner`](lean/Conjectures/GeneralizedRamanujan/CentralWeilIntertwiner.lean) | 84 | 2 | `3e9201749` |
| 430 | Caccetta–Häggkvist 猜想 | [`ForcedReturnDichotomy`](lean/Conjectures/CaccettaHaggkvist/ForcedReturnDichotomy.lean) | 84 | 0 | `35dfdb000` |
| 431 | 函数域整体朗兰兹互反律与函子性 | [`DanusExcursionWeightedTranspose`](lean/Conjectures/LanglandsBridges/DanusExcursionWeightedTranspose.lean) | 84 | 0 | `01452d324` |
| 432 | 哥德巴赫 | [`SynthRamanujanSumEulerProductSingularSeries`](lean/Conjectures/Goldbach/SynthRamanujanSumEulerProductSingularSeries.lean) | 83 | 0 | `4fc7cf224` |
| 433 | BSD 猜想 | [`PortLeadingShaNumberFieldReal`](lean/Conjectures/Bsd/PortLeadingShaNumberFieldReal.lean) | 83 | 0 | `20ed858af` |
| 434 | 函数域整体朗兰兹互反律与函子性 | [`MixedPositionClosedRecovery`](lean/Conjectures/LanglandsBridges/MixedPositionClosedRecovery.lean) | 83 | 0 | `4ea1b0bc2` |
| 435 | 函数域整体朗兰兹互反律与函子性 | [`DanusPositiveGysinDefect`](lean/Conjectures/LanglandsBridges/DanusPositiveGysinDefect.lean) | 83 | 0 | `1eaad72f1` |
| 436 | 5-流猜想 | [`PortOddnessSixCyclicEightOfSix`](lean/Conjectures/FiveFlow/PortOddnessSixCyclicEightOfSix.lean) | 82 | 0 | `eb2ea6caa` |
| 437 | 哥德巴赫 | [`Cond2RowPaths`](lean/Conjectures/Goldbach/Cond2RowPaths.lean) | 81 | 0 | `18d393985` |
| 438 | 广义拉马努金猜想 | [`AffineValuationClassification`](lean/Conjectures/GeneralizedRamanujan/AffineValuationClassification.lean) | 81 | 0 | `aef8cf9fc` |
| 439 | 函数域整体朗兰兹互反律与函子性 | [`GoldmanVerticalRank`](lean/Conjectures/LanglandsBridges/GoldmanVerticalRank.lean) | 81 | 0 | `c8651d2e3` |
| 440 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicPrincipalParts`](lean/Conjectures/LanglandsBridges/DanusCubicPrincipalParts.lean) | 81 | 0 | `707a27ad5` |
| 441 | 函数域整体朗兰兹互反律与函子性 | [`DanusFiniteWeilExtension`](lean/Conjectures/LanglandsBridges/DanusFiniteWeilExtension.lean) | 80 | 0 | `b03c4aad3` |
| 442 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicCentroidCommutation`](lean/Conjectures/LanglandsBridges/DanusCubicCentroidCommutation.lean) | 80 | 0 | `27786c487` |
| 443 | 经典论文开放问题 | [`MarkelDistinctOrderNeTwoCountOddGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctOrderNeTwoCountOddGeThree.lean) | 79 | 0 | `75b9fd141` |
| 444 | EDGE-Public 项目群 | [`TothReturnEnergyAbsorption`](lean/Conjectures/EdgePublic/TothReturnEnergyAbsorption.lean) | 79 | 0 | `ec4c6dcb6` |
| 445 | 斯坦纳系 S(4,5,21) | [`BlockProfile`](lean/Conjectures/SteinerFourFiveTwentyOne/BlockProfile.lean) | 79 | 0 | `50f836467` |
| 446 | 函数域整体朗兰兹互反律与函子性 | [`DanusLogarithmicGaugeElimination`](lean/Conjectures/LanglandsBridges/DanusLogarithmicGaugeElimination.lean) | 79 | 0 | `d485fb3b7` |
| 447 | 函数域整体朗兰兹互反律与函子性 | [`DanusOrderedMonicExpansion`](lean/Conjectures/LanglandsBridges/DanusOrderedMonicExpansion.lean) | 79 | 0 | `92796e858` |
| 448 | BSD 猜想 | [`ClosureC13Stage`](lean/Conjectures/Bsd/ClosureC13Stage.lean) | 78 | 1 | `1efb20be8` |
| 449 | 中心手稿 | [`SexticNormObstruction`](lean/Conjectures/CenterManuscripts/SexticNormObstruction.lean) | 78 | 0 | `7a3ce8769` |
| 450 | 哥德巴赫 | [`AtgGramCorrection`](lean/Conjectures/Goldbach/AtgGramCorrection.lean) | 78 | 0 | `3b3c89a50` |
| 451 | BSD 猜想 | [`WaveeP347OrientationAlign`](lean/Conjectures/Bsd/WaveeP347OrientationAlign.lean) | 78 | 4 | `03ab7ccda` |
| 452 | 中心手稿 | [`HqqContactDivisibility`](lean/Conjectures/CenterManuscripts/HqqContactDivisibility.lean) | 78 | 0 | `7ba3299af` |
| 453 | 斯坦纳系 S(4,5,21) | [`TripleResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/TripleResidualCertificate.lean) | 78 | 0 | `2352429fe` |
| 454 | 函数域整体朗兰兹互反律与函子性 | [`E7MovingCartanLineOccurrence`](lean/Conjectures/LanglandsBridges/E7MovingCartanLineOccurrence.lean) | 78 | 0 | `0e60f0bb2` |
| 455 | 函数域整体朗兰兹互反律与函子性 | [`DanusBalancedCubicMonomials`](lean/Conjectures/LanglandsBridges/DanusBalancedCubicMonomials.lean) | 78 | 0 | `63070db82` |
| 456 | 函数域整体朗兰兹互反律与函子性 | [`DanusDihedralHyperspecialTwist`](lean/Conjectures/LanglandsBridges/DanusDihedralHyperspecialTwist.lean) | 78 | 0 | `7d78cc817` |
| 457 | 函数域整体朗兰兹互反律与函子性 | [`DanusComplementaryAxisWords`](lean/Conjectures/LanglandsBridges/DanusComplementaryAxisWords.lean) | 78 | 0 | `0a7dc8b09` |
| 458 | 正方形有理距离点问题 | [`BalancedPowers`](lean/Conjectures/RationalDistanceSquare/BalancedPowers.lean) | 78 | 0 | `80e2ada82` |
| 459 | 中心手稿 | [`IntegralChartPoleWitness`](lean/Conjectures/CenterManuscripts/IntegralChartPoleWitness.lean) | 77 | 0 | `a6c294c99` |
| 460 | 哥德巴赫 | [`AtgSpikeDirection`](lean/Conjectures/Goldbach/AtgSpikeDirection.lean) | 77 | 0 | `b19e629d8` |
| 461 | BSD 猜想 | [`ShaAvStarValComapTpow`](lean/Conjectures/Bsd/ShaAvStarValComapTpow.lean) | 77 | 4 | `bb49c7207` |
| 462 | 哥德巴赫 | [`ExploreGoldbachRepresentationSupportFromL2Energy`](lean/Conjectures/Goldbach/ExploreGoldbachRepresentationSupportFromL2Energy.lean) | 76 | 0 | `68f83b1e9` |
| 463 | 中心手稿 | [`PrimeProductFactors`](lean/Conjectures/CenterManuscripts/PrimeProductFactors.lean) | 76 | 0 | `da20242e2` |
| 464 | MOLS(10) | [`EventownBound`](lean/Conjectures/MolsTen/EventownBound.lean) | 76 | 0 | `fc3030ba9` |
| 465 | BSD 猜想 | [`ClosureLabelMm1BirthDeathApi`](lean/Conjectures/Bsd/ClosureLabelMm1BirthDeathApi.lean) | 76 | 3 | `f4d630877` |
| 466 | BSD 猜想 | [`ClosureLabelEntropyRateMarkovApi`](lean/Conjectures/Bsd/ClosureLabelEntropyRateMarkovApi.lean) | 76 | 3 | `9312e7de3` |
| 467 | 哥德巴赫 | [`RoughShiftSidonOverlapBound`](lean/Conjectures/Goldbach/RoughShiftSidonOverlapBound.lean) | 76 | 0 | `fe93fb84b` |
| 468 | MOLS(10) | [`CobaltWillowCertificate`](lean/Conjectures/MolsTen/CobaltWillowCertificate.lean) | 76 | 0 | `51e9f2865` |
| 469 | BSD 猜想（反驳） | [`Refute07b41162db335725683e28cb`](lean/Conjectures/Cuts/Refute07b41162db335725683e28cb.lean) | 75 | 1 | `7cffbc64a` |
| 470 | 哥德巴赫 | [`AtgRoughPrimePowers`](lean/Conjectures/Goldbach/AtgRoughPrimePowers.lean) | 75 | 0 | `5d2b8e4c7` |
| 471 | MOLS(10) | [`IndigoPavilionCertificate`](lean/Conjectures/MolsTen/IndigoPavilionCertificate.lean) | 75 | 0 | `4b4886b5c` |
| 472 | 函数域整体朗兰兹互反律与函子性 | [`DanusConnectedFramingOrbit`](lean/Conjectures/LanglandsBridges/DanusConnectedFramingOrbit.lean) | 75 | 0 | `0777dd625` |
| 473 | 正方形有理距离点问题 | [`FourSupport`](lean/Conjectures/RationalDistanceSquare/FourSupport.lean) | 75 | 0 | `6d36a9efd` |
| 474 | BSD 猜想 | [`ClosureHwLegalNoUniformCostDeltaRatio`](lean/Conjectures/Bsd/ClosureHwLegalNoUniformCostDeltaRatio.lean) | 74 | 4 | `16d46f3e1` |
| 475 | 函数域整体朗兰兹互反律与函子性 | [`DanusInverseWeightsCubeGap`](lean/Conjectures/LanglandsBridges/DanusInverseWeightsCubeGap.lean) | 74 | 0 | `b300b558e` |
| 476 | BSD 猜想 | [`PortRankBoundsShaRational`](lean/Conjectures/Bsd/PortRankBoundsShaRational.lean) | 73 | 0 | `fac6d3b8c` |
| 477 | MOLS(10) | [`TwentiethTwentyFourthMomentTwoPairFiberRigidityCertificate`](lean/Conjectures/MolsTen/TwentiethTwentyFourthMomentTwoPairFiberRigidityCertificate.lean) | 73 | 0 | `8d05b043b` |
| 478 | 函数域整体朗兰兹互反律与函子性 | [`DanusSiteCochainBasisLifts`](lean/Conjectures/LanglandsBridges/DanusSiteCochainBasisLifts.lean) | 73 | 0 | `d967b4ea5` |
| 479 | 哥德巴赫 | [`ExplorepEZeroHeightCosine`](lean/Conjectures/Goldbach/ExplorepEZeroHeightCosine.lean) | 72 | 0 | `0fafbad80` |
| 480 | 哥德巴赫 | [`RedMixedMissRigidity`](lean/Conjectures/Goldbach/RedMixedMissRigidity.lean) | 72 | 1 | `28aeaf929` |
| 481 | 哥德巴赫 | [`AllqMainAssembly`](lean/Conjectures/Goldbach/AllqMainAssembly.lean) | 72 | 0 | `b8c67c332` |
| 482 | BSD 猜想 | [`ClosureErParticlePin`](lean/Conjectures/Bsd/ClosureErParticlePin.lean) | 71 | 1 | `4cb5d7d3d` |
| 483 | 函数域整体朗兰兹互反律与函子性 | [`DanusHistoryCoordinateFibres`](lean/Conjectures/LanglandsBridges/DanusHistoryCoordinateFibres.lean) | 71 | 0 | `8abf9366c` |
| 484 | 函数域整体朗兰兹互反律与函子性 | [`DanusNegativeFlagBlocks`](lean/Conjectures/LanglandsBridges/DanusNegativeFlagBlocks.lean) | 71 | 0 | `4d0d7b363` |
| 485 | 哥德巴赫 | [`SynthConreyKvMajorArcErrorDomination`](lean/Conjectures/Goldbach/SynthConreyKvMajorArcErrorDomination.lean) | 70 | 0 | `0beda7995` |
| 486 | Erdős 问题 | [`E66PeriodicMeshBoundaryIncrement`](lean/Conjectures/Erdos/E66PeriodicMeshBoundaryIncrement.lean) | 70 | 0 | `a432d96a1` |
| 487 | BSD 猜想 | [`LowerP277C07CrossingTheory`](lean/Conjectures/Bsd/LowerP277C07CrossingTheory.lean) | 69 | 3 | `6afd64a15` |
| 488 | MOLS(10) | [`LatinRectangleLastRow`](lean/Conjectures/MolsTen/LatinRectangleLastRow.lean) | 69 | 0 | `4169dec47` |
| 489 | 斯坦纳系 S(4,5,21) | [`IrregularPair`](lean/Conjectures/SteinerFourFiveTwentyOne/IrregularPair.lean) | 69 | 0 | `afe041d75` |
| 490 | 正方形有理距离点问题 | [`FoldPlane`](lean/Conjectures/RationalDistanceSquare/FoldPlane.lean) | 69 | 0 | `2ebf6ffb6` |
| 491 | 哥德巴赫 | [`BsdClosureRadcomSeedC08`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC08.lean) | 68 | 0 | `7b33c9c13` |
| 492 | 广义拉马努金猜想 | [`TupleGlobalConjugacy`](lean/Conjectures/GeneralizedRamanujan/TupleGlobalConjugacy.lean) | 68 | 0 | `4e21c54a2` |
| 493 | 函数域整体朗兰兹互反律与函子性 | [`DanusChevalleyWeightedAdjoint`](lean/Conjectures/LanglandsBridges/DanusChevalleyWeightedAdjoint.lean) | 68 | 0 | `8e50b3ead` |
| 494 | 函数域整体朗兰兹互反律与函子性 | [`DanusHermitianMiddleFrame`](lean/Conjectures/LanglandsBridges/DanusHermitianMiddleFrame.lean) | 68 | 0 | `dc7cf39ef` |
| 495 | 哥德巴赫 | [`Cond2WeightedVolume`](lean/Conjectures/Goldbach/Cond2WeightedVolume.lean) | 66 | 0 | `3572e5b62` |
| 496 | MOLS(10) | [`EighteenthTwentySecondMomentTwoPairFiberRigidityCertificate`](lean/Conjectures/MolsTen/EighteenthTwentySecondMomentTwoPairFiberRigidityCertificate.lean) | 66 | 0 | `04a0f552e` |
| 497 | EDGE-Public 项目群 | [`HcFiltrationCoordinateCharacterization`](lean/Conjectures/EdgePublic/HcFiltrationCoordinateCharacterization.lean) | 66 | 0 | `d03838689` |
| 498 | 函数域整体朗兰兹互反律与函子性 | [`DanusCentralAxisCharacterProjector`](lean/Conjectures/LanglandsBridges/DanusCentralAxisCharacterProjector.lean) | 66 | 0 | `9805f930c` |
| 499 | BSD 猜想 | [`ClosureHwWinRearEnergyConvex`](lean/Conjectures/Bsd/ClosureHwWinRearEnergyConvex.lean) | 65 | 1 | `2f77f5d12` |
| 500 | 函数域整体朗兰兹互反律与函子性 | [`DanusE8FourthPowerSlice`](lean/Conjectures/LanglandsBridges/DanusE8FourthPowerSlice.lean) | 65 | 0 | `72f12fe9d` |
| 501 | 哥德巴赫 | [`B33LargeMarkerCofactorExclusion`](lean/Conjectures/Goldbach/B33LargeMarkerCofactorExclusion.lean) | 65 | 0 | `88fab1cc7` |
| 502 | 正方形有理距离点问题 | [`ParityProfile`](lean/Conjectures/RationalDistanceSquare/ParityProfile.lean) | 65 | 0 | `a2fec17fa` |
| 503 | BSD 猜想 | [`ClosureC08CoreTrTrV2`](lean/Conjectures/Bsd/ClosureC08CoreTrTrV2.lean) | 64 | 2 | `9b75f7d2b` |
| 504 | BSD 猜想 | [`ShaAvMxP281GlueMxTheory`](lean/Conjectures/Bsd/ShaAvMxP281GlueMxTheory.lean) | 64 | 4 | `71f6a21b4` |
| 505 | 广义拉马努金猜想 | [`StandardDegreeRestoration`](lean/Conjectures/GeneralizedRamanujan/StandardDegreeRestoration.lean) | 64 | 1 | `054412847` |
| 506 | 函数域整体朗兰兹互反律与函子性 | [`DanusContinuedResidueImage`](lean/Conjectures/LanglandsBridges/DanusContinuedResidueImage.lean) | 64 | 0 | `5026cd67d` |
| 507 | 正方形有理距离点问题 | [`CornerContent`](lean/Conjectures/RationalDistanceSquare/CornerContent.lean) | 64 | 0 | `c2fb0d1de` |
| 508 | BSD 猜想 | [`ClosureC08CoreTrMulV2`](lean/Conjectures/Bsd/ClosureC08CoreTrMulV2.lean) | 63 | 2 | `1dd4f4e9f` |
| 509 | BSD 猜想 | [`ClosureC08CoreTrSupV2`](lean/Conjectures/Bsd/ClosureC08CoreTrSupV2.lean) | 63 | 2 | `5ae83454a` |
| 510 | MOLS(10) | [`NineteenthTwentyNinthMomentTwoPairRigidityCertificate`](lean/Conjectures/MolsTen/NineteenthTwentyNinthMomentTwoPairRigidityCertificate.lean) | 63 | 0 | `26fae536e` |
| 511 | 函数域整体朗兰兹互反律与函子性 | [`DanusMarkedDivisorFibre`](lean/Conjectures/LanglandsBridges/DanusMarkedDivisorFibre.lean) | 63 | 0 | `4645efba7` |
| 512 | 哥德巴赫 | [`SynthBsgEnergyThresholdToSumsetCoverageDichotomy`](lean/Conjectures/Goldbach/SynthBsgEnergyThresholdToSumsetCoverageDichotomy.lean) | 62 | 0 | `d4f0e59a5` |
| 513 | 哥德巴赫 | [`LiLiuMixedLocalSpectrum`](lean/Conjectures/Goldbach/LiLiuMixedLocalSpectrum.lean) | 62 | 0 | `4f79cd811` |
| 514 | MOLS(10) | [`CloverSlateCertificate`](lean/Conjectures/MolsTen/CloverSlateCertificate.lean) | 62 | 0 | `cd4afe75f` |
| 515 | 函数域整体朗兰兹互反律与函子性 | [`E8SupportedSecondaryNullReplacement`](lean/Conjectures/LanglandsBridges/E8SupportedSecondaryNullReplacement.lean) | 62 | 0 | `003f6975e` |
| 516 | 函数域整体朗兰兹互反律与函子性 | [`DanusAnchorSpectrumGap`](lean/Conjectures/LanglandsBridges/DanusAnchorSpectrumGap.lean) | 62 | 0 | `055e2a736` |
| 517 | 函数域整体朗兰兹互反律与函子性 | [`DanusGradedCyclicReduction`](lean/Conjectures/LanglandsBridges/DanusGradedCyclicReduction.lean) | 62 | 0 | `af1f40ac5` |
| 518 | 函数域整体朗兰兹互反律与函子性 | [`DanusStalkTruncationNilpotence`](lean/Conjectures/LanglandsBridges/DanusStalkTruncationNilpotence.lean) | 62 | 0 | `f65bc2443` |
| 519 | 哥德巴赫 | [`TinyPrimeVoidSmallSummandMinfacProduct`](lean/Conjectures/Goldbach/TinyPrimeVoidSmallSummandMinfacProduct.lean) | 62 | 0 | `c0c3e7064` |
| 520 | BSD 猜想 | [`ShaAvStarMixtureEntry`](lean/Conjectures/Bsd/ShaAvStarMixtureEntry.lean) | 61 | 2 | `e4cadd719` |
| 521 | Caccetta–Häggkvist 猜想 | [`DeletionContactDichotomy`](lean/Conjectures/CaccettaHaggkvist/DeletionContactDichotomy.lean) | 61 | 0 | `9d1e233ab` |
| 522 | 函数域整体朗兰兹互反律与函子性 | [`DanusPrimarySandwich`](lean/Conjectures/LanglandsBridges/DanusPrimarySandwich.lean) | 61 | 0 | `7d6d11259` |
| 523 | 函数域整体朗兰兹互反律与函子性 | [`DanusHomothetyTracePeriods`](lean/Conjectures/LanglandsBridges/DanusHomothetyTracePeriods.lean) | 61 | 0 | `0b17bad69` |
| 524 | BSD 猜想 | [`WavebC15StageAssembly`](lean/Conjectures/Bsd/WavebC15StageAssembly.lean) | 60 | 1 | `169410115` |
| 525 | BSD 猜想 | [`WavebMixHmatOnsetInnerInv`](lean/Conjectures/Bsd/WavebMixHmatOnsetInnerInv.lean) | 60 | 1 | `8ccbf0056` |
| 526 | arXiv 论文开放猜想 | [`EvenBandBlockingPairCountingSkeleton`](lean/Conjectures/ArxivProblems/EvenBandBlockingPairCountingSkeleton.lean) | 60 | 0 | `9e0705844` |
| 527 | BSD 猜想 | [`PortArithmeticRankbound`](lean/Conjectures/Bsd/PortArithmeticRankbound.lean) | 60 | 0 | `833ae3259` |
| 528 | 广义拉马努金猜想 | [`CompactLocalIntegers`](lean/Conjectures/GeneralizedRamanujan/CompactLocalIntegers.lean) | 60 | 1 | `c73adc29a` |
| 529 | 函数域整体朗兰兹互反律与函子性 | [`DanusCorootEnergyKernel`](lean/Conjectures/LanglandsBridges/DanusCorootEnergyKernel.lean) | 60 | 0 | `d8a857b07` |
| 530 | 函数域整体朗兰兹互反律与函子性 | [`DanusAuxiliaryDualBasis`](lean/Conjectures/LanglandsBridges/DanusAuxiliaryDualBasis.lean) | 60 | 0 | `a464c5e2d` |
| 531 | 函数域整体朗兰兹互反律与函子性 | [`DanusPrefixJetRecords`](lean/Conjectures/LanglandsBridges/DanusPrefixJetRecords.lean) | 60 | 0 | `d17b92a0c` |
| 532 | 函数域整体朗兰兹互反律与函子性 | [`DanusStabilizerToralObstruction`](lean/Conjectures/LanglandsBridges/DanusStabilizerToralObstruction.lean) | 60 | 0 | `9acd842b4` |
| 533 | 哥德巴赫 | [`FixedPrimitiveCoprimeRowSeparation`](lean/Conjectures/Goldbach/FixedPrimitiveCoprimeRowSeparation.lean) | 60 | 0 | `a15c57c73` |
| 534 | 哥德巴赫 | [`B13InsideProductGcdWindow`](lean/Conjectures/Goldbach/B13InsideProductGcdWindow.lean) | 60 | 0 | `52ac29925` |
| 535 | BSD 猜想 | [`MapIsoAddatorTotal`](lean/Conjectures/Bsd/MapIsoAddatorTotal.lean) | 59 | 1 | `10a8470ad` |
| 536 | BSD 猜想 | [`LowerP277C07RawThm`](lean/Conjectures/Bsd/LowerP277C07RawThm.lean) | 59 | 1 | `66c728738` |
| 537 | BSD 猜想 | [`ClosureHwEllSeparationSource`](lean/Conjectures/Bsd/ClosureHwEllSeparationSource.lean) | 59 | 2 | `f0856db1d` |
| 538 | PCC/AH 与零点分析 | [`Ig01TailBound`](lean/Conjectures/TriangleLogSaving/Ig01TailBound.lean) | 59 | 0 | `733f72428` |
| 539 | 函数域整体朗兰兹互反律与函子性 | [`DanusWildBlockTrace`](lean/Conjectures/LanglandsBridges/DanusWildBlockTrace.lean) | 59 | 0 | `ecbe84292` |
| 540 | 函数域整体朗兰兹互反律与函子性 | [`DanusInertMiddleRootGroup`](lean/Conjectures/LanglandsBridges/DanusInertMiddleRootGroup.lean) | 59 | 0 | `4fdc914ba` |
| 541 | 函数域整体朗兰兹互反律与函子性 | [`DanusDivisorDefectFiltration`](lean/Conjectures/LanglandsBridges/DanusDivisorDefectFiltration.lean) | 59 | 0 | `a961fe69e` |
| 542 | 函数域整体朗兰兹互反律与函子性 | [`DanusPairedNilpotentChart`](lean/Conjectures/LanglandsBridges/DanusPairedNilpotentChart.lean) | 59 | 0 | `1fdbf2402` |
| 543 | 函数域整体朗兰兹互反律与函子性 | [`DanusNormalChartClearedSaturation`](lean/Conjectures/LanglandsBridges/DanusNormalChartClearedSaturation.lean) | 59 | 0 | `7a9b35bf4` |
| 544 | 正方形有理距离点问题 | [`QuarticContentFive`](lean/Conjectures/RationalDistanceSquare/QuarticContentFive.lean) | 59 | 0 | `1e198a69a` |
| 545 | 哥德巴赫 | [`ExploreHalaszDaboussiMinorArcParityClosure`](lean/Conjectures/Goldbach/ExploreHalaszDaboussiMinorArcParityClosure.lean) | 58 | 0 | `4c6953239` |
| 546 | BSD 猜想 | [`PortStripDeficitRankEleven`](lean/Conjectures/Bsd/PortStripDeficitRankEleven.lean) | 58 | 0 | `8124f4528` |
| 547 | 函数域整体朗兰兹互反律与函子性 | [`DanusInertiaDeterminantCut`](lean/Conjectures/LanglandsBridges/DanusInertiaDeterminantCut.lean) | 58 | 0 | `ca0a0e16f` |
| 548 | 函数域整体朗兰兹互反律与函子性 | [`DanusSupportedSquareHomotopy`](lean/Conjectures/LanglandsBridges/DanusSupportedSquareHomotopy.lean) | 58 | 0 | `e12d3ad0a` |
| 549 | 函数域整体朗兰兹互反律与函子性 | [`DanusPlanePoleScaling`](lean/Conjectures/LanglandsBridges/DanusPlanePoleScaling.lean) | 58 | 0 | `629d789c5` |
| 550 | 正方形有理距离点问题 | [`QuarticReturn`](lean/Conjectures/RationalDistanceSquare/QuarticReturn.lean) | 58 | 0 | `fa262da9f` |
| 551 | BSD 猜想 | [`BridgeUpperErRadialDeficit`](lean/Conjectures/Bsd/BridgeUpperErRadialDeficit.lean) | 57 | 4 | `328e7bd6f` |
| 552 | BSD 猜想 | [`ShaAvStarApproxTmul`](lean/Conjectures/Bsd/ShaAvStarApproxTmul.lean) | 57 | 5 | `a2aeea886` |
| 553 | BSD 猜想 | [`ShaAvArenaEdgeSignCounts`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignCounts.lean) | 57 | 3 | `774b665dd` |
| 554 | MOLS(10) | [`MacwilliamsCharacterOrthogonality`](lean/Conjectures/MolsTen/MacwilliamsCharacterOrthogonality.lean) | 57 | 0 | `a1715254a` |
| 555 | 哥德巴赫 | [`LiLiuCentralPositiveQuadraticFloor`](lean/Conjectures/Goldbach/LiLiuCentralPositiveQuadraticFloor.lean) | 57 | 0 | `e564206a2` |
| 556 | 哥德巴赫 | [`ZpFactorGap`](lean/Conjectures/Goldbach/ZpFactorGap.lean) | 56 | 0 | `37ae35273` |
| 557 | 哥德巴赫 | [`ExplorepGReciprocalHeight`](lean/Conjectures/Goldbach/ExplorepGReciprocalHeight.lean) | 56 | 0 | `1539b2b09` |
| 558 | 哥德巴赫 | [`Cond2FiniteRankExpansion`](lean/Conjectures/Goldbach/Cond2FiniteRankExpansion.lean) | 56 | 0 | `3e1904370` |
| 559 | MOLS(10) | [`LatinPartialTransversalHalf`](lean/Conjectures/MolsTen/LatinPartialTransversalHalf.lean) | 56 | 0 | `c92846ddb` |
| 560 | BSD 猜想 | [`UpperEchoLaxOrder`](lean/Conjectures/Bsd/UpperEchoLaxOrder.lean) | 56 | 1 | `02fcc90f0` |
| 561 | 广义拉马努金猜想 | [`LocalCoefficientCriterion`](lean/Conjectures/GeneralizedRamanujan/LocalCoefficientCriterion.lean) | 56 | 0 | `2c1d2c0d9` |
| 562 | 广义拉马努金猜想 | [`SemisimpleTraceDetection`](lean/Conjectures/GeneralizedRamanujan/SemisimpleTraceDetection.lean) | 56 | 0 | `e409a1e97` |
| 563 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicJetDerivative`](lean/Conjectures/LanglandsBridges/DanusCubicJetDerivative.lean) | 56 | 0 | `0040a89d0` |
| 564 | 函数域整体朗兰兹互反律与函子性 | [`DanusOrthogonalCoevaluation`](lean/Conjectures/LanglandsBridges/DanusOrthogonalCoevaluation.lean) | 56 | 0 | `8ff8d3140` |
| 565 | 函数域整体朗兰兹互反律与函子性 | [`DanusSchrodingerCentralKernel`](lean/Conjectures/LanglandsBridges/DanusSchrodingerCentralKernel.lean) | 56 | 0 | `d1fe85cee` |
| 566 | 哥德巴赫 | [`ExploreVoronoiTotientDispersionRemainderBudget`](lean/Conjectures/Goldbach/ExploreVoronoiTotientDispersionRemainderBudget.lean) | 55 | 0 | `6de03be22` |
| 567 | BSD 猜想 | [`ShaV3ArchTheory`](lean/Conjectures/Bsd/ShaV3ArchTheory.lean) | 55 | 1 | `bee88568a` |
| 568 | BSD 猜想 | [`ClosureLabelKlLikelihoodApi`](lean/Conjectures/Bsd/ClosureLabelKlLikelihoodApi.lean) | 55 | 3 | `2a1742ed2` |
| 569 | 中心手稿 | [`LarkspurMarjoramSpeedwell`](lean/Conjectures/CenterManuscripts/LarkspurMarjoramSpeedwell.lean) | 55 | 0 | `19c96a290` |
| 570 | 函数域整体朗兰兹互反律与函子性 | [`DanusThirdOrderOrbitAlgebra`](lean/Conjectures/LanglandsBridges/DanusThirdOrderOrbitAlgebra.lean) | 55 | 0 | `96736047a` |
| 571 | 函数域整体朗兰兹互反律与函子性 | [`DanusReverseFlagSplitting`](lean/Conjectures/LanglandsBridges/DanusReverseFlagSplitting.lean) | 55 | 0 | `79928dbb8` |
| 572 | 函数域整体朗兰兹互反律与函子性 | [`DanusMarkedDivisorMultiplicity`](lean/Conjectures/LanglandsBridges/DanusMarkedDivisorMultiplicity.lean) | 55 | 0 | `977152de4` |
| 573 | 函数域整体朗兰兹互反律与函子性 | [`DanusEqualPairLatticeCut`](lean/Conjectures/LanglandsBridges/DanusEqualPairLatticeCut.lean) | 55 | 0 | `a81ebf6b8` |
| 574 | 函数域整体朗兰兹互反律与函子性 | [`DanusOddCoefficientIdeal`](lean/Conjectures/LanglandsBridges/DanusOddCoefficientIdeal.lean) | 55 | 0 | `17610167a` |
| 575 | 哥德巴赫 | [`Cond2TiedPrefixes`](lean/Conjectures/Goldbach/Cond2TiedPrefixes.lean) | 54 | 0 | `4f79ddc65` |
| 576 | MOLS(10) | [`WhistPartnerRoundCount`](lean/Conjectures/MolsTen/WhistPartnerRoundCount.lean) | 54 | 0 | `abe1a469a` |
| 577 | 哥德巴赫 | [`JointshiftCheapDensityCap`](lean/Conjectures/Goldbach/JointshiftCheapDensityCap.lean) | 54 | 1 | `78c40e847` |
| 578 | MOLS(10) | [`TwelveMomentSinglePairRigidityCertificate`](lean/Conjectures/MolsTen/TwelveMomentSinglePairRigidityCertificate.lean) | 54 | 0 | `f59151cb1` |
| 579 | 函数域整体朗兰兹互反律与函子性 | [`DanusCentralIsogenyCommutator`](lean/Conjectures/LanglandsBridges/DanusCentralIsogenyCommutator.lean) | 54 | 0 | `2901687fd` |
| 580 | 函数域整体朗兰兹互反律与函子性 | [`DanusFrameSquarePoles`](lean/Conjectures/LanglandsBridges/DanusFrameSquarePoles.lean) | 54 | 0 | `d76fa3578` |
| 581 | 正方形有理距离点问题 | [`CrossedFactors`](lean/Conjectures/RationalDistanceSquare/CrossedFactors.lean) | 54 | 0 | `a785a865a` |
| 582 | 哥德巴赫 | [`ExplorePrimorialReflectionSievedGoldbachClosure`](lean/Conjectures/Goldbach/ExplorePrimorialReflectionSievedGoldbachClosure.lean) | 53 | 0 | `2c64ceeda` |
| 583 | 哥德巴赫 | [`Cond2ColumnMoment`](lean/Conjectures/Goldbach/Cond2ColumnMoment.lean) | 53 | 0 | `a64526be9` |
| 584 | 中心手稿 | [`QuarticNormObstruction`](lean/Conjectures/CenterManuscripts/QuarticNormObstruction.lean) | 53 | 0 | `62fe23247` |
| 585 | 斯坦纳系 S(4,5,21) | [`PairResidualCertificate`](lean/Conjectures/SteinerFourFiveTwentyOne/PairResidualCertificate.lean) | 53 | 0 | `9b851fa40` |
| 586 | BSD 猜想 | [`PortRadcomTwentythreeCoefficient`](lean/Conjectures/Bsd/PortRadcomTwentythreeCoefficient.lean) | 53 | 0 | `2556e9168` |
| 587 | BSD 猜想 | [`PortRadcomSixtyCoefficient`](lean/Conjectures/Bsd/PortRadcomSixtyCoefficient.lean) | 53 | 0 | `125b1266a` |
| 588 | BSD 猜想 | [`PortRadcomOnehundredtwelveCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredtwelveCoefficient.lean) | 53 | 0 | `4ed9b5649` |
| 589 | BSD 猜想 | [`PortRadcomOnehundredeighteenCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredeighteenCoefficient.lean) | 53 | 0 | `e3eee1586` |
| 590 | BSD 猜想 | [`PortRadcomOnehundredsixtyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredsixtyfourCoefficient.lean) | 53 | 0 | `6bc4ed66b` |
| 591 | BSD 猜想 | [`PortRadcomOnehundredninetyfiveCoefficient`](lean/Conjectures/Bsd/PortRadcomOnehundredninetyfiveCoefficient.lean) | 53 | 0 | `13689d382` |
| 592 | BSD 猜想 | [`PortRadcomTwohundredsevenCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredsevenCoefficient.lean) | 53 | 0 | `de9940311` |
| 593 | BSD 猜想 | [`PortRadcomTwohundredtwentyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredtwentyfourCoefficient.lean) | 53 | 0 | `52d57aaa0` |
| 594 | 广义拉马努金猜想 | [`FrobeniusLiftTransport`](lean/Conjectures/GeneralizedRamanujan/FrobeniusLiftTransport.lean) | 53 | 0 | `0c6d90f29` |
| 595 | BSD 猜想 | [`PortRadcomTwohundredtwentyeightCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredtwentyeightCoefficient.lean) | 53 | 0 | `30d122e34` |
| 596 | BSD 猜想 | [`PortRadcomTwohundredfiftyeightCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredfiftyeightCoefficient.lean) | 53 | 0 | `27fcee648` |
| 597 | BSD 猜想 | [`PortRadcomTwohundredsixtyfourCoefficient`](lean/Conjectures/Bsd/PortRadcomTwohundredsixtyfourCoefficient.lean) | 53 | 0 | `32c63100a` |
| 598 | 函数域整体朗兰兹互反律与函子性 | [`DanusTruncatedWeightInvertibility`](lean/Conjectures/LanglandsBridges/DanusTruncatedWeightInvertibility.lean) | 53 | 0 | `cc15ee17e` |
| 599 | 函数域整体朗兰兹互反律与函子性 | [`DanusSmoothDenseIrreducibility`](lean/Conjectures/LanglandsBridges/DanusSmoothDenseIrreducibility.lean) | 53 | 0 | `2196fb532` |
| 600 | 函数域整体朗兰兹互反律与函子性 | [`DanusFlagRegularSection`](lean/Conjectures/LanglandsBridges/DanusFlagRegularSection.lean) | 53 | 0 | `a2dbe337f` |
| 601 | 哥德巴赫 | [`ExploreSelbergQuadraticFormDiagonalizationMinimum`](lean/Conjectures/Goldbach/ExploreSelbergQuadraticFormDiagonalizationMinimum.lean) | 52 | 0 | `ea533021a` |
| 602 | 哥德巴赫 | [`LiLiuRampTransfer`](lean/Conjectures/Goldbach/LiLiuRampTransfer.lean) | 52 | 0 | `0954aba83` |
| 603 | BSD 猜想 | [`ShaAvStarEuclideanVarignon`](lean/Conjectures/Bsd/ShaAvStarEuclideanVarignon.lean) | 52 | 3 | `325f6ef59` |
| 604 | 函数域整体朗兰兹互反律与函子性 | [`DanusSphericalTangentKernel`](lean/Conjectures/LanglandsBridges/DanusSphericalTangentKernel.lean) | 52 | 0 | `10ee72d35` |
| 605 | 哥德巴赫 | [`PrimeLagShiftedEvenTargetSeparation`](lean/Conjectures/Goldbach/PrimeLagShiftedEvenTargetSeparation.lean) | 52 | 0 | `0e3032f02` |
| 606 | 正方形有理距离点问题 | [`PrimeBlock`](lean/Conjectures/RationalDistanceSquare/PrimeBlock.lean) | 52 | 0 | `9b0463868` |
| 607 | BSD 猜想 | [`LowerP277C07RebaseTheory`](lean/Conjectures/Bsd/LowerP277C07RebaseTheory.lean) | 51 | 3 | `5dbc968b6` |
| 608 | BSD 猜想 | [`ShaAvStarComparisonTmul`](lean/Conjectures/Bsd/ShaAvStarComparisonTmul.lean) | 51 | 3 | `a69febdf9` |
| 609 | 哥德巴赫 | [`ParityDyadicWindowCongruenceAndPrimepow`](lean/Conjectures/Goldbach/ParityDyadicWindowCongruenceAndPrimepow.lean) | 51 | 0 | `b19a70be7` |
| 610 | MOLS(10) | [`QuartzMeadowCertificate`](lean/Conjectures/MolsTen/QuartzMeadowCertificate.lean) | 51 | 0 | `cfc7ff42d` |
| 611 | 函数域整体朗兰兹互反律与函子性 | [`DanusHighestStalkRestriction`](lean/Conjectures/LanglandsBridges/DanusHighestStalkRestriction.lean) | 51 | 0 | `8916a29c5` |
| 612 | 正方形有理距离点问题 | [`EdgeProduct`](lean/Conjectures/RationalDistanceSquare/EdgeProduct.lean) | 51 | 0 | `0c840b457` |
| 613 | 哥德巴赫 | [`AtgKernelSections`](lean/Conjectures/Goldbach/AtgKernelSections.lean) | 50 | 0 | `a8721b923` |
| 614 | BSD 猜想 | [`ClosureVmarkAxesClosed`](lean/Conjectures/Bsd/ClosureVmarkAxesClosed.lean) | 50 | 1 | `3f09b291d` |
| 615 | 哥德巴赫 | [`SurplusAffinePhase`](lean/Conjectures/Goldbach/SurplusAffinePhase.lean) | 50 | 0 | `b09fe1018` |
| 616 | BSD 猜想 | [`PortStrongWeakRational`](lean/Conjectures/Bsd/PortStrongWeakRational.lean) | 50 | 0 | `5bd075278` |
| 617 | 函数域整体朗兰兹互反律与函子性 | [`E8HyperplaneSquareAndSupportedLift`](lean/Conjectures/LanglandsBridges/E8HyperplaneSquareAndSupportedLift.lean) | 50 | 0 | `4cfe401f2` |
| 618 | 函数域整体朗兰兹互反律与函子性 | [`DanusRibbonDeterminantPrecision`](lean/Conjectures/LanglandsBridges/DanusRibbonDeterminantPrecision.lean) | 50 | 0 | `281e58879` |
| 619 | 正方形有理距离点问题 | [`ThreeProfile`](lean/Conjectures/RationalDistanceSquare/ThreeProfile.lean) | 50 | 0 | `4e35d9a41` |
| 620 | 正方形有理距离点问题 | [`NearDivisors`](lean/Conjectures/RationalDistanceSquare/NearDivisors.lean) | 50 | 0 | `b4e1fc8d4` |
| 621 | 正方形有理距离点问题 | [`CornerPrimeTest`](lean/Conjectures/RationalDistanceSquare/CornerPrimeTest.lean) | 50 | 0 | `0424e4b36` |
| 622 | 哥德巴赫 | [`ExplorepGFactorExit`](lean/Conjectures/Goldbach/ExplorepGFactorExit.lean) | 49 | 0 | `c9618d41d` |
| 623 | BSD 猜想 | [`ShaAvStarComparisonZeroRight`](lean/Conjectures/Bsd/ShaAvStarComparisonZeroRight.lean) | 49 | 2 | `41d0c8115` |
| 624 | 函数域整体朗兰兹互反律与函子性 | [`DanusSecondNormPolar`](lean/Conjectures/LanglandsBridges/DanusSecondNormPolar.lean) | 49 | 0 | `4edefbd81` |
| 625 | 函数域整体朗兰兹互反律与函子性 | [`DanusDominantCorootBound`](lean/Conjectures/LanglandsBridges/DanusDominantCorootBound.lean) | 49 | 0 | `92d88259b` |
| 626 | 函数域整体朗兰兹互反律与函子性 | [`DanusHeightHilbertProduct`](lean/Conjectures/LanglandsBridges/DanusHeightHilbertProduct.lean) | 49 | 0 | `2881d79ce` |
| 627 | 函数域整体朗兰兹互反律与函子性 | [`DanusEnvelopeLevelSurjection`](lean/Conjectures/LanglandsBridges/DanusEnvelopeLevelSurjection.lean) | 49 | 0 | `75049e705` |
| 628 | 函数域整体朗兰兹互反律与函子性 | [`DanusDeckPathDescent`](lean/Conjectures/LanglandsBridges/DanusDeckPathDescent.lean) | 49 | 0 | `25d95cfc5` |
| 629 | 函数域整体朗兰兹互反律与函子性 | [`DanusAdjointWindowRank`](lean/Conjectures/LanglandsBridges/DanusAdjointWindowRank.lean) | 49 | 0 | `9f7a74725` |
| 630 | 哥德巴赫 | [`PiCutOptimum`](lean/Conjectures/Goldbach/PiCutOptimum.lean) | 49 | 0 | `af8662104` |
| 631 | 哥德巴赫 | [`BsdClosureRadcomEnergyFclosed`](lean/Conjectures/Goldbach/BsdClosureRadcomEnergyFclosed.lean) | 48 | 0 | `b0a667087` |
| 632 | 中心手稿 | [`CubicProjectiveCandidates`](lean/Conjectures/CenterManuscripts/CubicProjectiveCandidates.lean) | 48 | 0 | `c6f12790b` |
| 633 | BSD 猜想 | [`ClosureHwJointFiveReduced`](lean/Conjectures/Bsd/ClosureHwJointFiveReduced.lean) | 48 | 4 | `d10eff331` |
| 634 | 广义拉马努金猜想 | [`SemisimpleTripleLift`](lean/Conjectures/GeneralizedRamanujan/SemisimpleTripleLift.lean) | 48 | 0 | `298dc01da` |
| 635 | 广义拉马努金猜想 | [`SpanningActionDescent`](lean/Conjectures/GeneralizedRamanujan/SpanningActionDescent.lean) | 48 | 0 | `99802c099` |
| 636 | 中心手稿 | [`BrackenHeatherCombe`](lean/Conjectures/CenterManuscripts/BrackenHeatherCombe.lean) | 48 | 0 | `fd8c22d4d` |
| 637 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicWeightHessian`](lean/Conjectures/LanglandsBridges/DanusCubicWeightHessian.lean) | 48 | 0 | `8a62df29a` |
| 638 | 函数域整体朗兰兹互反律与函子性 | [`DanusJordanGraphShear`](lean/Conjectures/LanglandsBridges/DanusJordanGraphShear.lean) | 48 | 0 | `69708e0ab` |
| 639 | 函数域整体朗兰兹互反律与函子性 | [`DanusRelativeWeylIntegrality`](lean/Conjectures/LanglandsBridges/DanusRelativeWeylIntegrality.lean) | 48 | 0 | `75d74cb69` |
| 640 | BSD 猜想 | [`ClosureC08OrbitLeIffV2`](lean/Conjectures/Bsd/ClosureC08OrbitLeIffV2.lean) | 47 | 2 | `2c39a766c` |
| 641 | 哥德巴赫 | [`Cond2ExteriorKernel`](lean/Conjectures/Goldbach/Cond2ExteriorKernel.lean) | 47 | 0 | `12c876c83` |
| 642 | 中心手稿 | [`HighResidueMapUnique`](lean/Conjectures/CenterManuscripts/HighResidueMapUnique.lean) | 47 | 0 | `5a473a0ff` |
| 643 | BSD 猜想 | [`ClosureVmarkShorteningDetect`](lean/Conjectures/Bsd/ClosureVmarkShorteningDetect.lean) | 47 | 1 | `89993fb7c` |
| 644 | BSD 猜想 | [`LowerC15StageAtGlueV2`](lean/Conjectures/Bsd/LowerC15StageAtGlueV2.lean) | 47 | 2 | `af2ec2bdb` |
| 645 | 广义拉马努金猜想 | [`TangentConjugation`](lean/Conjectures/GeneralizedRamanujan/TangentConjugation.lean) | 47 | 0 | `bc7213116` |
| 646 | MOLS(10) | [`CedarCompassCertificate`](lean/Conjectures/MolsTen/CedarCompassCertificate.lean) | 47 | 0 | `48fb6a161` |
| 647 | 函数域整体朗兰兹互反律与函子性 | [`DanusGeometricFiniteImage`](lean/Conjectures/LanglandsBridges/DanusGeometricFiniteImage.lean) | 47 | 0 | `658f94e20` |
| 648 | 函数域整体朗兰兹互反律与函子性 | [`DanusZeroSlopePolynomialBound`](lean/Conjectures/LanglandsBridges/DanusZeroSlopePolynomialBound.lean) | 47 | 0 | `05dd4da00` |
| 649 | 函数域整体朗兰兹互反律与函子性 | [`DanusExceptionalQuadricNormalization`](lean/Conjectures/LanglandsBridges/DanusExceptionalQuadricNormalization.lean) | 47 | 0 | `6579272fa` |
| 650 | 函数域整体朗兰兹互反律与函子性 | [`DanusCentralGraphFibreProduct`](lean/Conjectures/LanglandsBridges/DanusCentralGraphFibreProduct.lean) | 47 | 0 | `6a05a6c09` |
| 651 | 函数域整体朗兰兹互反律与函子性 | [`DanusSocleTestSaturation`](lean/Conjectures/LanglandsBridges/DanusSocleTestSaturation.lean) | 47 | 0 | `4ec8692e6` |
| 652 | 哥德巴赫 | [`SynthB48BktMinkowskiHurwitzModularGate`](lean/Conjectures/Goldbach/SynthB48BktMinkowskiHurwitzModularGate.lean) | 46 | 0 | `90400f55b` |
| 653 | BSD 猜想 | [`ClosureEctowerRenwidthStandardRenOn`](lean/Conjectures/Bsd/ClosureEctowerRenwidthStandardRenOn.lean) | 46 | 1 | `601ec6357` |
| 654 | BSD 猜想 | [`ShaAvStarApproxPerturb`](lean/Conjectures/Bsd/ShaAvStarApproxPerturb.lean) | 46 | 5 | `ef1946bf5` |
| 655 | 哥德巴赫 | [`SurplusAffineSplit`](lean/Conjectures/Goldbach/SurplusAffineSplit.lean) | 46 | 0 | `50768a4f8` |
| 656 | 中心手稿 | [`AconiteBryonyCatmint`](lean/Conjectures/CenterManuscripts/AconiteBryonyCatmint.lean) | 46 | 0 | `108c9d8d8` |
| 657 | EDGE-Public 项目群 | [`HcFiltrationInversePreservation`](lean/Conjectures/EdgePublic/HcFiltrationInversePreservation.lean) | 46 | 0 | `71bf89eef` |
| 658 | 函数域整体朗兰兹互反律与函子性 | [`DanusSubgroupIdealStabilizer`](lean/Conjectures/LanglandsBridges/DanusSubgroupIdealStabilizer.lean) | 46 | 0 | `8358ac09c` |
| 659 | 函数域整体朗兰兹互反律与函子性 | [`DanusGroupedDegreeFactors`](lean/Conjectures/LanglandsBridges/DanusGroupedDegreeFactors.lean) | 46 | 1 | `f9759e836` |
| 660 | 函数域整体朗兰兹互反律与函子性 | [`DanusTwoPointLiftEquivalence`](lean/Conjectures/LanglandsBridges/DanusTwoPointLiftEquivalence.lean) | 46 | 0 | `4db0358dd` |
| 661 | 斯坦纳系 S(4,5,21) | [`LinkInternalWitness`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkInternalWitness.lean) | 46 | 0 | `9f25e1ac7` |
| 662 | 正方形有理距离点问题 | [`TwentyFourLegs`](lean/Conjectures/RationalDistanceSquare/TwentyFourLegs.lean) | 46 | 0 | `127309fc6` |
| 663 | 中心手稿 | [`SurfaceDegreeDescent`](lean/Conjectures/CenterManuscripts/SurfaceDegreeDescent.lean) | 45 | 1 | `2304375e4` |
| 664 | MOLS(10) | [`DataProcessingKlAggregation`](lean/Conjectures/MolsTen/DataProcessingKlAggregation.lean) | 45 | 0 | `c2ef2bcac` |
| 665 | 函数域整体朗兰兹互反律与函子性 | [`DanusGraphKernelRotation`](lean/Conjectures/LanglandsBridges/DanusGraphKernelRotation.lean) | 45 | 0 | `b3300c48a` |
| 666 | 函数域整体朗兰兹互反律与函子性 | [`DanusPrincipalGradingCentralizer`](lean/Conjectures/LanglandsBridges/DanusPrincipalGradingCentralizer.lean) | 45 | 0 | `afef7a274` |
| 667 | 函数域整体朗兰兹互反律与函子性 | [`DanusEndpointAnnihilatorExponent`](lean/Conjectures/LanglandsBridges/DanusEndpointAnnihilatorExponent.lean) | 45 | 0 | `5a0840c19` |
| 668 | 斯坦纳系 S(4,5,21) | [`LinkThirdTriple`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkThirdTriple.lean) | 45 | 0 | `cf4800850` |
| 669 | 正方形有理距离点问题 | [`CoveredPrimes`](lean/Conjectures/RationalDistanceSquare/CoveredPrimes.lean) | 45 | 0 | `4a752aef4` |
| 670 | BSD 猜想 | [`PatchUpperV2DownFinishAndUpperChain`](lean/Conjectures/Bsd/PatchUpperV2DownFinishAndUpperChain.lean) | 44 | 8 | `c81a7b5b2` |
| 671 | 3n+1（考拉兹）猜想 | [`SyracuseThirtySevenClassSplit`](lean/Conjectures/Collatz/SyracuseThirtySevenClassSplit.lean) | 44 | 0 | `fc2037551` |
| 672 | BSD 猜想 | [`ClosureHwSImageSource`](lean/Conjectures/Bsd/ClosureHwSImageSource.lean) | 44 | 2 | `1bef04162` |
| 673 | 广义拉马努金猜想 | [`DifferentialVanishingFamily`](lean/Conjectures/GeneralizedRamanujan/DifferentialVanishingFamily.lean) | 44 | 0 | `23fa35d53` |
| 674 | 函数域整体朗兰兹互反律与函子性 | [`DanusLeviErasureCriterion`](lean/Conjectures/LanglandsBridges/DanusLeviErasureCriterion.lean) | 44 | 0 | `da39ad460` |
| 675 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicLoopCosetFibre`](lean/Conjectures/LanglandsBridges/DanusCubicLoopCosetFibre.lean) | 44 | 0 | `cc1a7760f` |
| 676 | 函数域整体朗兰兹互反律与函子性 | [`DanusCotangentTraceInvariant`](lean/Conjectures/LanglandsBridges/DanusCotangentTraceInvariant.lean) | 44 | 0 | `010b57073` |
| 677 | 函数域整体朗兰兹互反律与函子性 | [`DanusDoublePoleDualTest`](lean/Conjectures/LanglandsBridges/DanusDoublePoleDualTest.lean) | 44 | 0 | `84b94f5de` |
| 678 | 斯坦纳系 S(4,5,21) | [`LinkNoClosedPair`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkNoClosedPair.lean) | 44 | 0 | `738387cf8` |
| 679 | Erdős 问题 | [`Hgt2ShiftMoment`](lean/Conjectures/Erdos/Hgt2ShiftMoment.lean) | 43 | 0 | `9805c58c9` |
| 680 | 孤独跑者 | [`NineRunnerBoundedRatioCase`](lean/Conjectures/LonelyRunner/NineRunnerBoundedRatioCase.lean) | 43 | 0 | `b29c3c93f` |
| 681 | BSD 猜想 | [`ClosureVmarkTransferPromoRightShard2InflateRetainDual`](lean/Conjectures/Bsd/ClosureVmarkTransferPromoRightShard2InflateRetainDual.lean) | 43 | 2 | `5afed6ae0` |
| 682 | 广义拉马努金猜想 | [`FiniteCharacterSeparation`](lean/Conjectures/GeneralizedRamanujan/FiniteCharacterSeparation.lean) | 43 | 0 | `f7e9bcf44` |
| 683 | 函数域整体朗兰兹互反律与函子性 | [`DanusCellMultiplierTranslation`](lean/Conjectures/LanglandsBridges/DanusCellMultiplierTranslation.lean) | 43 | 0 | `bf6c1da11` |
| 684 | 函数域整体朗兰兹互反律与函子性 | [`DanusCompactScalarImageFactor`](lean/Conjectures/LanglandsBridges/DanusCompactScalarImageFactor.lean) | 43 | 0 | `2aaecdab9` |
| 685 | BSD 猜想 | [`UpperSsPasBoardPackV2`](lean/Conjectures/Bsd/UpperSsPasBoardPackV2.lean) | 42 | 1 | `aa4b04d87` |
| 686 | 广义拉马努金猜想 | [`WhittakerTensorDescent`](lean/Conjectures/GeneralizedRamanujan/WhittakerTensorDescent.lean) | 42 | 0 | `2a6dd91c3` |
| 687 | 中心手稿 | [`BonesetGoldenrodSkullcap`](lean/Conjectures/CenterManuscripts/BonesetGoldenrodSkullcap.lean) | 42 | 0 | `1e2ab2e7a` |
| 688 | 函数域整体朗兰兹互反律与函子性 | [`DanusTrialityCorootFrames`](lean/Conjectures/LanglandsBridges/DanusTrialityCorootFrames.lean) | 42 | 0 | `020317aae` |
| 689 | 函数域整体朗兰兹互反律与函子性 | [`DanusHighestCorootFrameJet`](lean/Conjectures/LanglandsBridges/DanusHighestCorootFrameJet.lean) | 42 | 0 | `e9c6ce7e9` |
| 690 | 函数域整体朗兰兹互反律与函子性 | [`DanusLeadingHeckeVector`](lean/Conjectures/LanglandsBridges/DanusLeadingHeckeVector.lean) | 42 | 0 | `2ef7f1883` |
| 691 | 函数域整体朗兰兹互反律与函子性 | [`DanusUnitaryTraceOneLift`](lean/Conjectures/LanglandsBridges/DanusUnitaryTraceOneLift.lean) | 42 | 0 | `5a15e6d11` |
| 692 | 函数域整体朗兰兹互反律与函子性 | [`DanusCubicChartParametrization`](lean/Conjectures/LanglandsBridges/DanusCubicChartParametrization.lean) | 42 | 0 | `acdc1ccfa` |
| 693 | 正方形有理距离点问题 | [`CornerCommonPrime`](lean/Conjectures/RationalDistanceSquare/CornerCommonPrime.lean) | 42 | 0 | `d6dd2e1a5` |
| 694 | 哥德巴赫 | [`BsdClosureRadcomSeedC02Book`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC02Book.lean) | 41 | 0 | `b02209cdf` |
| 695 | BSD 猜想 | [`ShaAvArenaEdgeSignDecomposition`](lean/Conjectures/Bsd/ShaAvArenaEdgeSignDecomposition.lean) | 41 | 3 | `b8a9cf225` |
| 696 | BSD 猜想 | [`ShaAvArenaEdgeHadamard`](lean/Conjectures/Bsd/ShaAvArenaEdgeHadamard.lean) | 41 | 3 | `91c6c67ff` |
| 697 | 函数域整体朗兰兹互反律与函子性 | [`DanusLeviIdealInvariants`](lean/Conjectures/LanglandsBridges/DanusLeviIdealInvariants.lean) | 41 | 0 | `874d638e0` |
| 698 | 函数域整体朗兰兹互反律与函子性 | [`DanusMinusculeCentralSpan`](lean/Conjectures/LanglandsBridges/DanusMinusculeCentralSpan.lean) | 41 | 0 | `bc8cb9199` |
| 699 | 函数域整体朗兰兹互反律与函子性 | [`DanusPathCentroid`](lean/Conjectures/LanglandsBridges/DanusPathCentroid.lean) | 41 | 0 | `834ce83b8` |
| 700 | 哥德巴赫 | [`B23LongStepCapBelowTarget`](lean/Conjectures/Goldbach/B23LongStepCapBelowTarget.lean) | 41 | 0 | `352898c5d` |
| 701 | 哥德巴赫 | [`ExploreSidonSetMinimalAdditiveEnergyCharacterization`](lean/Conjectures/Goldbach/ExploreSidonSetMinimalAdditiveEnergyCharacterization.lean) | 40 | 0 | `07ced41c7` |
| 702 | MOLS(10) | [`OrthogonalMateTransversalIff`](lean/Conjectures/MolsTen/OrthogonalMateTransversalIff.lean) | 40 | 0 | `010d14b95` |
| 703 | 3n+1（考拉兹）猜想 | [`EscapeEntropyRoot`](lean/Conjectures/Collatz/EscapeEntropyRoot.lean) | 40 | 0 | `eab9dacef` |
| 704 | 经典论文开放问题 | [`MarkelDistinctExistsProperNontrivialSubgroup`](lean/Conjectures/PaperProblems/MarkelDistinctExistsProperNontrivialSubgroup.lean) | 40 | 0 | `d9b7f38c7` |
| 705 | MOLS(10) | [`LatinRectangleHallCondition`](lean/Conjectures/MolsTen/LatinRectangleHallCondition.lean) | 40 | 0 | `a13e4ad5a` |
| 706 | BSD 猜想 | [`ShaAvStarEuclideanStewartSegment`](lean/Conjectures/Bsd/ShaAvStarEuclideanStewartSegment.lean) | 40 | 3 | `5702c31c0` |
| 707 | MOLS(10) | [`HilbertDoubleSumBound`](lean/Conjectures/MolsTen/HilbertDoubleSumBound.lean) | 40 | 0 | `e83f78f6d` |
| 708 | 广义拉马努金猜想 | [`TruncatedRootCoordinates`](lean/Conjectures/GeneralizedRamanujan/TruncatedRootCoordinates.lean) | 40 | 0 | `8e85994ca` |
| 709 | 函数域整体朗兰兹互反律与函子性 | [`DanusComplementaryDivisorTangent`](lean/Conjectures/LanglandsBridges/DanusComplementaryDivisorTangent.lean) | 40 | 0 | `a4271ae4e` |
| 710 | 函数域整体朗兰兹互反律与函子性 | [`DanusProductPoleBidegrees`](lean/Conjectures/LanglandsBridges/DanusProductPoleBidegrees.lean) | 40 | 0 | `0d42e529a` |
| 711 | 哥德巴赫 | [`LiLiuWindowSignedPointwiseSpectralSplit`](lean/Conjectures/Goldbach/LiLiuWindowSignedPointwiseSpectralSplit.lean) | 40 | 0 | `017b51046` |
| 712 | BSD 猜想 | [`ClosureHwFlatsPressDiag`](lean/Conjectures/Bsd/ClosureHwFlatsPressDiag.lean) | 39 | 1 | `af4bf7d29` |
| 713 | BSD 猜想 | [`UpperEchoTwinsEquiv`](lean/Conjectures/Bsd/UpperEchoTwinsEquiv.lean) | 39 | 1 | `6911e9bca` |
| 714 | 广义拉马努金猜想 | [`AffineFiberOrigin`](lean/Conjectures/GeneralizedRamanujan/AffineFiberOrigin.lean) | 39 | 0 | `fc7bcb276` |
| 715 | 函数域整体朗兰兹互反律与函子性 | [`DanusSelfAdjointRoot`](lean/Conjectures/LanglandsBridges/DanusSelfAdjointRoot.lean) | 39 | 0 | `520e1ae2f` |
| 716 | 函数域整体朗兰兹互反律与函子性 | [`DanusRationalFrameKernel`](lean/Conjectures/LanglandsBridges/DanusRationalFrameKernel.lean) | 39 | 0 | `72eb3c931` |
| 717 | 函数域整体朗兰兹互反律与函子性 | [`DanusNormalMarkedTranslation`](lean/Conjectures/LanglandsBridges/DanusNormalMarkedTranslation.lean) | 39 | 0 | `40e7b8414` |
| 718 | 哥德巴赫 | [`ParityZmodInvolutionPolarization`](lean/Conjectures/Goldbach/ParityZmodInvolutionPolarization.lean) | 38 | 0 | `b87354914` |
| 719 | 经典论文开放问题 | [`MarkelDistinctOrderGeSix`](lean/Conjectures/PaperProblems/MarkelDistinctOrderGeSix.lean) | 38 | 0 | `31a8f9693` |
| 720 | 哥德巴赫 | [`SurplusAffineMarks`](lean/Conjectures/Goldbach/SurplusAffineMarks.lean) | 38 | 0 | `195795242` |
| 721 | 广义拉马努金猜想 | [`FaithfulBlockRetwist`](lean/Conjectures/GeneralizedRamanujan/FaithfulBlockRetwist.lean) | 38 | 1 | `30c4f4c34` |
| 722 | 函数域整体朗兰兹互反律与函子性 | [`DanusInvariantQuotientDescent`](lean/Conjectures/LanglandsBridges/DanusInvariantQuotientDescent.lean) | 38 | 0 | `d25cb2a5e` |
| 723 | BSD 猜想 | [`ClosureHwSStepCoverFinite`](lean/Conjectures/Bsd/ClosureHwSStepCoverFinite.lean) | 37 | 1 | `53f4281c4` |
| 724 | MOLS(10) | [`HuffmanKraftExpectedLengthBound`](lean/Conjectures/MolsTen/HuffmanKraftExpectedLengthBound.lean) | 37 | 0 | `12a885184` |
| 725 | 正方形有理距离点问题 | [`NormalizeResidues`](lean/Conjectures/RationalDistanceSquare/NormalizeResidues.lean) | 37 | 0 | `cce07caa2` |
| 726 | 正方形有理距离点问题 | [`PrimePowerGap`](lean/Conjectures/RationalDistanceSquare/PrimePowerGap.lean) | 37 | 0 | `93e2c9630` |
| 727 | MOLS(10) | [`S4EvenCyclicNoTransversal`](lean/Conjectures/MolsTen/S4EvenCyclicNoTransversal.lean) | 36 | 0 | `2689b8ddf` |
| 728 | BSD 猜想 | [`MegaC10Spine`](lean/Conjectures/Bsd/MegaC10Spine.lean) | 36 | 1 | `38fc8857a` |
| 729 | BSD 猜想（反驳） | [`Refute9de72aa48bbb7e14c3cce89d`](lean/Conjectures/Cuts/Refute9de72aa48bbb7e14c3cce89d.lean) | 36 | 1 | `ffaf4181f` |
| 730 | 中心手稿 | [`ChenWeylNormalization`](lean/Conjectures/CenterManuscripts/ChenWeylNormalization.lean) | 36 | 0 | `152fcb28a` |
| 731 | 广义拉马努金猜想 | [`NeutralSimpleWitness`](lean/Conjectures/GeneralizedRamanujan/NeutralSimpleWitness.lean) | 36 | 0 | `ff4719381` |
| 732 | arXiv 论文开放猜想 | [`EvenBandBlockingAlphaFiftyNineEightyThreeExplicit`](lean/Conjectures/ArxivProblems/EvenBandBlockingAlphaFiftyNineEightyThreeExplicit.lean) | 36 | 0 | `a295b696b` |
| 733 | BSD 猜想 | [`ClosureHwFamilyMassUniformK`](lean/Conjectures/Bsd/ClosureHwFamilyMassUniformK.lean) | 36 | 2 | `801a37625` |
| 734 | MOLS(10) | [`NineteenMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/NineteenMomentRectangleRigidityCertificate.lean) | 36 | 0 | `909555ba1` |
| 735 | 广义拉马努金猜想 | [`CompactActionDensity`](lean/Conjectures/GeneralizedRamanujan/CompactActionDensity.lean) | 36 | 0 | `9540804d9` |
| 736 | 函数域整体朗兰兹互反律与函子性 | [`DanusTopCoefficientLiftIndependence`](lean/Conjectures/LanglandsBridges/DanusTopCoefficientLiftIndependence.lean) | 36 | 0 | `329acd25d` |
| 737 | 哥德巴赫 | [`BsdClosureRadcomSeedC07`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC07.lean) | 35 | 0 | `a702298c0` |
| 738 | BSD 猜想 | [`ClosureP15RfIsCrossV2`](lean/Conjectures/Bsd/ClosureP15RfIsCrossV2.lean) | 35 | 1 | `dd6b70dfb` |
| 739 | 经典论文开放问题 | [`MarkelDistinctClassSizeGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassSizeGeThree.lean) | 35 | 0 | `d1537be95` |
| 740 | BSD 猜想 | [`WavefC09SkyBasicMonotone`](lean/Conjectures/Bsd/WavefC09SkyBasicMonotone.lean) | 35 | 1 | `1d90061fe` |
| 741 | BSD 猜想 | [`ShaAvArenaEdgeComplement`](lean/Conjectures/Bsd/ShaAvArenaEdgeComplement.lean) | 35 | 3 | `7c604d5bc` |
| 742 | BSD 猜想 | [`ClosureLabelBanditUcbApi`](lean/Conjectures/Bsd/ClosureLabelBanditUcbApi.lean) | 35 | 3 | `1b0bbaba9` |
| 743 | BSD 猜想 | [`PortRadcomDistinctNine`](lean/Conjectures/Bsd/PortRadcomDistinctNine.lean) | 35 | 0 | `c804d5156` |
| 744 | 中心手稿 | [`HeliotropeCalendulaVerbena`](lean/Conjectures/CenterManuscripts/HeliotropeCalendulaVerbena.lean) | 35 | 0 | `0305f0bd0` |
| 745 | MOLS(10) | [`ThirtyFourMomentShiftedQuantifiedCertificate`](lean/Conjectures/MolsTen/ThirtyFourMomentShiftedQuantifiedCertificate.lean) | 35 | 0 | `da568a968` |
| 746 | MOLS(10) | [`FibonacciExponentTenMomentCertificate`](lean/Conjectures/MolsTen/FibonacciExponentTenMomentCertificate.lean) | 35 | 0 | `db9594cf3` |
| 747 | 函数域整体朗兰兹互反律与函子性 | [`DanusHorizontalFlagLift`](lean/Conjectures/LanglandsBridges/DanusHorizontalFlagLift.lean) | 35 | 0 | `7547fd976` |
| 748 | 哥德巴赫 | [`BulkKernelHalfPeriod`](lean/Conjectures/Goldbach/BulkKernelHalfPeriod.lean) | 35 | 0 | `dd1bd6489` |
| 749 | 哥德巴赫 | [`ExplorepGCycleApex`](lean/Conjectures/Goldbach/ExplorepGCycleApex.lean) | 34 | 0 | `7569cb164` |
| 750 | 中心手稿 | [`LocalFactorialPeriod`](lean/Conjectures/CenterManuscripts/LocalFactorialPeriod.lean) | 34 | 0 | `f646790bd` |
| 751 | BSD 猜想 | [`LowerP277C07StageGlue`](lean/Conjectures/Bsd/LowerP277C07StageGlue.lean) | 34 | 3 | `2d9975ec6` |
| 752 | 3n+1（考拉兹）猜想 | [`BasinAffineStep`](lean/Conjectures/Collatz/BasinAffineStep.lean) | 34 | 0 | `9388c6fb6` |
| 753 | BSD 猜想 | [`UpperPorBrakeFuel`](lean/Conjectures/Bsd/UpperPorBrakeFuel.lean) | 34 | 1 | `407274c30` |
| 754 | BSD 猜想 | [`PortFullRankAssemblyRational`](lean/Conjectures/Bsd/PortFullRankAssemblyRational.lean) | 34 | 0 | `11bd206cc` |
| 755 | MOLS(10) | [`TwentyNineMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/TwentyNineMomentRectangleRigidityCertificate.lean) | 34 | 0 | `9803ae094` |
| 756 | MOLS(10) | [`ThirtyFiveMomentCompositeQuantifiedCertificate`](lean/Conjectures/MolsTen/ThirtyFiveMomentCompositeQuantifiedCertificate.lean) | 34 | 0 | `010c2eac6` |
| 757 | MOLS(10) | [`MotzkinQuantifiedMomentLatticeCertificate`](lean/Conjectures/MolsTen/MotzkinQuantifiedMomentLatticeCertificate.lean) | 34 | 0 | `e821acb3f` |
| 758 | 哥德巴赫 | [`ExploreSmoothRoughDickmanComplementConservation`](lean/Conjectures/Goldbach/ExploreSmoothRoughDickmanComplementConservation.lean) | 33 | 0 | `82c951752` |
| 759 | BSD 猜想 | [`ShaAvImpossibleV1ShowTheory`](lean/Conjectures/Bsd/ShaAvImpossibleV1ShowTheory.lean) | 33 | 1 | `b90ec3d60` |
| 760 | MOLS(10) | [`MolsUpperBound`](lean/Conjectures/MolsTen/MolsUpperBound.lean) | 33 | 0 | `eeb64a2a3` |
| 761 | 经典论文开放问题 | [`MarkelDistinctTwoDvdExponent`](lean/Conjectures/PaperProblems/MarkelDistinctTwoDvdExponent.lean) | 33 | 0 | `08c5eb57e` |
| 762 | BSD 猜想 | [`ShaV2WearTheory`](lean/Conjectures/Bsd/ShaV2WearTheory.lean) | 33 | 1 | `5f7a35a0a` |
| 763 | 朗兰兹纲领 | [`AsaiSign`](lean/Conjectures/Langlands/AsaiSign.lean) | 33 | 0 | `47371f07a` |
| 764 | MOLS(10) | [`TribonacciFiberLanternCertificate`](lean/Conjectures/MolsTen/TribonacciFiberLanternCertificate.lean) | 33 | 0 | `069e5c93b` |
| 765 | MOLS(10) | [`SableOrchardCertificate`](lean/Conjectures/MolsTen/SableOrchardCertificate.lean) | 33 | 0 | `21abedac9` |
| 766 | 斯坦纳系 S(4,5,21) | [`PairHitFour`](lean/Conjectures/SteinerFourFiveTwentyOne/PairHitFour.lean) | 33 | 0 | `a75601dbf` |
| 767 | 函数域整体朗兰兹互反律与函子性 | [`DanusParabolicLatticeLift`](lean/Conjectures/LanglandsBridges/DanusParabolicLatticeLift.lean) | 33 | 0 | `7f8b1751e` |
| 768 | 函数域整体朗兰兹互反律与函子性 | [`DanusCoactionTwoTermExactness`](lean/Conjectures/LanglandsBridges/DanusCoactionTwoTermExactness.lean) | 33 | 0 | `f69c42844` |
| 769 | 函数域整体朗兰兹互反律与函子性 | [`DanusGenusOneBlockDescent`](lean/Conjectures/LanglandsBridges/DanusGenusOneBlockDescent.lean) | 33 | 0 | `c14f5d31f` |
| 770 | BSD 猜想 | [`ClosureC04ProvidepacerSlowGrowth`](lean/Conjectures/Bsd/ClosureC04ProvidepacerSlowGrowth.lean) | 32 | 1 | `a33e00c0c` |
| 771 | 哥德巴赫 | [`RedFifthDefectSpectrum`](lean/Conjectures/Goldbach/RedFifthDefectSpectrum.lean) | 32 | 1 | `691a0f0cb` |
| 772 | MOLS(10) | [`ElboIdentity`](lean/Conjectures/MolsTen/ElboIdentity.lean) | 32 | 0 | `b5d5db1f9` |
| 773 | 正方形有理距离点问题 | [`SignedCorner`](lean/Conjectures/RationalDistanceSquare/SignedCorner.lean) | 32 | 0 | `36e523c52` |
| 774 | 哥德巴赫 | [`AntOkpolyMonicLinearNoBinaryMonicIrreducibles`](lean/Conjectures/Goldbach/AntOkpolyMonicLinearNoBinaryMonicIrreducibles.lean) | 31 | 0 | `cf68e8557` |
| 775 | 经典论文开放问题 | [`MarkelDistinctInvertingSquare`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingSquare.lean) | 31 | 0 | `a6c76518a` |
| 776 | 经典论文开放问题 | [`MarkelDistinctClassCountGeThree`](lean/Conjectures/PaperProblems/MarkelDistinctClassCountGeThree.lean) | 31 | 0 | `924ebe387` |
| 777 | BSD 猜想 | [`WavebMixReachesEmptyDetection`](lean/Conjectures/Bsd/WavebMixReachesEmptyDetection.lean) | 31 | 1 | `403acf72b` |
| 778 | 哥德巴赫 | [`LiouvilleRed2MissedTargetCertificate`](lean/Conjectures/Goldbach/LiouvilleRed2MissedTargetCertificate.lean) | 31 | 0 | `d81903a1c` |
| 779 | 广义拉马努金猜想 | [`WeightNormPrescription`](lean/Conjectures/GeneralizedRamanujan/WeightNormPrescription.lean) | 31 | 0 | `69a3a314e` |
| 780 | MOLS(10) | [`TwentyFiveMomentRectangleRigidityCertificate`](lean/Conjectures/MolsTen/TwentyFiveMomentRectangleRigidityCertificate.lean) | 31 | 0 | `109a3e297` |
| 781 | 函数域整体朗兰兹互反律与函子性 | [`DanusRedundantCentralJets`](lean/Conjectures/LanglandsBridges/DanusRedundantCentralJets.lean) | 31 | 0 | `319eb0817` |
| 782 | 斯坦纳系 S(4,5,21) | [`LinkEightCut`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkEightCut.lean) | 31 | 0 | `84a7883dd` |
| 783 | MOLS(10) | [`HalfSubsquaresIntersectionBound`](lean/Conjectures/MolsTen/HalfSubsquaresIntersectionBound.lean) | 30 | 0 | `d86647191` |
| 784 | 广义拉马努金猜想 | [`JointAvoidance`](lean/Conjectures/GeneralizedRamanujan/JointAvoidance.lean) | 30 | 0 | `4b018ae45` |
| 785 | 广义拉马努金猜想 | [`CompactDeterminantTest`](lean/Conjectures/GeneralizedRamanujan/CompactDeterminantTest.lean) | 30 | 0 | `a8f4606eb` |
| 786 | BSD 猜想 | [`PortBsd386MassDispersion`](lean/Conjectures/Bsd/PortBsd386MassDispersion.lean) | 30 | 0 | `afc2afeef` |
| 787 | 哥德巴赫 | [`BlueRoughStripSmallRadicalSecondMomentCertificate`](lean/Conjectures/Goldbach/BlueRoughStripSmallRadicalSecondMomentCertificate.lean) | 30 | 0 | `d5cc63786` |
| 788 | arXiv 论文开放猜想 | [`EvenBandGroupedCoefficientSharpBudgetSynthesis`](lean/Conjectures/ArxivProblems/EvenBandGroupedCoefficientSharpBudgetSynthesis.lean) | 30 | 0 | `b45f247cb` |
| 789 | Kourovka 群论问题集 | [`UniformLogClassBoundOrderMulClassSizeDvdCard`](lean/Conjectures/Kourovka/UniformLogClassBoundOrderMulClassSizeDvdCard.lean) | 30 | 0 | `13f5648da` |
| 790 | 中心手稿 | [`HawthornValeCipher`](lean/Conjectures/CenterManuscripts/HawthornValeCipher.lean) | 30 | 0 | `b9bfc3db0` |
| 791 | MOLS(10) | [`BellPartitionMomentTapestryCertificate`](lean/Conjectures/MolsTen/BellPartitionMomentTapestryCertificate.lean) | 30 | 0 | `f9a7db8b3` |
| 792 | BSD 猜想 | [`PortArithmeticRadialOnehundredtwentyeightOnehundredtwentyninth`](lean/Conjectures/Bsd/PortArithmeticRadialOnehundredtwentyeightOnehundredtwentyninth.lean) | 30 | 0 | `74b7de483` |
| 793 | 函数域整体朗兰兹互反律与函子性 | [`DanusMovingRowDivisibility`](lean/Conjectures/LanglandsBridges/DanusMovingRowDivisibility.lean) | 30 | 0 | `77be5fb7d` |
| 794 | 斯坦纳系 S(4,5,21) | [`LinkClosedPairs`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkClosedPairs.lean) | 30 | 0 | `4d6dd4482` |
| 795 | 哥德巴赫 | [`AnfSparseTolevIntegerExponentObstruction`](lean/Conjectures/Goldbach/AnfSparseTolevIntegerExponentObstruction.lean) | 29 | 0 | `c9641d2df` |
| 796 | BSD 猜想 | [`ClosureP15RfIsCrossTotal`](lean/Conjectures/Bsd/ClosureP15RfIsCrossTotal.lean) | 29 | 1 | `5fb233c5c` |
| 797 | BSD 猜想 | [`WaveeP347TransferStepInterval`](lean/Conjectures/Bsd/WaveeP347TransferStepInterval.lean) | 29 | 4 | `7db35bc84` |
| 798 | BSD 猜想 | [`ClosureLabelEoqNewsvendorApi`](lean/Conjectures/Bsd/ClosureLabelEoqNewsvendorApi.lean) | 29 | 3 | `451553edd` |
| 799 | BSD 猜想 | [`PortArithmeticRadialOnehundredthirteenOnehundredfourteenth`](lean/Conjectures/Bsd/PortArithmeticRadialOnehundredthirteenOnehundredfourteenth.lean) | 29 | 0 | `4ef33af33` |
| 800 | 斯坦纳系 S(4,5,21) | [`LinkLastVertex`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkLastVertex.lean) | 29 | 0 | `fd672f138` |
| 801 | 哥德巴赫 | [`BsdClosureRadcomTwoCores`](lean/Conjectures/Goldbach/BsdClosureRadcomTwoCores.lean) | 28 | 0 | `1fa7f5117` |
| 802 | 哥德巴赫 | [`BsdClosureSeedProductionPnt`](lean/Conjectures/Goldbach/BsdClosureSeedProductionPnt.lean) | 28 | 0 | `9f60dcb94` |
| 803 | MOLS(10) | [`AzumaMartingaleVarianceIdentity`](lean/Conjectures/MolsTen/AzumaMartingaleVarianceIdentity.lean) | 28 | 0 | `e5a68b438` |
| 804 | BSD 猜想 | [`ClosureLabelShamirLagrangeApi`](lean/Conjectures/Bsd/ClosureLabelShamirLagrangeApi.lean) | 28 | 3 | `8c4f5d6e6` |
| 805 | BSD 猜想 | [`ClosureHwBudgetsDivert`](lean/Conjectures/Bsd/ClosureHwBudgetsDivert.lean) | 27 | 1 | `3fe2d473c` |
| 806 | 经典论文开放问题 | [`GiugaPrescribedEightFactorValues`](lean/Conjectures/PaperProblems/GiugaPrescribedEightFactorValues.lean) | 27 | 0 | `e54aa426e` |
| 807 | MOLS(10) | [`TransversalPartitionMate`](lean/Conjectures/MolsTen/TransversalPartitionMate.lean) | 27 | 0 | `4ee8018fd` |
| 808 | BSD 猜想 | [`ShaAvArenaEdgeCatalan`](lean/Conjectures/Bsd/ShaAvArenaEdgeCatalan.lean) | 27 | 3 | `1720a13a6` |
| 809 | MOLS(10) | [`EffectiveResistanceEnergyIdentity`](lean/Conjectures/MolsTen/EffectiveResistanceEnergyIdentity.lean) | 27 | 0 | `2475e7dfa` |
| 810 | 朗兰兹纲领 | [`CentralQuotient`](lean/Conjectures/Langlands/CentralQuotient.lean) | 27 | 0 | `14871ab7d` |
| 811 | BSD 猜想 | [`ClosureLabelOrderstatSpacingApi`](lean/Conjectures/Bsd/ClosureLabelOrderstatSpacingApi.lean) | 27 | 3 | `7b9fe5553` |
| 812 | BSD 猜想 | [`PortCertifiedWeakComponent`](lean/Conjectures/Bsd/PortCertifiedWeakComponent.lean) | 27 | 0 | `49a9f978f` |
| 813 | 斯坦纳系 S(4,5,21) | [`LinkShortCut`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkShortCut.lean) | 27 | 0 | `cc4022125` |
| 814 | 斯坦纳系 S(4,5,21) | [`LinkSplitWitness`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkSplitWitness.lean) | 27 | 0 | `e86878e85` |
| 815 | 哥德巴赫 | [`AnfSparseMissingDigit1CarryObstruction`](lean/Conjectures/Goldbach/AnfSparseMissingDigit1CarryObstruction.lean) | 26 | 0 | `e7fffce3a` |
| 816 | 哥德巴赫 | [`BsdClosureRadcomExpMulLe`](lean/Conjectures/Goldbach/BsdClosureRadcomExpMulLe.lean) | 26 | 0 | `d38aa252e` |
| 817 | BSD 猜想 | [`BridgeLowerEcMrpC11C13ToShort`](lean/Conjectures/Bsd/BridgeLowerEcMrpC11C13ToShort.lean) | 26 | 1 | `0c7d8e60b` |
| 818 | 中心手稿 | [`ChenDyadicRestriction`](lean/Conjectures/CenterManuscripts/ChenDyadicRestriction.lean) | 26 | 0 | `cd92e2c02` |
| 819 | BSD 猜想 | [`WaveeP347TransferStepdataNormalization`](lean/Conjectures/Bsd/WaveeP347TransferStepdataNormalization.lean) | 26 | 4 | `b6d328b22` |
| 820 | BSD 猜想 | [`WaveeP347TransferStepTelescoping`](lean/Conjectures/Bsd/WaveeP347TransferStepTelescoping.lean) | 26 | 4 | `d7ab5e853` |
| 821 | BSD 猜想 | [`ClosureLabelCopulaFrechetApi`](lean/Conjectures/Bsd/ClosureLabelCopulaFrechetApi.lean) | 26 | 3 | `c2d0a5423` |
| 822 | 广义拉马努金猜想 | [`TorsorLayerCorrection`](lean/Conjectures/GeneralizedRamanujan/TorsorLayerCorrection.lean) | 26 | 0 | `f559de6fb` |
| 823 | 经典论文开放问题 | [`MarkelDistinctProductOneThirteenthFifteenthPairOdd1`](lean/Conjectures/PaperProblems/MarkelDistinctProductOneThirteenthFifteenthPairOdd1.lean) | 26 | 0 | `dbb2a214c` |
| 824 | MOLS(10) | [`ViterbiPathProductBound`](lean/Conjectures/MolsTen/ViterbiPathProductBound.lean) | 26 | 0 | `99cd5b8fe` |
| 825 | 函数域整体朗兰兹互反律与函子性 | [`DanusPermutedVertexTrace`](lean/Conjectures/LanglandsBridges/DanusPermutedVertexTrace.lean) | 26 | 0 | `38a0d512f` |
| 826 | 斯坦纳系 S(4,5,21) | [`LinkInsideTriples`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkInsideTriples.lean) | 26 | 0 | `a388dac9c` |
| 827 | 斯坦纳系 S(4,5,21) | [`LinkLongCut`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkLongCut.lean) | 26 | 0 | `3089cea66` |
| 828 | 经典论文开放问题 | [`MarkelDistinctInvertingPowers`](lean/Conjectures/PaperProblems/MarkelDistinctInvertingPowers.lean) | 25 | 0 | `7d0483b56` |
| 829 | 广义拉马努金猜想 | [`CompletionTransport`](lean/Conjectures/GeneralizedRamanujan/CompletionTransport.lean) | 25 | 1 | `035ff2397` |
| 830 | 广义拉马努金猜想 | [`DeligneRootGeneration`](lean/Conjectures/GeneralizedRamanujan/DeligneRootGeneration.lean) | 25 | 0 | `f0b5f4465` |
| 831 | 广义拉马努金猜想 | [`FiniteResidueAgreement`](lean/Conjectures/GeneralizedRamanujan/FiniteResidueAgreement.lean) | 25 | 0 | `c03b2c0ee` |
| 832 | 函数域整体朗兰兹互反律与函子性 | [`DanusFourOrderGraphTerm`](lean/Conjectures/LanglandsBridges/DanusFourOrderGraphTerm.lean) | 25 | 0 | `e67bb273b` |
| 833 | 斯坦纳系 S(4,5,21) | [`LinkOutsideEdges`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkOutsideEdges.lean) | 25 | 0 | `55e2e8d1a` |
| 834 | 经典论文开放问题 | [`MarkelDistinctExistsOddPrimeDvd`](lean/Conjectures/PaperProblems/MarkelDistinctExistsOddPrimeDvd.lean) | 24 | 0 | `6c0966826` |
| 835 | BSD 猜想 | [`WavefC09SkyVolBlockSwapBound`](lean/Conjectures/Bsd/WavefC09SkyVolBlockSwapBound.lean) | 24 | 1 | `4b6350bec` |
| 836 | BSD 猜想 | [`ClosureLabelAndersonAccelerationApi`](lean/Conjectures/Bsd/ClosureLabelAndersonAccelerationApi.lean) | 24 | 3 | `b79be19da` |
| 837 | MOLS(10) | [`MerkleTreeProofCountingBound`](lean/Conjectures/MolsTen/MerkleTreeProofCountingBound.lean) | 24 | 0 | `e36359479` |
| 838 | BSD 猜想 | [`ClosureLabelPaddedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelPaddedMergeSortApi.lean) | 24 | 3 | `e22671038` |
| 839 | BSD 猜想 | [`W28ValidTransportPriceBoundUnifiedYkerTaylorGlobalJetHarmonic`](lean/Conjectures/Bsd/W28ValidTransportPriceBoundUnifiedYkerTaylorGlobalJetHarmonic.lean) | 24 | 2 | `b5922a8c0` |
| 840 | 斯坦纳系 S(4,5,21) | [`LinkSecondSix`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkSecondSix.lean) | 24 | 0 | `2690fe648` |
| 841 | 斯坦纳系 S(4,5,21) | [`LinkOutsideDichotomy`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkOutsideDichotomy.lean) | 24 | 0 | `3b7b0939d` |
| 842 | 哥德巴赫 | [`GouModFourSmallPrimeSquareMultipliersProductModFour`](lean/Conjectures/Goldbach/GouModFourSmallPrimeSquareMultipliersProductModFour.lean) | 24 | 0 | `4d902f455` |
| 843 | 广义拉马努金猜想 | [`DeligneWeilRecovery`](lean/Conjectures/GeneralizedRamanujan/DeligneWeilRecovery.lean) | 23 | 0 | `ca5d631af` |
| 844 | MOLS(10) | [`NoOrthogonalPairOrderTwo`](lean/Conjectures/MolsTen/NoOrthogonalPairOrderTwo.lean) | 22 | 0 | `32c50c23f` |
| 845 | BSD 猜想 | [`WavebMixRestorationCoreReductionV2`](lean/Conjectures/Bsd/WavebMixRestorationCoreReductionV2.lean) | 22 | 1 | `f50581cb2` |
| 846 | BSD 猜想 | [`ShaAvArenaEdgeMatching`](lean/Conjectures/Bsd/ShaAvArenaEdgeMatching.lean) | 22 | 3 | `8dbd9a554` |
| 847 | BSD 猜想 | [`ShaAvArenaEdgeCovering`](lean/Conjectures/Bsd/ShaAvArenaEdgeCovering.lean) | 22 | 3 | `a7bf76e25` |
| 848 | Kourovka 群论问题集 | [`UniformLogClassBoundProductCard`](lean/Conjectures/Kourovka/UniformLogClassBoundProductCard.lean) | 22 | 0 | `72054af11` |
| 849 | 斯坦纳系 S(4,5,21) | [`PairCount51`](lean/Conjectures/SteinerFourFiveTwentyOne/PairCount51.lean) | 22 | 0 | `bece9af66` |
| 850 | 斯坦纳系 S(4,5,21) | [`LinkClosedInter`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkClosedInter.lean) | 22 | 0 | `3ec350e21` |
| 851 | 斯坦纳系 S(4,5,21) | [`LinkSingleCycle`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkSingleCycle.lean) | 22 | 0 | `07511091f` |
| 852 | 正方形有理距离点问题 | [`ThirteenClasses`](lean/Conjectures/RationalDistanceSquare/ThirteenClasses.lean) | 22 | 0 | `334f11719` |
| 853 | BSD 猜想 | [`ClosureMegaMixReturnsThm`](lean/Conjectures/Bsd/ClosureMegaMixReturnsThm.lean) | 21 | 1 | `99b27e41c` |
| 854 | 朗兰兹纲领 | [`EllipticImage`](lean/Conjectures/Langlands/EllipticImage.lean) | 21 | 0 | `59050ef75` |
| 855 | MOLS(10) | [`PagerankStationaryConservationIdentity`](lean/Conjectures/MolsTen/PagerankStationaryConservationIdentity.lean) | 21 | 0 | `d1ad7adfd` |
| 856 | MOLS(10) | [`JacksonNetworkTrafficEquationIdentity`](lean/Conjectures/MolsTen/JacksonNetworkTrafficEquationIdentity.lean) | 21 | 0 | `d76ff1387` |
| 857 | MOLS(10) | [`GradientClippingNormScalingBound`](lean/Conjectures/MolsTen/GradientClippingNormScalingBound.lean) | 21 | 0 | `4e4d2aa2b` |
| 858 | 中心手稿 | [`RankWeakBsdFromEntireOrderBounds`](lean/Conjectures/CenterManuscripts/RankWeakBsdFromEntireOrderBounds.lean) | 21 | 0 | `d3eb55878` |
| 859 | 哥德巴赫 | [`AlpogePrimeConductorSquarefreeDivisor`](lean/Conjectures/Goldbach/AlpogePrimeConductorSquarefreeDivisor.lean) | 21 | 0 | `c7c4eb2db` |
| 860 | 中心手稿 | [`LocalDenominatorPrecision`](lean/Conjectures/CenterManuscripts/LocalDenominatorPrecision.lean) | 20 | 0 | `d4e76e0a2` |
| 861 | 中心手稿 | [`LocalCosetWitnessBound`](lean/Conjectures/CenterManuscripts/LocalCosetWitnessBound.lean) | 20 | 0 | `5849d2800` |
| 862 | BSD 猜想（反驳） | [`Refute692898810d69e8d2783c6428`](lean/Conjectures/Cuts/Refute692898810d69e8d2783c6428.lean) | 20 | 1 | `951372864` |
| 863 | 经典论文开放问题 | [`GiugaPrescribedSmallValues`](lean/Conjectures/PaperProblems/GiugaPrescribedSmallValues.lean) | 20 | 0 | `1c63eb631` |
| 864 | BSD 猜想 | [`LowerP317BookCompactTheoryV2`](lean/Conjectures/Bsd/LowerP317BookCompactTheoryV2.lean) | 20 | 1 | `cdc6e2249` |
| 865 | 经典论文开放问题 | [`MarkelDistinctCommutatorNeBot`](lean/Conjectures/PaperProblems/MarkelDistinctCommutatorNeBot.lean) | 20 | 0 | `1a85a1aad` |
| 866 | 朗兰兹纲领 | [`OddAlternating`](lean/Conjectures/Langlands/OddAlternating.lean) | 20 | 0 | `3d8d6ac77` |
| 867 | 广义拉马努金猜想 | [`DeterminantDefect`](lean/Conjectures/GeneralizedRamanujan/DeterminantDefect.lean) | 20 | 0 | `e73546cd9` |
| 868 | 广义拉马努金猜想 | [`DegreeResidues`](lean/Conjectures/GeneralizedRamanujan/DegreeResidues.lean) | 20 | 0 | `499a0ea17` |
| 869 | BSD 猜想 | [`ClosureLabelSimpsonRuleApi`](lean/Conjectures/Bsd/ClosureLabelSimpsonRuleApi.lean) | 20 | 3 | `983168e36` |
| 870 | 哥德巴赫 | [`FocusThreeBandCostIdentity`](lean/Conjectures/Goldbach/FocusThreeBandCostIdentity.lean) | 20 | 0 | `f20b38905` |
| 871 | BSD 猜想 | [`PortWeakNumberFieldOfComponents`](lean/Conjectures/Bsd/PortWeakNumberFieldOfComponents.lean) | 20 | 0 | `a40749d17` |
| 872 | BSD 猜想 | [`PortCertifiedWeakRationalOrderNumberFieldShaLeadingRational`](lean/Conjectures/Bsd/PortCertifiedWeakRationalOrderNumberFieldShaLeadingRational.lean) | 20 | 0 | `2bee7b55a` |
| 873 | 函数域整体朗兰兹互反律与函子性 | [`DanusOppositionCentralSplitting`](lean/Conjectures/LanglandsBridges/DanusOppositionCentralSplitting.lean) | 20 | 0 | `9a7e5205b` |
| 874 | BSD 猜想 | [`ClosureMegaMixTransferApi`](lean/Conjectures/Bsd/ClosureMegaMixTransferApi.lean) | 19 | 1 | `7249e97bd` |
| 875 | BSD 猜想 | [`ClosureMegaMixComparisonThm`](lean/Conjectures/Bsd/ClosureMegaMixComparisonThm.lean) | 19 | 1 | `33a9af781` |
| 876 | BSD 猜想 | [`ClosureMegaMixConstruction`](lean/Conjectures/Bsd/ClosureMegaMixConstruction.lean) | 19 | 1 | `4eecddd2e` |
| 877 | BSD 猜想 | [`WaveeP347TransferPipelineReduction`](lean/Conjectures/Bsd/WaveeP347TransferPipelineReduction.lean) | 19 | 4 | `4e529f80e` |
| 878 | MOLS(10) | [`OddOrderGroupOrthogonalMate`](lean/Conjectures/MolsTen/OddOrderGroupOrthogonalMate.lean) | 19 | 0 | `425e073eb` |
| 879 | BSD 猜想 | [`WavefC09SkyVolCalculus`](lean/Conjectures/Bsd/WavefC09SkyVolCalculus.lean) | 19 | 1 | `5138640dd` |
| 880 | BSD 猜想 | [`LowerP277C07OperationTheoryV2`](lean/Conjectures/Bsd/LowerP277C07OperationTheoryV2.lean) | 19 | 1 | `4fbe5524b` |
| 881 | 朗兰兹纲领 | [`AsaiConjugation`](lean/Conjectures/Langlands/AsaiConjugation.lean) | 19 | 0 | `63ed1335b` |
| 882 | BSD 猜想 | [`ClosureLabelCouponCrpApi`](lean/Conjectures/Bsd/ClosureLabelCouponCrpApi.lean) | 19 | 3 | `48bb0fb6f` |
| 883 | MOLS(10) | [`WeightDecayShrinkageIdentity`](lean/Conjectures/MolsTen/WeightDecayShrinkageIdentity.lean) | 19 | 0 | `38b5a0454` |
| 884 | MOLS(10) | [`DeltaEncodingTelescopingIdentity`](lean/Conjectures/MolsTen/DeltaEncodingTelescopingIdentity.lean) | 19 | 0 | `0e61feb1a` |
| 885 | MOLS(10) | [`BatchNormalizationVarianceIdentity`](lean/Conjectures/MolsTen/BatchNormalizationVarianceIdentity.lean) | 19 | 0 | `1618a12cb` |
| 886 | MOLS(10) | [`SampleCompressionPredictorPigeonholeCertificate`](lean/Conjectures/MolsTen/SampleCompressionPredictorPigeonholeCertificate.lean) | 19 | 0 | `b8f7847c8` |
| 887 | 哥德巴赫 | [`BsdClosureRadcomSeedC03bCoh`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03bCoh.lean) | 18 | 0 | `fae2e91b1` |
| 888 | BSD 猜想 | [`ClosureHwLayoutAssemblyExists`](lean/Conjectures/Bsd/ClosureHwLayoutAssemblyExists.lean) | 18 | 3 | `71f057ec7` |
| 889 | MOLS(10) | [`BloomFilterOccupancyBound`](lean/Conjectures/MolsTen/BloomFilterOccupancyBound.lean) | 18 | 0 | `d59f90093` |
| 890 | arXiv 论文开放猜想 | [`EvenBandGcdAssembly`](lean/Conjectures/ArxivProblems/EvenBandGcdAssembly.lean) | 18 | 0 | `910f2b724` |
| 891 | 零错误容量与覆盖码 | [`ProductIndependentSetCertificate`](lean/Conjectures/ZeroErrorCodes/ProductIndependentSetCertificate.lean) | 18 | 0 | `7548f1a43` |
| 892 | BSD 猜想 | [`DeltaMinNonzeroApi`](lean/Conjectures/Bsd/DeltaMinNonzeroApi.lean) | 18 | 0 | `a65eba9c6` |
| 893 | 中心手稿 | [`DamsonSorrelThicket`](lean/Conjectures/CenterManuscripts/DamsonSorrelThicket.lean) | 18 | 0 | `6dbe78024` |
| 894 | 斯坦纳系 S(4,5,21) | [`LinkSaturatedCut`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkSaturatedCut.lean) | 18 | 0 | `feb23b9f6` |
| 895 | 哥德巴赫 | [`BlueRoughStripOddComplementDyadic`](lean/Conjectures/Goldbach/BlueRoughStripOddComplementDyadic.lean) | 18 | 0 | `efd8282ce` |
| 896 | 哥德巴赫 | [`AlpogeRamifiedSquaredDivisorConductor`](lean/Conjectures/Goldbach/AlpogeRamifiedSquaredDivisorConductor.lean) | 18 | 0 | `58e004f3c` |
| 897 | 哥德巴赫 | [`AnfHlpowerHongzeLiPrimeTwoPrimeSqSqueeze`](lean/Conjectures/Goldbach/AnfHlpowerHongzeLiPrimeTwoPrimeSqSqueeze.lean) | 18 | 0 | `961d82a63` |
| 898 | 哥德巴赫 | [`BsdClosureRadcomSeedC03aCat`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedC03aCat.lean) | 17 | 0 | `380662fdb` |
| 899 | 哥德巴赫 | [`BsdClosureRadcomSeedEcTowerA`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerA.lean) | 17 | 0 | `6c0a2fc26` |
| 900 | BSD 猜想 | [`ClosureEctowerStandardDoubledOfZeroDiagonal`](lean/Conjectures/Bsd/ClosureEctowerStandardDoubledOfZeroDiagonal.lean) | 17 | 1 | `008b82a2f` |
| 901 | BSD 猜想 | [`ShaV3DescentAndReduceToSeed`](lean/Conjectures/Bsd/ShaV3DescentAndReduceToSeed.lean) | 17 | 1 | `f89e5b992` |
| 902 | MOLS(10) | [`AbelianOrthomorphismMate`](lean/Conjectures/MolsTen/AbelianOrthomorphismMate.lean) | 17 | 0 | `03e08cbd5` |
| 903 | BSD 猜想 | [`LowerFinalHorizRealizeContract`](lean/Conjectures/Bsd/LowerFinalHorizRealizeContract.lean) | 17 | 1 | `6c5542608` |
| 904 | 朗兰兹纲领 | [`ConeTail`](lean/Conjectures/Langlands/ConeTail.lean) | 17 | 0 | `5b1f11c01` |
| 905 | MOLS(10) | [`RingAllReduceCommunicationCountingIdentity`](lean/Conjectures/MolsTen/RingAllReduceCommunicationCountingIdentity.lean) | 17 | 0 | `3944d02e8` |
| 906 | BSD 猜想 | [`ClosureLabelFibonacciMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelFibonacciMergeSortApi.lean) | 17 | 3 | `3ba00b992` |
| 907 | Kourovka 群论问题集 | [`UniformLogClassBoundAbelianLogClassBound`](lean/Conjectures/Kourovka/UniformLogClassBoundAbelianLogClassBound.lean) | 17 | 0 | `53aaa0794` |
| 908 | 哥德巴赫 | [`LiLiuWindowSignedObstructionCertificate`](lean/Conjectures/Goldbach/LiLiuWindowSignedObstructionCertificate.lean) | 17 | 0 | `0fd43aeaf` |
| 909 | 中心手稿 | [`SlateHeronCompass`](lean/Conjectures/CenterManuscripts/SlateHeronCompass.lean) | 17 | 0 | `a909ff750` |
| 910 | 函数域整体朗兰兹互反律与函子性 | [`DanusStalkTensorReflection`](lean/Conjectures/LanglandsBridges/DanusStalkTensorReflection.lean) | 17 | 0 | `dd6c6264d` |
| 911 | 斯坦纳系 S(4,5,21) | [`LinkClosedEven`](lean/Conjectures/SteinerFourFiveTwentyOne/LinkClosedEven.lean) | 17 | 0 | `6334c092d` |
| 912 | 哥德巴赫 | [`AlpogeErhPairParitySeparation`](lean/Conjectures/Goldbach/AlpogeErhPairParitySeparation.lean) | 17 | 0 | `ac21e920d` |
| 913 | 哥德巴赫 | [`AlpogeAquilaUltralongCofactorCoprimeProduct`](lean/Conjectures/Goldbach/AlpogeAquilaUltralongCofactorCoprimeProduct.lean) | 17 | 0 | `82df80739` |
| 914 | 正方形有理距离点问题 | [`FiveClasses`](lean/Conjectures/RationalDistanceSquare/FiveClasses.lean) | 17 | 0 | `56e61a054` |
| 915 | 正方形有理距离点问题 | [`ElevenClasses`](lean/Conjectures/RationalDistanceSquare/ElevenClasses.lean) | 17 | 0 | `af8199f86` |
| 916 | 哥德巴赫 | [`ExploreExplicitFormulaOffLineZeroContributionSplit`](lean/Conjectures/Goldbach/ExploreExplicitFormulaOffLineZeroContributionSplit.lean) | 16 | 0 | `9bcd9471c` |
| 917 | 朗兰兹纲领 | [`DiscriminantCharacter`](lean/Conjectures/Langlands/DiscriminantCharacter.lean) | 16 | 0 | `da6a4c354` |
| 918 | BSD 猜想 | [`ClosureLabelCrtGarnerApi`](lean/Conjectures/Bsd/ClosureLabelCrtGarnerApi.lean) | 16 | 3 | `4c58bff65` |
| 919 | MOLS(10) | [`LookaheadSlowWeightIdentity`](lean/Conjectures/MolsTen/LookaheadSlowWeightIdentity.lean) | 16 | 0 | `edca9d7e7` |
| 920 | BSD 猜想 | [`ClosureLabelBronzedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBronzedMergeSortApi.lean) | 16 | 3 | `4eae77fe9` |
| 921 | BSD 猜想 | [`ClosureLabelShavedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelShavedMergeSortApi.lean) | 16 | 3 | `4f014656f` |
| 922 | BSD 猜想 | [`ClosureHwSignedCancellationExcess`](lean/Conjectures/Bsd/ClosureHwSignedCancellationExcess.lean) | 16 | 1 | `5cb7a1d0f` |
| 923 | BSD 猜想 | [`WavecChartColumnsWeave`](lean/Conjectures/Bsd/WavecChartColumnsWeave.lean) | 15 | 1 | `0f56b058c` |
| 924 | BSD 猜想（反驳） | [`Refute1cbb3d9ab52e56b8eb16aa9d`](lean/Conjectures/Cuts/Refute1cbb3d9ab52e56b8eb16aa9d.lean) | 15 | 1 | `0788aba2a` |
| 925 | 3n+1（考拉兹）猜想 | [`SyracuseValuationResidues`](lean/Conjectures/Collatz/SyracuseValuationResidues.lean) | 15 | 0 | `3fd8550d5` |
| 926 | BSD 猜想 | [`LowerFinalShortCurveAdapter`](lean/Conjectures/Bsd/LowerFinalShortCurveAdapter.lean) | 15 | 1 | `d6d7c9df9` |
| 927 | 广义拉马努金猜想 | [`LatticeDifference`](lean/Conjectures/GeneralizedRamanujan/LatticeDifference.lean) | 15 | 0 | `b6a1db1a8` |
| 928 | 朗兰兹纲领 | [`OuterProjection`](lean/Conjectures/Langlands/OuterProjection.lean) | 15 | 0 | `2fd6d9c84` |
| 929 | BSD 猜想 | [`ClosureLabelSqrtDecompositionApi`](lean/Conjectures/Bsd/ClosureLabelSqrtDecompositionApi.lean) | 15 | 3 | `358c84033` |
| 930 | BSD 猜想 | [`ClosureLabelOscillatingMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelOscillatingMergeSortApi.lean) | 15 | 3 | `887c0726f` |
| 931 | MOLS(10) | [`ExponentialMovingAverageIdentity`](lean/Conjectures/MolsTen/ExponentialMovingAverageIdentity.lean) | 15 | 0 | `394177245` |
| 932 | MOLS(10) | [`FiniteElementStiffnessAssemblyIdentity`](lean/Conjectures/MolsTen/FiniteElementStiffnessAssemblyIdentity.lean) | 15 | 0 | `a903acab1` |
| 933 | arXiv 论文开放猜想 | [`CayleyFourCoveredCasesAssemblyColoring`](lean/Conjectures/ArxivProblems/CayleyFourCoveredCasesAssemblyColoring.lean) | 15 | 3 | `3abb0b6f4` |
| 934 | BSD 猜想 | [`PortCertifiedWeakRational`](lean/Conjectures/Bsd/PortCertifiedWeakRational.lean) | 15 | 0 | `622aca67e` |
| 935 | 中心手稿 | [`CedarQuillMeadow`](lean/Conjectures/CenterManuscripts/CedarQuillMeadow.lean) | 15 | 0 | `0f67ec578` |
| 936 | 哥德巴赫 | [`BsdClosureRadcomSeedEcTowerB`](lean/Conjectures/Goldbach/BsdClosureRadcomSeedEcTowerB.lean) | 14 | 0 | `eb390be5e` |
| 937 | MOLS(10) | [`OddOrderGroupCompleteMappingExplicit`](lean/Conjectures/MolsTen/OddOrderGroupCompleteMappingExplicit.lean) | 14 | 0 | `b871126dd` |
| 938 | 朗兰兹纲领 | [`AsaiSquare`](lean/Conjectures/Langlands/AsaiSquare.lean) | 14 | 0 | `45e3f20e0` |
| 939 | MOLS(10) | [`DiscreteHarmonicMaximumPrinciple`](lean/Conjectures/MolsTen/DiscreteHarmonicMaximumPrinciple.lean) | 14 | 0 | `2e6be67a3` |
| 940 | MOLS(10) | [`AstarHeuristicConsistencyBound`](lean/Conjectures/MolsTen/AstarHeuristicConsistencyBound.lean) | 14 | 0 | `e7537645b` |
| 941 | MOLS(10) | [`VolumeRenderingWeightIdentity`](lean/Conjectures/MolsTen/VolumeRenderingWeightIdentity.lean) | 14 | 0 | `b66c373ac` |
| 942 | BSD 猜想 | [`ClosureLabelBrushedMergeSortApi`](lean/Conjectures/Bsd/ClosureLabelBrushedMergeSortApi.lean) | 14 | 3 | `2808e9874` |
| 943 | BSD 猜想 | [`ShaAvArenaEdgeFreivalds`](lean/Conjectures/Bsd/ShaAvArenaEdgeFreivalds.lean) | 14 | 3 | `b0736feb5` |
| 944 | 高斯整数 Beal 方程 | [`QuarticElevenNormBound`](lean/Conjectures/GaussianBeal/QuarticElevenNormBound.lean) | 14 | 0 | `9c99c9ba3` |
| 945 | BSD 猜想 | [`PortLfunctionRationalOfNumberField`](lean/Conjectures/Bsd/PortLfunctionRationalOfNumberField.lean) | 14 | 0 | `5d9532138` |
| 946 | 哥德巴赫 | [`FiniteMinorFixed105DstarCertificate`](lean/Conjectures/Goldbach/FiniteMinorFixed105DstarCertificate.lean) | 14 | 0 | `5394bb63b` |
| 947 | 哥德巴赫 | [`RoughGaussianOrderedCollisionUpperCertificate`](lean/Conjectures/Goldbach/RoughGaussianOrderedCollisionUpperCertificate.lean) | 14 | 0 | `9680185af` |
| 948 | 哥德巴赫 | [`AlpogeConditionalHalfSplitSeparation`](lean/Conjectures/Goldbach/AlpogeConditionalHalfSplitSeparation.lean) | 14 | 0 | `525639ad2` |
| 949 | 哥德巴赫 | [`AlpogeAquilaCofactorCoprimeSplit`](lean/Conjectures/Goldbach/AlpogeAquilaCofactorCoprimeSplit.lean) | 14 | 0 | `9ec406a64` |
| 950 | 中心手稿 | [`UnitEnlargeSupport`](lean/Conjectures/CenterManuscripts/UnitEnlargeSupport.lean) | 13 | 0 | `3f97cddf3` |
| 951 | 哥德巴赫 | [`LiouvilleDoubleSquareFactorInvariant`](lean/Conjectures/Goldbach/LiouvilleDoubleSquareFactorInvariant.lean) | 13 | 0 | `cbab10eb5` |
| 952 | MOLS(10) | [`NormalizedSecondRowDerangement`](lean/Conjectures/MolsTen/NormalizedSecondRowDerangement.lean) | 13 | 0 | `7a4a4c921` |
| 953 | MOLS(10) | [`OddOrderCompleteMapping`](lean/Conjectures/MolsTen/OddOrderCompleteMapping.lean) | 13 | 0 | `0d9d84b42` |
| 954 | MOLS(10) | [`LatinSymbolExistsUnique`](lean/Conjectures/MolsTen/LatinSymbolExistsUnique.lean) | 13 | 0 | `be765fd66` |
| 955 | MOLS(10) | [`PriceEquation`](lean/Conjectures/MolsTen/PriceEquation.lean) | 13 | 0 | `7d7b265e8` |
| 956 | 广义拉马努金猜想 | [`ExtremeWeight`](lean/Conjectures/GeneralizedRamanujan/ExtremeWeight.lean) | 13 | 0 | `1389f3e01` |
| 957 | 广义拉马努金猜想 | [`DegreeTwist`](lean/Conjectures/GeneralizedRamanujan/DegreeTwist.lean) | 13 | 0 | `b0b476bea` |
| 958 | MOLS(10) | [`ProximalPolicyClippingCertificate`](lean/Conjectures/MolsTen/ProximalPolicyClippingCertificate.lean) | 13 | 0 | `d5c33fd80` |
| 959 | MOLS(10) | [`MixtureOfExpertsRoutingCountingBound`](lean/Conjectures/MolsTen/MixtureOfExpertsRoutingCountingBound.lean) | 13 | 0 | `e092b6a68` |
| 960 | MOLS(10) | [`LdpcParityCheckDoubleCountingBound`](lean/Conjectures/MolsTen/LdpcParityCheckDoubleCountingBound.lean) | 13 | 0 | `c62dedfde` |
| 961 | MOLS(10) | [`OrthogonalLatinSquarePairBijectionCertificate`](lean/Conjectures/MolsTen/OrthogonalLatinSquarePairBijectionCertificate.lean) | 13 | 0 | `ef0cd64de` |
| 962 | MOLS(10) | [`SymbolPermutationOrthogonalityCertificate`](lean/Conjectures/MolsTen/SymbolPermutationOrthogonalityCertificate.lean) | 13 | 0 | `efc4898ea` |
| 963 | 哥德巴赫 | [`Chi4StaggeredSieveUniformMarginCertificate`](lean/Conjectures/Goldbach/Chi4StaggeredSieveUniformMarginCertificate.lean) | 13 | 0 | `17a25e2b9` |
| 964 | 哥德巴赫 | [`AlpogeDetectiveMicroarcHalfOdd`](lean/Conjectures/Goldbach/AlpogeDetectiveMicroarcHalfOdd.lean) | 13 | 0 | `b43148002` |
| 965 | 哥德巴赫 | [`LinnikTwoCarryShortPrimeFirstMomentUniqueHalving`](lean/Conjectures/Goldbach/LinnikTwoCarryShortPrimeFirstMomentUniqueHalving.lean) | 13 | 0 | `a2a018d64` |
| 966 | 哥德巴赫 | [`BsdClosureRadcomDerivRightShift`](lean/Conjectures/Goldbach/BsdClosureRadcomDerivRightShift.lean) | 12 | 0 | `32afe6cbf` |
| 967 | 哥德巴赫 | [`BsdClosureEcSlopeOfNe`](lean/Conjectures/Goldbach/BsdClosureEcSlopeOfNe.lean) | 12 | 0 | `bffe10dbf` |
| 968 | MOLS(10) | [`GradientDescentLemma`](lean/Conjectures/MolsTen/GradientDescentLemma.lean) | 12 | 0 | `0a216ca8a` |
| 969 | 广义拉马努金猜想 | [`OpenOrbit`](lean/Conjectures/GeneralizedRamanujan/OpenOrbit.lean) | 12 | 0 | `597fa2a52` |
| 970 | 朗兰兹纲领 | [`TensorSpectrum`](lean/Conjectures/Langlands/TensorSpectrum.lean) | 12 | 0 | `22d571bd0` |
| 971 | 朗兰兹纲领 | [`CocycleLaw`](lean/Conjectures/Langlands/CocycleLaw.lean) | 12 | 0 | `055b4755e` |
| 972 | 朗兰兹纲领（反驳） | [`Refute1ae7de938d8943b77b773b2a`](lean/Conjectures/Cuts/Refute1ae7de938d8943b77b773b2a.lean) | 12 | 0 | `3fbc877f2` |
| 973 | MOLS(10) | [`SpectralNormalizationScalingBound`](lean/Conjectures/MolsTen/SpectralNormalizationScalingBound.lean) | 12 | 0 | `f5537f85f` |
| 974 | MOLS(10) | [`LsmCompactionGeometricBound`](lean/Conjectures/MolsTen/LsmCompactionGeometricBound.lean) | 12 | 0 | `9e107d51f` |
| 975 | MOLS(10) | [`AdaptiveComputationHaltingBound`](lean/Conjectures/MolsTen/AdaptiveComputationHaltingBound.lean) | 12 | 0 | `459753a19` |
| 976 | 中心手稿 | [`HqqPairedTwistsPtWitnessNe`](lean/Conjectures/CenterManuscripts/HqqPairedTwistsPtWitnessNe.lean) | 12 | 0 | `cd05982ee` |
| 977 | 哥德巴赫 | [`LiLiuMissPositiveRankCertificate`](lean/Conjectures/Goldbach/LiLiuMissPositiveRankCertificate.lean) | 12 | 0 | `829355f56` |
| 978 | 哥德巴赫 | [`BlueType2B22FarGapResidualCertificate`](lean/Conjectures/Goldbach/BlueType2B22FarGapResidualCertificate.lean) | 12 | 0 | `6a1309645` |
| 979 | 哥德巴赫 | [`TernaryWitnessPrimeMidpointInsertionCertificate`](lean/Conjectures/Goldbach/TernaryWitnessPrimeMidpointInsertionCertificate.lean) | 12 | 0 | `aa8ee0135` |
| 980 | 哥德巴赫 | [`B13NondividingResidueOuterCertificate`](lean/Conjectures/Goldbach/B13NondividingResidueOuterCertificate.lean) | 12 | 0 | `8cfeebf09` |
| 981 | 哥德巴赫 | [`Red2SemiprimeDiagonalDivisor`](lean/Conjectures/Goldbach/Red2SemiprimeDiagonalDivisor.lean) | 12 | 0 | `497c1f948` |
| 982 | 哥德巴赫 | [`AlpogeDirectParityDivisorScale`](lean/Conjectures/Goldbach/AlpogeDirectParityDivisorScale.lean) | 12 | 0 | `7cbf8b453` |
| 983 | 哥德巴赫 | [`AnfMinpGranvillePartitionParitySqueeze`](lean/Conjectures/Goldbach/AnfMinpGranvillePartitionParitySqueeze.lean) | 12 | 0 | `90891125d` |
| 984 | 哥德巴赫 | [`ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo`](lean/Conjectures/Goldbach/ExploreSelbergSieveBinaryGoldbachFactorFourVsTwo.lean) | 11 | 0 | `d6a9607bd` |
| 985 | 哥德巴赫 | [`LiouvilleCubeEqualsSelf`](lean/Conjectures/Goldbach/LiouvilleCubeEqualsSelf.lean) | 11 | 0 | `34865f1a6` |
| 986 | BSD 猜想 | [`ShaAvStarEuclideanCircumcenterpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanCircumcenterpoint.lean) | 11 | 3 | `ece6175c0` |
| 987 | 哥德巴赫的另一猜想 | [`PortFiniteOfThirdException`](lean/Conjectures/GoldbachOther/PortFiniteOfThirdException.lean) | 11 | 0 | `b9a48fdd7` |
| 988 | 哥德巴赫 | [`LiouvilleSquareCofactorInvariant`](lean/Conjectures/Goldbach/LiouvilleSquareCofactorInvariant.lean) | 10 | 0 | `08e201aed` |
| 989 | BSD 猜想 | [`ShaAvStarEuclideanBrianchon`](lean/Conjectures/Bsd/ShaAvStarEuclideanBrianchon.lean) | 10 | 3 | `7eab994f7` |
| 990 | MOLS(10) | [`LittleLawOccupancyCounting`](lean/Conjectures/MolsTen/LittleLawOccupancyCounting.lean) | 10 | 0 | `babc5e670` |
| 991 | BSD 猜想 | [`ShaAvStarEuclideanPoncelet`](lean/Conjectures/Bsd/ShaAvStarEuclideanPoncelet.lean) | 10 | 3 | `0911adbc7` |
| 992 | 哥德巴赫 | [`RoughGaussianFirstMassLowerCertificate`](lean/Conjectures/Goldbach/RoughGaussianFirstMassLowerCertificate.lean) | 10 | 0 | `a83b7492f` |
| 993 | 哥德巴赫 | [`PythagoreanShiftSharedMarginalsCertificate`](lean/Conjectures/Goldbach/PythagoreanShiftSharedMarginalsCertificate.lean) | 10 | 0 | `8a9602df3` |
| 994 | 哥德巴赫 | [`BlueCentralChenSmallFactorCapCertificate`](lean/Conjectures/Goldbach/BlueCentralChenSmallFactorCapCertificate.lean) | 10 | 0 | `341323d5d` |
| 995 | 哥德巴赫 | [`R32OrderedPrimePairWindow`](lean/Conjectures/Goldbach/R32OrderedPrimePairWindow.lean) | 10 | 0 | `d3349bc6e` |
| 996 | 哥德巴赫 | [`RedARoughThreeFactorProductSandwich`](lean/Conjectures/Goldbach/RedARoughThreeFactorProductSandwich.lean) | 10 | 0 | `164be84b5` |
| 997 | 哥德巴赫 | [`ExploreOfflineZeroFractionSymmetryPairingBound`](lean/Conjectures/Goldbach/ExploreOfflineZeroFractionSymmetryPairingBound.lean) | 9 | 0 | `397a1c637` |
| 998 | 哥德巴赫 | [`LiouvilleFourthPowerUnitSign`](lean/Conjectures/Goldbach/LiouvilleFourthPowerUnitSign.lean) | 9 | 0 | `4b3e3236a` |
| 999 | 哥德巴赫 | [`LiouvilleSquaredSquareSign`](lean/Conjectures/Goldbach/LiouvilleSquaredSquareSign.lean) | 9 | 0 | `f6e7d9a04` |
| 1000 | BSD 猜想 | [`UpperAsmCoreAirportV1`](lean/Conjectures/Bsd/UpperAsmCoreAirportV1.lean) | 9 | 1 | `bd7ef222b` |
| 1001 | MOLS(10) | [`ChebyshevSumInequality`](lean/Conjectures/MolsTen/ChebyshevSumInequality.lean) | 9 | 0 | `509f57e18` |
| 1002 | 广义拉马努金猜想 | [`CompactReflection`](lean/Conjectures/GeneralizedRamanujan/CompactReflection.lean) | 9 | 0 | `a8b96b35d` |
| 1003 | MOLS(10) | [`ShamirSecretSharingThresholdCountingBound`](lean/Conjectures/MolsTen/ShamirSecretSharingThresholdCountingBound.lean) | 9 | 0 | `776ccf6ee` |
| 1004 | BSD 猜想 | [`ShaAvStarEuclideanSine`](lean/Conjectures/Bsd/ShaAvStarEuclideanSine.lean) | 9 | 3 | `b24749e16` |
| 1005 | BSD 猜想 | [`ShaAvStarEuclideanInradius`](lean/Conjectures/Bsd/ShaAvStarEuclideanInradius.lean) | 9 | 3 | `d58c793df` |
| 1006 | MOLS(10) | [`TransposeOrthogonalityCertificate`](lean/Conjectures/MolsTen/TransposeOrthogonalityCertificate.lean) | 9 | 0 | `12f3972c8` |
| 1007 | Kourovka 群论问题集 | [`UniformLogClassBoundAbelianConjclassesCardEq`](lean/Conjectures/Kourovka/UniformLogClassBoundAbelianConjclassesCardEq.lean) | 9 | 0 | `550ca7a74` |
| 1008 | 哥德巴赫 | [`SpectralPolynomialBoxCumulativeResidualCertificate`](lean/Conjectures/Goldbach/SpectralPolynomialBoxCumulativeResidualCertificate.lean) | 9 | 0 | `007d74897` |
| 1009 | 哥德巴赫 | [`LinnikSinglePowerThirdSupportCertificate`](lean/Conjectures/Goldbach/LinnikSinglePowerThirdSupportCertificate.lean) | 9 | 0 | `6ab2c8060` |
| 1010 | 哥德巴赫 | [`SynthSelbergUpperSieveMinusSatheP2NetMargin`](lean/Conjectures/Goldbach/SynthSelbergUpperSieveMinusSatheP2NetMargin.lean) | 8 | 0 | `6bd5e8eb7` |
| 1011 | 哥德巴赫 | [`BsdClosureRadcomAleLe`](lean/Conjectures/Goldbach/BsdClosureRadcomAleLe.lean) | 8 | 0 | `5356311a3` |
| 1012 | BSD 猜想 | [`ClosureP15RfBound`](lean/Conjectures/Bsd/ClosureP15RfBound.lean) | 8 | 1 | `9c8e31ca8` |
| 1013 | BSD 猜想 | [`LowerP277C08SplitSpineGlue`](lean/Conjectures/Bsd/LowerP277C08SplitSpineGlue.lean) | 8 | 3 | `e57c99f3e` |
| 1014 | 经典论文开放问题 | [`MarkelClassSizeBounds`](lean/Conjectures/PaperProblems/MarkelClassSizeBounds.lean) | 8 | 0 | `47433b123` |
| 1015 | BSD 猜想 | [`UpperEchoFlashResonance`](lean/Conjectures/Bsd/UpperEchoFlashResonance.lean) | 8 | 1 | `33550e3ad` |
| 1016 | BSD 猜想 | [`UpperAsmCoreFairwayV1`](lean/Conjectures/Bsd/UpperAsmCoreFairwayV1.lean) | 8 | 1 | `1ff852c12` |
| 1017 | 广义拉马努金猜想 | [`GenericSlice`](lean/Conjectures/GeneralizedRamanujan/GenericSlice.lean) | 8 | 0 | `55604b871` |
| 1018 | MOLS(10) | [`DouglasRachfordResidualIdentity`](lean/Conjectures/MolsTen/DouglasRachfordResidualIdentity.lean) | 8 | 0 | `fb65814e2` |
| 1019 | MOLS(10) | [`DiffusionNoiseScheduleProductBound`](lean/Conjectures/MolsTen/DiffusionNoiseScheduleProductBound.lean) | 8 | 0 | `9cf45724b` |
| 1020 | BSD 猜想 | [`ShaAvStarEuclideanPedalpoint`](lean/Conjectures/Bsd/ShaAvStarEuclideanPedalpoint.lean) | 8 | 3 | `66bb6e311` |
| 1021 | 中心手稿 | [`HilbertRationalRankFromCertified`](lean/Conjectures/CenterManuscripts/HilbertRationalRankFromCertified.lean) | 8 | 0 | `a34a179a8` |
| 1022 | 矩阵乘法的乘法次数 | [`RestrictionBilinearCertificate`](lean/Conjectures/MatmulRank/RestrictionBilinearCertificate.lean) | 8 | 0 | `3de5d922f` |
| 1023 | 经典论文开放问题 | [`MarkelQuotientClassCountLe`](lean/Conjectures/PaperProblems/MarkelQuotientClassCountLe.lean) | 8 | 0 | `3fbe2431f` |
| 1024 | MOLS(10) | [`DecisionTreeSortingLowerBound`](lean/Conjectures/MolsTen/DecisionTreeSortingLowerBound.lean) | 7 | 0 | `fedb6a060` |
| 1025 | 哥德巴赫 | [`BlueDyadicRoughDampedMarginCertificate`](lean/Conjectures/Goldbach/BlueDyadicRoughDampedMarginCertificate.lean) | 7 | 0 | `80aaf6da6` |
| 1026 | 哥德巴赫 | [`LiLiuCoprimePrimeNondivisor`](lean/Conjectures/Goldbach/LiLiuCoprimePrimeNondivisor.lean) | 7 | 0 | `90638bdde` |
| 1027 | 哥德巴赫 | [`BsdClosureRadcomAleOfEps`](lean/Conjectures/Goldbach/BsdClosureRadcomAleOfEps.lean) | 6 | 0 | `c03b3016e` |
| 1028 | BSD 猜想 | [`ClosureCohRhoRf`](lean/Conjectures/Bsd/ClosureCohRhoRf.lean) | 6 | 1 | `edf7868ee` |
| 1029 | BSD 猜想 | [`ClosureCohIsrf`](lean/Conjectures/Bsd/ClosureCohIsrf.lean) | 6 | 1 | `6a584102f` |
| 1030 | BSD 猜想 | [`ClosureP15RestrictionTheory`](lean/Conjectures/Bsd/ClosureP15RestrictionTheory.lean) | 6 | 1 | `a69f1174a` |
| 1031 | BSD 猜想 | [`ClosureP15RfDefect`](lean/Conjectures/Bsd/ClosureP15RfDefect.lean) | 6 | 1 | `a0c56977f` |
| 1032 | BSD 猜想 | [`ClosureP15RfMult`](lean/Conjectures/Bsd/ClosureP15RfMult.lean) | 6 | 1 | `0082dc34b` |
| 1033 | BSD 猜想 | [`ClosureP15RfRho`](lean/Conjectures/Bsd/ClosureP15RfRho.lean) | 6 | 1 | `18bf2badc` |
| 1034 | 哥德巴赫 | [`SquaresModEightValues`](lean/Conjectures/Goldbach/SquaresModEightValues.lean) | 6 | 0 | `7529db734` |
| 1035 | 经典论文开放问题 | [`MarkelClassEquation`](lean/Conjectures/PaperProblems/MarkelClassEquation.lean) | 6 | 0 | `61093e77d` |
| 1036 | MOLS(10) | [`LawvereFixedPointTheorem`](lean/Conjectures/MolsTen/LawvereFixedPointTheorem.lean) | 6 | 0 | `50dbb31b3` |
| 1037 | 素性证书 | [`NonresidueCert139104940714063`](lean/Conjectures/PrimeCertificates/NonresidueCert139104940714063.lean) | 6 | 0 | `c2a4ef1c6` |
| 1038 | MOLS(10) | [`VerletReversibilityIdentity`](lean/Conjectures/MolsTen/VerletReversibilityIdentity.lean) | 6 | 0 | `76620d0e0` |
| 1039 | 素性证书 | [`Terndet98289070630026311522646756463905514442`](lean/Conjectures/PrimeCertificates/Terndet98289070630026311522646756463905514442.lean) | 6 | 0 | `d0bad39eb` |
| 1040 | MOLS(10) | [`GradientClippingNormBound`](lean/Conjectures/MolsTen/GradientClippingNormBound.lean) | 6 | 0 | `5da8d208b` |
| 1041 | 哥德巴赫 | [`FrontierAntispikeShiftTransferCertificate`](lean/Conjectures/Goldbach/FrontierAntispikeShiftTransferCertificate.lean) | 6 | 0 | `5c3b4bf5c` |
| 1042 | 中心手稿 | [`HqqSeventeenPolyMergeCoeff`](lean/Conjectures/CenterManuscripts/HqqSeventeenPolyMergeCoeff.lean) | 6 | 0 | `8c7ab5b68` |
| 1043 | 中心手稿 | [`HqqPairedTwistsOkProductSquarefree`](lean/Conjectures/CenterManuscripts/HqqPairedTwistsOkProductSquarefree.lean) | 6 | 0 | `f796e6099` |
| 1044 | 哥德巴赫 | [`BinaryShiftSharedExponentCertificate`](lean/Conjectures/Goldbach/BinaryShiftSharedExponentCertificate.lean) | 6 | 0 | `417e8f463` |
| 1045 | 哥德巴赫 | [`Gn24BistableWallNarcissus`](lean/Conjectures/Goldbach/Gn24BistableWallNarcissus.lean) | 6 | 0 | `54c438c00` |
| 1046 | 经典论文开放问题 | [`MarkelClassSizeCentralizerIndex`](lean/Conjectures/PaperProblems/MarkelClassSizeCentralizerIndex.lean) | 5 | 0 | `24f6010f3` |
| 1047 | 哥德巴赫 | [`LiLiuCentralPositiveObstructionCertificate`](lean/Conjectures/Goldbach/LiLiuCentralPositiveObstructionCertificate.lean) | 5 | 0 | `1402ad2cf` |
| 1048 | 哥德巴赫 | [`B12SecondaryVaughanBilateralCertificate`](lean/Conjectures/Goldbach/B12SecondaryVaughanBilateralCertificate.lean) | 5 | 0 | `5b9ee6456` |
| 1049 | 哥德巴赫 | [`BalancedChenPrimePairsCertificate`](lean/Conjectures/Goldbach/BalancedChenPrimePairsCertificate.lean) | 5 | 0 | `149695b76` |
| 1050 | 哥德巴赫 | [`CubicBalancedGoldbachValuesCertificate`](lean/Conjectures/Goldbach/CubicBalancedGoldbachValuesCertificate.lean) | 5 | 0 | `c39779f9e` |
| 1051 | 哥德巴赫 | [`ChenCommonPrimeTwoTargetsCertificate`](lean/Conjectures/Goldbach/ChenCommonPrimeTwoTargetsCertificate.lean) | 5 | 0 | `7d85ef71e` |
| 1052 | 哥德巴赫 | [`ChenShortTargetWindowCertificate`](lean/Conjectures/Goldbach/ChenShortTargetWindowCertificate.lean) | 5 | 0 | `2842d6d33` |
| 1053 | 哥德巴赫 | [`ChenTwoFactorWindowsCertificate`](lean/Conjectures/Goldbach/ChenTwoFactorWindowsCertificate.lean) | 5 | 0 | `3279fba5e` |
| 1054 | 哥德巴赫 | [`BlueHeckeFiberShortDisplacementsCertificate`](lean/Conjectures/Goldbach/BlueHeckeFiberShortDisplacementsCertificate.lean) | 5 | 0 | `5cffc1fe0` |
| 1055 | 哥德巴赫 | [`BlueRomanovLocalSmallShiftPairsCertificate`](lean/Conjectures/Goldbach/BlueRomanovLocalSmallShiftPairsCertificate.lean) | 5 | 0 | `4a827163f` |
| 1056 | 哥德巴赫 | [`RomanovSeparatedBandSupportCertificate`](lean/Conjectures/Goldbach/RomanovSeparatedBandSupportCertificate.lean) | 5 | 0 | `b307f2563` |
| 1057 | 哥德巴赫 | [`LinnikSinglePowerEscapeAtDoubleMissesCertificate`](lean/Conjectures/Goldbach/LinnikSinglePowerEscapeAtDoubleMissesCertificate.lean) | 5 | 0 | `6e6d98a87` |
| 1058 | 哥德巴赫 | [`FixedWheelRenewalGapDriftCertificate`](lean/Conjectures/Goldbach/FixedWheelRenewalGapDriftCertificate.lean) | 5 | 0 | `c86b78a1a` |
| 1059 | 哥德巴赫 | [`EisensteinTernaryGoldbachCertificate`](lean/Conjectures/Goldbach/EisensteinTernaryGoldbachCertificate.lean) | 5 | 0 | `9a89fe5a7` |
| 1060 | 哥德巴赫 | [`PrimorialPrimitiveParityBlockEnergyCertificate`](lean/Conjectures/Goldbach/PrimorialPrimitiveParityBlockEnergyCertificate.lean) | 5 | 0 | `77c9d36fa` |
| 1061 | 哥德巴赫 | [`GaussianNormPrimeAngleMinorTransferCertificate`](lean/Conjectures/Goldbach/GaussianNormPrimeAngleMinorTransferCertificate.lean) | 5 | 0 | `8470e07e0` |
| 1062 | 哥德巴赫 | [`LiLiuSplitTwistedPairMassBudgetCertificate`](lean/Conjectures/Goldbach/LiLiuSplitTwistedPairMassBudgetCertificate.lean) | 5 | 0 | `d60bda85e` |
| 1063 | 哥德巴赫 | [`LinnikOneCarryShortPrimeFirstMomentCertificate`](lean/Conjectures/Goldbach/LinnikOneCarryShortPrimeFirstMomentCertificate.lean) | 5 | 0 | `ed6820364` |
| 1064 | 哥德巴赫 | [`Watt1995MultiplicativeExceptionalMaassLargeSieveCertificate`](lean/Conjectures/Goldbach/Watt1995MultiplicativeExceptionalMaassLargeSieveCertificate.lean) | 5 | 0 | `8e5205b1f` |
| 1065 | 哥德巴赫 | [`GouModFourBalancedMultiplierDispersionCertificate`](lean/Conjectures/Goldbach/GouModFourBalancedMultiplierDispersionCertificate.lean) | 5 | 0 | `0c96420cc` |
| 1066 | 哥德巴赫 | [`AntQneg7QuadrantBinaryConjectureCertificate`](lean/Conjectures/Goldbach/AntQneg7QuadrantBinaryConjectureCertificate.lean) | 5 | 0 | `501ce7241` |
| 1067 | 哥德巴赫 | [`AlpogeDyadicOddZeroAdditiveWindowCertificate`](lean/Conjectures/Goldbach/AlpogeDyadicOddZeroAdditiveWindowCertificate.lean) | 5 | 0 | `5e8e6def2` |
| 1068 | 哥德巴赫 | [`AlpogeDetectiveCubicTraceLowerTransferCertificate`](lean/Conjectures/Goldbach/AlpogeDetectiveCubicTraceLowerTransferCertificate.lean) | 5 | 0 | `09b6d40cc` |
| 1069 | 哥德巴赫 | [`CkSqrtUnconditionalLiouvilleCertificate`](lean/Conjectures/Goldbach/CkSqrtUnconditionalLiouvilleCertificate.lean) | 5 | 0 | `907056b50` |
| 1070 | 哥德巴赫 | [`AnfLemoineOddPrimesOpenCertificate`](lean/Conjectures/Goldbach/AnfLemoineOddPrimesOpenCertificate.lean) | 5 | 0 | `63ee0f384` |
| 1071 | 哥德巴赫 | [`FiniteStandardMiddleTo3999999999857269825Certificate`](lean/Conjectures/Goldbach/FiniteStandardMiddleTo3999999999857269825Certificate.lean) | 5 | 0 | `f42ac83e0` |
| 1072 | 哥德巴赫 | [`NtqLegFixedCertificate`](lean/Conjectures/Goldbach/NtqLegFixedCertificate.lean) | 5 | 0 | `230a7eced` |
| 1073 | 哥德巴赫 | [`Gn10RamseyFusionCertificate`](lean/Conjectures/Goldbach/Gn10RamseyFusionCertificate.lean) | 5 | 0 | `650355c3e` |
| 1074 | 哥德巴赫 | [`Gn25AdaptiveSecondOrderBalanceCertificate`](lean/Conjectures/Goldbach/Gn25AdaptiveSecondOrderBalanceCertificate.lean) | 5 | 0 | `d02241b20` |
| 1075 | 哥德巴赫 | [`Gn37StackedGraphGenusCertificate`](lean/Conjectures/Goldbach/Gn37StackedGraphGenusCertificate.lean) | 5 | 0 | `45ae0d8a1` |
| 1076 | 样本压缩猜想 | [`UniformRoundingS7LatestTightenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7LatestTightenedWinnerCertificate.lean) | 5 | 0 | `16e89a423` |
| 1077 | 哥德巴赫 | [`Gn57ScaledBinaryMantissaCertificate`](lean/Conjectures/Goldbach/Gn57ScaledBinaryMantissaCertificate.lean) | 5 | 0 | `0e1d3d2f8` |
| 1078 | 哥德巴赫 | [`Gs10InteriorLaneFaultCoreCertificate`](lean/Conjectures/Goldbach/Gs10InteriorLaneFaultCoreCertificate.lean) | 5 | 0 | `b8e7e06b1` |
| 1079 | 哥德巴赫 | [`ExplorepDOctantPrimeFloorCertificate`](lean/Conjectures/Goldbach/ExplorepDOctantPrimeFloorCertificate.lean) | 5 | 0 | `74d6fbfef` |
| 1080 | 哥德巴赫 | [`Gn06InversePermutationPatternCertificate`](lean/Conjectures/Goldbach/Gn06InversePermutationPatternCertificate.lean) | 5 | 0 | `be7536739` |
| 1081 | 哥德巴赫 | [`LiouvilleCorrelationLimsupUnboundedWindowRecord`](lean/Conjectures/Goldbach/LiouvilleCorrelationLimsupUnboundedWindowRecord.lean) | 5 | 0 | `64386106c` |
| 1082 | 哥德巴赫 | [`TernaryWitnessPrimeMidpointInsertionMidNote`](lean/Conjectures/Goldbach/TernaryWitnessPrimeMidpointInsertionMidNote.lean) | 5 | 0 | `d71d8547c` |
| 1083 | 哥德巴赫 | [`LiuSmoothBformWeightedNote`](lean/Conjectures/Goldbach/LiuSmoothBformWeightedNote.lean) | 5 | 0 | `715cd1848` |
| 1084 | 哥德巴赫 | [`TmGoldbach15BlankSearchSingletonList`](lean/Conjectures/Goldbach/TmGoldbach15BlankSearchSingletonList.lean) | 5 | 0 | `367596efa` |
| 1085 | 样本压缩猜想 | [`UniformRoundingS7SharpenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7SharpenedWinnerCertificate.lean) | 5 | 0 | `85ecc5692` |
| 1086 | 哥德巴赫 | [`TmGoldbach14BlankSearchOrchard`](lean/Conjectures/Goldbach/TmGoldbach14BlankSearchOrchard.lean) | 5 | 0 | `64f69e1a4` |
| 1087 | 样本压缩猜想 | [`UniformRoundingS7FreshlyTightenedWinnerCertificate`](lean/Conjectures/SampleCompression/UniformRoundingS7FreshlyTightenedWinnerCertificate.lean) | 5 | 0 | `8adb75205` |
| 1088 | 素性证书 | [`Pellcert3145957432880439877573562749820930923`](lean/Conjectures/PrimeCertificates/Pellcert3145957432880439877573562749820930923.lean) | 4 | 0 | `0db60c968` |
| 1089 | 素性证书 | [`Pellcert1960496018625847459087726827123457296`](lean/Conjectures/PrimeCertificates/Pellcert1960496018625847459087726827123457296.lean) | 4 | 0 | `a662c94bd` |
| 1090 | 中心手稿 | [`HqqSeventeenPolyConst`](lean/Conjectures/CenterManuscripts/HqqSeventeenPolyConst.lean) | 4 | 0 | `fab244451` |
| 1091 | 中心手稿 | [`HilbertEllipticDecidablePred`](lean/Conjectures/CenterManuscripts/HilbertEllipticDecidablePred.lean) | 4 | 0 | `2e90484e9` |
| 1092 | 哥德巴赫 | [`RoughFifthTwoPositiveWeightsSemiprimeNullCertificate`](lean/Conjectures/Goldbach/RoughFifthTwoPositiveWeightsSemiprimeNullCertificate.lean) | 4 | 0 | `d760c2d89` |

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

- **独立 Mathlib 模块（`社区依赖 = 0`，共 972 篇）**：
  ```bash
  lake env lean path/to/AI4Math/lean/Conjectures/<Desk>/<Module>.lean
  ```
- **依赖社区前置模块（`社区依赖 > 0`，共 240 篇）**：
  将文件复制至上游仓库对应 commit（见 [`manifest.json`](manifest.json)）或更新版本的 `lean/Conjectures/<Desk>/` 目录后运行：
  ```bash
  lake env lean Conjectures/<Desk>/<Module>.lean
  ```

---

## 开源协议、作者与引用

- **作者**：Yihao Yang（`albert-yyh@163.com`，GitHub：[`qubyyang`](https://github.com/qubyyang)）
- **协议**：Apache-2.0（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）
- **引用**：见 [`CITATION.cff`](CITATION.cff) 与 [`paper/main.pdf`](paper/main.pdf)
