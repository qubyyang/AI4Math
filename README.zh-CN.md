# AI4Math — 基于 Lean 4 的解析数论形式化引理库

<p align="center">
  <a href="README.md">English</a> | <b>简体中文</b>
</p>

<p align="center">
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-blue.svg" />
  <img alt="Proofs" src="https://img.shields.io/badge/已验证证明-25%20条%20(14%2C697%20行)-brightgreen.svg" />
  <img alt="Axioms" src="https://img.shields.io/badge/公理审计-仅标准公理%20(0%20sorry)-success.svg" />
  <img alt="License" src="https://img.shields.io/badge/License-Apache--2.0-orange.svg" />
</p>

**AI4Math** 收录了 **25 条在 Lean 4.36.0 下严格机器验证通过的解析数论定理与引理**（总计 **14,697 行**，零 `sorry`，公理审计严格限定为 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`）。所有证明围绕哥德巴赫猜想研究计划展开，由人工引导的多智能体形式化证明流水线（**Antigravity** + **Codex CLI**）协同构建。

- **18 条已并入上游主干**（GitHub 作者 `qubyyang`，合计 `9,940` 行）。
- **7 条本轮独立完证并通过本地严格核验**（Lean 4.36.0 `-DwarningAsError=true` 零报错零警告、标准公理审计通过，合计 `4,757` 行）。

---

## 覆盖的数学专题

25 个已验证模块涵盖现代解析数论攻克哥德巴赫猜想的五大核心工具方向：

1. **筛法理论与陈氏定理（4 篇，共 4,795 行）**
   - Pascadi $5/8$ 三重可分解陈氏 $1+2$ 常数提升（`SynthPascadi5over8Chen1plus2ConstantBoost`，1,723 行）
   - Lichtman–Pascadi 参数化哥德巴赫上界（`SynthLichtmanPascadiParametricGoldbachUpperBound`，812 行）
   - 算术级数中除数函数的 Selberg–Hooley 逐点界（`DivisorApSelbergHooleyPointwise`，1,927 行）
   - 粗数第四频段半素数上界（`RoughFourthBand204`，333 行）
2. **Alpoge–Wang 与 Mellin / Ratios 围道估计（12 篇，共 6,757 行）**
   - 涵盖 Laplace 主弧逼近、集中零点核导数、固定零点窗 Mellin 预算、反射奇偶 $\beta$-坍缩、对数导数锚点预算、单导子主界、剪枝奇异级数网格、内部临界常数证书、Mellin 内外积分界、低 Farey 尺度 Poisson 以及行列式纤维预算。
3. **圆法与短区间主弧（2 篇，共 1,010 行）**
   - 短区间主弧截断哥德巴赫 $L^2$ 卷积（`ShortIntervalMajorArcTruncatedConvolution`，994 行）
   - 基于 `ContDiffBump` 的非零光滑紧支窗函数存在性（`WangNonzeroSmoothCompactWindow`，16 行）
4. **黎曼 $\zeta$ 零点计数与重数（1 篇，523 行）**
   - 按精确解析重数 `analyticOrderNatAt` 计数的 Littlewood 积分余项界（`LittlewoodZetaIntegratedMultiplicity`，523 行）
5. **二进 $2^k$、Linnik、Gowers 与 $\tau_3$ 加性组合（6 篇，共 1,612 行）**
   - 二进 $2^k$ 水平集劣弧 $L^2$ 能量、三次 Gowers 8 顶点差分律、素数幂孪生常数下界、Type-II 半素数条带转移、Linnik $2^k$ 指数衰减例外集界，以及 $\tau_3(n)$ 精确三因子分解覆盖界。

---

## 多智能体形式化工程方法

我们采用**“1 名协调者 + 5 名 Antigravity 子智能体 + 5 路 Codex CLI”**的混合协作架构，全流程执行严格的形式化质量闸门，全程保持 **0 罚分（0 strikes）**。- 完整方法论与踩坑记录见 [`docs/METHODOLOGY.md`](docs/METHODOLOGY.md)，面向 arXiv（`cs.LO` / `math.NT`）与 AI4Math Workshop 的 LaTeX 论文初稿见 [`paper/main.tex`](paper/main.tex)。

- **先排雷后编码（Triage-first）**：动笔前先做数学可行性、依赖闭包（$\le 32$ 社区模块）与常数归一化审计，及时对不可行目标诚实止损 `NO-GO`。
- **最小导入极速编译**：独立引理仅导入精准 Mathlib 子模块，编译耗时从 `import Mathlib` 的 35–220 秒压缩至 **4–6 秒**，避免多进程并发导致的内存抖动。
- **实战发现的典型形式化陷阱**：
  - **锁定 Mathlib 中的 `ContDiff ℝ ⊤` 紧支集空真陷阱**：`ContDiff ℝ ⊤` 在该版本中表示实解析（`WithTop ℕ∞`），与紧支集联用会迫使测试函数恒为零，导致多条光滑 Kloosterman 前置引理事实上不可实例化。
  - **$\theta=1/2$ 筛法常数墙与 `Nat.card` 无重数陷阱**：系统识别并记录了需要 $\theta>1/2$ 分布水平或单零点猜想的隐蔽门槛。

---

## 25 条已验证证明清单（总计 14,697 行）

### A. 已并入上游主干（`qubyyang`，18 篇，9,940 行）

| # | Lean 模块 | 行数 | 社区依赖 | 上游 Commit | 数学方向 |
|---:|---|---:|---:|---|---|
| 1 | [`SynthPascadi5over8Chen1plus2ConstantBoost`](lean/Conjectures/Goldbach/SynthPascadi5over8Chen1plus2ConstantBoost.lean) | 1,723 | 2 | `7b53a2b88` | 陈氏 $1+2$ / Pascadi $5/8$ 筛法 |
| 2 | [`ExploreLinnik2kExponentialDecayExceptionalBound`](lean/Conjectures/Goldbach/ExploreLinnik2kExponentialDecayExceptionalBound.lean) | 313 | 0 | `6ef8872c7` | Linnik $2^k$ 例外集指数衰减 |
| 3 | [`ExploreType2SemiprimeStripUpperToGoldbachLower`](lean/Conjectures/Goldbach/ExploreType2SemiprimeStripUpperToGoldbachLower.lean) | 84 | 0 | `d794085a9` | Type-II 半素数条带转移 |
| 4 | [`ExploreDyadic2kPrimePowerTwinConstantLowerBound`](lean/Conjectures/Goldbach/ExploreDyadic2kPrimePowerTwinConstantLowerBound.lean) | 201 | 0 | `1dbf1f17c` | 二进 $2^k$ 孪生素数常数下界 |
| 5 | [`ExploreDyadic2kCubicGowers8vertexDifferenceLaw`](lean/Conjectures/Goldbach/ExploreDyadic2kCubicGowers8vertexDifferenceLaw.lean) | 96 | 0 | `76a8afdb2` | 三次 Gowers 8 顶点差分律 |
| 6 | [`ExploreDyadic2kLevelsetMinorArcL2Energy`](lean/Conjectures/Goldbach/ExploreDyadic2kLevelsetMinorArcL2Energy.lean) | 137 | 0 | `b464d5d85` | 二进 $2^k$ 水平集劣弧 $L^2$ 能量 |
| 7 | [`AlpogeWangLowFareyScaledPoisson`](lean/Conjectures/Goldbach/AlpogeWangLowFareyScaledPoisson.lean) | 97 | 0 | `1a7f237d2` | Alpoge–Wang 低 Farey Poisson |
| 8 | [`AlpogeWangDeterminantFiberBudget`](lean/Conjectures/Goldbach/AlpogeWangDeterminantFiberBudget.lean) | 149 | 0 | `1f37aa858` | Alpoge–Wang 行列式纤维预算 |
| 9 | [`AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorApprox.lean) | 1,008 | 3 | `32549dda4` | Ratios 路线：Laplace 主弧逼近 |
| 10 | [`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean) | 539 | 3 | `5c89ef2a0` | Ratios 路线：集中零点核导数 |
| 11 | [`AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget.lean) | 890 | 5 | `2b7c1cddb` | Ratios 路线：固定零点窗 Mellin |
| 12 | [`AlpogeRouteRatiosSqrtReflectedParityBetaCollapse`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtReflectedParityBetaCollapse.lean) | 626 | 2 | `14919030f` | Ratios 路线：反射奇偶 $\beta$-坍缩 |
| 13 | [`AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget.lean) | 1,003 | 2 | `8e8ced90c` | Ratios 路线：对数导数锚点预算 |
| 14 | [`AlpogeRouteRatiosSqrtSingleConductorMainBound`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtSingleConductorMainBound.lean) | 765 | 3 | `4a6b155f2` | Ratios 路线：单导子主界 |
| 15 | [`AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtPrunedSingularSeriesGrid.lean) | 379 | 3 | `e0c2463e1` | Ratios 路线：剪枝奇异级数网格 |
| 16 | [`AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtInteriorCriticalConstantCertificate.lean) | 310 | 1 | `6b441afae` | Ratios 路线：内部临界常数证书 |
| 17 | [`AlpogeRouteRatiosSqrtMellinIntegratedInterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinIntegratedInterior.lean) | 1,035 | 6 | `30f876133` | Ratios 路线：Mellin 内部积分 |
| 18 | [`AlpogeRouteRatiosSqrtMellinTotalExterior`](lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtMellinTotalExterior.lean) | 585 | 3 | `7040784bc` | Ratios 路线：Mellin 外部积分 |

### B. 独立完证并本地严格核验（7 篇，4,757 行）

以下 7 篇由本团队独立完成证明并在本地 Lean 4.36.0 下以 `-DwarningAsError=true` 与标准公理审计 100% 通过（因并发提交窗口略晚于其他贡献者合并，此处保留我们自己的独立实现）：

| # | Lean 模块 | 行数 | 社区依赖 | 数学方向 |
|---:|---|---:|---:|---|
| 19 | [`DivisorApSelbergHooleyPointwise`](lean/Conjectures/Goldbach/DivisorApSelbergHooleyPointwise.lean) | 1,927 | 5 | 算术级数除数函数 Selberg–Hooley 逐点界 |
| 20 | [`ShortIntervalMajorArcTruncatedConvolution`](lean/Conjectures/Goldbach/ShortIntervalMajorArcTruncatedConvolution.lean) | 994 | 3 | 短区间主弧截断哥德巴赫 $L^2$ 卷积 |
| 21 | [`SynthLichtmanPascadiParametricGoldbachUpperBound`](lean/Conjectures/Goldbach/SynthLichtmanPascadiParametricGoldbachUpperBound.lean) | 812 | 2 | Lichtman–Pascadi 参数化哥德巴赫上界 |
| 22 | [`LittlewoodZetaIntegratedMultiplicity`](lean/Conjectures/Goldbach/LittlewoodZetaIntegratedMultiplicity.lean) | 523 | 2 | 带精确重数的 Littlewood $S_1$ 积分界 |
| 23 | [`RoughFourthBand204`](lean/Conjectures/Goldbach/RoughFourthBand204.lean) | 333 | 1 | 粗数第四频段半素数上界 |
| 24 | [`ExploreTau3ExactTripleFactorizationCount`](lean/Conjectures/Goldbach/ExploreTau3ExactTripleFactorizationCount.lean) | 152 | 0 | $\tau_3(n)$ 精确三因子分解覆盖界 |
| 25 | [`WangNonzeroSmoothCompactWindow`](lean/Conjectures/Goldbach/WangNonzeroSmoothCompactWindow.lean) | 16 | 0 | 光滑紧支非零窗函数（`ContDiffBump`） |

---

## 复现与验证方式

所有文件面向 **Lean 4.36.0** 及上游哥德巴赫形式化仓库（`https://www.goldbach.tech/`）锁定的 Mathlib 版本。

- **独立 Mathlib 模块（`社区依赖 = 0`，共 9 个文件）**：
  ```bash
  # 在 Lean 4.36.0 + Mathlib 环境下直接验证
  lake env lean -DwarningAsError=true path/to/AI4Math/lean/Conjectures/Goldbach/<Module>.lean
  ```
- **引用社区前置模块的文件（`社区依赖 > 0`，共 16 个文件）**：
  将对应 `.lean` 文件放入上游仓库（不早于 [`manifest.json`](manifest.json) 中记录的 commit SHA）的 `lean/Conjectures/Goldbach/` 目录后运行：
  ```bash
  lake env lean -DwarningAsError=true lean/Conjectures/Goldbach/<Module>.lean
  ```

---

## 协议与署名声明

- 本仓库采用 **Apache-2.0** 协议开源（见 [`LICENSE`](LICENSE) 与 [`NOTICE`](NOTICE)）。
- 形式化命题陈述及所引用的 `Conjectures.Goldbach.*` 模块源自 Apache-2.0 开源的哥德巴赫协同形式化项目与 Mathlib。
- **AI 协作声明**：所有证明均在人工策略编排与质量审查下，通过多智能体工作流（Antigravity + Codex CLI）生成，并经 Lean 4.36.0 内核严格检验通过。
