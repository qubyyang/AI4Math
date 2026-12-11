# Multi-Agent Formalization Methodology & Lessons Learned
# 多智能体形式化证明方法论与实践经验

## 1. Architecture / 协作架构

We operate a **hub-and-spoke multi-agent proof team** targeting Lean 4.36.0:

- **1 Coordinator**: Runs a 5-minute catalogue patrol, triages newly opened tasks, manages clean detached submission worktrees, enforces static & kernel verification gates, and maintains zero strikes.
- **5 Antigravity Subagents**: Split between read-only research/triage evaluators (scanning community dependency closures and mathematical feasibility) and fast-track minimal-import provers (targeting 1–10 pt elementary/combinatorial lemmas in <90 seconds).
- **5 Codex CLI Workers (`gpt-6.2-sol medium`)**: Dedicated to deep 300–2,000 line analytic number theory formalizations (sieve theory, circle method, zero-density integrals) with isolated `.check/oleans` precompilation caches.

我们采用**“1 协调者 + 5 Antigravity 助手 + 5 Codex CLI 工作节点”**的星型协同架构：协调者每 5 分钟巡检线上目录并负责最终独立核验与提交；Antigravity 子智能体承担快速调研排雷与短平快最小导入速攻；Codex CLI 承担 300–2,000 行的中深度解析数论证明（筛法、圆法、零点重数积分等）。

---

## 2. Verification Gates / 严格核验闸门

Every proof file in this repository passed all four checks before submission:

1. **Exact Statement Match**: Theorem name and type match the frozen specification character-for-character.
2. **Static Guard**: Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, or `irreducible_def`; transitive community imports $\le 32$.
3. **Strict Kernel Compilation**: `lake env lean -j1 -DwarningAsError=true` exits with code `0` (zero errors, zero warnings).
4. **Axiom Audit**: `#print axioms <Theorem>` reports strictly a subset of `[propext, Classical.choice, Quot.sound]`.

---

## 3. Key Engineering & Formalization Findings / 关键实战发现

### 3.1 Minimal-Import Fast-Track vs. Memory Thrashing
Running $>3$ concurrent `import Mathlib` Lean processes on a single workstation causes severe macOS swap thrashing (compile time degrades from ~35s to >220s). Replacing `import Mathlib` with 3–6 targeted imports cuts verification time to **4–6 seconds**, enabling sub-90-second end-to-end turnaround on fresh lemmas.

### 3.2 `ContDiff ℝ ⊤` Compact-Support Vacuousness Trap
In the pinned Mathlib version, `ContDiff ℝ ⊤` stands for **real-analyticity** (`WithTop ℕ∞`, as opposed to $C^\infty$ smoothness `ContDiff ℝ ∞`). Combining `ContDiff ℝ ⊤ f` with compact support forces $f \equiv 0$ by the identity theorem. Catching this early prevented wasted formalization effort on smooth Kloosterman hypotheses that were vacuously uninstantiable.

### 3.3 Quantitative Sieve & Multiplicity Audits
Before writing Lean code on analytic number theory targets, we perform a fast quantitative audit:
- **Sieve level barriers**: Verifying exact normalization constants (e.g., whether the singular series factor includes $2$) to distinguish $\theta = 1/2$ provable targets from statements requiring $\theta > 1/2$ distribution (e.g., Lichtman/Pascadi/Chan multipliers).
- **Zero multiplicity**: Checking whether zeta zero counting uses `analyticOrderNatAt` (provable via Riemann–von Mangoldt) versus `Nat.card` (which implicitly requires the simple-zeros conjecture).
