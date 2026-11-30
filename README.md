# LedgerPrism · 耦账棱镜 (v1.1)

**Coupled Ledger and Projection Dynamics (`CLPD`) — Verified Pure Lean 4 Core Toolkit**  
**耦合账本—投影闭合动力学形式化工具（官方 `Lean v4.37.0-rc1` 全量实测通过版）**

![LedgerPrism Optical Architecture](assets/hero_prism.jpg)

## Overview | 工具简介

**LedgerPrism（耦账棱镜）** is a conjecture-independent formal mathematical toolkit and verified **Pure Lean 4 Core** library (`namespace CLPDv1`) for analyzing deterministic integer and carrier-coordinate discrete dynamical systems via:
1. **Multi-Offset Coupled Ledgers**: Simultaneous shifted coordinates $L_i(x) = x + d_i = (\prod_{p \in P} p^{e_{i,p}}) u_i$ with canonical arbitrary finite prime-basis $P$-factorization, pair-difference invariants $L_i(x) - L_j(x) = d_i - d_j$, and $P$-smooth core coprimality ($\gcd(u_i, u_j) = 1$).
2. **Bidirectional Offset Covariance & Ultrametric Valuation Lock**: Exact affine segment semigroup composition, zero-defect pure scaling center characterization $\kappa_d(g)=0 \iff (Q-A)d=-C$, signed-integer ultrametric non-resonance lock $v_\ell(|z_1+z_2|) = \min(v_\ell(|z_1|), v_\ell(|z_2|))$, and dual-ledger co-activation criteria $\ell \mid (d_i - d_j)$.
3. **Axiom-Stratified Projection Closure & Stabilization**: Three-tier one-step closure (`[]` pure-kernel graph form, `[Quot.sound]` quotient form, `[Classical.choice]` image form), four-atom mutually exclusive partition guards, finite-horizon stabilization $\sim_k \leftrightarrow \sim_\infty$, and multi-stage refinement audits on $(29, 41, 65)$.

**耦账棱镜（LedgerPrism）** 是一套完全独立于未解数论猜想的离散动力系统形式化数学工具：通过将单一整数主坐标同步折射为多套素数基底偏移账本，并结合低维观察投影算子检验一步闭合与有限窗口稳定化。全库共 **2,295 行 Pure Lean 4 Core 源码**（零 `Mathlib` 依赖、零 `sorry`、零 `admit`、零自定义公理），包含 **45 条公开定理**与 **47 条私有引理**（合计 92 条定理），已在官方 [Lean 4 Web Playground](https://live.lean-lang.org/)（`Lean v4.37.0-rc1`）全量实测达成 **0 错误、0 警告、0 `sorryAx`**，并经 Python 独立脚本完成 **15,216 组算例**零异常交叉核验。

## Core Deliverables | 核心文件导航

| File | Description | 说明 |
| :--- | :--- | :--- |
| [`LedgerPrism_CLPD_v1_1_Verified.lean`](LedgerPrism_CLPD_v1_1_Verified.lean) | Verified Pure Lean 4 Core source (`namespace CLPDv1`, 45 public + 47 private theorems) | 经 `Lean v4.37.0-rc1` 实测通过的完整 Lean 4 源码 |
| [`LedgerPrism_CN_v1_1.pdf`](LedgerPrism_CN_v1_1.pdf) | Chinese Technical Whitepaper (PDF, illustrated) | 《耦账棱镜 v1.1》中文技术白皮书（含高清数学图表） |
| [`LedgerPrism_EN_v1_1.pdf`](LedgerPrism_EN_v1_1.pdf) | English Technical Whitepaper (PDF, illustrated) | 《耦账棱镜 v1.1》英文技术白皮书（含高清数学图表） |
| [`scripts/audit_clpd.py`](scripts/audit_clpd.py) | Independent 15,216-case exact integer audit script | 15,216 组精确整数独立交叉核验脚本 |
| [`latex/`](latex/) | Full LuaLaTeX sources (`CN` & `EN`) | 中英文白皮书完整 LuaLaTeX 源码 |

## Key Visual Audits | 核心数学机制图解

### 1. Ultrametric Non-Resonance Valuation Lock (`CLPD-9.2`)
![Ultrametric Valuation Lock](assets/fig1_ultrametric_en.png)

### 2. Multi-Stage Observation Refinement on `(29, 41, 65)` (`Stage E2–E3`)
![Observation Refinement Audit](assets/fig2_refinement_en.png)

### 3. Official `Lean v4.37.0-rc1` Axiom Stratification (`45` Public Theorems)
![Lean 4 Axiom Audit](assets/fig3_verification_en.png)

## Quick Verification | 快速复核命令

```bash
# 1. Verify Pure Lean 4 Core formalization (zero external dependencies)
lean LedgerPrism_CLPD_v1_1_Verified.lean

# 2. Run 15,216-case Python exact arithmetic audit
python3 scripts/audit_clpd.py
```

## License

Released under the [MIT License](LICENSE).
