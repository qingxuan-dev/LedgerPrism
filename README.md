# LedgerPrism · 耦账棱镜 (CLPD v2.1 & Erdős–Straus Conjecture Formalization)

**Coupled Ledger and Projection Dynamics — Zero-Import Constructive Pure Lean 4 Core Formalization & Academic Monographs**

[![Lean 4 Toolchain](https://img.shields.io/badge/Lean_4-v4.37.0--rc2-123A6D)](lean-toolchain)
[![Axiom Hygiene](https://img.shields.io/badge/Axioms-%5B%5D_%7C_%5Bpropext%5D_Only-0F766E)](lean/)
[![External Imports](https://img.shields.io/badge/Imports-0_(Pure_Init)-B0481C)](lean/)
[![License: MIT](https://img.shields.io/badge/License-MIT-slate.svg)](LICENSE)

本仓库承载 **耦账棱镜（LedgerPrism / CLPD）** 的两大纯构造性 `Lean 4`（仅使用内核 `Init`，**`0` 外部导入、`0` `sorry`、`0` 自定义公理、`0` `omega`/`decide`、`0` `Classical.choice`/`Quot.sound`**）机器验证数学库与四篇中英双语学术专著（PDF + LuaLaTeX 源码）：

1. **核心引擎模块 — `CLPD v2.1` 多偏移算术投影与局部阻塞演算**（[`lean/CLPD_v2_1_Obstruction_Verified.lean`](lean/CLPD_v2_1_Obstruction_Verified.lean)，`2,014` 行，`111` 条公共定理 + `180` 条私有引理 = `291` 条验证命题，`60` 项 `#print axioms` 审计）。
2. **前沿数论专题 — `CLPD × Erdős–Straus 猜想` 双核偏移除数账本与二次剩余覆盖阻塞**（[`lean/CLPD_ErdosStraus_Verified.lean`](lean/CLPD_ErdosStraus_Verified.lean)，`1,445` 行，`77` 条公共定理 + `134` 条私有引理 = `211` 条验证命题，`21` 项 `#print axioms` 审计 `ESC-0..ESC-18`）。

---

## 论文与专著下载 (Academic Monographs — PDF & LaTeX)

| 专题模块 (Module) | 中文学术专著 (Chinese Monograph PDF) | 英文学术专著 (English Monograph PDF) | LaTeX 源码 (`latex/`) |
| :--- | :--- | :--- | :--- |
| **I. LedgerPrism / CLPD v2.1 核心理论** | [`papers/CLPD_v2_1_Monograph_CN.pdf`](papers/CLPD_v2_1_Monograph_CN.pdf) | [`papers/CLPD_v2_1_Monograph_EN.pdf`](papers/CLPD_v2_1_Monograph_EN.pdf) | [`CN.tex`](latex/CLPD_v2_1_Monograph_CN.tex) · [`EN.tex`](latex/CLPD_v2_1_Monograph_EN.tex) |
| **II. CLPD × Erdős–Straus 猜想研究** | [`papers/CLPD_ErdosStraus_Monograph_CN.pdf`](papers/CLPD_ErdosStraus_Monograph_CN.pdf) | [`papers/CLPD_ErdosStraus_Monograph_EN.pdf`](papers/CLPD_ErdosStraus_Monograph_EN.pdf) | [`CN.tex`](latex/CLPD_ErdosStraus_Monograph_CN.tex) · [`EN.tex`](latex/CLPD_ErdosStraus_Monograph_EN.tex) |

---

## 模块一：LedgerPrism / CLPD v2.1 核心阻塞演算库

[`lean/CLPD_v2_1_Obstruction_Verified.lean`](lean/CLPD_v2_1_Obstruction_Verified.lean) 在无有理数扩张（避免 `Quot.sound` 商集公理）的整系数仿射半群底座上，打通了宏观阿基米德包络与微观 $p$-进账本的三座核心桥梁：

- **无有理数算术与仿射半群底座（`CLPD.CoreArith`, `Affine`, `Projection`, `OperatorFamily`）**：从零构造欧几里得除法唯一性、燃料裴蜀恒等式 `myGcd_bezout_spec`、精确 $p$-进赋值分解 `vp_strip_spec`、离散阿贝尔分部求和 `discrete_summation_by_parts`、超度量等腰赋值锁定律与互素多模数唯一中国剩余见证。
- **第一座桥 — 阿基米德二进走廊逐层驻留（`CorridorResidency`）**：证明奇核心 Syracuse 单步严格次倍增上界 $T_{\mathrm{odd}}(x) < 2x$（`syracuseOdd_lt_two_mul`）与上升轨道无跳层逐层驻留定理（`dyadic_corridor_layer_residency`）。
- **第二座桥 — 六通道 $\{2,3,5\}$-平滑互素团 $D_6 = \{-5,-3,-1,+1,+3,+5\}$（`SmoothClique6`）**：证明任意奇数 $x > 5$ 在六个偏移通道剥离 $\{2,3,5\}$ 素因子后的余核两两严格互素（`sextuple_235smooth_clique_pairwise_coprime`，`1,500,000` 对最大公因子审计零冲突）。
- **第三座桥 — 模 $5$ 通用激活与 80 态进位自动机 + $\log_2 3$ 收敛孤岛清零（`Mod5Carry`, `Obstruction`, `ConvergentIslands`）**：耦合精确二进领口模数、周期-4 模 $5$ 相位传递与切线-割线阿贝尔二阶差分挤压，无条件证伪全部收缩双模态循环无穷族，并将 `360,000` 双块领口扫描中粗 $\{2,3\}$ 模幸存的 `6` 个 $\log_2 3$ 渐近分数孤岛及三块零松弛孤岛 `[1,1,1,1,3,1]` **100% 清零（`0` 幸存）**。

![CLPD v2.1 Architecture & Convergent Island Extinction](assets/fig_clpd_v21_architecture_cn.png)

---

## 模块二：CLPD × 埃尔德什-施特劳斯猜想（Erdős–Straus Conjecture）

围绕著名单位分数丢番图方程 $\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$（等价于 $4xyz = n(xy+xz+yz)$，$n \ge 2$），[`lean/CLPD_ErdosStraus_Verified.lean`](lean/CLPD_ErdosStraus_Verified.lean) 建立了四阶段纯构造性机器证明体系：

1. **素数归约、Type-I/II 分母整除二分与阿基米德走廊（`ESC-0..ESC-5`）**：构造性提取任意 $n \ge 2$ 的素因子，给出基素数 $\{2,3,5,7\}$ 零公理（`[]`）证书，严格证明奇素数 $p \ge 3$ 必整除任一解中恰 $1$ 个（Type-II）或 $2$ 个（Type-I）分母（`esc_odd_prime_denominator_divisibility`），并将有序最小分母锁定在紧致走廊 $n < 4x \le 3n$（`esc_archimedean_corridor_window`）。
2. **CLPD 双核偏移除数账本充要等价（`ESC-6..ESC-10`）**：证明原方程与偏移除数账本 $4x = n+d,\; AB = (nx)^2,\; dy = A+nx,\; dz = B+nx$ 的精确 $\mathbb{N}$ 双向充要等价（`esc_iff_clpd_offset_divisor_ledger`），并导出无除法 **Type-II 偏移核**（`clpd_type2_offset_kernel`）与 **主 Type-I 线性核**（`clpd_type1_abv_linear_kernel`）。
3. **模 $840$ 八规则完备级联与 $2 \le n \le 10,368$ 全区间无条件闭合（`ESC-11..ESC-13`）**：仅用 **8 条显式 CLPD 符号规则**通过 $4 \to 8 \to 24 \to 120 \to 840$ 共 31 分支决策树闭合全部 `186/192` 个非莫德尔互素同余类（覆盖自然数总密度的 **`834/840 = 99.28571%`**，`clpd_mod840_complete_dichotomy`），并在不使用 `decide` 布尔反射的前提下无条件符号证明了区间 $2 \le n \le 10,368$ 内全部 `10,367` 个整数满足猜想（`erdos_straus_unconditional_all_n_le_10368`）。
4. **费马小定理与二次剩余覆盖阻塞主定理（`ESC-14..ESC-18`）**：从零构造二项式系数并证明素数费马小定理（`fermat_little_theorem_prime`）、$q \equiv 3 \pmod 4$ 平方和锁死引理（`prime_mod4_eq_3_sum_squares_obstruction`）及索菲·热尔曼恒等式，最终严格证明主阻塞定理 `clpd_quadratic_covering_obstruction`：在互素奇平方 $n = (2s+1)^2$ 上，Type-I 对角线性核与 Type-II 平方偏移核均因 $d \equiv 3 \pmod 4$ 引入模 $4$ 余 $3$ 素因子而无条件导出 `False`！

> **科学诚实性边界声明 (Scientific Boundary Statement)**：截至 2026 年最新数论文献（[Elsholtz & Tao 2013](https://arxiv.org/abs/1107.1010)、[Lopez 2024](https://arxiv.org/html/2404.01508v3)、[Mihnea & Dumitru 2025 ($10^{18}$)](https://arxiv.org/html/2509.00128v1)、[Mballa 2026](https://arxiv.org/html/2602.20036v2)、[Dahan 2026](https://arxiv.org/abs/2608.24035)），针对无穷多满足 $p \equiv 1, 121, 169, 289, 361, 529 \pmod{840}$ 的任意莫德尔类素数的全局埃尔德什-施特劳斯猜想在数学界仍属**公开未决难题**。定理 `ESC-12` 将整个全局猜想精确压缩为单一前沿素数谓词 `MordellPrimeOffsetConjecture`，而定理 `ESC-18` 在形式化层面严格证明了为何任何固定有限模数的同余覆盖系统皆无法跨越二次剩余壁垒——尽管实证审计显示 $p \le 2,000,000$ 内的全部 `4,519` 个莫德尔素数 `100%` 存在极小偏移解（尖锐上界 $d_{\max} = 59$，出现在 $p = 118,801$）。

![Multi-Modulus CLPD Sieve Decay](assets/fig_esc_sieve_decay_cn.png)

![Mordell Prime Minimal Offset Spectrum](assets/fig_esc_mordell_offsets_cn.png)

---

## 仓库目录结构与一键复现验证 (Repository Layout & Local Reproduction)

```text
LedgerPrism/
├── lean/
│   ├── CLPD_v2_1_Obstruction_Verified.lean     # CLPD v2.1 核心形式化库 (2,014 行, 291 命题, 60 项公理审计)
│   └── CLPD_ErdosStraus_Verified.lean          # CLPD × Erdős–Straus 形式化库 (1,445 行, 211 命题, ESC-0..18)
├── papers/
│   ├── CLPD_v2_1_Monograph_CN.pdf              # CLPD v2.1 中文学术专著 (LuaLaTeX 编译)
│   ├── CLPD_v2_1_Monograph_EN.pdf              # CLPD v2.1 英文学术专著 (LuaLaTeX 编译)
│   ├── CLPD_ErdosStraus_Monograph_CN.pdf       # CLPD × Erdős–Straus 中文学术专著
│   └── CLPD_ErdosStraus_Monograph_EN.pdf       # CLPD × Erdős–Straus 英文学术专著
├── latex/                                      # 四篇双语专著完整 LuaLaTeX 源码 (.tex)
├── scripts/
│   ├── clpd_v21_comprehensive_audit.py         # CLPD v2.1 10万奇种子走廊/D6互素团 + 36万双块扫描审计
│   ├── clpd_v21_audit_summary.json             # CLPD v2.1 精确审计结果账本
│   ├── esc_master_audit.py                     # Erdős–Straus 13级模筛 (M<=2,882,880) + 200万内素数审计
│   ├── esc_clpd_audit.json                     # Erdős–Straus 精确审计结果账本
│   └── generate_repo_figures.py                # 双语矢量 PDF 与高清 PNG 科研图表生成脚本
├── assets/                                     # README 展示高清科研图表 (.png)
├── lean-toolchain                              # leanprover/lean4:v4.37.0-rc2
├── lakefile.toml                               # LedgerPrism v2.1.0 包配置
└── LICENSE                                     # MIT License
```

### 本地复现命令 (One-Command Verification)

```bash
# 1. 官方 Lean 4 (v4.37.0-rc2) 内核零公理检查
lean lean/CLPD_v2_1_Obstruction_Verified.lean
lean lean/CLPD_ErdosStraus_Verified.lean

# 2. 运行精确数论审计与双语图表生成
python3 scripts/clpd_v21_comprehensive_audit.py
python3 scripts/esc_master_audit.py
python3 scripts/generate_repo_figures.py

# 3. 编译全部四篇双语学术专著 PDF
cd latex
for tex in CLPD_v2_1_Monograph_CN.tex CLPD_v2_1_Monograph_EN.tex CLPD_ErdosStraus_Monograph_CN.tex CLPD_ErdosStraus_Monograph_EN.tex; do
  lualatex -interaction=nonstopmode -halt-on-error "$tex"
  lualatex -interaction=nonstopmode -halt-on-error "$tex"
done
```


### 历史版本保留 (Preserved v1.1 Archive)

仓库同时完整保留 `v1.1` 历史源码与草稿文件（`lean_parts/`、`latex/LedgerPrism_CN_v1_1.tex`、`scripts/audit_clpd.py`、`bootstrap/part1.b64`），与本次升级的 `v2.1` 及 `Erdős–Straus` 专著模块并存。

## License

Released under the [MIT License](LICENSE).
