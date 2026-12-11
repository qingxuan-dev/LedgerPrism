import os
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.join(ROOT, "scripts")
LATEX_DIR = os.path.join(ROOT, "latex")
ASSETS_DIR = os.path.join(ROOT, "assets")
os.makedirs(LATEX_DIR, exist_ok=True)
os.makedirs(ASSETS_DIR, exist_ok=True)

cjk_candidates = [
    "Noto Sans CJK SC",
    "Noto Sans CJK JP",
    "Noto Serif CJK SC",
    "Droid Sans Fallback",
    "DejaVu Sans",
]
available_fonts = {f.name for f in font_manager.fontManager.ttflist}
chosen_cjk = next((c for c in cjk_candidates if c in available_fonts), "DejaVu Sans")

with open(os.path.join(SCRIPTS_DIR, "clpd_v21_audit_summary.json"), "r", encoding="utf-8") as f:
    v21 = json.load(f)

with open(os.path.join(SCRIPTS_DIR, "esc_clpd_audit.json"), "r", encoding="utf-8") as f:
    esc = json.load(f)

NAVY = "#123A6D"
BLUE = "#2B6CB0"
OCHRE = "#B0481C"
TEAL = "#0F766E"
SLATE = "#475569"

def set_font(lang):
    if lang == "cn":
        plt.rcParams["font.sans-serif"] = [chosen_cjk, "DejaVu Sans"]
    else:
        plt.rcParams["font.sans-serif"] = ["DejaVu Sans"]
    plt.rcParams["axes.unicode_minus"] = False

def build_v21_figure(lang):
    set_font(lang)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), dpi=300)

    # Panel A: D6 = {-5,-3,-1,+1,+3,+5} mod-5 uniform channel partition across 100,000 odd seeds
    ch_labels = ["d = -3\n(x≡3)", "d = -1\n(x≡1)", "d = +1\n(x≡4)", "d = +3\n(x≡2)", "d = ±5\n(x≡0)"]
    ch_counts = [20000, 20000, 20000, 20000, 20000]
    bars = ax1.bar(ch_labels, ch_counts, color=[NAVY, BLUE, TEAL, "#1D4ED8", OCHRE], width=0.56)
    ax1.set_ylim(0, 24500)
    ax1.grid(axis="y", linestyle="--", alpha=0.35)
    for b, c in zip(bars, ch_counts):
        ax1.text(
            b.get_x() + b.get_width() / 2.0,
            b.get_height() + 450,
            f"{c:,}\n(20.0%)",
            ha="center", va="bottom", fontsize=8.0, fontweight="bold", color="#1E293B"
        )
    if lang == "cn":
        ax1.set_xlabel("六通道平滑互素团 D6 = {-5,-3,-1,+1,+3,+5} 模 5 激活通道", fontsize=9.6, fontweight="bold")
        ax1.set_ylabel("奇种子命中频数 (总计 100,000)", fontsize=9.6, fontweight="bold")
        ax1.set_title("(a) D6 六通道模 5 均匀激活与 150 万对互素检验", fontsize=10.6, fontweight="bold", pad=10)
    else:
        ax1.set_xlabel("Active 5-adic Channel in Clique D6 = {-5,-3,-1,+1,+3,+5}", fontsize=9.6, fontweight="bold")
        ax1.set_ylabel("Odd Seeds Matched (100,000 Total)", fontsize=9.6, fontweight="bold")
        ax1.set_title("(a) Uniform Mod-5 Channel Partition & 1.5M Coprime Checks", fontsize=10.5, fontweight="bold", pad=10)

    # Panel B: 360,000 2-Block Collar Scan Survivor Cascade
    stages_cn = ["双块候选总数\n(L1,R1,L2,R2)", "收缩领口字\n(2^(L+R) < 3^L)", "粗 {2,3} 模数\n幸存孤岛", "精确二进 + D6\n模 5 耦合幸存"]
    stages_en = ["Total 2-Block\nTuples Scanned", "Contractive\nCollar Words", "Coarse {2,3}\nIsland Survivors", "Exact Dyadic +\nD6 Mod-5 Survivors"]
    vals = [360000, 216201, 6, 0]
    plot_vals = [360000, 216201, 6, 0.4]
    st_labels = stages_cn if lang == "cn" else stages_en
    b2 = ax2.bar(st_labels, plot_vals, color=[SLATE, BLUE, OCHRE, TEAL], width=0.54)
    ax2.set_yscale("log")
    ax2.set_ylim(0.25, 1200000)
    ax2.grid(axis="y", which="both", linestyle="--", alpha=0.35)
    for b, real_v in zip(b2, vals):
        lbl = f"{real_v:,}" if real_v > 0 else ("0 (100% 斩断)" if lang == "cn" else "0 (100% Eliminated)")
        ax2.text(
            b.get_x() + b.get_width() / 2.0,
            b.get_height() * 1.32,
            lbl,
            ha="center", va="bottom", fontsize=8.2,
            fontweight="bold", color=TEAL if real_v == 0 else "#1E293B"
        )
    if lang == "cn":
        ax2.set_xlabel("CLPD v2.1 局部阻塞演算过滤阶段", fontsize=9.6, fontweight="bold")
        ax2.set_ylabel("存活参数族数量 (对数刻度)", fontsize=9.6, fontweight="bold")
        ax2.set_title("(b) 360,000 双块收敛领口扫描与孤岛清零曲线", fontsize=10.6, fontweight="bold", pad=10)
    else:
        ax2.set_xlabel("CLPD v2.1 Obstruction Filtering Stage", fontsize=9.6, fontweight="bold")
        ax2.set_ylabel("Surviving Collar Families (Log Scale)", fontsize=9.6, fontweight="bold")
        ax2.set_title("(b) 360,000 Two-Block Collar Scan & Complete Island Extinction", fontsize=10.5, fontweight="bold", pad=10)

    fig.tight_layout(pad=1.35)
    pdf_name = f"fig_v21_clique_and_islands_{lang}.pdf"
    png_name = f"fig_clpd_v21_architecture_{lang}.png"
    fig.savefig(os.path.join(LATEX_DIR, pdf_name), format="pdf", bbox_inches="tight")
    fig.savefig(os.path.join(ASSETS_DIR, png_name), format="png", dpi=240, bbox_inches="tight")
    plt.close(fig)

def build_esc_sieve_figure(lang):
    set_font(lang)
    prog = esc["chain_stats"]
    moduli = [row["M"] for row in prog]
    surv_pct = [100.0 * row["survivors"] / row["M"] for row in prog]
    rules_cnt = [row["rules"] for row in prog]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)
    ax1.plot(moduli, surv_pct, marker="o", linewidth=2.2, color=NAVY, markersize=5.5)
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_ylim(0.10, 42.0)
    ax1.grid(True, which="both", linestyle="--", alpha=0.35)

    ann_pts = {
        4: ("M=4\n25.00%", (14, -6)),
        840: ("M=840 (Mordell)\n0.7143% (6/840)", (10, 10)),
        120120: ("M=120,120\n0.1981%", (-18, 18)),
        2882880: ("M=2,882,880\n0.1645%", (-88, -22)),
    }
    for m_val, y_val in zip(moduli, surv_pct):
        if m_val in ann_pts:
            txt_lbl, offset = ann_pts[m_val]
            ax1.annotate(
                txt_lbl, xy=(m_val, y_val), xytext=offset, textcoords="offset points",
                fontsize=8.2, color=OCHRE if m_val in (840, 2882880) else NAVY,
                fontweight="bold", arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8)
            )

    ax2.plot(moduli, rules_cnt, marker="s", linewidth=2.2, color=OCHRE, markersize=5.2)
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_ylim(1.2, 240000)
    ax2.grid(True, which="both", linestyle="--", alpha=0.35)

    if lang == "cn":
        ax1.set_xlabel("筛法模数 M (对数刻度)", fontsize=10, fontweight="bold")
        ax1.set_ylabel("未覆盖残余同余类占比 (%)", fontsize=10, fontweight="bold")
        ax1.set_title("(a) 多模数 CLPD 账本筛法残余密度衰减", fontsize=11, fontweight="bold", pad=10)
        ax2.set_xlabel("筛法模数 M (对数刻度)", fontsize=10, fontweight="bold")
        ax2.set_ylabel("激活 CLPD 偏移除数规则数", fontsize=10, fontweight="bold")
        ax2.set_title("(b) 覆盖率趋近饱和时的规则数膨胀（二次剩余壁垒）", fontsize=11, fontweight="bold", pad=10)
        ax2.annotate("M=840: 仅需 8 条极小规则\n即闭合 99.2857% 自然数", xy=(840, 337), xytext=(8, -32),
                     textcoords="offset points", fontsize=8.3, color=NAVY, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        ax2.annotate("M=2,882,880:\n90,987 条规则闭合 99.8355%", xy=(2882880, 90987), xytext=(-168, 6),
                     textcoords="offset points", fontsize=8.3, color=OCHRE, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        pdf_name = "fig_esc_sieve_decay.pdf"
    else:
        ax1.set_xlabel("Sieve Modulus M (Log Scale)", fontsize=10, fontweight="bold")
        ax1.set_ylabel("Uncovered Residue Density (%)", fontsize=10, fontweight="bold")
        ax1.set_title("(a) Multi-Modulus CLPD Sieve Residual Density Decay", fontsize=10.8, fontweight="bold", pad=10)
        ax2.set_xlabel("Sieve Modulus M (Log Scale)", fontsize=10, fontweight="bold")
        ax2.set_ylabel("Active CLPD Offset-Divisor Rules", fontsize=10, fontweight="bold")
        ax2.set_title("(b) Rule Explosion Near Quadratic-Residue Barrier", fontsize=10.8, fontweight="bold", pad=10)
        ax2.annotate("M=840: 8 minimal symbolic rules\nclose 99.2857% of all integers", xy=(840, 337), xytext=(8, -32),
                     textcoords="offset points", fontsize=8.2, color=NAVY, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        ax2.annotate("M=2,882,880:\n90,987 rules close 99.8355%", xy=(2882880, 90987), xytext=(-165, 6),
                     textcoords="offset points", fontsize=8.2, color=OCHRE, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        pdf_name = "fig_esc_sieve_decay_en.pdf"

    fig.tight_layout(pad=1.4)
    fig.savefig(os.path.join(LATEX_DIR, pdf_name), format="pdf", bbox_inches="tight")
    fig.savefig(os.path.join(ASSETS_DIR, f"fig_esc_sieve_decay_{lang}.png"), format="png", dpi=240, bbox_inches="tight")
    plt.close(fig)

def build_esc_mordell_figure(lang):
    set_font(lang)
    top_d = esc["top_d"]
    d_labels = [f"d={row[0]}" for row in top_d[:10]]
    d_counts = [row[1] for row in top_d[:10]]
    total_mp = esc["mordell_primes_2M"]
    d_pcts = [100.0 * c / total_mp for c in d_counts]

    fig, (bx1, bx2) = plt.subplots(1, 2, figsize=(11.2, 4.2), dpi=300)
    bars = bx1.bar(d_labels, d_counts, color=[NAVY if i < 3 else BLUE for i in range(len(d_labels))], width=0.62)
    bx1.grid(axis="y", linestyle="--", alpha=0.35)
    bx1.set_ylim(0, max(d_counts) * 1.18)
    for bar, cnt, pct in zip(bars, d_counts, d_pcts):
        bx1.text(
            bar.get_x() + bar.get_width() / 2.0, bar.get_height() + 26,
            f"{cnt}\n({pct:.1f}%)", ha="center", va="bottom",
            fontsize=7.4, color="#1E293B", fontweight="bold"
        )

    sorted_d = sorted(top_d, key=lambda r: r[0])
    xs_d = [r[0] for r in sorted_d]
    cum = []
    running = 0
    for _, c in sorted_d:
        running += c
        cum.append(100.0 * running / total_mp)

    bx2.step(xs_d, cum, where="post", linewidth=2.3, color=OCHRE)
    bx2.scatter(xs_d, cum, color=NAVY, s=26, zorder=4)
    bx2.axhline(100.0, linestyle=":", color=TEAL, linewidth=1.2)
    bx2.set_ylim(30, 103.5)
    bx2.grid(True, linestyle="--", alpha=0.35)

    if lang == "cn":
        bx1.set_xlabel("最小成功偏移量 d = 4x - p (皆满足 d ≡ 3 mod 4)", fontsize=9.8, fontweight="bold")
        bx1.set_ylabel("莫德尔类素数频数 (总计 4,519 个)", fontsize=9.8, fontweight="bold")
        bx1.set_title("(a) p ≤ 2,000,000 莫德尔素数前 10 大偏移量分布", fontsize=10.8, fontweight="bold", pad=10)
        bx2.set_xlabel("最大允许偏移阈值 D_max (d ≤ D_max)", fontsize=9.8, fontweight="bold")
        bx2.set_ylabel("累积闭合莫德尔素数百分比 (%)", fontsize=9.8, fontweight="bold")
        bx2.set_title("(b) 莫德尔素数累积闭合曲线 (d_max = 59 达 100%)", fontsize=10.8, fontweight="bold", pad=10)
        bx2.annotate("d ≤ 11 已闭合 84.27%\n(3,808 / 4,519)", xy=(11, 84.27), xytext=(18, 64),
                     fontsize=8.4, fontweight="bold", color=NAVY,
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        bx2.annotate("全局尖锐上界 d = 59 (100%)\n极值素数 p = 118,801", xy=(59, 100.0), xytext=(29, 86),
                     fontsize=8.4, fontweight="bold", color=OCHRE,
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        pdf_name = "fig_esc_mordell_offsets.pdf"
    else:
        bx1.set_xlabel("Minimal Successful Offset d = 4x - p (all d ≡ 3 mod 4)", fontsize=9.8, fontweight="bold")
        bx1.set_ylabel("Mordell-Class Prime Count (4,519 Total)", fontsize=9.8, fontweight="bold")
        bx1.set_title("(a) Top-10 Minimal Offsets Across Primes p ≤ 2,000,000", fontsize=10.6, fontweight="bold", pad=10)
        bx2.set_xlabel("Offset Threshold D_max (d ≤ D_max)", fontsize=9.8, fontweight="bold")
        bx2.set_ylabel("Cumulative Mordell Primes Closed (%)", fontsize=9.8, fontweight="bold")
        bx2.set_title("(b) Cumulative Closure Curve (100% Closed at d_max = 59)", fontsize=10.6, fontweight="bold", pad=10)
        bx2.annotate("d ≤ 11 closes 84.27%\n(3,808 / 4,519)", xy=(11, 84.27), xytext=(18, 64),
                     fontsize=8.3, fontweight="bold", color=NAVY,
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        bx2.annotate("Sharp bound d = 59 (100%)\nattained at p = 118,801", xy=(59, 100.0), xytext=(29, 86),
                     fontsize=8.3, fontweight="bold", color=OCHRE,
                     arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.8))
        pdf_name = "fig_esc_mordell_offsets_en.pdf"

    fig.tight_layout(pad=1.35)
    fig.savefig(os.path.join(LATEX_DIR, pdf_name), format="pdf", bbox_inches="tight")
    fig.savefig(os.path.join(ASSETS_DIR, f"fig_esc_mordell_offsets_{lang}.png"), format="png", dpi=240, bbox_inches="tight")
    plt.close(fig)

if __name__ == "__main__":
    for lg in ("cn", "en"):
        build_v21_figure(lg)
        build_esc_sieve_figure(lg)
        build_esc_mordell_figure(lg)
    print("Generated all bilingual PDF + PNG figures cleanly.")
