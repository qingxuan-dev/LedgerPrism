import os
import json, math
from collections import Counter

def v_p(p, n):
    c = 0
    while n > 0 and n % p == 0:
        n //= p
        c += 1
    return c

def strip_p(p, n):
    while n > 0 and n % p == 0:
        n //= p
    return n

def core235(n):
    return strip_p(5, strip_p(3, strip_p(2, n)))

def syracuse_odd(x):
    return strip_p(2, 3 * x + 1)

# 1. Audit Bridge 1: Corridor Residency across 100,000 odd seeds (3 <= x <= 200,001)
corridor_checks = 0
max_step_ratio = 0.0
corridor_skip_violations = 0
multi_layer_trajectories = 0
multi_layer_checks = 0

for x0 in range(3, 200003, 2):
    tx = syracuse_odd(x0)
    corridor_checks += 1
    r = tx / x0
    if r > max_step_ratio:
        max_step_ratio = r
    assert tx < 2 * x0
    n0 = x0.bit_length() - 1  # 2^n0 <= x0 < 2^(n0+1)
    n1 = tx.bit_length() - 1
    if n1 > n0 + 1:
        corridor_skip_violations += 1

# Also trace full rising segments on first 25,000 odd seeds to verify multi-layer residency
for x0 in range(3, 50003, 2):
    n = x0.bit_length()  # x0 < 2^n
    cur = x0
    visited_layers = {cur.bit_length() - 1}
    max_layer = cur.bit_length() - 1
    for step in range(1, 80):
        cur = syracuse_odd(cur)
        lay = cur.bit_length() - 1
        visited_layers.add(lay)
        if lay > max_layer:
            max_layer = lay
        if cur == 1:
            break
    if max_layer >= n:
        k = max_layer - n
        multi_layer_trajectories += 1
        for j in range(k + 1):
            multi_layer_checks += 1
            assert (n + j) in visited_layers, f"Skipped layer {n+j} from seed {x0}"

# 2. Audit Bridge 2: Sextuple {2,3,5}-Smooth Clique across 100,000 odd seeds (7 <= x <= 200,005)
offsets6 = [-5, -3, -1, 1, 3, 5]
clique6_seeds = 0
clique6_pair_checks = 0
mod5_active_hist = Counter()

for x in range(7, 200007, 2):
    clique6_seeds += 1
    vals = [x + d for d in offsets6]
    cores = [core235(v) for v in vals]
    active_d = [d for d, v in zip(offsets6, vals) if v % 5 == 0]
    assert len(active_d) >= 1
    mod5_active_hist[tuple(active_d)] += 1
    for i in range(6):
        for j in range(i + 1, 6):
            clique6_pair_checks += 1
            if math.gcd(cores[i], cores[j]) != 1:
                raise AssertionError(f"Non-coprime cores at x={x}")

# 3. Audit Bridge 3: Mod-5 Phase Automaton on (ell mod 4, r mod 4, x0 mod 5)
# Single block: 2^r * (x1 + 1) = 3^ell * u1 + (2^r - 1), where x0 + 1 = 2^ell * u1
# Equivalently, multiplying by 2^ell: 2^(ell+r) * x1 = 3^ell * x0 + (3^ell - 2^ell)
mod5_phase_table = {}
for ell_m4 in range(4):
    for r_m4 in range(4):
        row = {}
        for x0_m5 in range(5):
            # Test consistency across multiple representatives ell = ell_m4 + 4*a, r = r_m4 + 4*b (with ell,r >= 1)
            seen = set()
            for a in range(1, 4):
                for b in range(1, 4):
                    ell = ell_m4 + 4 * a
                    r = r_m4 + 4 * b
                    inv_q = pow(2 ** (ell + r), -1, 5)
                    x1_m5 = ((3 ** ell) * x0_m5 + (3 ** ell - 2 ** ell)) * inv_q % 5
                    # Which d in {-5,-3,-1,+1,+3,+5} is 0 mod 5 for x1?
                    act = [d for d in [-3, -1, 1, 3, 5] if (x1_m5 + d) % 5 == 0][0]
                    seen.add((x1_m5, act))
            assert len(seen) == 1
            row[x0_m5] = list(seen)[0]
        mod5_phase_table[f"({ell_m4},{r_m4})"] = row

# 4. Audit Module C & Extended Convergent Scan:
# Scan ALL 2-block words (1 <= l1,l2 <= 30, 1 <= r1,r2 <= 20: 360,000 tuples) under FULL PosOdd dyadic modulus M_full = 2 * Q / 2^l1 AND M_full * 5!
two_block_total = 0
two_block_contractive = 0
surv_coarse_23 = []
surv_full_dyadic = []
surv_full_235 = []

for l1 in range(1, 31):
    A1 = 3 ** l1
    P1 = 2 ** l1
    for r1 in range(1, 21):
        Q1 = 2 ** (l1 + r1)
        C1 = A1 - P1
        for l2 in range(1, 31):
            A2 = 3 ** l2
            P2 = 2 ** l2
            A = A2 * A1
            for r2 in range(1, 21):
                two_block_total += 1
                Q2 = 2 ** (l2 + r2)
                Q = Q2 * Q1
                if Q <= A:
                    continue
                two_block_contractive += 1
                D = Q - A
                C2 = A2 - P2
                C = A2 * C1 + Q1 * C2
                defect1 = C + D
                U_u1 = defect1 // (D * P1)
                if U_u1 < 1:
                    continue
                Span = U_u1 - 1
                M_coarse = 2 ** (r1 + r2 + 1)
                M_full = 2 * (Q // P1)  # = 2^(r1 + l2 + r2 + 1)
                if Span >= M_coarse:
                    surv_coarse_23.append({"word": [l1, r1, l2, r2], "D": D, "U_u1": U_u1, "Span": Span, "M_coarse": M_coarse, "M_full": M_full})
                if Span >= M_full:
                    surv_full_dyadic.append({"word": [l1, r1, l2, r2], "D": D, "U_u1": U_u1, "Span": Span, "M_full": M_full})
                if Span >= 5 * M_full:
                    surv_full_235.append({"word": [l1, r1, l2, r2], "D": D, "U_u1": U_u1, "Span": Span, "M_full_5": 5 * M_full})

summary = {
    "corridor_audit": {
        "single_step_seeds": corridor_checks,
        "max_step_ratio": round(max_step_ratio, 6),
        "corridor_skip_violations": corridor_skip_violations,
        "multi_layer_trajectories": multi_layer_trajectories,
        "multi_layer_residency_checks": multi_layer_checks,
    },
    "clique6_audit": {
        "odd_seeds_tested": clique6_seeds,
        "pairwise_gcd_checks": clique6_pair_checks,
        "mod5_active_channel_counts": {str(k): v for k, v in mod5_active_hist.items()},
    },
    "mod5_automaton_verified_states": 16 * 5,
    "two_block_360k_scan": {
        "total_tuples": two_block_total,
        "contractive_tuples": two_block_contractive,
        "coarse_23_survivors_count": len(surv_coarse_23),
        "coarse_23_survivors": surv_coarse_23,
        "full_dyadic_survivors_count": len(surv_full_dyadic),
        "full_dyadic_survivors": surv_full_dyadic,
        "full_235_survivors_count": len(surv_full_235),
    },
}

out_json = os.path.join(os.path.dirname(os.path.abspath(__file__)), "clpd_v21_audit_summary.json")
with open(out_json, "w") as f:
    json.dump(summary, f, indent=2)

print(json.dumps(summary, indent=2))
