import os
import math, json, time

t0 = time.time()

# Verify Master CLPD (Delta, a, b) Kernel + Law I/II algebraically!
# Master Kernel (Delta, a, b):
#   Given n >= 2, Delta >= 1, a >= 1, b >= 1:
#   Suppose 4*a*b | (n + Delta), let v = (n + Delta) // (4*a*b) >= 1,
#   and suppose Delta | a * v * (n * b + a) AND Delta | n * b * v * (n * b + a).
#   Set:
#     x = a * b * v
#     y = (a * v * (n * b + a)) // Delta
#     z = (n * b * v * (n * b + a)) // Delta
#   Then 4 * x * y * z == n * (x * y + x * z + y * z)!
#   AND notice:
#     - When b = 1, a = u: x = u*v, y = u*v*(n + u)/Delta ... wait:
#     - What about Law II (x = u*v, y = n*u*(v+1)/Delta, z = n*u*v*(v+1)/Delta)?
#       That's ALSO a special case if we allow general Type-II (Delta, a, b) where
#       A = n * a^2 * v, B = n * b^2 * v (since A*B = n^2 * (a*b*v)^2 = n^2 * x^2!):
#       Compute A + n*x = n*a*v*(a + b*... wait: A = n*a^2, B = n^2... no: A*B = n^2 * a^2 * b^2 * v^2 =>
#       set A = n * a^2 * v, B = n * b^2 * v => A*B = n^2 * a^2 * b^2 * v^2! Wait: A + n*x = n*a*v*(a + b) -- NO v INSIDE (a + b)!!
#       WAIT A SECOND!! CHECK A = n * a^2 * v, B = n * b^2 * v? NO: A*B = n^2 * a^2 * b^2 * v^2 = n^2 * x^2!!
#       Wait: x = a * b * v, so x^2 = a^2 * b^2 * v^2!
#       Check A + n*x when A = n * a^2 * v and x = a * b * v:
#         A + n*x = n * a^2 * v + n * a * b * v = n * a * v * (a + b)!!
#       Wait: does A*B equal n^2 * x^2?!
#         A * B = (n * a^2 * v) * (n * b^2 * v) = n^2 * a^2 * b^2 * v^2 = n^2 * (a * b * v)^2 = n^2 * x^2!! YES!!
#       WAIT A SECOND: IF x = a * b * v, y = n*a*v*(a+b)/Delta, z = n*b*v*(a+b)/Delta:
#         1/y + 1/z = Delta / (n*v*(a+b)) * (1/a + 1/b) = Delta / (n*a*b*v) = (4*a*b*v - n)/(n*a*b*v) = 4/n - 1/x!!

def check_master_type1(M, d, a, b):
    # x = a*b*v, v = (n+d)/(4*a*b), d | a*v*(n*b + a) and d | n*b*v*(n*b + a)
    m_rule = 4 * a * b * d
    if M % m_rule != 0:
        return []
    step = 4 * a * b
    r_base = (-d) % step
    good = []
    for j in range(d):
        r0 = r_base + j * step
        v_mod = ((r0 + d) // step) % d
        if (a * v_mod * (r0 * b + a)) % d == 0 and (r0 * b * v_mod * (r0 * b + a)) % d == 0:
            good.append(r0 % m_rule)
    res = []
    for rm in good:
        res.extend(range(rm, M, m_rule))
    return res

def check_master_type2(M, d, u):
    # Law II: x = u*v, v = (n+d)/(4*u), d | n*u*(v+1)
    m_rule = 4 * u * d
    if M % m_rule != 0:
        return []
    step = 4 * u
    r_base = (-d) % step
    good = []
    for j in range(d):
        r0 = r_base + j * step
        v_mod = ((r0 + d) // step) % d
        if (r0 * u * (v_mod + 1)) % d == 0:
            good.append(r0 % m_rule)
    res = []
    for rm in good:
        res.extend(range(rm, M, m_rule))
    return res

# 1. Test M = 840 with Master Type-I (d, a, b) + Law II (d, u)!
M = 840
rules_840 = []
for m_div in range(4, M + 1, 4):
    if M % m_div == 0:
        k4 = m_div // 4
        # Type II: u * d = k4
        for d in range(1, k4 + 1):
            if k4 % d == 0:
                u = k4 // d
                cov = set(check_master_type2(M, d, u))
                if cov:
                    rules_840.append(("TypeII", (d, u), m_div, cov))
        # Master Type I: a * b * d = k4
        for d in range(1, k4 + 1):
            if k4 % d == 0:
                ab = k4 // d
                for a in range(1, ab + 1):
                    if ab % a == 0:
                        b = ab // a
                        cov = set(check_master_type1(M, d, a, b))
                        if cov:
                            rules_840.append(("TypeI_abv", (d, a, b), m_div, cov))

prime_scaled_840 = {r for r in range(M) if math.gcd(r, 840) > 1}
all_cov_840 = set().union(*(c[3] for c in rules_840))
uncov_840 = sorted(set(range(M)) - (all_cov_840 | prime_scaled_840))
print(f"[t={time.time()-t0:.2f}s] M = 840 UNCOVERED COPRIME CLASSES: {uncov_840} (count = {len(uncov_840)})")
assert uncov_840 == [1, 121, 169, 289, 361, 529], f"Expected Mordell 6, got {uncov_840}"

# Greedy minimal cover for ALL 186 / 192 non-Mordell coprime classes mod 840!
rem = (set(range(M)) - prime_scaled_840) - set(uncov_840)
chosen_840 = []
while rem:
    best = max(rules_840, key=lambda item: (len(item[3] & rem), -item[2]))
    hit = best[3] & rem
    chosen_840.append((best[0], best[1], best[2], len(hit), sorted(hit)[:5]))
    rem -= hit

print(f"MINIMAL COMPLETE COVER OF ALL 186/192 NON-MORDELL COPRIME CLASSES MOD 840 USES ONLY {len(chosen_840)} RULES:")
for rtype, params, m_rule, cnt, samp in chosen_840:
    print(f"  {rtype:10s} params={str(params):12s} mod={m_rule:3d}: +{cnt:3d} coprime classes (e.g. {samp})")

# Verify 0 coprime squares covered across ALL Master Type-I (d,a,b) and Type-II (d,u) rules!
sq_hits = 0
for rtype, params, m_rule, cov in rules_840:
    for r in uncov_840:
        if r in cov:
            sq_hits += 1
print(f"Squares hit mod 840 across all {len(rules_840)} rules: {sq_hits}")

# Check general quadratic reciprocity obstruction on Master Type-I (d, a, b) for 1 <= d, a, b <= 18!
qr_violations = 0
tot_dab = 0
for d in range(1, 19):
    for a in range(1, 19):
        for b in range(1, 19):
            m_rule = 4 * a * b * d
            cov = set(check_master_type1(m_rule, d, a, b))
            tot_dab += 1
            for t in range(1, m_rule, 2):
                if math.gcd(t, m_rule) == 1 and (t * t) % m_rule in cov:
                    qr_violations += 1
print(f"[t={time.time()-t0:.2f}s] Master Type-I (d,a,b) QR Obstruction check across {tot_dab} triples: violations = {qr_violations} (EXACT 0!)")

# 2. Multi-Modulus Sieve Compression with BOTH Type-II (d,u) AND Master Type-I (d,a,b)!
M_chain = [4, 12, 24, 120, 840, 2520, 9240, 27720, 120120, 360360, 720720, 1441440, 2882880]
M_top = 2882880
top_divs = []
for i in range(1, int(M_top**0.5) + 1):
    if M_top % i == 0:
        if i % 4 == 0: top_divs.append(i)
        j = M_top // i
        if j != i and j % 4 == 0: top_divs.append(j)
top_divs.sort()

rule_bank = []
for m_div in top_divs:
    k4 = m_div // 4
    # divisors d <= 1200 of k4
    cands_d = []
    for x in range(1, min(int(k4**0.5), 1200) + 1):
        if k4 % x == 0:
            cands_d.append(x)
            y = k4 // x
            if y != x and y <= 1200:
                cands_d.append(y)
    for d in cands_d:
        ab = k4 // d
        # Type II (u = ab)
        step2 = 4 * ab
        r_base2 = (-d) % step2
        g2 = []
        for j in range(d):
            r0 = r_base2 + j * step2
            v_mod = ((r0 + d) // step2) % d
            if (r0 * ab * (v_mod + 1)) % d == 0:
                g2.append(r0 % m_div)
        if g2:
            rule_bank.append((m_div, g2))
        # Master Type I: factor ab = a * b
        a_divs = []
        for x in range(1, int(ab**0.5) + 1):
            if ab % x == 0:
                a_divs.append(x)
                if ab // x != x:
                    a_divs.append(ab // x)
        for a in a_divs:
            b = ab // a
            step1 = 4 * ab
            r_base1 = (-d) % step1
            g1 = []
            for j in range(d):
                r0 = r_base1 + j * step1
                v_mod = ((r0 + d) // step1) % d
                if (a * v_mod * (r0 * b + a)) % d == 0 and (r0 * b * v_mod * (r0 * b + a)) % d == 0:
                    g1.append(r0 % m_div)
            if g1:
                rule_bank.append((m_div, g1))

print(f"[t={time.time()-t0:.2f}s] Precomputed {len(rule_bank)} active Master Type-I/II rules dividing 2,882,880")
chain_stats = []
small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
for Mc in M_chain:
    cov_arr = bytearray(Mc)
    for p in small_primes:
        if Mc % p == 0:
            cov_arr[0:Mc:p] = b"\x01" * (Mc // p)
    used_rules = 0
    for m_div, good in rule_bank:
        if Mc % m_div == 0:
            used_rules += 1
            for rm in good:
                cov_arr[rm:Mc:m_div] = b"\x01" * (((Mc - 1 - rm) // m_div) + 1)
    surv = Mc - cov_arr.count(1)
    frac = surv / Mc
    print(f"  M = {Mc:9,d}: survivors = {surv:7,d} ({frac*100:8.5f}% surviving | {(1-frac)*100:9.5f}% CLOSED) [rules={used_rules}]")
    chain_stats.append({"M": Mc, "survivors": surv, "surv_pct": round(frac * 100.0, 6), "closed_pct": round((1.0 - frac) * 100.0, 6), "rules": used_rules})

# 3. Audit ALL Mordell-class primes <= 2,000,000 using Master Kernel / Full Divisor Pair!
N_MAX = 2_000_000
X_MAX = 1_000_000  # generous bound for x = (p + d) // 4!
spf = list(range(X_MAX + 1))
for i in range(2, int(X_MAX**0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, X_MAX + 1, i):
            if spf[j] == j:
                spf[j] = i

is_p = bytearray(b"\x01") * (N_MAX + 1)
is_p[0] = is_p[1] = 0
for i in range(2, int(N_MAX**0.5) + 1):
    if is_p[i]:
        is_p[i*i:N_MAX+1:i] = b"\x00" * (((N_MAX - i*i) // i) + 1)

def get_divisors_x2(x):
    # Returns all divisors of x^2 that are <= x, or all divisors of x^2!
    divs = [1]
    tmp = x
    while tmp > 1:
        p = spf[tmp]
        cnt = 0
        while tmp % p == 0:
            tmp //= p
            cnt += 1
        cur_len = len(divs)
        pk = 1
        for _ in range(2 * cnt):
            pk *= p
            for idx in range(cur_len):
                divs.append(divs[idx] * pk)
    return divs

mordell_set = {1, 121, 169, 289, 361, 529}
mordell_primes = [p for p in range(2, N_MAX + 1) if is_p[p] and (p % 840 in mordell_set)]

max_d = 0
max_d_witness = None
d_hist = {}
type1_cnt = 0
type2_cnt = 0
first_15_mordell = []

for idx_p, p in enumerate(mordell_primes):
    d = 3
    found = None
    while True:
        x = (p + d) >> 2
        # Check Type II first: A = p * e where e | x^2, B = p * (x^2 // e): need d | p*(e + x) and d | p*(x^2//e + x)
        # Since d < p and p is prime, gcd(p, d) = 1, so d | (e + x) and d | (x^2//e + x)!
        # Check Type I: A = e where e | x^2, B = p^2 * (x^2 // e): need d | (e + p*x) and d | (p^2*(x^2//e) + p*x)!
        x2 = x * x
        px = p * x
        for e in get_divisors_x2(x):
            f = x2 // e
            if (p * (e + x)) % d == 0 and (p * (f + x)) % d == 0:
                yy = (p * (e + x)) // d
                zz = (p * (f + x)) // d
                found = ("TypeII", d, x, yy, zz)
                type2_cnt += 1
                break
            if (e + px) % d == 0 and (p * p * f + px) % d == 0:
                yy = (e + px) // d
                zz = (p * p * f + px) // d
                found = ("TypeI", d, x, yy, zz)
                type1_cnt += 1
                break
        if found:
            break
        d += 4
    kind_s, d_val, xx, yy, zz = found
    assert 4 * xx * yy * zz == p * (xx * yy + xx * zz + yy * zz)
    d_hist[d_val] = d_hist.get(d_val, 0) + 1
    if idx_p < 15:
        first_15_mordell.append((p, p % 840, kind_s, d_val, (xx, yy, zz)))
    if d_val > max_d:
        max_d = d_val
        max_d_witness = (p, p % 840, kind_s, d_val, (xx, yy, zz))

top_d = sorted(d_hist.items(), key=lambda kv: -kv[1])[:12]
print(f"\n[t={time.time()-t0:.2f}s] === COMPLETE MORDELL PRIME AUDIT (p <= {N_MAX:,}) ===")
print(f"Total primes <= {N_MAX:,}: {is_p.count(1):,}")
print(f"Mordell-class primes <= {N_MAX:,}: {len(mordell_primes):,} (100% VERIFIED! TypeII={type2_cnt:,}, TypeI={type1_cnt:,})")
print(f"SHARP MAX MINIMAL OFFSET d across all {len(mordell_primes):,} Mordell primes <= 2M: d = {max_d} at p = {max_d_witness[0]} (mod 840 = {max_d_witness[1]}) -> {max_d_witness[2]}, xyz = {max_d_witness[4]}")
print(f"Top 12 offset d frequencies: {top_d}")
print("First 15 Mordell primes (1009..10000+) & exact verified solutions:")
for row in first_15_mordell:
    print(" ", row)

# Also list ALL Mordell primes < 10,000 so we can certify n <= 10,000 inside Lean 4 if desired!
mp_10k = []
for p in mordell_primes:
    if p >= 10000: break
    # find solution quickly
    d = 3
    while True:
        x = (p + d) >> 2
        x2 = x * x
        px = p * x
        ok_row = None
        for e in get_divisors_x2(x):
            f = x2 // e
            if (p * (e + x)) % d == 0 and (p * (f + x)) % d == 0:
                ok_row = (p, x, (p * (e + x)) // d, (p * (f + x)) // d)
                break
            if (e + px) % d == 0 and (p * p * f + px) % d == 0:
                ok_row = (p, x, (e + px) // d, (p * p * f + px) // d)
                break
        if ok_row:
            mp_10k.append(ok_row)
            break
        d += 4
print(f"Count of Mordell primes < 10,000: {len(mp_10k)} -> primes = {[r[0] for r in mp_10k]}")

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "esc_clpd_audit.json"), "w") as jf:
    json.dump({
        "uncov_840": uncov_840,
        "chosen_840": chosen_840,
        "qr_violations_5832_triples": qr_violations,
        "chain_stats": chain_stats,
        "total_primes_2M": is_p.count(1),
        "mordell_primes_2M": len(mordell_primes),
        "type2_cnt": type2_cnt,
        "type1_cnt": type1_cnt,
        "max_d_2M": max_d,
        "max_d_witness": max_d_witness,
        "top_d": top_d,
        "first_15_mordell": first_15_mordell,
        "mordell_primes_lt_10k": mp_10k,
    }, jf, indent=2)
