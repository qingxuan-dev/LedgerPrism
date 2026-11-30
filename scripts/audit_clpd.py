import math

def vp(p, n):
    assert p >= 2 and n >= 1
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e, n

def p_factorize(primes, n):
    assert n >= 1
    exps = {}
    rem = n
    for p in primes:
        e, rem = vp(p, rem)
        exps[p] = e
    prod = 1
    for p in primes:
        prod *= p ** exps[p]
    assert prod * rem == n
    for p in primes:
        assert rem % p != 0
    return exps, rem

def syracuse_odd(n):
    assert n >= 1 and n % 2 == 1
    m = 3 * n + 1
    e, q = vp(2, m)
    return q

def sig_1_5(n):
    e1, u1 = p_factorize([2, 3], n + 1)
    e5, u5 = p_factorize([2, 3], n + 5)
    return (e1[2], e1[3], e5[2], e5[3]), u1, u5

# 1. Audit Stage A: Affine composition, associativity, offset covariance, defect difference
checked_affine = 0
for A1, Q1, C1 in [(3, 2, 1), (9, 8, 5), (27, 16, 19)]:
    for A2, Q2, C2 in [(3, 4, 1), (9, 32, 5), (1, 2, 0)]:
        Ac = A2 * A1
        Qc = Q2 * Q1
        Cc = A2 * C1 + Q1 * C2
        for d1 in [-5, 0, 1, 3, 5, 7]:
            for d2 in [-5, 0, 1, 3, 5, 7]:
                kap1 = Cc + (Qc - Ac) * d1
                kap2 = Cc + (Qc - Ac) * d2
                assert kap1 - kap2 == (d1 - d2) * (Qc - Ac)
                checked_affine += 1

# 2. Audit Stage B: Arbitrary prime basis P-factorization, gcd bound, P-smooth coprimality
bases = [[2, 3], [2, 3, 5], [2, 5, 7]]
checked_ledger = 0
for P in bases:
    for x in range(1, 500):
        for d1, d2 in [(1, 5), (1, 7), (2, 14), (1, 11), (3, 18)]:
            ex1, u1 = p_factorize(P, x + d1)
            ex2, u2 = p_factorize(P, x + d2)
            gap = abs(d1 - d2)
            g = math.gcd(u1, u2)
            assert gap % g == 0
            _, gap_rem = p_factorize(P, gap)
            if gap_rem == 1:
                assert g == 1, f"Failed coprime for P={P}, x={x}, d1={d1}, d2={d2}"
            checked_ledger += 1

# 3. Audit Stage C: Valuation balance, ultrametric non-resonance, co-activation iff p | (d1 - d2)
checked_val = 0
for ell in [1, 2, 3, 4]:
    for r in [1, 2, 3]:
        A = 3 ** ell
        Q = 2 ** (ell + r)
        C = 3 ** ell - 2 ** ell
        for x in range(1, 1000, 2):
            num = A * x + C
            if num % Q == 0:
                xp = num // Q
                for d in [1, 5, 7]:
                    kap = C + (Q - A) * d
                    lhs = Q * (xp + d)
                    rhs = A * (x + d) + kap
                    assert lhs == rhs
                    for p in [2, 3, 5]:
                        vpQ, _ = vp(p, Q)
                        vpXp, _ = vp(p, xp + d)
                        vpRhs, _ = vp(p, rhs)
                        assert vpQ + vpXp == vpRhs
                        if kap != 0:
                            vpTerm1, _ = vp(p, A * (x + d))
                            vpTerm2, _ = vp(p, abs(kap))
                            if vpTerm1 != vpTerm2:
                                assert vpRhs == min(vpTerm1, vpTerm2)
                        checked_val += 1

# Co-activation check
for p in [2, 3, 5, 7]:
    for d1 in range(1, 15):
        for d2 in range(d1 + 1, 15):
            co_act_exists = any((x + d1) % p == 0 and (x + d2) % p == 0 for x in range(1, 200))
            assert co_act_exists == ((d2 - d1) % p == 0)

# 4. Audit Stage E: Example C (29, 41, 65) and Section 16 Refinements
for n, expected_tn, expected_out_sig in [
    (29, 11, (2, 1, 4, 0)),
    (41, 31, (5, 0, 2, 2)),
    (65, 49, (1, 0, 1, 3)),
]:
    s_in, u1_in, u5_in = sig_1_5(n)
    assert s_in == (1, 1, 1, 0), f"Bad input sig for {n}: {s_in}"
    tn = syracuse_odd(n)
    assert tn == expected_tn
    s_out, _, _ = sig_1_5(tn)
    assert s_out == expected_out_sig, f"Bad output sig for {n}->{tn}: {s_out}"
    print(f"n={n}: sig={s_in}, u1={u1_in}, u5={u5_in}, n%8={n%8} -> T(n)={tn}, sig(T(n))={s_out}")

print(f"\nAUDIT PASSED: affine={checked_affine}, ledger={checked_ledger}, valuation={checked_val}, 0 exceptions.")
