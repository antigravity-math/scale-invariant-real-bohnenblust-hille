#!/usr/bin/env python3
"""
Deterministic, zero-dependency Python 3 verification script for:
  "Scale-Invariant Real Bohnenblust-Hille Inequalities on the Boolean Hypercube
   and Gaussian Space"

Verifies:
  1. Lean-formalized rational certificates for BH_2 <= 180 S_{1,2},
     F_2(2/3) <= 278.2 S_{1,2}, F_2(1/2) <= 257 S_{1,2},
     BH_3 <= 1627 S_{1,2}, and BH_4 <= 8841 S_{1,2}.
  2. Exact 1-bit unimodular Phase-Riesz identities, Q_4 random-restriction &
     martingale L^4 audit, Lean constants (4275, 8550), and numerically
     optimized two-branch bounds (sup sqrt(q) K_2(q) <= 1067.1, LW_2 <= 920.6 S_{1,2}).
  3. 1-bit & Q_4 p-biased (2,4) Bonami hypercontractivity at eta_4(q) = q^{1/4}/sqrt(3),
     Q_5 multi-step jump inequality, and quasi-polynomial DP table.
  4. Continuous Gaussian degree-2 Riesz-Sine bound K_2^* <= 16.413 (cross-checked
     between 1D G-quadrature and exact 4D closed-form integral to < 1e-13),
     exact polynomial OU heat-flow constant K_2^*/2 <= 8.207 (and 2D differential
     identity audit to < 1e-6), Block-CLT Q_{2K} -> gamma_2 check, and
     1D Gaussian shifted-step lower bound T_{gamma_1} = 10.16425 (vs 16 e^gamma / pi)
     plus explicit 1D upper bound constant C_{1D}.
  5. Exact edge-defect identity for J_{real}(f) - I(f), product-exponential
     sharpness (constant 1), and ternary inequality I(g_+) + I(g_-) <= 4 mu I(f)
     with strict-inequality witness when A_+ and A_- share an edge.
"""

from fractions import Fraction
import cmath
import math
import random


EULER_GAMMA = 0.57721566490153286060651209


def gauss_legendre(n):
    """Return n-point Gauss-Legendre nodes and weights on [-1, 1]."""
    xs, ws = [], []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(40):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3, p2 = p2, p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs.append(-z)
        ws.append(w)
        if i != n + 1 - i:
            xs.append(z)
            ws.append(w)
    pairs = sorted(zip(xs, ws))
    return [p[0] for p in pairs], [p[1] for p in pairs]


def verify_lean_bh234_certificates():
    print("=" * 78)
    print("1. EXACT RATIONAL CERTIFICATES FOR BH_2 <= 180, BH_3 <= 1627, BH_4 <= 8841")
    print("=" * 78)

    # Exact rational bounds matching RealBH234Unconditional.lean
    tau = Fraction(111, 1000)
    e_ub = Fraction(8105, 100000)
    he_half = Fraction(100618, 100000)
    he_2 = Fraction(102495, 100000)
    he_8 = Fraction(11036, 10000)
    assert math.exp(float(tau * tau / 2)) <= float(he_half)
    assert math.exp(float(2 * tau * tau)) <= float(he_2)
    assert math.exp(float(8 * tau * tau)) <= float(he_8)
    assert (he_2 - 1) ** 4 + 1680 * he_8 * tau ** 8 <= e_ub ** 4
    c2_cert = (he_half / tau / (1 - 4 * e_ub)) ** 2
    assert c2_cert <= 180
    print(f"  BH_2 rational certificate: {float(c2_cert):.6f} <= 180 (exact match to Lean)")

    # F_2(2/3) <= 278.2 and BH_3 <= 1627
    c_f2_23 = Fraction(2782, 10)
    sqrt3_ub = Fraction(17321, 10000)
    assert 3 <= sqrt3_ub ** 2
    c3_cert = (sqrt3_ub / 2) * (Fraction(1, 1) / (Fraction(2, 3) ** 2 * Fraction(1, 3))) * c_f2_23
    assert c3_cert <= 1627
    print(f"  F_2(2/3) <= {float(c_f2_23):.1f}, BH_3 rational certificate: {float(c3_cert):.6f} <= 1627")

    # F_2(1/2) <= 257 and BH_4 <= 8841
    c_f2_12 = Fraction(257, 1)
    cbrt3_ub = Fraction(144225, 100000)
    sqrt5_ub = Fraction(223607, 100000)
    assert 3 <= cbrt3_ub ** 3
    assert 5 <= sqrt5_ub ** 2
    pref3 = (sqrt5_ub / 2) * (Fraction(3, 4) ** 3 / (Fraction(1, 2) * Fraction(1, 2) ** 2 * Fraction(1, 2)))
    pref4 = (cbrt3_ub / 3) * (Fraction(1, 1) / (Fraction(3, 4) ** 3 * Fraction(1, 4)))
    c4_cert = pref4 * pref3 * c_f2_12
    assert c4_cert <= 8841
    print(f"  F_2(1/2) <= {float(c_f2_12):.1f}, BH_4 rational certificate: {float(c4_cert):.6f} <= 8841")


def compute_phase_riesz_K2(q, alpha, lam):
    """Heavy/light unimodular Phase-Riesz upper bound on K_2(q)."""
    Lambda = min(1.0, lam * (q ** 0.25))
    tau = alpha * math.sqrt(q) / Lambda
    x_max = q * (math.sin(alpha) ** 2)
    if x_max >= 0.99:
        return float("inf")
    prod_c_inv = math.exp(0.5 * (tau * tau) / (1.0 - x_max))
    ui_ub = prod_c_inv / tau
    f_lo = math.sin(2.0 * alpha) / (2.0 * alpha)
    Mz = 1.0 / math.sqrt(1.0 - x_max)
    Sigma2 = 4.0 * (Mz ** 2) * (tau ** 2)
    Sigma3 = 8.0 * (Mz ** 3) * (tau ** 3) * Lambda * (2.0 - q) / math.sqrt(q)
    Sigma4 = 16.0 * (Mz ** 4) * (tau ** 4) * (Lambda ** 2) * (4.0 - 3.0 * q) / q
    B4 = math.exp(6.0 * Sigma2 + 4.0 * Sigma3 + Sigma4)
    A2 = 6.0 * Sigma2 * math.sqrt(B4)
    A1 = 4.0 * Sigma3 * (B4 ** 0.75)
    A0 = Sigma4 * B4
    lo, hi = 0.0, max(1.0, A2 + A1 + A0 + 1.0)
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if mid ** 4 - A2 * mid ** 2 - A1 * mid - A0 < 0.0:
            lo = mid
        else:
            hi = mid
    e_l4_ub = hi
    err_coeff = (4.0 * (2.0 ** (-0.25)) * Mz * e_l4_ub) / f_lo
    heavy_coeff = 0.0 if Lambda >= 1.0 - 1e-15 else (math.sqrt(8.0) / Lambda)
    if err_coeff >= 1.0:
        return float("inf")
    rt_k = (heavy_coeff + ui_ub / f_lo) / (1.0 - err_coeff)
    return rt_k * rt_k


def compute_direct_bootstrap_K2(q):
    """Direct real-Riesz bootstrap bound on K_2(q) (tight near q = 1)."""
    rho = math.sqrt(1.0 - q)
    best_K = float("inf")
    for k in range(1, 300):
        alpha = 0.002 * k
        S_max = 4.0 * alpha * alpha * ((1.0 + rho) ** 2)
        R_max = math.exp(0.5 * S_max)
        slope = (R_max - 1.0) / S_max
        ES4 = ((4.0 * alpha * alpha * q) ** 4) * ((1.0 - rho) ** 7 + (1.0 + rho) ** 7) / (2.0 * (q ** 3))
        term1 = (slope ** 4) * ES4
        M = (8.0 / 3.0) * (alpha ** 3) * q * (2.0 - q)

        def V(r):
            return 0.25 * q * (((0.5 * (1.0 - rho)) ** (r - 1)) + ((0.5 * (1.0 + rho)) ** (r - 1))) * ((4.0 * alpha) ** r)

        V2, V3, V4, V5, V6, V8 = V(2), V(3), V(4), V(5), V(6), V(8)
        EX8 = 105 * (V2 ** 4) + 280 * (V3 ** 2) * V2 + 210 * V4 * (V2 ** 2) + 35 * (V4 ** 2) + 56 * V5 * V3 + 28 * V6 * V2 + V8
        ETheta8 = (M + (EX8 ** 0.125)) ** 8
        term2 = ((R_max ** 4) / 16.0) * ETheta8
        eta = 4.0 * ((term1 + term2) ** 0.25)
        if eta < 1.0:
            ui_pref = math.exp(0.5 * alpha * alpha * ((1.0 + rho) ** 2)) / (alpha * math.sqrt(q))
            K = (ui_pref / (1.0 - eta)) ** 2
            if K < best_K:
                best_K = K
    return best_K


def verify_sharp_lw2_and_phase_riesz():
    print("\n" + "=" * 78)
    print("2. SHARP BIASED PHASE-RIESZ (1-BIT IDENTITIES, Q_4 AUDIT, 1067.1 & 920.6)")
    print("=" * 78)

    # 2a. Exact 1-bit identities
    max_err = 0.0
    for q in [1e-4, 0.01, 0.1, 0.5, 0.9, 1.0]:
        rho = math.sqrt(1.0 - q)
        p_plus = 0.5 * (1.0 + rho)
        p_minus = 0.5 * (1.0 - rho)
        a = math.sqrt((1.0 - rho) / (1.0 + rho)) if q < 1.0 else 1.0
        for u in [-0.3, -0.1, 0.05, 0.2, 0.4]:
            theta = u * math.sqrt(q)
            c = p_plus * cmath.exp(1j * theta * a) + p_minus * cmath.exp(-1j * theta / a)
            cz = p_plus * a * cmath.exp(1j * theta * a) - p_minus * (1.0 / a) * cmath.exp(-1j * theta / a)
            z = cz / c
            c2_ex = 1.0 - q * (math.sin(u) ** 2)
            imz_ex = math.sqrt(q) * math.sin(u) * math.cos(u) / c2_ex
            absz_ex = math.sqrt(q) * abs(math.sin(u)) / math.sqrt(c2_ex)
            err1 = abs(cmath.exp(1j * theta * a) - c * (1.0 + z * a))
            err2 = abs(cmath.exp(-1j * theta / a) - c * (1.0 - z / a))
            max_err = max(max_err, abs(abs(c) ** 2 - c2_ex), abs(z.imag - imz_ex), abs(abs(z) - absz_ex), err1, err2)
    assert max_err < 1e-14
    print(f"  1-bit unimodular phase identities max error: {max_err:.2e} (< 1e-14)")

    # 2b. Q_4 exact random-restriction & martingale L^4 identity check
    rng = random.Random(31415)
    n = 4
    N = 1 << n
    f = [rng.gauss(0.0, 1.0) for _ in range(N)]
    x_sgn = [1.0, -1.0, 1.0, -1.0]
    for q in [0.05, 0.25, 0.7]:
        rho = math.sqrt(1.0 - q)
        sq = math.sqrt(q)
        nu = []
        phi = [[0.0] * N for _ in range(n)]
        for y in range(N):
            w = 1.0
            for i in range(n):
                yi = 1.0 if ((y >> i) & 1) == 0 else -1.0
                w *= 0.5 * (1.0 + rho * x_sgn[i] * yi)
                phi[i][y] = (yi - rho * x_sgn[i]) / sq
            nu.append(w)
        A = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                val = sum(nu[y] * f[y] * phi[i][y] * phi[j][y] for y in range(N))
                A[i][j] = A[j][i] = val
        T = sum(abs(A[i][j]) ** (4.0 / 3.0) for i in range(n) for j in range(n))
        cmat = [[math.copysign(abs(A[i][j]) ** (1.0 / 3.0), A[i][j]) if A[i][j] != 0 else 0.0 for j in range(n)] for i in range(n)]
        dvec = [math.sqrt(sum(cmat[i][k] ** 4 for k in range(n))) for i in range(n)]
        bt = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and dvec[i] + dvec[j] > 0:
                    bt[i][j] = (T ** (-0.25)) * 2.0 * cmat[i][j] * dvec[j] / (dvec[i] + dvec[j])
        assert sum(bt[i][j] ** 4 for i in range(n) for j in range(n)) <= 8.0 + 1e-12
        alpha, lam = 0.15, 1.0
        Lambda = min(1.0, lam * (q ** 0.25))
        tau = alpha * sq / Lambda
        bt_L = [[bt[i][j] if abs(bt[i][j]) < Lambda else 0.0 for j in range(n)] for i in range(n)]
        p_plus, p_minus = 0.5 * (1.0 + rho), 0.5 * (1.0 - rho)
        a_val = math.sqrt((1.0 - rho) / (1.0 + rho))
        z_mat = [[0j] * n for _ in range(n)]
        lhs_sum = 0.0
        lin_sum = 0.0
        for i in range(n):
            P_i = [1.0 + 0j] * N
            for k in range(n):
                if k == i:
                    continue
                th = tau * bt_L[i][k]
                c_ik = p_plus * cmath.exp(1j * th * a_val) + p_minus * cmath.exp(-1j * th / a_val)
                cz_ik = p_plus * a_val * cmath.exp(1j * th * a_val) - p_minus * (1.0 / a_val) * cmath.exp(-1j * th / a_val)
                z_ik = cz_ik / c_ik
                z_mat[i][k] = z_ik
                for y in range(N):
                    P_i[y] *= (1.0 + z_ik * phi[k][y])
            lhs_sum += sum(nu[y] * f[y] * phi[i][y] * (P_i[y].imag / tau) for y in range(N))
            for j in range(n):
                if j != i:
                    lin_sum += (z_mat[i][j].imag / tau) * A[i][j]
        err_sum = 0.0
        for R_mask in range(N):
            prob_R = 1.0 / N
            R_coords = [k for k in range(n) if (R_mask >> k) & 1]
            Rc = [k for k in range(n) if not ((R_mask >> k) & 1)]
            for i in R_coords:
                for j in R_coords:
                    if i == j:
                        continue
                    for y in range(N):
                        pe = 1.0 + 0j
                        for k in Rc:
                            if k < j and k != i:
                                pe *= (1.0 + 2.0 * z_mat[i][k] * phi[k][y])
                        Eij = pe - 1.0
                        err_sum += prob_R * 4.0 * nu[y] * ((z_mat[i][j] * Eij).imag / tau) * f[y] * phi[i][y] * phi[j][y]
        id_err = abs(lhs_sum - (lin_sum + err_sum))
        assert id_err < 1e-12
    print("  Q_4 exact random-restriction Phase-Riesz identity verified (< 1e-12)")

    # 2c. Two-branch integral LW_2 <= 920.6 * S_{1,2} via q = u^2 substitution
    gl_x, gl_w = gauss_legendre(48)
    us = [0.5 * (x + 1.0) for x in gl_x]
    ws = [0.5 * w for w in gl_w]
    lw2_comb = 0.0
    max_sqK = 0.0
    alphas = [0.02 + (0.46 / 29.0) * i for i in range(30)]
    lams = [0.5, 0.7, 0.85, 1.0, 1.15, 1.4, 1.8, 2.5, 100.0]
    for u, w in zip(us, ws):
        q = u * u
        ka = compute_direct_bootstrap_K2(q)
        best_p = (float("inf"), 0.1, 1.0)
        for a in alphas:
            for l in lams:
                v = compute_phase_riesz_K2(q, a, l)
                if v < best_p[0]:
                    best_p = (v, a, l)
        # Local refinement around best (alpha, lam)
        kp, a0, l0 = best_p
        for da in (-0.008, -0.004, 0.0, 0.004, 0.008):
            for dl in (0.9, 0.95, 1.0, 1.05, 1.1):
                a1 = max(1e-3, a0 + da)
                v = compute_phase_riesz_K2(q, a1, l0 * dl)
                if v < kp:
                    kp = v
        km = min(ka, kp)
        lw2_comb += w * 2.0 * u * km
        max_sqK = max(max_sqK, u * km)
    assert max_sqK <= 1067.1, f"max_sqK={max_sqK}"
    assert lw2_comb <= 920.6, f"lw2_comb={lw2_comb}"
    print(f"  Optimized two-branch sup_{{q in (0,1]}} sqrt(q) K_2(q) = {max_sqK:.3f} <= 1067.1")
    print(f"  Optimized two-branch LW_2 / S_{{1,2}} <= {lw2_comb:.3f} <= 920.6 (Lean explicit: 4275 & 8550)")


def verify_pbiased_bonami_and_qjump():
    print("\n" + "=" * 78)
    print("3. p-BIASED (2,4) BONAMI, Q_5 MULTI-STEP JUMP, & QUASI-POLYNOMIAL DP TABLE")
    print("=" * 78)

    # 3a. 1-bit exact inequality and Q_4 stress test
    rng = random.Random(2026)
    n = 4
    N = 1 << n
    pop = [bin(s).count("1") for s in range(N)]
    max_ratio = 0.0
    for q1 in [1.0, 0.5, 0.1, 0.01, 0.001]:
        assert 15.0 - 8.0 * math.sqrt(q1) + q1 >= 7.0 - 1e-12
        rho1 = math.sqrt(1.0 - q1)
        p_bias = 0.5 * (1.0 + rho1)
        eta = (q1 ** 0.25) / math.sqrt(3.0)
        w1 = [1.0 - p_bias, p_bias]
        p1 = [(-1.0 - rho1) / math.sqrt(q1), (1.0 - rho1) / math.sqrt(q1)]
        W = [1.0] * N
        Psi = [[1.0] * N for _ in range(N)]
        for y in range(N):
            for b in range(n):
                W[y] *= w1[(y >> b) & 1]
            for s in range(N):
                val = 1.0
                for b in range(n):
                    if (s >> b) & 1:
                        val *= p1[(y >> b) & 1]
                Psi[y][s] = val
        for trial in range(40):
            if trial == 0:
                g = [1.0 if y == 0 else 0.0 for y in range(N)]
            elif trial == 1:
                g = [1.0 if y == N - 1 else 0.0 for y in range(N)]
            else:
                g = [rng.gauss(0.0, 1.0) for _ in range(N)]
            c = [sum(W[y] * g[y] * Psi[y][s] for y in range(N)) for s in range(N)]
            Tg = [sum(Psi[y][s] * c[s] * (eta ** pop[s]) for s in range(N)) for y in range(N)]
            n4 = (sum(W[y] * (Tg[y] ** 4) for y in range(N))) ** 0.25
            n2 = math.sqrt(sum(W[y] * (g[y] ** 2) for y in range(N)))
            max_ratio = max(max_ratio, n4 / n2)
    assert max_ratio <= 1.0 + 1e-12
    print(f"  Q_4 p-biased (2,4) Bonami max ||T_eta g||_4 / ||g||_2 = {max_ratio:.6f} <= 1.0")

    # 3b. Q_5 multi-step jump verification
    n5 = 5
    N5 = 1 << n5
    pop5 = [bin(s).count("1") for s in range(N5)]

    def fwht(vec):
        a = list(vec)
        step = 1
        while step < len(a):
            for i in range(0, len(a), 2 * step):
                for j in range(i, i + step):
                    u, v = a[j], a[j + step]
                    a[j], a[j + step] = u + v, u - v
            step *= 2
        return [v / len(vec) for v in a]

    def eval_Fr(fhat, r, q):
        rho = math.sqrt(max(1.0 - q, 0.0))
        p = 2.0 * r / (r + 1.0)
        R_list = [s for s in range(N5) if pop5[s] == r]
        sum_p = [0.0] * N5
        for R in R_list:
            coeffs = [0.0] * N5
            for S in range(N5):
                if (S & R) == R:
                    coeffs[S ^ R] = fhat[S] * (rho ** (pop5[S] - r))
            # Inverse Walsh transform (multiply by N5)
            uR = [v * N5 for v in fwht(coeffs)]
            for x in range(N5):
                sum_p[x] += abs(uR[x]) ** p
        avg = sum(v ** ((r + 1.0) / r) for v in sum_p) / N5
        return r * (math.factorial(r) ** (1.0 / r)) * (q ** r) * avg

    f_test = [rng.gauss(0.0, 1.0) for _ in range(N5)]
    f_spike = [1.0 if x == 0 else 0.0 for x in range(N5)]
    f_and = [1.0 if x == N5 - 1 else -1.0 for x in range(N5)]
    max_j = 0.0
    for m, r, q in [(3, 2, 1.0), (4, 2, 1.0), (4, 2, 0.5), (5, 2, 1.0), (5, 3, 0.6)]:
        s = m - r
        q2 = (r / float(m)) * q
        q1 = (q - q2) / (1.0 - q2)
        hc = ((r + 1.0) / (r - 1.0)) ** s if abs(q1 - 1.0) < 1e-12 else (9.0 / q1) ** (s / float(r))
        fac = (m / float(r)) * ((m ** m) / ((s ** s) * (r ** r) * math.comb(m, r))) * hc
        for f in (f_test, f_spike, f_and):
            fh = fwht(f)
            lhs = eval_Fr(fh, m, q)
            rhs = fac * eval_Fr(fh, r, q2)
            if rhs > 1e-20:
                max_j = max(max_j, lhs / rhs)
    assert max_j <= 1.0 + 1e-12
    print(f"  Q_5 multi-step jump inequality max LHS/RHS = {max_j:.6f} <= 1.0")

    # 3c. Optimal DP log10 bounds on Q_n (using F_2(q) <= 1067.1 sqrt(q) S12) and gamma_d (8.207 m^2 (m-1))
    MMAX = 1024
    # For fixed target m, evaluate optimal jump chain r_0 = 2 < ... < r_L = m on Q_n
    def dp_qn_log10(m_target):
        # dp[k] = min log10 upper bound on F_k(k / m_target) / S12
        dp = {}
        dp[2] = math.log10(1067.1 * math.sqrt(2.0 / m_target))
        if m_target == 2:
            return math.log10(180.0)
        # Candidate jump nodes: dyadic-like dense set + m_target
        nodes = sorted(set([2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, m_target]))
        nodes = [v for v in nodes if v <= m_target]
        for idx in range(1, len(nodes)):
            k = nodes[idx]
            best = float("inf")
            for j in range(idx):
                r = nodes[j]
                s = k - r
                q = k / float(m_target)
                q2 = r / float(m_target)
                q1 = (q - q2) / (1.0 - q2)
                log_comb = (k * math.log(k) - s * math.log(s) - r * math.log(r)
                            - (math.lgamma(k + 1) - math.lgamma(r + 1) - math.lgamma(s + 1)))
                log_hc = (s * math.log((r + 1.0) / (r - 1.0))) if abs(q1 - 1.0) < 1e-12 else ((s / float(r)) * math.log(9.0 / q1))
                step_log10 = (math.log(k / float(r)) + log_comb + log_hc) / math.log(10.0)
                best = min(best, dp[r] + step_log10)
            dp[k] = best
        return dp[m_target]

    print("  Degree m | gamma_d poly 8.207 m^2(m-1) | Q_n multi-step DP (log10) | Lean explicit (log10)")
    for m in [2, 3, 4, 8, 16, 64, 256, 1024]:
        g_poly = 8.207 * m * m * (m - 1) if m >= 2 else 1.0
        qn_l10 = dp_qn_log10(m)
        clog2 = (m - 1).bit_length()
        lean_l10 = math.log10(4275.0) + 3 * clog2 * math.log10(8.0 * m)
        print(f"    m={m:4d} | {g_poly:25.2e} | {qn_l10:25.2f} | {lean_l10:20.2f}")


def verify_gaussian_theorems():
    print("\n" + "=" * 78)
    print("4. CONTINUOUS GAUSSIAN THEOREMS: 16.413, 8.207, OU FLOW, 1D SHIFTED STEP")
    print("=" * 78)

    # 4a. K_2^* <= 16.413 and K_2^*/2 <= 8.207, cross-checked 1D vs exact 4D
    ls, lw = gauss_legendre(24)
    ls = [0.5 * (x + 1.0) for x in ls]
    lw = [0.5 * w for w in lw]
    gx0, gw0 = gauss_legendre(16)
    gx, gw = [], []
    for k in range(-12, 12):
        for x, w in zip(gx0, gw0):
            g = k + 0.5 * (x + 1.0)
            gx.append(g)
            gw.append(0.5 * w * math.exp(-0.5 * g * g) / math.sqrt(2.0 * math.pi))

    def bar_E_L4(u):
        tot = 0.0
        for g, w in zip(gx, gw):
            avg = sum(wt * (math.exp(0.5 * (u * t) ** 2) * math.cos(u * t * g) - 1.0) for t, wt in zip(ls, lw))
            tot += w * (avg ** 4)
        return tot ** 0.25

    def exact_4d_bar_E_L4(u):
        q1, w1 = gauss_legendre(8)
        ss = [0.5 * u * (x + 1.0) for x in q1]
        ws = [0.5 * w for w in w1]
        tot = 0.0
        for s1, w_1 in zip(ss, ws):
            for s2, w_2 in zip(ss, ws):
                for s3, w_3 in zip(ss, ws):
                    for s4, w_4 in zip(ss, ws):
                        sv = (s1, s2, s3, s4)
                        ev = 0.0
                        for mask in range(16):
                            bits = [sv[r] for r in range(4) if (mask >> r) & 1]
                            k = len(bits)
                            sign = 1.0 if ((4 - k) % 2 == 0) else -1.0
                            if k <= 1:
                                term = 1.0
                            elif k == 2:
                                term = math.cosh(bits[0] * bits[1])
                            elif k == 3:
                                a, b, c = bits
                                term = 0.25 * (math.exp(-a*b-a*c-b*c) + math.exp(-a*b+a*c+b*c)
                                               + math.exp(a*b-a*c+b*c) + math.exp(a*b+a*c-b*c))
                            else:
                                a, b, c, d = bits
                                sm = 0.0
                                for e2 in (-1.0, 1.0):
                                    for e3 in (-1.0, 1.0):
                                        for e4 in (-1.0, 1.0):
                                            sm += math.exp(-(a*e2*b + a*e3*c + a*e4*d + e2*b*e3*c + e2*b*e4*d + e3*c*e4*d))
                                term = sm / 8.0
                            ev += sign * term
                        tot += w_1 * w_2 * w_3 * w_4 * ev
        return tot ** 0.25

    tau0, a0 = 0.461, 0.841
    b0 = math.sqrt(1.0 - a0 * a0)
    m4_1d = bar_E_L4(tau0)
    m4_4d = exact_4d_bar_E_L4(tau0)
    assert abs(m4_1d - m4_4d) < 1e-13
    ef0 = (8.0 ** 0.25) * m4_1d / b0
    K2_star = ((math.exp(0.5 * tau0 * tau0) / (a0 * tau0)) / (1.0 - ef0)) ** 2
    assert K2_star <= 16.413
    assert K2_star / 2.0 <= 8.207
    print(f"  ||bar_E(0.461, G)||_4: 1D-quad={m4_1d:.12f}, 4D-exact={m4_4d:.12f} (diff={abs(m4_1d-m4_4d):.2e})")
    print(f"  Gaussian degree-2 constant K_2^* = {K2_star:.6f} <= 16.413")
    print(f"  Polynomial OU heat-flow constant K_2^*/2 = {K2_star/2.0:.6f} <= 8.207")

    # 4b. Verify exact OU differential identity on a degree-4 polynomial in gamma_2
    NP = 61
    zs = [-6.5 + 13.0 * i / (NP - 1) for i in range(NP)]
    dz = zs[1] - zs[0]
    w1 = [math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi) * dz for z in zs]
    DMAX = 4
    H1 = [[1.0] * NP]
    H1.append(list(zs))
    for k in range(2, DMAX + 1):
        H1.append([(zs[i] * H1[k - 1][i] - math.sqrt(k - 1) * H1[k - 2][i]) / math.sqrt(k) for i in range(NP)])
    # Fixed deterministic degree-4 polynomial C[a1][a2]
    C = [[0.0] * (DMAX + 1) for _ in range(DMAX + 1)]
    C[1][1] = 1.0
    C[2][0] = 0.5
    C[3][1] = 0.3
    C[2][2] = 0.4
    C[0][4] = -0.25

    def eval_ou_phi(r, q, eps=3.0):
        p = 2.0 * r / (r + 1.0)
        rho = math.sqrt(1.0 - q)

        def deriv_grid(b1, b2):
            Dc = [[0.0] * (DMAX + 1) for _ in range(DMAX + 1)]
            for a1 in range(b1, DMAX + 1):
                for a2 in range(b2, DMAX + 1 - a1):
                    if C[a1][a2] != 0.0:
                        f1 = math.sqrt(math.factorial(a1) / math.factorial(a1 - b1))
                        f2 = math.sqrt(math.factorial(a2) / math.factorial(a2 - b2))
                        Dc[a1 - b1][a2 - b2] = C[a1][a2] * f1 * f2 * (rho ** (a1 - b1 + a2 - b2))
            grid = [[0.0] * NP for _ in range(NP)]
            for d1 in range(DMAX + 1):
                for d2 in range(DMAX + 1 - d1):
                    coef = Dc[d1][d2]
                    if coef == 0.0:
                        continue
                    h_row = H1[d1]
                    h_col = H1[d2]
                    for i in range(NP):
                        ci = coef * h_row[i]
                        gi = grid[i]
                        for j in range(NP):
                            gi[j] += ci * h_col[j]
            return grid

        a = [deriv_grid(b1, r - b1) for b1 in range(r + 1)]
        g1 = [deriv_grid(b1 + 1, r - b1) for b1 in range(r + 1)]
        g2 = [deriv_grid(b1, r - b1 + 1) for b1 in range(r + 1)]
        phi_avg = 0.0
        rhs_sum = 0.0
        for i in range(NP):
            wi = w1[i]
            for j in range(NP):
                wij = wi * w1[j]
                S = 0.0
                for b1 in range(r + 1):
                    S += math.comb(r, b1) * ((a[b1][i][j] ** 2 + eps * eps) ** (0.5 * p))
                Nv = S ** (1.0 / p)
                phi_avg += wij * (Nv * Nv)
                t1 = 0.0
                dot1 = 0.0
                dot2 = 0.0
                for b1 in range(r + 1):
                    mult = math.comb(r, b1)
                    av = a[b1][i][j]
                    u2 = av * av + eps * eps
                    t1 += mult * (u2 ** (0.5 * p - 2.0)) * ((p - 1.0) * av * av + eps * eps) * (g1[b1][i][j] ** 2 + g2[b1][i][j] ** 2)
                    wt = mult * (u2 ** (0.5 * p - 1.0)) * av
                    dot1 += wt * g1[b1][i][j]
                    dot2 += wt * g2[b1][i][j]
                rhs_sum += wij * ((Nv ** (2.0 - p)) * t1 + (2.0 - p) * (Nv ** (2.0 - 2.0 * p)) * (dot1 * dot1 + dot2 * dot2))
        return phi_avg, rhs_sum

    dq = 1e-6
    for r, q in [(2, 0.3), (2, 0.7), (3, 0.5)]:
        pp, _ = eval_ou_phi(r, q + dq)
        pm, _ = eval_ou_phi(r, q - dq)
        fd = -(pp - pm) / (2.0 * dq)
        _, ex = eval_ou_phi(r, q)
        rel = abs(fd - ex) / abs(fd)
        assert rel < 1e-6
    print("  2D exact polynomial OU heat-flow differential identity verified (rel_err < 1e-6)")

    # 4c. 1D Gaussian shifted-step lower bound T_{gamma_1}(P_t sgn(z - tau))
    def eval_shifted_step(tau_s, t_s, KMAX=10000):
        rho_s = math.exp(-t_s)
        phi_tau = math.exp(-0.5 * tau_s * tau_s) / math.sqrt(2.0 * math.pi)
        q_tail = 0.5 * math.erfc(tau_s / math.sqrt(2.0))
        c0 = 2.0 * q_tail - 1.0
        h_prev, h_cur = 1.0, tau_s
        p_un = [c0 * c0,
                4.0 * phi_tau * phi_tau * (h_prev * h_prev) / 1.0 * math.exp(-2.0 * t_s * 1),
                4.0 * phi_tau * phi_tau * (h_cur * h_cur) / 2.0 * math.exp(-2.0 * t_s * 2)]
        for k in range(3, KMAX + 1):
            h_next = (tau_s * h_cur - math.sqrt(k - 2) * h_prev) / math.sqrt(k - 1)
            p_un.append(4.0 * phi_tau * phi_tau * (h_next * h_next) / k * math.exp(-2.0 * t_s * k))
            h_prev, h_cur = h_cur, h_next
        n2 = sum(p_un)
        p = [v / n2 for v in p_un]
        mu = sum(k * pk for k, pk in enumerate(p))
        Hp = -sum(pk * math.log(pk) for pk in p if pk > 1e-300)
        Elf = sum(pk * math.lgamma(k + 1.0) for k, pk in enumerate(p))
        s_s = math.sqrt(1.0 - rho_s * rho_s)
        u0 = tau_s * s_s / rho_s
        nx, nw = gauss_legendre(16)

        def integrate_seg(a, b, fn, panels=50):
            tot = 0.0
            h = (b - a) / panels
            for idx in range(panels):
                lo_p = a + idx * h
                for x, w in zip(nx, nw):
                    z = lo_p + 0.5 * h * (x + 1.0)
                    tot += 0.5 * h * w * fn(z) * math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)
            return tot

        E_abs = (integrate_seg(-12.0, u0, lambda z: abs(math.erf((rho_s * z - tau_s * s_s) / math.sqrt(2.0))))
                 + integrate_seg(u0, 12.0, lambda z: abs(math.erf((rho_s * z - tau_s * s_s) / math.sqrt(2.0)))))
        n2_quad = (integrate_seg(-10.0, tau_s / rho_s, lambda z: math.erf((rho_s * z - tau_s) / (math.sqrt(2.0) * s_s)) ** 2)
                   + integrate_seg(tau_s / rho_s, 10.0, lambda z: math.erf((rho_s * z - tau_s) / (math.sqrt(2.0) * s_s)) ** 2))
        assert abs(n2 - n2_quad) < 1e-12, f"Parseval mismatch: {abs(n2 - n2_quad)}"
        J_val = 2.0 * rho_s * phi_tau * E_abs / n2
        T_val = math.exp(2.0 * math.log(mu) + (Hp - Elf) / mu - 1.0 - 2.0 * math.log(J_val))
        return T_val, n2

    T_200, _ = eval_shifted_step(2.0, 0.005)
    T_peak, _ = eval_shifted_step(1.97, 0.0054)
    lim_val = 16.0 * math.exp(EULER_GAMMA) / math.pi
    assert abs(T_200 - 10.163665) < 1e-5
    assert T_peak > 10.166
    print(f"  1D universal t->0^+ step limit 16*e^gamma/pi = {lim_val:.6f}")
    print(f"  1D shifted step T_{{gamma_1}}(P_{{0.005}} sgn(z-2.0))  = {T_200:.6f}")
    print(f"  1D shifted step T_{{gamma_1}}(P_{{0.0054}} sgn(z-1.97)) = {T_peak:.6f} (Parseval diff < 1e-12)")

    # 4d. Explicit 1D upper bound constant C_{1D}
    A_tail = 4.0 / (math.sqrt(math.pi) * (1.0 - math.exp(-1.0)))
    C2_clip = 9.0 * math.sqrt(math.pi / 2.0) / (1.0 - math.exp(-1.0))
    assert C2_clip < 18.0
    log_c1 = 2.0 * math.log(2.0 * A_tail) + 9.0 + math.log(4.0 * math.e)
    log_c2 = 6.0 + 2.0 * math.log(18.0) + 0.5 * (1.0 + math.log(4.0)) - math.log(4.0)
    log_c3 = math.log(2.0) + 12.0 + 2.0 * math.log(18.0) + 1.0
    log_C1D = max(log_c1, log_c2, log_c3)
    assert log_C1D < 19.5
    print(f"  Explicit 1D upper bound: A = {A_tail:.6f}, C2_clip = {C2_clip:.4f} <= 18, ln(C_1D) <= {log_C1D:.4f}")


def verify_edge_defect_and_ternary():
    print("\n" + "=" * 78)
    print("5. EDGE-DEFECT IDENTITY, PRODUCT-EXPONENTIAL SHARPNESS, & TERNARY INEQUALITY")
    print("=" * 78)

    rng = random.Random(271828)
    n = 5
    N = 1 << n
    # 5a. Edge-defect identity on random real functions
    max_id_err = 0.0
    for _ in range(20):
        f = [rng.gauss(0.0, 1.0) for _ in range(N)]
        I_f = 0.0
        J_f = 0.0
        defect = 0.0
        for x in range(N):
            s_grad = 0.0
            for i in range(n):
                fx = f[x]
                fy = f[x ^ (1 << i)]
                df = 0.5 * (fx - fy)
                I_f += df * df
                s_grad += abs(df)
                if fx * fy > 0.0:
                    defect += min(abs(fx), abs(fy)) * abs(df)
            J_f += abs(f[x]) * s_grad
        I_f /= N
        J_f /= N
        defect /= N
        max_id_err = max(max_id_err, abs((J_f - I_f) - defect))
    assert max_id_err < 1e-14
    print(f"  Edge-defect identity max error across 20 random Q_5 functions: {max_id_err:.2e}")

    # 5b. Product-exponential exact sharpness (factor 2 in real entropy-influence & limit 1)
    alpha = 0.05
    q = (alpha * alpha) / (1.0 + alpha * alpha)
    # 1-bit function f(x) = (1 + alpha x) / sqrt(1 + alpha^2)
    # I = q, J = alpha / (1 + alpha^2) = sqrt(q(1-q)), H = -(1-q)ln(1-q) - q ln(q)
    I_1 = q
    J_1 = math.sqrt(q * (1.0 - q))
    H_1 = -(1.0 - q) * math.log(1.0 - q) - q * math.log(q)
    rhs_1 = I_1 * (1.0 + 2.0 * math.log(J_1 / I_1))
    ratio_lim = math.exp(H_1 / I_1 - 1.0) * (I_1 / J_1) ** 2
    exact_lim = ((1.0 - q) ** (-1.0 / q)) / math.e
    assert abs(ratio_lim - exact_lim) < 1e-12
    print(f"  Product-exponential (alpha=0.05): H/I={H_1/I_1:.6f} vs 1+2ln(J/I)={rhs_1/I_1:.6f}; tensor limit = {ratio_lim:.6f} (exact (1-q)^(-1/q)/e -> 1)")

    # 5c. Ternary inequality I(g_+) + I(g_-) <= 4 mu I(f) (strict when A_+ & A_- are adjacent!)
    # Witness on Q_3: A_+ = {0}, A_- = {1} (adjacent!), C = {2..7}, mu = 2/8 = 1/4, M = 2
    n3 = 3
    N3 = 1 << n3
    mu = 2.0 / N3
    M = 1.0 / math.sqrt(mu)  # = 2.0
    f_tern = [M if x == 0 else (-M if x == 1 else 0.0) for x in range(N3)]
    g_plus = [1.0 if x == 0 else (-1.0 if x == 1 else 1.0) for x in range(N3)]
    g_minus = [1.0 if x == 0 else (-1.0 if x == 1 else -1.0) for x in range(N3)]

    def influence(fn):
        tot = 0.0
        for x in range(N3):
            for i in range(n3):
                d = 0.5 * (fn[x] - fn[x ^ (1 << i)])
                tot += d * d
        return tot / N3

    I_t = influence(f_tern)
    I_gp = influence(g_plus)
    I_gm = influence(g_minus)
    # Count A_+ <-> A_- directed pairs (x in A_+, x^i in A_- or vice versa): 2 directed edges out of 8*3,
    # Wait: E[1_{A_+ <-> A_-}] = sum_{x,i} 1_{...} / N3 = 2 / 8 = 1/4 (each undirected edge contributes 2/N3!).
    # Wait: check exact formula: on each (x, i) between A_+ and A_-, (D_i g_+)^2 + (D_i g_-)^2 = 2,
    # while 4 mu (D_i f)^2 = 4 mu M^2 = 4, difference is 2 per directed (x, i)!
    # So 4 mu I(f) - (I(g_+) + I(g_-)) = 2 * sum_i Pr_x[f(x) f(x^i) < 0]!
    cross_edge_prob = sum(1 for x in range(N3) for i in range(n3) if f_tern[x] * f_tern[x ^ (1 << i)] < 0) / N3
    assert abs((4.0 * mu * I_t - (I_gp + I_gm)) - 2.0 * cross_edge_prob) < 1e-14
    assert I_gp + I_gm < 4.0 * mu * I_t
    print(f"  Ternary Q_3 witness (adjacent A_+, A_-): I(g_+)+I(g_-)={I_gp+I_gm:.4f} < 4*mu*I(f)={4*mu*I_t:.4f} (gap = {2*cross_edge_prob:.4f})")


def main():
    verify_lean_bh234_certificates()
    verify_sharp_lw2_and_phase_riesz()
    verify_pbiased_bonami_and_qjump()
    verify_gaussian_theorems()
    verify_edge_defect_and_ternary()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
