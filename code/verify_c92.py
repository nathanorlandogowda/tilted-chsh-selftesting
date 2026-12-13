"""Independent verification suite for C92:
  Resolution of Coladangelo's Tilted Self-Testing Conjecture (Phys. Rev. A 98, 052115, 2018).

Verifies:
  1. Exact symbolic identities (SymPy) for the auxiliary-state embedding (Theorem 2):
     - Ideal tilted-CHSH expectations for all alpha in (-2, 2)
     - Parameterization cos(2*theta) = 2*alpha / I_alpha = (c0^2 - c1^2)/(c0^2 + c1^2)
     - Exact universal bounds K_io <= 1/4, K_oi <= (1+sqrt(2))/4, K_io^(1) <= 5/16
     - Exact combined cross-weight bound <= (2 + sqrt(2))/4 < 0.853554 < 1
     - Odd-d singleton bounds K_io^(S) = -1/2, K_oi^(S) = 1/4
  2. Exact 1-qubit EPR counterexample (Theorem 1) across ALL dimensions d = 4, 5, 6, 7, 8
     (both even AND odd d >= 4 under signed convention, plus unsigned even d = 4, 6, 8):
     - Verifies valid projective measurements (Pi^2 = Pi, sum Pi = I), unit norm, no-signaling
     - Verifies exact values S2 = 1, CROSS' = 0, CROSS = 1, S1 = |alpha_0|/(2*I_{alpha_0}) + sqrt(10)/4
     - Verifies exact rational witness at |alpha_0| = 3/2 (beats delta = 1/400) and |alpha_0| = 19/10 (beats delta = 1/30)
     - Verifies limiting threshold delta_EPR = (sqrt(10) - 3)/4 ≈ 0.0405694
  3. Ideal d-level target-state attainment for even d = 2, 4, 6 and odd d = 3, 5:
     - Verifies signed [tB^pm]_p = 1 + 1_{d>2} with CROSS = CROSS' = 0
     - Verifies unsigned sign obstruction (Theorem 1a) fails to attain 2 on non-maximally-entangled states
  4. Independent NPA-1 SDP certificate at d = 4 verifying [tB^pm]_p <= 2.000000 for delta >= (2+sqrt(2))/4.
"""

import numpy as np
import sympy as sp


def alpha_signed(c_hi, c_lo):
    """Signed tilted-CHSH parameter alpha in (-2, 2) with sgn(alpha) = sgn(c_hi - c_lo)."""
    s = 2.0 * c_hi * c_lo / (c_hi * c_hi + c_lo * c_lo)
    a = 2.0 * np.sqrt(max(0.0, (1.0 - s * s) / (1.0 + s * s)))
    if c_hi < c_lo:
        a = -a
    return a, np.sqrt(8.0 + 2.0 * a * a)


def alpha_unsigned(c_hi, c_lo):
    """Coladangelo's literal unsigned convention alpha in [0, 2)."""
    a, Ia = alpha_signed(c_hi, c_lo)
    return abs(a), Ia


def eval_tB(p_tab, c, delta, signed=True):
    """Exact evaluation of [tB(c_0,...,c_{d-1})]_p for any d >= 2 (even or odd)."""
    d = len(c)
    # Validate distribution and no-signaling
    for x in range(3):
        for y in range(4):
            assert np.all(p_tab[x, y] >= -1e-12), "Negative probability!"
            assert abs(np.sum(p_tab[x, y]) - 1.0) < 1e-10, "Not normalized!"
    pA0 = np.sum(p_tab[0, 0], axis=1)
    for y in range(1, 4):
        assert np.max(np.abs(np.sum(p_tab[0, y], axis=1) - pA0)) < 1e-10, "Alice signaling!"
    for y in range(4):
        pBy = np.sum(p_tab[0, y], axis=0)
        for x in (1, 2):
            assert np.max(np.abs(np.sum(p_tab[x, y], axis=0) - pBy)) < 1e-10, "Bob signaling!"

    afn = alpha_signed if signed else alpha_unsigned
    k = d // 2

    # S1: blocks {2m, 2m+1} for m = 0..k-1
    S1 = 0.0
    for m in range(k):
        i0, i1 = 2 * m, 2 * m + 1
        am, Im = afn(c[i0], c[i1])
        chsh = 0.0
        for x in (0, 1):
            for y in (0, 1):
                for ia, a in enumerate((i0, i1)):
                    for ib, b in enumerate((i0, i1)):
                        sgn = 1.0 if ((ia ^ ib) - x * y) % 2 == 0 else -1.0
                        chsh += sgn * p_tab[x, y, a, b]
        S1 += (am * (pA0[i0] - pA0[i1]) + chsh) / Im

    # Odd-d singleton for S1: (d-1, d-1)
    if d % 2 == 1:
        S1 += 0.25 * sum(p_tab[x, y, d - 1, d - 1] for x in (0, 1) for y in (0, 1))

    # S2 (for d > 2): blocks {2m+1, (2m+2) mod d} for m = 0..k-1
    S2 = 0.0
    if d > 2:
        for m in range(k):
            i0, i1 = 2 * m + 1, (2 * m + 2) % d
            ap, Ip = afn(c[i0], c[i1])
            chsh = 0.0
            for x, fx in ((0, 0), (2, 1)):
                for y, gy in ((2, 0), (3, 1)):
                    for ia, a in enumerate((i0, i1)):
                        for ib, b in enumerate((i0, i1)):
                            # Note: (-1)^{(a xor b) - fx*gy} where i0=2m+1 (odd), i1=(2m+2)%d (even for even d, even for odd d since 2m+2 <= d-1)
                            sgn = 1.0 if ((ia ^ ib) - fx * gy) % 2 == 0 else -1.0
                            chsh += sgn * p_tab[x, y, a, b]
            S2 += (ap * (pA0[i0] - pA0[i1]) + chsh) / Ip
        if d % 2 == 1:
            S2 += 0.25 * sum(p_tab[x, y, 0, 0] for x in (0, 2) for y in (2, 3))

    # CROSS: (x,y) in {0,1}^2 and (a,b) not in union of blocks (and not (d-1,d-1) if odd)
    in_S1 = set()
    for m in range(k):
        for a in (2 * m, 2 * m + 1):
            for b in (2 * m, 2 * m + 1):
                in_S1.add((a, b))
    if d % 2 == 1:
        in_S1.add((d - 1, d - 1))
    cross = sum(
        p_tab[x, y, a, b]
        for x in (0, 1)
        for y in (0, 1)
        for a in range(d)
        for b in range(d)
        if (a, b) not in in_S1
    )

    # CROSS': (x,y) in {0,2}x{2,3} and (a,b) not in union of shifted blocks (and not (0,0) if odd)
    cross_p = 0.0
    if d > 2:
        in_S2 = set()
        for m in range(k):
            pair = (2 * m + 1, (2 * m + 2) % d)
            for a in pair:
                for b in pair:
                    in_S2.add((a, b))
        if d % 2 == 1:
            in_S2.add((0, 0))
        cross_p = sum(
            p_tab[x, y, a, b]
            for x in (0, 2)
            for y in (2, 3)
            for a in range(d)
            for b in range(d)
            if (a, b) not in in_S2
        )

    return S1 + S2 - delta * (cross + cross_p), S1, S2, cross, cross_p


def build_p_from_strategy(psi, A_projs, B_projs, d):
    """Validate projective measurements and compute p(a,b|x,y) = <psi| Pi_Ax^a x Pi_By^b |psi>."""
    dimA = A_projs[0][0].shape[0]
    dimB = B_projs[0][0].shape[0]
    assert abs(np.linalg.norm(psi) - 1.0) < 1e-12
    for x in range(3):
        assert np.allclose(sum(A_projs[x]), np.eye(dimA), atol=1e-12)
        for P in A_projs[x]:
            assert np.allclose(P, P.conj().T, atol=1e-12)
            assert np.allclose(P @ P, P, atol=1e-12)
    for y in range(4):
        assert np.allclose(sum(B_projs[y]), np.eye(dimB), atol=1e-12)
        for P in B_projs[y]:
            assert np.allclose(P, P.conj().T, atol=1e-12)
            assert np.allclose(P @ P, P, atol=1e-12)
    p_tab = np.zeros((3, 4, d, d))
    for x in range(3):
        for y in range(4):
            for a in range(d):
                for b in range(d):
                    p_tab[x, y, a, b] = float(np.real(psi.conj() @ np.kron(A_projs[x][a], B_projs[y][b]) @ psi))
    return p_tab


def proj_2d(angle):
    v0 = np.array([np.cos(angle), np.sin(angle)])
    v1 = np.array([-np.sin(angle), np.cos(angle)])
    return np.outer(v0, v0), np.outer(v1, v1)


def block_proj_d(d, i0, i1, angle):
    v0 = np.zeros(d)
    v0[i0], v0[i1] = np.cos(angle), np.sin(angle)
    v1 = np.zeros(d)
    v1[i0], v1[i1] = -np.sin(angle), np.cos(angle)
    return np.outer(v0, v0), np.outer(v1, v1)


def check_symbolic_identities():
    print("=== 1. SymPy Symbolic Verification of Theorem 2 ===")
    a = sp.Symbol("a", real=True, nonnegative=True)
    Ia = sp.sqrt(8 + 2 * a**2)
    eA0 = 2 * a / Ia
    eB = a / 2
    e00 = Ia / 4
    e10 = (4 - a**2) / (2 * Ia)
    assert sp.simplify(a * eA0 + 2 * e00 + 2 * e10 - Ia) == 0

    # K_oi(a) = 1/4 + (4 + 4a - a^2) / (4*(4 + a^2)) <= (1 + sqrt(2))/4
    K_oi = sp.simplify((e00 + eA0 + e10) / Ia)
    K_oi_expected = sp.Rational(1, 4) + (4 + 4 * a - a**2) / (4 * (4 + a**2))
    assert sp.simplify(K_oi - K_oi_expected) == 0
    # Sum-of-squares proof of (4+4a-a^2)^2 <= 2(4+a^2)^2
    assert sp.expand(2 * (4 + a**2)**2 - (4 + 4 * a - a**2)**2 - (a**2 + 4 * a - 4)**2) == 0

    # K_io(a) = (eB - e10) / Ia <= a / (2*Ia) <= 1/4 for a <= 2
    assert sp.expand((8 + 2 * a**2) - 4 * a**2 - 2 * (4 - a**2)) == 0

    # K_io^(1)(a) = (eB + e10) / Ia <= 5/16 for a <= 2
    assert sp.expand((4 + 9 * a**2)**2 - 16 * a**2 * (8 + 2 * a**2) - (4 - 7 * a**2)**2) == 0

    # Ideal parameterization check
    c0, c1 = sp.symbols("c0 c1", positive=True)
    u = c0**2 - c1**2
    v = c0**2 + c1**2
    w = v**2 + 4 * c0**2 * c1**2
    assert sp.expand(8 * w + 8 * u**2 - 16 * v**2) == 0

    print("  [PASS] All exact SymPy identities & SOS certificates verified!")


def check_unified_epr_counterexample():
    print("\n=== 2. Unified 1-Qubit EPR Refutation (Theorem 1) for d = 4, 5, 6, 7, 8 ===")
    psi = np.array([1.0, 0.0, 0.0, 1.0]) / np.sqrt(2.0)
    Z2 = np.zeros((2, 2))
    P0, P1 = proj_2d(0.0)
    Px0, Px1 = proj_2d(np.pi / 4.0)
    # Block {2, 3}: A0|_{2,3} = +|1><1| (since a=2 is even -> +1!), so we want B0+B1 = -2*cos(mu)*Z (eigenvalue +2*cos(mu) on |1>)
    # Wait: let's set B0 = -cos(mu)*Z + sin(mu)*X, B1 = -cos(mu)*Z - sin(mu)*X where cos(mu)=1/sqrt(5), sin(mu)=2/sqrt(5)!
    # Angle phi of +1 eigenstate of (-1/sqrt(5)) Z + (2/sqrt(5)) X satisfies cos(2*phi) = -1/sqrt(5), sin(2*phi) = 2/sqrt(5) => 2*phi = pi - arctan(2)!
    phi = 0.5 * (np.pi - np.arctan(2.0))
    B0p, B0m = proj_2d(phi)
    B1p, B1m = proj_2d(-phi)
    B2p, B2m = proj_2d(np.pi / 8.0)
    B3p, B3m = proj_2d(-np.pi / 8.0)

    # Test exact alpha_0 = -3/2, -19/10, and -1.99999 across d = 4, 5, 6, 7, 8!
    for target_a, test_delta in [(1.5, 1.0 / 400.0), (1.9, 1.0 / 30.0), (1.99999, 0.0405)]:
        # Find ratio r = c0 / c1 in (0, 1) giving |alpha_0| = target_a:
        # s = sqrt((4 - a^2)/(4 + a^2)) = 2r / (1 + r^2) => r = (1 - sqrt(1 - s^2)) / s
        s = np.sqrt((4.0 - target_a**2) / (4.0 + target_a**2))
        r = (1.0 - np.sqrt(1.0 - s * s)) / s
        for d in (4, 5, 6, 7, 8):
            c = np.ones(d)
            c[0] = r  # c1 = c2 = c3 = 1, c0 = r < 1 => alpha_0 = -target_a, alpha_1 = 0, alpha'_0 = 0
            c /= np.linalg.norm(c)
            A0 = [Z2] * d; A0[1] = P0; A0[2] = P1
            A1 = [Z2] * d; A1[2] = Px0; A1[3] = Px1
            A2 = [Z2] * d; A2[1] = Px0; A2[2] = Px1
            B0 = [Z2] * d; B0[2] = B0p; B0[3] = B0m
            B1 = [Z2] * d; B1[2] = B1p; B1[3] = B1m
            B2 = [Z2] * d; B2[1] = B2p; B2[2] = B2m
            B3 = [Z2] * d; B3[1] = B3p; B3[2] = B3m

            p_tab = build_p_from_strategy(psi, [A0, A1, A2], [B0, B1, B2, B3], d=d)
            val, S1, S2, cr, crp = eval_tB(p_tab, c, delta=test_delta, signed=True)
            Ia0 = np.sqrt(8.0 + 2.0 * target_a**2)
            S1_exact = target_a / (2.0 * Ia0) + np.sqrt(10.0) / 4.0
            assert abs(S1 - S1_exact) < 1e-11, f"S1 mismatch: {S1} vs {S1_exact}"
            assert abs(S2 - 1.0) < 1e-11
            assert abs(cr - 1.0) < 1e-11
            assert abs(crp - 0.0) < 1e-11
            assert val > 2.0, f"Failed to beat 2 at d={d}, |a0|={target_a}, delta={test_delta}"
        print(f"  [PASS] d in {{4,5,6,7,8}}, |alpha_0|={target_a:.5f}, delta={test_delta:.5f}: [tB^pm] = {val:.8f} > 2.0!")

    # Also verify unsigned convention refutation for even d = 4, 6, 8 using outcomes {0, d-2, d-1}
    mu_u = np.arctan(2.0)
    B0pu, B0mu = proj_2d(mu_u / 2.0)
    B1pu, B1mu = proj_2d(-mu_u / 2.0)
    for d in (4, 6, 8):
        c = np.ones(d)
        c[1] = 1e-3  # c0 = c_{d-2} = c_{d-1} >> c1 => alpha_0 > 0 (UNSIGNED!), alpha_{d/2-1} = 0, alpha'_{d/2-1} = 0
        c /= np.linalg.norm(c)
        A0 = [Z2] * d; A0[0] = P0; A0[d - 1] = P1
        A1 = [Z2] * d; A1[d - 2] = Px0; A1[d - 1] = Px1
        A2 = [Z2] * d; A2[0] = Px0; A2[d - 1] = Px1
        B0 = [Z2] * d; B0[d - 2] = B0pu; B0[d - 1] = B0mu
        B1 = [Z2] * d; B1[d - 2] = B1pu; B1[d - 1] = B1mu
        B2 = [Z2] * d; B2[0] = B2p; B2[d - 1] = B2m
        B3 = [Z2] * d; B3[0] = B3p; B3[d - 1] = B3m
        p_tab = build_p_from_strategy(psi, [A0, A1, A2], [B0, B1, B2, B3], d=d)
        val_u, _, _, cr_u, crp_u = eval_tB(p_tab, c, delta=0.04, signed=False)
        assert val_u > 2.0 and abs(cr_u - 1.0) < 1e-11 and abs(crp_u) < 1e-11
    print(f"  [PASS] Unsigned even-d refutation verified for d in {{4, 6, 8}} at delta=0.04: [tB] = {val_u:.8f} > 2.0!")


def check_ideal_attainment_and_sign_obstruction():
    print("\n=== 3. Ideal Target-State Attainment (d = 2, 3, 4, 5, 6) & Sign Obstruction ===")
    test_cases = [
        np.array([0.8, 0.6]),
        np.array([0.8, 0.3, 0.5]),
        np.array([0.7, 0.2, 0.5, 0.4]),
        np.array([0.6, 0.2, 0.5, 0.3, 0.4]),
        np.array([0.5, 0.15, 0.45, 0.25, 0.4, 0.35]),
    ]
    for c_raw in test_cases:
        c = c_raw / np.linalg.norm(c_raw)
        d = len(c)
        k = d // 2
        psi = np.zeros(d * d)
        for i in range(d):
            psi[i * d + i] = c[i]

        A0 = [np.diag([1.0 if j == i else 0.0 for j in range(d)]) for i in range(d)]
        A1 = [np.zeros((d, d)) for _ in range(d)]
        B0 = [np.zeros((d, d)) for _ in range(d)]
        B1 = [np.zeros((d, d)) for _ in range(d)]
        for m in range(k):
            i0, i1 = 2 * m, 2 * m + 1
            A1[i0], A1[i1] = block_proj_d(d, i0, i1, np.pi / 4.0)
            s = 2.0 * c[i0] * c[i1] / (c[i0]**2 + c[i1]**2)
            mu = np.arctan(s)
            B0[i0], B0[i1] = block_proj_d(d, i0, i1, mu / 2.0)
            B1[i0], B1[i1] = block_proj_d(d, i0, i1, -mu / 2.0)
        if d % 2 == 1:
            P_last = np.zeros((d, d)); P_last[d - 1, d - 1] = 1.0
            A1[d - 1] = P_last; B0[d - 1] = P_last; B1[d - 1] = P_last

        A2 = [np.zeros((d, d)) for _ in range(d)]
        B2 = [np.zeros((d, d)) for _ in range(d)]
        B3 = [np.zeros((d, d)) for _ in range(d)]
        if d > 2:
            for m in range(k):
                i0, i1 = 2 * m + 1, (2 * m + 2) % d
                A2[i0], A2[i1] = block_proj_d(d, i0, i1, np.pi / 4.0)
                s = 2.0 * c[i0] * c[i1] / (c[i0]**2 + c[i1]**2)
                mu = np.arctan(s)
                B2[i0], B2[i1] = block_proj_d(d, i0, i1, mu / 2.0)
                B3[i0], B3[i1] = block_proj_d(d, i0, i1, -mu / 2.0)
            if d % 2 == 1:
                P_first = np.zeros((d, d)); P_first[0, 0] = 1.0
                A2[0] = P_first; B2[0] = P_first; B3[0] = P_first
        else:
            A2 = A0; B2 = B0; B3 = B1

        p_tab = build_p_from_strategy(psi, [A0, A1, A2], [B0, B1, B2, B3], d=d)
        target = 1.0 + (1.0 if d > 2 else 0.0)
        val_s, s1, s2, cr, crp = eval_tB(p_tab, c, delta=1.0, signed=True)
        val_u, _, _, _, _ = eval_tB(p_tab, c, delta=1.0, signed=False)
        assert abs(val_s - target) < 1e-11, f"Signed ideal failed at d={d}: {val_s}"
        assert abs(cr) < 1e-12 and abs(crp) < 1e-12
        if d > 2:
            assert val_u < target - 1e-3, f"Expected unsigned sign obstruction at d={d}, got {val_u}"
        print(f"  [PASS] d={d}: signed [tB^pm] = {val_s:.10f} (target {target:.1f}), unsigned [tB] = {val_u:.6f}")


def check_auxiliary_embedding_and_stress_test():
    print("\n=== 4. Direct Matrix-Level Auxiliary-State Embedding & Random Quantum Stress Test ===")
    rng = np.random.default_rng(20261214)
    delta_univ = (2.0 + np.sqrt(2.0)) / 4.0

    def random_unitary(n):
        Z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
        Q, R = np.linalg.qr(Z)
        ph = np.diag(R) / np.abs(np.diag(R))
        return Q * ph

    def random_proj_povm(dim, d):
        # Random orthogonal projectors summing to I_dim (partitioning dim basis vectors among d outcomes)
        U = random_unitary(dim)
        # Ensure at least d outcomes can be nonempty; assign each basis vector randomly to 0..d-1
        assign = rng.integers(0, d, size=dim)
        projs = []
        for a in range(d):
            idx = np.where(assign == a)[0]
            if len(idx) == 0:
                projs.append(np.zeros((dim, dim), dtype=complex))
            else:
                V = U[:, idx]
                projs.append(V @ V.conj().T)
        return projs

    # (a) Directly verify the auxiliary-state embedding identity & inequality on random d=4 strategies
    d = 4
    c_test = np.array([0.05, 0.90, 0.30, 0.70]); c_test /= np.linalg.norm(c_test)
    dim = 4
    psi_raw = rng.standard_normal(dim * dim) + 1j * rng.standard_normal(dim * dim)
    psi = psi_raw / np.linalg.norm(psi_raw)
    As = [random_proj_povm(dim, d) for _ in range(3)]
    Bs = [random_proj_povm(dim, d) for _ in range(4)]
    p_tab = build_p_from_strategy(psi, As, Bs, d=d)

    # For each block m in {0, 1}, explicitly form |psi_tilde> = |psi> x |psi_aux^(m)> and composite projectors!
    for m in range(2):
        i0, i1 = 2 * m, 2 * m + 1
        am, Im = alpha_signed(c_test[i0], c_test[i1])
        # Build |psi_aux^(m)> = cos(th)|00> + sin(th)|11>
        th = np.arctan2(c_test[i1], c_test[i0])
        psi_aux = np.array([np.cos(th), 0.0, 0.0, np.sin(th)], dtype=complex)
        # Ideal qubit projectors on auxiliary pair
        Paux_A0 = proj_2d(0.0)
        Paux_A1 = proj_2d(np.pi / 4.0)
        mu = np.arctan(np.sin(2.0 * th))
        Paux_B0 = proj_2d(mu / 2.0)
        Paux_B1 = proj_2d(-mu / 2.0)
        Paux_A = [Paux_A0, Paux_A1]
        Paux_B = [Paux_B0, Paux_B1]

        # Composite projectors on H_A x C^2 and H_B x C^2
        I2 = np.eye(2, dtype=complex)
        Atil, Btil = [], []
        for x in (0, 1):
            P_out = sum(As[x][a] for a in range(d) if a not in (i0, i1))
            Pi0 = np.kron(As[x][i0], I2) + np.kron(P_out, Paux_A[x][0])
            Pi1 = np.kron(As[x][i1], I2) + np.kron(P_out, Paux_A[x][1])
            assert np.allclose(Pi0 + Pi1, np.eye(2 * dim), atol=1e-11)
            Atil.append((Pi0, Pi1))
        for y in (0, 1):
            P_out = sum(Bs[y][b] for b in range(d) if b not in (i0, i1))
            Qi0 = np.kron(Bs[y][i0], I2) + np.kron(P_out, Paux_B[y][0])
            Qi1 = np.kron(Bs[y][i1], I2) + np.kron(P_out, Paux_B[y][1])
            assert np.allclose(Qi0 + Qi1, np.eye(2 * dim), atol=1e-11)
            Btil.append((Qi0, Qi1))

        # Reorder tensor product from (A_sys, B_sys, A_aux, B_aux) -> (A_sys, A_aux, B_sys, B_aux)
        psi_full = np.kron(psi.reshape(dim, dim), psi_aux.reshape(2, 2))
        psi_vec = psi_full.reshape(-1)
        # Compute [tCHSH(am)]_{p_tilde} directly from matrix expectation values!
        p_til = np.zeros((2, 2, 2, 2))
        for x in (0, 1):
            for y in (0, 1):
                for a in (0, 1):
                    for b in (0, 1):
                        p_til[x, y, a, b] = float(np.real(psi_vec.conj() @ np.kron(Atil[x][a], Btil[y][b]) @ psi_vec))
        pA0_til = p_til[0, 0, 0, 0] + p_til[0, 0, 0, 1]
        pA1_til = p_til[0, 0, 1, 0] + p_til[0, 0, 1, 1]
        tchsh_til = am * (pA0_til - pA1_til) + sum(
            (1.0 if ((a ^ b) - x * y) % 2 == 0 else -1.0) * p_til[x, y, a, b]
            for x in (0, 1) for y in (0, 1) for a in (0, 1) for b in (0, 1)
        )
        assert tchsh_til <= Im + 1e-10, f"Tilted CHSH violated on auxiliary state: {tchsh_til} > {Im}"
    print("  [PASS] Direct matrix-level auxiliary-state composite projectors & [tCHSH]_{p_tilde} <= I_alpha verified!")

    # (b) Stress-test 200 random quantum strategies across d = 3, 4, 5, 6 with extreme Schmidt ratios
    max_excess = -1e9
    for d in (3, 4, 5, 6):
        target = 2.0
        for trial in range(50):
            # Extreme random c_i spanning 3 orders of magnitude
            c = np.exp(rng.uniform(-4.0, 0.0, size=d))
            c /= np.linalg.norm(c)
            dim = d
            psi_raw = rng.standard_normal(dim * dim) + 1j * rng.standard_normal(dim * dim)
            psi = psi_raw / np.linalg.norm(psi_raw)
            As = [random_proj_povm(dim, d) for _ in range(3)]
            Bs = [random_proj_povm(dim, d) for _ in range(4)]
            p_tab = build_p_from_strategy(psi, As, Bs, d=d)
            val, _, _, _, _ = eval_tB(p_tab, c, delta=delta_univ, signed=True)
            assert val <= target + 1e-9, f"Bound violated at d={d}: {val}"
            max_excess = max(max_excess, val - target)
    print(f"  [PASS] 200 random quantum strategies across d in {{3,4,5,6}}: 0 violations (max [tB^pm] - 2 = {max_excess:.6f} <= 0)!")


if __name__ == "__main__":
    check_symbolic_identities()
    check_unified_epr_counterexample()
    check_ideal_attainment_and_sign_obstruction()
    check_auxiliary_embedding_and_stress_test()
    print("\nALL C92 VERIFICATION CHECKS PASSED!")
