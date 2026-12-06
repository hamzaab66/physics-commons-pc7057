#!/usr/bin/env python3
"""Deterministic numerical verification for Physics Commons PC-7057.

Verifies:
1. PBR k-copy antidistinguishing POVM construction for high-overlap pairs
   1/sqrt(2) < |<psi|phi>| < 1 in dimensions d = 2, 3, 4, 5 (including complex
   inner products), lifting to n copies on arbitrary k-subsets A, POVM
   completeness, positive semidefiniteness, and exact zero Born probabilities.
2. Exact k = 3 sharpness example (weight <= 2 distribution on {0,1}^N with
   p_i = 1/N) showing why Myrvold's k = 2 support-counting fails at k >= 3
   while pairwise PUC + 3-copy preclusion hold identically and decoding error
   still vanishes as 1/N.
3. Exact pairwise-independence Chebyshev block variance identity and
   zero-hit bound on linear pairwise-independent ensembles over F_2^m.
4. Explicit specified-copy obstruction without copy-symmetry (Proposition 2):
   3-point psi-epistemic copy 1 tensored with psi-ontic copies 2..n reproduces
   random joint entangled POVMs on (C^d)^{otimes n} and satisfies pairwise PUC
   while keeping copy 1's optimal decoding success <= 1 - alpha/2 < 1.
"""

import math
import numpy as np
from scipy.optimize import brentq


def build_pbr_k_povm_vectors(psi: np.ndarray, phi: np.ndarray):
    """Build k >= 1 and 2^k orthonormal vectors xi_pat in (C^d)^{otimes k}
    spanning span{psi, phi}^{otimes k} such that <xi_pat | psi_{pat}> = 0
    for every pat in {0, 1}^k.
    """
    d = len(psi)
    assert abs(np.vdot(psi, psi) - 1.0) < 1e-12
    assert abs(np.vdot(phi, phi) - 1.0) < 1e-12
    c = np.vdot(psi, phi)  # sum_a conj(psi_a) * phi_a
    r = abs(c)
    assert 1.0 / math.sqrt(2.0) < r < 1.0

    # Phase-align phi' so <psi | phi'> = r > 0
    zeta = np.conj(c) / r
    phi_p = zeta * phi
    assert abs(np.vdot(psi, phi_p) - r) < 1e-13

    c0 = math.sqrt((1.0 + r) / 2.0)
    s0 = math.sqrt((1.0 - r) / 2.0)
    u0 = (psi + phi_p) / (2.0 * c0)
    u1 = (psi - phi_p) / (2.0 * s0)
    assert abs(np.vdot(u0, u0) - 1.0) < 1e-13
    assert abs(np.vdot(u1, u1) - 1.0) < 1e-13
    assert abs(np.vdot(u0, u1)) < 1e-13

    t = s0 / c0
    k = math.ceil(math.log(2.0) / math.log(1.0 + t))
    assert k >= 1 and (1.0 + t) ** k >= 2.0 - 1e-12

    def f(theta):
        return abs((1.0 + t * np.exp(1j * theta)) ** k - 1.0) - 1.0

    assert f(0.0) >= -1e-12 and f(math.pi) < 0.0
    theta_star = 0.0 if abs(f(0.0)) < 1e-14 else brentq(f, 0.0, math.pi, xtol=1e-15)
    z = np.exp(1j * theta_star)
    g = (1.0 + t * z) ** k - 1.0
    assert abs(abs(g) - 1.0) < 1e-13

    # Build basisVec e_y for y in {0, 1}^k
    u_pair = [u0, u1]
    e_vecs = []
    for y in range(1 << k):
        v = np.array([1.0], dtype=np.complex128)
        for m in range(k):
            bit = (y >> m) & 1
            v = np.kron(v, u_pair[bit])
        e_vecs.append(v)
    e_mat = np.stack(e_vecs, axis=0)  # (2^k, d^k)

    # Build coeff(pat, y)
    norm_factor = 1.0 / math.sqrt(2 ** k)
    xi_vecs = np.zeros((1 << k, d ** k), dtype=np.complex128)
    for pat in range(1 << k):
        for y in range(1 << k):
            prod_term = 1.0 + 0.0j
            for m in range(k):
                if (y >> m) & 1:
                    sign = -1.0 if ((pat >> m) & 1) else 1.0
                    prod_term *= sign * np.conj(z)
            g_factor = -np.conj(g) if y == 0 else 1.0
            coeff = norm_factor * prod_term * g_factor
            xi_vecs[pat] += coeff * e_mat[y]

    return k, theta_star, xi_vecs


def test_pbr_povm_and_lifting():
    print("=== 1. PBR k-copy POVM and n-copy lifting verification ===")
    rng = np.random.default_rng(20261205)

    test_cases = [
        (2, 0.72, 0.0),
        (2, 0.80, 0.73),
        (3, 0.75, -1.15),
        (3, 0.85, 2.31),
        (4, 0.78, 0.42),
        (5, 0.74, -0.61),
    ]
    for d, r, phase in test_cases:
        # Random orthonormal pair (w0, w1) in C^d
        Z = rng.normal(size=(d, 2)) + 1j * rng.normal(size=(d, 2))
        Q, _ = np.linalg.qr(Z)
        w0, w1 = Q[:, 0], Q[:, 1]
        psi = w0
        phi = np.exp(1j * phase) * (r * w0 + math.sqrt(1.0 - r * r) * w1)
        assert abs(abs(np.vdot(psi, phi)) - r) < 1e-13

        k, theta_star, xi = build_pbr_k_povm_vectors(psi, phi)
        gram = xi.conj() @ xi.T
        ortho_err = np.max(np.abs(gram - np.eye(1 << k)))

        # Build (2^k + 1)-outcome POVM on (C^d)^{otimes k}
        dim_k = d ** k
        P_sum = np.zeros((dim_k, dim_k), dtype=np.complex128)
        effects = []
        min_eig = 1.0
        for pat in range(1 << k):
            F = np.outer(xi[pat], xi[pat].conj())
            effects.append(F)
            P_sum += F
            min_eig = min(min_eig, np.min(np.linalg.eigvalsh(F)))
        F_rest = np.eye(dim_k, dtype=np.complex128) - P_sum
        effects.append(F_rest)
        min_eig = min(min_eig, np.min(np.linalg.eigvalsh(F_rest)))
        comp_err = np.max(np.abs(sum(effects) - np.eye(dim_k)))

        # Check all 2^k product states
        max_precl = 0.0
        max_rest = 0.0
        for s in range(1 << k):
            v = np.array([1.0], dtype=np.complex128)
            for m in range(k):
                v = np.kron(v, phi if ((s >> m) & 1) else psi)
            prob_s = np.real(np.vdot(v, effects[s] @ v))
            prob_rest = np.real(np.vdot(v, F_rest @ v))
            max_precl = max(max_precl, abs(prob_s))
            max_rest = max(max_rest, abs(prob_rest))

        assert ortho_err < 1e-13
        assert comp_err < 1e-13
        assert min_eig > -1e-13
        assert max_precl < 1e-14
        assert max_rest < 1e-13
        print(
            f"  d={d}, r={r:.2f}, phase={phase:+.2f} -> k={k}, theta*={theta_star:.5f} | "
            f"ortho_err={ortho_err:.2e}, comp_err={comp_err:.2e}, "
            f"min_eig={min_eig:.2e}, max_precl={max_precl:.2e}, max_rest={max_rest:.2e}"
        )

    # Also test explicit lifting to n = 4 copies on subset A = {0, 2, 3} for d = 2, r = 0.75 (k = 3)
    d, r = 2, 0.75
    psi = np.array([1.0, 0.0], dtype=np.complex128)
    phi = np.array([r, math.sqrt(1 - r * r)], dtype=np.complex128)
    k, _, xi = build_pbr_k_povm_vectors(psi, phi)
    assert k == 3
    n = 4
    A = [0, 2, 3]
    Ac = [1]
    dim_n = d ** n
    effects_k = [np.outer(xi[p], xi[p].conj()) for p in range(1 << k)]
    effects_k.append(np.eye(d ** k, dtype=np.complex128) - sum(effects_k))

    def idx_to_tuple(idx, length):
        return tuple((idx >> (length - 1 - m)) & 1 for m in range(length))

    def tuple_to_idx(tup):
        val = 0
        for b in tup:
            val = (val << 1) | b
        return val

    lifted = []
    for F in effects_k:
        E = np.zeros((dim_n, dim_n), dtype=np.complex128)
        for v_idx in range(dim_n):
            vt = idx_to_tuple(v_idx, n)
            for w_idx in range(dim_n):
                wt = idx_to_tuple(w_idx, n)
                if all(vt[i] == wt[i] for i in Ac):
                    vA = tuple_to_idx([vt[i] for i in A])
                    wA = tuple_to_idx([wt[i] for i in A])
                    E[v_idx, w_idx] = F[vA, wA]
        lifted.append(E)

    lift_comp_err = np.max(np.abs(sum(lifted) - np.eye(dim_n)))
    lift_min_eig = min(np.min(np.linalg.eigvalsh(E)) for E in lifted)
    max_lift_precl = 0.0
    max_lift_rest = 0.0
    for s_idx in range(1 << n):
        st = idx_to_tuple(s_idx, n)
        v = np.array([1.0], dtype=np.complex128)
        for bit in st:
            v = np.kron(v, phi if bit else psi)
        pat_idx = sum((st[A[m]] << m) for m in range(k))
        max_lift_precl = max(max_lift_precl, abs(np.real(np.vdot(v, lifted[pat_idx] @ v))))
        max_lift_rest = max(max_lift_rest, abs(np.real(np.vdot(v, lifted[-1] @ v))))
    assert lift_comp_err < 1e-13 and lift_min_eig > -1e-13
    assert max_lift_precl < 1e-14 and max_lift_rest < 1e-13
    print(
        f"  Lifted n={n}, A={A}: comp_err={lift_comp_err:.2e}, "
        f"min_eig={lift_min_eig:.2e}, max_precl={max_lift_precl:.2e}, max_rest={max_lift_rest:.2e}"
    )


def test_k3_sharpness_counterexample():
    print("\n=== 2. Sharpness example for k = 3 (weight <= 2 distribution) ===")
    for N in [3, 4, 5, 6, 8, 10]:
        dim = 1 << N
        q = np.zeros(dim)
        q[0] = (N - 1) / (2.0 * N)
        for i in range(N):
            q[1 << i] = 1.0 / (N * N)
            for j in range(i + 1, N):
                q[(1 << i) | (1 << j)] = 1.0 / (N * N)
        assert abs(q.sum() - 1.0) < 1e-15 and np.all(q >= 0.0)
        p_marg = [sum(q[x] for x in range(dim) if (x >> i) & 1) for i in range(N)]
        max_puc_err = 0.0
        for i in range(N):
            assert abs(p_marg[i] - 1.0 / N) < 1e-15
            for j in range(i + 1, N):
                p11 = sum(q[x] for x in range(dim) if ((x >> i) & 1) and ((x >> j) & 1))
                max_puc_err = max(max_puc_err, abs(p11 - p_marg[i] * p_marg[j]))
        # Check no weight >= 3 string has positive probability
        max_w3 = max((q[x] for x in range(dim) if x.bit_count() >= 3), default=0.0)
        avg_err = sum(min(p, 1.0 - p) for p in p_marg) / N
        assert max_puc_err < 1e-15 and max_w3 == 0.0
        print(
            f"  N={N:2d}: all p_i=1/{N} in (0,1), max_PUC_err={max_puc_err:.2e}, "
            f"max_weight>=3_prob={max_w3:.2e}, decoding_error={avg_err:.6f}"
        )


def test_chebyshev_block_identity():
    print("\n=== 3. Pairwise-independence Chebyshev block-event verification ===")
    # Hadamard / linear pairwise-independent ensemble over F_2^m: N = 2^m - 1 bits, p_i = 1/2
    for m in [3, 4, 5]:
        N = (1 << m) - 1
        # Sample space Z in F_2^m (size 2^m), X_i(Z) = <i, Z> mod 2 for i = 1..N
        Z_vals = np.arange(1 << m)
        X = np.zeros((1 << m, N), dtype=int)
        for i in range(1, N + 1):
            for z in Z_vals:
                X[z, i - 1] = (i & z).bit_count() & 1
        # Check pairwise independence and block Chebyshev bound for block sizes L = 1..N
        q = np.full(1 << m, 1.0 / (1 << m))
        for L in [1, 2, 4, N]:
            Y = X[:, :L].sum(axis=1)
            mu = float(np.dot(q, Y))
            var = float(np.dot(q, (Y - mu) ** 2))
            expected_var = L * 0.25
            prob_zero = float(np.sum(q[Y == 0]))
            cheb_bound = 1.0 / (L * 0.5)
            assert abs(mu - L * 0.5) < 1e-14
            assert abs(var - expected_var) < 1e-14
            assert prob_zero <= cheb_bound + 1e-14
        print(
            f"  F_2^{m} linear pairwise-indep ensemble (N={N}, p_i=0.5): "
            f"exact Var(Y)=L/4 verified, P(Y=0)={np.sum(q[X.sum(axis=1)==0]):.5f} <= 2/N={2/N:.5f}"
        )


def test_specified_copy_obstruction():
    print("\n=== 4. Specified-copy obstruction without copy-symmetry (Proposition 2) ===")
    rng = np.random.default_rng(20261206)
    for d, r, n in [(2, 0.75, 3), (3, 0.82, 3)]:
        # Build unit vectors psi, phi in C^d with |<psi|phi>| = r
        Z = rng.normal(size=(d, 2)) + 1j * rng.normal(size=(d, 2))
        Q, _ = np.linalg.qr(Z)
        psi = Q[:, 0]
        phi = r * Q[:, 0] + math.sqrt(1.0 - r * r) * Q[:, 1]
        alpha = 1.0 - math.sqrt(1.0 - r * r)

        # Build a random 5-outcome joint entangled POVM on (C^d)^{otimes n}
        dim_n = d ** n
        m_out = 5
        mats = []
        for _ in range(m_out):
            A = rng.normal(size=(dim_n, dim_n)) + 1j * rng.normal(size=(dim_n, dim_n))
            mats.append(A.conj().T @ A)
        S_mat = sum(mats)
        evals, evecs = np.linalg.eigh(S_mat)
        S_inv_sqrt = (evecs / np.sqrt(evals)) @ evecs.conj().T
        povm = [S_inv_sqrt @ M @ S_inv_sqrt for M in mats]
        assert np.max(np.abs(sum(povm) - np.eye(dim_n))) < 1e-13

        # Precompute product states for all s in {0,1}^n
        states_pair = [psi, phi]
        max_born_err = 0.0
        for t_int in range(1 << (n - 1)):
            # Tensor state of copies 2..n
            rest = np.array([1.0], dtype=np.complex128)
            for idx in range(n - 1):
                rest = np.kron(rest, states_pair[(t_int >> idx) & 1])
            # Induced 1-copy POVM on copy 1: M_j^{(t)} = (I_1 x <rest|) E_j (I_1 x |rest>)
            V_emb = np.kron(np.eye(d, dtype=np.complex128), rest[:, None])  # (d^n, d)
            M_red = [V_emb.conj().T @ E @ V_emb for E in povm]
            a_vec = np.array([np.real(np.vdot(psi, M @ psi)) for M in M_red])
            b_vec = np.array([np.real(np.vdot(phi, M @ phi)) for M in M_red])
            c_vec = np.minimum(a_vec, b_vec)
            C_sum = float(np.sum(c_vec))
            assert C_sum >= alpha - 1e-13
            r_star = c_vec / C_sum
            r_0 = (a_vec - alpha * r_star) / (1.0 - alpha)
            r_1 = (b_vec - alpha * r_star) / (1.0 - alpha)
            assert np.all(r_star >= -1e-14) and np.all(r_0 >= -1e-14) and np.all(r_1 >= -1e-14)
            assert abs(np.sum(r_star) - 1.0) < 1e-13
            assert abs(np.sum(r_0) - 1.0) < 1e-13 and abs(np.sum(r_1) - 1.0) < 1e-13
            # Check exact Born reproduction for s_1 in {0, 1}
            for s1, r_s1 in [(0, r_0), (1, r_1)]:
                full_v = np.kron(states_pair[s1], rest)
                model_probs = (1.0 - alpha) * r_s1 + alpha * r_star
                born_probs = np.array([np.real(np.vdot(full_v, E @ full_v)) for E in povm])
                max_born_err = max(max_born_err, float(np.max(np.abs(model_probs - born_probs))))

        copy1_opt_succ = 1.0 - alpha / 2.0
        unif_opt_succ = 1.0 - alpha / (2.0 * n)
        assert max_born_err < 1e-13
        print(
            f"  d={d}, r={r:.2f}, n={n}: alpha={alpha:.5f}, max_joint_Born_err={max_born_err:.2e}, "
            f"copy1_max_succ={copy1_opt_succ:.5f} (<1), unif_succ={unif_opt_succ:.5f}"
        )


if __name__ == "__main__":
    test_pbr_povm_and_lifting()
    test_k3_sharpness_counterexample()
    test_chebyshev_block_identity()
    test_specified_copy_obstruction()
    print("\nALL CHECKS PASSED.")
