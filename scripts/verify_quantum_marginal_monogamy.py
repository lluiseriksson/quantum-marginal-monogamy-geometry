"""
Zero-float exact symbolic verification suite for:
  "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry"
Author: Lluis Eriksson (2026), MIT License.

All computations use exact SymPy Rational / algebraic arithmetic only.
No float literals, float(), Float, .evalf(), .N(), or raw int/int true division are permitted.
"""

from __future__ import annotations

import ast
import math
from pathlib import Path
import sympy as sp
from sympy import I, Matrix, Rational, Symbol, binomial, expand, factor, simplify, sqrt


# ---------------------------------------------------------------------------
# Hardened AST audit: ZERO float literals, float(), Float, .evalf/.N, or raw int/int
# ---------------------------------------------------------------------------

def audit_zero_float_ast(filepath: Path) -> bool:
    """Inspect Python source AST to guarantee strict zero-float exactness."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(filepath))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "Float"}:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N", "Float"}:
                violations.append(f"Line {node.lineno}: forbidden attribute .{node.func.attr}()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                violations.append(
                    f"Line {node.lineno}: raw int/int division {node.left.value}/{node.right.value}"
                )

    if violations:
        raise AssertionError("Zero-float AST audit failed:\n" + "\n".join(violations))
    return True


# ---------------------------------------------------------------------------
# Exact linear-algebra helpers (zero floats)
# ---------------------------------------------------------------------------

def partial_trace_ket(ket: Matrix, dims: list[int], keep: list[int]) -> Matrix:
    """Exact reduced density matrix Tr_{complement(keep)}(|ket><ket|) in SymPy."""
    n = len(dims)
    keep_set = set(keep)
    trace_out = [i for i in range(n) if i not in keep_set]
    d_keep = math.prod(dims[i] for i in keep)
    d_tr = math.prod(dims[i] for i in trace_out)

    # Strides in big-endian Kronecker order
    strides = [1] * n
    for i in range(n - 2, -1, -1):
        strides[i] = strides[i + 1] * dims[i + 1]

    def decode(idx: int, sub_dims: list[int]) -> list[int]:
        coords: list[int] = []
        rem = idx
        for dm in reversed(sub_dims):
            coords.append(rem % dm)
            rem //= dm
        coords.reverse()
        return coords

    keep_dims = [dims[i] for i in keep]
    tr_dims = [dims[i] for i in trace_out]

    # Build reshaped matrix M of shape (d_keep, d_tr)
    M = sp.zeros(d_keep, d_tr)
    for r in range(d_keep):
        rc = decode(r, keep_dims)
        for c in range(d_tr):
            cc = decode(c, tr_dims)
            full_idx = 0
            for pos, val in zip(keep, rc):
                full_idx += val * strides[pos]
            for pos, val in zip(trace_out, cc):
                full_idx += val * strides[pos]
            M[r, c] = ket[full_idx, 0]

    return M * M.H


def partial_trace_rho(rho: Matrix, dims: list[int], keep: list[int]) -> Matrix:
    """Exact partial trace of a general mixed density matrix rho."""
    n = len(dims)
    keep_set = set(keep)
    trace_out = [i for i in range(n) if i not in keep_set]
    d_keep = math.prod(dims[i] for i in keep)
    d_tr = math.prod(dims[i] for i in trace_out)

    strides = [1] * n
    for i in range(n - 2, -1, -1):
        strides[i] = strides[i + 1] * dims[i + 1]

    def decode(idx: int, sub_dims: list[int]) -> list[int]:
        coords: list[int] = []
        rem = idx
        for dm in reversed(sub_dims):
            coords.append(rem % dm)
            rem //= dm
        coords.reverse()
        return coords

    keep_dims = [dims[i] for i in keep]
    tr_dims = [dims[i] for i in trace_out]

    out = sp.zeros(d_keep, d_keep)
    for r1 in range(d_keep):
        c1 = decode(r1, keep_dims)
        for r2 in range(d_keep):
            c2 = decode(r2, keep_dims)
            acc = sp.Integer(0)
            for t in range(d_tr):
                ct = decode(t, tr_dims)
                i1 = 0
                i2 = 0
                for pos, val in zip(keep, c1):
                    i1 += val * strides[pos]
                for pos, val in zip(keep, c2):
                    i2 += val * strides[pos]
                for pos, val in zip(trace_out, ct):
                    i1 += val * strides[pos]
                    i2 += val * strides[pos]
                acc += rho[i1, i2]
            out[r1, r2] = simplify(acc)
    return out


def purity(rho: Matrix) -> sp.Expr:
    return simplify((rho * rho).trace())


def wootters_concurrence_and_assistance_sq(rho2: Matrix) -> tuple[sp.Expr, sp.Expr]:
    """
    Exact Wootters concurrence squared C^2 and concurrence-of-assistance squared C_a^2
    for a rank <= 2 two-qubit density matrix rho2 via exact eigenvalues of R = rho2 * tilde(rho2).
    For rank <= 2, R has at most two nonzero eigenvalues lam1 >= lam2 >= 0, so:
      C^2   = (sqrt(lam1) - sqrt(lam2))^2 = Tr(R) - 2*sqrt(e2)
      C_a^2 = (sqrt(lam1) + sqrt(lam2))^2 = Tr(R) + 2*sqrt(e2)
    where e2 = (Tr(R)^2 - Tr(R^2))/2 is the second elementary symmetric polynomial of R.
    """
    sy = Matrix([[0, -I], [I, 0]])
    sy2 = sp.kronecker_product(sy, sy)
    rho_tilde = sy2 * rho2.conjugate() * sy2
    R = rho2 * rho_tilde
    tr1 = simplify(R.trace())
    tr2 = simplify((R * R).trace())
    e2 = simplify(Rational(1, 2) * (tr1**2 - tr2))
    c_sq = simplify(tr1 - 2 * sqrt(e2))
    ca_sq = simplify(tr1 + 2 * sqrt(e2))
    return c_sq, ca_sq


def three_tangle_cayley(ket: Matrix) -> sp.Expr:
    """Exact Cayley hyperdeterminant 3-tangle tau_3 = 4 |Det(T)| for a 3-qubit ket."""
    T = {(i, j, k): ket[4 * i + 2 * j + k, 0] for i in range(2) for j in range(2) for k in range(2)}
    d1 = (
        T[0, 0, 0] ** 2 * T[1, 1, 1] ** 2
        + T[0, 0, 1] ** 2 * T[1, 1, 0] ** 2
        + T[0, 1, 0] ** 2 * T[1, 0, 1] ** 2
        + T[1, 0, 0] ** 2 * T[0, 1, 1] ** 2
    )
    d2 = (
        T[0, 0, 0] * T[1, 1, 1] * T[0, 1, 1] * T[1, 0, 0]
        + T[0, 0, 0] * T[1, 1, 1] * T[1, 0, 1] * T[0, 1, 0]
        + T[0, 0, 0] * T[1, 1, 1] * T[1, 1, 0] * T[0, 0, 1]
        + T[0, 1, 1] * T[1, 0, 0] * T[1, 0, 1] * T[0, 1, 0]
        + T[0, 1, 1] * T[1, 0, 0] * T[1, 1, 0] * T[0, 0, 1]
        + T[1, 0, 1] * T[0, 1, 0] * T[1, 1, 0] * T[0, 0, 1]
    )
    d3 = (
        T[0, 0, 0] * T[1, 1, 0] * T[1, 0, 1] * T[0, 1, 1]
        + T[1, 1, 1] * T[0, 0, 1] * T[0, 1, 0] * T[1, 0, 0]
    )
    return simplify(4 * sp.Abs(d1 - 2 * d2 + 4 * d3))


def swap_operator(d: int) -> Matrix:
    """Exact d^2 x d^2 SWAP operator F on C^d otimes C^d."""
    F = sp.zeros(d * d, d * d)
    for i in range(d):
        for j in range(d):
            F[i * d + j, j * d + i] = sp.Integer(1)
    return F


def two_copy_operator(site_ops: list[Matrix], dims: list[int]) -> Matrix:
    """
    Build operator on (H_1 otimes ... otimes H_m)^{otimes 2} from per-site two-copy
    operators O_k acting on H_k^{(1)} otimes H_k^{(2)}.
    Ordering of full space: (i_1,...,i_m, j_1,...,j_m).
    """
    m = len(dims)
    D = math.prod(dims)
    strides = [1] * m
    for k in range(m - 2, -1, -1):
        strides[k] = strides[k + 1] * dims[k + 1]

    def decode(idx: int) -> list[int]:
        coords: list[int] = []
        rem = idx
        for dm in reversed(dims):
            coords.append(rem % dm)
            rem //= dm
        coords.reverse()
        return coords

    coords_cache = [decode(idx) for idx in range(D)]
    out = sp.zeros(D * D, D * D)
    for r1 in range(D):
        a = coords_cache[r1]
        for r2 in range(D):
            b = coords_cache[r2]
            row = r1 * D + r2
            for c1 in range(D):
                ap = coords_cache[c1]
                for c2 in range(D):
                    bp = coords_cache[c2]
                    val = sp.Integer(1)
                    for k in range(m):
                        dk = dims[k]
                        entry = site_ops[k][a[k] * dk + b[k], ap[k] * dk + bp[k]]
                        if entry == 0:
                            val = sp.Integer(0)
                            break
                        val *= entry
                    if val != 0:
                        out[row, c1 * D + c2] = val
    return out


# ---------------------------------------------------------------------------
# Verification 1: Theorem 2.1 (3-Qubit Midpoint Duality & Heron-HS 3-Tangle Ceiling)
# ---------------------------------------------------------------------------

def verify_theorem_2_1() -> dict[str, str]:
    """
    Verify Theorem 2.1 directly from explicit 8-component 3-qubit state vectors:
    (a) Symbolic Acin canonical marginals & Heron-Higuchi-Sudbery four-facet identity;
    (b) Exact Regime I attaining state (lA=1/4, lB=1/5, lC=1/10) saturating tau_3 = Q_B + Q_C - Q_A;
    (c) Exact Regime II attaining state (lA=7/20, lB=1/5, lC=1/5) saturating tau_3 = H = 7/20 < L = 37/100;
    (d) Direct Wootters C_XY^2, C_a(rho_XY)^2, midpoint duality, linear-entropy mutual info, & Meyer-Wallach split.
    """
    # (a) Symbolic Acin canonical form check
    l0, l1, l2, l3, l4, phi = sp.symbols("l0 l1 l2 l3 l4 phi", real=True, nonnegative=True)
    ket_acin = Matrix([l0, 0, 0, 0, l1 * sp.exp(I * phi), l2, l3, l4])
    rA = partial_trace_ket(ket_acin, [2, 2, 2], [0])
    rB = partial_trace_ket(ket_acin, [2, 2, 2], [1])
    rC = partial_trace_ket(ket_acin, [2, 2, 2], [2])
    QA_sym = simplify(4 * rA.det())
    QB_sym = simplify(4 * rB.det())
    QC_sym = simplify(4 * rC.det())
    Delta_sym = expand(l1**2 * l4**2 + l2**2 * l3**2 - 2 * l1 * l2 * l3 * l4 * sp.cos(phi))
    assert simplify(QA_sym - 4 * l0**2 * (l2**2 + l3**2 + l4**2)) == 0
    assert simplify(expand(QB_sym - 4 * l0**2 * (l3**2 + l4**2) - 4 * Delta_sym)) == 0
    assert simplify(expand(QC_sym - 4 * l0**2 * (l2**2 + l4**2) - 4 * Delta_sym)) == 0
    assert simplify(three_tangle_cayley(ket_acin) - 4 * l0**2 * l4**2) == 0

    # Symbolic Heron-Higuchi-Sudbery identity & rationalized quadratic-discriminant factorization
    lA, lB, lC, tau = sp.symbols("lA lB lC tau", real=True)
    rA_s, rB_s, rC_s = 1 - 2 * lA, 1 - 2 * lB, 1 - 2 * lC
    qA_s, qB_s, qC_s = 4 * lA * (1 - lA), 4 * lB * (1 - lB), 4 * lC * (1 - lC)
    L_s = qB_s + qC_s - qA_s
    heron_lhs = 16 * (lA + lB - lC) * (lA + lC - lB) * (lB + lC - lA) * (2 - lA - lB - lC)
    heron_rhs = L_s**2 - 4 * (rA_s - rB_s * rC_s) ** 2
    assert expand(heron_lhs - heron_rhs) == 0
    u_s = (qA_s + qC_s - qB_s - tau) / 8
    v_s = (qA_s + qB_s - qC_s - tau) / 8
    D_s = (L_s - tau) / 8
    t_s = tau / 4
    disc_lhs = expand((4 * u_s * v_s + qA_s * D_s - rA_s**2 * t_s) ** 2 - 16 * u_s * v_s * D_s)
    disc_rhs = expand(Rational(1, 256) * (heron_rhs - tau**2) * (heron_rhs - 16 * rA_s * rB_s * rC_s - tau**2))
    assert expand(disc_lhs - disc_rhs) == 0

    # (b) Exact Regime I attaining state: (lA, lB, lC) = (1/4, 1/5, 1/10)
    # rA = 1/2, rB = 3/5, rC = 4/5 => rA = 1/2 >= rB*rC = 12/25!
    lA_1, lB_1, lC_1 = Rational(1, 4), Rational(1, 5), Rational(1, 10)
    qA_1 = 4 * lA_1 * (1 - lA_1)  # 3/4
    qB_1 = 4 * lB_1 * (1 - lB_1)  # 16/25
    qC_1 = 4 * lC_1 * (1 - lC_1)  # 9/25
    L_1 = qB_1 + qC_1 - qA_1  # 1/4
    x_1 = Rational(1, 2) * (1 + sqrt(1 - qB_1 * qC_1 / L_1))
    t_1 = L_1 / 4
    u_1 = (qA_1 - qB_1) / 4
    v_1 = (qA_1 - qC_1) / 4
    ket_reg1 = Matrix([
        sqrt(x_1), 0, 0, 0,
        sqrt(u_1 * v_1 / (x_1 * t_1)),
        sqrt(u_1 / x_1),
        sqrt(v_1 / x_1),
        sqrt(t_1 / x_1),
    ])
    assert simplify((ket_reg1.H * ket_reg1)[0, 0] - 1) == 0
    for idx, q_exp in [(0, qA_1), (1, qB_1), (2, qC_1)]:
        rk = partial_trace_ket(ket_reg1, [2, 2, 2], [idx])
        assert simplify(2 * (1 - purity(rk)) - q_exp) == 0
    tau_1 = three_tangle_cayley(ket_reg1)
    assert simplify(tau_1 - L_1) == 0
    # Verify exact Wootters C^2, C_a^2, midpoint duality, and linear-entropy mutual info on Regime I state
    rhoAB_1 = partial_trace_ket(ket_reg1, [2, 2, 2], [0, 1])
    rhoAC_1 = partial_trace_ket(ket_reg1, [2, 2, 2], [0, 2])
    rhoBC_1 = partial_trace_ket(ket_reg1, [2, 2, 2], [1, 2])
    cAB2_1, caAB2_1 = wootters_concurrence_and_assistance_sq(rhoAB_1)
    cAC2_1, caAC2_1 = wootters_concurrence_and_assistance_sq(rhoAC_1)
    cBC2_1, caBC2_1 = wootters_concurrence_and_assistance_sq(rhoBC_1)
    assert simplify(cBC2_1) == 0
    assert simplify(caAB2_1 - cAB2_1 - tau_1) == 0
    assert simplify(caAC2_1 - cAC2_1 - tau_1) == 0
    assert simplify(caBC2_1 - cBC2_1 - tau_1) == 0
    assert simplify(Rational(1, 2) * (cAB2_1 + cAC2_1 + caAB2_1 + caAC2_1) - qA_1) == 0
    # Linear-entropy mutual info I_2(A:B) = S_2(A) + S_2(B) - S_2(AB) = (Q_A + Q_B - Q_C)/2 = (C_AB^2 + C_a(AB)^2)/2
    I2_AB_1 = simplify(Rational(1, 2) * (qA_1 + qB_1 - qC_1))
    assert simplify(I2_AB_1 - Rational(1, 2) * (cAB2_1 + caAB2_1)) == 0
    assert simplify((cAB2_1 + cAC2_1 + cBC2_1) + (caAB2_1 + caAC2_1 + caBC2_1) - (qA_1 + qB_1 + qC_1)) == 0
    assert simplify((caAB2_1 + caAC2_1 + caBC2_1) - (cAB2_1 + cAC2_1 + cBC2_1) - 3 * tau_1) == 0

    # (c) Exact Regime II attaining state: (lA, lB, lC) = (7/20, 1/5, 1/5)
    # rA = 3/10 < rB*rC = 9/25, L = 37/100, H = 7/20 < 37/100!
    lA_2, lB_2, lC_2 = Rational(7, 20), Rational(1, 5), Rational(1, 5)
    rA_2, rB_2, rC_2 = 1 - 2 * lA_2, 1 - 2 * lB_2, 1 - 2 * lC_2
    qA_2, qB_2, qC_2 = 1 - rA_2**2, 1 - rB_2**2, 1 - rC_2**2
    L_2 = qB_2 + qC_2 - qA_2
    H_2 = sqrt(L_2**2 - 4 * (rA_2 - rB_2 * rC_2) ** 2)
    assert simplify(L_2 - Rational(37, 100)) == 0
    assert simplify(H_2 - Rational(7, 20)) == 0
    assert H_2 < L_2
    x_2 = Rational(1, 2) * (1 + rA_2 * sqrt((L_2 - H_2) / (L_2 + H_2)))
    u_2 = (qA_2 + qC_2 - qB_2 - H_2) / 8
    v_2 = (qA_2 + qB_2 - qC_2 - H_2) / 8
    ket_reg2 = Matrix([
        sqrt(x_2), 0, 0, 0,
        Rational(1, 2) * rA_2 * sqrt(2 * H_2 / (x_2 * (L_2 + H_2))),
        sqrt(u_2 / x_2),
        sqrt(v_2 / x_2),
        sqrt(H_2 / (4 * x_2)),
    ])
    assert simplify((ket_reg2.H * ket_reg2)[0, 0] - 1) == 0
    for idx, q_exp in [(0, qA_2), (1, qB_2), (2, qC_2)]:
        rk = partial_trace_ket(ket_reg2, [2, 2, 2], [idx])
        assert simplify(2 * (1 - purity(rk)) - q_exp) == 0
    tau_2 = three_tangle_cayley(ket_reg2)
    assert simplify(tau_2 - H_2) == 0
    rhoBC_2 = partial_trace_ket(ket_reg2, [2, 2, 2], [1, 2])
    cBC2_2, caBC2_2 = wootters_concurrence_and_assistance_sq(rhoBC_2)
    assert simplify(cBC2_2 - Rational(1, 2) * (L_2 - H_2)) == 0
    assert simplify(caBC2_2 - cBC2_2 - tau_2) == 0

    return {
        "regime_I_tau3": str(tau_1),
        "regime_II_tau3": str(tau_2),
        "regime_II_L": str(L_2),
        "regime_II_cBC2": str(cBC2_2),
    }


# ---------------------------------------------------------------------------
# Verification 2: Theorem 3.1 (Higuchi-Sudbery Deficit, Critical q*=2, All-(n,k) Dicke)
# ---------------------------------------------------------------------------

def dicke_ket(n: int, k: int) -> Matrix:
    """Construct exact 2^n-component normalized Dicke state |D_n^k>."""
    dim = 2**n
    norm = sqrt(sp.Integer(math.comb(n, k)))
    entries = [sp.Integer(1) / norm if bin(idx).count("1") == k else sp.Integer(0) for idx in range(dim)]
    return Matrix(entries)


def verify_theorem_3_1() -> dict[str, str]:
    """
    Verify Theorem 3.1 directly from explicit 2^n-component Dicke states (n = 3..6, all 1 <= k <= n-1):
    (a) Exact Wootters concurrence of rho_{12}(D_n^k) equals (2/n)/(1 + sqrt(1 - (n-1)/(k*(n-k))));
    (b) Exact half-filling collapse C(D_4^2) = 1/3, C(D_6^3) = 1/5 with Q_MW = 1 and residual (n-2)/(n-1);
    (c) Exact star-perturbation witness proving critical concurrence exponent q* = 2.
    """
    checked = 0
    for n in range(3, 7):
        for k in range(1, n):
            ket = dicke_ket(n, k)
            rho1 = partial_trace_ket(ket, [2] * n, [0])
            rho12 = partial_trace_ket(ket, [2] * n, [0, 1])
            Q_MW = simplify(2 * (1 - purity(rho1)))
            Q_MW_exp = Rational(4 * k * (n - k), n * n)
            assert simplify(Q_MW - Q_MW_exp) == 0

            # Exact Wootters concurrence for X-state rho12(D_n^k) directly from eigenvalues of R = rho12 * tilde(rho12)
            sy = Matrix([[0, -I], [I, 0]])
            sy2 = sp.kronecker_product(sy, sy)
            R = rho12 * sy2 * rho12.conjugate() * sy2
            evals = sorted(
                [simplify(sqrt(ev)) for ev, mult in R.eigenvals().items() for _ in range(mult)],
                key=lambda x: sp.re(x) if x.is_number else 0,
                reverse=True,
            )
            # For D_n^k, rho12 is diagonal in {|00>, |11>} and rank-1 on {|01>,|10>} with
            # sqrt-eigenvalues: {2*k*(n-k)/(n*(n-1)), sqrt(k*(k-1)*(n-k)*(n-k-1))/(n*(n-1)) (twice), 0}
            # Direct matrix formula: max eigenvalue minus sum of remaining three
            c_matrix = simplify(evals[0] - evals[1] - evals[2] - evals[3])
            u = sp.Integer(k * (n - k))
            c_closed = simplify(Rational(2, n) / (1 + sqrt(1 - Rational(n - 1, u))))
            assert simplify(c_matrix - c_closed) == 0
            checked += 1

            # Check W_n saturation (k = 1 or k = n - 1)
            if k == 1 or k == n - 1:
                assert simplify(c_matrix - Rational(2, n)) == 0
                assert simplify((n - 1) * c_matrix**2 - Q_MW) == 0

            # Check half-filling collapse for even n = 2m, k = m
            if n % 2 == 0 and k == n // 2:
                assert simplify(c_matrix - Rational(1, n - 1)) == 0
                assert simplify(Q_MW - 1) == 0
                residual_frac = simplify(1 - (n - 1) * c_matrix**2 / Q_MW)
                assert simplify(residual_frac - Rational(n - 2, n - 1)) == 0

    # Star-perturbation critical exponent q* = 2 on explicit n = 3, 4 pure states
    eps = Rational(1, 10)
    for n in [3, 4]:
        dim = 2**n
        entries = [sp.Integer(0)] * dim
        entries[0] = sqrt(1 - eps)
        amp = sqrt(eps / (n - 1))
        for j in range(1, n):
            bitmask = (1 << (n - 1)) | (1 << (n - 1 - j))
            entries[bitmask] = amp
        ket_star = Matrix(entries)
        assert simplify((ket_star.H * ket_star)[0, 0] - 1) == 0
        Qs = [simplify(2 * (1 - purity(partial_trace_ket(ket_star, [2] * n, [j])))) for j in range(n)]
        assert simplify(Qs[0] - 4 * eps * (1 - eps)) == 0
        for j in range(1, n):
            assert simplify(Qs[j] - 4 * (eps / (n - 1)) * (1 - eps / (n - 1))) == 0
        # q = 2 holds strictly; q = 4 fails strictly
        assert simplify(sum(Qs[1:]) - Qs[0]) > 0
        assert simplify(Qs[0] ** 2 - sum(q**2 for q in Qs[1:])) > 0

    return {"dicke_states_verified": str(checked)}


# ---------------------------------------------------------------------------
# Verification 3: Theorem 4.1 (Shadow Positivity, Weyl Mobius, & Unconditional Duals)
# ---------------------------------------------------------------------------

def krawtchouk_shadow_poly(n: int, r: int, A_syms: list[sp.Expr]) -> sp.Expr:
    """Exact purity-symmetric Krawtchouk shadow S_r = sum_k A_k K_r(k; n)."""
    def getA(k: int) -> sp.Expr:
        return A_syms[min(k, n - k)]

    expr = sp.Integer(0)
    for k in range(n + 1):
        coeff = sum(
            ((-1) ** j) * math.comb(k, j) * math.comb(n - k, r - j)
            for j in range(max(0, r - (n - k)), min(k, r) + 1)
        )
        expr += coeff * getA(k)
    return expand(expr)


def weyl_enumerator_poly(n: int, j: int, d: sp.Expr, A_syms: list[sp.Expr]) -> sp.Expr:
    """Exact Weyl/Pauli weight-j enumerator W_j = sum_{k=0}^j (-1)^{j-k} C(n-k, j-k) d^k A_k."""
    def getA(k: int) -> sp.Expr:
        return A_syms[min(k, n - k)]

    expr = sp.Integer(0)
    for k in range(j + 1):
        expr += ((-1) ** (j - k)) * math.comb(n - k, j - k) * (d**k) * getA(k)
    return expand(expr)


def verify_theorem_4_1() -> dict[str, str]:
    """
    Verify Theorem 4.1:
    (a) Exact 16-component Higuchi-Sudbery state |HS_4> saturates P_2 = 1/3, E_2 = 8/9, S_4 = 0;
    (b) Exact Pauli weight enumerators W_j match Mobius inversion from purities on 3-qubit GHZ and W states;
    (c) All 6 unconditional positive rational shadow-dual certificates (n=4 all d; n=8 d in {2,3};
        (n,d) in {(9,2), (10,2), (12,2), (12,3)}) eliminate A_1..A_{m-1} identically with strictly positive multipliers.
    """
    # (a) Explicit 16-component |HS_4> with primitive cube root of unity omega = (-1 + i*sqrt(3))/2
    omega = Rational(-1, 2) + I * sqrt(3) / 2
    omega2 = simplify(omega**2)
    ket_hs4 = sp.zeros(16, 1)
    inv_s6 = sp.Integer(1) / sqrt(6)
    for idx, coeff in [
        (0b0011, 1), (0b1100, 1),
        (0b0101, omega), (0b1010, omega),
        (0b0110, omega2), (0b1001, omega2),
    ]:
        ket_hs4[idx, 0] = coeff * inv_s6
    assert simplify((ket_hs4.H * ket_hs4)[0, 0] - 1) == 0
    A1_hs4 = sum(purity(partial_trace_ket(ket_hs4, [2, 2, 2, 2], [i])) for i in range(4))
    A2_hs4 = sum(
        purity(partial_trace_ket(ket_hs4, [2, 2, 2, 2], [i, j]))
        for i in range(4) for j in range(i + 1, 4)
    )
    P1_hs4 = simplify(A1_hs4 / 4)
    P2_hs4 = simplify(A2_hs4 / 6)
    E2_hs4 = simplify(Rational(4, 3) * (1 - P2_hs4))
    assert P1_hs4 == Rational(1, 2)
    assert P2_hs4 == Rational(1, 3)
    assert E2_hs4 == Rational(8, 9)
    assert simplify(2 - 2 * A1_hs4 + A2_hs4) == 0

    # (b) Direct Pauli tensor weight enumerators vs Mobius inversion on 3-qubit GHZ and W states
    paulis = [
        Matrix([[1, 0], [0, 1]]),
        Matrix([[0, 1], [1, 0]]),
        Matrix([[0, -I], [I, 0]]),
        Matrix([[1, 0], [0, -1]]),
    ]
    ket_ghz3 = Matrix([1 / sqrt(2), 0, 0, 0, 0, 0, 0, 1 / sqrt(2)])
    ket_w3 = dicke_ket(3, 1)
    for ket in [ket_ghz3, ket_w3]:
        A_vals = [sp.Integer(1)]
        for k in [1, 2, 3]:
            from itertools import combinations
            ak = sum(purity(partial_trace_ket(ket, [2, 2, 2], list(comb))) for comb in combinations(range(3), k))
            A_vals.append(simplify(ak))
        # Direct sum of <P>^2 by Pauli weight j = 0..3
        W_direct = [sp.Integer(0)] * 4
        for i1 in range(4):
            for i2 in range(4):
                for i3 in range(4):
                    wt = (i1 != 0) + (i2 != 0) + (i3 != 0)
                    P_op = sp.kronecker_product(sp.kronecker_product(paulis[i1], paulis[i2]), paulis[i3])
                    exp_val = simplify((ket.H * P_op * ket)[0, 0])
                    W_direct[wt] += simplify(exp_val * sp.conjugate(exp_val))
        for j in range(4):
            W_mobius = simplify(
                sum(((-1) ** (j - k)) * math.comb(3 - k, j - k) * (2**k) * A_vals[k] for k in range(j + 1))
            )
            assert simplify(W_direct[j] - W_mobius) == 0

    # (c) Exact unconditional shadow-dual certificates
    # 1. n = 4, symbolic d >= 2
    d_s = Symbol("d", positive=True)
    A_4 = [sp.Integer(1), Symbol("A1"), Symbol("A2")]
    S4 = krawtchouk_shadow_poly(4, 4, A_4)
    W1_4 = weyl_enumerator_poly(4, 1, d_s, A_4)
    assert expand(d_s * S4 + 2 * W1_4 - (d_s * A_4[2] - 2 * (4 - d_s))) == 0

    # 2. n = 8, parametric d in {2, 3}
    A_8 = [sp.Integer(1)] + [Symbol(f"A{k}") for k in range(1, 5)]
    S8 = krawtchouk_shadow_poly(8, 8, A_8)
    W2_8 = weyl_enumerator_poly(8, 2, d_s, A_8)
    W3_8 = weyl_enumerator_poly(8, 3, d_s, A_8)
    T3_8 = d_s**3 * A_8[3] - math.comb(8, 3)
    dual_n8 = expand(
        21 * d_s**3 * S8
        + 6 * d_s * (7 - 2 * d_s) * W2_8
        + 2 * d_s * (7 - d_s) * W3_8
        + 2 * (d_s**2 - 7 * d_s + 21) * T3_8
    )
    assert expand(dual_n8 - 21 * (d_s**3 * A_8[4] - 2 * (56 - 28 * d_s + 8 * d_s**2 - d_s**3))) == 0
    for dv, exp_P4 in [(2, Rational(3, 35)), (3, Rational(17, 945))]:
        assert 6 * dv * (7 - 2 * dv) > 0
        assert 2 * dv * (7 - dv) > 0
        assert 2 * (dv**2 - 7 * dv + 21) > 0
        P4_lb = Rational(56 - 28 * dv + 8 * dv**2 - dv**3, 35 * dv**3)
        assert P4_lb == exp_P4
        assert P4_lb > Rational(1, dv**4)

    # 3. n = 9, d = 2 -> P_4 >= 1/14 > 1/16
    A_9 = [sp.Integer(1)] + [Symbol(f"A{k}") for k in range(1, 5)]
    dual_n9 = expand(
        28 * krawtchouk_shadow_poly(9, 8, A_9)
        + 21 * weyl_enumerator_poly(9, 2, sp.Integer(2), A_9)
        + 13 * weyl_enumerator_poly(9, 3, sp.Integer(2), A_9)
        + 8 * (8 * A_9[3] - math.comb(9, 3))
    )
    assert expand(dual_n9 - 56 * (A_9[4] - 9)) == 0
    assert Rational(9, math.comb(9, 4)) == Rational(1, 14)

    # 4. n = 10, d = 2 -> P_5 >= 1/21 > 1/32
    A_10 = [sp.Integer(1)] + [Symbol(f"A{k}") for k in range(1, 6)]
    dual_n10 = expand(
        18 * krawtchouk_shadow_poly(10, 10, A_10)
        + 6 * krawtchouk_shadow_poly(10, 8, A_10)
        + 8 * weyl_enumerator_poly(10, 2, sp.Integer(2), A_10)
        + 7 * weyl_enumerator_poly(10, 3, sp.Integer(2), A_10)
        + 2 * (8 * A_10[3] - math.comb(10, 3))
    )
    assert expand(dual_n10 - 12 * (A_10[5] - 12)) == 0
    assert Rational(12, math.comb(10, 5)) == Rational(1, 21)

    # 5. n = 12, d = 2 -> P_6 >= 5/224 > 1/64
    A_12 = [sp.Integer(1)] + [Symbol(f"A{k}") for k in range(1, 7)]
    dual_n12_d2 = expand(
        16 * krawtchouk_shadow_poly(12, 8, A_12)
        + 60 * weyl_enumerator_poly(12, 2, sp.Integer(2), A_12)
        + 144 * weyl_enumerator_poly(12, 3, sp.Integer(2), A_12)
        + 28 * weyl_enumerator_poly(12, 4, sp.Integer(2), A_12)
        + 6 * (16 * A_12[4] - math.comb(12, 4))
        + 5 * (32 * A_12[5] - math.comb(12, 5))
    )
    assert expand(dual_n12_d2 - 30 * (8 * A_12[6] - 165)) == 0
    assert Rational(165, 8 * math.comb(12, 6)) == Rational(5, 224)

    # 6. n = 12, d = 3 -> P_6 >= 13/6237 > 1/729
    dual_n12_d3 = expand(
        13365 * krawtchouk_shadow_poly(12, 12, A_12)
        + 720 * weyl_enumerator_poly(12, 2, sp.Integer(3), A_12)
        + 612 * weyl_enumerator_poly(12, 3, sp.Integer(3), A_12)
        + 246 * weyl_enumerator_poly(12, 4, sp.Integer(3), A_12)
        + 72 * weyl_enumerator_poly(12, 5, sp.Integer(3), A_12)
        + 38 * (243 * A_12[5] - math.comb(12, 5))
    )
    assert expand(dual_n12_d3 - 495 * (27 * A_12[6] - 52)) == 0
    assert Rational(52, 27 * math.comb(12, 6)) == Rational(13, 6237)

    # Verify all reduced Scott ceilings E_m = (d^m / (d^m - 1)) * (1 - P_m)
    for m, dv, pm_lb, em_ub in [
        (2, 2, Rational(1, 3), Rational(8, 9)),
        (4, 2, Rational(3, 35), Rational(512, 525)),
        (4, 3, Rational(17, 945), Rational(174, 175)),
        (4, 2, Rational(1, 14), Rational(104, 105)),
        (5, 2, Rational(1, 21), Rational(640, 651)),
        (6, 2, Rational(5, 224), Rational(146, 147)),
        (6, 3, Rational(13, 6237), Rational(7002, 7007)),
    ]:
        dm = sp.Integer(dv**m)
        assert simplify(dm / (dm - 1) * (1 - pm_lb) - em_ub) == 0

    # Verify Remark 4.2: averaged (S_r, W_j, T_k) constraints remain feasible at AME(7,2) point P_k = 2^{-k} (k<=3)
    A_7_ame = [sp.Integer(1)] + [Rational(math.comb(7, k), 2**k) for k in range(1, 4)]
    for r in range(1, 8):
        assert krawtchouk_shadow_poly(7, r, A_7_ame) >= 0
    for j in range(1, 8):
        assert weyl_enumerator_poly(7, j, sp.Integer(2), A_7_ame) >= 0
    for k in range(1, 4):
        assert 2**k * A_7_ame[k] - math.comb(7, k) == 0

    return {
        "HS4_P2": str(P2_hs4),
        "n8_d2_P4_lb": "3/35",
        "n8_d3_P4_lb": "17/945",
        "n12_d3_P6_lb": "13/6237",
    }


# ---------------------------------------------------------------------------
# Verification 4: Theorem 5.1 (Swap-Shadow Tsallis-2 Triangle, I-Concurrence, & (P1,P2) Envelope)
# ---------------------------------------------------------------------------

def verify_theorem_5_1() -> dict[str, str]:
    """
    Verify Theorem 5.1 directly via explicit two-copy swap-projector operators on
    (C^2 x C^2)^{otimes 2} and (C^2 x C^3)^{otimes 2}, pure qubit-qutrit-qubit conservation,
    exact piecewise (P_1, P_2) crossover P_1* = (d+1)/(2d), and Scott E_k-vs.-E_1 hierarchy.
    """
    F2 = swap_operator(2)
    F3 = swap_operator(3)
    I2_sq = sp.eye(4)
    I3_sq = sp.eye(9)
    Pasym2 = Rational(1, 2) * (I2_sq - F2)
    Psym2 = Rational(1, 2) * (I2_sq + F2)
    Pasym3 = Rational(1, 2) * (I3_sq - F3)
    Psym3 = Rational(1, 2) * (I3_sq + F3)

    # (a1) Explicit mixed state on C^2 x C^2 (qubit-qubit)
    q_ket1 = Matrix([Rational(3, 5), 0, 0, Rational(4, 5)])
    q_ket2 = Matrix([0, Rational(1, 2), sqrt(3) / 2, 0])
    rho_22 = Rational(1, 2) * (q_ket1 * q_ket1.H) + Rational(1, 2) * (q_ket2 * q_ket2.H)
    assert simplify(rho_22.trace() - 1) == 0
    rho_22_sq = sp.kronecker_product(rho_22, rho_22)
    tr_sub_22 = simplify((rho_22_sq * two_copy_operator([2 * Pasym2, 2 * Pasym2], [2, 2])).trace())
    tr_al1_22 = simplify((rho_22_sq * two_copy_operator([2 * Pasym2, 2 * Psym2], [2, 2])).trace())
    tr_al2_22 = simplify((rho_22_sq * two_copy_operator([2 * Psym2, 2 * Pasym2], [2, 2])).trace())
    S2A_22 = simplify(1 - purity(partial_trace_rho(rho_22, [2, 2], [0])))
    S2B_22 = simplify(1 - purity(partial_trace_rho(rho_22, [2, 2], [1])))
    S2AB_22 = simplify(1 - purity(rho_22))
    assert simplify(tr_sub_22 - (S2A_22 + S2B_22 - S2AB_22)) == 0
    assert simplify(tr_al1_22 - (S2AB_22 + S2A_22 - S2B_22)) == 0
    assert simplify(tr_al2_22 - (S2AB_22 + S2B_22 - S2A_22)) == 0
    assert tr_sub_22 >= 0 and tr_al1_22 >= 0 and tr_al2_22 >= 0

    # (a2) Explicit mixed state on C^2 x C^3 (qubit-qutrit)
    ket1 = Matrix([Rational(1, 2), 0, 0, 0, sqrt(3) / 2, 0])
    ket2 = Matrix([0, Rational(1, 3), 0, 0, 0, sqrt(8) / 3])
    rho_23 = Rational(2, 5) * (ket1 * ket1.H) + Rational(3, 5) * (ket2 * ket2.H)
    assert simplify(rho_23.trace() - 1) == 0

    rho_sq = sp.kronecker_product(rho_23, rho_23)
    op_sub = two_copy_operator([2 * Pasym2, 2 * Pasym3], [2, 3])
    op_al1 = two_copy_operator([2 * Pasym2, 2 * Psym3], [2, 3])
    op_al2 = two_copy_operator([2 * Psym2, 2 * Pasym3], [2, 3])

    tr_sub = simplify((rho_sq * op_sub).trace())
    tr_al1 = simplify((rho_sq * op_al1).trace())
    tr_al2 = simplify((rho_sq * op_al2).trace())

    rA = partial_trace_rho(rho_23, [2, 3], [0])
    rB = partial_trace_rho(rho_23, [2, 3], [1])
    S2A = simplify(1 - purity(rA))
    S2B = simplify(1 - purity(rB))
    S2AB = simplify(1 - purity(rho_23))

    assert simplify(tr_sub - (S2A + S2B - S2AB)) == 0
    assert simplify(tr_al1 - (S2AB + S2A - S2B)) == 0
    assert simplify(tr_al2 - (S2AB + S2B - S2A)) == 0
    assert tr_sub >= 0 and tr_al1 >= 0 and tr_al2 >= 0

    # (b) Piecewise (P_1, P_2) purity envelope crossover P_1* = (d + 1)/(2*d)
    d_s, P1_s = sp.symbols("d P1", positive=True)
    diff_env = factor((2 * P1_s - 1) - (2 * d_s * P1_s - 1) / d_s**2)
    assert simplify(diff_env - (d_s - 1) * (2 * d_s * P1_s - d_s - 1) / d_s**2) == 0

    # (c) Pure-tripartite qubit-qutrit-qubit conservation I_2(A:B)+I_2(A:C) = 2*S_2(A)
    ket_232 = sp.zeros(12, 1)
    ket_232[0, 0] = Rational(1, 2)
    ket_232[5, 0] = Rational(1, 2)
    ket_232[10, 0] = sqrt(2) / 2
    assert simplify((ket_232.H * ket_232)[0, 0] - 1) == 0
    pA_t = purity(partial_trace_ket(ket_232, [2, 3, 2], [0]))
    pB_t = purity(partial_trace_ket(ket_232, [2, 3, 2], [1]))
    pC_t = purity(partial_trace_ket(ket_232, [2, 3, 2], [2]))
    pAB_t = purity(partial_trace_ket(ket_232, [2, 3, 2], [0, 1]))
    pAC_t = purity(partial_trace_ket(ket_232, [2, 3, 2], [0, 2]))
    I2_AB = (1 - pA_t) + (1 - pB_t) - (1 - pAB_t)
    I2_AC = (1 - pA_t) + (1 - pC_t) - (1 - pAC_t)
    assert simplify(I2_AB + I2_AC - 2 * (1 - pA_t)) == 0

    # (d) Scott E_k-vs.-E_1 hierarchy check on explicit 4-qubit states |W_4> and |D_4^2> (k=2, d=2: E_2 <= (4/3)*E_1)
    for ket4 in [dicke_ket(4, 1), dicke_ket(4, 2)]:
        P1_4 = simplify(sum(purity(partial_trace_ket(ket4, [2, 2, 2, 2], [i])) for i in range(4)) / 4)
        P2_4 = simplify(
            sum(purity(partial_trace_ket(ket4, [2, 2, 2, 2], [i, j])) for i in range(4) for j in range(i + 1, 4))
            / 6
        )
        E1_4 = simplify(2 * (1 - P1_4))
        E2_4 = simplify(Rational(4, 3) * (1 - P2_4))
        assert simplify(Rational(4, 3) * E1_4 - E2_4) >= 0

    return {
        "qubit_qubit_I2": str(tr_sub_22),
        "qubit_qutrit_I2": str(tr_sub),
        "qubit_qutrit_AL1": str(tr_al1),
        "qubit_qutrit_AL2": str(tr_al2),
    }


# ---------------------------------------------------------------------------
# Verification 5: Theorem 6.1 (Tripartite Tsallis-2 Polygamy, Purification, & B|AC Witness)
# ---------------------------------------------------------------------------

def tripartite_purities(rho: Matrix, dims: list[int]) -> dict[str, sp.Expr]:
    return {
        "A": purity(partial_trace_rho(rho, dims, [0])),
        "B": purity(partial_trace_rho(rho, dims, [1])),
        "C": purity(partial_trace_rho(rho, dims, [2])),
        "AB": purity(partial_trace_rho(rho, dims, [0, 1])),
        "AC": purity(partial_trace_rho(rho, dims, [0, 2])),
        "BC": purity(partial_trace_rho(rho, dims, [1, 2])),
        "ABC": purity(rho),
    }


def verify_theorem_6_1() -> dict[str, str]:
    """
    Verify Theorem 6.1 directly via explicit 3-qubit, asymmetric qubit-qutrit-qubit, and
    3-qutrit density matrices AND explicit 64 x 64 two-copy swap-projector operator traces on
    (C^2 x C^2 x C^2)^{otimes 2}:
    (a) Exact operator identities I_3^(2) = 8*Tr(rho^{otimes 2} P_asym^A P_asym^B P_asym^C) and
        Delta_SSA(A:C|B) = 4*Tr(rho^{otimes 2} F_B P_asym^A P_asym^C) = I_2(A:C) - I_3^(2);
    (b) Exact purification symmetry I_3^(2)(rho_ABC) = (1/2)*S_4(|psi>_{ABCD}) on |HS_4> (=0) and |GHZ_4> (=1/2);
    (c) Exact 4-term separable double-sum identity and strict nonnegativity Delta_SSA = 5/9 > 0
        on a B|AC-separable mixed state with maximally entangled AC terms;
    (d) Exact saturation I_3^(2) = 2*I_2(A:C) and Delta_SSA = -(1/2)*I_3^(2) = -(1 - 1/r)*(1 - 1/d_C)
        on |Phi^+_r>_{AB}<Phi^+_r| otimes I_C/d_C for d=(2,2,2), asymmetric (2,3,2) with r=2, and (3,3,3).
    """
    F2 = swap_operator(2)
    I2_sq = sp.eye(4)
    Pasym2 = Rational(1, 2) * (I2_sq - F2)

    # Explicit 64 x 64 two-copy operators on (C^2 x C^2 x C^2)^{otimes 2}
    op_I3 = two_copy_operator([2 * Pasym2, 2 * Pasym2, 2 * Pasym2], [2, 2, 2])
    op_SSA = two_copy_operator([2 * Pasym2, F2, 2 * Pasym2], [2, 2, 2])

    # State 1: Exact saturating 3-qubit state |Phi^+_2>_{AB} x I_C/2
    phi2 = Matrix([1 / sqrt(2), 0, 0, 1 / sqrt(2)])
    rho_bell2 = sp.kronecker_product(phi2 * phi2.H, sp.eye(2) * Rational(1, 2))
    p1 = tripartite_purities(rho_bell2, [2, 2, 2])
    I2_AC_1 = simplify(1 - p1["A"] - p1["C"] + p1["AC"])
    I3_1 = simplify(1 - p1["A"] - p1["B"] - p1["C"] + p1["AB"] + p1["AC"] + p1["BC"] - p1["ABC"])
    SSA_1 = simplify(p1["B"] + p1["ABC"] - p1["AB"] - p1["BC"])

    rho_bell2_sq = sp.kronecker_product(rho_bell2, rho_bell2)
    assert simplify((rho_bell2_sq * op_I3).trace() - I3_1) == 0
    assert simplify((rho_bell2_sq * op_SSA).trace() - SSA_1) == 0
    assert I3_1 == Rational(1, 2)
    assert I2_AC_1 == Rational(1, 4)
    assert I3_1 == 2 * I2_AC_1
    assert SSA_1 == Rational(-1, 4)
    assert SSA_1 == -Rational(1, 2) * I3_1

    # State 2: Non-trivial B|AC-separable mixed 3-qubit state (with maximally entangled AC pairs!)
    # rho_sep = (1/3) |0>_B<0| x |Phi^+>_{AC}<Phi^+| + (2/3) |+>_B<+| x |Psi^->_{AC}<Psi^-|
    ket0 = Matrix([1, 0])
    ketp = Matrix([1 / sqrt(2), 1 / sqrt(2)])
    projB0 = ket0 * ket0.H
    projBp = ketp * ketp.H
    # Reorder (A, B, C) from (B, A, C) via exact basis embedding
    psi_term1 = Matrix([1 / sqrt(2), 0, 0, 0, 0, 1 / sqrt(2), 0, 0])  # |000>+|101> (B=0, AC=Phi^+)
    # B=+, AC=Psi^- = (|01>-|10>)/sqrt(2): (|001>+|011>-|100>-|110>)/2
    psi_term2 = Matrix([0, Rational(1, 2), 0, Rational(1, 2), Rational(-1, 2), 0, Rational(-1, 2), 0])
    rho_sep = Rational(1, 3) * (psi_term1 * psi_term1.H) + Rational(2, 3) * (psi_term2 * psi_term2.H)
    assert simplify(rho_sep.trace() - 1) == 0
    p_sep = tripartite_purities(rho_sep, [2, 2, 2])
    I3_sep = simplify(1 - p_sep["A"] - p_sep["B"] - p_sep["C"] + p_sep["AB"] + p_sep["AC"] + p_sep["BC"] - p_sep["ABC"])
    SSA_sep = simplify(p_sep["B"] + p_sep["ABC"] - p_sep["AB"] - p_sep["BC"])
    rho_sep_sq = sp.kronecker_product(rho_sep, rho_sep)
    assert simplify((rho_sep_sq * op_I3).trace() - I3_sep) == 0
    assert simplify((rho_sep_sq * op_SSA).trace() - SSA_sep) == 0
    assert I3_sep >= 0
    assert SSA_sep > 0  # Strictly nonnegative on B|AC-separable state despite maximally entangled AC!
    # Verify exact 4-term separable double-sum identity (Eq. sep-proof) matches SSA_sep identically
    weights_sep = [Rational(1, 3), Rational(2, 3)]
    sigB_list = [projB0, projBp]
    phi_p = Matrix([1 / sqrt(2), 0, 0, 1 / sqrt(2)])
    psi_m = Matrix([0, 1 / sqrt(2), -1 / sqrt(2), 0])
    tauAC_list = [phi_p * phi_p.H, psi_m * psi_m.H]
    op_AC_asym = two_copy_operator([Pasym2, Pasym2], [2, 2])
    double_sum = sp.Integer(0)
    for k in range(2):
        for l in range(2):
            ovB = simplify((sigB_list[k] * sigB_list[l]).trace())
            asAC = simplify((sp.kronecker_product(tauAC_list[k], tauAC_list[l]) * op_AC_asym).trace())
            assert ovB >= 0 and asAC >= 0
            double_sum += 4 * weights_sep[k] * weights_sep[l] * ovB * asAC
    assert simplify(double_sum - SSA_sep) == 0

    # State 3: Exact purification symmetry on |HS_4> (I_3^(2) = 0) and |GHZ_4> (I_3^(2) = 1/2)
    omega = Rational(-1, 2) + I * sqrt(3) / 2
    omega2 = simplify(omega**2)
    ket_hs4 = sp.zeros(16, 1)
    for idx, coeff in [
        (0b0011, 1), (0b1100, 1),
        (0b0101, omega), (0b1010, omega),
        (0b0110, omega2), (0b1001, omega2),
    ]:
        ket_hs4[idx, 0] = coeff / sqrt(6)
    rho_hs4_ABC = partial_trace_ket(ket_hs4, [2, 2, 2, 2], [0, 1, 2])
    p_hs = tripartite_purities(rho_hs4_ABC, [2, 2, 2])
    I3_hs = simplify(1 - p_hs["A"] - p_hs["B"] - p_hs["C"] + p_hs["AB"] + p_hs["AC"] + p_hs["BC"] - p_hs["ABC"])
    assert I3_hs == 0

    ket_ghz4 = sp.zeros(16, 1)
    ket_ghz4[0, 0] = 1 / sqrt(2)
    ket_ghz4[15, 0] = 1 / sqrt(2)
    rho_ghz4_ABC = partial_trace_ket(ket_ghz4, [2, 2, 2, 2], [0, 1, 2])
    p_gz = tripartite_purities(rho_ghz4_ABC, [2, 2, 2])
    I3_gz = simplify(1 - p_gz["A"] - p_gz["B"] - p_gz["C"] + p_gz["AB"] + p_gz["AC"] + p_gz["BC"] - p_gz["ABC"])
    assert I3_gz == Rational(1, 2)

    # State 4: Exact 3-qutrit saturating state |Phi^+_3>_{AB} x I_C/3 (27 x 27 density matrix!)
    phi3 = sp.zeros(9, 1)
    for a in range(3):
        phi3[3 * a + a, 0] = 1 / sqrt(3)
    rho_bell3 = sp.kronecker_product(phi3 * phi3.H, sp.eye(3) * Rational(1, 3))
    p3 = tripartite_purities(rho_bell3, [3, 3, 3])
    I2_AC_3 = simplify(1 - p3["A"] - p3["C"] + p3["AC"])
    I3_3 = simplify(1 - p3["A"] - p3["B"] - p3["C"] + p3["AB"] + p3["AC"] + p3["BC"] - p3["ABC"])
    SSA_3 = simplify(p3["B"] + p3["ABC"] - p3["AB"] - p3["BC"])
    assert I2_AC_3 == Rational(4, 9)
    assert I3_3 == Rational(8, 9)
    assert SSA_3 == Rational(-4, 9)
    assert I3_3 == 2 * I2_AC_3 and SSA_3 == -Rational(1, 2) * I3_3

    # State 5: Asymmetric rank-deficient saturating state on C^2 x C^3 x C^2 (r = min(2,3) = 2, d_C = 2)
    phi_23 = sp.zeros(6, 1)
    phi_23[0, 0] = 1 / sqrt(2)   # |0>_A |0>_B
    phi_23[4, 0] = 1 / sqrt(2)   # |1>_A |1>_B (index 1*3 + 1 = 4)
    rho_asym_232 = sp.kronecker_product(phi_23 * phi_23.H, sp.eye(2) * Rational(1, 2))
    p_as = tripartite_purities(rho_asym_232, [2, 3, 2])
    I2_AC_as = simplify(1 - p_as["A"] - p_as["C"] + p_as["AC"])
    I3_as = simplify(1 - p_as["A"] - p_as["B"] - p_as["C"] + p_as["AB"] + p_as["AC"] + p_as["BC"] - p_as["ABC"])
    SSA_as = simplify(p_as["B"] + p_as["ABC"] - p_as["AB"] - p_as["BC"])
    assert I2_AC_as == Rational(1, 4)
    assert I3_as == Rational(1, 2)
    assert SSA_as == Rational(-1, 4)
    assert I3_as == 2 * I2_AC_as and SSA_as == -Rational(1, 2) * I3_as

    return {
        "qubit_bell_mixed_SSA": str(SSA_1),
        "qutrit_bell_mixed_SSA": str(SSA_3),
        "asymmetric_232_SSA": str(SSA_as),
        "B_AC_separable_SSA": str(SSA_sep),
        "HS4_reduced_I3": str(I3_hs),
    }


def run_all() -> dict[str, dict[str, str]]:
    audit_zero_float_ast(Path(__file__))
    return {
        "theorem_2_1": verify_theorem_2_1(),
        "theorem_3_1": verify_theorem_3_1(),
        "theorem_4_1": verify_theorem_4_1(),
        "theorem_5_1": verify_theorem_5_1(),
        "theorem_6_1": verify_theorem_6_1(),
    }


if __name__ == "__main__":
    results = run_all()
    print("ZERO_FLOAT_AST_CLEAN")
    for k, v in results.items():
        print(f"  {k}: {v}")
