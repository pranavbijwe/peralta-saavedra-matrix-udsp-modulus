#!/usr/bin/env python3
"""
Exact verifier for Peralta & Saavedra Problem 10.1 (arXiv:2612.39683v1):
optimal common UDSP modulus 2 - sqrt(4 - eps^2) for ALL M_n(C), no normality.

All decisions are exact over Q(i) (pairs of fractions.Fraction) and SymPy
polynomial identities over QQ.  No floating-point decision is used anywhere.
"""
from fractions import Fraction as F
from itertools import product
import sys
import time

# ----------------------------------------------------------------------
# Exact Q(i) arithmetic
# ----------------------------------------------------------------------
ZERO = (F(0), F(0))
ONE = (F(1), F(0))

def q(a, b=0):
    return (F(a), F(b))

def cadd(z, w):
    return (z[0] + w[0], z[1] + w[1])

def csub(z, w):
    return (z[0] - w[0], z[1] - w[1])

def cneg(z):
    return (-z[0], -z[1])

def cmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

def cconj(z):
    return (z[0], -z[1])

def cscale(k, z):
    k = F(k)
    return (k * z[0], k * z[1])

def cdiv(z, w):
    n2 = w[0] * w[0] + w[1] * w[1]
    if n2 == 0:
        raise ZeroDivisionError("complex division by zero in Q(i)")
    return cscale(1 / n2, cmul(z, cconj(w)))

def cdiv_real(z, r):
    r = F(r)
    if r == 0:
        raise ZeroDivisionError("division by zero in Q")
    return cscale(1 / r, z)

def cnorm2(z):
    return z[0] * z[0] + z[1] * z[1]

def cis_zero(z):
    return z == ZERO

# ----------------------------------------------------------------------
# Exact finite matrices over Q(i)
# ----------------------------------------------------------------------
def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]

def mzero(n):
    return [[ZERO for _ in range(n)] for _ in range(n)]

def madd(A, B):
    return [[cadd(A[i][j], B[i][j]) for j in range(len(A))] for i in range(len(A))]

def msub(A, B):
    return [[csub(A[i][j], B[i][j]) for j in range(len(A))] for i in range(len(A))]

def mscale(k, A):
    return [[cscale(k, A[i][j]) for j in range(len(A))] for i in range(len(A))]

def mmul(A, B):
    n, p, m = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = ZERO
            for k in range(p):
                if A[i][k] != ZERO and B[k][j] != ZERO:
                    s = cadd(s, cmul(A[i][k], B[k][j]))
            row.append(s)
        out.append(row)
    return out

def madj(A):
    return [[cconj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]

def mvec(A, v):
    return [sum_c([cmul(A[i][j], v[j]) for j in range(len(v))]) for i in range(len(A))]

def sum_c(xs):
    s = ZERO
    for x in xs:
        s = cadd(s, x)
    return s

def vnorm2(v):
    s = F(0)
    for z in v:
        s += cnorm2(z)
    return s

def vsub(v, w):
    return [csub(v[i], w[i]) for i in range(len(v))]

def outer(c, r):
    """Outer product column c times row r."""
    return [[cmul(c[i], r[j]) for j in range(len(r))] for i in range(len(c))]

def block(alpha, r, c, D):
    m = len(c)
    n = m + 1
    A = [[ZERO] * n for _ in range(n)]
    A[0][0] = alpha
    for j in range(m):
        A[0][j + 1] = r[j]
        A[j + 1][0] = c[j]
    for i in range(m):
        for j in range(m):
            A[i + 1][j + 1] = D[i][j]
    return A

def is_hermitian(H):
    n = len(H)
    for i in range(n):
        for j in range(n):
            if H[i][j] != cconj(H[j][i]):
                return False
            if i == j and H[i][i][1] != 0:
                return False
    return True

def is_psd(H):
    """Exact PSD decision for a Hermitian matrix over Q(i) via congruence pivoting."""
    n = len(H)
    if not is_hermitian(H):
        return False
    A = [[H[i][j] for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][i][0] < 0:
                return False
            if A[i][i][0] > 0 and piv is None:
                piv = i
        if piv is None:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != ZERO:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for row in A:
                row[k], row[piv] = row[piv], row[k]
        a = A[k][k][0]
        for i in range(k + 1, n):
            if A[i][k] == ZERO:
                continue
            for j in range(k + 1, n):
                if A[k][j] == ZERO:
                    continue
                term = cdiv_real(cmul(A[i][k], A[k][j]), a)
                A[i][j] = csub(A[i][j], term)
    return True

# ----------------------------------------------------------------------
# Construction equipment
# ----------------------------------------------------------------------
def mat_conj_scale(A, k):
    """(conj(k)/d?) helper unused; kept minimal."""
    return mscale(k, A)

def construct_v(alpha, c, r, D):
    """Construct v = diag(-1, W), W = D - Yc with Yc = -conj(alpha+1) c r / Delta0."""
    n = 1 + len(c)
    d = 1 - cnorm2(alpha)
    C = vnorm2(c)
    Delta0 = 2 * d - C
    A1 = cadd(alpha, ONE)
    # Yc = -(conj(alpha+1) / Delta0) * c r  (Delta0=0 only in d=0, c=r=0 boundary)
    if Delta0 == 0:
        Yc = [[ZERO for _ in range(len(r))] for _ in range(len(c))]
    else:
        coef = cdiv_real(cneg(cconj(A1)), Delta0)
        Yc = [[cmul(coef, cmul(c[i], r[j])) for j in range(len(r))] for i in range(len(c))]
    W = msub(D, Yc)
    v = [[ZERO] * n for _ in range(n)]
    v[0][0] = q(-1)
    for i in range(len(c)):
        for j in range(len(r)):
            v[i + 1][j + 1] = W[i][j]
    return v, Yc, W

def check_sphere(v, x):
    """Exact check: ||x||^2=1, v x = -x, v contraction; hence v in Sph^2(I)."""
    if vnorm2(x) != 1:
        return False
    vx = mvec(v, x)
    if vx != [cneg(z) for z in x]:
        return False
    n = len(v)
    return is_psd(msub(eye(n), mmul(madj(v), v)))

def check_bound(a, v, r0sq):
    n = len(a)
    M = msub(a, v)
    return is_psd(msub(mscale(r0sq, eye(n)), mmul(madj(M), M)))

def check_contraction(a):
    n = len(a)
    return is_psd(msub(eye(n), mmul(madj(a), a)))

# ----------------------------------------------------------------------
# SymPy symbolic identities (exact over QQ, real/imag pairs)
# ----------------------------------------------------------------------
import sympy as sp

def s_pair(x, y):
    return (sp.expand(x), sp.expand(y))

def s_add(z, w):
    return s_pair(z[0] + w[0], z[1] + w[1])

def s_sub(z, w):
    return s_pair(z[0] - w[0], z[1] - w[1])

def s_neg(z):
    return s_pair(-z[0], -z[1])

def s_mul(z, w):
    return s_pair(z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

def s_conj(z):
    return (z[0], sp.expand(-z[1]))

def s_smul(k, z):
    return s_pair(k * z[0], k * z[1])

def s_ns(z):
    return sp.expand(z[0] * z[0] + z[1] * z[1])

def s_re(z):
    return sp.expand(z[0])

def s_im(z):
    return sp.expand(z[1])

def s_one():
    return (sp.Integer(1), sp.Integer(0))

def s_zero():
    return (sp.Integer(0), sp.Integer(0))

def is_zero_expr(e):
    return sp.expand(sp.together(e)) == 0

def symbolic_identities():
    results = []
    # Symbols: real and imaginary parts
    def C(name):
        return (sp.Symbol(name + "_re", real=True), sp.Symbol(name + "_im", real=True))
    b, c, r, X = C('b'), C('c'), C('r'), C('X')
    d = sp.expand(1 - s_ns(b))
    s = sp.expand(d - s_ns(c))

    # 1. Lemma 1 cleared-denominator Parrott-DKW identity
    off = s_add(s_mul(s_conj(b), r), s_mul(s_conj(c), X))
    lhs = d * s * (1 - s_ns(r) - s_ns(X)) - d * s_ns(off)
    rhs = s * (d - s_ns(r)) - s_ns(s_add(s_smul(d, X), s_mul(s_mul(s_conj(b), c), r)))
    assert is_zero_expr(lhs - rhs), "Lemma 1 identity failed"
    results.append("Lemma1 Parrott-DKW cleared identity")

    # 2. Lemma 2 shifted center L identity
    al = C('alpha')
    dd = sp.expand(1 - s_ns(al))
    D0 = s_smul(sp.Integer(1) / dd, s_neg(s_mul(s_conj(al), s_mul(c, r))))
    Dsum = dd + s
    Yc = s_smul(sp.Integer(1) / Dsum, s_neg(s_mul(s_conj(s_add(al, s_one())), s_mul(c, r))))
    leftL = s_smul(dd * Dsum, s_sub(D0, Yc))
    rightL = s_mul(s_sub(s_smul(dd, s_one()), s_smul(s, s_conj(al))), s_mul(c, r))
    assert is_zero_expr(leftL[0] - rightL[0]) and is_zero_expr(leftL[1] - rightL[1]), "Lemma 2 L identity failed"
    results.append("Lemma2 shifted center L identity")

    # 3. Lemma 2 triangle difference identity
    N = s_sub(s_smul(dd, s_one()), s_smul(s, s_conj(al)))
    tri_l = (dd + s) ** 2 - s_ns(N)
    tri_r = s * s * dd + 2 * dd * s * (1 + s_re(al))
    assert is_zero_expr(tri_l - tri_r), "Lemma 2 triangle difference failed"
    results.append("Lemma2 triangle identity (d+s)^2-|d-conj(alpha)s|^2=s^2 d+2ds(1+Re alpha)")

    # 4. Main radius identity r0^2 - |alpha+1|^2 = 2d - C
    Creal = sp.Symbol('C', real=True)
    r0sq = 4 - s_ns(s_sub(al, s_one())) - Creal
    delta = sp.expand(2 * dd - Creal)
    diff = sp.expand(r0sq - s_ns(s_add(al, s_one())) - delta)
    assert is_zero_expr(diff), "main delta identity failed"
    results.append("Main radius identity r0^2-|alpha+1|^2=2d-C")

    # 5. Lemma 2 square completion identity
    u, t, L, cc = C('u'), C('t'), C('L'), C('cc')
    s2 = sp.expand(dd - s_ns(cc))
    left_sq = (dd * s_ns(u) + s2 * s_ns(t)
               - 2 * s2 * dd * s_re(s_mul(s_mul(L, t), s_conj(u)))
               - s2 * dd * s_ns(L) * s_ns(cc) * s_ns(t))
    right_sq = (dd * s_ns(s_sub(u, s_smul(s2, s_mul(L, t))))
                + s2 * s_ns(t) * (1 - s_ns(L) * dd * dd))
    assert is_zero_expr(left_sq - right_sq), "Lemma 2 square completion identity failed"
    results.append("Lemma2 square completion identity")

    # 6. Optimality scalar identity
    lam = C('lam')
    opt = s_ns(s_add(lam, s_one())) - (4 - s_ns(s_sub(lam, s_one()))) - 2 * (s_ns(lam) - 1)
    assert is_zero_expr(opt), "optimality identity failed"
    results.append("Optimality identity |lambda+1|^2-(4-|lambda-1|^2)=2(|lambda|^2-1)")

    # 7. s=0 boundary identities (polynomial ideal reduction, no floating point)
    aa, bb, pp, qq = sp.symbols('a b p q', real=True)
    r0s, r1s = sp.symbols('r0 r1', real=True)
    alpha_s = (aa, bb)
    c_s = (pp, qq)
    r_s = (r0s, r1s)
    d_s = sp.expand(pp * pp + qq * qq)          # d = |c|^2
    G = sp.expand(aa * aa + bb * bb + pp * pp + qq * qq - 1)  # |alpha|^2+|c|^2 = 1
    A_s = s_add(alpha_s, (sp.Integer(1), sp.Integer(0)))
    # S1: |A|^2 - 2Re(A conj alpha) - (1-|alpha|^2) = 0 (no constraint)
    S1 = sp.expand(s_ns(A_s) - 2 * s_re(s_mul(A_s, s_conj(alpha_s))) - (1 - s_ns(alpha_s)))
    assert S1 == 0, "boundary scalar identity S1 failed"
    # solve hD: conj(c) D = -conj(alpha) r  =>  D = -conj(alpha) c r / |c|^2
    numD = s_mul(s_neg(s_mul(s_conj(alpha_s), r_s)), c_s)
    D_s = (sp.cancel(numD[0] / d_s), sp.cancel(numD[1] / d_s))
    # hY: d Y = -conj(A) c r
    numY = s_neg(s_mul(s_conj(A_s), s_mul(c_s, r_s)))
    Y_s = (sp.cancel(numY[0] / d_s), sp.cancel(numY[1] / d_s))
    # verify hD exactly
    hD_test = s_sub(s_mul(s_conj(c_s), D_s), s_neg(s_mul(s_conj(alpha_s), r_s)))
    assert all(sp.cancel(sp.together(x)) == 0 for x in hD_test), "boundary hD substitution failed"
    # W = D - Y ; residual numerator divisible by G
    W_s = s_sub(D_s, Y_s)
    resW = sp.cancel(sp.together(s_ns(W_s) - s_ns(D_s) - s_ns(r_s)))
    numW, _ = sp.together(resW).as_numer_denom()
    assert sp.rem(sp.expand(numW), G, aa, bb, pp, qq) == 0, "boundary s=0 W identity failed mod G"
    # zero row/col constraint check in boundary: selected by G=0
    id_col1 = sp.expand(s_ns(A_s) + s_ns(c_s) - (s_ns(A_s) + d_s))
    assert id_col1 == 0, "boundary column1 identity failed"
    offd = s_add(s_mul(s_conj(A_s), r_s), s_mul(s_conj(c_s), Y_s))
    res_off = [sp.cancel(sp.together(d_s * x)) for x in offd]
    assert res_off == [0, 0], "boundary offdiag identity failed mod G"
    res_rY = sp.cancel(sp.together(d_s * (s_ns(r_s) + s_ns(Y_s)) - (s_ns(A_s) + d_s) * s_ns(r_s)))
    num_rY, _ = sp.together(res_rY).as_numer_denom()
    assert sp.rem(sp.expand(num_rY), G, aa, bb, pp, qq) == 0, "boundary row2 identity failed mod G"
    results.append("s=0 boundary identities (W norm, column1, offdiag*d=0, row2) mod |alpha|^2+|c|^2=1")
    return results

# ----------------------------------------------------------------------
# Exact test families
# ----------------------------------------------------------------------
def qr(n, d=1):
    return (F(n, d), F(0))

def qi(n, d=1):
    return (F(0), F(n, d))

def qc(n, dn, m, dm=1):
    return (F(n, dn), F(m, dm))

def run_tests():
    passed = []

    # ---- n=1 scalar tests (including sharp unit-circle equality) ----
    alphas_n1 = [
        qr(0), qr(1), qr(-1), qi(1), qr(3, 5), qr(1, 2), qr(-1, 2),
        qc(3, 5, 4, 5), qc(5, 13, 12, 13), qc(1, 3, 1, 4), qc(-2, 5, 1, 5),
    ]
    for alpha in alphas_n1:
        a = [[alpha]]
        v = [[qr(-1)]]
        eps_sq = cnorm2(csub(alpha, ONE))
        r0sq = 4 - eps_sq
        assert r0sq >= 0
        assert r0sq - cnorm2(cadd(alpha, ONE)) == 2 * (1 - cnorm2(alpha))
        assert check_bound(a, v, r0sq), f"n=1 bound failed alpha={alpha}"
        assert check_sphere(v, [ONE]), "n=1 sphere failed"
        passed.append(f"n=1 scalar alpha={alpha} r0^2={r0sq}")

    # ---- strict interior Parrott contractions, n=2..5 ----
    strict_specs = [
        (qr(1, 2), [qr(1, 5)], [qr(1, 5)]),
        (qc(1, 3, 1, 4), [qc(1, 4, 1, 10)], [qc(1, 5, -1, 10)]),
        (qc(-1, 2, 1, 3), [qc(1, 5, 1, 5), qc(1, 10, -1, 10)], [qr(1, 4), qc(-1, 8, 1, 8)]),
        (qc(1, 4, -1, 5), [qr(1, 5), qc(1, 10, 1, 10), qc(1, 8, -1, 12)],
         [qc(1, 6, 1, 10), qr(-1, 8), qc(1, 9, 1, 9)]),
        (qr(0), [qr(1, 5), qc(-1, 5, 1, 10), qc(1, 10, 1, 5), qr(1, 8)],
         [qr(1, 7), qc(1, 8, -1, 8), qr(-1, 10), qc(1, 9, 1, 9)]),
        (qc(2, 5, -1, 5), [qc(1, 4, 1, 20), qr(1, 10)], [qc(1, 3, -1, 20), qc(1, 10, 1, 12)]),
        (qc(3, 5, -1, 5), [qr(1, 5), qc(1, 10, 1, 10), qc(1, 12, -1, 12)],
         [qr(1, 8), qc(1, 9, 1, 9), qr(1, 10)]),
        (qc(2, 5, 1, 5), [qr(1, 8), qc(1, 12, -1, 12), qr(1, 10), qc(-1, 10, 1, 15)],
         [qr(1, 9), qc(1, 10, 1, 10), qc(-1, 12, 1, 12), qr(1, 10)]),
    ]
    for idx, (alpha, c, r) in enumerate(strict_specs):
        n = 1 + len(c)
        d = 1 - cnorm2(alpha)
        C = vnorm2(c)
        R = vnorm2(r)
        assert d > 0 and C < d and R <= d, f"strict setup invalid idx={idx}"
        coef = cdiv_real(cneg(cconj(alpha)), d)
        D = [[cmul(coef, cmul(c[i], r[j])) for j in range(len(r))] for i in range(len(c))]
        a = block(alpha, r, c, D)
        assert check_contraction(a), f"strict contraction failed idx={idx}"
        v, Yc, W = construct_v(alpha, c, r, D)
        x = [ONE] + [ZERO] * (n - 1)
        eps_sq = vnorm2(mvec(msub(a, eye(n)), x))
        assert eps_sq == cnorm2(csub(alpha, ONE)) + C
        r0sq = 4 - eps_sq
        assert r0sq == cnorm2(cadd(alpha, ONE)) + (2 * d - C)
        assert check_sphere(v, x), f"strict sphere failed idx={idx}"
        assert check_bound(a, v, r0sq), f"strict bound failed idx={idx}"
        passed.append(f"strict Parrott n={n} idx={idx} eps^2={eps_sq} r0^2={r0sq}")

    # ---- boundary s = 0 (C = d), n=2..5 ----
    boundary_s0_specs = [
        (qr(3, 5), [qr(4, 5)], [qr(2, 5)]),
        (qr(0), [qr(3, 5), qr(4, 5)], [qr(1, 2), qr(-1, 3)]),
        (qr(0), [qr(2, 3), qr(2, 3), qr(1, 3)], [qr(1, 2), qc(1, 4, 1, 5), qr(-1, 3)]),
        (qr(3, 5), [qr(4, 5), ZERO, ZERO, ZERO], [qr(1, 2), ZERO, ZERO, ZERO]),
        (qr(12, 13), [qr(3, 13), qr(4, 13)], [qr(2, 13), qr(-1, 13)]),
        (qr(5, 13), [qr(8, 13), qr(8, 13), qr(4, 13)], [qr(1, 3), qr(1, 4), qr(1, 5)]),
    ]
    for idx, (alpha, c, r) in enumerate(boundary_s0_specs):
        n = 1 + len(c)
        d = 1 - cnorm2(alpha)
        assert d > 0 and vnorm2(c) == d, f"boundary s0 setup idx={idx}"
        assert vnorm2(r) <= d
        coef = cdiv_real(cneg(cconj(alpha)), d)
        D = [[cmul(coef, cmul(c[i], r[j])) for j in range(len(r))] for i in range(len(c))]
        a = block(alpha, r, c, D)
        assert check_contraction(a), f"boundary s0 contraction failed idx={idx}"
        v, Yc, W = construct_v(alpha, c, r, D)
        x = [ONE] + [ZERO] * (n - 1)
        eps_sq = vnorm2(mvec(msub(a, eye(n)), x))
        assert eps_sq == cnorm2(csub(alpha, ONE)) + d
        r0sq = 4 - eps_sq
        assert check_sphere(v, x), f"boundary s0 sphere failed idx={idx}"
        assert check_bound(a, v, r0sq), f"boundary s0 bound failed idx={idx}"
        passed.append(f"boundary s=0 n={n} idx={idx} eps^2={eps_sq} r0^2={r0sq}")

    # ---- Pythagorean rational-orthogonal rotations, n=2..5 ----
    def givens(n, i, j, co, si):
        U = eye(n)
        U[i][i] = qr(co)
        U[i][j] = qr(-si)
        U[j][i] = qr(si)
        U[j][j] = qr(co)
        return U

    def rot_product(n, rots):
        U = eye(n)
        for (i, j, co, si) in rots:
            U = mmul(U, givens(n, i, j, co, si))
        return U

    rotations = [
        (2, [(0, 1, F(3, 5), F(4, 5))]),
        (3, [(0, 1, F(3, 5), F(4, 5)), (1, 2, F(5, 13), F(12, 13))]),
        (4, [(0, 1, F(3, 5), F(4, 5)), (1, 2, F(5, 13), F(12, 13)), (2, 3, F(8, 17), F(15, 17))]),
        (5, [(0, 1, F(3, 5), F(4, 5)), (1, 2, F(5, 13), F(12, 13)),
             (2, 3, F(8, 17), F(15, 17)), (3, 4, F(7, 25), F(24, 25))]),
    ]
    for ridx, (n, rots) in enumerate(rotations):
        U = rot_product(n, rots)
        assert mmul(madj(U), U) == eye(n), f"rotation not unitary idx={ridx}"
        alpha = qc(1, 2, -1, 3)
        c = [qc(1, 5, 1, 10)] + [qc(1, 10, -1, 20)] * (n - 2)
        r = [qc(1, 6, -1, 12)] + [qc(-1, 12, 1, 15)] * (n - 2)
        d = 1 - cnorm2(alpha)
        assert vnorm2(c) < d and vnorm2(r) <= d
        coef = cdiv_real(cneg(cconj(alpha)), d)
        D = [[cmul(coef, cmul(c[i], r[j])) for j in range(n - 1)] for i in range(n - 1)]
        a0 = block(alpha, r, c, D)
        assert check_contraction(a0)
        x = [U[i][0] for i in range(n)]
        a = mmul(madj(U), mmul(a0, U))
        assert check_contraction(a)
        a_alpha = a[0][0]
        a_c = [a[i][0] for i in range(1, n)]
        a_r = [a[0][j] for j in range(1, n)]
        a_D = [[a[i][j] for j in range(1, n)] for i in range(1, n)]
        v, Yc, W = construct_v(a_alpha, a_c, a_r, a_D)
        v_back = mmul(U, mmul(v, madj(U)))
        eps_sq = vnorm2(mvec(msub(a0, eye(n)), x))
        assert eps_sq == cnorm2(csub(a_alpha, ONE)) + vnorm2(a_c)
        r0sq = 4 - eps_sq
        assert check_sphere(v_back, x), f"rotated sphere failed idx={ridx}"
        assert check_bound(a0, v_back, r0sq), f"rotated bound failed idx={ridx}"
        passed.append(f"Pythagorean rotation n={n} idx={ridx} eps^2={eps_sq} r0^2={r0sq}")

    # ---- d = 0 boundary (|alpha| = 1, c = r = 0) and optimality sharpness ----
    unit_lam = [qr(-1), qr(1), qi(1), qc(3, 5, 4, 5), qc(5, 13, -12, 13)]
    diag = [qr(1, 2), qi(1, 3), qr(3, 5), qc(-2, 5, 1, 5)]
    for idx, lam in enumerate(unit_lam):
        n = idx + 2 if idx < 4 else 5
        D = [[diag[(i + j) % 4] if i == j else ZERO for j in range(n - 1)] for i in range(n - 1)]
        c = [ZERO] * (n - 1)
        r = [ZERO] * (n - 1)
        a = block(lam, r, c, D)
        assert check_contraction(a), f"d=0 contraction failed idx={idx}"
        v, _, _ = construct_v(lam, c, r, D)
        x = [ONE] + [ZERO] * (n - 1)
        eps_sq = vnorm2(mvec(msub(a, eye(n)), x))
        assert eps_sq == cnorm2(csub(lam, ONE))
        r0sq = 4 - eps_sq
        assert r0sq == cnorm2(cadd(lam, ONE)), "d=0 sharp equality failed"
        assert check_sphere(v, x), f"d=0 sphere failed idx={idx}"
        assert check_bound(a, v, r0sq), f"d=0 bound failed idx={idx}"
        M = msub(a, v)
        assert is_psd(msub(mscale(r0sq, eye(n)), mmul(madj(M), M)))
        assert not is_psd(msub(mscale(r0sq - F(1, 100), eye(n)), mmul(madj(M), M))), "sharpness reject failed"
        passed.append(f"d=0 optimality n={n} lambda={lam} eps^2={eps_sq} r0^2={r0sq}")

    return passed


# ----------------------------------------------------------------------
# Red-Beam controls (planted errors / dropped hypotheses must be rejected)
# ----------------------------------------------------------------------
def red_beam_controls():
    rej = []

    # RB1: non-contraction a = diag(2,0)
    a = [[qr(2), ZERO], [ZERO, ZERO]]
    assert not check_contraction(a), "RB1 failed to reject non-contraction"
    rej.append("RB1 non-contraction diag(2,0) rejected")

    # RB2: naive W = D (Yc omitted) on an exact strict contraction
    # alpha=-1/2, c=r=4/5: d=3/4, C=R=16/25, eps^2=289/100, r0^2=111/100
    alpha = qr(-1, 2); c = [qr(4, 5)]; r = [qr(4, 5)]
    d = 1 - cnorm2(alpha)
    coef = cdiv_real(cneg(cconj(alpha)), d)
    D = [[cmul(coef, cmul(c[0], r[0]))]]
    assert D[0][0] == qr(32, 75)
    a = block(alpha, r, c, D)
    assert check_contraction(a)
    x = [ONE, ZERO]
    eps_sq = vnorm2(mvec(msub(a, eye(2)), x)); r0sq = 4 - eps_sq
    v_naive = [[qr(-1), ZERO], [ZERO, D[0][0]]]
    assert check_sphere(v_naive, x)
    assert not check_bound(a, v_naive, r0sq), "RB2 failed: naive W should fail bound"
    rej.append("RB2 naive W=D (omitting shifted Yc) rejected by exact bound")

    # RB3: wrong sign in boundary Yc (plus instead of minus) for s=0
    alpha = qr(3, 5); c = [qr(4, 5)]; r = [qr(2, 5)]
    d = 1 - cnorm2(alpha)
    assert vnorm2(c) == d
    coef = cdiv_real(cneg(cconj(alpha)), d)
    D = [[cmul(coef, cmul(c[0], r[0]))]]
    a = block(alpha, r, c, D)
    assert check_contraction(a)
    x = [ONE, ZERO]
    eps_sq = vnorm2(mvec(msub(a, eye(2)), x)); r0sq = 4 - eps_sq
    A1 = cadd(alpha, ONE)
    Ywrong = [[cdiv_real(cmul(cconj(A1), cmul(c[0], r[0])), d)]]
    vwrong = [[qr(-1), ZERO], [ZERO, csub(D[0][0], Ywrong[0][0])]]
    assert not check_bound(a, vwrong, r0sq), "RB3 failed to reject wrong-sign boundary Yc"
    rej.append("RB3 wrong-sign s=0 boundary Yc rejected")

    # RB4: dropped contraction hypothesis at s=0 (use |r|^2 > d)
    alpha = qr(3, 5); c = [qr(4, 5)]; d = 1 - cnorm2(alpha)
    r_bad = [qr(1)]
    coef = cdiv_real(cneg(cconj(alpha)), d)
    Dbad = [[cmul(coef, cmul(c[0], r_bad[0]))]]
    a_bad = block(alpha, r_bad, c, Dbad)
    assert not check_contraction(a_bad), "RB4 failed to reject non-contraction boundary"
    rej.append("RB4 dropped contraction |r|^2>d boundary rejected")

    # RB5: wrong modulus formula 3 - eps^2 (instead of 4 - eps^2), n=1 alpha=1
    alpha = qr(1); a = [[alpha]]
    eps_sq = cnorm2(csub(alpha, ONE))
    wrong_r0sq = 3 - eps_sq
    v = [[qr(-1)]]
    assert not check_bound(a, v, wrong_r0sq), "RB5 wrong modulus formula should fail"
    rej.append("RB5 wrong radius 3-eps^2 rejected at alpha=1")

    # RB6: perturbed W on sharp d=0 case lambda=-1 (r0^2=0)
    lam = qr(-1)
    a = block(lam, [ZERO], [ZERO], [[ZERO]])
    eps_sq = cnorm2(csub(lam, ONE)); r0sq = 4 - eps_sq
    assert r0sq == 0
    v_sharp = [[qr(-1), ZERO], [ZERO, qr(1, 10)]]
    assert check_sphere(v_sharp, [ONE, ZERO])
    assert not check_bound(a, v_sharp, r0sq), "RB6 perturbed sharp W should fail"
    rej.append("RB6 perturbed sharp W (lambda=-1, W=1/10) rejected")

    # RB7: unshifted center (alpha instead of alpha+1) in strict interior
    # alpha=-1/2+i/10, c=r=4/5: d=37/50, C=R=16/25, eps^2=29/10, r0^2=11/10
    alpha = qc(-1, 2, 1, 10); c = [qr(4, 5)]; r = [qr(4, 5)]
    d = 1 - cnorm2(alpha)
    assert d == F(37, 50) and vnorm2(c) < d and vnorm2(r) <= d
    coef = cdiv_real(cneg(cconj(alpha)), d)
    D = [[cmul(coef, cmul(c[0], r[0]))]]
    a = block(alpha, r, c, D)
    assert check_contraction(a)
    x = [ONE, ZERO]; eps_sq = vnorm2(mvec(msub(a, eye(2)), x)); r0sq = 4 - eps_sq
    assert eps_sq == F(29, 10) and r0sq == F(11, 10)
    Delta0 = 2 * d - vnorm2(c)
    coef_wrong = cdiv_real(cneg(cconj(alpha)), Delta0)  # alpha, not alpha+1
    Ywrong = [[cmul(coef_wrong, cmul(c[0], r[0]))]]
    vwrong = [[qr(-1), ZERO], [ZERO, csub(D[0][0], Ywrong[0][0])]]
    assert check_sphere(vwrong, x)
    assert not check_bound(a, vwrong, r0sq), "RB7 unshifted center should fail"
    rej.append("RB7 unshifted center (alpha instead of alpha+1) rejected")

    # RB8: broken sphere condition v not fixing -x (v=diag(1,D))
    alpha = qr(0); c = [qr(0)]; r = [qr(0)]; D = [[ZERO]]
    v_bad = [[qr(1), ZERO], [ZERO, ZERO]]
    x = [ONE, ZERO]
    assert not check_sphere(v_bad, x), "RB8 fake sphere point should fail"
    rej.append("RB8 v not satisfying vx=-x rejected by sphere predicate")

    # RB9: omitted shift C in radius identity (2d instead of 2d-C)
    al = qc(1, 3, 1, 4); C = F(1, 20)
    d = 1 - cnorm2(al)
    true_diff = (4 - cnorm2(csub(al, ONE)) - C) - cnorm2(cadd(al, ONE))
    assert true_diff == 2 * d - C and true_diff != 2 * d
    rej.append("RB9 dropping -C from radius identity 2d-C rejected")

    # RB10: sign-flipped square completion cross term fails exact identity
    u, t, L, cc = qc(1, 5, 1, 7), qc(1, 3, -1, 4), qc(2, 5, 1, 5), qr(1, 2)
    dd = F(3, 4)
    s2 = dd - cnorm2(cc)
    lhs = (dd * cnorm2(u) + s2 * cnorm2(t)
           - 2 * s2 * dd * cmul(cmul(L, t), cconj(u))[0]
           - s2 * dd * cnorm2(L) * cnorm2(cc) * cnorm2(t))
    lhs_wrong = (dd * cnorm2(u) + s2 * cnorm2(t)
                 + 2 * s2 * dd * cmul(cmul(L, t), cconj(u))[0]
                 - s2 * dd * cnorm2(L) * cnorm2(cc) * cnorm2(t))
    assert lhs != lhs_wrong
    rej.append("RB10 sign-flipped square completion cross term rejected")

    return rej


def main():
    t0 = time.time()
    print("=" * 72)
    print("Peralta & Saavedra Problem 10.1 exact verifier (Q(i) + SymPy)")
    print("=" * 72)
    syms = symbolic_identities()
    for s in syms:
        print(f"[SYMBOLIC PASS] {s}")
    passed = run_tests()
    for s in passed:
        print(f"[CONTRACTION PASS] {s}")
    print(f"[SUMMARY] symbolic identities: {len(syms)}; exact contraction cases: {len(passed)}")
    rej = red_beam_controls()
    for r in rej:
        print(f"[RED-BEAM REJECTED] {r}")
    print(f"[SUMMARY] Red-Beam controls correctly rejected: {len(rej)}/{len(rej)}")
    # positive control summary sanity
    assert len(syms) >= 7
    assert len(passed) >= 30
    assert len(rej) >= 8
    print(f"ALL CHECKS PASSED in {time.time() - t0:.2f}s")
    return 0

if __name__ == "__main__":
    sys.exit(main())
