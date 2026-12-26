#!/usr/bin/env python3
"""Hermetic exact algebraic and high-precision verification for Sun's Type-IX Series (IX1).

Verifies from first principles with zero manuscript reads:
1. Generalized central trinomial coefficients T_k(14, 1) and T_k(17, 16) via
   direct polynomial expansion, three-term recurrence, the squared-binomial
   factorization T_k(17, 16) = sum_i C(k, i)^2 * 16^i, and the exact
   Legendre-polynomial dictionary T_k(14, 1) = (8*sqrt(3))^k P_k(7/(4*sqrt(3)))
   and T_k(17, 16) = 15^k P_k(17/15).
2. Exact rational kernel, maximum bivariate argument z_max = 25/49, and the
   exact directional-derivative numerator identity for the weighted 4-coordinate
   functional W(k, a, r, q) = k * I(a, r, q).
3. Zero-float exact Q(sqrt(3), sqrt(5))[t] verification of:
   - singular moduli m_0, s_0, spherical-mean matching equations, and tangent velocities,
   - all four analytic rational pullback polynomial identities (ixIdent) and
     certified rational-interval positivity bounds (c_1 > -1, c_2 >= 0 on
     Q, D, R; P(0) > 0) for both the degree-5 (m_0 -> s_0) and degree-3
     (s_0 -> 1 - m_0) pullbacks,
   - exact nonzero Sylvester resultants Res_t(P_5, D_5) and Res_t(P_3, D_3)
     certifying exact reduced rational degrees 5 and 3 with zero cancellation,
   - exact collapse of the directional derivative to 5390 * ixMixed and of the
     singular-modulus-15 relations + Legendre's relation to 5390 * pi.
4. High-precision (70-digit working precision) partial sums of (IX1) through
   k = 120 compared against 5390 / pi and against the endpoint Laplace summand
   and tail asymptotics, plus independent quadrature checks of q-evenness,
   the K * K factorization on the q = 0 slice, and the singular-modulus period
   ratio ladder sqrt(15) -> sqrt(3/5) -> 1/sqrt(15).
"""

from __future__ import annotations

# Standard Library
from decimal import Decimal, getcontext
from fractions import Fraction
import math
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

# First Party
from ouropen_emit import Emitter  # noqa: E402


# ---------------------------------------------------------------------------
# Exact arithmetic and certified rational enclosures in Q(sqrt(3), sqrt(5))
# ---------------------------------------------------------------------------
U_LO = Fraction(1732050, 1000000)
U_HI = Fraction(1732051, 1000000)
V_LO = Fraction(2236067, 1000000)
V_HI = Fraction(2236068, 1000000)
W_LO = Fraction(3872983, 1000000)
W_HI = Fraction(3872984, 1000000)
assert U_LO * U_LO < 3 < U_HI * U_HI
assert V_LO * V_LO < 5 < V_HI * V_HI
assert W_LO * W_LO < 15 < W_HI * W_HI


class Q35:
    """Exact element a + b*sqrt(3) + c*sqrt(5) + d*sqrt(15) in Q(sqrt(3), sqrt(5))."""

    __slots__ = ('a', 'b', 'c', 'd')

    def __init__(self, a=0, b=0, c=0, d=0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.c = Fraction(c)
        self.d = Fraction(d)

    def __add__(self, o) -> Q35:
        if not isinstance(o, Q35):
            o = Q35(o)
        return Q35(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __radd__(self, o) -> Q35:
        return self + o

    def __neg__(self) -> Q35:
        return Q35(-self.a, -self.b, -self.c, -self.d)

    def __sub__(self, o) -> Q35:
        return self + (-o if isinstance(o, Q35) else Q35(-o))

    def __rsub__(self, o) -> Q35:
        return (-self) + o

    def __mul__(self, o) -> Q35:
        if not isinstance(o, Q35):
            o = Q35(o)
        a1, b1, c1, d1 = self.a, self.b, self.c, self.d
        a2, b2, c2, d2 = o.a, o.b, o.c, o.d
        return Q35(
            a1 * a2 + 3 * b1 * b2 + 5 * c1 * c2 + 15 * d1 * d2,
            a1 * b2 + b1 * a2 + 5 * c1 * d2 + 5 * d1 * c2,
            a1 * c2 + 3 * b1 * d2 + c1 * a2 + 3 * d1 * b2,
            a1 * d2 + b1 * c2 + c1 * b2 + d1 * a2,
        )

    def __rmul__(self, o) -> Q35:
        return self * o

    def __truediv__(self, k) -> Q35:
        k = Fraction(k)
        return Q35(self.a / k, self.b / k, self.c / k, self.d / k)

    def __eq__(self, o: object) -> bool:
        if not isinstance(o, Q35):
            o = Q35(o)
        return (self.a, self.b, self.c, self.d) == (o.a, o.b, o.c, o.d)

    def lower_bound(self) -> Fraction:
        """Certified exact rational lower bound via integer-squared radical enclosures."""
        return (
            self.a
            + self.b * (U_LO if self.b >= 0 else U_HI)
            + self.c * (V_LO if self.c >= 0 else V_HI)
            + self.d * (W_LO if self.d >= 0 else W_HI)
        )

    def to_decimal(self, s3: Decimal, s5: Decimal) -> Decimal:
        s15 = s3 * s5
        return (
            Decimal(self.a.numerator) / Decimal(self.a.denominator)
            + (Decimal(self.b.numerator) / Decimal(self.b.denominator)) * s3
            + (Decimal(self.c.numerator) / Decimal(self.c.denominator)) * s5
            + (Decimal(self.d.numerator) / Decimal(self.d.denominator)) * s15
        )


def eval_poly(P: tuple[Q35, Q35, Q35], t: Fraction) -> Q35:
    return P[0] + P[1] * t + P[2] * (t * t)


def eval_dpoly(P: tuple[Q35, Q35, Q35], t: Fraction) -> Q35:
    return P[1] + 2 * P[2] * t


def sylvester_resultant_deg2(
    f: tuple[Q35, Q35, Q35],
    g: tuple[Q35, Q35, Q35],
) -> Q35:
    """Exact Sylvester resultant Res_t(f, g) for quadratics f, g in Q(sqrt(3), sqrt(5))[t]."""
    f0, f1, f2 = f
    g0, g1, g2 = g
    c0 = f2 * g0 - f0 * g2
    c1 = f2 * g1 - f1 * g2
    c2 = f1 * g0 - f0 * g1
    return c0 * c0 - c1 * c2


def sylvester_resultant_deg1(
    f: tuple[Q35, Q35, Q35],
    g: tuple[Q35, Q35, Q35],
) -> Q35:
    """Exact Sylvester resultant Res_t(f, g) for linear polynomials f, g in Q(sqrt(3), sqrt(5))[t]."""
    return f[1] * g[0] - f[0] * g[1]


# ---------------------------------------------------------------------------
# Trinomials & high-precision pi via Machin's formula
# ---------------------------------------------------------------------------
def trinomial_direct(k: int, b: int, c: int) -> int:
    """Exact T_k(b, c) via explicit even-difference binomial expansion."""
    total = 0
    for j in range(k // 2 + 1):
        m = k - 2 * j
        total += (b ** m) * (c ** j) * math.comb(2 * j, j) * math.comb(k, 2 * j)
    return total


def trinomial_recurrence(kmax: int, b: int, c: int) -> list[int]:
    """Exact T_0..T_kmax via the three-term recurrence."""
    out = [1]
    if kmax >= 1:
        out.append(b)
    disc = b * b - 4 * c
    for n in range(1, kmax):
        num = (2 * n + 1) * b * out[n] - n * disc * out[n - 1]
        assert num % (n + 1) == 0
        out.append(num // (n + 1))
    return out


def decimal_atan_inv(inv_x: int, extra: int = 12) -> Decimal:
    """High-precision arctan(1 / inv_x) using Decimal arithmetic."""
    inv_x_sq = inv_x * inv_x
    term = Decimal(1) / Decimal(inv_x)
    total = term
    k = 1
    eps = Decimal(10) ** (-(getcontext().prec - extra))
    while True:
        term = -term / Decimal(inv_x_sq)
        add = term / Decimal(2 * k + 1)
        if abs(add) < eps:
            break
        total += add
        k += 1
    return total


def decimal_pi() -> Decimal:
    """Machin's formula pi/4 = 4*atan(1/5) - atan(1/239) at active Decimal precision."""
    return Decimal(4) * (
        Decimal(4) * decimal_atan_inv(5) - decimal_atan_inv(239)
    )


def sci_tex(val: Decimal) -> str:
    """Format a nonzero Decimal as a clean LaTeX scientific string."""
    if val == 0:
        return '0'
    sign = '-' if val < 0 else ''
    aval = abs(val)
    exp = aval.adjusted()
    mant = aval.scaleb(-exp)
    return f'{sign}{mant:.2f} \\times 10^{{{exp}}}'


# ---------------------------------------------------------------------------
# Independent floating-point quadrature for pencil symmetry & period ratios
# ---------------------------------------------------------------------------
def ellip_k(m: float, steps: int = 4000) -> float:
    """Composite Simpson rule for K(m) on [0, pi/2]."""
    h = (math.pi / 2.0) / steps
    acc = 0.0
    for i in range(steps + 1):
        t = i * h
        w = 1.0 if i in (0, steps) else (4.0 if i % 2 == 1 else 2.0)
        acc += w / math.sqrt(1.0 - m * math.sin(t) ** 2)
    return acc * h / 3.0


def pencil_quad(a: float, r: float, q: float, n: int = 80) -> float:
    """2D midpoint quadrature for I(a, r, q) on [0, pi]^2."""
    hx = math.pi / n
    hy = math.pi / n
    c0 = (1.0 - a) ** 2 + (r + q) ** 2
    c1 = 2.0 * (r + q) * (1.0 - a)
    total = 0.0
    for ix in range(n):
        cx = math.cos((ix + 0.5) * hx)
        wx = (1.0 - cx) / 2.0
        for iy in range(n):
            cy = math.cos((iy + 0.5) * hy)
            z = 4.0 * (a - r * cy + q * (a * cy - r)) + (c0 + c1 * cy) * wx
            total += 1.0 / math.sqrt(z)
    return total * hx * hy


def main() -> None:
    getcontext().prec = 70
    e = Emitter()

    # ---- 1. Constants & series convergence parameters --------------------
    k_max = 120
    e.emit('k_max', k_max, note='input_param: maximum partial-sum index checked')
    z_max = Fraction((14 + 2) * (17 + 8), 784)
    z_min = Fraction((14 - 2) * (17 - 8), 784)
    e.emit('z_min_num', z_min.numerator)
    e.emit('z_min_den', z_min.denominator)
    e.emit('z_max_num', z_max.numerator)
    e.emit('z_max_den', z_max.denominator)
    e.check(
        'z_bounds_exact',
        z_min.numerator == 27 and z_min.denominator == 196
        and z_max.numerator == 5 * 5 and z_max.denominator == 49,
    )
    ln10 = Decimal(10).ln()
    digits_per_term_d = -(Decimal(z_max.numerator) / Decimal(z_max.denominator)).ln() / ln10
    e.emit(
        'digits_per_term',
        digits_per_term_d,
        tex=f'{digits_per_term_d:.3f}',
        note='-log10(25/49) asymptotic decimal digits per term',
    )

    # ---- 2. Generalized central trinomials & Legendre dictionary ---------
    t14 = trinomial_recurrence(k_max, 14, 1)
    t17 = trinomial_recurrence(k_max, 17, 16)
    direct_ok = True
    sq_ok = True
    for k in range(25):
        direct_ok &= t14[k] == trinomial_direct(k, 14, 1)
        direct_ok &= t17[k] == trinomial_direct(k, 17, 16)
        sq_sum = sum((math.comb(k, i) ** 2) * (16 ** i) for i in range(k + 1))
        sq_ok &= t17[k] == sq_sum
    e.check('trinomial_direct_matches_recurrence', direct_ok)
    e.check('t17_16_squared_binomial_identity', sq_ok)

    # Exact Legendre polynomial dictionary: T_k(17, 16) = 15^k P_k(17/15)
    # and T_k(14, 1) = (8*sqrt(3))^k P_k(7/(4*sqrt(3))) for k = 0..24.
    p17 = [Fraction(1), Fraction(17, 15)]
    for k in range(1, 24):
        p17.append(((2 * k + 1) * Fraction(17, 15) * p17[k] - k * p17[k - 1]) / (k + 1))
    e.check(
        'legendre_dictionary_t17_exact',
        all(p17[k] * (15 ** k) == t17[k] for k in range(25)),
    )

    p14 = [Q35(1), Q35(0, Fraction(7, 12), 0, 0)]  # 7 / (4 * sqrt(3)) = 7*sqrt(3)/12
    for k in range(1, 24):
        p14.append(((2 * k + 1) * p14[1] * p14[k] - k * p14[k - 1]) / (k + 1))
    s192 = Q35(0, 8, 0, 0)
    pow_s192 = Q35(1)
    leg14_ok = True
    for k in range(25):
        leg14_ok &= (pow_s192 * p14[k] == Q35(t14[k]))
        pow_s192 = pow_s192 * s192
    e.check('legendre_dictionary_t14_exact', leg14_ok)

    # ---- 3. Exact rational kernel & directional-derivative identities ----
    kernel_id_ok = True
    deriv_id_ok = True
    k0 = Fraction(-1029, 64)
    a0_p = Fraction(1, 2)
    r0_p = Fraction(1, 8)
    q0_p = Fraction(0, 1)
    dk = Fraction(2989, 4)
    da = Fraction(120, 1)
    dr = Fraction(-50, 1)
    dq = Fraction(20, 1)

    for cx in (Fraction(-1), Fraction(0), Fraction(1)):
        for cy in (Fraction(-1), Fraction(0), Fraction(1)):
            z_xy = (14 + 2 * cx) * (17 + 8 * cy) / Fraction(784)
            wx = (1 - cx) / Fraction(2)
            z0 = 4 * (a0_p - r0_p * cy + q0_p * (a0_p * cy - r0_p)) + (
                (1 - a0_p) ** 2
                + (r0_p + q0_p) ** 2
                + 2 * (r0_p + q0_p) * (1 - a0_p) * cy
            ) * wx
            kernel_id_ok &= (1 - z_xy) == Fraction(16, 49) * z0

            dz_da = 4 * (1 + q0_p * cy) + (
                -2 * (1 - a0_p) - 2 * (r0_p + q0_p) * cy
            ) * wx
            dz_dr = 4 * (-cy - q0_p) + (
                2 * (r0_p + q0_p) + 2 * (1 - a0_p) * cy
            ) * wx
            dz_dq = 4 * (a0_p * cy - r0_p) + (
                2 * (r0_p + q0_p) + 2 * (1 - a0_p) * cy
            ) * wx
            dz_dt = da * dz_da + dr * dz_dr + dq * dz_dq

            lhs_num = Fraction(343, 64) * (367 + 1778 * z_xy)
            rhs_num = dk * z0 - Fraction(1, 2) * k0 * dz_dt
            deriv_id_ok &= lhs_num == rhs_num

    e.check('exact_z_pencil_identity', kernel_id_ok)
    e.check('exact_weighted_directional_derivative_identity', deriv_id_ok)

    # ---- 4. Exact algebraic verification over Q(sqrt(3), sqrt(5))[t] -----
    u = Q35(0, 1, 0, 0)
    v = Q35(0, 0, 1, 0)
    uv = u * v
    m0 = (16 - 7 * u - uv) / 32
    s0 = (16 + 7 * u - uv) / 32
    s3_d = Decimal(3).sqrt()
    s5_d = Decimal(5).sqrt()

    e.check('m0_singular_modulus_15_eq', 4 * m0 * (1 - m0) * ((28 + 12 * v) * (28 + 12 * v)) == Q35(1))
    e.check('spherical_match_C', m0 + s0 - 2 * m0 * s0 == Q35(Fraction(97, 128)))
    e.check('spherical_match_B_sq', 4 * m0 * (1 - m0) * s0 * (1 - s0) == Q35(Fraction(1, 16384)))

    u1 = -uv * Fraction(1024, 3) - u * Fraction(2560, 7)
    u2 = -uv * Fraction(1024, 3) + u * Fraction(2560, 7)
    e.check(
        'tangent_velocity_C_prime',
        u1 * m0 * (1 - m0) * (1 - 2 * s0) + u2 * s0 * (1 - s0) * (1 - 2 * m0) == Q35(Fraction(-505, 4)),
    )
    e.check(
        'tangent_velocity_B_prime',
        u1 * (1 - 2 * m0) + u2 * (1 - 2 * s0) == Q35(-1600),
    )

    def verify_pullback(m, n, r, b, c, P, Q, D, R) -> bool:
        if eval_poly(P, Fraction(1)) != eval_poly(D, Fraction(1)):
            return False
        if eval_poly(Q, Fraction(0)) != Q35(1) or eval_poly(D, Fraction(0)) != Q35(1) or eval_poly(R, Fraction(0)) != Q35(1):
            return False
        if P[0] != r or P[0].lower_bound() <= 0:
            return False
        for poly in (Q, D, R):
            if (poly[1] + Q35(1)).lower_bound() <= 0:
                return False
            if poly[2] != Q35(0) and poly[2].lower_bound() <= 0:
                return False
        # Degree <= 5 polynomials in t are uniquely determined by 7 sample points.
        for ti in range(7):
            t = Fraction(ti, 7)
            p, q, d, s = eval_poly(P, t), eval_poly(Q, t), eval_poly(D, t), eval_poly(R, t)
            dp, dq, dd = eval_dpoly(P, t), eval_dpoly(Q, t), eval_dpoly(D, t)
            a_t = Q35(1) - m * t
            w_t = t * (1 - t)
            if t * p * p + (1 - t) * q * q != d * d:
                return False
            if d * d - n * t * p * p != a_t * s * s:
                return False
            if p * q + 2 * w_t * (dp * q - p * dq) != r * d * s:
                return False
            lhs4 = 2 * ((1 - 2 * t) * a_t - m * w_t) * dd * d + 4 * w_t * a_t * (2 * D[2] * d - dd * dd)
            rhs4 = r * (r * a_t * s * s - b * a_t * d * d + c * d * d)
            if lhs4 != rhs4:
                return False
        return True

    a_c3 = (11 - 2 * u + 3 * v - 2 * uv) / 8
    z_c5 = (36 - 20 * u - 11 * v + 6 * uv) / 16

    r5, b5, c5 = (5 - v) / 2, (5 + v) / 2, u + v / 2
    P5 = ((5 - v) / 2, (-10 + 10 * u + 2 * v - 3 * uv) / 4, z_c5)
    Q5 = (Q35(1), (-21 + 10 * u + 5 * v - 2 * uv) / 8, z_c5)
    D5 = (Q35(1), (5 + 10 * u - 5 * v - 2 * uv) / 8, (10 - v - 2 * uv) / 16)
    R5 = (Q35(1), (-8 + u + uv) / 8, (9 - 2 * u + v - 2 * uv) / 32)
    deg5_ok = verify_pullback(m0, s0, r5, b5, c5, P5, Q5, D5, R5)
    e.check('degree_5_pullback_exact', deg5_ok)

    r3, b3, c3 = (u + uv) / 2, (uv - u) / 2, Q35(1) - u / 2
    P3 = ((u + uv) / 2, a_c3, Q35(0))
    Q3 = (Q35(1), -a_c3, Q35(0))
    D3 = (Q35(1), (3 + 2 * u + 3 * v + 2 * uv) / 8, Q35(0))
    R3 = (Q35(1), (-2 - u) / 4, Q35(0))
    deg3_ok = verify_pullback(s0, Q35(1) - m0, r3, b3, c3, P3, Q3, D3, R3)
    e.check('degree_3_pullback_exact', deg3_ok)

    # Galois-conjugate (u, v) -> (-u, -v) degree-3 pullback m_0 -> 1 - s_0
    # proving K(1 - s_0) = ((sqrt(15) - sqrt(3))/2) K(m_0) and K(1 - s_0)/K(s_0) = sqrt(3/5)
    a_c3_conj = (11 + 2 * u - 3 * v - 2 * uv) / 8
    h_c3_conj = (3 - 2 * u - 3 * v + 2 * uv) / 8
    r3_conj, b3_conj, c3_conj = (uv - u) / 2, (uv + u) / 2, Q35(1) + u / 2
    P3_conj = (r3_conj, a_c3_conj, Q35(0))
    Q3_conj = (Q35(1), -a_c3_conj, Q35(0))
    D3_conj = (Q35(1), h_c3_conj, Q35(0))
    R3_conj = (Q35(1), (u - 2) / 4, Q35(0))
    deg3_conj_ok = (
        verify_pullback(m0, Q35(1) - s0, r3_conj, b3_conj, c3_conj, P3_conj, Q3_conj, D3_conj, R3_conj)
        and a_c3_conj.lower_bound() > 0
        and (Q35(1) - a_c3_conj).lower_bound() > 0
        and h_c3_conj.lower_bound() > 0
        and r3_conj * v == r5 * u
    )
    e.check('conjugate_degree_3_pullback_exact', deg3_conj_ok)

    # Exact zero-float Sylvester resultants proving exact reduced rational degrees 5 and 3
    res5 = sylvester_resultant_deg2(P5, D5)
    res3 = sylvester_resultant_deg1(P3, D3)
    res5_expected = Q35(Fraction(-3893, 512), Fraction(-1525, 256), Fraction(1741, 512), Fraction(341, 128))
    res3_expected = Q35(Fraction(-7, 8), Fraction(-11, 8), Fraction(-3, 8), Fraction(-5, 8))
    e.check(
        'degree_5_non_cancellation_exact',
        res5 == res5_expected and res5 != Q35(0) and P5[2] != Q35(0) and D5[2] != Q35(0) and D5[0] == Q35(1),
    )
    e.check(
        'degree_3_non_cancellation_exact',
        res3 == res3_expected and res3 != Q35(0) and P3[1] != Q35(0) and D3[1] != Q35(0) and D3[0] == Q35(1),
    )
    res5_d = res5.to_decimal(s3_d, s5_d)
    res3_d = res3.to_decimal(s3_d, s5_d)
    e.emit('res5_sci', res5_d, tex=sci_tex(res5_d), note='Exact Q(sqrt(3),sqrt(5)) Sylvester resultant Res_t(P_5, D_5)')
    e.emit('res3_dec', res3_d, tex=f'{res3_d:.4f}', note='Exact Q(sqrt(3),sqrt(5)) Sylvester resultant Res_t(P_3, D_3)')

    # Composition r3 * r5 = sqrt(15), b3 * b5 = sqrt(15), b3 * c5 + c3 * r5 = sqrt(5) + 1
    e.check('pullback_composition_K', r3 * r5 == uv)
    e.check('pullback_composition_E_coeff', b3 * b5 == uv)
    e.check('pullback_composition_K_coeff', b3 * c5 + c3 * r5 == v + Q35(1))

    # Exact collapse of tangent derivative + degree-5 pullback to 5390 * ixMixed
    ke_lhs = -Fraction(1029, 64) * (u1 * r5 + u2 * b5)
    kk_lhs = Fraction(2989, 2) * r5 - Fraction(1029, 64) * (
        -u1 * (Q35(1) - m0) * r5 + u2 * (-c5 - (Q35(1) - s0) * r5)
    )
    e.check('ix_response_KE_exact', ke_lhs == 5390 * 4 * uv)
    e.check('ix_response_KK_exact', kk_lhs == -5390 * 4 * (uv + v + Q35(1)) / 2)

    # ---- 5. High-precision partial sums & endpoint Laplace asymptotics ---
    pi_d = decimal_pi()
    pi_32 = pi_d * pi_d.sqrt()
    target_d = Decimal(5390) / pi_d
    m0_d = m0.to_decimal(s3_d, s5_d)
    s0_d = s0.to_decimal(s3_d, s5_d)

    e.emit(
        'target_val_10',
        target_d,
        tex=f'{target_d:.10f}',
        note='5390 / pi to 10 decimal places (full 70-digit Decimal raw value)',
    )
    e.emit(
        'm0_dec',
        m0_d,
        tex=f'{m0_d:.8f}',
        note='m_0 numeric value (full 70-digit Decimal raw value)',
    )
    e.emit(
        's0_dec',
        s0_d,
        tex=f'{s0_d:.8f}',
        note='s_0 numeric value (full 70-digit Decimal raw value)',
    )

    partial = Decimal(0)
    pow3136 = 1
    milestones = (0, 1, 2, 5, 10, 20, 40, 80, 120)
    conv_rows = []
    err_120 = None
    term_ratio_120 = None
    tail_ratio_120 = None
    ratio_25_49 = Decimal(25) / Decimal(49)
    for k in range(k_max + 1):
        term_num = (4290 * k + 367) * math.comb(2 * k, k) * t14[k] * t17[k]
        term_d = Decimal(term_num) / Decimal(pow3136)
        partial += term_d
        if k in milestones:
            err = abs(target_d - partial)
            neg_log10_err = -err.ln() / ln10
            if k == 0:
                ratio_cell = r'\text{---}'
            else:
                geom_k = ratio_25_49 ** k
                inv_sqrt_k = Decimal(1) / Decimal(k).sqrt()
                asymp_term = (Decimal(10725) / pi_32) * inv_sqrt_k * geom_k
                asymp_tail = (Decimal(89375) / (Decimal(8) * pi_32)) * inv_sqrt_k * geom_k
                tail_ratio = err / asymp_tail
                ratio_cell = f'{tail_ratio:.4f}'
                if k == 120:
                    err_120 = err
                    term_ratio_120 = term_d / asymp_term
                    tail_ratio_120 = tail_ratio
            conv_rows.append(
                f'${k}$ & ${partial:.12f}$ & ${sci_tex(err)}$ & ${neg_log10_err:.2f}$ & ${ratio_cell}$'
            )
        pow3136 *= 3136

    assert err_120 is not None and term_ratio_120 is not None and tail_ratio_120 is not None
    e.check('partial_sum_120_error_lt_1e32', err_120 < Decimal('1e-32'))
    e.check(
        'laplace_asymptotic_accuracy',
        abs(term_ratio_120 - Decimal(1)) < Decimal('0.01')
        and abs(tail_ratio_120 - Decimal(1)) < Decimal('0.01'),
    )
    e.emit(
        'err_120_sci',
        err_120,
        tex=sci_tex(err_120),
        note='|S_120 - 5390/pi| in scientific notation (full Decimal raw value)',
    )
    e.emit(
        'asymp_term_ratio_120',
        term_ratio_120,
        tex=f'{term_ratio_120:.4f}',
        note='term(120) / (10725 * pi^(-3/2) * 120^(-1/2) * (25/49)^120)',
    )
    e.emit(
        'asymp_tail_ratio_120',
        tail_ratio_120,
        tex=f'{tail_ratio_120:.4f}',
        note='|S_120 - 5390/pi| / ((89375/8) * pi^(-3/2) * 120^(-1/2) * (25/49)^120)',
    )
    e.emit_table('conv_table', ' \\\\\n'.join(conv_rows) + ' \\\\')

    # Small trinomial table (k = 0..5)
    trinom_rows = []
    for k in range(6):
        c2k = math.comb(2 * k, k)
        trinom_rows.append(
            f'${k}$ & ${c2k:,}$ & ${t14[k]:,}$ & ${t17[k]:,}$'.replace(',', '{,}')
        )
    e.emit_table('trinom_table', ' \\\\\n'.join(trinom_rows) + ' \\\\')

    # ---- 6. Independent quadrature checks (q-evenness, K*K, period ladder)
    i_zero = pencil_quad(0.5, 0.125, 0.0)
    i_pos = pencil_quad(0.5, 0.125, 0.05)
    i_neg = pencil_quad(0.5, 0.125, -0.05)
    m0_f = float(m0_d)
    s0_f = float(s0_d)
    km0 = ellip_k(m0_f)
    km0c = ellip_k(1.0 - m0_f)
    ks0 = ellip_k(s0_f)
    ks0c = ellip_k(1.0 - s0_f)
    kk_val = 2.0 * km0 * ks0
    m0_ratio = km0c / km0
    s0_ratio = ks0c / ks0
    e.check('quad_q_evenness', abs(i_pos - i_neg) < 1e-12)
    e.check('quad_spherical_kk_slice', abs(i_zero - kk_val) < 1e-10)
    e.check(
        'quad_singular_modulus_ladder',
        abs(m0_ratio - math.sqrt(15.0)) < 1e-11
        and abs(s0_ratio - math.sqrt(0.6)) < 1e-11,
    )
    i_zero_d = Decimal(repr(i_zero))
    i_pos_d = Decimal(repr(i_pos))
    m0_ratio_d = Decimal(repr(m0_ratio))
    s0_ratio_d = Decimal(repr(s0_ratio))
    e.emit(
        'i_slice_val',
        i_zero_d,
        tex=f'{i_zero_d:.6f}',
        note='I(1/2, 1/8, 0) = 2 K(m_0) K(s_0)',
    )
    e.emit(
        'i_q05_val',
        i_pos_d,
        tex=f'{i_pos_d:.6f}',
        note='I(1/2, 1/8, +-0.05) confirming q-evenness',
    )
    e.emit(
        'm0_period_ratio',
        m0_ratio_d,
        tex=f'{m0_ratio_d:.6f}',
        note='Quadrature K(1 - m_0) / K(m_0) matching sqrt(15)',
    )
    e.emit(
        's0_period_ratio',
        s0_ratio_d,
        tex=f'{s0_ratio_d:.6f}',
        note='Quadrature K(1 - s_0) / K(s_0) matching sqrt(3/5)',
    )

    # Verify every formatted Decimal display matches its stored raw value
    raw_ok = (
        f'{Decimal(e.values["target_val_10"]["raw"]):.10f}' == e.values['target_val_10']['tex']
        and f'{Decimal(e.values["m0_dec"]["raw"]):.8f}' == e.values['m0_dec']['tex']
        and f'{Decimal(e.values["s0_dec"]["raw"]):.8f}' == e.values['s0_dec']['tex']
        and f'{Decimal(e.values["digits_per_term"]["raw"]):.3f}' == e.values['digits_per_term']['tex']
        and sci_tex(Decimal(e.values['err_120_sci']['raw'])) == e.values['err_120_sci']['tex']
        and sci_tex(Decimal(e.values['res5_sci']['raw'])) == e.values['res5_sci']['tex']
        and f'{Decimal(e.values["res3_dec"]["raw"]):.4f}' == e.values['res3_dec']['tex']
        and f'{Decimal(e.values["asymp_term_ratio_120"]["raw"]):.4f}' == e.values['asymp_term_ratio_120']['tex']
        and f'{Decimal(e.values["asymp_tail_ratio_120"]["raw"]):.4f}' == e.values['asymp_tail_ratio_120']['tex']
        and f'{Decimal(e.values["i_slice_val"]["raw"]):.6f}' == e.values['i_slice_val']['tex']
        and f'{Decimal(e.values["i_q05_val"]["raw"]):.6f}' == e.values['i_q05_val']['tex']
        and f'{Decimal(e.values["m0_period_ratio"]["raw"]):.6f}' == e.values['m0_period_ratio']['tex']
        and f'{Decimal(e.values["s0_period_ratio"]["raw"]):.6f}' == e.values['s0_period_ratio']['tex']
    )
    e.check('emitted_raw_reproduces_tex', raw_ok)
    e.emit('num_checks', len(e.checks), note='total hermetic assertions passed by compute.py')

    e.save()


if __name__ == '__main__':
    main()
