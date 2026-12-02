#!/usr/bin/env python3
"""
Standalone exact rational verifier for the unconditional explicit lower bounds
on the asymptotic rectilinear crossing number constant nu_bar^* > 277/729.

Design properties:
  - Uses Python standard library `fractions.Fraction` exclusively for all mathematical checks
    and exact integer floor truncation for all printed decimal lower bounds (never rounds up).
  - Contains zero Python assert statements so every check remains enforced under
    `PYTHONOPTIMIZE=1` and `python3 -O`.
  - Runs 6 explicit negative-control tamper tests proving every verification gate rejects
    invalid cube-root bounds, invalid Bernstein polynomials, out-of-domain cutoffs,
    tampered endpoint values, inflated totals, and wrong tail polynomial coefficients.
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass
from decimal import Decimal, ROUND_FLOOR, getcontext
from fractions import Fraction
from typing import List, Tuple

getcontext().prec = 60


class VerificationError(RuntimeError):
    """Raised whenever any mathematical or arithmetic check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def poly_mul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add(p: List[Fraction], q: List[Fraction], scale: int = 1) -> List[Fraction]:
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i, a in enumerate(p):
        res[i] += a
    for i, b in enumerate(q):
        res[i] += scale * b
    return res


def bernstein_raw_coeffs(poly: List[Fraction], u0: Fraction) -> List[Fraction]:
    """
    Exact raw coefficients c_k of alpha^k * beta^(d-k) in
        (alpha + beta)^d * poly(u0 * alpha / (alpha + beta)).
    """
    d = len(poly) - 1
    raw = [Fraction(0)] * (d + 1)
    for j in range(d + 1):
        cj = poly[j] * (u0 ** j)
        for m in range(d - j + 1):
            raw[j + m] += cj * math.comb(d - j, m)
    return raw


def format_floor_decimal(val: Fraction, digits: int = 16) -> str:
    """
    Exact floor-truncated decimal representation of non-negative Fraction `val`.
    Guarantees Fraction(printed_decimal) <= val < Fraction(printed_decimal) + 10^(-digits).
    """
    require(val >= 0, "format_floor_decimal requires non-negative input")
    scale = 10 ** digits
    scaled = (val.numerator * scale) // val.denominator
    require(
        Fraction(scaled, scale) <= val < Fraction(scaled + 1, scale),
        "floor truncation invariant violated",
    )
    int_part, frac_part = divmod(scaled, scale)
    return f"{int_part}.{frac_part:0{digits}d}"


def format_floor_sci(val: Fraction, sig_digits: int = 10) -> str:
    """Exact floor-truncated scientific notation of positive Fraction `val`."""
    require(val > 0, "format_floor_sci requires positive input")
    dec = Decimal(val.numerator) / Decimal(val.denominator)
    exp = dec.adjusted()
    mantissa = (dec.scaleb(-exp)).quantize(
        Decimal(1).scaleb(-(sig_digits - 1)), rounding=ROUND_FLOOR
    )
    return f"{mantissa}e{exp:+03d}"


def afmls_cor3_tail_coeffs() -> Tuple[Fraction, Fraction]:
    """
    Derive exact rational coefficients (c_2, c_{5/2}) of
        24 * J_A(s) = 12 * int_0^s u * (1/2 - (5/9) * u^(1/2)) du
                    = 12 * int_0^s ((1/2) * u - (5/9) * u^(3/2)) du
                    = c_2 * s^2 + c_{5/2} * s^(5/2)
    directly by exact termwise integration of the AFMLS (2012, Cor. 3) integrand.
    """
    c2 = 12 * Fraction(1, 2) / Fraction(2, 1)         # 6 / 2 = 3
    c52 = 12 * Fraction(-5, 9) / Fraction(5, 2)       # (-20/3) / (5/2) = -8/3
    return c2, c52


@dataclass(frozen=True)
class CertificateSpec:
    name: str
    c_cl: Fraction
    C_rat: Fraction
    b2: Fraction
    b3: Fraction
    p: int
    q: int
    expected_Pu0: Fraction
    expected_total: Fraction
    tail_c2: Fraction = Fraction(3, 1)
    tail_c52: Fraction = Fraction(-8, 3)


PUBLISHED_CERTS: List[CertificateSpec] = [
    CertificateSpec(
        name="Elementary CL(64)",
        c_cl=Fraction(64, 1),
        C_rat=Fraction(4, 1),
        b2=Fraction(-1, 10),
        b3=Fraction(0, 1),
        p=7,
        q=25,
        expected_Pu0=Fraction(758244235199, 1525878906250),
        expected_total=Fraction(
            7332128965316683930235109620832807402854866959680844863,
            19296469329637029599400221968608093447983264923095703125,
        ),
    ),
    CertificateSpec(
        name="Ackerman (2019) CL(29)",
        c_cl=Fraction(29, 1),
        C_rat=Fraction(9601, 3125),
        b2=Fraction(-59, 1000),
        b3=Fraction(15, 1000),
        p=11,
        q=30,
        expected_Pu0=Fraction(17468081996579910721, 35429400000000000000),
        expected_total=Fraction(
            374185971727279058653053104678664939789016144253111771332758840866230931281,
            984770902183611232881000000000000000000000000000000000000000000000000000000,
        ),
    ),
    CertificateSpec(
        name="Bungener-Kaufmann (2026, Thm 7) 1500/41209",
        c_cl=Fraction(41209, 1500),
        C_rat=Fraction(603481, 200000),
        b2=Fraction(-5691, 100000),
        b3=Fraction(143, 10000),
        p=37,
        q=99,
        expected_Pu0=Fraction(
            63512808442356917893011726133,
            128928708613255168095825600000,
        ),
        expected_total=Fraction(
            30075461678750459612657871614513315416597554643693016026411878388404599626776478113980290470709766055680787997,
            79151653434122602277006653190483722535772386680340592644448636083604581626691418745479881347584000000000000000,
        ),
    ),
    CertificateSpec(
        name="Bungener-Franz-Kaufmann-Pfister (GD 2026) 648/17689",
        c_cl=Fraction(17689, 648),
        C_rat=Fraction(3010991, 1000000),
        b2=Fraction(-1417, 25000),
        b3=Fraction(79, 5000),
        p=115,
        q=307,
        expected_Pu0=Fraction(
            4419124228482039227512741792285969,
            8971611839236504001923540761612800,
        ),
        expected_total=Fraction(
            1121609711130013729035045869727778847972149724646600196665721354061959427023176043475249603563832221175266088153970549956524226707,
            2951817119413349665532557692344340401654275809113351316538275184780869132765209025673307038099160732384832471552522906022617022464,
        ),
    ),
]


def verify_certificate(spec: CertificateSpec) -> Tuple[Fraction, Fraction]:
    """Verify every exact rational hypothesis and return (total_bound, gain_over_277_729)."""
    require(spec.p > 0 and spec.q > 0, f"{spec.name}: p and q must be positive")
    require(spec.C_rat > 0, f"{spec.name}: C_rat must be positive")
    require(
        spec.C_rat ** 3 >= spec.c_cl,
        f"{spec.name}: cube-root upper bound rejected (C_rat^3 < c_cl)",
    )

    r = Fraction(spec.p, spec.q)
    t0 = r ** 2
    u0 = r ** 4
    s0 = r ** 6

    # Must lie inside the [4/9, 1/2] interval of AFMLS (2012, Cor. 3), i.e. s0 = 1 - 2*x0 <= 1/9
    require(
        s0 <= Fraction(1, 9),
        f"{spec.name}: cutoff s0={s0} exceeds AFMLS Corollary 3 domain 1/9",
    )

    # Polynomial P(u) = 1/2 - (C_rat/8)*u + b2*u^2 + b3*u^3
    P: List[Fraction] = [Fraction(1, 2), -spec.C_rat / 8, spec.b2]
    if spec.b3 != 0:
        P.append(spec.b3)

    # 1. Verify P(u) > 0 on all [0, u0] via Bernstein coefficients of P
    raw_P = bernstein_raw_coeffs(P, u0)
    require(
        all(c > 0 for c in raw_P),
        f"{spec.name}: Bernstein positivity of P(u) rejected (min={min(raw_P)})",
    )

    # 2. Verify residual R(u) = 1/4 - (C_rat/2)*u*P(u) - 2*P(u)^2*(P(u) + u*P'(u)) >= 0 on [0, u0]
    Pu = [P[j] * (j + 1) for j in range(len(P))]
    t3 = poly_mul(poly_mul(P, P), Pu)
    t2 = [Fraction(0)] + [(-spec.C_rat / 2) * c for c in P]
    R = poly_add(poly_add([Fraction(1, 4)], t2), t3, scale=-2)
    require(
        R[0] == 0 and R[1] == 0,
        f"{spec.name}: residual must vanish to order 2 at u=0",
    )
    Q = R[2:]
    raw_Q = bernstein_raw_coeffs(Q, u0)
    require(
        all(c >= 0 for c in raw_Q),
        f"{spec.name}: Bernstein non-negativity of R(u) rejected (min={min(raw_Q)})",
    )

    # 3. Verify exact endpoint P(u0)
    Pu0 = sum(P[j] * (u0 ** j) for j in range(len(P)))
    require(
        Pu0 == spec.expected_Pu0,
        f"{spec.name}: P(u0) mismatch: computed {Pu0} != expected {spec.expected_Pu0}",
    )

    # 4. Verify exact AFMLS Corollary 3 tail: 24 * J_A(s0) = 3 * s0^2 - (8/3) * s0^(5/2)
    #    where s0 = r^6 implies s0^2 = r^12 and s0^(5/2) = r^15 (exact rational).
    req_c2, req_c52 = afmls_cor3_tail_coeffs()
    require(
        (spec.tail_c2, spec.tail_c52) == (req_c2, req_c52),
        f"{spec.name}: tail coefficients ({spec.tail_c2}, {spec.tail_c52}) != AFMLS Cor. 3 ({req_c2}, {req_c52})",
    )
    tail_24_J_A = spec.tail_c2 * (r ** 12) + spec.tail_c52 * (r ** 15)
    subsol_24_H = 24 * ((t0 ** 2) * Pu0) ** 3
    gain = subsol_24_H - tail_24_J_A
    base = Fraction(277, 729)
    total = base + gain

    require(
        gain > 0,
        f"{spec.name}: lower bound does not strictly exceed 277/729 (gain={gain})",
    )
    require(
        total == spec.expected_total,
        f"{spec.name}: exact reduced fraction mismatch",
    )
    require(total > base, f"{spec.name}: total <= 277/729")
    return total, gain


def verify_odd_central_band_instances() -> None:
    """Verify exact odd-n central-band identity (including k = -1) on non-convex sets n = 5, 7, 9, 11."""

    def orient(a: Tuple[int, int], b: Tuple[int, int], c: Tuple[int, int]) -> int:
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    def segs_cross(
        P: List[Tuple[int, int]], e1: Tuple[int, int], e2: Tuple[int, int]
    ) -> bool:
        if e1[0] in e2 or e1[1] in e2:
            return False
        a, b = P[e1[0]], P[e1[1]]
        c, d = P[e2[0]], P[e2[1]]
        return ((orient(a, b, c) > 0) != (orient(a, b, d) > 0)) and (
            (orient(c, d, a) > 0) != (orient(c, d, b) > 0)
        )

    odd_sets: List[Tuple[str, List[Tuple[int, int]]]] = [
        ("odd5", [(0, 0), (10, 1), (2, 11), (3, 3), (5, 4)]),
        ("odd7", [(8, -10), (11, -2), (-10, 5), (5, -3), (-3, 2), (-8, 8), (10, 10)]),
        ("odd9", [(6, -3), (-12, 10), (-1, -1), (2, 1), (-10, 0), (6, 5), (3, -9), (1, 4), (12, 7)]),
        (
            "odd11",
            [
                (-35, -10), (14, 15), (32, -37), (-22, 26), (29, 21), (3, 50),
                (23, 20), (43, 49), (48, 12), (46, 48), (25, 6),
            ],
        ),
    ]

    for label, P in odd_sets:
        n = len(P)
        require(n % 2 == 1, f"{label}: expected odd n")
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    require(orient(P[i], P[j], P[k]) != 0, f"{label}: collinear triple")
        m = (n - 3) // 2
        levels: List[List[Tuple[int, int]]] = [[] for _ in range(m + 1)]
        for i in range(n):
            for j in range(i + 1, n):
                pos = sum(1 for r in range(n) if r != i and r != j and orient(P[i], P[j], P[r]) > 0)
                lev = min(pos, n - 2 - pos)
                levels[lev].append((i, j))
        ecnt = [len(E) for E in levels]
        Elt = [sum(ecnt[:j]) for j in range(m + 1)]
        for k in range(-1, m + 1):
            Bk = [e for j in range(k + 1, m + 1) for e in levels[j]]
            cr = sum(
                1
                for a in range(len(Bk))
                for b in range(a + 1, len(Bk))
                if segs_cross(P, Bk[a], Bk[b])
            )
            deg = [0] * n
            for u, v in Bk:
                deg[u] += 1
                deg[v] += 1
            lhs = 8 * cr + sum(d * d for d in deg)
            rhs = sum((n - 2 * j - 2) * (8 * Elt[j] + 4 * ecnt[j]) for j in range(k + 1, m + 1))
            require(lhs == rhs, f"{label} band k={k}: lhs={lhs} != rhs={rhs}")


def run_negative_controls() -> None:
    """Verify 6 adversarial tamper cases are strictly rejected with VerificationError."""
    gd = PUBLISHED_CERTS[3]
    r = Fraction(gd.p, gd.q)
    # Build a self-consistent bogus bound using a tampered tail coefficient (-27/10 instead of -8/3)
    wrong_c2 = Fraction(3, 1)
    wrong_c52 = Fraction(-27, 10)
    wrong_tail = wrong_c2 * (r ** 12) + wrong_c52 * (r ** 15)
    wrong_total = Fraction(277, 729) + 24 * ((r ** 4) * gd.expected_Pu0) ** 3 - wrong_tail

    tampered_cases: List[Tuple[str, CertificateSpec]] = [
        (
            "NC1_cube_root_too_small",
            CertificateSpec(
                name="NC1",
                c_cl=gd.c_cl,
                C_rat=Fraction(3010990, 1000000),  # 3.010990^3 < 17689/648
                b2=gd.b2,
                b3=gd.b3,
                p=gd.p,
                q=gd.q,
                expected_Pu0=gd.expected_Pu0,
                expected_total=gd.expected_total,
            ),
        ),
        (
            "NC2_invalid_bernstein_subsolution",
            CertificateSpec(
                name="NC2",
                c_cl=gd.c_cl,
                C_rat=gd.C_rat,
                b2=Fraction(-1, 100),  # breaks R(u) >= 0 on [0, u0]
                b3=gd.b3,
                p=gd.p,
                q=gd.q,
                expected_Pu0=gd.expected_Pu0,
                expected_total=gd.expected_total,
            ),
        ),
        (
            "NC3_cutoff_outside_afmls_domain",
            CertificateSpec(
                name="NC3",
                c_cl=gd.c_cl,
                C_rat=gd.C_rat,
                b2=gd.b2,
                b3=gd.b3,
                p=3,
                q=4,  # (3/4)^6 = 729/4096 > 1/9
                expected_Pu0=gd.expected_Pu0,
                expected_total=gd.expected_total,
            ),
        ),
        (
            "NC4_tampered_endpoint_Pu0",
            CertificateSpec(
                name="NC4",
                c_cl=gd.c_cl,
                C_rat=gd.C_rat,
                b2=gd.b2,
                b3=gd.b3,
                p=gd.p,
                q=gd.q,
                expected_Pu0=gd.expected_Pu0 + Fraction(1, gd.expected_Pu0.denominator),
                expected_total=gd.expected_total,
            ),
        ),
        (
            "NC5_inflated_final_bound",
            CertificateSpec(
                name="NC5",
                c_cl=gd.c_cl,
                C_rat=gd.C_rat,
                b2=gd.b2,
                b3=gd.b3,
                p=gd.p,
                q=gd.q,
                expected_Pu0=gd.expected_Pu0,
                expected_total=gd.expected_total + Fraction(1, gd.expected_total.denominator),
            ),
        ),
        (
            "NC6_wrong_tail_coefficients",
            CertificateSpec(
                name="NC6",
                c_cl=gd.c_cl,
                C_rat=gd.C_rat,
                b2=gd.b2,
                b3=gd.b3,
                p=gd.p,
                q=gd.q,
                expected_Pu0=gd.expected_Pu0,
                expected_total=wrong_total,
                tail_c2=wrong_c2,
                tail_c52=wrong_c52,
            ),
        ),
    ]

    for tag, bad_spec in tampered_cases:
        rejected = False
        try:
            verify_certificate(bad_spec)
        except VerificationError:
            rejected = True
        require(rejected, f"NEGATIVE CONTROL DID NOT REJECT: {tag}")
        print(f"  [NEGATIVE CONTROL PASS] {tag}: rejected as expected")


def main() -> int:
    print("=== EXACT RATIONAL VERIFICATION OF UNCONDITIONAL RECTILINEAR LOWER BOUNDS ===")
    for spec in PUBLISHED_CERTS:
        total, gain = verify_certificate(spec)
        dec16 = format_floor_decimal(total, 16)
        gain_sci = format_floor_sci(gain, 10)
        print(
            f"  [PASS] {spec.name:52s} "
            f"nu_bar^* >= {dec16}...  (gain > +{gain_sci})"
        )
    verify_odd_central_band_instances()
    print("  [PASS] Odd-n central-band crossing-degree identity verified for n = 5, 7, 9, 11 (incl. k = -1)")
    print("=== RUNNING 6 NEGATIVE-CONTROL SELF-TESTS ===")
    run_negative_controls()
    print("ALL CHECKS AND NEGATIVE CONTROLS PASSED (PYTHONOPTIMIZE-IMMUNE).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
