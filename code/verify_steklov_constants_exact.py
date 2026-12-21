#!/usr/bin/env python3
"""
Exact-Rational Verifier (ZERO floats, fractions.Fraction ONLY).

Verifies:
1. Exact dimensional constants and sharp two-sided Steklov enclosures on Euclidean
   balls B^d for d = 3..20 (n = d - 1 = 2..19):
   - W_St(B^d, sigma) / sigma^n = 2 / n!
   - C_2(B^d) = n(n - 1) / n!
   - J(S^n) = n / n!
   - Interior enclosure [C_2 - J, C_2 + J] = [n(n - 2) / n!, n^2 / n!]
   - Exterior enclosure [-C_2 - J, -C_2 + J] = [-n^2 / n!, -n(n - 2) / n!]
   - Sharp d = 3 vs d >= 4 sign dichotomy.
2. Exact harmonic-polynomial telescoping sums and all-sigma ball Polya identities
   for d = 3..12 and m = 0..50:
   - sum_{k=0}^m dim H_k(R^d) = binom(m+n, n) + binom(m+n-1, n)
                              = (2m + n) / n! * prod_{j=1}^{n-1} (m + j)
                              >= 2 / n! * (m + 1)^n  (strict for d >= 4)
   - sum_{k=0}^{m-n+1} dim H_k(R^d) = binom(m+1, n) + binom(m, n)
                                    = (2m + 2 - n) / n! * prod_{j=0}^{n-2} (m - j)
                                    <= 2 / n! * m^n  (equality at d = 3, strict for d >= 4)
   - Exact polynomial coefficients of m^n and m^(n-1) in both interior and exterior sums.
3. Exact d = 2 failure on the unit disk B^2:
   N_St(B^2, m + 3/4) = 2m + 1 < 2m + 3/2 = W_St(B^2, m + 3/4).
4. Exact rational Fenchel-Liouville ratio algebra and 4D peanut waist curvatures:
   - eps = 7/10: r(pi/2) = 13/20, kappa_1(pi/2) = -580/169, kappa_2(pi/2) = 20/13,
                 H(pi/2) = -20/169 < 0 (non-convex AND non-mean-convex!).
   - eps = 1:    r(pi/2) = 1/2,   kappa_1(pi/2) = -10,      kappa_2(pi/2) = 2,
                 H(pi/2) = -2 < 0.
"""

from fractions import Fraction
import math


def binom(a: int, b: int) -> int:
    if b < 0 or a < b:
        return 0
    return math.comb(a, b)


def dim_harm(k: int, d: int) -> int:
    """Dimension of harmonic homogeneous polynomials of degree k in R^d (n = d - 1)."""
    n = d - 1
    return binom(k + n, n) - binom(k + n - 2, n)


def poly_mul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    L = max(len(p), len(q))
    out = [Fraction(0)] * L
    for i, a in enumerate(p):
        out[i] += a
    for i, b in enumerate(q):
        out[i] += b
    return out


def verify_dimensional_constants() -> None:
    for d in range(3, 21):
        n = d - 1
        n_fact = math.factorial(n)
        w_coeff = Fraction(2, n_fact)
        c2 = Fraction(n * (n - 1), n_fact)
        j_val = Fraction(n, n_fact)

        # Fenchel-Liouville convex identity on B^d: J = C_2 / (n - 1)
        assert j_val == c2 / Fraction(n - 1), f"Fenchel ratio failed at d={d}"

        int_lo = c2 - j_val
        int_hi = c2 + j_val
        ext_lo = -c2 - j_val
        ext_hi = -c2 + j_val

        assert int_lo == Fraction(n * (n - 2), n_fact)
        assert int_hi == Fraction(n * n, n_fact)
        assert ext_lo == Fraction(-n * n, n_fact)
        assert ext_hi == Fraction(-n * (n - 2), n_fact)
        assert int_lo == Fraction(d - 3, math.factorial(d - 2))
        assert int_hi == Fraction(d - 1, math.factorial(d - 2))

        if d == 3:
            assert int_lo == 0 and ext_hi == 0
            assert int_hi == 2 and ext_lo == -2
        else:
            assert int_lo > 0
            assert ext_hi < 0

        # Exact polynomial expansion of binom(m+n, n) + binom(m+n-1, n)
        p1 = [Fraction(1)]
        for j in range(1, n + 1):
            p1 = poly_mul(p1, [Fraction(j), Fraction(1)])
        p2 = [Fraction(1)]
        for j in range(0, n):
            p2 = poly_mul(p2, [Fraction(j), Fraction(1)])
        p_int = [c / n_fact for c in poly_add(p1, p2)]
        assert p_int[n] == w_coeff, f"leading interior coeff mismatch d={d}"
        assert p_int[n - 1] == int_hi, f"subleading interior coeff mismatch d={d}"
        # Shifting m = sigma - f gives subleading coeff int_hi - n * w_coeff * f:
        # At f = 1: int_hi - n * w_coeff = int_lo
        assert int_hi - n * w_coeff == int_lo

        # Exact polynomial expansion of exterior binom(m+1, n) + binom(m, n)
        q1 = [Fraction(1)]
        for j in range(0, n):
            q1 = poly_mul(q1, [Fraction(1 - j), Fraction(1)])
        q2 = [Fraction(1)]
        for j in range(0, n):
            q2 = poly_mul(q2, [Fraction(-j), Fraction(1)])
        p_ext = [c / n_fact for c in poly_add(q1, q2)]
        assert p_ext[n] == w_coeff, f"leading exterior coeff mismatch d={d}"
        assert p_ext[n - 1] == ext_hi, f"subleading exterior coeff mismatch d={d}"
        assert ext_hi - n * w_coeff == ext_lo

    print("PASS 1/4: Exact dimensional constants & polynomial expansions verified for d = 3..20.")


def verify_ball_telescoping_and_all_sigma() -> None:
    for d in range(3, 13):
        n = d - 1
        n_fact = math.factorial(n)
        for m in range(0, 51):
            # Interior telescoping sum
            s_int = sum(dim_harm(k, d) for k in range(m + 1))
            binom_int = binom(m + n, n) + binom(m + n - 1, n)
            prod_int = Fraction(2 * m + n, n_fact)
            for j in range(1, n):
                prod_int *= Fraction(m + j, 1)
            assert Fraction(s_int, 1) == Fraction(binom_int, 1) == prod_int

            # All-sigma interior ball Polya: N_int(m) >= 2/n! * (m + 1)^n
            w_m1 = Fraction(2 * ((m + 1) ** n), n_fact)
            if d == 3:
                assert prod_int == w_m1  # (m+1)^2 == (m+1)^2, so > sigma^2 for all sigma in [m, m+1)
            else:
                assert prod_int > w_m1

            # Exterior telescoping sum (eigenvalues k + n - 1 <= m => 0 <= k <= m - n + 1)
            if m < n - 1:
                s_ext = 0
                binom_ext = 0
            else:
                s_ext = sum(dim_harm(k, d) for k in range(m - n + 2))
                binom_ext = binom(m + 1, n) + binom(m, n)
                prod_ext = Fraction(2 * m + 2 - n, n_fact)
                for j in range(0, n - 1):
                    prod_ext *= Fraction(m - j, 1)
                assert Fraction(s_ext, 1) == Fraction(binom_ext, 1) == prod_ext

            w_m = Fraction(2 * (m ** n), n_fact)
            if d == 3:
                assert Fraction(s_ext, 1) == w_m  # exact equality m^2 = m^2 at every integer m!
            else:
                if m == 0:
                    assert Fraction(s_ext, 1) == w_m == 0
                else:
                    assert Fraction(s_ext, 1) < w_m

    print("PASS 2/4: Exact telescoping sums & all-sigma ball bounds verified for d = 3..12, m = 0..50.")


def verify_d2_failure() -> None:
    # On unit disk B^2: W_St(B^2, sigma) = 2 * sigma; N_St(B^2, sigma) = 2*floor(sigma) + 1.
    for m in range(0, 100):
        sigma = Fraction(m, 1) + Fraction(3, 4)
        n_st = Fraction(2 * m + 1, 1)
        w_st = 2 * sigma
        assert n_st - w_st == Fraction(-1, 2) < 0
    print("PASS 3/4: Exact d = 2 disk failure verified for m = 0..99 (N_St - W_St = -1/2 at m + 3/4).")


def verify_peanut_waist_exact() -> None:
    # For r(theta) = 1 + eps * P_2(cos theta), at theta = pi/2:
    # r = 1 - eps/2, r' = 0, r'' = 3*eps
    # k1 = (r - r'') / r^2 = (1 - 7*eps/2) / (1 - eps/2)^2
    # k2 = 1 / r = 1 / (1 - eps/2)
    # H = (k1 + 2*k2) / 3
    cases = [
        (Fraction(0, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)),
        (Fraction(4, 10), Fraction(-5, 8), Fraction(5, 4), Fraction(5, 8)),
        (Fraction(6, 10), Fraction(-110, 49), Fraction(10, 7), Fraction(10, 49)),
        (Fraction(7, 10), Fraction(-580, 169), Fraction(20, 13), Fraction(-20, 169)),
        (Fraction(1, 1), Fraction(-10, 1), Fraction(2, 1), Fraction(-2, 1)),
    ]
    for eps, exp_k1, exp_k2, exp_h in cases:
        r = 1 - eps / 2
        rpp = 3 * eps
        k1 = (r - rpp) / (r * r)
        k2 = Fraction(1, 1) / r
        h = (k1 + 2 * k2) / 3
        assert k1 == exp_k1, f"eps={eps}: k1={k1} != {exp_k1}"
        assert k2 == exp_k2, f"eps={eps}: k2={k2} != {exp_k2}"
        assert h == exp_h, f"eps={eps}: H={h} != {exp_h}"
    # Confirm eps = 7/10 and eps = 1 have strictly negative mean curvature at the waist!
    assert Fraction(-20, 169) < 0
    assert Fraction(-2, 1) < 0
    print("PASS 4/4: Exact rational 4D peanut waist curvatures verified (all five cases eps = 0, 4/10, 6/10, 7/10, 1; eps=7/10: k1=-580/169, H=-20/169 < 0).")


if __name__ == "__main__":
    verify_dimensional_constants()
    verify_ball_telescoping_and_all_sigma()
    verify_d2_failure()
    verify_peanut_waist_exact()
    print("ALL EXACT-RATIONAL CHECKS PASSED.")
