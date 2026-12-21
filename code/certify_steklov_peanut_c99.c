/*
 * Standalone Zero-libm, Zero-FMA C99 Outward-Rounded Interval Certifier
 * for Unconditional Strict Asymptotic Steklov Polya via Fenchel-Liouville Curvature Duality.
 *
 * Certifies in outward-rounded IEEE-754 binary64 interval arithmetic (pure +, -, *, /
 * with IEEE-754 bit-stepping next_down/next_up, sound in ALL four IEEE-754 rounding modes,
 * ZERO libm calls, ZERO FMA instructions, ZERO transcendentals from libm):
 *
 *   Part 1: Non-convex 4D axisymmetric peanuts r(theta) = 1 + eps * P_2(cos theta)
 *           for eps in {0.0, 0.4, 0.6, 0.7, 1.0}:
 *           - Rigorous waist principal curvatures kappa_1(pi/2), kappa_2(pi/2), H(pi/2)
 *             (certifying eps = 0.7 has kappa_min < -3.43 and H_min < -0.11, i.e. not even
 *             mean-convex, and eps = 1.0 has kappa_min < -9.99 and H_min < -1.99);
 *           - Rigorous 1D outward-rounded Riemann enclosure on t = cos(theta) in [0, 1]
 *             of int H dS and int Phi dS (handling inflection-crossing subintervals via
 *             explicit two-branch interval hull);
 *           - Rigorous certification of Theorem 3 ratio R(eps) = 2 * int H dS / int Phi dS > 1
 *             (R(0.7).lo > 1.89 > 1 and R(1.0).lo > 1.88 > 1).
 *
 *   Part 2: Exact ball Steklov asymptotics and sharp two-sided enclosures across d = 3..10
 *           (n = d - 1 = 2..9):
 *           - Interior bounds [n(n-2)/n!, n^2/n!] and exterior bounds [-n^2/n!, -n(n-2)/n!];
 *           - Finite-sigma verification at L = 200 confirming convergence to exact bounds
 *             and strict interior Polya N_St > W_St plus exterior N_St^ext <= W_St.
 *
 *   Part 3: Oblate spheroid failure of operator comparison D_int <= D_ext at c = 1/2
 *           using pure +-* / Machin-formula pi enclosure:
 *           certifies <D_int x_3, x_3> / <D_ext x_3, x_3> > 1.115 > 1.
 *
 * Build (NO -lm):
 *   gcc -std=c99 -O2 -Wall -Wextra -Werror -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -fno-builtin certify_steklov_peanut_c99.c -o certify_o2
 *   gcc -std=c99 -O0 -Wall -Wextra -Werror -frounding-math -fno-fast-math \
 *       -ffp-contract=off -mno-fma -fno-builtin certify_steklov_peanut_c99.c -o certify_o0
 * Verify:
 *   readelf -d certify_o2 | grep NEEDED     -> libc.so.6 ONLY (libm = 0)
 *   objdump -d certify_o2 | grep -E 'v?fm(add|sub|nadd|nsub)' -> 0 matches (FMA = 0)
 *   diff -u <(./certify_o0) <(./certify_o2) -> byte-identical
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    double lo;
    double hi;
} iv_t;

static void check_finite_u64(uint64_t u, const char *ctx) {
    if (((u >> 52) & 0x7FFULL) == 0x7FFULL) {
        fprintf(stderr, "FATAL: non-finite IEEE-754 double in %s\n", ctx);
        exit(2);
    }
}

/* Strictly larger adjacent IEEE-754 binary64 value (exact bit-step, C99 strict-aliasing safe) */
static double next_up(double x) {
    if (x == 0.0) {
        uint64_t u = 1ULL; /* +2^-1074 */
        double r;
        memcpy(&r, &u, sizeof(r));
        return r;
    }
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    check_finite_u64(u, "next_up(in)");
    if (x > 0.0) {
        u += 1ULL;
    } else {
        u -= 1ULL;
    }
    check_finite_u64(u, "next_up(out)");
    double r;
    memcpy(&r, &u, sizeof(r));
    return r;
}

static double next_down(double x) {
    return -next_up(-x);
}

/* Volatile barriers prevent constant-folding/reassociation across -O0 and -O2.
 * In EVERY IEEE-754 rounding mode, the rounded result r satisfies
 * next_down(r) <= exact <= next_up(r). */
static double op_add(double a, double b) { volatile double va = a, vb = b; volatile double r = va + vb; return r; }
static double op_sub(double a, double b) { volatile double va = a, vb = b; volatile double r = va - vb; return r; }
static double op_mul(double a, double b) { volatile double va = a, vb = b; volatile double r = va * vb; return r; }
static double op_div(double a, double b) { volatile double va = a, vb = b; volatile double r = va / vb; return r; }

static double up_add(double a, double b) { return next_up(op_add(a, b)); }
static double dn_add(double a, double b) { return next_down(op_add(a, b)); }
static double up_sub(double a, double b) { return next_up(op_sub(a, b)); }
static double dn_sub(double a, double b) { return next_down(op_sub(a, b)); }
static double up_mul(double a, double b) { return next_up(op_mul(a, b)); }
static double dn_mul(double a, double b) { return next_down(op_mul(a, b)); }
static double up_div(double a, double b) { return next_up(op_div(a, b)); }
static double dn_div(double a, double b) { return next_down(op_div(a, b)); }

static iv_t iv_mk(double lo, double hi) {
    if (lo > hi) {
        fprintf(stderr, "FATAL: inverted interval [%.17g, %.17g]\n", lo, hi);
        exit(2);
    }
    iv_t r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

static iv_t iv_pt(double x) {
    return iv_mk(x, x);
}

static iv_t iv_rat(double p, double q) {
    if (q <= 0.0) {
        fprintf(stderr, "FATAL: iv_rat non-positive denominator\n");
        exit(2);
    }
    return iv_mk(dn_div(p, q), up_div(p, q));
}

static iv_t iv_add(iv_t a, iv_t b) {
    return iv_mk(dn_add(a.lo, b.lo), up_add(a.hi, b.hi));
}

static iv_t iv_sub(iv_t a, iv_t b) {
    return iv_mk(dn_sub(a.lo, b.hi), up_sub(a.hi, b.lo));
}

static iv_t iv_mul(iv_t a, iv_t b) {
    double d1 = dn_mul(a.lo, b.lo), u1 = up_mul(a.lo, b.lo);
    double d2 = dn_mul(a.lo, b.hi), u2 = up_mul(a.lo, b.hi);
    double d3 = dn_mul(a.hi, b.lo), u3 = up_mul(a.hi, b.lo);
    double d4 = dn_mul(a.hi, b.hi), u4 = up_mul(a.hi, b.hi);
    double lo = d1;
    if (d2 < lo) lo = d2;
    if (d3 < lo) lo = d3;
    if (d4 < lo) lo = d4;
    double hi = u1;
    if (u2 > hi) hi = u2;
    if (u3 > hi) hi = u3;
    if (u4 > hi) hi = u4;
    return iv_mk(lo, hi);
}

static iv_t iv_sq(iv_t a) {
    if (a.lo >= 0.0) {
        return iv_mk(dn_mul(a.lo, a.lo), up_mul(a.hi, a.hi));
    }
    if (a.hi <= 0.0) {
        return iv_mk(dn_mul(a.hi, a.hi), up_mul(a.lo, a.lo));
    }
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_mk(0.0, up_mul(m, m));
}

static iv_t iv_div(iv_t a, iv_t b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: interval division by zero [%.17g, %.17g]\n", b.lo, b.hi);
        exit(2);
    }
    iv_t inv_b = iv_mk(dn_div(1.0, b.hi), up_div(1.0, b.lo));
    return iv_mul(a, inv_b);
}

static iv_t iv_hull(iv_t a, iv_t b) {
    return iv_mk(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi);
}

/* Pure +-* / outward-rounded sqrt(x) for scalar x >= 0.
 * Post-condition verified explicitly:
 *   lo >= 0 and up_mul(lo, lo) <= x  => exact lo^2 <= x => lo <= sqrt(x)
 *   hi >= 0 and dn_mul(hi, hi) >= x  => exact hi^2 >= x => hi >= sqrt(x) */
static iv_t iv_sqrt_scalar(double x) {
    if (x < 0.0) {
        fprintf(stderr, "FATAL: iv_sqrt_scalar negative %.17g\n", x);
        exit(2);
    }
    if (x == 0.0) {
        return iv_mk(0.0, 0.0);
    }
    /* Exact power-of-4 range reduction into [0.25, 4.0] */
    double m = x;
    int shift = 0;
    while (m >= 4.0) { m = op_mul(m, 0.25); shift++; }
    while (m < 0.25) { m = op_mul(m, 4.0); shift--; }

    double y = 1.0;
    for (int it = 0; it < 16; it++) {
        y = op_mul(0.5, op_add(y, op_div(m, y)));
    }
    while (shift > 0) { y = op_mul(y, 2.0); shift--; }
    while (shift < 0) { y = op_mul(y, 0.5); shift++; }

    double lo = y;
    while (up_mul(lo, lo) > x) {
        lo = next_down(lo);
        if (lo < 0.0) { lo = 0.0; break; }
    }
    double hi = y;
    while (dn_mul(hi, hi) < x) {
        hi = next_up(hi);
    }
    return iv_mk(lo, hi);
}

static iv_t iv_sqrt(iv_t a) {
    if (a.lo < 0.0) {
        fprintf(stderr, "FATAL: iv_sqrt negative [%.17g, %.17g]\n", a.lo, a.hi);
        exit(2);
    }
    iv_t s_lo = iv_sqrt_scalar(a.lo);
    iv_t s_hi = iv_sqrt_scalar(a.hi);
    return iv_mk(s_lo.lo, s_hi.hi);
}

/* Pure +-* / outward-rounded atan(1/q) for integer q >= 2 via alternating Taylor series */
static iv_t iv_atan_inv_int(int q) {
    if (q < 2) {
        fprintf(stderr, "FATAL: iv_atan_inv_int requires q >= 2 (got %d)\n", q);
        exit(2);
    }
    iv_t inv_q = iv_rat(1.0, (double)q);
    iv_t inv_q2 = iv_sq(inv_q);
    iv_t term = inv_q;
    iv_t sum = iv_pt(0.0);
    const int K = 20;
    for (int k = 0; k < K; k++) {
        iv_t contrib = iv_div(term, iv_pt((double)(2 * k + 1)));
        if (k % 2 == 0) {
            sum = iv_add(sum, contrib);
        } else {
            sum = iv_sub(sum, contrib);
        }
        term = iv_mul(term, inv_q2);
    }
    /* Alternating series error bound: |rem| <= term / (2*K + 1) */
    iv_t rem = iv_div(term, iv_pt((double)(2 * K + 1)));
    return iv_mk(dn_sub(sum.lo, rem.hi), up_add(sum.hi, rem.hi));
}

/* Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239) */
static iv_t iv_pi_machin(void) {
    iv_t a5 = iv_atan_inv_int(5);
    iv_t a239 = iv_atan_inv_int(239);
    return iv_sub(iv_mul(iv_pt(16.0), a5), iv_mul(iv_pt(4.0), a239));
}

static void require_cert(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "CERTIFICATION FAILED: %s\n", msg);
        exit(1);
    }
}

/* Evaluate Phi(k1, k2) = (1/|S^2|) int_{S^2} |k1 cos^2 a + k2 sin^2 a| d sigma
 * for k2 > 0, with exact two-branch interval hull if k1 straddles 0. */
static iv_t eval_phi_4d(iv_t k1, iv_t k2) {
    require_cert(k2.lo > 0.0, "4D peanut kappa_2 must be strictly positive");
    iv_t three = iv_pt(3.0);
    iv_t two = iv_pt(2.0);
    iv_t four = iv_pt(4.0);

    if (k1.lo >= 0.0) {
        return iv_div(iv_add(k1, iv_mul(two, k2)), three);
    }
    if (k1.hi <= 0.0) {
        iv_t H = iv_div(iv_add(k1, iv_mul(two, k2)), three);
        iv_t k2_32 = iv_mul(k2, iv_sqrt(k2));
        iv_t denom = iv_sqrt(iv_sub(k2, k1));
        iv_t first = iv_div(iv_mul(four, k2_32), iv_mul(three, denom));
        return iv_sub(first, H);
    }
    /* Straddling inflection latitude: rigorous hull of [k1.lo, 0] and [0, k1.hi] */
    iv_t k1_neg = iv_mk(k1.lo, 0.0);
    iv_t k1_pos = iv_mk(0.0, k1.hi);
    iv_t phi_neg = eval_phi_4d(k1_neg, k2);
    iv_t phi_pos = eval_phi_4d(k1_pos, k2);
    return iv_hull(phi_neg, phi_pos);
}

/* Certify 4D peanut r(theta) = 1 + (p/q) * P_2(cos theta) on t = cos(theta) in [0, 1] */
static void certify_4d_peanut(int eps_num, int eps_den, int n_bins,
                              double req_ratio_lb, int check_nonconvex,
                              double req_k1_ub, int check_non_meanconvex,
                              double req_H_ub) {
    iv_t eps = iv_rat((double)eps_num, (double)eps_den);
    iv_t one = iv_pt(1.0);
    iv_t two = iv_pt(2.0);
    iv_t three = iv_pt(3.0);
    iv_t half = iv_pt(0.5);
    iv_t inv_n = iv_rat(1.0, (double)n_bins);

    /* Exact waist evaluation at t = 0 (theta = pi/2) */
    iv_t r0 = iv_sub(one, iv_mul(half, eps));
    iv_t rpp0 = iv_mul(three, eps);
    iv_t k1_waist = iv_div(iv_sub(r0, rpp0), iv_sq(r0));
    iv_t k2_waist = iv_div(one, r0);
    iv_t H_waist = iv_div(iv_add(k1_waist, iv_mul(two, k2_waist)), three);

    iv_t sum_H = iv_pt(0.0);
    iv_t sum_Phi = iv_pt(0.0);
    double k2_min_lo = 1e30;

    for (int i = 0; i < n_bins; i++) {
        iv_t t = iv_mk(dn_div((double)i, (double)n_bins), up_div((double)(i + 1), (double)n_bins));
        if (t.hi > 1.0) t.hi = 1.0;
        iv_t t2 = iv_sq(t);
        iv_t one_m_t2 = iv_sub(one, t2);
        if (one_m_t2.lo < 0.0) one_m_t2.lo = 0.0;

        /* r(t) = 1 + (eps/2)*(3 t^2 - 1) */
        iv_t r = iv_add(one, iv_mul(iv_mul(half, eps), iv_sub(iv_mul(three, t2), one)));
        require_cert(r.lo > 0.0, "4D peanut r(t) > 0");
        iv_t r2 = iv_sq(r);

        /* rp2 = 9 * eps^2 * t^2 * (1 - t^2) */
        iv_t rp2 = iv_mul(iv_mul(iv_pt(9.0), iv_sq(eps)), iv_mul(t2, one_m_t2));
        /* rpp = 3 * eps * (1 - 2 t^2) */
        iv_t rpp = iv_mul(iv_mul(three, eps), iv_sub(one, iv_mul(two, t2)));

        iv_t W2 = iv_add(r2, rp2);
        iv_t W = iv_sqrt(W2);
        iv_t W3 = iv_mul(W2, W);

        /* k1 = (r^2 + 2 rp2 - r*rpp) / W^3 */
        iv_t k1_num = iv_sub(iv_add(r2, iv_mul(two, rp2)), iv_mul(r, rpp));
        iv_t k1 = iv_div(k1_num, W3);

        /* k2 = (r + 3*eps*t^2) / (r * W) */
        iv_t k2 = iv_div(iv_add(r, iv_mul(iv_mul(three, eps), t2)), iv_mul(r, W));
        if (k2.lo < k2_min_lo) k2_min_lo = k2.lo;

        iv_t H = iv_div(iv_add(k1, iv_mul(two, k2)), three);
        iv_t Phi = eval_phi_4d(k1, k2);

        /* Area weight (up to 8*pi): r^2 * sqrt(1 - t^2) * W */
        iv_t jac = iv_mul(iv_mul(r2, iv_sqrt(one_m_t2)), W);

        sum_H = iv_add(sum_H, iv_mul(iv_mul(H, jac), inv_n));
        sum_Phi = iv_add(sum_Phi, iv_mul(iv_mul(Phi, jac), inv_n));
    }

    require_cert(sum_Phi.lo > 0.0, "4D peanut int Phi dS > 0");
    iv_t ratio = iv_div(iv_mul(two, sum_H), sum_Phi);

    printf("PEANUT_4D eps=%d/%d (N=%d):\n", eps_num, eps_den, n_bins);
    printf("  k1(pi/2) in [%.9f, %.9f]\n", k1_waist.lo, k1_waist.hi);
    printf("  k2(pi/2) in [%.9f, %.9f], min_k2_lo=%.9f\n", k2_waist.lo, k2_waist.hi, k2_min_lo);
    printf("  H(pi/2)  in [%.9f, %.9f]\n", H_waist.lo, H_waist.hi);
    printf("  int_H    in [%.9f, %.9f]\n", sum_H.lo, sum_H.hi);
    printf("  int_Phi  in [%.9f, %.9f]\n", sum_Phi.lo, sum_Phi.hi);
    printf("  ratio    in [%.9f, %.9f]  (required > %.4f)\n", ratio.lo, ratio.hi, req_ratio_lb);

    require_cert(ratio.lo > req_ratio_lb, "4D peanut ratio lower bound");
    if (check_nonconvex) {
        require_cert(k1_waist.hi < req_k1_ub, "4D peanut non-convex waist curvature");
    }
    if (check_non_meanconvex) {
        require_cert(H_waist.hi < req_H_ub, "4D peanut negative waist mean curvature");
    }
}

/* Exact ball Steklov verification across d = 3..10 (n = d - 1 = 2..9) */
static void certify_balls_d3_to_d10(void) {
    printf("\nBALL_ASYMPTOTICS d=3..10 (n=d-1=2..9, finite check at m=200):\n");
    const long long m = 200;
    long long fact = 1; /* (n-1)! */
    for (int d = 3; d <= 10; d++) {
        int n = d - 1;
        fact *= (long long)(n - 1); /* fact = (n-1)! */
        long long n_fact = fact * (long long)n; /* n! */

        /* Exact rational bounds in interval arithmetic:
         * C2 = (n-1)/(n-1)! = n(n-1)/n!, J = 1/(n-1)! = n/n!
         * Interior [C2 - J, C2 + J] = [n(n-2)/n!, n^2/n!]
         * Exterior [-C2 - J, -C2 + J] = [-n^2/n!, -n(n-2)/n!] */
        iv_t int_lo = iv_rat((double)(n * (n - 2)), (double)n_fact);
        iv_t int_hi = iv_rat((double)(n * n), (double)n_fact);
        iv_t ext_lo = iv_rat((double)(-n * n), (double)n_fact);
        iv_t ext_hi = iv_rat((double)(-n * (n - 2)), (double)n_fact);

        if (d >= 4) {
            require_cert(int_lo.lo > 0.0, "d>=4 ball interior lower bound > 0");
            require_cert(ext_hi.hi < 0.0, "d>=4 ball exterior upper bound < 0");
        } else {
            require_cert(int_lo.lo <= 0.0 && int_lo.hi >= 0.0, "d=3 ball interior lower bound = 0");
            require_cert(ext_hi.lo <= 0.0 && ext_hi.hi >= 0.0, "d=3 ball exterior upper bound = 0");
        }

        /* Exact integer products for N_St(B^d, m) and N_St^ext(B^d, m) in interval arithmetic:
         * N_int(m) = (2m + n)/n! * prod_{j=1}^{n-1} (m + j)
         * N_ext(m) = (2m + 2 - n)/n! * prod_{j=0}^{n-2} (m - j)
         * W(m)     = 2/n! * m^n
         * W(m+1)   = 2/n! * (m+1)^n */
        iv_t prod_int = iv_pt((double)(2 * m + n));
        iv_t prod_ext = iv_pt((double)(2 * m + 2 - n));
        iv_t pow_m = iv_pt(1.0);
        iv_t pow_m1 = iv_pt(1.0);
        iv_t pow_m_nm1 = iv_pt(1.0);
        for (int j = 1; j <= n - 1; j++) {
            prod_int = iv_mul(prod_int, iv_pt((double)(m + j)));
            prod_ext = iv_mul(prod_ext, iv_pt((double)(m - (j - 1))));
            pow_m_nm1 = iv_mul(pow_m_nm1, iv_pt((double)m));
        }
        pow_m = iv_mul(pow_m_nm1, iv_pt((double)m));
        for (int j = 0; j < n; j++) {
            pow_m1 = iv_mul(pow_m1, iv_pt((double)(m + 1)));
        }
        iv_t N_int = iv_div(prod_int, iv_pt((double)n_fact));
        iv_t N_ext = iv_div(prod_ext, iv_pt((double)n_fact));
        iv_t W_m   = iv_div(iv_mul(iv_pt(2.0), pow_m), iv_pt((double)n_fact));
        iv_t W_m1  = iv_div(iv_mul(iv_pt(2.0), pow_m1), iv_pt((double)n_fact));

        /* Check strict interior Polya N_int(m) >= W(m+1) > W(sigma) for all sigma in [m, m+1) */
        if (d >= 4) {
            require_cert(N_int.lo > W_m1.hi, "d>=4 strict N_int(m) > W(m+1)");
            require_cert(N_ext.hi < W_m.lo, "d>=4 strict N_ext(m) < W(m)");
        } else {
            /* d=3: exact N_int(m) = W(m+1) = (m+1)^2 > W(m) and N_ext(m) = W(m) = m^2 */
            require_cert(N_int.lo <= W_m1.hi && W_m1.lo <= N_int.hi, "d=3 exact N_int(m) = W(m+1)");
            require_cert(N_int.lo > W_m.hi, "d=3 strict N_int(m) > W(m)");
            require_cert(N_ext.lo <= W_m.hi && W_m.lo <= N_ext.hi, "d=3 exact N_ext(m) = W(m)");
        }

        iv_t int_quot_hi = iv_div(iv_sub(N_int, W_m), pow_m_nm1);
        iv_t ext_quot_hi = iv_div(iv_sub(N_ext, W_m), pow_m_nm1);

        printf("  d=%2d (n=%d): int_env=[%.8f, %.8f]  ext_env=[%.8f, %.8f]  m=200:(N_int-W)/m^(n-1)~%.6f  (N_ext-W)/m^(n-1)~%.6f\n",
               d, n, int_lo.lo, int_hi.hi, ext_lo.lo, ext_hi.hi,
               0.5 * (int_quot_hi.lo + int_quot_hi.hi),
               0.5 * (ext_quot_hi.lo + ext_quot_hi.hi));
    }
}

/* Certify oblate spheroid failure of D_int <= D_ext at c = 1/2 (s0 = 1/sqrt(3), arccot(s0) = pi/3):
 * ratio = (3*sqrt(3) - pi) / (pi - 3*sqrt(3)/4) > 1.115 > 1 */
static void certify_oblate_failure(void) {
    iv_t pi = iv_pi_machin();
    iv_t s3 = iv_sqrt(iv_pt(3.0));
    iv_t three_s3 = iv_mul(iv_pt(3.0), s3);
    iv_t num = iv_sub(three_s3, pi);
    iv_t den = iv_sub(pi, iv_div(three_s3, iv_pt(4.0)));
    iv_t ratio = iv_div(num, den);

    printf("\nOBLATE_SPHEROID_FAILURE (d=3, c=1/2, f=x_3):\n");
    printf("  pi_machin in [%.15f, %.15f]\n", pi.lo, pi.hi);
    printf("  <D_int f, f>/<D_ext f, f> in [%.15f, %.15f]  (required > 1.115 > 1)\n",
           ratio.lo, ratio.hi);

    require_cert(ratio.lo > 1.115, "oblate spheroid c=1/2 ratio > 1.115 > 1");
}

int main(void) {
    printf("=== STEKLOV POLYA: ZERO-LIBM ZERO-FMA C99 INTERVAL CERTIFIER ===\n");
    certify_4d_peanut(0, 10, 4096, 1.990, 0, 0.0, 0, 0.0);
    certify_4d_peanut(4, 10, 8192, 1.970, 1, -0.62, 0, 0.0);
    certify_4d_peanut(6, 10, 8192, 1.905, 1, -2.24, 0, 0.0);
    certify_4d_peanut(7, 10, 16384, 1.890, 1, -3.43, 1, -0.11);
    certify_4d_peanut(10, 10, 16384, 1.880, 1, -9.99, 1, -1.99);
    certify_balls_d3_to_d10();
    certify_oblate_failure();
    printf("\nALL CERTIFICATES PASSED.\n");
    return 0;
}
