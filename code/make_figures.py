#!/usr/bin/env python3
"""Deterministic figure generator for the Steklov Polya paper and its companion introduction.

Every number plotted is parsed from results/certify_steklov_peanut_c99.txt (the C99 interval
certifier output) or computed from the closed formulas stated in the paper. Output: vector PDF
and 200-DPI PNG in figures/ and intro/figures/.
"""
from pathlib import Path
import math
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
RES = ROOT / "results" / "certify_steklov_peanut_c99.txt"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif", "font.size": 10.0, "axes.titlesize": 10.4, "axes.labelsize": 10.0,
    "xtick.labelsize": 9.5, "ytick.labelsize": 9.5, "legend.fontsize": 9.2,
    "axes.linewidth": 0.85, "grid.linewidth": 0.45, "grid.alpha": 0.35,
    "pdf.fonttype": 42, "ps.fonttype": 42, "mathtext.fontset": "cm",
    "figure.dpi": 100, "savefig.dpi": 200,
})
NAVY, TEAL, CRIMSON, AMBER, SLATE = "#1B365D", "#0E7C7B", "#B83A4B", "#D97706", "#64748B"


def save(fig, path, **kw):
    fig.savefig(path.with_suffix(".pdf"), **kw)
    fig.savefig(path.with_suffix(".png"), dpi=200, **kw)
    plt.close(fig)


def parse_certs():
    txt = RES.read_text()
    peanuts = {}
    for m in re.finditer(r"PEANUT_4D eps=(\d+)/10.*?\n(?:.*\n){5}\s+ratio\s+in \[([-\d.]+), ([-\d.]+)\]", txt):
        peanuts[int(m.group(1)) / 10.0] = (float(m.group(2)), float(m.group(3)))
    balls = {}
    for m in re.finditer(r"d=\s*(\d+) \(n=\d+\): int_env=\[([-\d.]+), ([-\d.]+)\]\s+ext_env=\[([-\d.]+), ([-\d.]+)\]\s+"
                         r"m=200:\(N_int-W\)/m\^\(n-1\)~([-\d.]+)\s+\(N_ext-W\)/m\^\(n-1\)~([-\d.]+)", txt):
        d = int(m.group(1))
        balls[d] = tuple(float(m.group(i)) for i in range(2, 8))
    return peanuts, balls


PEANUTS, BALLS = parse_certs()
assert len(PEANUTS) == 5 and len(BALLS) == 8


def peanut_xy(eps, n=720):
    th = np.linspace(0, np.pi, n)
    r = 1 + eps * 0.5 * (3 * np.cos(th) ** 2 - 1)
    return r * np.sin(th), r * np.cos(th)


def fig1_duality_and_peanut():
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.15, 3.05), gridspec_kw={"width_ratios": [1, 1]})
    # Panel (a): schematic of closed geodesic on M with curvature vectors
    t = np.linspace(0, 2 * np.pi, 400)
    a.plot(1.45 * np.cos(t), 1.0 * np.sin(t), color=NAVY, lw=1.6)
    a.text(0, 0.0, "$M=\\partial\\Omega$", ha="center", va="center", color=NAVY, fontsize=10)
    u = np.linspace(0, 2 * np.pi, 400)
    a.plot(1.15 * np.cos(u), 0.62 * np.sin(u) + 0.0, color=CRIMSON, lw=1.2, ls="--")
    for ph in np.linspace(0.3, 2 * np.pi - 0.3, 7):
        x, y = 1.15 * np.cos(ph), 0.62 * np.sin(ph)
        nx, ny = -0.62 * np.cos(ph) * 0.0 + -np.cos(ph) * 0.62, -np.sin(ph) * 1.15
        nn = math.hypot(nx, ny)
        a.annotate("", xy=(x - 0.28 * nx / nn * -1, y + 0.0), xytext=(x, y), arrowprops=dict(arrowstyle="-", lw=0))
    a.text(0.0, 1.38, "closed geodesic $\\gamma$, period $\\tau$", ha="center", color=CRIMSON, fontsize=9.5)
    a.text(0.0, -1.55, "Fenchel: total curvature of a closed\ncurve in $\\mathbb{R}^d$ is at least $2\\pi$,\n"
           "so $2\\pi/\\tau \\leq$ mean of $|\\mathrm{II}(\\dot\\gamma,\\dot\\gamma)|$", ha="center", va="top", fontsize=9)
    a.set_xlim(-1.9, 1.9)
    a.set_ylim(-2.9, 1.7)
    a.set_aspect("equal")
    a.axis("off")
    a.set_title("(a) duality mechanism", fontsize=10)
    # Panel (b): peanut cross-sections
    for eps, col, lab in ((0.7, CRIMSON, "$\\varepsilon=7/10$"), (1.0, NAVY, "$\\varepsilon=1$")):
        x, z = peanut_xy(eps)
        b.plot(x, z, color=col, lw=1.5, label=lab)
        b.plot(-x, z, color=col, lw=1.5)
    b.axhline(0, color=SLATE, lw=0.6, ls=":")
    r7 = 1 - 0.35
    b.annotate("waist $\\theta=\\pi/2$:\n$\\kappa_{\\min}=-580/169$,\n$H_{\\min}=-20/169<0$\nratio $\\in[%.4f,%.4f]$" % PEANUTS[0.7],
               xy=(r7, 0), xytext=(1.25, -0.3), fontsize=8.0, arrowprops=dict(arrowstyle="->", lw=0.7), ha="left", va="top")
    b.set_aspect("equal")
    b.set_xlim(-1.5, 4.1)
    b.set_ylim(-2.0, 2.4)
    b.legend(loc="upper right", frameon=False, handlelength=1.4)
    b.set_xlabel("$\\rho$ (cross-section of $\\mathbb{R}^4$)")
    b.set_ylabel("$x_4$")
    b.set_title("(b) peanut $r=1+\\varepsilon P_2(\\cos\\theta)$", fontsize=10)
    fig.tight_layout()
    save(fig, FIG_DIR / "fig1_duality_and_peanut")


def fig2_margins():
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.15, 3.0))
    ds = sorted(BALLS)
    for d in ds:
        lo, hi, elo, ehi, fi, fe = BALLS[d]
        sc = math.factorial(d - 2)
        a.vlines(d, lo * sc, hi * sc, color=TEAL, lw=5, alpha=0.45)
        a.vlines(d, elo * sc, ehi * sc, color=AMBER, lw=5, alpha=0.45)
        a.plot(d, fi * sc, "o", color=NAVY, ms=4)
        a.plot(d, fe * sc, "s", color=CRIMSON, ms=4)
    a.axhline(0, color=SLATE, lw=0.7)
    a.plot([], [], color=TEAL, lw=5, alpha=0.45, label="interior enclosure")
    a.plot([], [], color=AMBER, lw=5, alpha=0.45, label="exterior enclosure")
    a.plot([], [], "o", color=NAVY, ms=4, label="interior, $m=200$")
    a.plot([], [], "s", color=CRIMSON, ms=4, label="exterior, $m=200$")
    a.set_xlabel("dimension $d$")
    a.set_ylabel("$(d-2)!\\,(N-W)/m^{d-2}$")
    a.set_xticks(ds)
    a.set_ylim(-11, 17)
    a.legend(frameon=False, loc="upper left", fontsize=7.6, ncol=2, columnspacing=0.8, handlelength=1.2)
    a.set_title("(a) unit balls, $d=3,\\ldots,10$", fontsize=10)
    a.grid(True)
    # panel (b): certified peanut ratios, plus oblate-spheroid ratio curve
    eps = sorted(PEANUTS)
    for e in eps:
        lo, hi = PEANUTS[e]
        b.vlines(e, lo, hi, color=NAVY, lw=4)
    b.plot(eps, [sum(PEANUTS[e]) / 2 for e in eps], "o-", color=NAVY, ms=3, lw=0.8)
    b.axhline(1.0, color=CRIMSON, lw=1.0, ls="--")
    b.text(0.02, 1.03, "threshold $1$", color=CRIMSON, fontsize=9)
    b.set_ylim(0.9, 2.15)
    b.set_xlabel("peanut parameter $\\varepsilon$")
    b.set_ylabel("certified ratio $R(\\varepsilon)$")
    b.set_title("(b) four-dimensional peanuts", fontsize=10)
    b.grid(True)
    fig.tight_layout()
    save(fig, FIG_DIR / "fig2_ball_and_peanut_margins")


def intro_fig1_disk_vs_ball():
    s = np.linspace(0.0, 6.0, 4000)
    disk = (2 * np.floor(s) + 1) - 2 * s
    ball = ((np.floor(s) + 1) ** 2 - s ** 2) / np.maximum(s, 1e-9)
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.15, 2.7))
    a.plot(s, disk, color=CRIMSON, lw=1.3)
    a.axhline(0, color=SLATE, lw=0.7)
    a.set_xlabel("$\\sigma$")
    a.set_ylabel("$N-W$")
    a.set_title("(a) unit disk, $d=2$", fontsize=10)
    a.grid(True)
    m = s > 0.3
    b.plot(s[m], ball[m], color=TEAL, lw=1.3)
    b.axhline(0, color=SLATE, lw=0.7)
    b.set_xlabel("$\\sigma$")
    b.set_ylabel("$(N-W)/\\sigma$")
    b.set_title("(b) unit ball, $d=3$", fontsize=10)
    b.grid(True)
    fig.tight_layout()
    save(fig, INTRO_FIG_DIR / "intro_fig1_disk_vs_ball")


def intro_fig2_peanut_ratio():
    fig, (a, b) = plt.subplots(1, 2, figsize=(6.15, 2.9), gridspec_kw={"width_ratios": [1, 1.1]})
    for eps, col in ((0.0, SLATE), (0.7, CRIMSON), (1.0, NAVY)):
        x, z = peanut_xy(eps)
        a.plot(x, z, color=col, lw=1.4, label="$\\varepsilon=%g$" % eps)
        a.plot(-x, z, color=col, lw=1.4)
    a.set_aspect("equal")
    a.legend(frameon=False, fontsize=8.2, loc="upper right")
    a.set_xlim(-2.9, 2.9)
    a.set_title("(a) profiles of the peanut", fontsize=10)
    a.set_xlabel("$\\rho$")
    a.set_ylabel("$x_4$")
    eps = sorted(PEANUTS)
    for e in eps:
        b.vlines(e, *PEANUTS[e], color=NAVY, lw=4)
    b.axhline(1.0, color=CRIMSON, ls="--", lw=1.0)
    b.set_ylim(0.9, 2.15)
    b.set_xlabel("peanut parameter $\\varepsilon$")
    b.set_ylabel("certified ratio")
    b.set_title("(b) ratio stays above $1$", fontsize=10)
    b.grid(True)
    fig.tight_layout()
    save(fig, INTRO_FIG_DIR / "intro_fig2_peanut_ratio")


if __name__ == "__main__":
    fig1_duality_and_peanut()
    fig2_margins()
    intro_fig1_disk_vs_ball()
    intro_fig2_peanut_ratio()
    print("figures written")
