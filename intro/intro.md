---
title: "Counting vibrations on the skin of a body: why the Steklov count beats Weyl's estimate"
description: "A plain-language companion introduction to Asymptotic Steklov Pólya Bounds for Smooth Convex Domains in Dimensions Three and Higher via Fenchel-Liouville Curvature Duality."
author: "Michaël Perreault"
date: "2026-12-21"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Steklov counting and curvature"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Asymptotic Steklov Pólya Bounds for Smooth Convex Domains in Dimensions Three and Higher via Fenchel-Liouville Curvature Duality* explains, without technical machinery, why the number of Steklov eigenvalues of a smooth convex body in three or more dimensions eventually exceeds the simple volume-style estimate of Weyl. The key idea is that a closed geodesic on the surface of the body is a closed curve in space, and a closed curve in space must bend by a total of at least a full turn. That bending is exactly what the surface correction in the count is made of. The result is asymptotic and not effective, it is exact on balls, and it extends to certain non-convex shapes in dimension four and above.

**Keywords.** Steklov eigenvalues; Pólya's conjecture; Weyl asymptotics; Dirichlet-to-Neumann operator; Fenchel's theorem; convex domains.

*Version 1.0.1, 2026-12-21. DOI: [10.5281/zenodo.25472015](https://doi.org/10.5281/zenodo.25472015). This text is licensed under CC BY 4.0.*

# From a vibrating drum to a vibrating skin {#sec.skin}

A drumhead has resonant frequencies, and Weyl showed that the number of resonances below a given level grows in proportion to the area of the drum. Pólya conjectured in 1954 [Pol54] that the simple area-proportional formula is always a lower bound or upper bound, depending on the boundary condition, for every frequency level and not only in the limit.

The Steklov problem asks a different question. Take a body $\Omega$ in $d$-dimensional space with a smooth surface $M$. Prescribe any pattern of values $f$ on the surface, fill in the interior with the unique smooth harmonic function $u$ that matches those values, and record how steeply $u$ climbs as it leaves the surface. The map from $f$ to that outward slope is the Dirichlet-to-Neumann operator. Its eigenvalues $\sigma_0 \le \sigma_1 \le \cdots$ are the Steklov eigenvalues, and $N_{\mathrm{St}}(\Omega, \sigma)$ counts how many are at most $\sigma$. The natural volume-style estimate is
$$W_{\mathrm{St}}(\Omega, \sigma) = \frac{\omega_{d-1}\,|M|}{(2\pi)^{d-1}}\,\sigma^{d-1},$$
where $|M|$ is the surface area and $\omega_{d-1}$ is the volume of the unit ball in $\mathbb{R}^{d-1}$. The Steklov version of Pólya's question is whether $N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma)$ holds, at least for large $\sigma$ [PS15, GP17, CGGS24].

# The correction term and its obstacle {#sec.obstacle}

The next term in the count is of one order lower, $\sigma^{d-2}$, and it contains a curvature part $C_2(\Omega)$ proportional to the integral of the mean curvature over the surface [PS15, Liu15]. If the correction were simply $+C_2(\Omega)\,\sigma^{d-2}$ with $C_2 > 0$ for a convex body, the Pólya inequality would follow at once for large $\sigma$.

The difficulty is that this clean two-term law is proved only when the periodic geodesics of $M$ form a set of zero measure [PS15, Liu15, GP17]. A geodesic is periodic if it closes up after some length $\tau$. On a round sphere every geodesic closes, so the hypothesis fails exactly in the most symmetric case, and for a general convex surface nobody can rule out a large periodic set. Older work of Safarov, Gureev-Safarov and Safarov-Vassiliev [Saf88, GS88, SV97] shows what survives without the hypothesis: the correction lies in a band
$$C_2(\Omega) - \mathcal{J}(M) \;\le\; \text{correction} \;\le\; C_2(\Omega) + \mathcal{J}(M),$$
where $\mathcal{J}(M)$ measures how much of the unit cotangent bundle sits on periodic geodesics, weighted by $2\pi/\tau$. The Pólya inequality needs $\mathcal{J}(M) < C_2(\Omega)$, and the periodic set is unknown.

# Closed geodesics must bend {#sec.fenchel}

Here is the trick of the paper. A closed geodesic of the surface $M$ is, seen from outside, a closed curve in $\mathbb{R}^d$. Fenchel's theorem [Fen29] says that every closed curve in space has total curvature at least $2\pi$, and Milnor [Mil50] showed that knotted curves have total curvature strictly greater than $4\pi$. For a geodesic of length $\tau$ the total curvature of the curve is the integral of its curvature along it, and on a geodesic of $M$ the curve's curvature is at least the normal curvature $|\mathrm{II}(\dot\gamma, \dot\gamma)|$ of the surface in the direction of travel. Hence
$$\frac{2\pi}{\tau} \;\le\; \text{average of } |\mathrm{II}(\dot\gamma,\dot\gamma)| \text{ along the geodesic.}$$
Because the geodesic flow preserves Liouville measure, these averages can be added up over all periodic geodesics. The unknown periodic set is thereby replaced by an explicit integral of the second fundamental form, which can be computed from the shape alone. This is the Fenchel-Liouville duality of the title.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/intro_fig1_disk_vs_ball.pdf}
\caption{(a) The unit disk, $d = 2$: the difference $N - W$ between the exact Steklov count and the Weyl term swings between $-1$ and $1$ and changes sign at every eigenvalue interval, so the inequality fails. (b) The unit ball, $d = 3$: the scaled difference $(N - W)/\sigma$ stays strictly positive for all $\sigma$. Both panels are computed from the exact counts.}
\end{figure}

Figure 1 compares the two situations for the exact ball counts. In dimension two the unit disk has $N - W$ oscillating symmetrically around zero, so the inequality fails at many levels. For balls in dimensions three and higher the exact count is above the Weyl term at every level, which is part of the main theorem.

# What is proved {#sec.results}

For a smooth bounded convex body in $\mathbb{R}^d$ with $d \ge 3$, the curvature of the surface is nonnegative, so $\mathrm{II} \ge 0$ and the Fenchel-Liouville bound gives a sharp comparison: the periodic amplitude is at most $1/(d-2)$ of the curvature coefficient $C_2$. For $d \ge 4$ this is already smaller than $C_2$, and in $d = 3$ it is strictly smaller unless the body is a ball, so the correction stays positive away from that one borderline case, where the exact ball count settles it. Four results follow.

1. **Convex bodies.** For every smooth bounded convex domain in $\mathbb{R}^d$, $d \ge 3$, the inequality $N_{\mathrm{St}} > W_{\mathrm{St}}$ holds for all $\sigma$ beyond a finite threshold $\sigma_0(\Omega)$. The threshold exists but is not computed, so the result is asymptotic and not effective.
2. **Balls are the extreme case.** The two-sided band is attained with equality on every ball, the strict inequality holds for every $\sigma \ge 0$ on balls, and in $d = 3$ the periodic amplitude equals the curvature coefficient only for balls.
3. **Non-convex shapes.** An explicit curvature criterion gives the same asymptotic inequality for some non-convex domains. In $d = 3$ the criterion can never hold for a non-convex surface, but in $d \ge 4$ it holds on a neighborhood of every convex body. Interval arithmetic certifies it for four-dimensional peanut shapes whose waist is saddle-like, including two that are not even mean-convex.
4. **The outside.** For the exterior problem the correction has the opposite sign. For convex domains in $d \ge 4$, and for convex non-balls in $d = 3$, the exterior count eventually lies strictly below the Weyl term, and on balls it never exceeds it.

The third result is the one that reaches beyond convex bodies, and Figure 2 illustrates it with the four-dimensional peanuts.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/intro_fig2_peanut_ratio.pdf}
\caption{(a) Cross-sections of the four-dimensional peanut $r(\theta) = 1 + \varepsilon P_2(\cos\theta)$ for $\varepsilon = 0$, $0.7$ and $1$, drawn in the plane of the radial coordinate $\rho$ and the axis $x_4$. (b) Certified interval enclosures of the curvature ratio for $\varepsilon \in \{0, 0.4, 0.6, 0.7, 1\}$. The criterion holds when the ratio exceeds $1$ (dashed line).}
\end{figure}

Figure 2 shows the certified ratios for the peanuts. They lie between about $1.89$ and $2.00$, well above the threshold $1$, even where the waist is strongly non-convex.

# Scope and verification {#sec.scope}

The theorems are proved on paper for smooth domains, and the following boundaries are essential. Every statement is asymptotic, with an unknown threshold $\sigma_0(\Omega)$, so no all-frequency bound is claimed for general domains. In three dimensions the curvature criterion is vacuous for non-convex shapes. In dimension two the problem is different, and the disk fails. The exact finite-$\sigma$ counts for balls are proved, but no such all-$\sigma$ statement is claimed for other shapes.

The mechanical checks are of three kinds. A standalone Lean 4 development of 28 audited algebraic statements covers the ball counting identities, the curvature constants, and the dimension-three obstruction, and it does not use Mathlib. The analytic inputs, which are the microlocal and spectral theory, are taken as hypotheses in the Lean assembly and are proved on paper only. An interval-arithmetic program in the C 1999 standard, with no external math library, certifies the peanut curvature ratios. A script in exact rational arithmetic checks the constants and telescoping identities.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to the authors of the Steklov spectral-geometry literature cited above, and to J. D. Vaaler, whose extremal functions [Vaa85] underlie the smoothing step used in the paper.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The full proofs, bibliography, interval certifier, exact rational verifier, and standalone Lean 4 formalization are in the accompanying research paper, *Asymptotic Steklov Pólya Bounds for Smooth Convex Domains in Dimensions Three and Higher via Fenchel-Liouville Curvature Duality*, with all source code, proofs, and archived logs hosted at https://github.com/mik-tf/polya-steklov-asymptotic-fenchel-liouville (an archival Zenodo DOI is assigned upon public release).

# References {#sec.refs .unnumbered}


[CGGS24] B. Colbois, A. Girouard, C. Gordon, D. Sher, "Some recent developments on the Steklov eigenvalue problem", Rev. Mat. Complut. 37 (2024), 1-161. https://doi.org/10.1007/s13163-023-00480-3

[Fen29] W. Fenchel, "Über Krümmung und Windung geschlossener Raumkurven", Math. Ann. 101 (1929), 238-252. https://doi.org/10.1007/BF01454836

[GP17] A. Girouard, I. Polterovich, "Spectral geometry of the Steklov problem", J. Spectr. Theory 7 (2017), 321-359. https://doi.org/10.4171/JST/164

[GS88] T. E. Gureev, Yu. G. Safarov, "Exact asymptotics of the spectrum of the Laplace operator on a manifold with periodic geodesics", Trudy Mat. Inst. Steklov. 179 (1988), 36-53.

[Liu15] G. Liu, "Asymptotic expansion of the trace of the heat kernel associated to the Dirichlet-to-Neumann operator", J. Differential Equations 259 (2015), 2499-2545. https://doi.org/10.1016/j.jde.2015.03.029

[Mil50] J. W. Milnor, "On the total curvature of knots", Ann. of Math. 52 (1950), 248-257. https://doi.org/10.2307/1969467

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Vol. II, Patterns of Plausible Inference, Princeton University Press, Princeton, 1954.

[PS15] I. Polterovich, D. A. Sher, "Heat invariants of the Steklov problem", J. Geom. Anal. 25 (2015), 924-950. https://doi.org/10.1007/s12220-013-9451-4

[Saf88] Yu. G. Safarov, "Asymptotics of a spectral function of a positive elliptic operator without a nontrapping condition", Funktsional. Anal. i Prilozhen. 22 (1988), no. 3, 53-65.

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2
