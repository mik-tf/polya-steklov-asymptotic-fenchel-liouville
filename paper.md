---
title: "Asymptotic Steklov Pólya Bounds for Smooth Convex Domains in Dimensions Three and Higher via Fenchel-Liouville Curvature Duality"
description: "Asymptotic, non-effective Steklov Pólya bounds for smooth bounded convex domains in dimensions three and higher, obtained by combining a periodic-bicharacteristic enclosure for the Dirichlet-to-Neumann operator with Fenchel-Liouville curvature duality, with exact ball values, a non-convex curvature criterion, an exterior dichotomy, and Lean 4 and interval certificates."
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
header_title: "Steklov Pólya via Fenchel-Liouville Duality"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $\Omega \subset \mathbb{R}^d$ ($d \ge 3$) be a bounded open domain with $C^\infty$ boundary $M := \partial\Omega$, let $N_{\mathrm{St}}(\Omega, \sigma)$ be the Steklov counting function, and let $W_{\mathrm{St}}(\Omega, \sigma) = \frac{\omega_{d-1}|M|}{(2\pi)^{d-1}}\sigma^{d-1}$ be its leading Weyl term. Known two-term Weyl laws for the Steklov problem [PS15, Liu15, GP17, CGGS24] require that the set $\Pi \subset S^*M$ of periodic unit geodesics of $M$ has Liouville measure zero. We specialize the periodic-bicharacteristic second-term enclosure of Safarov, Gureev-Safarov and Safarov-Vassiliev [Saf88, GS88, SV97] to the Dirichlet-to-Neumann operator, with an explicit Schwartz-enveloped Beurling-Selberg derivation, and then use Fenchel's total-curvature theorem along closed geodesics, averaged by Liouville invariance, to bound the periodic contribution by the extrinsic second fundamental form $\mathrm{II}$ of $M \subset \mathbb{R}^d$, with no hypothesis on $\Pi$. We obtain four results. First, every smooth bounded convex domain in $\mathbb{R}^d$, $d \ge 3$, satisfies $N_{\mathrm{St}} > W_{\mathrm{St}}$ for all $\sigma \ge \sigma_0(\Omega)$, where $\sigma_0(\Omega)$ is finite but not effective. Second, the resulting two-sided enclosures are attained with equality on every ball, the inequality $N_{\mathrm{St}} > W_{\mathrm{St}}$ holds for all $\sigma \ge 0$ on balls, and in $d = 3$ the periodic amplitude equals the curvature coefficient only for balls. Third, an explicit curvature criterion gives the same asymptotic inequality for non-convex domains; it is vacuous for non-convex domains in $d = 3$ but holds on a $C^2$-open neighborhood of every convex body in $d \ge 4$, and interval arithmetic certifies it for four-dimensional axisymmetric peanuts that are not mean-convex. Fourth, for the exterior problem every smooth convex body in $d \ge 4$ satisfies $N_{\mathrm{St}}^{\mathrm{ext}} < W_{\mathrm{St}}$ for $\sigma \ge \sigma_0^{\mathrm{ext}}$, while in $d = 3$ the ball gives only the non-strict inequality. The result fails for the unit disk in $d = 2$. A standalone zero-Mathlib Lean 4 package checks the algebraic layer, and a zero-libm C99 interval certifier and an exact-rational verifier check the numerical constants.

**Keywords.** Steklov eigenvalues; Pólya's conjecture; Weyl asymptotics; Dirichlet-to-Neumann operator; Fenchel's theorem; convex domains; Lean 4.

*Version 1.0.1, 2026-12-21. DOI: [10.5281/zenodo.25472015](https://doi.org/10.5281/zenodo.25472015). CC BY 4.0.*

# Introduction and Scope {#sec.intro}

Fix an integer $d \ge 3$, set $n := d - 1 \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with $C^\infty$ boundary $M := \partial\Omega$ (when $\Omega$ is convex it is connected and $M$ is connected). Let $\nu$ be the outward unit normal, let $g_M$ be the induced metric, and let $S_x := D\nu_x : T_xM \to T_xM$ be the shape operator. The second fundamental form and normalized mean curvature are
$$\mathrm{II}_x(v, w) := \langle S_x v, w\rangle, \qquad H(x) := \frac{1}{n}\,\mathrm{tr}\,S_x = \frac{1}{n}\sum_{i=1}^n \kappa_i(x),$$
where $\kappa_1, \dots, \kappa_n$ are the principal curvatures. With this sign convention the ball $B_R^d$ has $S = R^{-1}I$ and $H = R^{-1}$, and on a convex domain $S_x \ge 0$ everywhere. Flat boundary pieces, where $\mathrm{II} = 0$, are allowed.

Let $S^*M$ be the unit cotangent bundle of $(M, g_M)$ with Liouville measure $d\mu(x, \xi) = d\sigma_{S_x^*M}(\xi)\,dS(x)$. Write $\omega_m := \pi^{m/2}/\Gamma(\frac{m}{2} + 1)$ for the volume of the unit ball in $\mathbb{R}^m$, so that $|S^{m-1}| = m\omega_m$ and $\mu(S^*M) = n\omega_n |M|$. Let $\Phi_s$ be the geodesic flow of $(M, g_M)$, which preserves $\mu$, let $\Pi := \{z \in S^*M : \Phi_t(z) = z \text{ for some } t > 0\}$ be the set of periodic unit covectors, and let $\tau(z) \in [2\,\mathrm{inj}(M), \infty]$ be the minimal period, with $\tau = \infty$ off $\Pi$. The periodic oscillation amplitude and its curvature majorant are
$$\mathcal{J}(M) := \frac{1}{2(2\pi)^n}\int_\Pi \frac{2\pi}{\tau(z)}\,d\mu(z), \qquad \overline{\mathcal{J}}(M) := \frac{1}{2(2\pi)^n}\int_{S^*M}|\mathrm{II}_x(\xi, \xi)|\,d\mu(x, \xi).$$

The interior Steklov operator is the Dirichlet-to-Neumann (DtN) operator $\mathcal{D}_{\mathrm{int}} f := \partial_\nu u|_M$, where $u$ is the harmonic extension of $f$ to $\Omega$. It is a nonnegative self-adjoint classical elliptic pseudodifferential operator of order one with eigenvalues $0 = \sigma_0 \le \sigma_1 \le \cdots \to \infty$. For $d \ge 3$ the exterior operator $\mathcal{D}_{\mathrm{ext}} f := \partial_{\nu_{\mathrm{ext}}}u_{\mathrm{ext}}|_M$ is defined through the harmonic function $u_{\mathrm{ext}}$ on $\Omega^c := \mathbb{R}^d \setminus \overline\Omega$ with $u_{\mathrm{ext}}|_M = f$ and $u_{\mathrm{ext}} = O(|x|^{2-d})$ at infinity, where $\nu_{\mathrm{ext}} = -\nu$. It satisfies $\langle \mathcal{D}_{\mathrm{ext}}f, f\rangle = \int_{\Omega^c}|\nabla u_{\mathrm{ext}}|^2\,dx \ge 0$ and has trivial kernel when $\Omega^c$ is connected, in particular for every convex $\Omega$. The counting functions, the Weyl term and the curvature coefficient are
$$N_{\mathrm{St}}(\Omega, \sigma) := \#\{j \ge 0 : \sigma_j \le \sigma\}, \qquad N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) := \#\{j \ge 0 : \sigma_j^{\mathrm{ext}} \le \sigma\},$$
$$W_{\mathrm{St}}(\Omega, \sigma) := \frac{\omega_n|M|}{(2\pi)^n}\,\sigma^n, \qquad C_2(\Omega) := \frac{n(n-1)\,\omega_n}{2(2\pi)^n}\int_M H\,dS.$$
Equivalently $C_2(\Omega) = (n-1)\alpha_n\int_M H\,dS$ with $\alpha_n := \frac{n\omega_n}{2(2\pi)^n}$, and $\overline{\mathcal{J}}(M) = \frac{\alpha_n}{|S^{n-1}|}\int_{S^*M}|\mathrm{II}|\,d\mu$.

Pólya's conjecture [Pol54] for the Dirichlet and Neumann Laplacians compares the counting function with the Weyl term. Its Steklov analogue asks whether $N_{\mathrm{St}}(\Omega, \sigma) \ge W_{\mathrm{St}}(\Omega, \sigma)$. When $\mu(\Pi) = 0$, the Duistermaat-Guillemin theory [DG75] together with the Steklov symbol calculus [LU89, PS15, Liu15] gives the two-term law $N_{\mathrm{St}} = W_{\mathrm{St}} + C_2(\Omega)\,\sigma^{d-2} + o(\sigma^{d-2})$, which for convex domains has $C_2 > 0$ and so implies the asymptotic inequality. The hypothesis $\mu(\Pi) = 0$ fails for round spheres and other Zoll boundaries and is not known for convex bodies with flat faces or periodic belts. The aim of this paper is to remove it by replacing $\Pi$ with extrinsic curvature.

Figure 1 summarizes the mechanism and one of the non-convex examples treated in Section 5. Panel (a) shows the duality: along a closed geodesic of length $\tau$ on $M$, Fenchel's theorem bounds the mean of $|\mathrm{II}(\dot\gamma, \dot\gamma)|$ from below by $2\pi/\tau$. Panel (b) shows two cross-sections of the four-dimensional peanut family used in Theorem 3.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_duality_and_peanut.pdf}
\caption{(a) Fenchel-Liouville duality: the total curvature of a closed geodesic of $M = \partial\Omega$, regarded as a closed curve in $\mathbb{R}^d$, is at least $2\pi$, so $2\pi/\tau$ is at most the mean of $|\mathrm{II}(\dot\gamma, \dot\gamma)|$ along it. (b) Cross-sections of the axisymmetric peanuts $r(\theta) = 1 + \varepsilon P_2(\cos\theta)$ for $\varepsilon = 7/10$ and $\varepsilon = 1$, with the waist curvatures and the certified range of the curvature ratio of Theorem 3.}
\end{figure}

As Figure 1 shows, the waist of the peanut has negative principal curvature, yet the criterion of Theorem 3 still holds there because the other principal curvatures are positive and large. The remainder of the paper states the results precisely, proves them, and documents the Lean 4 and interval-arithmetic verification.

## Prior Literature and Scope Boundaries {#sec.prior-art}

The following four items separate what is known from what is new here.

1. **Symbol calculus and conditional two-term laws:** The symbol calculus of the DtN operator is due to Lee and Uhlmann [LU89] and was developed for Steklov heat invariants by Polterovich and Sher [PS15] and Liu [Liu15]. As recorded in [PS15], [GP17] and the survey [CGGS24], the two-term law $N_{\mathrm{St}} = W_{\mathrm{St}} + C_2\,\sigma^{d-2} + o(\sigma^{d-2})$ follows from [DG75] only under the hypothesis $\mu(\Pi) = 0$.
2. **Pólya framing and eigenvalue bounds:** Provenzano and Stubbe [PrSt19] proved sharp two-term bounds for Riesz means of Steklov eigenvalues, which do not give sharp counting-function lower bounds without periodic-orbit hypotheses. He and Wang [HW24] framed the comparison of the counting function with $W_{\mathrm{St}}$ as a Steklov Pólya problem and proved non-sharp upper bounds. Provenzano [Pro26] showed that uniform, domain-independent upper bounds $|\partial\Omega|^{1/(d-1)}\sigma_k(\Omega) \le C_d\,k^{1/(d-1)}$ fail over smooth domains in $d \ge 3$. In contrast, Theorem 1 below is an asymptotic lower bound for $N_{\mathrm{St}}$, equivalently $\sigma_k(\Omega) < \big(k\,(2\pi)^{d-1}/(\omega_{d-1}|M|)\big)^{1/(d-1)}$ for $k \ge k_0(\Omega)$, for convex domains only.
3. **Periodic-bicharacteristic enclosures:** The control of second-term oscillations of a first-order elliptic self-adjoint pseudodifferential operator through its periodic bicharacteristics is due to Safarov [Saf88], Gureev and Safarov [GS88], and Safarov and Vassiliev [SV97, Ch. 1]. Their oscillation amplitude is bounded by $\pm\mathcal{J}(M)$. We need only the enclosure $C_2 - \mathcal{J} \le \liminf \le \limsup \le C_2 + \mathcal{J}$ for an arbitrary measurable periodic set $\Pi$, so Section 3 (Steps 2 to 4) gives a self-contained Beurling-Selberg specialization of that bound to $\mathcal{D}_{\mathrm{int}}$, using a Seeley-type partition of unity [See67] and Schwartz-enveloped extremal functions [Vaa85]. The general amplitude bound is credited to [Saf88, GS88, SV97].
4. **New in this paper:** (i) The Fenchel-Liouville duality of Section 3 (Step 5), which bounds $\mathcal{J}(M)$ by $\overline{\mathcal{J}}(M)$ using Fenchel's theorem [Fen29, Mil50] and no information about $\Pi$. (ii) The sharp convex enclosures and the asymptotic Steklov Pólya inequality for all convex domains in $d \ge 3$ (Theorems 1 and 2). (iii) The $d = 3$ umbilic rigidity statement (Section 4). (iv) The non-convex curvature criterion, its $d = 3$ obstruction, and interval-certified four-dimensional peanut examples (Theorem 3, Section 5). (v) The exterior dichotomy between $d \ge 4$ and $d = 3$ (Theorem 4, Section 6).

Four explicit scope boundaries govern every statement below. First, all inequalities are asymptotic: the thresholds $\sigma_0(\Omega)$ and $\sigma_0^{\mathrm{ext}}(\Omega)$ are finite but not effective, and no all-$\sigma$ statement is claimed except for balls. Second, the microlocal, Fenchel and Codazzi steps are proved here in prose, whereas the Lean 4 package of Section 8 certifies only the algebraic assembly layer, with the analytic inputs entering as hypotheses. Third, the numerical enclosures of Section 9 are interval-arithmetic certificates for specific parameter values, not proofs for families. Fourth, the Pólya inequality $N_{\mathrm{St}} \ge W_{\mathrm{St}}$ for all $\sigma$ on general convex domains remains open.

# Main Results {#sec.main}

All four theorems concern a bounded open domain $\Omega \subset \mathbb{R}^d$ with $C^\infty$ boundary $M = \partial\Omega$ and $d \ge 3$, with the notation of Section 1.

```{=latex}
\newpage
```

```{=latex}
\begin{theorem}[Enclosure and asymptotic Steklov Pólya for convex domains]\label{thm:1}
```

*Let $d \ge 3$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain.*

*1. (Enclosure and Fenchel-Liouville bound.) With no hypothesis on the periodic set $\Pi \subset S^*M$,*
$$C_2(\Omega) - \mathcal{J}(M) \le \liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \le \limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \le C_2(\Omega) + \mathcal{J}(M),$$
*and the amplitude satisfies*
$$\mathcal{J}(M) \le \frac{1}{2(2\pi)^{d-1}}\int_\Pi |\mathrm{II}_x(\xi, \xi)|\,d\mu(x, \xi) \le \overline{\mathcal{J}}(M).$$

*2. (Asymptotic Steklov Pólya for convex domains.) If $\Omega$ is convex, flat faces and Zoll boundaries being allowed, there is a finite non-effective $\sigma_0(\Omega)$ with*
$$N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma) \qquad \text{for all } \sigma \ge \sigma_0(\Omega).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

Theorem 1 is proved in Section 3. Part 1 holds for every smooth bounded domain, and part 2 uses convexity only through $\mathrm{II} \ge 0$ and Theorem 2(1); in $d = 3$ it also relies on Theorem 2(2) and (3).

```{=latex}
\begin{theorem}[Sharp convex enclosures, exact ball inequality, and umbilic rigidity in $d = 3$]\label{thm:2}
```

*Let $d \ge 3$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ convex domain.*

*1. (Sharp two-sided enclosure.) $\mathcal{J}(M) \le \frac{1}{d-2}C_2(\Omega)$, and consequently*
$$\frac{(d-3)(d-1)\,\omega_{d-1}}{2(2\pi)^{d-1}}\int_M H\,dS \le \liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}} - W_{\mathrm{St}}}{\sigma^{d-2}} \le \limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}} - W_{\mathrm{St}}}{\sigma^{d-2}} \le \frac{(d-1)^2\,\omega_{d-1}}{2(2\pi)^{d-1}}\int_M H\,dS.$$
*Both outer bounds are attained with equality on every ball $B_R^d$. On the unit ball they equal $\big[\frac{d-3}{(d-2)!},\ \frac{d-1}{(d-2)!}\big]$.*

*2. (Exact all-$\sigma$ inequality on balls.) For every $d \ge 3$, $R > 0$ and $\sigma \ge 0$, $N_{\mathrm{St}}(B_R^d, \sigma) > W_{\mathrm{St}}(B_R^d, \sigma)$.*

*3. (Umbilic rigidity in $d = 3$.) If $d = 3$, then $\mathcal{J}(M) = C_2(\Omega)$ if and only if $\Omega$ is a ball. If $\Omega$ is not a ball, then $\mathcal{J}(M) < C_2(\Omega)$ and*
$$\liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma} \ge C_2(\Omega) - \mathcal{J}(M) > 0.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
certificate: results/verify_steklov_constants_exact.txt
-->

Theorem 2 is proved in Section 4. The ratio $1/(d-2)$ in part 1 comes from the Fenchel-Liouville bound together with the pointwise convex inequality $\frac{1}{|S^{n-1}|}\int_{S^{n-1}}\mathrm{II}(\xi, \xi)\,d\xi = H$, and it is exactly the ratio realized by balls.

```{=latex}
\begin{theorem}[Curvature criterion for non-convex domains and four-dimensional peanuts]\label{thm:3}
```

*Let $d \ge 3$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain.*

*1. (Curvature criterion.) If*
$$(d-2)\int_M H(x)\,dS(x) > \frac{1}{|S^{d-2}|}\int_{S^*M}|\mathrm{II}_x(\xi, \xi)|\,d\mu(x, \xi),$$
*then $C_2(\Omega) - \mathcal{J}(M) \ge C_2(\Omega) - \overline{\mathcal{J}}(M) > 0$, and hence $N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma)$ for all $\sigma \ge \sigma_0(\Omega)$.*

*2. (Dimensional dichotomy.) In $d = 3$ the strict inequality of the criterion fails for every smooth domain, with equality exactly for convex domains and strict failure for every non-convex domain (see Section 5): pointwise on every smooth surface $M \subset \mathbb{R}^3$, $\frac{1}{|S^1|}\int_{S^1}|\mathrm{II}_x(\xi, \xi)|\,d\theta \ge |H(x)| \ge H(x)$, with strict inequality wherever the principal curvatures have opposite signs or $H(x) < 0$. For every $d \ge 4$ the criterion holds on a $C^2$-open neighborhood, within the class of smooth domains, of every smooth bounded convex body.*

*3. (Certified four-dimensional peanuts.) Let $\Omega_\varepsilon \subset \mathbb{R}^4$ be the axisymmetric domain $r(\theta) = 1 + \varepsilon P_2(\cos\theta) = 1 + \frac{\varepsilon}{2}(3\cos^2\theta - 1)$ with $\varepsilon \in [0, 2)$ ($\varepsilon = 0$ is the unit sphere). Outward-rounded interval arithmetic certifies the criterion at $\varepsilon = 7/10$, where the waist values are $\kappa_1(\pi/2) = -\frac{580}{169} \approx -3.4320$ and $H(\pi/2) = -\frac{20}{169} \approx -0.1183 < 0$ with curvature ratio in $[1.893977,\ 1.897848]$, and at $\varepsilon = 1$, where $\kappa_1(\pi/2) = -10$ and $H(\pi/2) = -2$ with curvature ratio in $[1.888052,\ 1.892781]$. Here the curvature ratio is the left side of the criterion divided by its right side, and both enclosures lie above $1$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-3
label: PROVED
certificate: results/certify_steklov_peanut_c99.txt
-->

Theorem 3 is proved in Section 5. The peanuts in part 3 are non-convex and, for the two parameters named there, not mean-convex, so they are not covered by the convex-only results cited in Section 1.

```{=latex}
\begin{theorem}[Exterior Steklov asymptotics]\label{thm:4}
```

*Let $d \ge 3$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain.*

*1. (Enclosure.) With no hypothesis on $\Pi$,*
$$-C_2(\Omega) - \mathcal{J}(M) \le \liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \le \limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \le -C_2(\Omega) + \mathcal{J}(M).$$

*2. (Convex domains in $d \ge 4$.) For every smooth bounded convex domain with $d \ge 4$,*
$$\limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}}^{\mathrm{ext}} - W_{\mathrm{St}}}{\sigma^{d-2}} \le -\frac{(d-3)(d-1)\,\omega_{d-1}}{2(2\pi)^{d-1}}\int_M H\,dS < 0,$$
*with equality $-\frac{d-3}{(d-2)!}$ on the unit ball. Hence there is a finite $\sigma_0^{\mathrm{ext}}(\Omega)$ with $N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) < W_{\mathrm{St}}(\Omega, \sigma)$ for all $\sigma \ge \sigma_0^{\mathrm{ext}}(\Omega)$.*

*3. (Convex domains in $d = 3$.) If $\Omega \subset \mathbb{R}^3$ is convex and not a ball, then $-C_2 + \mathcal{J} < 0$, and the strict inequality $N_{\mathrm{St}}^{\mathrm{ext}} < W_{\mathrm{St}}$ holds for all $\sigma \ge \sigma_0^{\mathrm{ext}}(\Omega)$. On every ball, $N_{\mathrm{St}}^{\mathrm{ext}}(B_R^3, \sigma) = \lfloor R\sigma\rfloor^2 \le (R\sigma)^2 = W_{\mathrm{St}}(B_R^3, \sigma)$ for all $\sigma \ge 0$, with equality whenever $R\sigma \in \mathbb{N}$.*

*4. (Balls.) For every $d \ge 3$, $R > 0$ and $\sigma \ge 0$, $N_{\mathrm{St}}^{\mathrm{ext}}(B_R^d, \sigma) \le W_{\mathrm{St}}(B_R^d, \sigma)$, and the inequality is strict for $\sigma > 0$ when $d \ge 4$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-4
label: PROVED
-->

Theorem 4 is proved in Section 6. Section 7 records the negative results that show where the hypotheses are sharp: the unit disk in $d = 2$, convex oblate spheroids for which the comparison $\mathcal{D}_{\mathrm{int}} \le \mathcal{D}_{\mathrm{ext}}$ fails, and the non-effectiveness of $\sigma_0(\Omega)$.

# Proof of Theorem 1: Microlocal Beurling-Selberg Enclosure and Fenchel-Liouville Duality {#sec.proof1}

*Proof of Theorem 1.* The proof has five steps. Steps 1 to 4 specialize the periodic-bicharacteristic second-term enclosure to the Dirichlet-to-Neumann operator, and Step 5 replaces the unknown periodic set by extrinsic curvature.

## Step 1: Full Symbol, Positive Shift, and Subprincipal Coefficient {#sec.step1}

Let $P_0 \in \Psi^{-\infty}(M)$ denote the finite-rank orthogonal projection onto $\ker \mathcal{D}_{\mathrm{int}}$, and define the strictly positive self-adjoint classical first-order elliptic pseudodifferential operator

$$A := \mathcal{D}_{\mathrm{int}} + P_0 \in \Psi^1_{\mathrm{cl}}(M), \qquad A > 0.$$

Adding the finite-rank smoothing projection $P_0$ shifts only the zero eigenvalues of $\mathcal{D}_{\mathrm{int}}$ to $+1$, changing the counting function by at most $\dim \ker \mathcal{D}_{\mathrm{int}} = O(1)$ (in fact $N(A, \sigma) = N_{\mathrm{St}}(\Omega, \sigma)$ for all $\sigma \ge 1$).

To compute the principal and subprincipal symbols of $A$, introduce interior Fermi collar coordinates $(y, t) \in M \times [0, \delta_0)$ via $x(y, t) = y - t\nu(y)$, so that $\partial_\nu = -\partial_t$ at $t = 0$. Since $dx = (I - tS_y)dy - \nu(y)dt$, the Euclidean metric in collar coordinates is $ds^2 = dt^2 + g_t(y, dy)$, where $g_t = g_0 - 2t\,\mathrm{II} + t^2\,\mathrm{III}$, $g_t^{ij} = (I - tS)^{-2}_{ij} = g_0^{ij} + 2t\,S^{ij} + O(t^2)$, and $\sqrt{\det g_t} = \sqrt{\det g_0}(1 - nt H(y) + O(t^2))$. Thus the Euclidean Laplacian takes the form

$$-\Delta = -\frac{1}{\sqrt{\det g_t}}\partial_t\left(\sqrt{\det g_t}\,\partial_t\right) - \Delta_{g_t} = -\partial_t^2 + n H_t \partial_t - \Delta_{g_t},$$

where $H_t := -\frac{1}{n}\partial_t \log\sqrt{\det g_t} = H(y) + O(t)$ and $-\Delta_{g_t} \ge 0$ is the positive Laplace-Beltrami operator of $(M, g_t)$.

Following [LU89] and [PS15], factor $-\Delta$ microlocally on $M \times [0, \delta_0)$ as

$$-\Delta = (-\partial_t + B_t + n H_t)(\partial_t + B_t) \pmod{\Psi^{-\infty}},$$

where $B_t = B(y, t, D_y) \in \Psi^1_{\mathrm{cl}}(M)$ has positive principal symbol $b_1(y, t, \xi') = |\xi'|_{g_t} = \sqrt{g_t^{ij}\xi'_i\xi'_j}$. Harmonic extensions $u$ with $u|_{t=0} = f$ satisfy $(\partial_t + B_t)u \in C^\infty$ near $t = 0$, so $\mathcal{D}_{\mathrm{int}} = -\partial_t|_{t=0} \equiv B_0 \pmod{\Psi^{-\infty}}$, and hence $A \equiv B_0 \pmod{\Psi^{-\infty}}$. Expanding the factorization gives

$$B_t^2 - \partial_t B_t + n H_t B_t \equiv -\Delta_{g_t} \pmod{\Psi^{-\infty}}.$$

Fix any point $y_0 \in M$ and work in geodesic normal coordinates for $(M, g_0)$ centered at $y_0$, acting on half-densities $|g_0|^{1/4}$. Since $g_0(y_0) = I$ and $\partial_{y_k} g_0(y_0) = 0$, we have:

At the coordinate center $y_0$, half-density conjugation $|g_0|^{1/4} B_0 |g_0|^{-1/4}$ leaves the order-0 symbol unchanged, and the subprincipal symbol $a_0^{\mathrm{sub}}(y_0, \xi') := b_0(y_0, \xi') - \frac{1}{2i}\sum_j \partial_{y_j}\partial_{\xi'_j} b_1(y_0, 0, \xi')$ coincides with the order-0 symbol $b_0(y_0, \xi')$ (since $\partial_{y_j} b_1(y_0, 0, \xi') = 0$).

The order-1 symbol of $-\Delta_{g_0}$ at $y_0$ vanishes, the order-1 symbol of $B_0^2$ at $y_0$ is $2 b_1 b_0 = 2|\xi'| b_0(y_0, \xi')$, and $\partial_t b_1(y_0, 0, \xi') = \mathrm{II}_{y_0}(\xi', \xi') / |\xi'|$.

Equating order-1 symbols at $(y_0, t = 0)$ yields $2|\xi'|b_0(y_0, \xi') - \mathrm{II}_{y_0}(\xi', \xi')/|\xi'| + n H(y_0)|\xi'| = 0$, hence at every $(y, \xi') \in T^*M \setminus 0$:

$$a_1(y, \xi') = |\xi'|_{g_M}, \qquad a_0^{\mathrm{sub}}(y, \xi') = -\frac{n}{2} H(y) + \frac{\mathrm{II}_y(\xi', \xi')}{2|\xi'|_{g_M}^2}.$$

*Cross-check on $\mathbb{B}^d$:* $H = 1$, $\mathrm{II}(\xi',\xi')/|\xi'|^2 = 1$ gives $a_0^{\mathrm{sub}} = -(n-1)/2$, matching the exact operator $\mathcal{D}_{\mathrm{int}} = \sqrt{-\Delta_{S^n} + (\frac{n-1}{2})^2} - \frac{n-1}{2}$.

Using $\int_{S^{n-1}} \xi'_i\xi'_j\, d\sigma(\xi') = \omega_n \delta_{ij}$ (so $\int_{S_y^*M} \mathrm{II}_y(\xi', \xi')\, d\sigma(\xi') = \omega_n \mathrm{tr}(S_y) = n\omega_n H(y)$), the total subprincipal Weyl coefficient is

$$-\frac{1}{(2\pi)^n}\int_{S^*M} a_0^{\mathrm{sub}}(y, \xi')\, d\mu_{S^*M}(y, \xi') = \frac{1}{(2\pi)^n}\int_M \left(\frac{n^2 \omega_n}{2} - \frac{n\omega_n}{2}\right) H(y)\, dS(y) = \frac{n(n-1)\omega_n}{2(2\pi)^n}\int_M H(y)\, dS(y) = C_2(\Omega).$$

## Step 2: Lower Semicontinuity of $\tau$ and Seeley Exact Positive Partition of Unity {#sec.step2}

Because $(M, g_M)$ is compact, every closed geodesic has length at least $2\,\mathrm{inj}(M) > 0$. For every $T > 0$, the sublevel set

$$F_T := \{z \in S^*M : \tau(z) \le T\} = \pi_{S^*M}\!\left(\{(z, t) \in S^*M \times [2\,\mathrm{inj}(M), T] : \Phi_t(z) = z\}\right)$$

is the continuous image of a closed subset of a compact set, hence compact. Therefore $\tau : S^*M \to [2\,\mathrm{inj}(M), +\infty]$ is *lower semicontinuous*.

Fix three auxiliary parameters: a large cutoff $L > 2\,\mathrm{inj}(M)$, a step size $\varepsilon \in (0, \mathrm{inj}(M)/2)$, and a measure tolerance $\delta > 0$. Choose a partition

$$2\,\mathrm{inj}(M) = t_0 < t_1 < \dots < t_K = L \qquad \text{with } 0 < t_j - t_{j-1} < \varepsilon \quad (1 \le j \le K).$$

By outer regularity of the finite Borel measure $\mu_{S^*M}$, pick open neighborhoods $U_j \supset F_{t_j}$ ($0 \le j \le K$) with $\mu_{S^*M}(U_j \setminus F_{t_j}) < \frac{\delta}{K + 1}$. The family of $K + 2$ open sets

$$W_0 := U_0, \qquad W_j := U_j \setminus F_{t_{j-1}} \quad (1 \le j \le K), \qquad W_{K+1} := S^*M \setminus F_L$$

covers the compact manifold $S^*M$: indeed, for any $z \in S^*M$, if $\tau(z) > L$ then $z \in W_{K+1}$; otherwise let $j \in \{0, \dots, K\}$ be minimal with $z \in F_{t_j}$, so $z \in W_j$.

Choose smooth $0$-homogeneous functions $a_0, \dots, a_{K+1} \in C^\infty(T^*M \setminus 0; [0, 1])$ with $\mathrm{supp}(a_j|_{S^*M}) \subset W_j$ and $\sum_{j=0}^{K+1} a_j^2 \equiv 1$ on $S^*M$. Set

$$T_0 := t_0 - \varepsilon = 2\,\mathrm{inj}(M) - \varepsilon, \qquad T_j := t_{j-1} \quad (1 \le j \le K), \qquad T_{K+1} := L.$$

On each compact support $\mathrm{supp}(a_j|_{S^*M}) \subset W_j$, the lower semicontinuous function $\tau$ attains its minimum $\tilde T_j := \inf_{\mathrm{supp}(a_j)} \tau$, and since $\mathrm{supp}(a_j|_{S^*M})$ is disjoint from $F_{t_{j-1}}$ (for $1 \le j \le K$) and from $F_L$ (for $j = K+1$), we have the *strict* gap

$$\tilde T_j \;>\; T_j \;>\; 2\varepsilon \qquad (0 \le j \le K + 1).$$

Now quantize each $a_j$ to a classical order-0 pseudodifferential operator $A_j \in \Psi^0_{\mathrm{cl}}(M)$ with principal symbol $a_j$ and $\mathrm{WF}'(A_j) \subset \mathrm{supp}(a_j)$. Then

$$\sum_{j=0}^{K+1} A_j^* A_j = I + R_{-1},$$

where $R_{-1} \in \Psi^{-1}_{\mathrm{cl}}(M)$ is self-adjoint and compact on $L^2(M)$. Because $I + R_{-1}$ is self-adjoint and Fredholm of index $0$ with essential spectrum $\{1\}$, its spectral subspace on $(-\infty, 1/2]$ is finite-dimensional and spanned by $C^\infty$ eigenfunctions (by elliptic regularity of $I + R_{-1}$). Let $\Pi_{\mathrm{low}} \in \Psi^{-\infty}(M)$ be the finite-rank orthogonal projection onto this spectral subspace. Then $I + R_{-1} + \Pi_{\mathrm{low}} \in \Psi^0_{\mathrm{cl}}(M)$ is strictly positive and invertible (spectrum $\subset [1/2, \infty)$), so by Seeley's complex powers theorem [See67],

$$Q := (I + R_{-1} + \Pi_{\mathrm{low}})^{-1/2} \in \Psi^0_{\mathrm{cl}}(M)$$

is a self-adjoint classical order-0 $\Psi$DO with principal symbol $1$. Define

$$\tilde A_j := A_j Q \in \Psi^0_{\mathrm{cl}}(M), \qquad B_j := \tilde A_j^* \tilde A_j \ge 0 \qquad (0 \le j \le K + 1).$$

Then $\tilde A_j$ has the same principal symbol $a_j$ and microlocal support $\mathrm{WF}'(\tilde A_j) = \mathrm{WF}'(A_j) \subset \mathrm{supp}(a_j)$, and

$$\sum_{j=0}^{K+1} B_j = Q (I + R_{-1}) Q = Q (I + R_{-1} + \Pi_{\mathrm{low}} - \Pi_{\mathrm{low}}) Q = I - \Pi_{\mathrm{fin}},$$

where $\Pi_{\mathrm{fin}} := Q \Pi_{\mathrm{low}} Q \in \Psi^{-\infty}(M)$ is finite-rank and smoothing. This eliminates the $O(\sigma^{n-1})$ subprincipal pollution that an uncorrected $R_{-1}$ would otherwise introduce.

## Step 3: Schwartz-Enveloped Beurling-Selberg Minorant and Majorant {#sec.step3}

Use the Fourier convention $\hat f(t) := \int_{\mathbb{R}} f(\tau) e^{-it\tau}\, d\tau$, so $f(\tau) = \frac{1}{2\pi}\int_{\mathbb{R}} \hat f(t) e^{it\tau}\, dt$.

Recall Beurling's entire extremal function $B(z)$ of exponential type $2\pi$ [Vaa85, Theorem 6]:

$$B(z) := \left(\frac{\sin \pi z}{\pi}\right)^2 \left(\sum_{m=0}^\infty \frac{1}{(z - m)^2} - \sum_{m=-\infty}^{-1}\frac{1}{(z - m)^2} + \frac{2}{z}\right),$$

which satisfies: (i) $B(x) \ge \mathrm{sgn}(x)$ for all $x \in \mathbb{R}$, with $B(0) = 1$; (ii) $\int_{\mathbb{R}}(B(x) - \mathrm{sgn}(x))\, dx = 1$; (iii) $0 \le B(x) - \mathrm{sgn}(x) \le C_0 (1 + x^2)^{-1}$ for all $x \in \mathbb{R}$; and (iv) $\mathrm{supp}(\hat B) \subset [-2\pi, 2\pi]$ as a tempered distribution.

For any $T > 2\varepsilon > 0$ and $\sigma \ge 1$, set $\delta_T := \frac{T - \varepsilon}{2\pi} > 0$, and form the classical Beurling-Selberg bandlimited minorant and majorant of $\mathbf{1}_{[-\sigma, \sigma]}$:

$$m_{T-\varepsilon}(\tau) := -\frac{1}{2}\Big(B(\delta_T(\tau - \sigma)) + B(\delta_T(-\tau - \sigma))\Big), \qquad M_{T-\varepsilon}(\tau) := \frac{1}{2}\Big(B(\delta_T(\tau + \sigma)) + B(\delta_T(\sigma - \tau))\Big).$$

Let us check pointwise bounds for all $\tau \in \mathbb{R}$:

For $|\tau| < \sigma$: $\tau - \sigma < 0$ and $-\tau - \sigma < 0$, so $B(\delta_T(\tau - \sigma)) \ge -1$ and $B(\delta_T(-\tau - \sigma)) \ge -1$, giving $m_{T-\varepsilon}(\tau) \le 1$; similarly $\tau + \sigma > 0$ and $\sigma - \tau > 0$ give $M_{T-\varepsilon}(\tau) \ge 1$.

At $\tau = \pm\sigma$: $B(0) = 1$ and $B(-2\delta_T\sigma) \ge -1$ give $m_{T-\varepsilon}(\pm\sigma) \le 0 \le 1$, while $B(2\delta_T\sigma) \ge 1$ gives $M_{T-\varepsilon}(\pm\sigma) \ge 1$.

For $|\tau| > \sigma$: one of $\tau - \sigma, -\tau - \sigma$ is positive and the other negative, so $m_{T-\varepsilon}(\tau) \le -\frac{1}{2}(1 - 1) = 0$; likewise $M_{T-\varepsilon}(\tau) \ge \frac{1}{2}(1 - 1) = 0$.

Thus $m_{T-\varepsilon}(\tau) \le \mathbf{1}_{[-\sigma, \sigma]}(\tau) \le M_{T-\varepsilon}(\tau)$ for all $\tau \in \mathbb{R}$, with $m_{T-\varepsilon}(\tau) \le 0$ on $|\tau| > \sigma$ and $M_{T-\varepsilon}(\tau) \ge 0$ everywhere. However, $M_{T-\varepsilon}(\tau)$ and $m_{T-\varepsilon}(\tau)$ decay only as $O(\tau^{-2})$ as $|\tau| \to \infty$, which is not integrable against the spectral density $\tau^{n-1}$ when $n \ge 2$.

To restore rapid decay without leaving the frequency band $(-T, T)$, fix an even real function $\psi \in C_c^\infty(-\varepsilon/2, \varepsilon/2)$ normalized so that $\int_{\mathbb{R}} |\hat\psi(x)|^2\, dx = 2\pi$, and set $g_\varepsilon(x) := \frac{1}{2\pi}|\hat\psi(x)|^2 \in \mathcal{S}(\mathbb{R})$. Then $g_\varepsilon \ge 0$, $\int_{\mathbb{R}} g_\varepsilon = 1$, and $\widehat{g_\varepsilon} = \frac{1}{2\pi}(\psi * \psi) \in C_c^\infty(-\varepsilon, \varepsilon)$. Define the Schwartz envelope

$$E_\sigma(\tau) := (\mathbf{1}_{[-2\sigma, 2\sigma]} * g_\varepsilon)(\tau) \in \mathcal{S}(\mathbb{R}).$$

Then $0 \le E_\sigma(\tau) \le 1$ for all $\tau \in \mathbb{R}$, $\widehat{E_\sigma}(t) = \frac{2\sin(2\sigma t)}{t}\widehat{g_\varepsilon}(t) \in C_c^\infty(-\varepsilon, \varepsilon)$, and by rapid decay of $g_\varepsilon$,

$$\eta_\sigma := \sup_{|\tau| \le \sigma}(1 - E_\sigma(\tau)) \le \int_{|y| \ge \sigma} g_\varepsilon(y)\, dy = O_M(\sigma^{-M}) \qquad (\forall\, M \ge 1),$$

with $E_\sigma(\tau) = O_M((1 + |\tau|)^{-M})$ uniformly for $|\tau| \ge 3\sigma$. For $\sigma$ sufficiently large that $\eta_\sigma < 1/2$, define

$$\varphi_{T, \varepsilon}^-(\tau) := m_{T-\varepsilon}(\tau)\, E_\sigma(\tau), \qquad \varphi_{T, \varepsilon}^+(\tau) := M_{T-\varepsilon}(\tau)\,\frac{E_\sigma(\tau)}{1 - \eta_\sigma}.$$

Both functions belong to $\mathcal{S}(\mathbb{R})$ (since $m_{T-\varepsilon}, M_{T-\varepsilon}$ are bounded smooth functions with bounded derivatives of all orders, and $E_\sigma \in \mathcal{S}(\mathbb{R})$). Their Fourier transforms are convolutions of compactly supported distributions on $[-(T-\varepsilon), T-\varepsilon]$ with $\widehat{E_\sigma} \in C_c^\infty(-\varepsilon, \varepsilon)$, hence

$$\widehat{\varphi_{T,\varepsilon}^\pm} \in C_c^\infty(-T, T).$$

Moreover, the pointwise sandwich holds for *every* $\tau \in \mathbb{R}$:

$$\varphi_{T,\varepsilon}^-(\tau) \;\le\; \mathbf{1}_{[-\sigma, \sigma]}(\tau) \;\le\; \varphi_{T,\varepsilon}^+(\tau).$$

*Sign verification for $\varphi_{T,\varepsilon}^-$:* on $|\tau| \le \sigma$, if $m_{T-\varepsilon}(\tau) \ge 0$ then $m_{T-\varepsilon}(\tau) E_\sigma(\tau) \le m_{T-\varepsilon}(\tau) \le 1$, whereas if $m_{T-\varepsilon}(\tau) < 0$ then $m_{T-\varepsilon}(\tau) E_\sigma(\tau) \le 0 < 1$; on $|\tau| > \sigma$, $m_{T-\varepsilon}(\tau) \le 0$ and $E_\sigma(\tau) \ge 0$ give $m_{T-\varepsilon}(\tau) E_\sigma(\tau) \le 0 = \mathbf{1}_{[-\sigma,\sigma]}(\tau)$. For $\varphi_{T,\varepsilon}^+$: $M_{T-\varepsilon} \ge 0$ everywhere, and $E_\sigma(\tau)/(1 - \eta_\sigma) \ge 1$ on $|\tau| \le \sigma$.

## Step 4: Microlocal Wave Trace, Exact Subprincipal Cancellation, and Limit Passage {#sec.step4}

Since $B_j = \tilde A_j^* \tilde A_j \ge 0$ and $\varphi_{T_j,\varepsilon}^-(A) \le \mathbf{1}_{[0, \sigma]}(A) = \mathbf{1}_{[-\sigma, \sigma]}(A) \le \varphi_{T_j,\varepsilon}^+(A)$ (because $A > 0$), positivity of $\mathrm{Tr}(B_j \, P) \ge 0$ for $P \ge 0$ yields

$$\mathrm{Tr}\!\left(B_j \varphi_{T_j,\varepsilon}^-(A)\right) \;\le\; \mathrm{Tr}\!\left(B_j \mathbf{1}_{[0, \sigma]}(A)\right) \;\le\; \mathrm{Tr}\!\left(B_j \varphi_{T_j,\varepsilon}^+(A)\right).$$

Summing over $j = 0, \dots, K + 1$ and using $\sum_{j=0}^{K+1} B_j = I - \Pi_{\mathrm{fin}}$ (with $|\mathrm{Tr}(\Pi_{\mathrm{fin}}\mathbf{1}_{[0,\sigma]}(A))| \le \mathrm{rank}(\Pi_{\mathrm{fin}}) = O(1)$ and $|N(A, \sigma) - N_{\mathrm{St}}(\Omega, \sigma)| = O(1)$), we obtain

$$\sum_{j=0}^{K+1} \mathrm{Tr}\!\left(B_j \varphi_{T_j,\varepsilon}^-(A)\right) - O(1) \;\le\; N_{\mathrm{St}}(\Omega, \sigma) \;\le\; \sum_{j=0}^{K+1} \mathrm{Tr}\!\left(B_j \varphi_{T_j,\varepsilon}^+(A)\right) + O(1).$$

For each $j \in \{0, \dots, K+1\}$, choose a $\sigma$-independent even cutoff $\chi_j \in C_c^\infty(-\tilde T_j, \tilde T_j)$ such that $\chi_j \equiv 1$ on $[-T_j, T_j]$. By the microlocal wave-front relation for $e^{itA}$ ([DG75, Theorem 1.1]; [Hor85, Ch. 29]), the singular support of $t \mapsto \mathrm{Tr}(B_j e^{itA})$ consists of periods of closed geodesics intersecting $\mathrm{WF}'(B_j) \subset \mathrm{supp}(a_j|_{S^*M})$. Since $\tau(z) \ge \tilde T_j$ on $\mathrm{supp}(a_j|_{S^*M})$,
$$\mathrm{singsupp}\!\left(\mathrm{Tr}(B_j e^{itA})\right) \cap (-\tilde T_j, \tilde T_j) \;\subset\; \{0\}.$$

Define the smoothed local spectral density

$$\tilde\mu_j(\tau) := \frac{1}{2\pi}\int_{\mathbb{R}} e^{-it\tau} \chi_j(t)\,\mathrm{Tr}(B_j e^{itA})\, dt.$$

Since $\widehat{\varphi_{T_j,\varepsilon}^\pm} \in C_c^\infty(-T_j, T_j)$ and $\chi_j \equiv 1$ on $[-T_j, T_j]$, Fourier inversion gives the exact identity

$$\mathrm{Tr}\!\left(B_j \varphi_{T_j,\varepsilon}^\pm(A)\right) = \frac{1}{2\pi}\int_{\mathbb{R}} \widehat{\varphi_{T_j,\varepsilon}^\pm}(t)\,\chi_j(t)\,\mathrm{Tr}(B_j e^{itA})\, dt = \int_{\mathbb{R}} \varphi_{T_j,\varepsilon}^\pm(\tau)\,\tilde\mu_j(\tau)\, d\tau.$$

By the singularity expansion at $t = 0$ ([DG75, Theorem 2.1]; [Hor85, Theorem 29.1.5]), $\tilde\mu_j$ admits a classical asymptotic expansion as $\tau \to +\infty$,

$$\tilde\mu_j(\tau) = \mathbf{1}_{[0, \infty)}(\tau)\left(c_{0,j}\tau^{n-1} + c_{1,j}\tau^{n-2}\right) + r_j(\tau),$$

where $c_{0,j} = \frac{1}{(2\pi)^n}\int_{S^*M} a_j(x, \xi)^2\, d\mu_{S^*M}(x, \xi)$, the constants $c_{1,j}$ are the corresponding subleading coefficients, and the remainder satisfies $|r_j(\tau)| \le C_j(1 + \tau)^{n-3}$ for $\tau \ge 0$, and $|r_j(\tau)| \le C_{j,N}(1 + |\tau|)^{-N}$ for $\tau < 0$ (for every $N \ge 1$), since $\tilde\mu_j(\tau) = \sum_k \langle B_j e_k, e_k \rangle \check\chi_j(\tau - \lambda_k)$ with $\check\chi_j \in \mathcal{S}(\mathbb{R})$ and $\lambda_k \ge \lambda_{\min}(A) > 0$.

Furthermore, choosing a single even $\chi \in C_c^\infty(-2\,\mathrm{inj}(M), 2\,\mathrm{inj}(M))$ with $\chi \equiv 1$ near $0$, each difference $(\chi_j - \chi)\mathrm{Tr}(B_j e^{itA})$ is in $C_c^\infty(\mathbb{R})$, so its inverse Fourier transform is in $\mathcal{S}(\mathbb{R})$. Summing over $j = 0, \dots, K + 1$ and using $\sum_{j=0}^{K+1} B_j = I - \Pi_{\mathrm{fin}}$ (with $\Pi_{\mathrm{fin}} \in \Psi^{-\infty}(M)$) yields

$$\sum_{j=0}^{K+1} \tilde\mu_j(\tau) \equiv \frac{1}{2\pi}\int_{\mathbb{R}} e^{-it\tau}\chi(t)\,\mathrm{Tr}(e^{itA})\, dt \pmod{\mathcal{S}(\mathbb{R})},$$

and therefore the asymptotic coefficients sum *identically* to the global Weyl coefficients of $A$ (with exact cancellation of all partition subprincipal symbols):

$$\sum_{j=0}^{K+1} \frac{c_{0,j}}{n} = \frac{\omega_n |M|}{(2\pi)^n}, \qquad \sum_{j=0}^{K+1} \frac{c_{1,j}}{n - 1} = -\frac{1}{(2\pi)^n}\int_{S^*M} a_0^{\mathrm{sub}}\, d\mu_{S^*M} = C_2(\Omega).$$

Now evaluate $\int_{\mathbb{R}} \varphi_{T_j,\varepsilon}^\pm(\tau)\,\tilde\mu_j(\tau)\, d\tau$ as $\sigma \to \infty$ (with $L, \varepsilon, \delta$ fixed). Write $\varphi_{T_j,\varepsilon}^+ = \mathbf{1}_{[-\sigma, \sigma]} + \Delta_j^+$, where on $[0, \frac{3}{2}\sigma]$ we have $E_\sigma(\tau)/(1 - \eta_\sigma) = 1 + O_M(\sigma^{-M})$, so

$$\Delta_j^+(\tau) = \frac{1}{2}\Big(B(\delta_{T_j}(\sigma - \tau)) - \mathrm{sgn}(\sigma - \tau)\Big) + \frac{1}{2}\Big(B(\delta_{T_j}(\tau + \sigma)) - \mathrm{sgn}(\tau + \sigma)\Big) + O_M(\sigma^{-M}).$$

Integrating against the three parts of $\tilde\mu_j$:

(1) *Leading density $c_{0,j}\tau^{n-1}\mathbf{1}_{\tau \ge 0}$:* The main integral $\int_0^\sigma c_{0,j}\tau^{n-1}\, d\tau$ equals $\frac{c_{0,j}}{n}\sigma^n$. For the excess $\int_0^\infty c_{0,j}\tau^{n-1}\Delta_j^+(\tau)\, d\tau$:

On $[0, \frac{3}{2}\sigma]$, writing $\tau^{n-1} = \sigma^{n-1} + O(\sigma^{n-2}|\tau - \sigma|)$, the $+\sigma$ endpoint contributes

$$c_{0,j}\sigma^{n-1}\int_0^{\frac{3}{2}\sigma}\frac{1}{2}\Big(B(\delta_{T_j}(\sigma - \tau)) - \mathrm{sgn}(\sigma - \tau)\Big) d\tau + O\!\left(\sigma^{n-2}\int_0^{\frac{3}{2}\sigma}\frac{|\tau - \sigma|}{1 + \delta_{T_j}^2(\tau - \sigma)^2}\, d\tau\right) = \frac{\pi c_{0,j}}{T_j - \varepsilon}\sigma^{n-1} + O(\sigma^{n-2}\log\sigma),$$

using $\frac{1}{2\delta_{T_j}} = \frac{\pi}{T_j - \varepsilon}$ and $\int_{|u|\ge \sigma/2} (1 + u^2)^{-1}\,du = O(\sigma^{-1})$. The $-\sigma$ endpoint contributes $\int_0^{\frac{3}{2}\sigma}\tau^{n-1} O((\tau + \sigma)^{-2})\, d\tau = O(\sigma^{n-2})$.

On $[\frac{3}{2}\sigma, 3\sigma]$, $|\Delta_j^+(\tau)| = O(\sigma^{-2})$, giving $O(\sigma^{n-2})$.

On $[3\sigma, \infty)$, $E_\sigma(\tau) = O_M(\tau^{-M})$, giving $O_M(\sigma^{-M+n-2})$.

(2) *Subleading density $c_{1,j}\tau^{n-2}\mathbf{1}_{\tau \ge 0}$:* $\int_0^\sigma c_{1,j}\tau^{n-2}\, d\tau = \frac{c_{1,j}}{n-1}\sigma^{n-1}$, and the excess integral is $O(\sigma^{n-2})$ by the same splitting.

(3) *Remainder $r_j(\tau)$:* $\int_{-\infty}^0 = O(1)$, $\int_0^{3\sigma} |r_j(\tau)|\, d\tau = O(\sigma^{n-2}\log\sigma)$ (valid for both $n = 2$, where $(1+\tau)^{-1}$ integrates to $O(\log\sigma)$, and $n \ge 3$, where $(1+\tau)^{n-3}$ integrates to $O(\sigma^{n-2})$), and $\int_{3\sigma}^\infty = O_M(\sigma^{-M})$.

The identical calculation for $\varphi_{T_j,\varepsilon}^-$ yields $-\frac{\pi c_{0,j}}{T_j - \varepsilon}\sigma^{n-1} + O(\sigma^{n-2}\log\sigma)$. Summing over $j = 0, \dots, K + 1$, dividing by $\sigma^{n-1} = \sigma^{d-2}$, and letting $\sigma \to \infty$ first (note $\sigma^{d-3}\log\sigma / \sigma^{d-2} = \sigma^{-1}\log\sigma \to 0$) gives, for every fixed $(L, \varepsilon, \delta)$:

$$C_2(\Omega) - \sum_{j=0}^{K+1}\frac{\pi c_{0,j}}{T_j - \varepsilon} \;\le\; \liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \;\le\; \limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \;\le\; C_2(\Omega) + \sum_{j=0}^{K+1}\frac{\pi c_{0,j}}{T_j - \varepsilon}.$$

Finally, bound the oscillation sum $\sum_{j=0}^{K+1} \frac{\pi c_{0,j}}{T_j - \varepsilon} = \frac{1}{(2\pi)^n}\sum_{j=0}^{K+1}\int_{S^*M} \frac{\pi}{T_j - \varepsilon} a_j^2\, d\mu_{S^*M}$:

For $j = 0$: on $F_{t_0}$, $\tau(z) \le t_0 = T_0 + \varepsilon$, so $T_0 - \varepsilon \ge \tau(z) - 2\varepsilon$; on $U_0 \setminus F_{t_0}$ (measure $< \frac{\delta}{K+1}$), $\frac{\pi}{T_0 - \varepsilon} \le \frac{\pi}{\mathrm{inj}(M)}$.

For $1 \le j \le K$: on $\mathrm{supp}(a_j) \cap F_{t_j} \subset F_{t_j} \setminus F_{t_{j-1}}$, we have $t_{j-1} < \tau(z) \le t_j < t_{j-1} + \varepsilon$, so $T_j - \varepsilon = t_{j-1} - \varepsilon > \tau(z) - 2\varepsilon$; on $U_j \setminus F_{t_j}$ (measure $< \frac{\delta}{K+1}$), $\frac{\pi}{T_j - \varepsilon} \le \frac{\pi}{\mathrm{inj}(M)}$.

For $j = K + 1$: $\frac{\pi}{T_{K+1} - \varepsilon}\int a_{K+1}^2\, d\mu_{S^*M} \le \frac{\pi}{L - \varepsilon}\mu_{S^*M}(S^*M)$.

Using $\sum_{j=0}^{K+1} a_j^2 = 1$, we obtain for every $(L, \varepsilon, \delta)$:

$$\sum_{j=0}^{K+1}\frac{\pi c_{0,j}}{T_j - \varepsilon} \;\le\; \frac{1}{(2\pi)^n}\int_{F_L} \frac{\pi}{\tau(z) - 2\varepsilon}\, d\mu_{S^*M}(z) + \frac{\pi\,\delta}{(2\pi)^n\,\mathrm{inj}(M)} + \frac{\pi\,\mu_{S^*M}(S^*M)}{(2\pi)^n(L - \varepsilon)}.$$

Sending $\delta \to 0^+$, then $\varepsilon \to 0^+$ (by dominated convergence on $F_L$, since $\tau \ge 2\,\mathrm{inj}(M)$), and finally $L \to \infty$ (by monotone convergence as $F_L \uparrow \Pi$), the right-hand side converges to $\frac{1}{(2\pi)^n}\int_\Pi \frac{\pi}{\tau(z)}\, d\mu_{S^*M}(z) = \mathcal{J}(M)$. This proves the microlocal two-sided enclosure of Theorem 1(1).

## Step 5: Fenchel-Liouville Curvature Duality {#sec.step5}

Let $z = (x, \xi) \in \Pi$, and let $\gamma_z : [0, \tau(z)] \to M \subset \mathbb{R}^d$ be the closed unit-speed geodesic with initial data $z$. Because $\gamma_z$ is a geodesic on $(M, g_M)$, its tangential acceleration in $\mathbb{R}^d$ vanishes identically; differentiating $\langle \dot\gamma_z, \nu(\gamma_z) \rangle \equiv 0$ gives its Euclidean acceleration

$$\ddot\gamma_z(s) = -\mathrm{II}_{\gamma_z(s)}\big(\dot\gamma_z(s), \dot\gamma_z(s)\big)\,\nu(\gamma_z(s)), \qquad |\ddot\gamma_z(s)| = |\mathrm{II}(\Phi_s(z))|.$$

Because $\gamma_z$ is a closed $C^2$ curve in $\mathbb{R}^d$ parametrized by arc length of period $\tau(z)$, *Fenchel's theorem* ([Fen29]; [Mil50]) states that its total Euclidean curvature is at least $2\pi$:

$$\int_0^{\tau(z)} |\mathrm{II}(\Phi_s(z))|\, ds \;=\; \int_0^{\tau(z)} |\ddot\gamma_z(s)|\, ds \;\ge\; 2\pi.$$

Dividing by $\tau(z)$ and noting that the $\tau(z)$-periodic function $s \mapsto |\mathrm{II}(\Phi_s(z))|$ has period average equal to its Cesàro time average gives, for every $z \in \Pi$,

$$\frac{2\pi}{\tau(z)} \;\le\; \frac{1}{\tau(z)}\int_0^{\tau(z)} |\mathrm{II}(\Phi_s(z))|\, ds \;=\; \lim_{R \to \infty} \frac{1}{R}\int_0^R |\mathrm{II}(\Phi_s(z))|\, ds.$$

The function $f(z) := |\mathrm{II}(z)|$ is continuous on the compact manifold $S^*M$, hence bounded ($0 \le f \le \|S\|_\infty < \infty$). Therefore the averages $A_R(z) := \frac{1}{R}\int_0^R f(\Phi_s(z))\, ds$ are uniformly bounded on the finite measure space $(\Pi, \mu_{S^*M})$. By Lebesgue's Dominated Convergence Theorem, Fubini's theorem at each fixed $R > 0$, and the invariance of both $\Pi$ and $\mu_{S^*M}$ under the geodesic flow $\Phi_s$:

$$\int_{\Pi} \frac{2\pi}{\tau(z)}\, d\mu_{S^*M}(z) \;\le\; \lim_{R \to \infty} \frac{1}{R}\int_0^R \left(\int_{\Pi} |\mathrm{II}(\Phi_s(z))|\, d\mu_{S^*M}(z)\right) ds \;=\; \int_{\Pi} |\mathrm{II}(z)|\, d\mu_{S^*M}(z) \;\le\; \int_{S^*M} |\mathrm{II}(z)|\, d\mu_{S^*M}(z).$$

Dividing by $2(2\pi)^n$ proves the universal curvature bound of Theorem 1(1):

$$\mathcal{J}(M) \;\le\; \frac{1}{2(2\pi)^n}\int_{\Pi} |\mathrm{II}(z)|\, d\mu_{S^*M}(z) \;\le\; \overline{\mathcal{J}}(M) = \frac{1}{2(2\pi)^n}\int_{S^*M} |\mathrm{II}(z)|\, d\mu_{S^*M}(z).$$

*Deduction of Theorem 1(2) (modulo Theorem 2(2)-(3) proved in Section 4):*
When $\Omega \subset \mathbb{R}^d$ is smooth and convex, $\mathrm{II}_x(\xi, \xi) \ge 0$ everywhere on $S^*M$, so $|\mathrm{II}_x(\xi, \xi)| = \mathrm{II}_x(\xi, \xi)$, and fiber integration gives

$$\overline{\mathcal{J}}(M) = \frac{1}{2(2\pi)^n}\int_M \left(\int_{S_x^*M} \mathrm{II}_x(\xi, \xi)\, d\sigma(\xi)\right) dS(x) = \frac{n\omega_n}{2(2\pi)^n}\int_M H(x)\, dS(x) = \frac{1}{n - 1} C_2(\Omega) = \frac{1}{d - 2} C_2(\Omega).$$

Notice that $\int_M H\, dS > 0$ for every bounded smooth convex body $\Omega \subset \mathbb{R}^d$ (at a point maximizing $|x|^2$ on $\overline{\Omega}$, all principal curvatures are strictly positive, so $H > 0$ on a nonempty open subset of $M$, while $H \ge 0$ everywhere).

If $d \ge 4$ ($n \ge 3$), then $C_2(\Omega) - \mathcal{J}(M) \ge \frac{d-3}{d-2} C_2(\Omega) > 0$, so $\liminf_{\sigma\to\infty}(N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma))/\sigma^{d-2} > 0$, which immediately implies $N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma)$ for all sufficiently large $\sigma \ge \sigma_0(\Omega)$.

If $d = 3$ and $\Omega$ is not a Euclidean ball, Theorem 2(3) (proved in Section 4.2 below) shows $\mathcal{J}(M) < C_2(\Omega)$ strictly, again giving $\liminf_{\sigma\to\infty}(N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma))/\sigma > 0$, hence $N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma)$ for $\sigma \ge \sigma_0(\Omega)$.

If $d = 3$ and $\Omega = B_R^3$ is a Euclidean ball, Theorem 2(2) (proved in Section 4.1 below) gives $N_{\mathrm{St}}(B_R^3, \sigma) = (\lfloor R\sigma \rfloor + 1)^2 > (R\sigma)^2 = W_{\mathrm{St}}(B_R^3, \sigma)$ for every $\sigma \ge 0$. $\square$

# Proof of Theorem 2: Sharp Ball Enclosures, Exact All-$\sigma$ Ball Pólya, and $d = 3$ Umbilic Rigidity {#sec.proof2}

*Proof of Theorem 2.* Part 1 follows from Theorem 1 and an explicit ball computation, Part 2 from exact ball spectra, and Part 3 from an equality analysis of the curvature duality.

## Exact Ball Enclosures and All-$\sigma$ Ball Pólya (Parts 1 and 2) {#sec.p2-balls}

For a smooth convex body $\Omega \subset \mathbb{R}^d$ ($n = d - 1 \ge 2$), inserting $\mathcal{J}(M) \le \frac{1}{n-1}C_2(\Omega)$ into Theorem 1(1) immediately yields the sharp enclosure of Theorem 2(1):

$$C_2(\Omega) - \mathcal{J}(M) \ge \frac{n-2}{n-1}C_2(\Omega) = \frac{(d-3)(d-1)\omega_{d-1}}{2(2\pi)^{d-1}}\int_M H\, dS, \qquad C_2(\Omega) + \mathcal{J}(M) \le \frac{n}{n-1}C_2(\Omega) = \frac{(d-1)^2\omega_{d-1}}{2(2\pi)^{d-1}}\int_M H\, dS.$$

Now test on the unit ball $\mathbb{B}^d$ ($M = S^n$, $H \equiv 1$; scaling to $B_R^d$ simply multiplies $\sigma$ by $R$ and scales both sides identically). By Legendre's duplication formula $\Gamma(\frac{n+1}{2})\Gamma(\frac{n}{2}+1) = 2^{-n}\sqrt{\pi}\,n!$,

$$\frac{\omega_n |S^n|}{(2\pi)^n} = \frac{1}{(2\pi)^n}\cdot\frac{\pi^{n/2}}{\Gamma(\frac{n}{2}+1)}\cdot\frac{2\pi^{(n+1)/2}}{\Gamma(\frac{n+1}{2})} = \frac{2}{n!}.$$

Hence $W_{\mathrm{St}}(\mathbb{B}^d, \sigma) = \frac{2}{n!}\sigma^n$, $C_2(\mathbb{B}^d) = \frac{n(n-1)}{n!}$, and (since every geodesic on $S^n$ is closed of period $2\pi$) $\mathcal{J}(S^n) = \frac{n}{n!}$, giving

$$\Big[C_2(\mathbb{B}^d) - \mathcal{J}(S^n),\; C_2(\mathbb{B}^d) + \mathcal{J}(S^n)\Big] = \left[\frac{n(n-2)}{n!},\; \frac{n^2}{n!}\right] = \left[\frac{d-3}{(d-2)!},\; \frac{d-1}{(d-2)!}\right].$$

On the other hand, the exact Steklov eigenvalues of $\mathbb{B}^d$ are $\sigma = k$ ($k = 0, 1, 2, \dots$) with multiplicity $\dim \mathcal{H}_k(\mathbb{R}^d) = \binom{k+n}{n} - \binom{k+n-2}{n}$ (with $\binom{a}{n} = 0$ for $a < n$). For any $\sigma \ge 0$, set $m := \lfloor \sigma \rfloor \in \mathbb{N}$ and $f := \sigma - m = \{\sigma\} \in [0, 1)$. Telescoping the sum of multiplicities gives

$$N_{\mathrm{St}}(\mathbb{B}^d, \sigma) = \sum_{k=0}^m \left[\binom{k+n}{n} - \binom{k+n-2}{n}\right] = \binom{m+n}{n} + \binom{m+n-1}{n} = \frac{2m + n}{n!}\prod_{j=1}^{n-1}(m + j).$$

Two consequences follow immediately:

(1) *(Exact attainment of both bounds):* Expanding $\binom{m+n}{n} + \binom{m+n-1}{n} = \frac{1}{n!}[\prod_{j=1}^n(m+j) + \prod_{j=0}^{n-1}(m+j)]$ in powers of $m$ gives leading term $\frac{2}{n!}m^n$ and subleading term $\frac{1}{n!}(\frac{n(n+1)}{2} + \frac{n(n-1)}{2})m^{n-1} = \frac{n^2}{n!}m^{n-1}$. Substituting $m = \sigma - f$ yields

$$N_{\mathrm{St}}(\mathbb{B}^d, \sigma) - W_{\mathrm{St}}(\mathbb{B}^d, \sigma) = \frac{n^2 - 2nf}{n!}\sigma^{n-1} + O(\sigma^{n-2}).$$

As $\sigma \to \infty$ with $f = 0$ ($\sigma = m$), the quotient converges to $\frac{n^2}{n!} = C_2(\mathbb{B}^d) + \mathcal{J}(S^n)$; as $\sigma \to \infty$ with $f \to 1^-$ ($\sigma = m + 1 - o(1)$), it converges to $\frac{n^2 - 2n}{n!} = \frac{n(n-2)}{n!} = C_2(\mathbb{B}^d) - \mathcal{J}(S^n)$. Thus both outer bounds of Theorem 2(1) are attained with exact equality for every $d \ge 3$.

(2) *(Exact all-$\sigma$ ball Pólya, Theorem 2(2)):* Since $n \ge 2$, we have $2m + n \ge 2(m + 1)$ and $m + j \ge m + 1$ for every $j \in \{1, \dots, n - 1\}$. Because $\sigma < m + 1$,

$$N_{\mathrm{St}}(\mathbb{B}^d, \sigma) = \frac{2m + n}{n!}\prod_{j=1}^{n-1}(m + j) \;\ge\; \frac{2}{n!}(m + 1)^n \;>\; \frac{2}{n!}\sigma^n = W_{\mathrm{St}}(\mathbb{B}^d, \sigma)$$

for every $\sigma \ge 0$ and every $d \ge 3$ (formalized for all $n \ge 2$, $m \in \mathbb{N}$ in the Lean module \texttt{BallAsymptotics}).

## Umbilic Rigidity in $d = 3$ (Part 3) {#sec.p2-umbilic}

Suppose $d = 3$ ($n = 2$), $\Omega \subset \mathbb{R}^3$ is a bounded open $C^\infty$ convex domain with boundary $M = \partial\Omega$, and $\mathcal{J}(M) = C_2(\Omega)$. Because $\mathrm{II} \ge 0$, every inequality in Step 5 must be an equality:

$$\int_{\Pi}\frac{2\pi}{\tau(z)}\, d\mu_{S^*M}(z) \;=\; \int_{\Pi} \mathrm{II}(z)\, d\mu_{S^*M}(z) \;=\; \int_{S^*M} \mathrm{II}(z)\, d\mu_{S^*M}(z).$$

*Step 6a (Exclusion of $\Pi^c$ via straight-line geodesics).*
From the second equality and $\mathrm{II} \ge 0$, we obtain $\int_{\Pi^c} \mathrm{II}(z)\, d\mu_{S^*M}(z) = 0$, hence $\mathrm{II}(z) = 0$ for $\mu_{S^*M}$-almost every $z \in \Pi^c$. Because $\Pi^c$ and $\mu_{S^*M}$ are invariant under the geodesic flow $\Phi_s$, Fubini's theorem implies that for every $T > 0$,

$$\int_{\Pi^c}\left(\int_{-T}^T \mathrm{II}(\Phi_s(z))\, ds\right) d\mu_{S^*M}(z) = \int_{-T}^T \left(\int_{\Pi^c} \mathrm{II}(\Phi_s(z))\, d\mu_{S^*M}(z)\right) ds = 0.$$

Hence for $\mu_{S^*M}$-almost every $z \in \Pi^c$, $\mathrm{II}(\Phi_s(z)) = 0$ for almost every $s \in \mathbb{R}$, and therefore for *all* $s \in \mathbb{R}$ by continuity of $s \mapsto \mathrm{II}(\Phi_s(z))$. For any such $z$, the geodesic $\gamma_z : \mathbb{R} \to M \subset \mathbb{R}^3$ has Euclidean acceleration $\ddot\gamma_z(s) = -\mathrm{II}(\Phi_s(z))\nu(\gamma_z(s)) \equiv 0$, so $\gamma_z(s) = x + s\xi$ is an entire Euclidean straight line contained in the compact surface $M$, which is impossible. Consequently, $\mu_{S^*M}(\Pi^c) = 0$.

*Step 6b (Planar geodesics and torsion identity).*
From the first equality and $\mu_{S^*M}(\Pi^c) = 0$, we have $\int_0^{\tau(z)} |\ddot\gamma_z(s)|\, ds = 2\pi$ for $\mu_{S^*M}$-almost every $z \in S^*M$. By the equality case of Fenchel's theorem [Fen29, Mil50], a closed $C^2$ space curve in $\mathbb{R}^3$ has total curvature $2\pi$ if and only if it is a planar convex curve. Thus the set $D \subset S^*M$ of initial data $(x, \xi)$ whose geodesic $\gamma_{x,\xi}$ lies in an affine 2-plane in $\mathbb{R}^3$ has full Liouville measure, and is therefore dense in $S^*M$.

Along any unit-speed geodesic $\gamma(s)$ on $M$ with $\gamma(0) = x$ and $\gamma'(0) = \xi$, we have:

$\gamma'(0) = \xi$,

$\gamma''(0) = -\mathrm{II}_x(\xi, \xi)\,\nu(x)$,

$\gamma'''(0) = -\left.\frac{d}{ds}\mathrm{II}(\gamma'(s), \gamma'(s))\right|_{s=0}\nu(x) - \mathrm{II}_x(\xi, \xi)\, D_\xi\nu = -(\cdots)\nu(x) - \mathrm{II}_x(\xi, \xi)\, S_x\xi$.

Taking the exterior product in $\Lambda^3 \mathbb{R}^3$ (the $\nu(x)$-component of $\gamma'''(0)$ drops out against $\gamma''(0) \propto \nu(x)$) gives the continuous function $F : S^*M \to \Lambda^3 \mathbb{R}^3$:

$$F(x, \xi) := \gamma'_{x,\xi}(0) \wedge \gamma''_{x,\xi}(0) \wedge \gamma'''_{x,\xi}(0) = \mathrm{II}_x(\xi, \xi)^2 \big(\xi \wedge \nu(x) \wedge S_x\xi\big).$$

On the dense set $D$, $\gamma_{x,\xi}$ lies in a fixed affine plane, so $\gamma'(0), \gamma''(0), \gamma'''(0)$ are coplanar and $F(x, \xi) = 0$. By continuity of $F$, we conclude that $F(x, \xi) = 0$ for *every* $(x, \xi) \in S^*M$.

```{=latex}
\newpage
```

*Step 6c (Rank-0, rank-1, and rank-2 umbilicity, flat faces, and Codazzi).*
Fix an arbitrary point $x \in M$. Since $S_x : T_x M \to T_x M$ is self-adjoint and positive semidefinite ($S_x \ge 0$), let $\{e_1, e_2\}$ be an orthonormal eigenbasis of $T_x M$ with eigenvalues $\kappa_1 \ge \kappa_2 \ge 0$:

*Case $\mathrm{rank}(S_x) = 0$ ($\kappa_1 = \kappa_2 = 0$, e.g. on a flat face):* Then $S_x = 0 \cdot I$, so $x$ is umbilic with $\kappa(x) = 0$.

*Case $\mathrm{rank}(S_x) = 1$ ($\kappa_1 > 0, \kappa_2 = 0$):* Take $\xi := \frac{1}{\sqrt{2}}(e_1 + e_2) \in S_x^*M$. Then $\mathrm{II}_x(\xi, \xi) = \frac{1}{2}\kappa_1 > 0$, while $S_x \xi = \frac{\kappa_1}{\sqrt{2}} e_1$ is not parallel to $\xi$; hence $\xi \wedge \nu(x) \wedge S_x\xi = -\frac{\kappa_1}{2}(e_1 \wedge \nu(x) \wedge e_2) \ne 0$, yielding $F(x, \xi) \ne 0$, a contradiction (algebraic core formalized in \texttt{rank1\_shape\_operator\_excluded}). Thus $\mathrm{rank}(S_x) = 1$ is impossible.

*Case $\mathrm{rank}(S_x) = 2$ ($\kappa_1 \ge \kappa_2 > 0$):* Then $\mathrm{II}_x(\xi, \xi) > 0$ for every $\xi \in S_x^*M$, so $F(x, \xi) = 0$ forces $\xi \wedge \nu(x) \wedge S_x\xi = 0$, i.e. $S_x\xi \parallel \xi$ for every $\xi \in S_x^*M$. Choosing $\xi = \frac{1}{\sqrt{2}}(e_1 + e_2)$ gives $\kappa_1 = \kappa_2$, so $S_x = \kappa(x) I$.

Therefore *every* point $x \in M$ is umbilic: $S_x = \kappa(x) I$ for a smooth function $\kappa \in C^\infty(M)$. By the Codazzi equations on a surface in $\mathbb{R}^3$, $\nabla_X (S Y) - \nabla_Y (S X) - S[X, Y] = 0$ reduces to $(X\kappa) Y - (Y\kappa) X = 0$ for all tangent vector fields $X, Y$, hence $d\kappa \equiv 0$. Since $M = \partial\Omega$ is connected, $\kappa$ is constant on $M$. Because $M$ is compact, $\kappa = 0$ is impossible, so $\kappa = R^{-1} > 0$ is a positive constant and $M$ is a round sphere of radius $R$, i.e. $\Omega = B_R^3$. $\square$

*Remark (Independent Zoll-surface corroboration in $d = 3$).* Let $M \subset \mathbb{R}^3$ be any convex Zoll surface normalized so that every geodesic has minimal period $\tau \equiv 2\pi$. By Weinstein's theorem [Wei74], $|M| = 4\pi$. Then $\mathcal{J}(M) = \frac{1}{2(2\pi)^2} \cdot 2\pi|M| \cdot 1 = \frac{|M|}{4\pi} = 1$, while $C_2(\Omega) = \frac{1}{4\pi}\int_M H\, dS$. Thus $\mathcal{J}(M) < C_2(\Omega)$ is equivalent to $|M| < \int_M H\, dS$, which by $|M| = 4\pi$ is equivalent to $(\int_M H\, dS)^2 > 4\pi|M|$, precisely Minkowski's classical inequality for convex surfaces [Sch14] in $\mathbb{R}^3$, with equality if and only if $M$ is a round sphere.

# Proof of Theorem 3: Non-Convex Curvature Threshold, $d = 3$ Obstruction, and Certified 4D Peanuts {#sec.proof3}

*Proof of Theorem 3.* Parts 1 and 2 are algebraic consequences of Theorem 1 and the curvature duality. Part 3 combines an exact formula for the peanut family with certified interval enclosures.

## Proof of Parts 1 and 2 (Threshold and Dimensional Dichotomy) {#sec.p3-threshold}

By Theorem 1(1),

$$C_2(\Omega) - \mathcal{J}(M) \;\ge\; C_2(\Omega) - \overline{\mathcal{J}}(M) = \alpha_n \left((d - 2)\int_M H(x)\, dS(x) - \frac{1}{|S^{d-2}|}\int_{S^*M} |\mathrm{II}_x(\xi, \xi)|\, d\mu_{S^*M}(x, \xi)\right),$$

where $\alpha_n = \frac{n\omega_n}{2(2\pi)^n} > 0$ and $n - 1 = d - 2$. Whenever $(d - 2)\int_M H\, dS > \frac{1}{|S^{d-2}|}\int_{S^*M}|\mathrm{II}|\,d\mu$, the right-hand side is strictly positive, yielding $\liminf_{\sigma\to\infty}(N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma))/\sigma^{d-2} > 0$ and thus strict asymptotic Steklov Pólya $N_{\mathrm{St}}(\Omega, \sigma) > W_{\mathrm{St}}(\Omega, \sigma)$ for $\sigma \ge \sigma_0(\Omega)$.

Now establish the sharp dimensional dichotomy between $d = 3$ and $d \ge 4$:

*Obstruction in $d = 3$ ($d - 2 = 1$):* At every $x \in M$, the triangle inequality gives

$$\Phi(x) := \frac{1}{|S^1|}\int_{S^1} |\mathrm{II}_x(\xi, \xi)|\, d\theta \;\ge\; \left|\frac{1}{|S^1|}\int_{S^1} \mathrm{II}_x(\xi, \xi)\, d\theta\right| = |H(x)| \;\ge\; H(x).$$

Integrating over $M$ yields $I_\Phi := \frac{1}{|S^1|}\int_{S^*M}|\mathrm{II}|\, d\mu \ge \int_M H\, dS =: I_H$ for every smooth domain $\Omega \subset \mathbb{R}^3$. Moreover, the inequality $I_\Phi > I_H$ is strict whenever the set $\{x \in M : \min(\kappa_1(x), \kappa_2(x)) < 0\}$ has positive area (which holds on every smooth non-convex closed surface $M \subset \mathbb{R}^3$, since smoothness ensures that any point with a negative principal curvature lies in a nonempty open subset where $\kappa_1(x)$ and $\kappa_2(x)$ have opposite signs or $H(x) < 0$). Thus the global curvature-only inequality of Theorem 3(1) is vacuous for non-convex domains in $d = 3$ (formalized under the hypothesis $I_H \le I_\Phi$ in \texttt{d3\_nonconvex\_threshold\_obstruction}). Note that non-convex domains in $d = 3$ can still satisfy $\mathcal{J}(M) < C_2(\Omega)$ (e.g., whenever $\mu(\Pi) = 0$ and $\int_M H > 0$), but proving it requires information about $\Pi$, not the $\Pi$-blind bound $\overline{\mathcal{J}}(M)$.

*$C^2$-open margin in $d \ge 4$ ($d - 2 \ge 2$):* On any smooth bounded convex domain $\Omega \subset \mathbb{R}^d$ ($d \ge 4$), $|\mathrm{II}| = \mathrm{II}$, so the left-to-right ratio equals $d - 2 \ge 2 > 1$. Because both $\int_M H\, dS$ and $\frac{1}{|S^{d-2}|}\int_{S^*M}|\mathrm{II}|\, d\mu$ are continuous functionals of $M$ in the $C^2$ topology, the strict inequality persists throughout a $C^2$-open neighborhood of every smooth convex body.

## Exact Formula and Certified 4D Non-Convex, Non-Mean-Convex Peanuts (Part 3) {#sec.p3-peanut}

Consider the smooth star-shaped axisymmetric hypersurface $M_\varepsilon \subset \mathbb{R}^4$ ($d = 4$, $n = 3$) given in spherical coordinates $(r, \theta, \phi)$ ($\theta \in [0, \pi]$, $\phi \in S^2$) by

$$r(\theta) = 1 + \varepsilon P_2(\cos\theta) = 1 + \frac{\varepsilon}{2}(3\cos^2\theta - 1), \qquad \varepsilon \in [0, 2),$$

where $\varepsilon = 0$ is the reference unit sphere.

Because $r(\theta) \ge 1 - \varepsilon/2 > 0$ for all $\theta \in [0, \pi]$, $M_\varepsilon$ is smoothly embedded. Setting $t := \cos\theta \in [-1, 1]$ (with even symmetry $t \leftrightarrow -t$), we have

$$\begin{aligned}r(t) &= 1 + \frac{\varepsilon}{2}(3t^2 - 1), \qquad (r'(\theta))^2 = 9\varepsilon^2 t^2(1 - t^2), \qquad r''(\theta) = 3\varepsilon(1 - 2t^2),\\ W(t) &:= \sqrt{r(t)^2 + 9\varepsilon^2 t^2(1 - t^2)}.\end{aligned}$$

The principal curvatures of the hypersurface of revolution $M_\varepsilon \subset \mathbb{R}^4$ are the meridian curvature $\kappa_1(t)$ (multiplicity $1$) and the latitudinal curvature $\kappa_2(t)$ (multiplicity $2$):

$$\begin{aligned}\kappa_1(t) &= \frac{r(t)^2 + 18\varepsilon^2 t^2(1 - t^2) - 3\varepsilon r(t)(1 - 2t^2)}{W(t)^3},\\ \kappa_2(t) &= \frac{r(t) + 3\varepsilon t^2}{r(t)\, W(t)} \;>\; 0 \quad (\forall\, t \in [0, 1]),\end{aligned}$$

with normalized mean curvature $H(t) = \frac{1}{3}(\kappa_1(t) + 2\kappa_2(t))$ and surface area element $dS = 4\pi r(t)^2 \sqrt{1 - t^2}\, W(t)\, dt$ on $t \in [-1, 1]$.

At the equatorial waist $\theta = \pi/2$ ($t = 0$), $r(0) = 1 - \varepsilon/2$, $r'(0) = 0$, $r''(0) = 3\varepsilon$, giving the exact rational values

$$\kappa_1(\pi/2) = \frac{1 - \frac{7}{2}\varepsilon}{(1 - \varepsilon/2)^2}, \qquad \kappa_2(\pi/2) = \frac{1}{1 - \varepsilon/2}, \qquad H(\pi/2) = \frac{\kappa_1(\pi/2) + 2\kappa_2(\pi/2)}{3}.$$

In particular (verified in exact arithmetic by the rational verifier and by the Lean module \texttt{CurvatureDuality}, see Sections 8 and 9):

At $\varepsilon = 7/10$: $\kappa_1(\pi/2) = -\frac{580}{169} \approx -3.43195$, $\kappa_2(\pi/2) = \frac{20}{13} \approx +1.53846$, and $H(\pi/2) = -\frac{20}{169} \approx -0.11834 < 0$ (strictly negative mean curvature on an open equatorial belt).

At $\varepsilon = 1$: $\kappa_1(\pi/2) = -10$, $\kappa_2(\pi/2) = 2$, and $H(\pi/2) = -2 < 0$.

On the fiber $S^2$ at a point with principal curvatures $(\kappa_1, \kappa_2, \kappa_2)$ and $\kappa_2 > 0$, writing $\xi = (\cos\alpha, \sin\alpha\,\eta)$ ($u = \cos\alpha \in [-1, 1]$) yields the *exact elementary closed-form formula*

$$\begin{aligned}\Phi(\kappa_1, \kappa_2) &:= \frac{1}{|S^2|}\int_{S^2} |\kappa_1\cos^2\alpha + \kappa_2\sin^2\alpha|\, d\sigma \\ &= \int_0^1 |\kappa_2 + (\kappa_1 - \kappa_2)u^2|\, du = \begin{cases} H & \text{if } \kappa_1 \ge 0, \\[4pt] \dfrac{4}{3}\dfrac{\kappa_2^{3/2}}{\sqrt{\kappa_2 - \kappa_1}} - H & \text{if } \kappa_1 < 0. \end{cases}\end{aligned}$$

Consequently, the Theorem 3 curvature ratio is the purely algebraic 1D ratio

$$\begin{aligned}R(\varepsilon) &:= \frac{2\int_{M_\varepsilon} H\, dS}{\int_{M_\varepsilon} \Phi\, dS} \\ &= \frac{2\int_0^1 H(t)\, r(t)^2\sqrt{1 - t^2}\, W(t)\, dt}{\int_0^1 \Phi(t)\, r(t)^2\sqrt{1 - t^2}\, W(t)\, dt}.\end{aligned}$$

A standalone zero-libm, zero-FMA C99 interval certifier (using outward-rounded IEEE-754 interval arithmetic with two-branch interval hull across inflection-crossing bins) produces certified enclosures (byte-identical between the unoptimized and optimized builds). Table 1 lists the exact waist curvatures and the certified enclosure of the curvature ratio $R(\varepsilon)$ for five values of $\varepsilon$.

| $\varepsilon$ | $\kappa_1(\pi/2)$ | $H(\pi/2)$ | Enclosure of $R(\varepsilon)$ | Domain type |
|-----:|-------:|-------:|----------------:|-----------|
| $0$ | $1$ | $1$ | $[1.999378397,\ 2.000621797]$ | convex ball |
| $4/10$ | $-5/8$ | $5/8$ | $[1.979394606,\ 1.984479465]$ | non-convex |
| $6/10$ | $-110/49$ | $10/49$ | $[1.913635256,\ 1.920647737]$ | non-convex |
| $7/10$ | $-580/169$ | $-20/169$ | $[1.893977219,\ 1.897847259]$ | not mean-convex |
| $1$ | $-10$ | $-2$ | $[1.888052707,\ 1.892780265]$ | not mean-convex |

: Exact waist curvatures and certified enclosures of the ratio $R(\varepsilon)$ for the four-dimensional peanut family. Every enclosure lies above $1$.

Every enclosure in Table 1 lies strictly above $1$, so the sufficient condition of Theorem 3(1) holds for all five members of the family, including the two with negative mean curvature at the waist. This proves Theorem 3(3). $\square$

# Proof of Theorem 4: Exterior Steklov Asymptotic Pólya {#sec.proof4}

*Proof of Theorem 4.* The exterior problem is handled by the same microlocal argument as Theorem 1, with the signs of the curvatures reversed.

In exterior Fermi collar coordinates $x(y, s) = y + s\nu(y)$ ($s \ge 0$ into $\Omega^c$), the outward unit normal to $\Omega^c$ is $\nu_{\mathrm{ext}} = -\nu$, which reverses the signs of the shape operator, second fundamental form, and mean curvature:

$$S^{\mathrm{ext}}_y = -S_y, \qquad \mathrm{II}^{\mathrm{ext}}_y = -\mathrm{II}_y, \qquad H^{\mathrm{ext}}(y) = -H(y).$$

Applying Step 1 to $A_{\mathrm{ext}} := \mathcal{D}_{\mathrm{ext}} + P_{0,\mathrm{ext}} > 0$ (where $P_{0,\mathrm{ext}} \in \Psi^{-\infty}(M)$ is the finite-rank projection onto $\ker \mathcal{D}_{\mathrm{ext}}$, zero whenever $\Omega^c$ is connected) gives principal symbol $a_{1,\mathrm{ext}}(y, \xi') = |\xi'|_{g_M}$ and subprincipal symbol

$$a_{0,\mathrm{ext}}^{\mathrm{sub}}(y, \xi') = +\frac{n}{2} H(y) - \frac{\mathrm{II}_y(\xi', \xi')}{2|\xi'|_{g_M}^2} = -a_0^{\mathrm{sub}}(y, \xi').$$

Therefore the global subprincipal Weyl coefficient of $\mathcal{D}_{\mathrm{ext}}$ is exactly $-C_2(\Omega)$, while the geodesic flow on $(M, g_M)$ and hence $\mathcal{J}(M)$ are unchanged. Running Steps 2-4 verbatim for $A_{\mathrm{ext}}$ establishes Theorem 4(1):

$$\begin{aligned}-C_2(\Omega) - \mathcal{J}(M) \;\le\; {}& \liminf_{\sigma\to\infty}\frac{N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}}\\ \le\; {}& \limsup_{\sigma\to\infty}\frac{N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma)}{\sigma^{d-2}} \;\le\; -C_2(\Omega) + \mathcal{J}(M).\end{aligned}$$

For any smooth bounded convex domain $\Omega \subset \mathbb{R}^d$:

*In $d \ge 4$ ($n \ge 3$):* By Step 5, $-C_2(\Omega) + \mathcal{J}(M) \le -\frac{d-3}{d-2}C_2(\Omega) < 0$, yielding strict $N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) < W_{\mathrm{St}}(\Omega, \sigma)$ for all $\sigma \ge \sigma_0^{\mathrm{ext}}(\Omega)$.

*In $d = 3$ ($n = 2$), non-ball convex domains:* By Theorem 2(3), $\mathcal{J}(M) < C_2(\Omega)$ strictly, so $-C_2(\Omega) + \mathcal{J}(M) < 0$ strictly, again yielding strict $N_{\mathrm{St}}^{\mathrm{ext}}(\Omega, \sigma) < W_{\mathrm{St}}(\Omega, \sigma)$ for all $\sigma \ge \sigma_0^{\mathrm{ext}}(\Omega)$.

*Exact exterior ball spectrum (all $d \ge 3$):* On $\mathbb{R}^d \setminus \overline{\mathbb{B}^d}$, the decaying harmonic extension of a degree-$k$ spherical harmonic $Y_k$ ($k \ge 0$) is $u_k(r, \omega) = r^{-(k + n - 1)} Y_k(\omega)$, with outward exterior normal derivative $-\partial_r u_k|_{r=1} = (k + n - 1) Y_k$. Thus the exterior Steklov eigenvalues of $\mathbb{B}^d$ are $\sigma_k^{\mathrm{ext}} = k + n - 1$ ($k = 0, 1, 2, \dots$) with multiplicity $\dim \mathcal{H}_k(\mathbb{R}^d) = \binom{k+n}{n} - \binom{k+n-2}{n}$. For any $\sigma \ge 0$ with $m := \lfloor \sigma \rfloor$:

If $m < n - 1$, then $N_{\mathrm{St}}^{\mathrm{ext}}(\mathbb{B}^d, \sigma) = 0 \le W_{\mathrm{St}}(\mathbb{B}^d, \sigma)$ (strict for $\sigma > 0$).

If $m \ge n - 1$, summing $k$ from $0$ to $m - n + 1$ telescopes to

$$N_{\mathrm{St}}^{\mathrm{ext}}(\mathbb{B}^d, \sigma) = \binom{m + 1}{n} + \binom{m}{n} = \frac{2m + 2 - n}{n!}\prod_{j=0}^{n-2}(m - j).$$

Because $n \ge 2$, we have $2m + 2 - n \le 2m$ (strict iff $n \ge 3$) and $1 \le m - j \le m$ for all $0 \le j \le n - 2$, giving

$$N_{\mathrm{St}}^{\mathrm{ext}}(\mathbb{B}^d, \sigma) \;\le\; \frac{2}{n!} m^n \;\le\; \frac{2}{n!}\sigma^n = W_{\mathrm{St}}(\mathbb{B}^d, \sigma)$$

for every $\sigma \ge 0$ and every $d \ge 3$, with strict inequality for all $\sigma > 0$ whenever $d \ge 4$. Expanding in $m = \sigma - f$ gives $N_{\mathrm{St}}^{\mathrm{ext}}(\mathbb{B}^d, \sigma) - W_{\mathrm{St}}(\mathbb{B}^d, \sigma) = \frac{-n(n-2) - 2nf}{n!}\sigma^{n-1} + O(\sigma^{n-2})$, attaining both exterior bounds $[-n^2/n!, -n(n-2)/n!]$ with exact equality.

Specializing to $d = 3$ ($n = 2$): $N_{\mathrm{St}}^{\mathrm{ext}}(\mathbb{B}^3, \sigma) = \lfloor \sigma \rfloor^2$ (for all $\sigma \ge 0$, including $\sigma < 1$), which equals $W_{\mathrm{St}}(\mathbb{B}^3, \sigma) = \sigma^2$ at *every* integer $\sigma \in \mathbb{N}$ (and on $B_R^3$, at every $R\sigma \in \mathbb{N}$). This proves Theorem 4(2)-(4). $\square$

# Negative Results and Sharpness of the Hypotheses {#sec.negative}

(1) *Why $d = 2$ fails (sharpness of $d \ge 3$):* In dimension $d = 2$ ($n = 1$), $H = \kappa$ and $\mathrm{II}(\xi, \xi)/|\xi|^2 = \kappa$, so $a_0^{\mathrm{sub}} = -\frac{1}{2}\kappa + \frac{1}{2}\kappa \equiv 0$ identically (equivalently $C_2(\Omega) = 0$). On the unit disk $\mathcal{D}_{\mathrm{int}} = \sqrt{-\Delta_{\partial\Omega}}$ exactly, so the second Weyl term vanishes and $N_{\mathrm{St}}(\Omega, \sigma) - W_{\mathrm{St}}(\Omega, \sigma) = O(1)$ oscillates around $0$. Explicitly, on the unit disk $\mathbb{B}^2$ ($W_{\mathrm{St}}(\mathbb{B}^2, \sigma) = 2\sigma$, eigenvalues $0$ with mult $1$ and $k \ge 1$ with mult $2$),

$$N_{\mathrm{St}}(\mathbb{B}^2, \sigma) - W_{\mathrm{St}}(\mathbb{B}^2, \sigma) = 2\lfloor\sigma\rfloor + 1 - 2\sigma = 1 - 2\{\sigma\} \in (-1, 1],$$

which is strictly negative on every interval $(m + \frac{1}{2}, m + 1)$ (formalized for $\sigma = m + 3/4$ in the Lean theorem \texttt{disk\_d2\_polya\_failure}). Thus strict asymptotic Steklov Pólya fails even on $\mathbb{B}^2$, and the dimensional threshold $d \ge 3$ is sharp.

(2) *An interior-exterior operator comparison $\mathcal{D}_{\mathrm{int}} \le \mathcal{D}_{\mathrm{ext}}$ fails even on smooth convex oblate spheroids:* Unlike Laplacian scattering duality on convex obstacles (where $H_0 \le H_{\mathrm{int}}^D \oplus H_{\mathrm{ext}}^D$), the Steklov problem does not admit a universal operator inequality $\mathcal{D}_{\mathrm{int}} \le \mathcal{D}_{\mathrm{ext}}$ even for strictly convex smooth domains in $\mathbb{R}^3$. Consider the oblate spheroid $E_c := \{x_1^2 + x_2^2 + (x_3/c)^2 < 1\} \subset \mathbb{R}^3$ ($c \in (0, 1)$, $s_0 := c/\sqrt{1-c^2}$) and the linear boundary test function $f(x) := x_3$. In oblate spheroidal coordinates ($x_3 = a\sinh\xi\cos\eta$, $\rho = a\cosh\xi\sin\eta$, $a = \sqrt{1-c^2}$, boundary $\sinh\xi_0 = s_0$), the exact interior harmonic extension is $u_{\mathrm{int}}(\xi, \eta) = c(\sinh\xi / s_0)\cos\eta$, while the exact decaying exterior harmonic extension is $u_{\mathrm{ext}}(\xi, \eta) = c(g(\sinh\xi) / g(s_0))\cos\eta$ with $g(s) := 1 - s\mathrm{arccot}(s)$ (satisfying $((1+s^2)g')' = 2g$ and $g(s) = \frac{1}{3s^2} + O(s^{-4})$ as $s \to \infty$). Both extensions share the identical normal metric factor on $\partial E_c$, giving the exact closed-form ratio

$$\frac{\langle \mathcal{D}_{\mathrm{int}} f, f \rangle_{L^2(\partial E_c)}}{\langle \mathcal{D}_{\mathrm{ext}} f, f \rangle_{L^2(\partial E_c)}} = \frac{g(s_0)}{-s_0 g'(s_0)} = \frac{1 - s_0\mathrm{arccot}(s_0)}{s_0\left(\mathrm{arccot}(s_0) - \frac{s_0}{1 + s_0^2}\right)}.$$

At $c = 1/2$ ($s_0 = 1/\sqrt{3}$, $\mathrm{arccot}(s_0) = \pi/3$), this ratio equals

$$\frac{3\sqrt{3} - \pi}{\pi - \frac{3\sqrt{3}}{4}} \;>\; 1.115 \;>\; 1$$

(certified via Machin's formula with a 15-digit outward enclosure, see Section 9), and it is unbounded as $c \to 0^+$. This shows that this particular scattering-type comparison does not reach the result; the argument here uses Fenchel-Liouville duality instead.

(3) *Non-effectiveness of $\sigma_0(\Omega)$:* Because the microlocal limit passage in Step 4 takes $\sigma \to \infty$ for each fixed $(L, \varepsilon, \delta)$ before sending $\delta \to 0$, $\varepsilon \to 0$, $L \to \infty$, the threshold $\sigma_0(\Omega)$ in Theorems 1, 3, and 4 is non-effective. Making $\sigma_0(\Omega)$ effective or proving all-$\sigma$ Steklov Pólya for general convex bodies remains an open problem.

# Standalone Lean 4 Algebraic Verification {#sec.lean}

The algebraic layer of the proofs, namely the ordered-field identities behind the ball values, the Fenchel-Liouville constant arithmetic, the curvature threshold and the exact peanut waist curvatures, is checked in a standalone zero-Mathlib Lean 4 package (toolchain v4.36.0). **Formalization scope caveat:** the package does not formalize the microlocal analysis, the Duistermaat-Guillemin wave-trace argument, Fenchel's theorem, the Codazzi equations, or the spherical-harmonic multiplicities of the ball. These enter the master assembly theorems as explicit hypotheses, and the package verifies that the stated conclusions follow from them with the correct constants. Table 2 summarizes the checks.

| Check | Scope | Outcome |
|---|---|---|
| Build | 6 Lean files, 1,299 lines | Pass (12 jobs) |
| Axiom audit | 28 audited theorems | Standard Lean 4 kernel axioms only; 0 `sorry`; 0 `native_decide` |
| Kernel check | `leanchecker` on the full package | Pass (exit code 0) |

: Build, axiom, and independent kernel verification of the standalone zero-Mathlib Lean 4 algebraic package.

The package consists of a root file, four modules and an axiom-audit file `AxiomsCheck.lean`:

- *Ordered-field foundation:* `OrderedField` defines an ordered-field abstraction and a concrete exact-rational model of it, without Mathlib, which serves as a constructive consistency witness for every later theorem.
- *Ball asymptotics:* `BallAsymptotics` formalizes the exact interior and exterior ball counts, the all-$\sigma$ inequalities of Theorems 2 and 4, and the failure of the inequality for the unit disk in $d = 2$.
- *Curvature duality:* `CurvatureDuality` formalizes the Fenchel-Liouville constant bookkeeping, the $d = 3$ umbilic rigidity, the non-convex curvature threshold and its $d = 3$ obstruction, and the exact waist curvatures of the four-dimensional peanuts at $\varepsilon = 7/10$ and $\varepsilon = 1$.
- *Master assembly:* `MasterAssembly` combines the above with the analytic inputs, stated as hypotheses, into the convex, non-convex and exterior conclusions, together with a concrete consistency check on the four-dimensional ball.

Representative audited declarations include:

- `ball_interior_all_sigma_nat`
- `ball_interior_strict_d_ge_4_nat`
- `ball_exterior_all_sigma_nat`
- `ball_fenchel_equality`
- `disk_d2_polya_failure`
- `fenchel_convex_enclosure`
- `fenchel_d3_nonball_strict`
- `rank1_shape_operator_excluded`
- `nonconvex_curvature_threshold`
- `d3_nonconvex_threshold_obstruction`
- `peanut_4d_eps07_k1_exact`
- `peanut_4d_eps10_waist_exact`
- `steklov_polya_master_convex`
- `steklov_polya_master_nonconvex`
- `steklov_polya_master_exterior`

All 28 exported declarations depend solely on standard Lean 4 kernel axioms (two of them on none) and pass independent kernel checking with exit code 0; exact file paths, declaration names, and commands are given in `lean/README.md` of the companion repository.

# Verification Suite and Interval Certificates {#sec.numerics}

All compiled verification programs in the companion repository were built and executed on Linux x86\_64 with strict floating-point contraction disabled and fused multiply-add instructions disabled (confirmed by disassembly in both unoptimized and optimized builds), and the C99 certifier links no mathematical library. Its outputs from the unoptimized and optimized builds are byte-identical, and all source, Lean and result SHA-256 digests are archived and cross-checked deterministically.

## Exact-Rational Verification {#sec.num-exact}

A Python verifier using only exact rational arithmetic runs four checks. It confirms the closed-form ball constants of Theorem 2 for $d = 3, \dots, 20$, the telescoping identities for the ball counting functions for $d = 3, \dots, 12$ and $m = 0, \dots, 50$, the failure of $N_{\mathrm{St}} \ge W_{\mathrm{St}}$ for the unit disk in $d = 2$ for $m = 0, \dots, 99$, and the exact waist curvatures of the peanuts in Table 1. All four checks pass.

## Interval Certification of the Peanut Family {#sec.num-peanut}

The C99 certifier evaluates the integrals $\int_M H\,dS$ and $\int_{S^*M}|\mathrm{II}|\,d\mu$ for the peanuts $r(\theta) = 1 + \varepsilon P_2(\cos\theta)$ by outward-rounded interval arithmetic with $4096$ to $16384$ subintervals, and it certifies the curvature ratio at $\varepsilon \in \{0, 4/10, 6/10, 7/10, 1\}$ against the thresholds stated in Table 1. At $\varepsilon = 0$ the domain is the unit ball and the ratio is certified in $[1.999378, 2.000622]$, in agreement with the exact value $2 = d - 2$. These certificates are statements about the listed parameters only, and the passage from them to the open neighborhoods of Theorem 3 is not claimed.

## Ball Enclosures and the Oblate Spheroid {#sec.num-ball}

Table 3 lists the interior and exterior enclosures of Theorems 2 and 4 for $d = 3, \dots, 10$, computed from the closed forms $[\frac{d-3}{(d-2)!}, \frac{d-1}{(d-2)!}]$ and their negatives, next to the finite-frequency values of $(N - W_{\mathrm{St}})/m^{d-2}$ at $m = 200$ obtained from the exact ball multiplicities.

| $d$ | Interior envelope | Exterior envelope | Interior, $m=200$ | Exterior, $m=200$ |
|---|---|---|---|---|
| 3 | [0, 2] | [-2, 0] | 2.005000 | 0.000000 |
| 4 | [0.500000, 1.500000] | [-1.500000, -0.500000] | 1.510858 | -0.499167 |
| 5 | [0.333333, 0.666667] | [-0.666667, -0.333333] | 0.676308 | -0.331254 |
| 6 | [0.125000, 0.208333] | [-0.208333, -0.125000] | 0.213391 | -0.123343 |
| 7 | [0.033333, 0.050000] | [-0.050000, -0.033333] | 0.051839 | -0.032578 |
| 8 | [0.006944, 0.009722] | [-0.009722, -0.006944] | 0.010229 | -0.006706 |
| 9 | [0.001190, 0.001587] | [-0.001587, -0.001190] | 0.001699 | -0.001133 |
| 10 | [0.000174, 0.000223] | [-0.000223, -0.000174] | 0.000244 | -0.000162 |

: Interior and exterior asymptotic enclosures for the unit ball, and the finite-frequency values at $m = 200$.

Figure 2(a) plots the ball enclosures of Table 3 multiplied by $(d-2)!$ on a linear axis, so that the interior bars are $[d-3, d-1]$, and Figure 2(b) shows the margins by which the four-dimensional peanuts clear the criterion of Theorem 3.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_ball_and_peanut_margins.pdf}
\caption{(a) Interior and exterior enclosures for the unit ball, $d = 3, \dots, 10$, with the finite-frequency values at $m = 200$ marked; all quantities are multiplied by $(d-2)!$, so the plotted values are $(d-2)!$ times those of Table 3. (b) Certified enclosures of the curvature ratio for the four-dimensional peanut family, together with the threshold $1$; the enclosures are narrower than the markers, which therefore appear as points.}
\end{figure}

As Table 3 and Figure 2 show (the plotted values are $(d-2)!$ times the tabulated ones), the finite-frequency values at $m = 200$ sit slightly outside the asymptotic enclosures, for instance $2.005$ against $[0, 2]$ in $d = 3$ and $1.510858$ against $[0.5, 1.5]$ in $d = 4$. This is consistent with the enclosures bounding the limit superior and limit inferior rather than every finite value, and it is the reason the enclosures should not be read as uniform bounds. For the oblate spheroid with semi-axis ratio $c = 1/2$ in $d = 3$, the certifier encloses the ratio $\langle \mathcal{D}_{\mathrm{int}} f, f\rangle / \langle \mathcal{D}_{\mathrm{ext}} f, f\rangle$ for $f = x_3$ in $[1.115060485695682, 1.115060485695713]$, using a $15$-digit outward enclosure of $\pi$ from Machin's formula.

# Concluding Remarks {#sec.concluding}

The paper shows that the second Weyl term of the Steklov counting function on a smooth convex domain in $\mathbb{R}^d$, $d \ge 3$, is controlled by extrinsic curvature alone, without any hypothesis on closed geodesics of the boundary, and that this yields $N_{\mathrm{St}} > W_{\mathrm{St}}$ for large $\sigma$. The statement is asymptotic and the threshold is not effective, so it does not settle the all-$\sigma$ Pólya inequality for general convex domains, which remains open. The criterion of Theorem 3 reaches beyond convexity in $d \ge 4$ but is empty for non-convex domains in $d = 3$, and the exterior statement of Theorem 4 differs between $d = 3$ and $d \ge 4$.

An effective bound for $\sigma_0(\Omega)$ in terms of geometric data would require quantitative remainder estimates for the enclosure of Section 3; the present argument does not provide one.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-steklov-asymptotic-fenchel-liouville (DOI: 10.5281/zenodo.25472015).

The archived verification repository has four main directories (further files, such as the figures and the licence and citation files, sit at its top level):

- `code/`: the C99 interval certifier, the exact-rational Python verifier, the figure generator and a build-and-verify script.
- `results/`: logs of the certifier and verifier, the Lean build log, the axiom audit, the kernel check and SHA-256 digests.
- `lean/`: the standalone zero-Mathlib Lean 4 package.
- `intro/`: the accessible companion introduction and its figures.

Reproduction commands, tool versions and expected outputs are given in the repository `README.md`, and `code/build_and_verify.sh` rebuilds the certifier, runs the verifier and compares the outputs.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to the authors of the foundational spectral-geometry and harmonic-analysis literature cited below, especially G. Pólya, A. Girouard, I. Polterovich, L. Provenzano, J. Stubbe, and J. D. Vaaler, whose work informed this study, as well as the maintainers of the Lean 4 toolchain.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

[CGGS24] B. Colbois, A. Girouard, C. Gordon, D. Sher, "Some recent developments on the Steklov eigenvalue problem", Rev. Mat. Complut. 37 (2024), 1-161. https://doi.org/10.1007/s13163-023-00480-3

[DG75] J. J. Duistermaat, V. W. Guillemin, "The spectrum of positive elliptic operators and periodic bicharacteristics", Invent. Math. 29 (1975), 39-79. https://doi.org/10.1007/BF01405172

[Fen29] W. Fenchel, "Über Krümmung und Windung geschlossener Raumkurven", Math. Ann. 101 (1929), 238-252. https://doi.org/10.1007/BF01454836

[GP17] A. Girouard, I. Polterovich, "Spectral geometry of the Steklov problem", J. Spectr. Theory 7 (2017), 321-359. https://doi.org/10.4171/JST/164

[GS88] T. E. Gureev, Yu. G. Safarov, "Exact asymptotics of the spectrum of the Laplace operator on a manifold with periodic geodesics", Trudy Mat. Inst. Steklov. 179 (1988), 36-53.

[Hor85] L. Hörmander, "The Analysis of Linear Partial Differential Operators IV", Grundlehren der mathematischen Wissenschaften 275, Springer, Berlin, 1985.

[HW24] F. He, L. Wang, "Upper bound of the counting function of Steklov eigenvalues", arXiv:2411.07566 (2024), preprint. https://arxiv.org/abs/2411.07566

[Liu15] G. Liu, "Asymptotic expansion of the trace of the heat kernel associated to the Dirichlet-to-Neumann operator", J. Differential Equations 259 (2015), 2499-2545. https://doi.org/10.1016/j.jde.2015.03.029

[LU89] J. M. Lee, G. Uhlmann, "Determining anisotropic real-analytic conductivities by boundary measurements", Comm. Pure Appl. Math. 42 (1989), 1097-1112. https://doi.org/10.1002/cpa.3160420804

[Mil50] J. W. Milnor, "On the total curvature of knots", Ann. of Math. 52 (1950), 248-257. https://doi.org/10.2307/1969467

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Vol. II, Patterns of Plausible Inference, Princeton University Press, Princeton, 1954.

[Pro26] L. Provenzano, "Remarks on Weyl-type bounds for Steklov eigenvalues", arXiv:2608.09632 (2026), preprint. https://arxiv.org/abs/2608.09632

[PrSt19] L. Provenzano, J. Stubbe, "Weyl-type bounds for Steklov eigenvalues", J. Spectr. Theory 9 (2019), 349-377. https://doi.org/10.4171/JST/250

[PS15] I. Polterovich, D. A. Sher, "Heat invariants of the Steklov problem", J. Geom. Anal. 25 (2015), 924-950. https://doi.org/10.1007/s12220-013-9451-4

[Saf88] Yu. G. Safarov, "Asymptotics of a spectral function of a positive elliptic operator without a nontrapping condition", Funktsional. Anal. i Prilozhen. 22 (1988), no. 3, 53-65.

[Sch14] R. Schneider, "Convex Bodies: The Brunn-Minkowski Theory", 2nd ed., Encyclopedia of Mathematics and its Applications 151, Cambridge University Press, 2014.

[See67] R. T. Seeley, "Complex powers of an elliptic operator", Proc. Sympos. Pure Math. 10 (1967), 288-307.

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Wei74] A. Weinstein, "On the volume of manifolds all of whose geodesics are closed", J. Differential Geom. 9 (1974), 513-517.
