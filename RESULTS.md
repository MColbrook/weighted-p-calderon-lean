# Mathematical results and Lean entry points

This guide follows the 17 named results in Matthew J. Colbrook's *Global uniqueness for the weighted p-Calderón problem*. The [Challenge](PalomarWeightedCalderon/Challenge.lean) states 26 main comparison goals. The [Solution](PalomarWeightedCalderon/Solution.lean) proves them. Several paper results have multiple formal clauses. [AllPaperClaims](PalomarWeightedCalderon/AllPaperClaims.lean) also imports the auxiliary estimates and the one-dimensional result.

The statements and their expanded definitions in the Challenge give the precise quantifiers, spaces and constants. This guide explains how to read them.

## Main conclusions

For a positive weight $\gamma$, the equation is
$$
\operatorname{div}\bigl(\gamma |\nabla u|^{p-2}\nabla u\bigr)=0.
$$
The weak nonlinear Dirichlet-to-Neumann map acts on the trace space
$X_p=W^{1-1/p,p}(\partial\Omega)$. Its pairing with a boundary test $h$ is
$$
\langle\Lambda_{\gamma,p}f,h\rangle
=\int_\Omega \gamma |\nabla u_f|^{p-2}\nabla u_f\cdot\nabla H\,dx,
\qquad \operatorname{Tr}H=h.
$$
Here $u_f$ is the weak Dirichlet solution and $H$ is a Sobolev extension of $h$.

**Global uniqueness (Theorem 1.1).** Let $\Omega\subset\mathbb R^n$ be bounded, connected and smooth, with $n\ge3$. Fix a known real exponent $1<p<\infty$, $p\ne2$, and two smooth strictly positive weights on $\overline\Omega$. Equality of their full weak nonlinear DN maps for every Sobolev trace datum implies equality of the weights. The formal conclusion gives equality on $\overline\Omega$.

**Noncritical solutions (Theorem 1.2).** Let $n\ge2$, $1<p<\infty$, $O\subset\mathbb R^n$ be open, $K\subset O$ compact, and $\gamma$ smooth and strictly positive on $O$. There is an open neighbourhood $W$ of $K$, with compact closure contained in $O$, and a real smooth solution on $W$ with $|\nabla u|>0$ throughout $W$. Both the classical equation and the weak compact-test equation are included. Applied to the closure of a bounded smooth domain, this gives a smooth real Dirichlet datum whose solution is noncritical through the closed domain. This construction includes $p=2$. The original coefficient need only be smooth on the given open set. The proofs construct the auxiliary extensions they use.

**One-background uniqueness (Theorem 6.1).** Under the dimension, domain, exponent and weight assumptions of Theorem 1.1, take one common real smooth boundary datum $f$. Assume the first weight's solution has nonvanishing gradient on $\overline\Omega$. Equality of the nonlinear flux at $f$, together with equality of the full quadratic reduced-energy form on every real smooth boundary variation, implies equality of the weights. The second background may have interior critical points.

**A fixed finite family (Corollary 6.3).** Also fix $0<\alpha<1$ and a nonempty class $\mathcal K$ of smooth positive weights, compact in the big $C^{1,\alpha}(\overline\Omega)$ topology. There are $N\ge1$ smooth real boundary data and a uniform $c>0$ such that each weight has a solution for at least one of these data with $|\nabla u|\ge c$ on $\overline\Omega$. For two weights in the class, equality of the full DN germs at all these data implies equality of the weights. Each germ is equality on an open neighbourhood in the real big $C^{2,\alpha}(\partial\Omega)$ space, with values in $X_p^*$. Each of these finitely many germs specifies a map on a neighbourhood.

## Named-result map

Every declaration below is in the namespace `PalomarPaper` and is proved in [Solution.lean](PalomarWeightedCalderon/Solution.lean). The displayed names omit that common namespace.

| Paper result | Mathematical content | Lean declaration names |
|---|---|---|
| Theorem 1.1 | Global uniqueness from the full weak nonlinear DN map. | `palomar_nonlinear_DN_global_uniqueness` |
| Theorem 1.2 | Local smooth noncritical solution near any compact set and a smooth Dirichlet consequence. | `palomar_noncritical_solution`<br>`palomar_smooth_noncritical_Dirichlet_datum` |
| Theorem 2.1 | Two-sided second reduced-energy variation, extension-independent quadratic form, its conormal interpretation and localized $H^{1/2}\to H^{-1/2}$ boundedness. | `palomar_second_variation` |
| Corollary 2.2 | In a regular boundary collar, comparison with a smooth uniformly elliptic extension differs by a smooth kernel. Full classical symbols agree where the cutoff is one. | `palomar_boundary_symbol_in_regular_collar` |
| Proposition 3.1 | Periodic cell kernel and range, complex transport equivalence, normalized uniqueness and local simultaneous amplitude/phase/cell solution. | `palomar_cell_periodic_kernel`<br>`palomar_cell_periodic_range`<br>`palomar_cell_transport_complex_equivalence`<br>`palomar_cell_transport_normalized_unique`<br>`palomar_cell_transport_local_triple` |
| Lemma 3.2 | Finite approximation of arbitrary order, $O(h^{M+1})$ normalized residual at every fixed scaled derivative order, and a positive normalized-gradient floor. | `palomar_finite_approximation` |
| Proposition 3.3 | A real conjugated right inverse on nested coordinate domains, with $C/(h\sqrt{K_c})$ $L^2$ control and interior $H_h^s\to H_h^{s+2}$ control of order $h^{-1}$. | `palomar_conjugated_right_inverse` |
| Lemma 3.4 | Quadratic composition difference estimate in the same $H^m$ order as the vector inputs on $\mathbb R^n$, for $n\ge2$ and integer $m>n/2$, $0<\delta\le1$, smooth coefficients with derivative bounds through order $2m+2$, and vector inputs whose combined $L^\infty$ norm is at most $\delta$. | `palomar_quadratic_composition` |
| Theorem 4.1 | Compactly supported $L^2$ sources on boundary-accessible regular components determine unique global form elements, local $H^1$ representatives and symmetric Green kernels with both source identities. | `palomar_weighted_green_source` |
| Theorem 4.2 | In dimension $n\ge3$, for $p>1$, $p\ne2$, a common full weighted variational boundary form for both backgrounds, the regularity assumptions detailed below and matching original inward normal metric jets give a common exterior collar and a full coupled source operator for each background. For corresponding exterior loads, the exterior solution components agree; the Green kernels agree at corresponding exterior point pairs off the diagonal. | `palomar_normal_jet_green_comparison` |
| Theorem 5.1 | In dimension $n\ge3$, smooth positive definite metrics in common harmonic coordinates continue across a smooth interface when the metrics and their two-variable local Green kernels agree on the known side. | `palomar_local_metric_continuation` |
| Lemma 5.2 | Local Green singularity, smooth difference from a local Dirichlet kernel, and the exact dilation law. Uniform separated rescaled derivative bounds use $n\ge3$. | `palomar_local_green_singularity_and_dilation` |
| Lemma 5.3 | In dimension $n\ge2$, under the connectedness and nested ball hypotheses detailed below, poles in a nonempty open set separated from the observation point span exactly the admissible second jets. Finitely many poles suffice. | `palomar_local_green_second_jets` |
| Corollary 5.4 | Matched local Green functions give paired harmonic Hessian frames and paired harmonic coordinates under the continuation hypotheses. | `palomar_paired_green_hessians`<br>`palomar_paired_green_coordinates` |
| Theorem 6.1 | Uniqueness from one nonlinear flux and the full quadratic form, with noncriticality assumed for one background. | `palomar_flux_quadratic_global_uniqueness` |
| Lemma 6.2 | In dimension $n\ge3$, for $p>1$, local rigidity of a given smooth map pulling back the target linearized metric to the source metric, for smooth positive weights and smooth noncritical solutions. The boundary and overlap versions have the additional hypotheses detailed below. | `palomar_boundary_gauge_identity`<br>`palomar_overlap_gauge_identity` |
| Corollary 6.3 | A finite family of noncritical backgrounds with a uniform gradient floor for a compact coefficient class, and uniqueness from full big-Hölder DN germs. | `palomar_finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness` |

The argument proceeds from the noncritical construction and second variation through boundary symbols, accessible Green kernels, metric continuation and gauge removal. Proposition 3.1 includes the coupled Cauchy–Riemann transport equation, with the weighted moments and the factor $-1/(\pi p)$ fixed by the chosen profile normalization.

In Lemma 3.4, write $Q_C$ for Lean's `quadraticReaction`. The difference $Q_C(U)-Q_C(V)$ belongs to $H^m(\mathbb R^n;\mathbb R^n)$, the same Sobolev space as the vector inputs $U$ and $V$. Its tame bound combines their $H^m$ and $L^\infty$ norms. The one-derivative loss in the transformed PDE occurs in the separate step of applying a spatial derivative to this vector nonlinearity, giving an $H^{m-1}$ estimate.

For Theorem 4.2, let $\Omega$ be a smooth bounded domain in dimension $n\ge3$, with $p>1$, $p\ne2$. The weights $\gamma_1,\gamma_2$ are smooth on a neighbourhood of $\overline\Omega$ and strictly positive on $\overline\Omega$. Lean uses background vector fields $a_i$ (the gradients $\nabla u_i$ in applications). Each $a_i$ is continuous on $\overline\Omega$, nonzero at every point of $\partial\Omega$, and smooth on its own boundary-accessible regular region. This region, `boundaryJoinedRegular`, is the union of connected components of $\Omega\cap\{a_i\ne0\}$ whose closures meet $\partial\Omega$.

The same form $B$ must satisfy `IsWeightedBoundaryForm` for both $(\gamma_i,a_i)$ with localization factor $\eta\equiv1$. This identifies $B$ with each background's full weighted variational boundary form: it is a bounded symmetric nonnegative $H^{1/2}$ boundary form whose quadratic values on all smooth boundary variations are the corresponding weighted variational costs. A chosen `OriginalInwardNormalFamily` must also satisfy `OriginalFamilyNormalJetsMatch`, matching the inward normal metric jets at every order. Under these assumptions the theorem constructs a common exterior collar and a full coupled source operator separately for each background. For corresponding exterior loads, it proves agreement of the exterior solution components under the collar identification. The comparison uses the first projection of each coupled solution, expressed in Lean by `(d₁.source ...).1` and `(d₂.source ...).1`; the interior components belong to their respective weighted form spaces. Its Green kernels extend into the respective boundary-accessible regular regions and agree off the diagonal at corresponding exterior point pairs. Smoothness on those interior regular regions is a separate hypothesis in addition to the collar jet data.

For Lemma 5.3, the ambient set $S\subset\mathbb R^n$ is open and connected, the metric is smooth and positive definite on $S$, and the kernel and distribution satisfy the stated `MetricGreenData` hypotheses. There are centers $c_{\mathrm{in}},c_{\mathrm{out}}$ and radii $r,R>0$ such that
$$
\overline{B(c_{\mathrm{in}},r)}\subset B(c_{\mathrm{out}},R),
\qquad
\overline{B(c_{\mathrm{out}},R)}\subset S.
$$
The observation point $P$ lies in $B(c_{\mathrm{in}},r)$. The pole set $U$ is nonempty and open, satisfies $U\subset B(c_{\mathrm{in}},r)$, and has $P\notin\overline U$. Thus both the observation point and all poles are in this common inner ball, compactly nested inside the outer ball in $S$. These are the local geometry and separation assumptions of the selected theorem.

Both versions of Lemma 6.2 assume $n\ge3$, $p>1$, open source and target sets $U_s,U_t$, smooth strictly positive weights $\gamma_s,\gamma_t$ and smooth solutions $u_s,u_t$ with nonvanishing gradients on their respective open sets. They start with a given smooth map $F$ sending $U_s$ into $U_t$. Write $g_i=\texttt{linearizedMetric}(p,\gamma_i,\nabla u_i)$. On the region specified for each version, the required metric pullback identity is
$$
g_s(x)=DF(x)^{\mathsf T}\,g_t(F(x))\,DF(x).
$$

In the boundary version, the weak equations hold on $U_s\cap\Omega$ and $U_t\cap\Omega$ for a smooth bounded domain $\Omega$. The map sends $U_s\cap\Omega$ into $\Omega$, fixes $U_s\cap\partial\Omega$ pointwise, and satisfies the metric pullback identity throughout $U_s\cap\Omega$. The original Dirichlet values and outward nonlinear normal fluxes agree on $U_s\cap\partial\Omega$. For every $P\in U_s\cap\partial\Omega$, the conclusion gives an open neighbourhood $W\subset U_s$ of $P$ such that $W\cap\Omega$ is connected and $F=\mathrm{id}$, $u_s=u_t$ and $\gamma_s=\gamma_t$ hold on $W\cap\Omega$.

In the overlap version, the weak equations hold throughout $U_s$ and $U_t$, and the metric pullback identity holds throughout $U_s$. There is an open set $O\subset U_s$ on which $F=\mathrm{id}$ and $u_s=u_t$. The contact point must satisfy $P\in U_s\cap\overline O$. The conclusion gives a ball $B(P,r)\subset U_s$, $r>0$, on which $F=\mathrm{id}$, $u_s=u_t$ and $\gamma_s=\gamma_t$.

## The interval assertion

The introductory one-dimensional assertion is proved in [Analysis/FullPaperOneDimensionalDN.lean](Analysis/FullPaperOneDimensionalDN.lean), with entry point `PalomarPaper.one_dimensional_DN_integral_dependence`.

For $I=(a,b)$, $a<b$, $p>1$ and a smooth positive weight on $[a,b]$, put
$$
R_p(\gamma)=\int_a^b\gamma(t)^{-1/(p-1)}\,dt>0.
$$
For endpoint values $(A,B)$, the constant flux is
$j=R_p(\gamma)^{1-p}J_p(B-A)$, where $J_p(t)=|t|^{p-2}t$ with its continuous value $J_p(0)=0$. The DN pairing with endpoint test values $(C,D)$ is $j(D-C)$. The formal result includes weak forward existence and this formula for all Sobolev trace data and tests. Equal resistance therefore gives equality of the full nonlinear DN maps.

The distinct globally smooth positive weights $\gamma_1(t)=e^t$ and $\gamma_2(t)=e^{1-t}$ on $(0,1)$ have equal resistance and the same full DN map for every $p>1$. The companion declarations `PalomarPaper.sameNonlinearDN_interval_of_resistance_eq` and `PalomarPaper.exists_distinct_interval_weights_same_fullDN` expose these conclusions separately.

## Quantitative correction endpoints

The two additional comparison goals describe the contraction estimate and the correction it produces.

- `PalomarPaper.palomar_literal_conjugated_correction_ball_bounds` concerns the composition $T(v)=-R(S(f+N(M(Ev))))$. Under its stated operator-norm, smallness and quadratic difference hypotheses, it proves the quantitative Lipschitz bound, contraction factor at most $1/2$, and invariance of the same closed ball. Those hypotheses are explicit auxiliary estimates.
- `PalomarPaper.palomar_closed_finite_nonlinear_corrections` constructs the finite profile, coordinate diffeomorphism and correction for the original equation. For admissible Sobolev orders and remainder order $M>1+d/2$ in physical dimension $d\ge2$, it gives normalized gradient estimates and a separate physical gradient lower bound, as specified below.

Write $y=\Phi(x)$ for the flattening coordinates and $Z_h(y)=r(y)e_0+h\nabla_y r(y)$ (`relativeCorrectionGradient` in Lean). On the transformed closure $\overline D$, the two bounds are
$$
\|Z_h(y)\|\le C h^{M-d/2},
\qquad
\|(D\Phi(\Phi^{-1}y))^*Z_h(y)\|\le C h^{M-d/2}.
$$
These are normalized gradient estimates. If $u_{\mathrm{app}}$ is the finite approximation before adding the correction, then $u(x)-u_{\mathrm{app}}(x)=e^{y_0/h}r(y)$. The chain rule gives the physical gradient difference
$$
\nabla u(x)-\nabla u_{\mathrm{app}}(x)
=\frac{e^{y_0/h}}{h}(D\Phi(x))^*Z_h(y),
\qquad x=\Phi^{-1}(y),
$$
and hence its norm is at most $(e^{y_0/h}/h)C h^{M-d/2}$ on that closure. The separately stated lower bound $\|\nabla u(\Phi^{-1}y)\|>e^{y_0/h}/(8h)$ is for the physical gradient itself.

The correction $r$ in the latter result is globally $C^2$. The composed physical wave is $C^\infty$ on the inverse-flattened **open** domain and solves both the classical and weak equations there. The sharp estimates hold on the transformed closure. Smoothness across that boundary is not asserted.

## Conventions that matter

- The quadratic form in Theorem 2.1 is the reduced-energy second variation. Its degenerate $p>2$ and singular $1<p<2$ form spaces allow interior critical points. Variations supported on a regular boundary patch use smooth extensions supported in its collar. If the collar covers the entire boundary, all smooth real variations are allowed.
- Accessible Green kernels are constructed from the global weighted form. Their local smooth ellipticity on regular components does not assume global uniform ellipticity through critical points.
- Right-inverse estimates prescribe no boundary condition. The finite approximation and domains are fixed first, then $K_c$, then the small-$h$ threshold. Constants may depend on those fixed choices and derivative orders, while remaining independent of $h$.
- Physical dimensions may appear in Lean as `m + 1` or `n + 2`. The hypotheses on these expressions encode the dimension restrictions stated above.
