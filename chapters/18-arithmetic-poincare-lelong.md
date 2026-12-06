# Arithmetic Poincaré–Lelong

This companion to [§18.7](18-auditing-the-published-layer-case-studies.md#187-arithmetic-hilbertsamuel-through-small-sections)
explains the identity that moves a degree-zero metric change across the
log norm of a section. On the complex fibre, it produces a weighted zero
divisor and a smooth curvature integral. Over the integers, a section can
also vanish along an entire fibre at a prime. The complex identity accounts
for the horizontal components.

## Motivation

In an intersection recursion one can cut by the divisor of a section and
correct the result at infinity by integrating its log norm. Changing a metric
also changes the curvature forms in that integral. Start with a smooth
metric weight $v$. Moving its two derivatives to the log norm of the
section produces a current with a smooth part and a part supported on the
zeros. The latter remembers orders of vanishing even though the zeros
occupy a set of volume zero.

## First example

The section $X_1^2$ of $\mathcal O(2)$ on $\mathbb P^1$ has a double zero
at $[1:0]$. In the coordinate $z=X_1/X_0$, its log norm for the standard
projective metric is $2\log|z|-\log(1+|z|^2)$. The first term produces twice
the point mass at $0$. The second contributes curvature of total mass
$-2$. Both are needed, since the derivative of a distribution on a
compact curve pairs to zero against the constant $1$. We compute the
identity with a nonconstant test function below.

## Definitions and normalization

Let $Y$ be a complex manifold of dimension $d$. Write
$D=dd^c=(i/\pi)\partial\bar\partial$, with
$d^c=(i/(2\pi))(\bar\partial-\partial)$. In one coordinate $z=x+iy$,
$Dq=(\Delta q)/(2\pi)\,dx\wedge dy$. Use the complex orientation, for
which $i\,dz\wedge d\bar z=2\,dx\wedge dy$.

In a nonvanishing holomorphic frame $e$ of a smooth Hermitian line bundle,
put $\phi=-\log\|e\|$. Then $s=f e$ has log norm
$\ell=\log\|s\|=\log|f|-\phi$ off its zero set. A change $e'=g e$
changes $\phi$ by $-\log|g|$. The logarithm of the modulus of a holomorphic unit
is locally the real part of a holomorphic logarithm. Thus $D\phi$ glues to
the first Chern form $c_1(A)$, a smooth closed real $(1,1)$-form.
The squared-norm convention uses $-\log\|e\|^2=2\phi$ with
$(i/(2\pi))\partial\bar\partial$. Both conventions assign mass $1$ to a
simple zero when the operator and weight are paired in this way.
[Demailly, Chapter V, (13.2)](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf)

Let $E=\sum_k m_k E_k$ be an effective divisor with simple normal crossing
support. Its components are smooth hypersurfaces, and at each point its
equation in some holomorphic coordinates is a unit times powers of distinct
coordinates. Its current $[E]$ acts on a smooth compactly supported
$(d-1,d-1)$-form $\eta$ by $\sum_k m_k\int_{E_k}\eta|_{E_k}$.
A locally integrable function gives a distribution by integration.
With the current convention for derivatives,
$\langle D\ell,\eta\rangle=\int_Y\ell D\eta$. This is the distributional
extension of transferring two derivatives by Stokes.

### Lemma 1. The logarithm has unit mass

**[Expository]** In the sense of currents, $D\log|z|=\delta_0$ on
$\mathbb C$. In a complex coordinate chart of dimension $d$,
$D\log|z_j|=[z_j=0]$.

**Proof.** For a smooth compactly supported test function $q$ on the plane,
integrate $\log r\,\Delta q$ on $\varepsilon<r<R$, with the outer circle
beyond the support. Since $\Delta\log r=0$ there, Green's formula leaves the
inner boundary integral of
$\log r\,\partial_\nu q-q\,\partial_\nu\log r$. The outward normal of the
annulus there is $-\partial_r$. The integral becomes
$\int_0^{2\pi}(-\varepsilon\log\varepsilon\,\partial_r q+q)
(\varepsilon e^{i\theta})\,d\theta$, which tends to $2\pi q(0)$.
The omitted disk contributes a vanishing integral because
$\int_0^\varepsilon r|\log r|\,dr\to0$. Division by $2\pi$ gives the mass.

For the chart identity use $\log|z_j|$ as a locally integrable function in
the transverse variable and apply Fubini. Derivatives in the other variables
vanish distributionally because the function is constant in those directions.
In the normal coordinate the planar calculation evaluates the tangential part
of the test form at $z_j=0$. The complex orientation induces the complex
orientation on the slice, giving its integral with positive coefficient one.
Each power $z_j^m$ multiplies the logarithm and hence the slice current by
$m$. At the generic point of a smooth algebraic branch, the quotient by
the $m$th power of a uniformizer has a filtration with $m$ residue-field
quotients. This is the same multiplicity expressed as length. $\square$

### Lemma 2. The curvature term and integration by parts

**[Expository]** Suppose $Y$ is compact without boundary of complex dimension
$n+1$. Let $A,L_1,\ldots,L_n$ have smooth Hermitian metrics. Suppose $s$ is a
holomorphic section of $A$, nonzero on each component and with simple normal
crossing zero support. Set $\Omega=c_1(L_1)\wedge\cdots\wedge c_1(L_n)$,
using $1$ when $n=0$. For every real smooth $v$,

$$
\int_Y \ell\,Dv\wedge\Omega
=\sum_k m_k\int_{E_k}v\,\Omega|_{E_k}
-\int_Y v\,c_1(A)\wedge\Omega .
$$

**Proof.** In a chart adapted to the divisor, $f=u\prod_j z_j^{m_j}$ with
$u$ holomorphic and nowhere zero. The logarithm is locally integrable by
the disk estimate and Fubini. Off the coordinate hyperplanes it is a sum
of $m_j\log|z_j|$ and $\log|u|$. The equality holds as distributions, and
$D\log|u|=0$. Lemma 1 applied term by term yields the local current equality
$D\ell=[E]-c_1(A)$. The two sides agree in every frame and hence globally,
by testing with a partition of unity. At a crossing the logarithms still
add, so the only slice terms are the individual hypersurface currents.

The closed pure-type form $\Omega$ satisfies
$\partial\Omega=\bar\partial\Omega=0$, so $D(v\Omega)=Dv\wedge\Omega$.
For smooth $\ell$ one may transfer first $\partial$ and then
$\bar\partial$ by Stokes. The first transfer gives
$\int \ell\,\partial\bar\partial(v\Omega)=-\int\partial\ell\wedge
\bar\partial(v\Omega)$, and the second uses
$\bar\partial\partial=-\partial\bar\partial$ to yield
$\int\partial\bar\partial\ell\wedge v\Omega$.
For locally integrable $\ell$ the same equality defines the derivative of
the current. Pairing $D\ell$ against $v\Omega$ proves the formula.
The two derivative transfers give a positive pairing. The minus sign comes
from subtracting the local metric weight in $\ell=\log|f|-\phi$ and
survives the transfer. $\square$

The proof covers the SNC situation used on the resolution. The classical
current equation for a general divisor uses integration over the regular
parts with their divisor multiplicities. Demailly gives the general scalar
and line-bundle statements. Gillet and Soulé use the squared-norm Green
current $-\log\|s\|^2$. With the squared-norm operator, applying it to that
current and adding the divisor gives curvature.
[Demailly, Chapter III, (2.15), and Chapter V, (13.2)](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf) ·
[Gillet and Soulé, §1.3.1, p. 103](https://www.numdam.org/item/PMIHES_1990__72__93_0/)

## The arithmetic statement and its dictionary

Use a finite set of blocks $K$ with finite index sets $\iota(k)$ and put
$S=\mathbb Z[X_{k,i}]$. In the archive $P$ is an ideal of the multigraded
ring `MRing ι`. The hypotheses of `ArithmeticPoincareLelongFormula` are
`IsArithVar P (n + 2)`, `IsSmoothHerm` for each $L_j$ and for $A,B$,
`B.a = 0`, and `IsSectionOn P A s`. Here $L$ has $n$ entries.
The first hypothesis requires nonempty $K$, a relevant multihomogeneous
prime $P$, zero contraction to $\mathbb Z$, and
$\dim(S/P)=n+2+|K|$. Relevance means that in each block some coordinate
lies outside $P$. The resolving manifold has complex dimension $n+1$.
The section hypothesis requires a multihomogeneous polynomial of
nonnegative multidegree equal to `A.a`, with $s\notin P$.

A `HermLine` is specified by its degree vector and a positive homogeneous
function $h$ on tuples with every block nonzero. Smoothness is the
smoothness of $h$ there. For block scalings $z_k\mapsto c_k z_k$,
$h_A$ is multiplied by $\prod_k|c_k|^{a_A(k)}$. The polynomial modulus
scales by the same factor. Hence $\log\|s\|=\log(|s(z)|/h_A(z))$
off the zeros. In a local holomorphic lift the potential is $\log h_A$,
and its changes on overlaps are sums of real parts of holomorphic
logarithms. The degree-zero hypothesis makes $v=\log h_B$ itself
invariant under scaling. Its curvature slot thus represents $Dv$.
The archive uses the real-valued `Real.log`, which takes value zero at
zero. The current calculation uses its almost-everywhere representative.

Write $I_Q(\boldsymbol\phi;g)$ for `ptsIntegral Q` with potentials
$\boldsymbol\phi$ and weight $g$. Its definition chooses a good linear
projection on Segre coordinates (one with no projective base point on $Q$),
sums the weighted mixed densities on local sheets over an affine base,
and integrates over the base. It defaults to zero in the absence of a
good projection. In the proof the projection exists and the comparison
applies. The divisor support is the finite set of relevant minimal primes
of $P+(s)$. Write $b_W$ for `multAt (P ⊔ Ideal.span {s}) W`,
the localized quotient length recorded as a natural number and cast to a
real. Write $W_{\rm hor}$ under the sum for the primes in this support
that contract to zero in $\mathbb Z$.

The equality in `InterSt.lean:76–84` is

$$
 I_P((v,\operatorname{pot}L);\log\|s\|)
 =\sum_{W_{\rm hor}} b_W I_W(\operatorname{pot}L;v)
   - I_P((\log h_A,\operatorname{pot}L);v).
$$

| In the formula | On the resolving manifold or in the divisor sum |
|---|---|
| `pot L`, with entries $\log h_{L_j}$ | The $n$ curvature factors of $\Omega$ |
| `Fin.cons (log ∘ B.h) (pot L)` | The $n+1$ factors of $Dv\wedge\Omega$ |
| `logNorm A s` | $\ell=\log|f|-\phi_A$ in a holomorphic lift |
| `multAt (P ⊔ Ideal.span {s}) W` | Algebraic length, transported through the weighted cycle identity |
| `ptsIntegral W (pot L) (log ∘ B.h)` | Integration in complex dimension $n$ with weight $v$ |
| The subtracted `ptsIntegral` on $P$ | $v\,c_1(A)\wedge\Omega$ in dimension $n+1$ |

For the density coefficient, let $H_j$ be the complex Hessian of the
$j$th potential in $d$ complex coordinates. The real-Hessian formula in
A2 gives the $\partial_{z_i}\partial_{\bar z_l}$ matrix up to transpose,
which preserves the determinant. The top power of one form $D\phi$
has real-coordinate density $d!(2/\pi)^d\det H$. With $d$ potential
slots, take the coefficient of $t_1\cdots t_d$ in
$\det(\sum_j t_jH_j)$. In degree $d$ the alternating sum of evaluations
over subsets extracts exactly this coefficient: a monomial missing a
variable cancels, and the only monomial using every variable has all
exponents one. The code divides that sum by $d!$ in `mdisc` and
multiplies by $d!$ in `maDens`. This gives the wedge density without an
additional factorial. The density in dimension zero is $1$, and in one
dimension it is $(2/\pi)\partial_z\partial_{\bar z}\phi=\Delta\phi/(2\pi)$.
The integral is over the full complex fibre with no extra conjugation factor.

These are definitions and a comparison of conventions. See A2
`BirationalGeometry/InterSt.lean:9–15,60–84`,
`BirationalGeometry/IsIntersectionFamily.lean:25–77,83–98,116–151`,
`BirationalGeometry/IsSemipositiveOn.lean:206–222`,
`AnalyticForms/MaIntEmpty.lean:22–41`, and
`AnalyticForms/PotentialTheory/IsPotentialOfFun.lean:109–145`.
The source roots and pin are given below.


## The conditional arithmetic bridge

**Theorem 3 [Lean, read].** With the hypotheses on $P,L,A,B,s$ above,
the equality follows from the six supplies of
`arithmeticPoincareLelong_of`. These are `ResExistsStatement`,
`ResBridgeStatement`, `GoodProjExistsStatement` and
`ResDivPushStatement` on the arithmetic side, and
`PoincareLelongStatement` and `SNCInducedAtlasStatement` in
`ReciprocityTheory.AnForm.M`. The first gives a log resolution
adapted to the chosen ideal, the second compares sheet and atlas
integrals, and the third gives good projections for the comparison.
The analytic inputs give the integral identity and a finite holomorphic
atlas on each SNC component with a holomorphic inclusion. The last
supply compares the resolved and horizontal divisor sums with multiplicities.

**Proof.** The ideal $(s)$ is multihomogeneous and contains $s\notin P$.
Apply `ResExistsStatement` at $e=n+1$ to obtain an ideal $J\subseteq(s)$
and `AnLogRes P J (n + 1)`, with $J$ still multihomogeneous and not
contained in $P$. Wherever the section vanishes, all elements of $J$
vanish, since each is a multiple of $s$. Thus the `snc` field of the
resolution applies to the lifted section and gives components $E_k$
with exponents $m_k$.

Let $\widetilde Y$ be the resolving manifold and
$\widetilde\phi_A,\widetilde\phi_{L_j}$ the local `potOf` weights from its
holomorphic lifts. Let $\widetilde v$ be the diagonal pullback of $v$.
Homogeneity and positivity give the section and potential compatibilities.
For the degree-zero weight, the diagonal value agrees near each point
with the weight of a fixed local lift, by orbit compatibility. Thus
$\widetilde v$ is smooth and its Hessian agrees with the Hessian of the
first potential in the corresponding atlas slot. The lifted log norm
is the analytic `logNormSec`.

Any two good projections compare to the same atlas integral by
`ptsIndep_of` and `ResBridgeStatement`. Use `ptsIntegral_eq_mInt` to
express the left-hand side as that atlas integral, then use the germ and
log-norm identifications just described to write its first potential as
$\widetilde v$. This is the rewrite named `e2`. Take the component atlases
from `SNCInducedAtlasStatement` and apply `PoincareLelongStatement`.
The result is the atlas version of Lemma 2 on $\widetilde Y$.

For the divisor term, `ResDivPushStatement` identifies the entire weighted
sum on $\widetilde Y$ with
$\sum_{W_{\rm hor}}b_W I_W(\operatorname{pot}L;v)$.
Here $m_k$ is a coefficient on the resolution and $b_W$ is a length
downstairs. The comparison is an equality of sums, accounting for the
maps of components and their sheets.

For the curvature term, the comparison takes a section log norm as its
weight. Use the constant section $1$ of $B^{-1}$ with metric function
$h_B^{-1}$ and degree vector zero. It is a section on $P$ because $P$ is
proper, and its log norm is $\log(1/h_B^{-1})=v$. Apply
`ptsIntegral_eq_mInt` in the reverse direction with first curvature
potential $\widetilde\phi_A$ and weight $\widetilde v$. This is `e3`.
Substituting these identifications in the analytic equality gives the
arithmetic identity, preserving its subtraction. $\square$

See A2 `BirationalGeometry/InterRed.lean:129–183` for the proof,
lines 24–58 for the comparisons, and lines 115–127 for the pushforward
statement. The degree-zero identities are in `InterRedA.lean:12–41,101–140`.
The lift data and norm compatibility are in `InterRes.lean:24–78` and
`InterRedC.lean:48–80`.

## Worked calculations

### Projective polynomials and the double zero

Use the real area element $dx\,dy$ on the chart $X_0=1$.
For $\mathcal O(d)$ take $h_A(X)=(|X_0|^2+|X_1|^2)^{d/2}$.
A homogeneous polynomial section of degree $d$ has affine representative
$f(z)$ of degree $k\le d$. In the opposite coordinate $w=1/z$ its
representative is $w^d f(1/w)$, which vanishes at infinity to order $d-k$.
A factor $(z-a)^m$ contributes $m\delta_a$. This accounts for all $d$
zeros with multiplicity, including infinity.

The weight $\tfrac12\log(1+|z|^2)$ has curvature
$\omega=dx\,dy/(\pi(1+|z|^2)^2)$ since its complex Hessian is
$1/(2(1+|z|^2)^2)$. In polar coordinates the integral of $\omega$ is
$\int_0^\infty 2r/(1+r^2)^2\,dr=1$. Curvature on $\mathcal O(d)$
is $d\omega$. In particular $s=X_1^2$ gives $D\ell=2\delta_0-2\omega$.

To check the sign with a nonconstant test, put $t=|z|^2/(1+|z|^2)$ and
$v=1-t$. This weight is smooth on the whole sphere and is the logarithm
of the degree-zero homogeneous function $h_B=\exp(v)$. Here
$v(0)=1$, $\ell=\log t$, and a radial integral against $\omega$ uses
$dt$ on $[0,1]$. In the radial variable $q=|z|^2$ one has
$v=(1+q)^{-1}$ and $\Delta v=4(d/dq)(q\,dv/dq)$, so
$Dv=(4t-2)\omega$. The left side at $n=0$ is
$\int_0^1(4t-2)\log t\,dt=1$, using
$\int_0^1\log t\,dt=-1$ and $\int_0^1 t\log t\,dt=-1/4$.
The right side is $2v(0)-2\int_0^1(1-t)\,dt=2-1=1$.
For the sheet integral on the projective line use the identity projection
on the two homogeneous coordinates. The fibre over the affine coordinate
$z$ has one sheet, represented by $(1,z)$. On the horizontal point use
projection by $X_0$, which is nonzero there. The base is zero-dimensional
and the empty potential list gives evaluation at its single point. The
choice of these good projections for the comparisons is justified by
`ptsIntegral_eq_at` under its named supplies.

### A vertical component and a degree check

Use the same projective line over $\mathbb Z$ with $P=(0)$ in
$\mathbb Z[X_0,X_1]$. There is one block, the quotient ring has
dimension $3=0+2+1$, and the zero ideal is a relevant horizontal prime.
Replace $s$ by $p^a X_1^2$ for a rational prime $p$ and $a\ge1$.
It is still a nonzero homogeneous section of degree $2$. The divisor
has the horizontal prime $(X_1)$ with length $2$ and the vertical prime
$(p)$ with length $a$. Localizing at $(X_1)$ makes $p$ a unit and leaves
a quotient by $X_1^2$. Localizing at $(p)$ makes $X_1$ a unit and leaves
a quotient by $p^a$. At these height-one primes the local rings are
discrete valuation rings, and successive powers of the uniformizers
compute the lengths.

The equation $p=0$ has no complex point. On the complex fibre the new
log norm is $\ell+a\log p$ almost everywhere. The change on the left
is $a\log p\int_Y Dv=0$ by Stokes, or by integrating $4t-2$ on $[0,1]$
in this example. The right side is still $2-1=1$.

`DegreeStatement` uses weight $1$ and compares a top complex curvature
mass with a finite-fibre geometric degree at $p$. On this model take $e=1$
and $L_1=\mathcal O(1)$. The complex mass is $\int\omega=1$. On the
finite side, $\operatorname{divSupp}(0,p)$ consists of $(p)$ with
quotient length $1$ for the ideal generated by $p$. The degree of
$\mathcal O(1)$ on $\mathbb P^1_{\mathbb F_p}$ is $1$. In `geoNum`
one cuts by either relevant coordinate and obtains a single point of
multiplicity one. Setting the remaining coordinate to $1$ leaves
$\mathbb F_p$, of $\mathbb Z$-length $1$. This gives $1$ on each side.
The fibre formula uses the ideal generated by $p$, independent of the
section $p^a X_1^2$, and its values are degrees without logarithmic weights.

The arithmetic intersection recursion `recR` uses the separate vertical
factor $\operatorname{geoNum}(W)\log(\operatorname{charOf} W)$ times
the section multiplicity, alongside a horizontal recursive term and a
subtracted archimedean integral. Theorem 3 is an identity in a smooth
test weight. For $v=0$, all terms of Theorem 3 vanish while the degree
check still gives $1$. Adding that fibre degree to one side would break
the equality. [A2 locations and reading limits](../sources/SOURCES.md#ch18-arithmetic-poincare-lelong-sources)

## Remarks on producers and consumers

**The analytic route.** `PLLocalStatement.lean:27` calls
`PLAux.pl_global`. The latter uses compactness and a partition of unity
to sum local formulas with their restrictions to the $E_k$.
`MIntSumCont.lean:155–205` converts the coordinate slices to component
integrals. `IsCompatChartChart.lean:163,205–249` invokes
`log_norm_integral_formula_snc` and uses local symmetry on the smooth
cutoff metric. `ProjectiveLineZeroFormHolds.lean:41–75` splits the unit
and coordinate powers and calls the individual coordinate formula.
`GreenCoord.lean:87–121` reduces the normal derivative to
$\Delta/(2\pi)$ and applies the planar Green identity along the
normal fibre. The coordinate-integral bridge in
`HasCompactSupportCompHypInclAt.lean:191–212`
uses the tangential mixed density on the resulting slice. The
[planar Green companion](18-planar-green-and-logarithmic-mass.md)
reads the polar proof, its integrability inputs and the parameter-slice
radius. The [cofactor companion](18-cofactor-reduction-and-mixed-logarithmic-density.md) reads the smooth exchange, the polarized minor and the constant-coefficient tangential cancellation. Partitions, chart changes and further integrability inputs retain their inherited status here.

**Reducing the supply list.** `InterRedE.lean:21–25` fixes
`goodProjExists`, leaving five explicit supplies.
`InterRedZ.lean:12–21` fills the SNC-atlas slot with `sncInducedAtlas`
and then the analytic identity with `poincareLelong`.
`InterHironaka.lean:7–21` uses `resBridge` and constructs the existence
input from `GFLogStC` and `FinTypeQE`. It still takes `ResDivPushStatement`.
The intersection-side `PoincareLelongAlt.proof` supplies that slot
through `resDivPush_of` with `PtsIntegrableStatement`,
`DivPushResSideStatement` and `DivPushPointStatement`. The latter two
compare resolved component integrals with fibre integrals and identify
the weighted fibre densities almost everywhere. The [divisor pushforward
companion](18-divisor-pushforward-and-fibre-densities.md) follows
the common projection and the proof that assembles these inputs.
See `InterDivPush.lean:6–9`, `InterDivPushA.lean:47–70` and
`Heights/Intersections/ImportsTail.lean:10–13`.

**What reads the result.** `PDeLeSemiPos.lean:79–135` takes the
arithmetic identity as `hPL1` and applies it to smooth degree-zero
regularizations on both sides. For the second section $s'$, its
first test weight is $v_\varepsilon=\tfrac12\log(\|s'\|^2+\varepsilon)$,
with $\varepsilon>0$ and degree zero. The two calls exchange the roles
of the sections. It takes Stokes, additive first slots and
limit and curvature inputs independently. In the Published path,
`GlobalTheory.CompanionTheory.Ar.Pub.PoincareLelong` is a name for the
arithmetic proposition. `thmIExists` passes it to the same regularization
producer, uses section-space symmetry in the swap step, and combines
further inputs to obtain intersection existence. The arithmetic
intersection-system constructor additionally takes `ResKStatement`
and uses degree and coordinate data and mixed-field contraction.
See `Metrics₂/PoincareLelong.lean:6–7`,
`MetricProofs/IntersectionExistsOfPoincareLelong.lean:142–164` and
`MetricProofs/ArithIntersectionSystemOfPoincareLelong.lean:42–48`.

**Archive and reading level.** The cited source is Levent Alpöge with
Claude's archive A2, joined `lean.tar.gz` SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
The `BirationalGeometry/` references expand under
`src/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/` and
`AnalyticForms/` under `src/ReciprocityTheory/`.
`Heights/` here starts under `src/GroundTheory/HeightsAndTheta/`.
`Metrics₂/` and `MetricProofs/` start under
`src/Development/AutomorphicSpectrum/PublishedTheorems/` and
`src/Development/AutomorphicSpectrum/Proofs/`, respectively.
Theorem 3 has a local author-level proof-body reading. The wrappers and
the specified analytic and consumer call sites were read at their stated
scope. Resolution construction, projection and bridge producers,
the component-atlas producer and deeper analytic supplies retain their
reading boundaries. The [divisor pushforward companion](18-divisor-pushforward-and-fibre-densities.md) reads
the common divisor projection and the assembly. Its resolution-side
integral and weighted point-density inputs remain [Open] for full source review. The
classical proofs and examples are [Expository]. Kernel replay,
`Main` reachability, and proof-wide assessment are separate questions.
[Source register](../sources/SOURCES.md#ch18-arithmetic-poincare-lelong-sources) ·
[Chapter 16](16-open-problems-and-what-remains.md)
