# Fundamental domains and covolume integration

*Chapter 17 companion. Living draft.*

## Motivation

In shifted lattice Poisson summation, integrating a periodic function against a character over one cell gives an integral with units of volume. Its Fourier coefficient on the quotient is an average. Where does the conversion factor enter when the basis is oblique? The coordinate map pushes ambient volume to a multiple of coordinate Lebesgue measure. Evaluating the pushforward on the unit box identifies the multiple before any Fourier argument. [Shifted lattice Poisson](17-shifted-lattice-poisson.md#unfolding-a-fourier-coefficient)

## A sheared cell

Use the same lattice as in the Poisson chapter. Its basis columns are $(2,0)$ and $(1/2,1)$, so $B(s,t)=(2s+t/2,t)$. The cell has sections of length $2$ at heights $0\le y<1$, with $y/2\le x<2+y/2$. Integrating $1$ over the cell gives $2$ and integrating $1$ over the coordinate square gives $1$. The factor $2$ also applies when the integrand varies across the cell. We will compute a polynomial integral and then test the Fourier normalization on translated and rebased cells.

## Definitions

Let $I$ be a finite index set, possibly empty, and $V$ a finite-dimensional real inner-product space with its Borel measurable structure. Write $dy$ for Euclidean Lebesgue measure, normalized by any orthonormal coordinates, and $dt$ for product Lebesgue measure on $\mathbb R^I$. For a real basis $e=(e_i)_{i\in I}$ of $V$, put
$$
B(t)=\sum_{i\in I}t_i e_i,\quad \psi=B^{-1},\quad
\Lambda=B(\mathbb Z^I),\quad Q=[0,1)^I,\quad F=\psi^{-1}(Q).
$$
Here $\psi^{-1}(Q)$ denotes a preimage, equivalently the image $B(Q)$. Set $v_\Lambda=dy(F)$, interpreted as a real number once its finiteness is established. For a measure $\mu$, write $\mu|_S$ for restriction to a set $S$ and $T_\#\mu$ for pushforward along $T$. In particular $\nu=\psi_\#dy$ satisfies $\nu(A)=dy(\psi^{-1}(A))$ for every Borel $A$. The coordinate map is the map from $V$ to $\mathbb R^I$. Its inverse $B$ is the map used to pull an integrand back to coordinates.

## Half-open representatives

**Lemma.** For every basis as above, $F$ is Borel, the translates $F+\ell$, $\ell\in\Lambda$, partition $V$ pointwise, and $dt(Q)=1$. The boxes $[0,1)^I$, $(0,1]^I$ and $[0,1]^I$ agree up to $dt$-null sets.

**Proof.** For each $y\in V$, the coordinates of $\psi(y)$ split uniquely into the integer parts $k_i=\lfloor\psi(y)_i\rfloor$ and remainders in $[0,1)$. Then $y=B(k)+B(\psi(y)-k)$, with the second term in $F$. The interval inequalities and the continuity of $\psi$ give Borel measurability. Each one-dimensional half-open unit interval has length one, so the finite product has mass one. For $I\ne\varnothing$, the boxes can differ only on a finite union of coordinate faces. Each face is null by the product measure formula, since one of its factors is a singleton in $\mathbb R$. For $I=\varnothing$, all three boxes are the same one-point set and the empty product is one. $\square$

The pointwise partition uses the specified endpoints. A closed cell shares faces with its neighbors, while an open cell can miss entire boundary cosets. Either convention changes the integrals only on null sets. The same holds for the faces transported to $V$ by $B$, as follows from the pushforward calculation below.

## The coordinate integral

**Theorem.** For every $I,V,e$ as above, $0<v_\Lambda<\infty$ and
$$
\nu=v_\Lambda\,dt,\qquad
\nu|_Q=\psi_\#(dy|_F)=v_\Lambda\,(dt|_Q).
$$
For every function $H:V\to\mathbb C$,
$$
H\in L^1(dy|_F) \ \Longleftrightarrow\ H\circ B\in L^1(dt|_Q).
$$
Here membership means almost-everywhere strong measurability and finite integral of the norm. When these conditions hold, the ordinary Bochner integrals satisfy
$$
\int_F H(y)\,dy=v_\Lambda\int_Q H(Bt)\,dt.
$$
With Mathlib's totalized Bochner integral, the last identity holds for every $H:V\to\mathbb C$, with both integrals given the default value zero when the conditions fail. The A2 declaration for the last identity is <code>Formalism.H.integral_fundamentalDomain_eq</code> [Lean, read]. The measure and integrability statements expose how its rewrites work. [Source dictionary](../sources/SOURCES.md#ch17-fundamental-domain-integration-sources)

**Proof.** The linear equivalence $\psi$ and its inverse are continuous, so $\psi$ is also a measurable equivalence. Its pushforward $\nu$ is additive Haar measure. Indeed, translating a set in coordinates translates its preimage by the inverse image of the translating vector. Compact sets have compact preimages and nonempty open sets have nonempty open preimages. Hence $\nu$ is translation invariant, finite on compacts and positive on nonempty open sets. Both spaces are finite-dimensional, and the coordinate group is locally compact and second countable. By Haar uniqueness $\nu=c\,dt$. Evaluate on $Q$ to obtain
$$
dy(F)=\nu(Q)=c\,dt(Q)=c.
$$
The box has compact closure and nonempty interior, including in the zero-dimensional topology, so $c$ is finite and positive. The argument uses the Haar comparison from Chapter 15. The determinant formula there gives $c=|\det B|$ when the target coordinates of $B$ are orthonormal. Equivalently the pushforward by $\psi$ has multiplier $|\det\psi|^{-1}$. Chapter 9 provides the covolume and the closely related measure-of-image calculation. [Haar uniqueness](15-two-proofs-side-by-side.md#15433-uniqueness-of-haar-measure-proportionality-normalization-and-the-constant-in-the-half-density-transport) · [Linear determinants](15-two-proofs-side-by-side.md#15432-from-real-linear-haar-determinants-to-density-weighted-l2-transport) · [Chapter 9 measure comparison](../sources/SOURCES.md#ch09-successive-minima-sources)

Restriction commutes with this pushforward in the following sense. For each Borel set $A\subseteq\mathbb R^I$,
$$
(\nu|_Q)(A)=dy(\psi^{-1}(A\cap Q))
=(dy|_F)(\psi^{-1}(A)).
$$
Now use $K=H\circ B$ as the function on coordinate space. Composing with $\psi$ gives $K(\psi y)=H(y)$. Transport by a measurable equivalence preserves almost-everywhere strong measurability in both directions and transports the nonnegative norm integral. Multiplying a measure by $v_\Lambda\in(0,\infty)$ preserves its null sets and multiplies the norm integral by $v_\Lambda$, including when the norm integral is infinite. This proves the integrability equivalence. In the integrable case the pushforward integration formula gives $\int_F H\,dy=\int_Q K\,d\nu$, and scaling the measure gives $v_\Lambda\int_Q K\,dt$. In the other case Mathlib uses zero on both sides. $\square$

**How the production body makes the substitutions.** The proof introduces $\psi$ as <code>e.equivFunL.toHomeomorph.toMeasurableEquiv</code>. At lines 30–39, the scalar <code>ν.addHaarScalarFactor volume</code> compares $\nu$ to **coordinate** volume in that order. Evaluating the measure equality at the box identifies its coercion to the extended nonnegative reals with the ambient volume of $F$. At lines 40–42, <code>MeasurableEquiv.restrict_map</code> takes the ambient measure and the target set $Q$. The resulting mapped measure has source $dy|_{\psi^{-1}(Q)}$. The next rewrite, <code>integral_map_equiv</code>, takes this source measure and the integrand $K$. Its body delegates to the measurable-embedding theorem, which handles failure of almost-everywhere strong measurability explicitly. The strongly measurable branch underneath also handles failure of integrability. Finally, lines 43–44 restrict the scaled measure, move the finite nonnegative scalar outside the integral, read <code>volume.real</code> via <code>toReal</code>, and rewrite real scalar multiplication on $\mathbb C$ as complex multiplication. This explains the absence of an <code>Integrable</code> argument in the A2 theorem. [Pinned declarations](../sources/SOURCES.md#ch17-fundamental-domain-integration-sources)

## First calculation: an integral in two coordinate systems

For the sheared cell above take $H(x,y)=1+x+2y+xy$. In ordinary coordinates the horizontal interval has length $2$ and midpoint $1+y/2$. Integrating the affine function of $x$ first gives
$$
\begin{aligned}
\int_F H(x,y)\,dx\,dy
 &=2\int_0^1\big[1+2y+(1+y)(1+y/2)\big]\,dy\\
 &=2\int_0^1(2+7y/2+y^2/2)\,dy
 =\frac{47}{6}.
\end{aligned}
$$
In basis coordinates,
$$
H(2s+t/2,t)=1+2s+\tfrac52 t+2st+\tfrac12 t^2.
$$
Integrating over $0\le s,t<1$ gives $1+1+5/4+1/2+1/6=47/12$. Multiply by $v_\Lambda=2$ to recover $47/6$. The pushforward by $\psi(x,y)=((x-y/2)/2,y)$ therefore has density $2$ with respect to $dt$. The slope of each horizontal section changes the location of the interval and leaves its length equal to $2$.

## Second calculation: translation, rebasing and a Fourier coefficient

Let $a=(1/2,0)$ and use the integer matrix
$$
U=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
U^{-1}=\begin{pmatrix}0&1\\1&-1\end{pmatrix}.
$$
The basis $B'=BU$ has columns $(5/2,1)$ and $(2,0)$ and spans the same lattice over $\mathbb Z$. Its determinant is $-2$, so $F'=B'(Q)$ has area $2$. All the translates $a+F$, $a+F'$ also have area $2$ by translation invariance. Directly, $a+B'(u,v)=(1/2+(5/2)u+2v,u)$. At height $u$ the horizontal section has length $2$ for $0\le u<1$, giving the same area by integration.

Write $E(r)=\exp(2\pi i r)$ and take the continuous $\Lambda$-periodic function
$$
G(B(s,t))=3+2E(s)-iE(t).
$$
The frequency $\xi=(1/2,-1/4)$ is dual to $m=(1,0)$ in the $B$ chart: $B^T\xi=(1,0)$. Over $F$, the coordinate integrand for this coefficient is $3E(-s)+2-iE(t-s)$. For a nonzero integer $k$, $\int_0^1 E(kr)\,dr=[E(kr)/(2\pi i k)]_0^1=0$. Using that identity in the two variables gives
$$
\int_F G(y)E(-\langle\xi,y\rangle)\,dy=2(0+2-0)=4.
$$
Over $a+F'$ the original coordinates are $(s,t)=(1/4+u+v,u)$ and the new frequency index is $B'^T\xi=U^Tm=(1,1)$. The negative phase is $E(-1/4-u-v)$, which includes the contribution of $a$. Multiply it by $G(a+B'(u,v))$ to obtain
$$
3E(-1/4-u-v)+2-iE(-1/4-v).
$$
The first and third terms integrate to zero in $v$, and the constant contributes $2$. The area factor is again $2$, so the translated, rebased integral is $4$ and the normalized coefficient is $4/2=2$. At zero frequency the same unit interval calculation leaves the constant $3$ in either chart. Thus the unnormalized zero coefficient is $6$, while the probability average is $3$. The invariance of these integrals uses periodicity of the full integrand. For a general $H$ on $a+B'(Q)$ the coordinate integrand is $H(a+B't)$.

## From the cell integral to the unit-torus coefficient

Let $G:V\to\mathbb C$ be continuous and $\Lambda$-periodic, and let $D$ be any measurable fundamental domain for $\Lambda$ with respect to $dy$, in the sense of covering and disjointness up to null sets. For $\xi\in\Lambda^\vee$ put $H_\xi(y)=G(y)E(-\langle\xi,y\rangle)$ and $C_D(\xi)=\int_D H_\xi\,dy$. The character is unchanged under translation by $\Lambda$, because $\langle\xi,\ell\rangle\in\mathbb Z$. The fundamental-domain measure comparison, or the comparison for the nonnegative integral of $1$, gives $dy(D)=dy(F)<\infty$. The function $G$ is bounded on the compact closure of $F$ and hence everywhere by periodicity. Thus $H_\xi$ is Bochner integrable on both cells and the periodic set-integral comparison gives $C_D(\xi)=C_F(\xi)$.

Put $q:\mathbb R^I\to(\mathbb R/\mathbb Z)^I$ for coordinate reduction and define $g(q(t))=G(Bt)$. The normalized torus Haar measure is the image of $dt|_Q$ under $q$. In the A2 coefficient calculation the coordinate measure-preserving map first uses $(0,1]^I$, with each unit circle of mass one, and then replaces this box by $Q$ up to null sets. For every $m\in\mathbb Z^I$, write $\xi_m=B^{-T}m$ in orthonormal coordinates, so $\langle\xi_m,Bt\rangle=m\cdot t$. Then
$$
\begin{aligned}
\widehat g(m)
 &=\int_{(\mathbb R/\mathbb Z)^I} g(\theta)\,\overline{\chi_m(\theta)}\,d\theta\\
 &=\int_Q G(Bt)E(-m\cdot t)\,dt
 =v_\Lambda^{-1}C_D(\xi_m),
 \qquad \chi_m(q(t))=E(m\cdot t).
\end{aligned}
$$
Here $d\theta$ is probability Haar measure. The covolume belongs to $\Lambda$. The dual lattice indexes the characters. [Chapter 9 dual basis and lattice Fourier proof](../sources/SOURCES.md#ch09-euclidean-transference-sources)

**The arguments at lines 60–64.** In <code>LatticeFourierSeries.lean</code>, the integer basis <code>b</code> of $\Lambda$ gives the real basis <code>e</code>. The input cell <code>D</code> has witness <code>hD</code>, and the cell <code>ZSpan.fundamentalDomain e</code> has witness <code>hF</code>. After fixing <code>m</code>, the proof unfolds <code>c</code> at <code>dualVec e m</code>. The rewrite on line 63 uses <code>hD.setIntegral_eq hF</code>, with the periodicity witness for $H_{\xi_m}$ obtained from <code>hper</code> and <code>hmem m</code>. The first rewrite on line 64 takes exactly this <code>e</code> and <code>H</code> equal to $H_{\xi_m}$. The rewrite <code>hcov</code> identifies the real cell volume with <code>ZLattice.covolume Λ</code>. The final rewrite uses <code>mFourierCoeff_torusFunC</code> with <code>e</code>, <code>G</code>, its continuity <code>hG</code>, the periodicity <code>hper'</code> for the basis span, and <code>m</code>. Its left-hand side is the probability coefficient. Its right-hand side is precisely the transformed box integral. Thus <code>hcoef</code> states $C_D(\xi_m)=v_\Lambda\widehat g(m)$.

**The arguments in Poisson assembly.** In <code>Assembly.lean:31–42</code>, for the lattice $\Lambda$ and input $f$, <code>h2 Λ f hf b hb hfO</code> supplies integrability <code>hint</code>, summability at every point, continuity <code>hcont</code> and invariance <code>hinv</code> of the periodization. The call <code>h3 Λ f hint _ hD' μ μ.2</code> uses the basis cell $D=B_0(Q)$ chosen by the assembly, its witness <code>hD'</code>, the ambient value of the dual frequency <code>μ</code> and its membership proof <code>μ.2</code>. It yields $C_D(\mu)=\widehat f(\mu)$ for $G(y)=\sum_{\ell\in\Lambda} f(\ell+y)$. The dot in <code>μ.2</code> selects the subtype's proof field. Then <code>h4</code> receives $\Lambda$, this $G$, <code>hcont</code>, the periodicity from <code>hinv</code>, $D$, <code>hD'</code>, coefficient summability transferred from <code>hFs</code> through <code>hcoef</code>, and the chosen evaluation point $x$. The assembly's <code>hcoef</code> is the unfolding identity, whereas the reconstruction's <code>hcoef</code> is the normalization identity. The cell comparison in reconstruction applies even if its internally chosen basis is presented separately from the assembly's.

Consequently the coefficient sent to torus reconstruction is $\widehat f(\xi_m)/v_\Lambda$. The existing reconstruction result applies to the continuous $g$ with summable normalized coefficients. It is evaluated at $q(\psi(x))$, so its synthesis factor is $E(m\cdot\psi(x))=E(\langle\xi_m,x\rangle)$. The reindexing by <code>dualEquiv</code> and the recovery of the primal <code>HasSum</code> are the previously read Chapter 9 and Chapter 17 steps. The Chapter 14 source record gives the production proof of <code>UnitAddTorus.hasSum_mFourier_series_apply_of_summable</code>. [Chapter 14 reconstruction source record](../sources/SOURCES.md#ch14-beurling-shift-sources) · [Poisson reconstruction](17-shifted-lattice-poisson.md#reconstruction-at-every-shift)

## Notes on the boundary cases

**Rank zero.** A full lattice of rank zero has ambient space $V=\{0\}$. The empty coordinate box is a singleton of product mass one, $F=\{0\}$, and the coordinate map takes the single point to the single point. Thus $v_\Lambda=1$ and both sides of the ordinary integral identity are $H(0)$ for every complex-valued $H$. The torus has only the trivial character, whose coefficient is $G(0)$. A rank-zero subgroup of a positive-dimensional space would fail the full-lattice hypothesis.

**A nonintegrable function on a cell of finite volume.** On the sheared plane put $H(x,y)=1/y$ for $y>0$, and $H(x,y)=0$ for $y\le0$. Its nonnegative integral on $\{\epsilon\le y<1\}\cap F$, for $0<\epsilon<1$, is $2\log(1/\epsilon)$. In the unit coordinates the corresponding truncated integral is $\log(1/\epsilon)$. Both norm integrals on the full cells are infinite, so the two totalized Bochner values give $0=2\cdot 0$. Changing the value on the bottom face leaves this conclusion intact. The extended nonnegative integrals on the full cells have value $+\infty$. Failure of almost-everywhere strong measurability likewise gives the default on both sides, by the measurable equivalence and positive scaling.

**The integral identity concerns one integrand at a time.** For example, on $Q=[0,1)$ set $a_n(t)=n\,\mathbf 1_{(0,1/n)}(t)$ for integers $n\ge1$, and $b_n=a_n-a_{n+1}$. Each $a_n$ has integral one and each $b_n$ has integral zero. The partial sum through $N$ is $a_1-a_{N+1}$. At every $t>0$, $a_{N+1}(t)$ eventually vanishes, and at $0$ each $a_n$ vanishes. The pointwise series therefore has integral one, while the sum of the individual integrals is zero. In fact $\int_Q|b_n|=2/(n+1)$, by splitting the two nested intervals, so the sum of the absolute integrals diverges. The coordinate identity applies to each $b_n$ and to their pointwise sum. The separate hypothesis used in Poisson unfolding is the finite sum of the norm integrals, obtained from $f\in L^1(V)$ and the tiling, before the call to <code>integral_tsum</code>. [Unfolding proof](17-shifted-lattice-poisson.md#unfolding-a-fourier-coefficient)

**Source scope.** The local coordinate proof and the mapped source steps are source-read in A2. The chapter inherits Haar uniqueness, the determinant rule, dual coordinates and reconstruction from their existing treatments. The examples and ordinary-integral explanation are book exposition. Lean kernel replay, Main reachability and external review of this companion remain [Open]. [Pinned source dictionary and credits](../sources/SOURCES.md#ch17-fundamental-domain-integration-sources)
