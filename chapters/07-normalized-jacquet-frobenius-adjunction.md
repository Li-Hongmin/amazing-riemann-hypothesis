# Normalized Jacquet modules and Frobenius reciprocity

An intertwiner into a parabolically induced representation assigns a function to each vector. How much of the function do we need to know? If $A$ is the intertwiner, then its value at $g$ on a vector $v$ is the value at the identity on the translated vector $\pi(g)v$. Thus a single evaluation map $v\mapsto A(v)(1)$ encodes $A$ on the whole group. Its invariance under the unipotent radical lets it descend to the Jacquet quotient. The covariance on the Levi determines the twist on that quotient. Chapter 7 uses the converse construction to turn a nonzero Jacquet quotient map into a nonzero map to an induced representation. [The finite-length application](07-chains-of-theta-lifts.md#74319-why-normalized-jacquet-modules-have-finite-length)

To see the sign, take the upper Borel of $\mathrm{GL}_2(\mathbb Q_5)$. The diagonal matrix $\operatorname{diag}(5,1)$ conjugates an upper unipotent entry $x$ to $5x$. Its factor on additive Haar measure is $1/5$. If the inducing representation acts trivially at this diagonal matrix, left covariance multiplies the evaluated vector by $1/\sqrt{5}$. To make evaluation Levi-equivariant, the action on the quotient must compensate by $\sqrt{5}$. The two calculations below use this compensation on specific quotient classes.

## The two normalized representations

Let $F$ be a non-Archimedean local field, $G$ the group of $F$-points of a connected reductive group, and $P=MN$ a parabolic with Levi factor $M$ and unipotent radical $N$. Write $m(p)$ for the Levi projection. For a left Haar measure $\mu_N$ use the convention
$$
\mu_N(m E m^{-1})=\delta_P(m)\mu_N(E).
$$
This is the positive modulus of conjugation on $N$, extended to $P$ through $m(p)$. Its square root always means the positive one. The modulus is continuous and trivial on compact subgroups, since a compact subgroup of the positive reals under multiplication is trivial. The compact open subgroups of $M$ give an open kernel. All representations below are complex and smooth. Smoothness means that the stabilizer of each vector is open. We write $\pi$ for the action on $V$ and $\sigma$ for the action on $W$. [Bernstein–Zelevinsky I, §§1.7–1.9 and 2.1–2.3](https://doi.org/10.24033/asens.1333)

The underlying space of the **normalized Jacquet module** $r_P V$ is
$$
V_N=V/D_N(V),\qquad
D_N(V)=\operatorname{span}_{\mathbb C}\{\pi(n)v-v\mid n\in N,\ v\in V\}.
$$
We write $[v]$ for the class of $v$. The action is
$$
r_P\pi(m)[v]=\delta_P(m)^{-1/2}[\pi(m)v].
$$
Indeed, applying $\pi(m)$ to a radical difference gives the difference for $mnm^{-1}$ at the vector $\pi(m)v$. Thus the action descends, and it is multiplicative because $\delta_P$ is a character. The subgroup of $M$ fixing a representative $v$ intersects $\ker\delta_P$ in an open subgroup fixing $[v]$, which proves smoothness.

The **normalized induction** $i_P^G W$ consists of functions $f:G\to W$ satisfying
$$
f(pg)=\delta_P(m(p))^{1/2}\sigma(m(p))f(g)
$$
and invariant on the right under one open subgroup of $G$, which can depend on $f$. The action is $(R_y f)(g)=f(gy)$. The covariance is preserved by right translation, and a right stabilizer $K$ for $f$ gives the stabilizer subgroup $yKy^{-1}$ for $R_y f$. This is the smooth induction model. A compact open subgroup inside $K$ works as well. For parabolics $P\backslash G$ is compact, so the compact-support-modulo-$P$ condition is automatic for these functions. [Casselman, §2.4 and §3.1, pp. 26–27, 32](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

**Lemma.** For $p=mn\in P$ and $w\in V$ one has
$$
[\pi(p)w]=[\pi(m)w]=\delta_P(m)^{1/2}r_P\pi(m)[w].
$$

*Proof.* The relation for $n$ gives $[\pi(n)w]=[w]$. Applying the well-defined untwisted Levi action gives the first equality. The definition of $r_P\pi$ gives the second. In the block-matrix model this is the class identity underlying the covariance of the reconstructed function. [A2 declarations](../sources/SOURCES.md#ch07-jacquet-adjunction-sources)

## The first adjunction

**Theorem.** For smooth $V$ on $G$ and smooth $W$ on $M$, the maps
$$
\begin{aligned}
E:\operatorname{Hom}_G(V,i_P^GW)&\longrightarrow\operatorname{Hom}_M(r_PV,W),
& E(A)([v])&=A(v)(1),\\
S:\operatorname{Hom}_M(r_PV,W)&\longrightarrow\operatorname{Hom}_G(V,i_P^GW),
& S(h)(v)(g)&=h([\pi(g)v])
\end{aligned}
$$
are mutually inverse complex-linear maps, natural in $V$ and $W$. In particular, $r_P$ is left adjoint to $i_P^G$. Here each Hom consists of linear intertwiners. [Casselman, Theorems 2.4.1(e) and 3.2.4 and Corollary 3.2.2, pp. 26–27, 34](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf) · [Bernstein–Zelevinsky I, Propositions 1.9(b) and 2.3(b), pp. 445–446](https://doi.org/10.24033/asens.1333)

*Proof.* Start with a $G$-map $A$ and put $L(v)=A(v)(1)$. Equivariance and right translation give
$$
L(\pi(g)v)=(R_g A(v))(1)=A(v)(g).
$$
For $n\in N$ the induction law gives $A(v)(n)=A(v)(1)$, as both the inflated Levi action and the modulus are trivial there. Hence $L$ kills each $\pi(n)v-v$ and its linear span. It descends to a unique linear map $E(A)$ on $V_N$. For $m\in M$ we get
$$
\begin{aligned}
E(A)(r_P\pi(m)[v])
&=\delta_P(m)^{-1/2}A(\pi(m)v)(1)\\
&=\delta_P(m)^{-1/2}A(v)(m)\\
&=\sigma(m)A(v)(1)=\sigma(m)E(A)([v]).
\end{aligned}
$$
This proves the required equivariance on every class.

Now start with a Levi map $h$. For $p=mn$ use the lemma with $w=\pi(g)v$. Then
$$
S(h)(v)(pg)
=h([\pi(p)\pi(g)v])
=\delta_P(m)^{1/2}\sigma(m)h([\pi(g)v]).
$$
If $k$ is in the open stabilizer of $v$, then $S(h)(v)(gk)=h([\pi(g)\pi(k)v])=S(h)(v)(g)$ for every $g$. Thus the reconstructed function belongs to smooth induction. It depends linearly on $v$ by the linearity of the three maps $\pi(g)$, the quotient and $h$. For $y\in G$,
$$
S(h)(\pi(y)v)(g)=h([\pi(gy)v])=(R_yS(h)(v))(g),
$$
so $S(h)$ is a $G$-map.

For every class $[v]$, $E(S(h))([v])=h([\pi(1)v])=h([v])$. Conversely, for every $v$ and $g$,
$$
S(E(A))(v)(g)=E(A)([\pi(g)v])
=A(\pi(g)v)(1)=A(v)(g).
$$
The first identity uses all quotient representatives and the second uses all function arguments. Evaluation and the coefficient formula commute with sums and complex scalars in the two Hom spaces.

For naturality, let $a:V'\to V$ be a $G$-map and $b:W\to W'$ an $M$-map. The induced maps are $r_P(a)[v']=[a(v')]$ and $i_P^G(b)(f)=b\circ f$. The former respects the radical relations and the common twist. The latter respects the covariance and preserves any right stabilizer of $f$. Evaluating at $1$ gives
$$
E(i_P^G(b)\circ A\circ a)([v'])
=b(A(a(v'))(1))
=(b\circ E(A)\circ r_P(a))([v']).
$$
For the inverse, $a\pi'(g)=\pi(g)a$ gives
$$
S(b\circ h\circ r_P(a))(v')(g)
=b\bigl(h([\pi(g)a(v')])\bigr)
=(i_P^G(b)\circ S(h)\circ a)(v')(g).
$$
These identities prove naturality in both arguments. $\square$

## Two calculations over the five-adics

Put $\nu(a)=|a|_5$ with $\nu(5)=1/5$. Normalize additive Haar measure so that $\mathbb Z_5$ has mass $1$. Multiplication by a unit preserves that mass and multiplication by $5$ takes the unit ball to a subgroup of index $5$. This gives the scaling rule $\nu$ used in both calculations.

### The upper Borel of $\mathrm{GL}_2$

Write $m=\operatorname{diag}(a,d)$ and $n(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix}$. Then $mn(x)m^{-1}=n(ad^{-1}x)$, so
$$
\delta_B(m)=\nu(a/d),\qquad
\delta_B(m)^{1/2}=\nu(a/d)^{1/2},\qquad
\delta_B(m)^{-1/2}=\nu(d/a)^{1/2}.
$$
Take $V=\mathbb C$ with $\pi(g)v=\nu(\det g)v$. It is smooth since $\mathrm{GL}_2(\mathbb Z_5)$ fixes each vector. Every $n(x)$ has determinant $1$, so $D_N(V)=0$ and $[v]=v$ under the natural identification. The untwisted action on the quotient is $\nu(ad)$. The normalized action is $\nu(a/d)^{-1/2}\nu(ad)$. Give $W=\mathbb C$ this last character as well, and let $h([v])=3v$. This is an $M$-map. Its induced section is
$$
A(v)(g)=S(h)(v)(g)=3\nu(\det g)v.
$$
For $p=mn(x)$ its left covariance factor is $\nu(ad)$, since $\delta_B^{1/2}\sigma=\nu(ad)$. The same compact subgroup fixes the function on the right. At $m_0=\operatorname{diag}(5,1)$ the values of $\delta_B,\delta_B^{1/2},\delta_B^{-1/2},\sigma$ are respectively $1/5,1/\sqrt{5},\sqrt{5},1/\sqrt{5}$. Thus $A(1)(m_0)=3/5$. Evaluation after reconstruction gives $E(A)([1])=A(1)(1)=3$ and, more generally, $E(A)([v])=3v$.

For the other round trip use the same section map $A$ on the same vector $1$. If $g_2=\begin{pmatrix}0&1\\5&0\end{pmatrix}$, then $[\pi(g_2)1]=[1/5]$, and $S(E(A))(1)(g_2)=E(A)([1/5])=3/5=A(1)(g_2)$. At arbitrary $g$ and $v$ the round trip gives $3\nu(\det g)v$ by the same calculation.

### The $(2,1)$ parabolic of $\mathrm{GL}_3$

Use $m=\operatorname{diag}(A,d)$ with $A\in\mathrm{GL}_2(\mathbb Q_5)$ and $n(X)=\begin{pmatrix}I_2&X\\0&1\end{pmatrix}$ with a two-entry column $X$. Conjugation sends $X$ to $AXd^{-1}$. The matrix of this additive automorphism is $d^{-1}A$, whose determinant is $d^{-2}\det A$. Product additive Haar measure scales by the absolute determinant, as is seen by decomposing an invertible linear map into shears, permutations and diagonal scalings. Thus
$$
\delta_P(m)=\nu(\det A)\nu(d)^{-2},\qquad
\delta_P(m)^{1/2}=\nu(\det A)^{1/2}\nu(d)^{-1},\qquad
\delta_P(m)^{-1/2}=\nu(\det A)^{-1/2}\nu(d).
$$
Take $K=\mathrm{GL}_3(\mathbb Z_5)$ and let $V$ have basis $e_{xK}$ indexed by the cosets $xK$, with finite linear combinations of basis vectors and action $\pi(g)e_{xK}=e_{gxK}$. Each basis vector is fixed by the open group $xKx^{-1}$, and a finite sum is fixed by the intersection of the corresponding open groups.

In $V_N$ the classes $u_x=[e_{xK}]$ form a basis indexed by the orbits $NxK$, with the convention that $u_x=u_{x'}$ when the orbits are equal. To see this, the map to the vector space freely generated by orbits sends every difference in one orbit to zero. In its kernel, the sum of coefficients in each orbit is zero. Choosing one basis vector from each orbit meeting the finite support writes the element as a sum of multiples of differences with that representative. Each such difference is a radical relation. For example, for $X_0=(1/5,0)^{\mathsf T}$, the difference $e_{n(X_0)K}-e_K$ is nonzero in $V$ because $n(X_0)\notin K$, and zero in $V_N$. The untwisted Levi action is $u_x\mapsto u_{mx}$. The normalized action is $u_x\mapsto \delta_P(m)^{-1/2}u_{mx}$.

Set $W=r_P V$, $h=2\,\mathrm{id}_W$ and $t=\operatorname{diag}(1,1,5)$. Let $v=e_K+2e_{tK}$. The determinant valuation is constant on each $N$-orbit in $G/K$ since $N$ has determinant $1$ and $K$ has unit determinant. Therefore $u_1$ and $u_t$ are distinct basis vectors. The subgroup $K\cap tKt^{-1}$ fixes $v$ and contains the congruence subgroup $K(5)=\{k\in K\mid k\equiv I_3\bmod 5\}$. Indeed, conjugating $k-I_3$ by $t^{-1}$ on the left and $t$ on the right divides any entry by at most one factor of $5$. The result is integral and the determinant of $t^{-1}kt$ is still a unit. The reconstructed function is
$$
A(v)(g)=S(h)(v)(g)=2u_g+4u_{gt}.
$$
This formula is fixed on the right by $K(5)$ because $kK=K$ and $ktK=tK$ for $k\in K(5)$.

To check a covariance value, choose
$$
A_0=\begin{pmatrix}5&1\\0&1\end{pmatrix},\qquad d_0=25,\qquad
m_0=\operatorname{diag}(A_0,d_0).
$$
The radical coordinate map is $(x,y)\mapsto ((5x+y)/25,y/25)$, with determinant $5/625=5^{-3}$. The three factors $\delta_P(m_0),\delta_P(m_0)^{1/2},\delta_P(m_0)^{-1/2}$ are $125,5\sqrt{5},1/(5\sqrt{5})$. For $p_0=m_0n(X_0)$, the equality $m_0n(X_0)m_0^{-1}\in N$ gives $u_{p_0g}=u_{m_0g}$ and $u_{p_0gt}=u_{m_0gt}$. Consequently
$$
A(v)(p_0g)=2u_{m_0g}+4u_{m_0gt}=5\sqrt{5}\,\sigma(m_0)(2u_g+4u_{gt}).
$$
This explicitly cancels the inverse half-power in the quotient action.

Evaluation gives $E(S(h))([v])=2u_1+4u_t=h([v])$. To compute the other round trip on the same input, let $s$ swap coordinates $1$ and $3$ and set $g_3=ts$. Then $g_3K=tK$ and $g_3tK=bK$ for $b=\operatorname{diag}(5,1,5)$, since $tsts^{-1}=b$ and $s\in K$. In particular $[\pi(g_3)v]=u_t+2u_b$ and
$$
S(E(A))(v)(g_3)=E(A)(u_t+2u_b)=2u_t+4u_b=A(v)(g_3).
$$
Here $A=S(h)$ as a map on all of $V$. On each basis class $u_x$ its evaluation is $2u_x$. This shows the first round trip on the whole quotient and gives $2u_g+4u_{gt}$ in the second for every $g$ on the chosen $v$. The same basis calculation extends by linearity to every vector in $V$.

## Changing the normalization

Let $I_P^{G,u}$ be smooth induction with covariance by the inflated Levi action alone and let $r_P^u V$ carry the action $[\pi(m)v]$. The same formulas give
$$
\operatorname{Hom}_G(V,I_P^{G,u} W)
\simeq \operatorname{Hom}_M(r_P^u V,W).
$$
In terms of the normalized functors, the exact identities are
$$
i_P^G W=I_P^{G,u}(\delta_P^{1/2}W),\qquad
I_P^{G,u} W=i_P^G(\delta_P^{-1/2}W),\qquad
r_P V=\delta_P^{-1/2}r_P^uV .
$$
Here $\chi W$ means that the operator at $m$ is multiplied by $\chi(m)$. In the mixed form, the same linear map on $V_N$ belongs to $\operatorname{Hom}_M(r_P^uV,\delta_P^{1/2}W)$ exactly when it belongs to $\operatorname{Hom}_M(r_PV,W)$. This is the target twist in Casselman's statement. [Casselman, Theorem 3.2.4, p. 34](https://personal.math.ubc.ca/~cass/research/pdf/p-adic-book.pdf)

A sign error already breaks equivariance in the rank-two calculation. Keep the same $W$ and $A$, and replace the quotient twist by $\delta_B^{1/2}$. Then the incorrectly normalized translate of $[1]$ by $m_0$ is $[1/(5\sqrt{5})]$. Evaluation gives $3/(5\sqrt{5})$, whereas $\sigma(m_0)E(A)([1])=3/\sqrt{5}$. The two values differ by a factor of $5$. If instead only the induction exponent is reversed, its covariance at $m_0$ would require
$$
A(1)(m_0)=\delta_B(m_0)^{-1/2}\sigma(m_0)A(1)(1)=3,
$$
while the reconstructed section has value $3/5$.

## Where the archive uses the two maps

**[Lean, read]** In the block model, `FrobInv.frobInv` is the construction $S$. The class identity `mk_parab` first removes the radical factor of $p$ using quotient relations. In `frobFun_law` the normalized action formula `jac_mk` supplies the inverse half-power, which cancels when the section is written in its induced covariance. The open stabilizer argument in `frobFun_smooth` uses the translates of the stabilizer of $v$. `frobInv_one` evaluates the resulting section at $1$, and `exists_frobInv_ne_zero` lifts a class on which the input map is nonzero to an actual vector. The product wrapper supplies this witness to the descending segment argument and to the Borel embedding from a Jacquet exponent. The segment construction and the finite-length argument are developed in their own chapters. [Declaration map](../sources/SOURCES.md#ch07-jacquet-adjunction-sources) · [Descending segment application](12-galois-representations-and-local-langlands.md#proof-why-a-descending-embedding-identifies-the-irreducible) · [Finite-length application](07-chains-of-theta-lifts.md#74319-why-normalized-jacquet-modules-have-finite-length)

In the same block model the evaluation map $E$ is `Model.evalOne`. Its quotient lift checks radical differences and cancels the two half-powers on the Levi. `Model.evalOne_bijective` proves bijectivity with the same pointwise reconstruction. A second evaluation construction, `FrobJm.frobMap`, uses a nonzero evaluation map to obtain a Jacquet quotient in the multiplicity argument. GroundTheory separately packages both directions as the linear equivalence `frobeniusParabolic` by composing smooth induction reciprocity with coinvariant descent. The finite-length chain uses its inverse to build a cuspidal embedding and its forward direction to turn such an embedding back into a nonzero Jacquet quotient. Casselman's evaluation proof supplies the classical argument for $E$. The textbook proof above gives both pointwise inverse identities and writes out naturality in both representation variables. [Declaration map](../sources/SOURCES.md#ch07-jacquet-adjunction-sources)

The file `UnitaryFrobeniusReciprocity.lean` concerns the algebraic group `GU σ n` of the archive's unitary model. Its theorem takes a complete valued field, unramified involution data, admissibility, irreducibility, Satake data, and a nonzero linear form with radical vanishing and diagonal covariance. The coefficient map gives an injective map into the covariant principal-series function space and a Weyl conjugacy identity for the parameters. The input space there is an algebraic complex module. The separate Hilbert construction in Chapter 7 uses an invariant positive form and a Hilbert completion. The first adjunction here uses smooth complex modules and linear maps. [Declaration map](../sources/SOURCES.md#ch07-jacquet-adjunction-sources) · [The compact integral and unitarisability](07-chains-of-theta-lifts.md#74311-the-compact-integral-and-unitarisability-of-normalized-induction)

**[Expository]** The full English proof and the calculations are textbook work. **[Lean, read]** marks the cited bodies at their recorded read limits. Independent review and Lean kernel replay for this chapter are **[Open]**. [Source and contribution record](../sources/SOURCES.md#ch07-jacquet-adjunction-sources)
