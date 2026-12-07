# Quadratic Gauss sums, radicals and lattice quotients

A quadratic phase can oscillate in some directions and stay constant in others. In Chapter 9's Hermitian lattice and curvature setting, the local calculation starts with a symmetric quadratic phase on a compact open additive lattice. Periodicity turns the integral calculation into a finite sum. A direction can become invisible to the polar pairing on the quotient even when the matrix on the ambient space is invertible. The modulus depends on what the phase does along those invisible directions. [Chapter 9](09-heights-slopes-and-near-orthogonality.md) · [Chapter plan](../notes/outline.md#ch09-quadratic-gauss-sums)

## Two finite calculations

**A nondegenerate form over $\mathbb F_5$.** Write $\zeta=e^{2\pi i/5}$ and take the phase $F(x,y)=\zeta^{x^2+2y^2}$ on $H=\mathbb F_5^2$. The one-dimensional sums used in Chapter 7 also occur as factors here. To compute their product, the square residues, with repetitions, are $0,1,4,4,1$. Doubling gives $0,2,3,3,2$. Therefore
$$
S=(1+2\zeta+2\zeta^4)(1+2\zeta^2+2\zeta^3).
$$
Put $a=\zeta+\zeta^4$ and $b=\zeta^2+\zeta^3$. The fifth-root relation gives $a+b=-1$, and multiplying the two pairs gives $ab=\zeta+\zeta^2+\zeta^3+\zeta^4=-1$. Hence $S=1+2(a+b)+4ab=-5$ and $|S|^2=25$. The polar pairing of $(x,y)$ with $(u,v)$ is $\zeta^{2xu+4yv}$. Testing against $(1,0)$ and $(0,1)$ forces $2u=4v=0$ in $\mathbb F_5$. Only the zero vector survives both tests. [Chapter 7 §7.2.1](07-chains-of-theta-lifts.md#721-one-dimensional-gauss-sums-and-the-finite-weil-kernel-over-z3z-and-z5z)

**A degenerate form over $\mathbb F_3$.** On $H=\mathbb F_3^2$, put $\omega=e^{2\pi i/3}$ and $F(x,y)=\omega^{x^2}$. The polar pairing is $\omega^{2xu}$, so the vectors invisible to all $(x,y)$ are the three $(0,v)$. At each of these vectors the phase is $1$. For every fixed $y$, the exponents as $x$ runs from $0$ to $2$ are $0,1,1$, so
$$
S=3(1+2\omega),\qquad |S|^2=9(1+2\omega)(1+2\omega^2)=27.
$$
Indeed $\omega+\omega^2=-1$ and $\omega\omega^2=1$. The free coordinate contributes a factor of $3$ to the sum. Both examples suggest that the square of the modulus counts the group order times the number of invisible directions. The next result gives the precise hypothesis for that rule.

## The difference identity

A **character** of a finite additive group is a homomorphism to the complex unit circle. Let $H$ be a finite abelian group and let $F:H\to\mathbb C$ have $|F(x)|=1$ for every $x$. Call $F$ a **quadratic phase** if
$$
B(y,w)=\frac{F(y+w)}{F(y)F(w)}
$$
is a character separately in $y$ and $w$. This definition uses polarization and admits a linear twist. The two arguments are symmetric because addition in $H$ is commutative. The character normalization $B(0,w)=1$ gives $F(0)=1$. Define the **radical** $D=\operatorname{rad} B$ to consist of the elements $w$ for which $B(y,w)=1$ for every $y$. It is a subgroup, since it is the intersection, over $y$, of the kernels of the characters $B(y,\cdot)$.

**Lemma (character orthogonality).** The sum of a character $\chi$ on a finite group $G$ is $|G|$ if $\chi$ is trivial and $0$ otherwise.

**Proof.** The trivial character contributes $1$ at every point. Otherwise choose $a\in G$ with $\chi(a)\ne 1$. Translating the index by $a$ permutes $G$, so $C=\sum_x\chi(x)$ satisfies $C=\sum_x\chi(a+x)=\chi(a)C$. Thus $C=0$. $\square$

**Theorem (quadratic Gauss modulus).** For $S=\sum_{y\in H}F(y)$ one has
$$
|S|^2=|H|\sum_{w\in D}F(w)
=\begin{cases}
|H|\,|D| & \text{if }F|_D=1,\\
0 & \text{if }F|_D\ne 1.
\end{cases}
$$

**Proof.** In $S\overline S$ expand the two sums. For fixed $z$, put $w=y-z$, so that $y=z+w$ runs through $H$ once as $w$ does. Polarization and unit modulus give
$$
F(z+w)\overline{F(z)}=F(w)B(z,w)F(z)\overline{F(z)}=F(w)B(z,w).
$$
All sums are finite. Reordering them yields
$$
|S|^2=\sum_{z\in H}\sum_{w\in H}F(w)B(z,w)
=\sum_{w\in H} F(w)\sum_{z\in H}B(z,w).
$$
For fixed $w$, the inner sum is $|H|$ exactly when $w\in D$ and is zero otherwise. For $u,v\in D$, the rule $F(u+v)=F(u)F(v)B(u,v)=F(u)F(v)$ makes $F|_D$ a character. Applying orthogonality to this second character proves the two cases. $\square$

If $F|_D=1$, then $F(x+d)=F(x)$ for $d\in D$. The quotient $H/D$ carries the descended phase and pairing, and the descended pairing has trivial radical by the defining test against every $y\in H$. Each coset contains $|D|$ points. Equivalently the original sum is $|D|$ times a nondegenerate sum on $H/D$ and has modulus $|D|\sqrt{|H/D|}$.

**What goes wrong when the radical condition is deleted.** On the same $\mathbb F_3^2$ replace $F$ by $F_1(x,y)=\omega^{x^2+y}$. The linear factor $\omega^y$ cancels in polarization, so $B$ and $D$ are unchanged. On $D$, $F_1(0,v)=\omega^v$. Directly,
$$
\sum_{x,y}F_1(x,y)=(1+2\omega)(1+\omega+\omega^2)=0,
$$
whereas an unconditional formula $|S|=\sqrt{|H|\,|D|}$ would predict $3\sqrt{3}$. This illustrates why the group and its pairing alone can give two different outcomes.

**Reading the finite Lean proof.** A2's `A6x6.gauss_abs` uses `hF` at the polarization step, `hn` to cancel $F(z)\overline{F(z)}$, and `hB`, `hB0` to turn $B(\cdot,w)$ into an `AddChar` with its multiplication and identity laws. Its argument needs only the character law in this slot. It instantiates Mathlib's `AddChar.sum_eq_ite`, reindexes by `Equiv.addLeft`, and swaps the finite sums. The surviving contribution is $|H|F(w)$ at each radical element. The hypothesis `h1` is precisely the implication from the radical test to $F(w)=1$. It is used in the surviving branch at line 125. The other branch vanishes by orthogonality alone. Because $|H|\,|D|>0$, the theorem above shows that `h1` is necessary for the archive's cardinality conclusion in this setting. The theorem above retains the weighted radical sum and proves the vanishing case by hand. [Declaration map](../sources/quadratic-gauss-sums-source-map.md#the-finite-identity)

## From a periodic phase to a finite lattice quotient

For the local model let $K$ be a commutative ring with $2$ invertible, let $\psi:K\to\mathbb C$ be a unitary additive character, and write vectors in $V=K^m$. Let $M$ be symmetric, and let $L$ and $\Lambda$ be additive subgroups of $K$. Put $P=L^m$ and $J=\Lambda^m$. Define
$$
Q_M(x)=\psi\bigl(\tfrac12 x^{\mathsf T}Mx\bigr),\qquad
C_M(x,y)=\psi(x^{\mathsf T}My).
$$
The expansion of $(x+y)^{\mathsf T}M(x+y)$ has cross term $2x^{\mathsf T}My$. Consequently $Q_M(x+y)=Q_M(x)Q_M(y)C_M(x,y)$, and distributivity and the character law make $C_M$ a bicharacter. Here the transpose is the symmetry of the local quadratic phase. The Hermitian metric on the original lattice is a separate part of the Chapter 9 setting.

Extend the phase by zero outside $P$, as in `gaussF`. Assume this function is invariant under every translation by $J$, and that $P/J$ is finite once $J\subseteq P$ has been shown. In the compact open setting the quotient is finite because it is compact and discrete.

**Lemma (descent and section independence).** The phase on $P$, its pairing on $P\times P$, and their finite sum on $P/J$ are independent of the representatives chosen.

**Proof.** Write $f$ for the zero-extended phase. At zero, $f(0)=1$. For $j\in J$, invariance gives $f(j)=1$, so $j\in P$ and $Q_M(j)=1$. Thus $J\subseteq P$. For $x\in P$ and $j\in J$, the same invariance gives $Q_M(x+j)=Q_M(x)$. Polarization gives $Q_M(x+j)=Q_M(x)C_M(x,j)$, whence $C_M(x,j)=1$ because $Q_M(x)$ is nonzero. Symmetry gives $C_M(j,x)=1$. Replacing either input of $C_M$ by another representative multiplies the value by $1$. The equality of phases follows from invariance.

Let $\pi:V\to (K/\Lambda)^m$ be coordinatewise reduction. It has kernel $J$, and $H=\pi(P)$ is canonically isomorphic to $P/J$. A section $s$ of $\pi$ takes $H$ into $P$: for a lift $x\in P$ of $h\in H$, $s(h)-x\in J\subseteq P$. Any two sections differ pointwise by vectors in $J$. The phase and pairing on $H$ can therefore be evaluated using either section. Also $s(h+h')-(s(h)+s(h'))\in J$. Thus one can evaluate the phase and pairing at $h+h'$ by lifting to $s(h)+s(h')$. The polarization rule and both character laws now follow from their rules on $P$, with $s(0)\in J$ giving the identity laws. Every representative of a class outside $H$ lies outside $P$. The zero-extended summand on the ambient quotient is therefore supported exactly on $H$. Summing over the ambient quotient counts each class of $H$ once and yields $\sum_{h\in H}F(h)$, where $F(h)=Q_M(s(h))$. $\square$

In A2, `PL` forms the coordinate subgroup, `prj` is $\pi$ and `sec` takes `Quotient.out` coordinate by coordinate. `PL_le` tests invariance at zero. `q_inv` restricts invariance to $P$, and `b_one` derives trivial pairing with $J$. The comparisons `cq`, `cb2` and `cb1` allow a change of lift in the phase, the second pairing slot and the first slot, respectively. `sec_mem`, `sec_add` and `sec_zero` supply the three section facts used above. In `normSq_sum`, `hS` is the restriction from the ambient finitely supported sum to the finite subgroup $H$. [Declaration map](../sources/quadratic-gauss-sums-source-map.md#descent-and-the-radical)

## Identifying the radical in the archive

Define the annihilator $L^\perp=\{u\in K:\psi(ul)=1\text{ for every }l\in L\}$. Then
$$
\psi(x^{\mathsf T}u)=1\text{ for all }x\in P
\quad\Longleftrightarrow\quad
u\in (L^\perp)^m.
$$
The reverse implication follows by multiplying the character values of the coordinate terms. For the forward implication test vectors with just one coordinate equal to an arbitrary $l\in L$. Fix a lift $v\in P$ of $w\in H$. By lift independence, the radical test for $w$ is exactly the left-hand test with $u=Mv$.

Suppose $\det M$ is a unit, $(L^\perp)^\perp=L$, and the archive's hypothesis `GaussAdm` holds. In this notation that hypothesis is $Q_{M^{-1}}(u)=1$ for every $u\in(L^\perp)^m$. Put $N=M^{-1}(L^\perp)^m$. To see that $N\subseteq P$, take $u,v\in (L^\perp)^m$. The inverse matrix is symmetric. Since $Q_{M^{-1}}$ is $1$ at $u,v$ and $u+v$, polarization gives $\psi(u^{\mathsf T}M^{-1}v)=1$. Testing all $u$ and using the coordinate criterion for $L^\perp$ puts $M^{-1}v$ in $((L^\perp)^\perp)^m=P$. The descent lemma shows $\psi(x^{\mathsf T}Mj)=1$ for $x\in P$, $j\in J$. The same criterion places $Mj$ in $(L^\perp)^m$, hence $J\subseteq N$. We conclude that $D=\pi(N)\simeq N/J$.

For each radical lift $v\in N$, put $u=Mv$. By symmetry and $M^{-1}u=v$,
$$
Q_M(v)=\psi\bigl(\tfrac12 v^{\mathsf T}Mv\bigr)
=\psi\bigl(\tfrac12 u^{\mathsf T}M^{-1}u\bigr)=1.
$$
This is exactly how `GaussAdm` pays `h1` in the last branch of `normSq_sum`. The same admissibility, polarized on the inverse side, paid for $N\subseteq P$. The forward radical test uses `cb1` to replace the section lift of the test vector by any vector in $P$. The reverse test uses `cb2` to replace the chosen radical lift by $M^{-1}u$ and then tests against the annihilator.

It follows that the two factors in `normSq_sum` are $[P:J]$ and $[N:J]$. At the theorem statement they are Lean relative indices of $J$ in $P$ and in $N$. The proof first takes cardinalities of the images under `prj`, and the containments justify the ordinary-index notation here. The nonzero relative-index premise gives finiteness for constructing a `Fintype`. In this proof `Nat.card` uses zero for an infinite type. The result at this stage is the **unweighted** square $|S|^2=[P:J][N:J]$. [Declaration map](../sources/quadratic-gauss-sums-source-map.md#descent-and-the-radical)

## What the volume factor does

The archive's `intK` multiplies the finite sum by $v_J=\operatorname{vol}_R(\Lambda)^m$. Over a $p$-adic local field with Haar measure giving $R^m$ volume $1$, a compact open subgroup $J$ and each of its cosets have volume $v_J$. Indeed splitting $J$ and $R^m$ into cosets of their intersection gives the same relative-index ratio as `volL` in one dimension, and the product measure gives the $m$th power. The integrand is constant on each coset and zero outside a finite union. Its Haar integral is therefore $v_JS$. Refining $J$ to a smaller open subgroup contained in $J$ repeats each value by the refinement index and divides the coset volume by that index. This observation concerns the period subgroup for a fixed integrand. Changing the support lattice is the separate `GaussIndep` input.

The archive's local determinant formula uses more than counting. Set $v_P=\operatorname{vol}_R(L)^m$ and $v_N$ equal to the relative volume of $N$ against $R^m$. Multiplying the two indices by the coset volume gives $[P:J]v_J=v_P$ and $[N:J]v_J=v_N$. The `PerpLat` input supplies compact openness, biduality, and $\operatorname{vol}_R(L)\operatorname{vol}_R(L^\perp)=1$. The linear volume formula supplies $v_N=\operatorname{vol}_R(L^\perp)^m\operatorname{mod}_R(\det M^{-1})$, where the argument of the modulus is the determinant of the inverse matrix. Positivity and multiplicativity of the scalar modulus now give
$$
|v_JS|^2=v_Pv_N=\operatorname{mod}_R(\det M)^{-1}.
$$
Taking the positive square root gives `GaussModulus`. For a nonarchimedean local field with its usual normalized absolute value this reads $|\det M|_K^{-1/2}$ for the modulus of the weighted integral under the stated admissibility and character normalization. The raw finite sum still has the two-index modulus. In the archive the determinant of the ambient matrix can be a unit of $K$ while the finite bicharacter has a nonzero radical. The determinant formula determines a magnitude. The complex unit factor needed for the Hessian is obtained by dividing out that magnitude.

**A local check over $\mathbb Q_3$.** Take $m=1$, $R=L=\mathbb Z_3$ and the additive character with kernel $\mathbb Z_3$ and $\psi(1/3)=\omega$. Choose $M=2/3$ and $\Lambda=9\mathbb Z_3$. Then $L^\perp=L$ and $N=(3/2)\mathbb Z_3=3\mathbb Z_3$. For $u\in L^\perp$, the inverse quadratic argument is $3u^2/4\in\mathbb Z_3$, so admissibility holds. For $x\in L$ and $j\in\Lambda$, the change $(2xj+j^2)/3$ belongs to $\mathbb Z_3$, and the support condition is also invariant. On the nine classes the phase is $\omega^{x^2}$, with three occurrences of each residue modulo $3$. Thus $S=3(1+2\omega)$ and $|S|^2=27$, agreeing with $[L:\Lambda][N:\Lambda]=9\cdot3$. The coset volume is $1/9$, giving $|(1/9)S|^2=1/3=|2/3|_3^{-1}$. The smaller quotient by $3\mathbb Z_3$ gives $1+2\omega$ and coset volume $1/3$, with the same weighted value.

**Scope in A2.** The body of `gaussModulus_of` goes from `normSq_sum` to the volume identities and the positive square root. The wrapper `gauss_sum_modulus_of_lattice` supplies `orthogonal_lattice_properties`. In `gauss_hessian_index_of_parts`, the magnitude gives $|\gamma(a)|=1$ after the Hessian determinant is substituted. The cost of proving the local volume and annihilator supplies and the other stationary-phase steps is recorded separately in the source map. [Declaration map](../sources/quadratic-gauss-sums-source-map.md#normalization-and-consumers)

**Reading status.** The general finite identity, lattice descent and examples are classical hand proofs [Expository]. Taylor calls triviality on the radical *tameness* and gives the modulus dichotomy in Theorem 1.13 [Paper]. The named proof bodies and their immediate consumers carry [Lean, read] at the map's indicated lines. Kernel replay and declaration-level Main reachability remain [Open] for this reading. [Taylor, pp. 4–5](https://arxiv.org/pdf/2208.06319#page=5) · [Sources and contributions](../sources/SOURCES.md#ch09-quadratic-gauss-sources)
