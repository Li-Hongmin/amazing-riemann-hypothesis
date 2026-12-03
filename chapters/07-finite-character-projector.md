<a id="gram-class-finite-character-projector"></a>

# 7.4.3.38 Finite character projection and the original Gram class

**Motivation.** In the extremal-parameter argument we start with a matrix $x$ whose source Gram is integral. We need a finite sum of vacuum translates in which the original representative $x$ occurs and every representative satisfies the comparison with $x$. Each self-dual lattice gives a sum over a whole set of classes. A change of representatives multiplies the terms by phases. Averaging these sums against the inverse phase at $x$ selects exactly the labels with the same phase character as $x$.

**Example.** For $B=\mathbb Z/3\mathbb Z$ and $\zeta=e^{2\pi i/3}$, let $F_j=A+\zeta^jX+\zeta^{2j}Z$. The average $(F_0+\zeta^2F_1+\zeta F_2)/3$ gives $X$. This works in any complex vector space. If two labels have the character $j\mapsto\zeta^j$, the average gives the sum of their vectors. The two full calculations below include this case.

## The finite identity

**Definition.** Let $B$ be a finite additive abelian group, $Y$ a finite set of labels, and $x\in Y$. Let $\chi_y(b)=\chi(b,y)\in\mathbb C$ satisfy $\chi_y(b+b')=\chi_y(b)\chi_y(b')$ and $\chi_y(b)\ne0$ for all $b,b'\in B$ and $y\in Y$. Write
$$
C_x=\{y\in Y:\chi_y(b)=\chi_x(b)\text{ for all }b\in B\},
\qquad F_b=\sum_{y\in Y}\chi_y(b)v_y
$$
for vectors $v_y$ in a complex vector space $M$.

**Lemma (finite character orthogonality).** Under these hypotheses,
$$
\sum_{b\in B}\chi_x(b)^{-1}F_b=|B|\sum_{y\in C_x}v_y.
\tag{1}
$$

*Proof.* The nonzero identity $\chi_y(0)=\chi_y(0)^2$ gives $\chi_y(0)=1$. For each $y$, the ratio $\eta_y=\chi_y/\chi_x$ is a character. Its sum is $|B|$ if $y\in C_x$. Otherwise choose $b_0$ with $\eta_y(b_0)\ne1$. Translation by $b_0$ permutes $B$, so $\eta_y(b_0)\sum_b\eta_y(b)=\sum_b\eta_y(b+b_0)=\sum_b\eta_y(b)$. The sum is zero. Distribute scalars and exchange the two finite sums to obtain $\sum_y(\sum_b\eta_y(b))v_y$, which is (1). The group has a zero element, so $|B|\ge1$ and the scalar $|B|$ is invertible in $\mathbb C$. Thus the normalized sum lies in every complex subspace containing all $F_b$. This is the proof of `sum_charSum_eq_card_filter`, with the character vanishing step supplied by Mathlib. [Finite-group reference](https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf)

## The local inputs and the finite Gram sum

**Local data.** Use the complete discretely valued field $L$ of characteristic zero, uniformizer $\varpi$, involution $\sigma$, odd residue parameter $q$, integral hermitian units $J_S,J_T$, skew unit $\delta$, character $\psi$, and complex space $M$ of the archived `LocPair`. Put $\mathcal O=\operatorname{intL}(L)$, $z^\dagger=(\sigma z)^t$, $D=\operatorname{Mat}_{n'\times n}(L)$ and $\Lambda=\operatorname{Mat}_{n'\times n}(\mathcal O)$. The unramified datum requires that $\sigma$ square to the identity, preserve the valuation and fix $\varpi$, that $v(\varpi)$ be the specified generator of valuation $-1$ in the multiplicative value group, that some integral $d$ satisfy $v(\sigma d-d)=1$, and that the residue field have cardinality $q^2$ with $q\ge2$. Since $q$ is odd, the residue field cannot have characteristic two, so $2$ is a unit. The forms and their inverses are integral, and $\sigma\delta=-\delta$. The character is trivial on the fixed integral scalars and satisfies $\psi(\varpi^{-1}a_0)\ne1$ for some fixed integral $a_0$. The full interface also includes the unitary pair action $\omega$, the span of translates of all integral vacua, and covariance and integral-unitary fixity. The two translation identities and the chosen vacuum condition are
$$
\begin{aligned}
H(y,u)&=\delta\,\operatorname{tr}(J_S^{-1}u^\dagger J_Ty),&
\beta(y,u)&=(H(y,u)+\sigma H(y,u))/2,\\
\rho(0)&=1,&
\rho(y)\rho(u)&=\psi(\beta(y,u))\rho(y+u),&
\rho(u)s&=s\quad(u\in\Lambda).
\end{aligned}
\tag{2}
$$
Write $e_y=\rho(y)s$. The finite-sum statement allows any such $s$. The extremal consumer additionally assumes $s\ne0$ and $\operatorname{span}_{\mathbb C}\{\rho(y)s:y\in D\}=M$.

**Definitions.** Let $A_x=J_S^{-1}x^\dagger J_T$ and $N_x=\{m\in\mathcal O^n:xm\in\mathcal O^{n'}\}$. The predicate $\operatorname{HomA}(x,y)$ requires $N_x\subseteq N_y$ and $yA_x\mathcal O^{n'}\subseteq\mathcal O^{n'}$. Using $\langle v,w\rangle_T=v^\dagger J_Tw$, the predicate $\operatorname{GramEq}(x,y)$ requires
$$
t\big(\langle ym,ym'\rangle_T-\langle xm,xm'\rangle_T\big)\in\mathcal O
$$
for every $m,m'\in\mathcal O^n$ and $t\in\mathcal O$ with $x(tm),x(tm')\in\mathcal O^{n'}$. This is the congruence tested at the original $x$. A basis matrix $a\in\mathrm{GL}_n(L)$ is self-dual when $a^\dagger J_Sa$ and its inverse $a^{-1}J_S^{-1}(a^{-1})^\dagger$ are integral. Put $K_a=\Lambda a^{-1}$ and
$$
\mathcal S=\operatorname{span}_{\mathbb C}\{w:\text{some self-dual }a
\text{ has }\rho(k)w=w\text{ for all }k\in K_a\}.
$$

**Theorem (finite Gram-class vacuum sum).** For a `LocPair` and `LocVac` as above, suppose $xJ_S^{-1}x^\dagger$ is integral. Using the two named existence inputs below, there is a finite $C\subseteq D$ containing $x$, with distinct classes modulo $\Lambda$, such that every $y\in C$ satisfies $\operatorname{HomA}(x,y)$ and $\operatorname{GramEq}(x,y)$ and $\sum_{y\in C}e_y\in\mathcal S$. The archive exports nonzero coefficients $c_y$ on $C$. Its production takes every $c_y=1$.

*The existence inputs.* The call to `selfDual_lattice_of_integral_gramMatrix` uses the unramified datum, oddness, the two integral hermitian units and the integral source Gram. It supplies a self-dual $a$ with the following three properties in addition to self-duality.

- For every $y\in D$, $\operatorname{HomA}(x,y)$ is equivalent to $ya\in\Lambda$.
- $a\mathcal O^n\cap\mathcal O^n=N_x$.
- $a\mathcal O^n+\mathcal O^n=\mathcal O^n+A_x\mathcal O^{n'}$.

The call to `exists_gramClass_reps_selfDualLattice_group` uses the same data and Gram integrality, all four properties of $a$, and the skew-unit, character triviality and conductor conditions. It supplies $Y\subseteq D$ finite, containing $x$, with pairwise distinct classes modulo $\Lambda$ and $\operatorname{HomA}(x,y)$ for every $y\in Y$. It also gives a finite additive abelian group $B$, self-dual basis matrices $a_b=b_0(b)$ and shifts $\ell(b,y)$ for $b\in B$, $y\in Y$, with
$$
\ell(b,y)\in\Lambda,\quad z_b(y)=y+\ell(b,y)\in K_{a_b},\quad
\forall k\in K_{a_b}\ \exists y\in Y:\ k-z_b(y)\in\Lambda.
\tag{3}
$$
For each $y$ the values $\chi_y(b)=\psi(-\beta(y,\ell(b,y)))$ are multiplicative under addition in $B$. The supplier gives the exact equivalence
$$
\operatorname{GramEq}(x,y)\quad\Longleftrightarrow\quad
\forall b\in B,\ \chi_y(b)=\chi_x(b) \qquad(y\in Y).
\tag{4}
$$
The [integral-Gram lattice construction](07-integral-gram-self-dual-lattice.md#integral-gram-self-dual-lattice) now proves the first of these inputs on the original parameter. The finite character-indexed representative family uses the same chosen basis and remains a named input.

*Proof.* First apply (2) to $s$ with $u\in\Lambda$. The left side is $e_y$, while the right side is $\psi(\beta(y,u))e_{y+u}$. Since $\psi(t)\psi(-t)=\psi(0)=1$, solve for the moved vector to get
$$
e_{y+u}=\psi(-\beta(y,u))e_y.
\tag{5}
$$
This inversion accounts for the negative sign in $\chi_y(b)$ and proves that every phase is nonzero. The inverse weight $\chi_x(b)^{-1}$ in (1) is then $\psi(\beta(x,\ell(b,x)))$.

For fixed $b$, define $Z_b=z_b(Y)$. If two images agree modulo $\Lambda$, then
$$
y-y'=(z_b(y)-z_b(y'))+(\ell(b,y')-\ell(b,y))\in\Lambda.
$$
Hence $y=y'$. This proves both injectivity of $z_b$ on $Y$ and distinctness modulo $\Lambda$ of its image. Every image lies in $K_{a_b}$, and every $k\in K_{a_b}$ is congruent to one of the images by (3). Thus the image maps bijectively to the classes of $K_{a_b}$ modulo $K_{a_b}\cap\Lambda$. By injective reindexing and (5),
$$
F_b=\sum_{y\in Y}\chi_y(b)e_y=\sum_{z\in Z_b}e_z.
\tag{6}
$$

Here is the fixedness argument from `vacuumTranslateSum_selfDualLattice_fixed`. Its hypotheses are a `LocPair` and a vacuum $s$, a self-dual $a$ and a finite $Z\subset K_a$ with distinct classes modulo $\Lambda$ and coverage of every $k\in K_a$ modulo $\Lambda$. To see the phases on $K_a$, put $R=a^{-1}$. For $w,w'\in\Lambda$ the trace can be rotated to give
$$
H(wR,w'R)=\delta\,\operatorname{tr}\big((RJ_S^{-1}R^\dagger)((w')^\dagger J_Tw)\big).
$$
The first factor is integral by self-duality, the second by integrality of $J_T$ and invariance of $\mathcal O$ under $\sigma$. As $\delta$ and $2$ are units, $\beta(wR,w'R)$ is fixed and integral. Therefore $\rho(k)\rho(k')=\rho(k+k')$ on $K_a$. For $k\in K_a$, each $k+z$ has a unique $f(z)\in Z$ in its class. The difference $k+z-f(z)$ belongs to $K_a\cap\Lambda$, so its operator fixes $s$. This gives $\rho(k)e_z=e_{f(z)}$. If $f(z)=f(z')$, subtracting the two integral differences shows $z-z'\in\Lambda$, hence $z=z'$. Finiteness makes $f$ a permutation, and summation proves fixedness. Applying this with $a=a_b$, $Z=Z_b$ shows that (6) itself belongs to the generating set of $\mathcal S$.

Now (1), (4) and (6) give
$$
\sum_{\substack{y\in Y\\\operatorname{GramEq}(x,y)}}e_y
=\frac1{|B|}\sum_{b\in B}\chi_x(b)^{-1}F_b\ \in\ \mathcal S.
\tag{7}
$$
Indeed $B$ is nonempty, so division is legitimate, and the span is closed under the indicated finite complex linear combination. The filtered set contains the same $x\in Y$ by equality of its character with itself. Each surviving coefficient is $1\ne0$, and membership in $Y$ carries both $\operatorname{HomA}$ and distinctness modulo $\Lambda$ into the filter. This gives all the required witnesses. The forwarding statement returns this existence result, so its consumer works with abstract nonzero $c_y$.

## The same class in the extremal sum

At `ExistsConjugateModelExtremalDualParameter.lean:28` the consumer takes the witnesses $C,c$ with the same $x$ that entered with integral source Gram. It transports the self-dual-vacuum span into the source-unitary orbit span using the already identified self-dual-lattice factorization, covariance and the standard-vacuum-line theorem for the cyclic $s$ (lines 39–68). Thus it can take $v=\sum_{y\in C}c_y e_y$. Write $\mu(y)=\operatorname{latIdx}(y)$, the cardinality of the image of $\mathcal O^n$ in $L^{n'}/\mathcal O^{n'}$ under $y$. By the integral-kernel comparison, the first part of $\operatorname{HomA}$ gives $\mu(y)\le\mu(x)$. The consumer takes $u$ to be the sum over $\mu(y)\ne\mu(x)$, so $u$ lies in the span of terms of strictly lower height. Splitting the finite sum gives
$$
v-u=\sum_{y\in P}c_y e_y,\qquad P=\{y\in C:\mu(y)=\mu(x)\}.
\tag{8}
$$
Lines 80–93 use the already published equal-height comparison for each surviving $y$ to obtain an integral target-unitary $h_y$ with $y-h_yx\in\Lambda$. Formula (5) relates $e_y$ to $e_{h_yx}$ by a nonzero scalar. Hence (8) lies in the required orbit span.

For nonvanishing, $x$ lies in $P$ because it lies in $C$ and has its own height. Let $V_{[y]}$ denote the span of translates in the class $[y]\in D/\Lambda$. Lines 95–121 invoke the established `locVac_span_classes_indep`. Each class subspace is disjoint from the sum of the others. Every $y\in P\setminus\{x\}$ has $[y]\ne[x]$, so if (8) were zero then $c_xe_x$ would belong to both $V_{[x]}$ and the sum of the other classes. It would therefore be zero. Yet $c_x\ne0$, and applying (2) with $-x,x$ gives $\rho(-x)e_x=\psi(\beta(-x,x))s$. This is nonzero by the consumer's hypothesis $s\ne0$ and the character inverse law. This proves the contradiction in lines 122–129. The filter keeps the whole $\operatorname{GramEq}$ subset, and independence prevents cancellation at the original class.

The published Gram recovery supplies an integral-Gram parameter to this argument through `RhoMemOfMkEq.lean:116–128`. At that call the parameter named $x$ here is the prior section's shifted parameter. Both filters retain that very matrix and the resulting nonzero vector passes through the already published return to the original orbit. [Integral Gram recovery](07-chains-of-theta-lifts.md#integral-gram-recovery) · [Equal-height comparison](07-chains-of-theta-lifts.md#equal-height-gram-class-integral-unitary) · [Vacuum-orbit span](07-chains-of-theta-lifts.md#fixed-vectors-opposite-vacuum-orbit)

## Two complete finite calculations

These are finite algebra models of (1), with independently specified labels, phases and vectors. They require only the listed finite group and complex vector space. The arithmetic local conclusions use the additional `LocPair` and lattice inputs in the theorem.

**1. The cyclic group of order three.** Take $B=\mathbb Z/3\mathbb Z$, in the order $0,1,2$, and $\zeta=e^{2\pi i/3}$. A character is determined by its value at $1$, whose cube is $1$. The table therefore lists all characters. Use independent basis vectors $A,X,Z$, with labels $a,x,z$ carrying those vectors.

| Character | Values in group order | Labels in the filter |
|---|---|---|
| $\chi_0$ | $(1,1,1)$ | $\{a\}$ |
| $\chi_1$ | $(1,\zeta,\zeta^2)$ | $\{x\}$ |
| $\chi_2$ | $(1,\zeta^2,\zeta)$ | $\{z\}$ |

The input sums in group order are $F_0=A+X+Z$, $F_1=A+\zeta X+\zeta^2 Z$, and $F_2=A+\zeta^2 X+\zeta Z$. For each row, invert its three values to get the weight vector. From $\zeta^3=1$ and $1+\zeta+\zeta^2=0$ we get
$$
\begin{aligned}
(F_0+F_1+F_2)/3 &= (3A+0X+0Z)/3=A,\\
(F_0+\zeta^2F_1+\zeta F_2)/3 &= (0A+3X+0Z)/3=X,\\
(F_0+\zeta F_1+\zeta^2F_2)/3 &= (0A+0X+3Z)/3=Z.
\end{aligned}
$$
At $x$ the normalization is $1/3$ and the filter is $\{x\}$. Using the forward weights $(1,\zeta,\zeta^2)$ for that label gives $Z$, showing the effect of omitting the inversion.

**2. The group of order four with two generators.** Take $B=(\mathbb Z/2\mathbb Z)^2$ in the order $(0,0),(1,0),(0,1),(1,1)$. Each character sends the two generators independently to $1$ or $-1$, and $\chi_{ij}(p,q)=(-1)^{ip+jq}$. Use independent basis vectors $A,X,Y,U,V$ with labels $a,x,y,u,v$.

| Character | Values in group order | Labels in the filter |
|---|---|---|
| $\chi_{00}$ | $(1,1,1,1)$ | $\{a\}$ |
| $\chi_{10}$ | $(1,-1,1,-1)$ | $\{x,y\}$ |
| $\chi_{01}$ | $(1,1,-1,-1)$ | $\{u\}$ |
| $\chi_{11}$ | $(1,-1,-1,1)$ | $\{v\}$ |

Put $S=X+Y$. The four input sums are $F_{00}=A+S+U+V$, $F_{10}=A-S+U-V$, $F_{01}=A+S-U-V$, and $F_{11}=A-S-U+V$. Every weight is its own inverse, and each average is normalized by $1/4$.
$$
\begin{aligned}
(F_{00}+F_{10}+F_{01}+F_{11})/4&=(4A+0S+0U+0V)/4=A,\\
(F_{00}-F_{10}+F_{01}-F_{11})/4&=(0A+4S+0U+0V)/4=X+Y,\\
(F_{00}+F_{10}-F_{01}-F_{11})/4&=(0A+0S+4U+0V)/4=U,\\
(F_{00}-F_{10}-F_{01}+F_{11})/4&=(0A+0S+0U+4V)/4=V.
\end{aligned}
$$
The two distinct labels $x,y$ have the same nontrivial character. Specialize the vectors by a linear map sending $X$ to $X$, $Y$ to $-X$, and fixing $A,U,V$. The same filter keeps both terms with coefficient one, each is nonzero, and their sum is zero. The labels can be distinct even though their image lines coincide. In the local argument the two labels represent distinct integral-lattice classes and the published independence prohibits that specialization.

## Hypothesis boundaries

**Character law.** On $\mathbb Z/3\mathbb Z$, keep one target label with trivial character and give a second label values $(1,1,-1)$. All values are nonzero but the second function fails multiplicativity at $1+1$. The normalized coefficient of the second label is $1/3$, although equality with the target function fails. If all values are zero, multiplicativity alone holds and the same inverse-weight formula cannot retain even a singleton label with nonzero vector.

**Complete coverage.** In the regular translation action of $\mathbb Z/2\mathbb Z$ on the space with basis $e_0,e_1$, use the zero subgroup for congruence. The singleton $\{0\}$ has distinct classes but misses $1$. Translation by $1$ sends its sum $e_0$ to $e_1$. In the fixedness proof the full representative set permits the permutation.

**Coefficient field and arithmetic scope.** The positive integer $|B|$ is invertible here because the coefficient field is $\mathbb C$. Over a field whose characteristic divides $|B|$, even the average of a single label with trivial character has an undefined normalization. The arithmetic equivalence (4), self-dual lattices and the full local models require their own archived inputs. The projection proves the finite-sum supply for a given `LocPair`. Existence of the local chart and selection of a nonzero cyclic vacuum remain separate inputs.

**Source note.** Local R3 [Lean, read] for the finite sum and its fixedness supplier. [Pinned declarations, publication references and reading scope](../sources/SOURCES.md#ch07-gram-class-finite-projector-sources)

The [representative-family construction](07-finite-gram-class-representatives.md#finite-gram-class-representative-family) supplies the second existence input used here. It proves that the correction phases detect the original Gram test.
