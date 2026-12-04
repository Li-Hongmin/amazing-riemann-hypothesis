<a id="artin-cyclic-induction"></a>

# 13.4.42 Artin cyclic induction for rational-valued characters

## Motivation

The [Burnside companion](13-burnside-solvability.md) uses algebraic integrality to constrain character values, and the [Clifford companion](13-clifford-correspondence.md) recovers an irreducible representation by inducing from an inertia group. Here induction answers a question about traces. Given a complex character with rational values, can we recover its trace at every element using just the actions on cosets of cyclic subgroups?

Each such action tests whether a conjugate of a cyclic subgroup contains the element. It therefore sees the cyclic subgroup the element generates. The first step is to show that a rational-valued character has the same invariance. Then inclusion among the actual cyclic subgroups gives a finite system of cumulative sums that we can invert explicitly. The inverse also explains how denominators enter even though the character values are integers. [Chapter 13](13-greens-theorem-and-the-literature-layer.md) · [Sources](../sources/SOURCES.md#ch13-artin-cyclic-induction-sources)

## First calculations by hand

Write $p_H$ for the character of the action on left cosets $G/H$. In a basis indexed by cosets, its value at $g$ is the number of cosets fixed by $g$. The following tables count those cosets directly. After proving the theorem we will recover the coefficients from the inclusion poset and check the expansions at every class.

### The symmetric group on three letters

Let $t=(12)$ and $r=(123)$. The conjugacy classes are represented by $1,t,r$ and have sizes $1,3,2$. Set $T=\langle t\rangle$ and $A=\langle r\rangle=A_3$. Every nonidentity element generates one of the three subgroups of order two or the unique subgroup of order three. Thus $1,T,A$ represent all conjugacy classes of cyclic subgroups.

The regular action on $G/1$ fixes every point at $1$ and no points at $t,r$. The stabilizer of the letter $3$ is $T$, so $gT\mapsto g(3)$ identifies $G/T$ with the three letters. The identity fixes three, $t$ fixes one, and $r$ fixes none. On $G/A$ the quotient of order two acts regularly, so $1$ and $r$ fix both points and $t$ interchanges them. The permutation module on three letters is the direct sum of the constant line and the standard plane of vectors with coordinate sum zero. Subtracting the trace of the line gives the last row.

| Character | $1$ | $t$ | $r$ |
|---|---:|---:|---:|
| $p_1$ | 6 | 0 | 0 |
| $p_T$ | 3 | 1 | 0 |
| $p_A$ | 2 | 0 | 2 |
| $\chi_{\mathrm{std}}$ | 2 | 0 | $-1$ |

### The quaternion group

Write $Q_8=\{1,z,a,za,b,zb,c,zc\}$, where $z=-1$, $a^2=b^2=c^2=z$, $ab=c$, and $ba=zc$. Its conjugacy classes are $\{1\}$, $\{z\}$, $\{a,za\}$, $\{b,zb\}$ and $\{c,zc\}$. Indeed $1,z$ are central. Conjugation by either of the other two order-four generators interchanges a noncentral generator with its negative and preserves its order-four subgroup.

The cyclic subgroups are $1$, $Z=\langle z\rangle$, $A=\langle a\rangle$, $B=\langle b\rangle$ and $C=\langle c\rangle$. Each is normal, since $Z$ is central and the last three have index two. For a normal subgroup $H$, the action on $G/H$ factors through the regular action of the quotient. So $p_H(g)=[G:H]$ on $H$ and $0$ elsewhere. The degrees are $8,4,2,2,2$. Each of $A,B,C$ contains $1,z$ and just its own noncentral pair.

Use the quaternion plane of the [Frobenius–Schur companion](13-frobenius-schur-indicator.md#the-quaternion-plane). In the cited model $z$ acts by $-I$ and $a,b$ act by the following matrices.
$$
\begin{pmatrix}\mathrm i&0\\0&-\mathrm i\end{pmatrix},
\qquad
\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The first is diagonal with distinct eigenvalues and the second interchanges the two eigenlines, so there is no common invariant line. The two matrices and their product have trace zero, as do their negatives. This is the unique irreducible of degree two. The commutator subgroup is $Z$, since $[a,b]=z$ and the quotient is abelian, so the four linear characters come from the quotient of order four. Together with the plane they account for the full sum of squared degrees $4+2^2=8$.

| Character | $1$ | $z$ | $a$ | $b$ | $c$ |
|---|---:|---:|---:|---:|---:|
| $p_1$ | 8 | 0 | 0 | 0 | 0 |
| $p_Z$ | 4 | 4 | 0 | 0 | 0 |
| $p_A$ | 2 | 2 | 2 | 0 | 0 |
| $p_B$ | 2 | 2 | 0 | 2 | 0 |
| $p_C$ | 2 | 2 | 0 | 0 | 2 |
| $\chi_{\mathrm{quat}}$ | 2 | $-2$ | 0 | 0 | 0 |

## Definitions

Let $G$ be a finite group. Write $\mathcal C(G)$ for the set of **all** its cyclic subgroups, including the identity subgroup, ordered by inclusion. Write $\mathcal R$ for a choice of one representative of each $G$-conjugacy class in $\mathcal C(G)$. For $H\le G$, put
$$
p_H=\operatorname{Ind}_H^G\mathbf 1_H.
$$
Here $\mathbf 1_H$ is the trivial character. The induced module $\mathbb C[G]\otimes_{\mathbb C[H]}\mathbb C$ is $\mathbb C[G/H]$. The map sends $x\otimes 1$ to the basis element indexed by $xH$. It is well-defined by the tensor relation, and the inverse sends that basis element to $x\otimes 1$ independently of the choice of $x$ in the coset.

Let $V_{\mathbb Q}(G)$ be the vector space of functions $f:G\to \mathbb Q$ that are constant on conjugacy classes and satisfy $f(g)=f(h)$ whenever $\langle g\rangle=\langle h\rangle$. Such an $f$ has a well-defined value $F(D)$ on generators of each $D\in\mathcal C(G)$, and $F$ is invariant under conjugating the subgroup. Conversely, any conjugation-invariant $F$ on $\mathcal C(G)$ determines $f(g)=F(\langle g\rangle)$. These procedures are mutually inverse.

## Lemma 1. Rational character values and powers

Let $\chi$ be the character of a finite-dimensional complex representation $\rho$. For $g$ of order $m$ and an integer $a$ coprime to $m$, the cyclotomic automorphism $\sigma_a$ of $\mathbb Q(\zeta_m)$ carrying $\zeta_m$ to $\zeta_m^a$ satisfies
$$
\sigma_a(\chi(g))=\chi(g^a).
$$
If $\chi$ is rational-valued, then $\chi\in V_{\mathbb Q}(G)$ and $\chi(g)\in\mathbb Z$ for every $g$.

**Proof.** For $m>1$ the automorphism exists by irreducibility of the cyclotomic polynomial over $\mathbb Q$. Both primitive roots define the same simple extension by the same minimal polynomial, so evaluation at $\zeta_m^a$ gives an automorphism of the field generated by $\zeta_m$. For $m=1$ the field is $\mathbb Q$ and the assertion is the identity. The matrix $\rho(g)$ satisfies $X^m-1$, which has distinct roots over $\mathbb C$, so it is diagonalizable with eigenvalues $\lambda_j=\zeta_m^{u_j}$. On each eigenline the power $g^a$ acts by $\lambda_j^a$, also for negative $a$ because all $\lambda_j$ are units. Taking the trace gives the claimed equality. If the trace is rational, $\sigma_a$ fixes it. The generators of $\langle g\rangle$ are exactly the $g^a$ with $\gcd(a,m)=1$, and trace is invariant by conjugation.

Each eigenvalue is an algebraic integer since it solves $X^m-1=0$. The trace is an algebraic integer since algebraic integers are closed under addition. A rational algebraic integer is an integer. Indeed if $u/v$ is in lowest terms and satisfies a monic integer polynomial, multiplication by $v$ to the degree of that polynomial shows $v\mid u^d$, with $d$ the degree, so $v=1$ for $v>0$. This proves both assertions. [Milne, *Fields and Galois Theory*, v5.10, Proposition 5.8, Lemma 5.9 and Theorem 5.10](https://www.jmilne.org/math/CourseNotes/FT.pdf)

## Lemma 2. Fixed cosets and the normalizer factor

For $D=\langle g\rangle$ and $C\in\mathcal C(G)$, let $N_G(C)=\{x\in G:xCx^{-1}=C\}$. The two descriptions of the trace are
$$
p_C(g)=\frac{1}{|C|}\#\{x\in G:x^{-1}gx\in C\}
=[N_G(C):C]\sum_{E\sim_G C}\mathbf 1_{\{D\le E\}}.
$$
In the sum, $E$ runs over distinct actual subgroups conjugate to $C$, and the indicator is $1$ when $D\le E$.

**Proof.** The $xC$ diagonal entry of the permutation matrix is $1$ precisely when $gxC=xC$. This is equivalent to $x^{-1}gx\in C$, which holds simultaneously for all $|C|$ choices of the representative of a fixed coset. The condition is also equivalent to $D\le xCx^{-1}$. The map $x\mapsto xCx^{-1}$ has a fiber of size $|N_G(C)|$ at each conjugate. Indeed all solutions to $xCx^{-1}=x_0Cx_0^{-1}$ form the coset $x_0N_G(C)$. Dividing by $|C|$ therefore gives exactly $[N_G(C):C]$ fixed cosets per containing conjugate. This also shows $p_C\in V_{\mathbb Q}(G)$. Conjugate choices of $C$ give the same character because they index the same set of conjugates and the same normalizer index.

## Lemma 3. Inversion on a finite poset

On any finite poset $P$, there is a unique solution $b:P\to \mathbb Q$ to
$$
F(D)=\sum_{E\ge D} b(E)\qquad(D\in P).
$$
It is given by
$$
b(D)=\sum_{E\ge D}\mu(D,E)F(E),
$$
where $\mu(D,D)=1$ and $\mu(D,E)=-\sum_{D\le T<E}\mu(D,T)$ for $D<E$. In particular, integer-valued $F$ has integer-valued $b$.

**Proof.** Solve first at maximal elements, then downward, by $b(D)=F(D)-\sum_{E>D}b(E)$. At every step only previously determined terms occur, giving existence and uniqueness. The recursion for $\mu$ is well-defined by increasing size of the interval and gives integer values. It implies $\sum_{D\le T\le E}\mu(D,T)=1$ if $D=E$ and $0$ otherwise. Substitute the cumulative sum for $F(E)$ into the proposed inverse and group by the final index $U$.
$$
\sum_{E\ge D}\mu(D,E)F(E)
=\sum_{U\ge D} b(U)\sum_{D\le E\le U}\mu(D,E)
=b(D).
$$
Thus the formula recovers the unique solution. This proof requires a finite poset and works even when several maximal elements have no common upper bound.

## Theorem. The rational cyclic permutation basis

**[Expository]** The characters $p_C$, for $C\in\mathcal R$, form a $\mathbb Q$-basis of $V_{\mathbb Q}(G)$. For $f\in V_{\mathbb Q}(G)$ with associated $F$, the coefficient of $p_C$ is
$$
a_C=\frac{|C|}{|N_G(C)|}
       \sum_{\substack{E\in\mathcal C(G)\\C\le E}}\mu(C,E)F(E).
$$
If $f$ has integer values, $|G|f$ is an integer linear combination of the $p_C$. In particular the statement holds for every rational-valued complex character $\chi$.

**Proof.** Use Lemma 3 on $\mathcal C(G)$ to get $b$ from $F$. Conjugating the subgroups by $x\in G$ bijects the overgroups of $D$ with those of $xDx^{-1}$. Since $F$ is invariant, the function $E\mapsto b(xEx^{-1})$ solves the same cumulative-sum equations as $b$. Uniqueness gives $b(xEx^{-1})=b(E)$.

Now group the full sum by conjugacy classes of cyclic subgroups, using Lemma 2 at the last step.
$$
\begin{aligned}
f(g)&=\sum_{\substack{E\in\mathcal C(G)\\\langle g\rangle\le E}}b(E)\\
&=\sum_{C\in\mathcal R} b(C)\sum_{E\sim_G C}\mathbf 1_{\{\langle g\rangle\le E\}}\\
&=\sum_{C\in\mathcal R}\frac{|C|}{|N_G(C)|}\,b(C)\,p_C(g).
\end{aligned}
$$
This gives the asserted expansion. To see uniqueness directly, any proposed linear combination with coefficients $a_C'$ has, by the same fixed-coset formula, cumulative coefficients $b'(E)=[N_G(C):C]a_C'$ when $E\sim_G C$. These must equal $b(E)$ by Möbius inversion. The normalizer indices are positive, so all $a_C'$ are forced. In particular the only combination giving zero has all coefficients zero.

For integer-valued $f$, Lemma 3 gives $b(C)\in\mathbb Z$. Therefore
$$
|G|a_C=[G:N_G(C)]\,|C|\,b(C)\in\mathbb Z.
$$
The class of $C$ has $[G:N_G(C)]$ distinct subgroups, and each fixed coset was counted $|C|$ times among its lifts to $G$. Thus the integer coefficient of $p_C$ in $|G|f$ incorporates both counts. Lemma 1 supplies the invariance and integer values needed for $f=\chi$. The trivial group has a single subgroup and coefficient $f(1)$, in agreement with the formula. $\square$

## Recovering the two expansions

**The standard plane of $S_3$.** Each of the three order-two subgroups and the unique order-three subgroup is maximal in $\mathcal C(G)$. Their $b$ values are $0,0,0,-1$. At the identity subgroup the upper sum must be $2$, so $b(1)=2-(-1)=3$. The normalizer of $T$ is $T$ itself. Any normalizer element centralizes its unique nonidentity element, and the centralizer of $(12)$ is $\{1,(12)\}$. The normalizers of $1$ and $A$ are $G$. The three indices $[N_G(H):H]$ in the order $1,T,A$ are $6,1,2$. Consequently
$$
\chi_{\mathrm{std}}=\tfrac12p_1+0p_T-\tfrac12p_A.
$$
At the identity this gives $6/2-2/2=2$, at $t$ it gives $0/2-0/2=0$, and at $r$ it gives $0/2-2/2=-1$. In particular the evenness test at $r$ already forces a denominator. The plane itself is defined over $\mathbb Q$ by the sum-zero subspace of $\mathbb Q^3$. Its denominator is a property of the specified cyclic basis.

**The quaternion plane of $Q_8$.** The three order-four cyclic subgroups are maximal, so $b(A)=b(B)=b(C)=0$. All three contain $Z$, hence $b(Z)=-2$. At the identity $b(1)=2-(-2)=4$. Since all the cyclic subgroups are normal, the indices are $8,4,2,2,2$ in the order $1,Z,A,B,C$. Thus
$$
\chi_{\mathrm{quat}}=\tfrac12p_1-\tfrac12p_Z.
$$
At $1$ the right side gives $8/2-4/2=2$, and at $z$ it gives $0/2-4/2=-2$. At each of $a,b,c$ both terms vanish, giving zero in all three noncentral classes. For any positive integer $d$, the basis coefficients of $d\chi_{\mathrm{quat}}$ are $d/2,-d/2,0,0,0$. They are integers exactly when $d$ is even. The minimum is $2$, whereas the uniform multiplier $|Q_8|$ is $8$.

## Remarks and scope

The denominator and the field of definition answer different questions. The preceding $S_3$ example has a rational model. The $Q_8$ plane has Frobenius–Schur indicator $-1$ by the existing calculation and hence has no real model. A rational model would extend first to a real model and then to the complex plane, which is impossible. The rational linear relation above holds among characters and does not perform such a descent. [Frobenius–Schur companion](13-frobenius-schur-indicator.md#the-quaternion-plane)

The coefficients may be negative. At $z$ every permutation character is a nonnegative fixed-point count, while $\chi_{\mathrm{quat}}(z)=-2$, so even allowing noncyclic subgroups cannot give a nonnegative permutation expansion in this example. For an arbitrary rational class function the generator condition is essential. On the abelian group of order three one can assign the two nonidentity generators different rational values. Every coset permutation character takes equal values on those generators.

The theorem concerns trivial characters of cyclic subgroups and the specified space of rational class functions. The classical broader complex-character form allows nontrivial characters on cyclic subgroups. The Euler-factor comparison in Chapter 2 starts with an already induced character and compares factors through inertia and Frobenius. It makes no spanning assertion. The finite induction formula is shared by the two discussions. [Serre, §§9.2–9.4 and 12.5](https://math.mcgill.ca/darmon/courses/23-24/algebra4/Serre.pdf) · [Chapter 2, §2.5.2.6](02-functional-equations-and-primitive-characters.md#artin-regular-dedekind-zeta)

The source record identifies the pinned bodies used for permutation traces, ordinary induction, cyclotomic automorphisms and poset inversion. The cyclic basis and its denominator formula are proved here as a classical supplement. A matching complete formal statement and a consumer of the complete theorem were not located in the fixed sources. [Declaration map](../sources/SOURCES.md#ch13-artin-cyclic-induction-sources)
