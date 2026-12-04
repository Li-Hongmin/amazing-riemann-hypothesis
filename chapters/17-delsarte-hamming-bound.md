# Delsarte’s linear programming bound in binary Hamming space

## Motivation

How many binary words of length $n$ can we choose if any two distinct words must differ in at least $d$ positions? The list of pairwise distances carries more information than the minimum alone. If we count distances from every word and average, the resulting numbers satisfy linear inequalities imposed by the Fourier characters of the cube. A single test polynomial can combine those inequalities into an upper bound for the code size.

Chapter 17 asks how to exclude short integer relations among triples in a host set. Coding gives another finite exclusion problem, with forbidden distances between pairs. Cauchy–Davenport addresses the growth of a prime-cyclic sumset, and Erdős–Ko–Rado addresses intersections inside one layer of the Boolean lattice. Here we allow a code to occupy several layers and use the finite Fourier and Bochner conventions for a function of the difference of two words. [Chapter 17, §17.1.2](17-behrends-sphere-lemma-and-host-geometry.md#p13-hamming-lp-companion) · [Cauchy–Davenport](17-cauchy-davenport.md) · [Erdős–Ko–Rado](17-erdos-ko-rado.md) · [Finite Fourier](FINITE_ABELIAN_FOURIER_SUPPORT_AND_EQUALITY_TEXTBOOK_EN.md#definitions-and-normalization) · [Finite Bochner](FINITE_ABELIAN_BOCHNER_AND_GRAM_SPECTRUM_TEXTBOOK_EN.md)

## Two codes to keep in view

**Four even-weight words.** The words $000,011,101,110$ in the three-dimensional cube have all six distinct unordered pairs at distance $2$. The four diagonal pairs have distance $0$. In ordered-pair counts this gives $(4,0,12,0)$, and division by four gives the distance distribution $(1,0,3,0)$. Can a fifth word be chosen while retaining minimum distance $2$?

**A nonlinear code.** Take $C=\{000,001,110\}$. Its three unordered pairs have distances $1$ from $000$ to $001$, $2$ from $000$ to $110$, and $3$ from $001$ to $110$. The ordered counts are $(3,2,2,2)$, so the distance distribution is $(1,2/3,2/3,2/3)$. This code contains zero and fails closure because $001+110=111$ lies outside the code. The Fourier constraints below apply to each example.

## Definitions

Write $G=(\mathbb Z/2\mathbb Z)^n$, with coordinatewise addition. The support of a word $z$ is the set of coordinates where $z$ is $1$. Write $\operatorname{wt}(z)$ for its cardinality and $\operatorname{dist}(x,y)=\operatorname{wt}(x-y)$ for the Hamming distance. In this group $x-y=x+y$. Fix a nonempty subset $C$ of $G$ and put $M=|C|$. If $M\ge 2$, its minimum distance is the minimum over distinct $x,y\in C$. The theorem also works whenever $d\ge 1$ is an integer lower bound on all these distances, with the singleton convention described below.

Set
$$
A_i=\frac{|\{(x,y)\in C^2:\operatorname{dist}(x,y)=i\}|}{M}
\qquad (0\le i\le n).
$$
This averages the number of neighbors at distance $i$ from a word of $C$. All pairs are ordered. The diagonal contributes exactly $M$ pairs, so $A_0=1$. Every other pair appears with its reverse, and the distance classes partition the $M^2$ pairs. Thus $A_i\ge 0$, $\sum_{i=0}^n A_i=M$, and $A_i=0$ for $1\le i<d$.

For $0\le j,i\le n$, define the binary Krawtchouk values by
$$
K_j(i)=\sum_{r=0}^{j}(-1)^r\binom{i}{r}\binom{n-i}{j-r}.
$$
A binomial coefficient with nonnegative top is zero when its lower index lies outside the integers from zero to the top. In particular $K_0(i)=1$, $K_j(0)=\binom{n}{j}$, and $K_1(i)=n-2i$ when $n\ge 1$.

## Lemma. The characters at one weight [Expository]

For $u,x\in G$ put $\chi_u(x)=(-1)^{u\cdot x}$, reading the dot product in $\mathbb Z/2\mathbb Z$ as $0$ or $1$ in the exponent. Then
$$
\sum_{\operatorname{wt}(u)=j}\chi_u(x)\overline{\chi_u(y)}
=K_j(\operatorname{dist}(x,y)).
$$

**Proof.** Each $\chi_u$ is multiplicative under addition, and the characters of $G$ are exactly these functions. Indeed, any complex character takes each coordinate unit vector to a square root of $1$, and these $n$ signs determine it on all words. We have $\chi_u(x)\overline{\chi_u(y)}=\chi_u(x-y)$, since conjugation inverts a character value of modulus one.

Let $D$ be the support of $x-y$ and $i=|D|$. A word $u$ of weight $j$ corresponds to its $j$-element support $U$. If $r=|D\cap U|$, the character value on $x-y$ is $(-1)^r$. The support is recovered uniquely from its $r$ coordinates in $D$ and its $j-r$ coordinates outside $D$. There are exactly $\binom{i}{r}\binom{n-i}{j-r}$ choices, including zero choices in the impossible cases. Summing the signed contributions gives the displayed formula. $\square$

## The distance-distribution inequalities [Expository]

Use the counting Fourier coefficient $S_u=\widehat{\mathbf 1_C}(u)=\sum_{x\in C}\overline{\chi_u(x)}$. For each $j$,
$$
B_j:=\sum_{i=0}^n A_i K_j(i)
=\frac{1}{M}\sum_{\operatorname{wt}(u)=j}|S_u|^2\ge 0.
$$

**Proof.** Group the ordered-pair sum by distance and apply the lemma. Since the sums are finite,
$$
\begin{aligned}
\sum_{i=0}^n A_i K_j(i)
&=\frac{1}{M}\sum_{(x,y)\in C^2}K_j(\operatorname{dist}(x,y))\\
&=\frac{1}{M}\sum_{\operatorname{wt}(u)=j}
   \left(\sum_{x\in C}\chi_u(x)\right)
   \left(\sum_{y\in C}\overline{\chi_u(y)}\right)\\
&=\frac{1}{M}\sum_{\operatorname{wt}(u)=j}|S_u|^2.
\end{aligned}
$$
The product in the middle is a complex number times its conjugate. The denominator comes from the distance distribution and is $M$ even though there are $M^2$ pairs. The weight-zero term consists only of $u=0$, so $S_0=M$ and $B_0=M$. At any weight $j$, $B_j=0$ exactly when every coefficient of that weight vanishes. $\square$

## The Delsarte linear programming bound [Expository]

Suppose $f=\sum_{j=0}^n f_jK_j$ has real coefficients with $f_0>0$ and $f_j\ge 0$ for $1\le j\le n$. Assume $f(i)\le 0$ at all integer distances $d\le i\le n$. Then
$$
|C|\le \frac{f(0)}{f_0}.
$$

**Proof.** Use the same normalized ordered-pair sum for both comparisons. By the character calculation,
$$
\frac{1}{M}\sum_{(x,y)\in C^2} f(\operatorname{dist}(x,y))
=\sum_{j=0}^n f_j B_j
=f_0M+\frac{1}{M}
 \sum_{\substack{u\in G\\u\ne 0}} f_{\operatorname{wt}(u)} |S_u|^2
\ge f_0M.
$$
On the distance side the $M$ diagonal pairs each contribute $f(0)$, and every other pair contributes at most zero. Hence
$$
\frac{1}{M}\sum_{(x,y)\in C^2} f(\operatorname{dist}(x,y))
=f(0)+\sum_{i=d}^n A_i f(i)\le f(0).
$$
Divide by $f_0>0$. $\square$

The finite Bochner viewpoint reads the same calculation as a test of the difference kernel $g(x-y)$, where $g(z)=f(\operatorname{wt}(z))$. Its character expansion has coefficient $f_{\operatorname{wt}(u)}$ at $u$. Testing the resulting positive semidefinite matrix on the indicator of $C$ gives the character sum in the proof, including the explicit contribution $f_0M$ after dividing by $M$. [Finite Bochner](FINITE_ABELIAN_BOCHNER_AND_GRAM_SPECTRUM_TEXTBOOK_EN.md)

**Equality for this code and this certificate.** There are two nonnegative differences in the proof. The distance difference is $\sum_{i=d}^n A_i(-f(i))$. It vanishes exactly when the positive-distance support of $A$ is contained in the zero set of $f$. The Fourier difference is $M^{-1}\sum_{u\ne 0} f_{\operatorname{wt}(u)}|S_u|^2$. It vanishes exactly when $S_u=0$ for every $u\ne 0$ whose weight has $f_{\operatorname{wt}(u)}>0$. Equality holds if and only if both conditions hold. Modes at weights with coefficient zero can survive.

**The finite linear program.** One may maximize $\sum_i a_i$ over real $a_i\ge 0$ subject to $a_0=1$, $a_i=0$ for $1\le i<d$, and $\sum_i a_iK_j(i)\ge 0$ for all $j$. Every code gives a feasible vector. After scaling $f_0$ to one, the two comparisons bound the objective for every feasible vector, using its nonnegative transformed entries in place of $B_j$. This is weak duality. Certifying the LP optimum takes a matching feasible objective or an optimality argument, and realizing that value as a code size also takes a code. The next example supplies both witnesses.

## The computations

For $n=3$, expand $(1-t)^i(1+t)^{3-i}$ in $t$. Choosing $r$ of the $i$ factors of the first kind and $j-r$ of the remaining factors gives $K_j(i)$ as the coefficient of $t^j$.

| $i$ | $K_0(i)$ | $K_1(i)$ | $K_2(i)$ | $K_3(i)$ |
| --- | ---: | ---: | ---: | ---: |
| $0$ | $1$ | $3$ | $3$ | $1$ |
| $1$ | $1$ | $1$ | $-1$ | $-1$ |
| $2$ | $1$ | $-1$ | $-1$ | $1$ |
| $3$ | $1$ | $-3$ | $3$ | $-1$ |

For the even-weight code, take $f(i)=2-i=(K_0(i)+K_1(i))/2$. Then $f_0=f_1=1/2$ and $f_2=f_3=0$. At the threshold and above, $f(2)=0$ and $f(3)=-1$. The distance support is $\{0,2\}$, so the distance comparison is an equality. The full list of counting coefficients is as follows, with the nonlinear example alongside.

| $u$ | $\operatorname{wt}(u)$ | $S_u$ for $\{000,011,101,110\}$ | $S_u$ for $\{000,001,110\}$ |
| --- | ---: | ---: | ---: |
| $000$ | $0$ | $4$ | $3$ |
| $001$ | $1$ | $0$ | $1$ |
| $010$ | $1$ | $0$ | $1$ |
| $100$ | $1$ | $0$ | $1$ |
| $011$ | $2$ | $0$ | $-1$ |
| $101$ | $2$ | $0$ | $-1$ |
| $110$ | $2$ | $0$ | $3$ |
| $111$ | $3$ | $4$ | $1$ |

In the even-weight code each coordinate is $1$ on two words, so each one-coordinate character is balanced. A two-coordinate character agrees with the remaining one-coordinate character on even-weight words. The $111$ character equals $1$ throughout the code. Thus $(B_0,B_1,B_2,B_3)=(4,0,0,4)$. The only constrained nonzero weight in the equality test is weight $1$, where all three coefficients vanish. The two comparisons give $2=(1/2)\cdot4=f(0)$. The certificate proves the upper bound $4$, and the four words attain it.

For the nonlinear code the sign sum is $S_u=1+(-1)^{u_3}+(-1)^{u_1+u_2}$ with coordinates indexed $1,2,3$. The weight sums of squares, divided by three, give
$$
(B_0,B_1,B_2,B_3)=\left(3,\frac{1+1+1}{3},
 \frac{1+1+9}{3},\frac{1}{3}\right)
=\left(3,1,\frac{11}{3},\frac{1}{3}\right).
$$
For example the distance-side weight-two sum is $3+\frac23(-1-1+3)=11/3$. The entire distribution came from ordered pairs of a set with no additive-closure requirement.

## Boundary cases and the reading path

The zero distance is reserved for the diagonal. A set of distinct words has positive distances off the diagonal, so one may take $d=1$ when imposing no further restriction. If the sign condition were imposed with $d=0$, it would require $f(0)\le 0$, whereas $f(0)=\sum_j f_j\binom{n}{j}\ge f_0>0$. There is then no feasible certificate of this form.

A singleton has no distinct pair, so its minimum over distinct pairs can be left undefined or set to $+\infty$. The threshold formulation allows any positive integer $d$ for a singleton. Its distribution is $(1,0,\ldots,0)$ and $|S_u|^2=1$ at every mode, so $B_j=\binom{n}{j}$. When $d>n$ the sign range is empty and a nonempty admissible code necessarily has one word. The constant certificate $f=K_0$ gives the sharp bound $1$. For a singleton, any positive coefficient at a nonzero weight makes the Fourier comparison strict. For $n=0$ the empty word is the sole word, so the same constant certificate applies and the only character has weight zero.

Delsarte’s 1973 association-scheme treatment gives the inner-distribution inequality and the linear programming bounds. McEliece, Rodemich, Rumsey and Welch state the binary inequalities in §II, equations (2.2)–(2.4), printed p. 159, and the polynomial form in §III, Theorem 1, printed p. 161. The Delsarte cited in Chapter 13 through Rota belongs to the earlier subspace-lattice Möbius calculation. [Classical sources and declaration map](../sources/SOURCES.md#ch17-delsarte-hamming-sources) · [Chapter 13 subspace-lattice attribution](13-greens-theorem-and-the-literature-layer.md#13493-möbius-inversion-of-affine-dimension-sums)

The pinned archive supplies finite character orthogonality, Hamming distance on finite products, squared-modulus identities and binomial counts. A2 uses whole-dual character orthogonality to select the principal ray class in §17.4.9. The host’s separate sphere construction gives the integer range and `NoRel` in §17.4.2, which §17.4.3 uses to bound hits in an orbit window. The binary weight-shell sum, size certificate and equality test above are classical background for the finite exclusion question. [Pinned declarations and calls](../sources/SOURCES.md#ch17-delsarte-hamming-sources) · [Principal ray-class projection](17-behrends-sphere-lemma-and-host-geometry.md#1749-the-finite-character-projection-onto-the-principal-ray) · [Sphere witness](17-behrends-sphere-lemma-and-host-geometry.md#1742-strict-sphere-convexity-and-hostthickexists-with-explicit-constant-c32-thickexistslean) · [Orbit-window bound](17-behrends-sphere-lemma-and-host-geometry.md#1743-from-norel-to-the-2-frobenius-orbit-window-bound-thickorbitlean-framefactslean-atmosttwothickinwindowlongorbitlean)
