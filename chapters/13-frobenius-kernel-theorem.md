# 13.4.44 The Frobenius kernel theorem

> **[Expository]** The classical finite-group theorem and the calculations below are a companion to the induction and finite-character arguments of Chapter 13. The fixed Lean sources supply the character-theoretic ingredients. The source record identifies those declarations and their original calls. [Sources and scope](../sources/SOURCES.md#ch13-frobenius-kernel-sources)

## Motivation

In a transitive permutation action, suppose that each nonidentity element fixes at most one point. The identity and the permutations that fix no point form a conjugation-invariant set. Why would the product of two of these permutations belong to the same set? Being fixed-point-free gives no general product rule. In the natural action of $S_4$, for example, $(1234)$ and $(1243)$ both have no fixed points, while their product, read right to left, is $(132)$ and fixes $4$. The extra hypothesis on point stabilizers will enter the proof through induction of characters.

## First example

In the natural action of $S_3$, the stabilizer of $1$ is $\{1,(23)\}$. Each transposition fixes one point and both three-cycles fix none. The candidate set is $\{1,(123),(132)\}$, which closes because it consists of the powers of $(123)$. The sign representation has precisely this set as its kernel. The general proof constructs a representation that does the job of sign even when no single linear character can do so.

## The hypothesis and the coset action

Let $G$ be finite and $1<H<G$. Assume that $H\cap gHg^{-1}=\{1\}$ for every $g\notin H$. A subgroup with this intersection property is called **malnormal**. In this setting $G$ is a **Frobenius group** and $H$ is a **Frobenius complement**. Write $n=[G:H]$, $m=|H|$ and put
$$
K=\{1\}\cup\left(G\setminus\bigcup_{t\in G}tHt^{-1}\right).
$$
We use $K$ as a set until the representation kernel has been identified.

Let $X=G/H$ be the set of left cosets with the left multiplication action. The stabilizer of $tH$ is $tHt^{-1}$. If $tH\ne uH$, then $t^{-1}u\notin H$, so conjugation by $t^{-1}$ reduces the intersection of the two stabilizers to the hypothesis. The stabilizers therefore have disjoint sets of nonidentity elements. Since $m>1$, the $n$ stabilizers are distinct. This also shows directly that $N_G(H)=H$. Every element of $K\setminus\{1\}$ fixes no point, and each element outside $K$ fixes exactly one. Consequently
$$
|K|=|G|-n(m-1)=n.
$$
The set is invariant under conjugation and intersects $H$ in $\{1\}$. These observations use the action and the partition of $G$ alone.

## Character lemmas

All characters in this section are traces of finite-dimensional complex representations. A **generalized character** or **virtual character** is a finite integral linear combination of characters. Use the convention
$$
\langle f,b\rangle_L=\frac{1}{|L|}\sum_{x\in L} f(x)\overline{b(x)}
$$
for a finite group $L$. For a character $b$, the eigenvalues at $x$ are roots of unity, so $\overline{b(x)}=b(x^{-1})$. The same identity holds for generalized characters by integer linearity. This explains the inverse-element convention in the cited Lean formulas.

**Lemma 1 (the norm and the kernel).** A generalized character $\xi$ of $L$ with $\langle\xi,\xi\rangle_L=1$ and $\xi(1)>0$ is the character of an irreducible representation. For any genuine character $\chi$ afforded by $\rho$, one has
$$
\ker\rho=\{x\in L:\chi(x)=\chi(1)\}.
$$

**Proof.** Use finite complex complete reducibility and Schur orthogonality from [§13.4.11](13-greens-theorem-and-the-literature-layer.md#13411-why-virtual-characters-have-integral-coefficients) and [§13.4.15](13-greens-theorem-and-the-literature-layer.md#13415-central-idempotent-orthogonality-zidemorthogonal_holds-and-the-representation-level-bridge-to-pmgreencuspidal). Complete reducibility gives $\xi=\sum_i a_i\chi_i$ with $\chi_i$ distinct irreducible characters and $a_i\in\mathbb Z$. Schur orthogonality gives $\langle\xi,\eta\rangle_L=\sum_i a_i b_i$ if $\eta=\sum_i b_i\chi_i$. Thus pairings of generalized characters are integers. They are nonnegative for two genuine characters because their coefficients are multiplicities. For a self-pairing they are nonnegative even for signed coefficients, since the sum is $\sum_i a_i^2$. If it is one, exactly one coefficient is $1$ or $-1$. The degree of each irreducible is a strictly positive integer, so $\xi(1)>0$ picks $1$.

For the kernel claim, take $x$ of order $d$. The minimal polynomial of $\rho(x)$ divides $T^d-1$, which has simple roots over $\mathbb C$. Its eigenvalues have modulus one. If the sum of the eigenvalues equals $\chi(1)=\dim\rho$, the sum of their real parts is the dimension, and each real part is at most one. All eigenvalues are then one. Diagonalizability gives $\rho(x)=I$. The converse follows by taking the trace of $I$. $\square$

**Lemma 2 (extension from a Frobenius complement).** For a class function $f$ on $H$, let $d_f=f(1)$ and define a class function on $G$ by
$$
E(f)=d_f\,1_G+\operatorname{Ind}_H^G(f-d_f\,1_H),
$$
where $1_L$ is the constant trivial character on $L$. Then $E(f)$ takes the constant value $d_f$ on $K$ and satisfies $E(f)(tht^{-1})=f(h)$ for $h\in H\setminus\{1\}$. For any two class functions $f,b$ on $H$,
$$
\langle E(f),E(b)\rangle_G=\langle f,b\rangle_H.
$$
Every genuine character of $H$ has a genuine extension by this formula.

**Proof.** For clarity, the coset version of the ordinary induction formula used in [§13.4.7](13-greens-theorem-and-the-literature-layer.md#1347-parabolic-induction-and-the-virtual-character-subtraction) is
$$
(\operatorname{Ind}_H^G f)(x)=
\sum_{\substack{tH\in X\\ x\,tH=tH}} f(t^{-1}xt).
$$
For a genuine character it comes from the decomposition of the induced module into one copy of the inducing space for each left coset. Multiplication by $x$ permutes these copies and on a fixed copy acts as $t^{-1}xt$. Replacing $t$ by $th$ for $h\in H$ merely conjugates the argument inside $H$. The expression defines induction on all class functions and is linear. In particular, induction of the trivial character is the permutation character, and restriction of a character to $H$ is the character of the same representation with its action restricted to $H$.

Apply the formula to $f-d_f\,1_H$. It vanishes on all elements fixing no point and at $1$ because each of its $n$ summands there is zero. At $tht^{-1}$ with $h\ne1$, the only summand comes from $tH$, yielding $f(h)-d_f$. This proves the value assertions and in particular $E(f)|_H=f$.

Choose one representative $t$ per coset. We can now compute the pairing over the disjoint pieces $K$ and $t(H\setminus\{1\})t^{-1}$. Since $|K|=n$, the result is
$$
\begin{aligned}
\langle E(f),E(b)\rangle_G
&=\frac{n\,d_f\overline{d_b}+n\sum_{h\in H\setminus\{1\}}f(h)\overline{b(h)}}{nm}\\
&=\langle f,b\rangle_H.
\end{aligned}
$$
If $f$ is an irreducible character, $d_f$ is a positive integer. The displayed definition of $E(f)$ is then an integral combination of three genuine characters, namely $1_G$, $\operatorname{Ind}_H^G f$ and $\operatorname{Ind}_H^G 1_H$. So $E(f)$ is generalized. The isometry gives squared norm one, and the degree is still $d_f$. Lemma 1 proves that $E(f)$ is genuine and irreducible. For an arbitrary genuine $f$, decompose it into irreducibles with nonnegative integer multiplicities. The map $E$ is linear, so its value is the character of the direct sum of the extended irreducibles with exactly those multiplicities. $\square$

## The kernel theorem

**Theorem (Frobenius).** Under the hypothesis above, $K\trianglelefteq G$, $|K|=[G:H]$, and multiplication identifies $G$ with $K\rtimes H$ for the conjugation action of $H$ on $K$. Each $h\in H\setminus\{1\}$ fixes only $1$ under this action.

**Proof.** Let $r_H$ be the regular character of $H$. Left multiplication on the basis indexed by $H$ gives $r_H(1)=m$ and $r_H(h)=0$ for $h\ne1$. Lemma 2 gives an actual representation $\rho$ of $G$ affording $E(r_H)$. Concretely, each irreducible $f$ occurs in $r_H$ with multiplicity $\langle r_H,f\rangle_H=f(1)$, so $\rho$ is the direct sum of $f(1)$ copies of a representation affording $E(f)$, over all irreducibles of $H$. Its degree is $m$, its trace is $m$ on $K$, and its trace is zero outside $K$. The trace criterion of Lemma 1 gives $K=\ker\rho$.

For $k,\ell\in K$, $\rho(k\ell)=I$ and $\rho(k^{-1})=I$, proving closure and inverse closure. For $g\in G$ and $k\in K$, $\rho(gkg^{-1})=I$, proving normality. The preceding count yields the asserted order. A nonidentity element of $H$ belongs to the stabilizer of $H\in X$, so $K\cap H=\{1\}$.

If $kh=k'h'$ with both factors from the indicated subgroups, then $(k')^{-1}k=h'h^{-1}\in K\cap H$, so both factors are unique. There are $|K||H|=|G|$ such products, so every $g$ has a factorization. In these coordinates the law is
$$
(k,h)(\ell,j)=(k(h\ell h^{-1}),hj).
$$
This gives the asserted semidirect product. It also shows that $K$ acts regularly on $X$: each coset is $kH$ with a unique $k$.

Finally suppose $h\in H\setminus\{1\}$ commutes with $k\in K$. If $k\ne1$, then $k\notin H$, and $h=khk^{-1}$ lies in $H\cap kHk^{-1}$, contrary to the hypothesis. Thus the conjugation automorphism by $h$ fixes only $1$ in $K$. $\square$

## Worked calculations

In the tables, row labels identify entire classes or explicitly specified sets on which all displayed traces agree. The weight column gives the number of elements represented. The induction columns use the original point stabilizer, and the extension columns use Lemma 2.

### The three-point action of $S_3$

Write $r=(123)$ and $s=(23)$. The six elements are $1,r,r^2,s,rs,r^2s$, with $rs=(12)$ and $r^2s=(13)$. The group has one orbit $\{1,2,3\}$ and $H=\{1,s\}$ has orbits $\{1\}$ and $\{2,3\}$. The three transpositions fix distinct points, so their order-two stabilizers intersect pairwise in the identity. The set $K=\{1,r,r^2\}$ acts transitively. The rule $r^i r^j=r^{i+j}$ with the exponent read modulo three gives $K\cong C_3$. Conjugation by $s$ sends $r$ to $r^2$, interchanging the two nonidentity elements.

Put $\epsilon(s)=-1$, $\epsilon(1)=1$. A transposition is conjugate to $s$ and fixes one coset. A three-cycle contributes an empty sum. At the identity, both degrees are three. Thus

| Elements | Weight | $\pi=\operatorname{Ind}_H^G1_H$ | $\operatorname{Ind}_H^G\epsilon$ | $E(\epsilon)$ | $E(r_H)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $1$ | 1 | $3$ | $3$ | $1$ | $2$ |
| $r,r^2$ | 2 | $0$ | $0$ | $1$ | $2$ |
| $s,rs,r^2s$ | 3 | $1$ | $-1$ | $-1$ | $0$ |

Here $E(\epsilon)=1_G+\operatorname{Ind}\epsilon-\pi$ is sign and $r_H=1_H+\epsilon$. The zero-sum plane in the permutation representation has trace $\eta=\pi-1_G=(2,-1,0)$ in table order. Its norm is $(4+2)/6=1$. The factorization in this case is $r^i s^j$ with $0\le i<3$ and $0\le j<2$. The induction decompositions are $\pi=1_G+\eta$ and $\operatorname{Ind}\epsilon=E(\epsilon)+\eta$.

### The affine action of $\operatorname{AGL}_1(\mathbb F_5)$

The original elements are the twenty maps $(a,b):x\mapsto ax+b$, for $a\in\{1,2,3,4\}$ and $b\in\{0,1,2,3,4\}$. Operations are modulo five and
$$
(a,b)(c,d)=(ac,ad+b),\qquad (a,b)^{-1}=(a^{-1},-a^{-1}b).
$$
The stabilizer of $0$ is $H=\{(a,0)\}$, cyclic of order four with generator $(2,0)$. The action is transitive and $H$ has orbits $\{0\}$ and $\{1,2,3,4\}$ with cycle $(1\,2\,4\,3)$ on the latter. An element with $a\ne1$ fixes exactly $b/(1-a)$. A nonidentity translation has no fixed point. Writing $t_c=(1,c)$ gives
$$
t_c(a,0)t_c^{-1}=(a,(1-a)c).
$$
For fixed $a\ne1$, varying $c$ enumerates the five maps with that multiplier, each in the stabilizer of its unique fixed point. Distinct point stabilizers intersect trivially. Hence $K=\{(1,b):b\in\mathbb F_5\}$ is the additive cyclic group of order five by the multiplication formula. It acts regularly, and conjugation by $(a,0)$ sends $(1,b)$ to $(1,ab)$, which fixes only $b=0$ for $a\ne1$. The unique factorization is $(a,b)=(1,b)(a,0)$.

Take $\theta_j((2,0))=i^j$ for $j=0,1,2,3$, where $i^2=-1$. For the last three rows the unique fixed point gives $(a,0)$ as the conjugate in $H$. The exponent $\nu$ of $2$ satisfies $2^\nu=2,4,3$ for $\nu=1,2,3$ respectively.

| Elements | Weight | $\pi=\operatorname{Ind}_H^G1_H$ | $\operatorname{Ind}_H^G\theta_j$ | $E(\theta_j)$ | $E(r_H)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $(1,0)$ | 1 | $5$ | $5$ | $1$ | $4$ |
| $(1,b)$, $b\ne0$ | 4 | $0$ | $0$ | $1$ | $4$ |
| $(2,b)$, all $b$ | 5 | $1$ | $i^j$ | $i^j$ | $0$ |
| $(4,b)$, all $b$ | 5 | $1$ | $(-1)^j$ | $(-1)^j$ | $0$ |
| $(3,b)$, all $b$ | 5 | $1$ | $i^{3j}$ | $i^{3j}$ | $0$ |

Each $E(\theta_j)$ reads only the multiplier. Summing over $j$ gives $E(r_H)$ by the geometric sum $\sum_{j=0}^3 i^{\nu j}=0$ for $\nu=1,2,3$. The zero-sum subspace of the affine permutation module has character $\eta=\pi-1_G=(4,-1,0,0,0)$ with squared norm $(16+4)/20=1$. Therefore each induced character is $E(\theta_j)+\eta$. For $j=1$ the extended character alone already detects the translation kernel, since $i^\nu=1$ only for the identity multiplier.

### The four-point action of $A_4$

The twelve elements are the identity, $u=(12)(34)$, $v=(13)(24)$, $w=(14)(23)$, and the two inverse three-cycles on each three-element subset. Fix the point $4$ and put $c=(123)$, so $H=\{1,c,c^2\}$. The $G$-orbit is all four points, and the $H$-orbits are $\{4\}$ and $\{1,2,3\}$. A three-cycle fixes the omitted point and a double transposition fixes none. Thus $K=\{1,u,v,w\}$. The three involutions are distinct and $uv=w$ by composition. Inverting this equality gives $vu=w$, so $u,v$ generate the Klein four group. Its orbit of $4$ is all four points. Conjugation by $c$ sends $u$ to $w$, $w$ to $v$, and $v$ to $u$, so both powers $c,c^2$ fix only $1$ in $K$. Each element factors uniquely as $kc^\nu$: choose $k$ taking $4$ to the image of $4$ and use the stabilizer to read the exponent.

Let $\omega$ be a primitive cube root of unity and $\lambda_j(c)=\omega^j$ for $j=0,1,2$. For each point $p$, choose an even permutation $t_p$ taking $4$ to $p$. The two oriented three-cycles fixing $p$ are $t_pc t_p^{-1}$ and $t_pc^2t_p^{-1}$. The orientation does not depend on the choice because $H$ is abelian. Each of these two families contains four elements.

| Elements | Weight | $\pi=\operatorname{Ind}_H^G1_H$ | $\operatorname{Ind}_H^G\lambda_j$ | $E(\lambda_j)$ | $E(r_H)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $1$ | 1 | $4$ | $4$ | $1$ | $3$ |
| $u,v,w$ | 3 | $0$ | $0$ | $1$ | $3$ |
| $t_pc t_p^{-1}$ | 4 | $1$ | $\omega^j$ | $\omega^j$ | $0$ |
| $t_pc^2t_p^{-1}$ | 4 | $1$ | $\omega^{2j}$ | $\omega^{2j}$ | $0$ |

The sum over the three $E(\lambda_j)$ gives $E(r_H)$ using $1+\omega+\omega^2=0$. Here $\eta=\pi-1_G=(3,-1,0,0)$ has squared norm $(9+3)/12=1$, and $\operatorname{Ind}_H^G\lambda_j=E(\lambda_j)+\eta$. The kernel has order four and exponent two, so it is noncyclic.

## Remarks and attribution

Frobenius proved the existence and normality of the subgroup in 1901. The degree-zero induction argument above follows the classical character proof as presented by Isaacs, Theorem 7.2. The computation with the regular character packages the separating representations into a single representation of $G$. Thompson's 1959 theorem on finite groups with a fixed-point-free automorphism of prime order gives the deeper conclusion that a Frobenius kernel is nilpotent. Indeed $H$ contains an element of prime order, and its conjugation action on the nontrivial kernel is fixed-point-free off the identity. Nilpotence is a separate theorem. [Historical sources](../sources/SOURCES.md#ch13-frobenius-kernel-sources)

Here “Frobenius” refers to a theorem about finite groups and their coset actions. In the arithmetic sections of the book it names an automorphism or conjugacy class attached to a finite field or an unramified prime. The earlier [Frobenius–Schur section](13-frobenius-schur-indicator.md) treats the type of a complex irreducible. The present proof uses the same ordinary induction and character pairings as the finite-character sections of the P16/P18 mother chapter. Its application is wholly within finite-group theory. [Pinned declarations and actual consumers](../sources/SOURCES.md#ch13-frobenius-kernel-sources)
