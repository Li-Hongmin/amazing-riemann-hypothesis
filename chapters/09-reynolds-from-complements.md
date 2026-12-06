# Reynolds operators from stable complements

[Back to Chapter 9 · Hermitian lattices](09-heights-slopes-and-near-orthogonality.md#reynolds-operators-and-invariant-polynomials)

> **Status.** The theorem and worked examples are given by hand as textbook exposition [Expository]. The indicated archive bodies and direct calls were read [Lean, read]. [Sources](../sources/SOURCES.md#ch09-reynolds-complements-sources)

## Motivation

In a Hermitian lattice problem one may study symmetries on a finite-dimensional complex space and use polynomials in matrix entries to describe invariants. The whole polynomial ring can be infinite-dimensional even when the matrices have a fixed size. If every stable subspace has a stable complement, can we extract the invariant part of a polynomial in a way that respects invariant multiplication and stable constraints?

A linear map that assigns equal outputs to $v$ and $s(v)$ must kill the difference $s(v)-v$. If fixed vectors represent the quotient by all these differences uniquely, the quotient determines the projection. Chapter 13 constructs projections by a finite-group average for the separate problem of counting homogeneous invariants. Here the input is stable complements for an arbitrary set of operators. [Chapter 13 · Molien’s formula](13-molien-invariants.md)

## Worked examples

### An infinite direct sum with noninvertible operators

Take $V=\bigoplus_{n\ge 1}(\mathbb C e_n\oplus\mathbb C f_n)$, the space of finite sums of the indicated basis vectors. Let $S=\{s_n:n\ge 1\}$, where $s_n$ sends $f_n$ to zero and fixes all other basis vectors. For $v=\sum_n(a_n e_n+b_n f_n)$ we have $s_n(v)-v=-b_n f_n$.

1. A vector is fixed by every $s_n$ exactly when every $b_n=0$. Thus $\operatorname{Fix}=E=\bigoplus_n\mathbb C e_n$.
2. Every difference is in $F=\bigoplus_n\mathbb C f_n$, and $-f_n=s_n(f_n)-f_n$ puts every $f_n$ in the difference span. Hence $W=F$.
3. The unique decomposition is $v=\sum_n a_n e_n+\sum_n b_n f_n$. The projection is $P(v)=\sum_n a_n e_n$. For instance $P(2e_1-3f_1+5e_4+7f_8)=2e_1+5e_4$, with residual $-3f_1+7f_8$ in $W$.
4. To check the full complement hypothesis, let $U$ be stable under all $s_n$. Then $v-s_n(v)=b_n f_n$ belongs to $U$ for $v\in U$. If some $v\in U$ has $b_n\ne0$, the line $\mathbb C f_n$ belongs to $U$. Subtracting the finitely many such terms from each $v$ gives $U=(U\cap E)\oplus\bigoplus_{n\in I}\mathbb C f_n$, where $I=\{n:f_n\in U\}$. Extend a basis of $U\cap E$ to a basis of $E$, take the span of the added vectors and adjoin the $f_n$ lines for $n\notin I$. This complement is stable under every $s_n$.

### The trivial line and the standard block of $S_3$

Let $S$ be the set of permutation matrices acting on $\mathbb C^3$. Write $A(x,y,z)=(y,x,z)$ and $B(x,y,z)=(x,z,y)$ for the adjacent transpositions. The matrices preserve the standard Hermitian form. For stable $U$, $g^{-1}u$ belongs to $U$ whenever $u\in U$. Thus $\langle gv,u\rangle=\langle v,g^{-1}u\rangle=0$ for $v\in U^\perp$. Finite-dimensional orthogonal decomposition gives a stable complement to every $U$.

1. The equations $Av=v$ and $Bv=v$ give $x=y=z$. This condition also implies invariance under every permutation, so the fixed space is $\mathbb C d$ with $d=(1,1,1)$.
2. All permutation differences have coordinate sum zero. With $u=(1,-1,0)$ and $w=(0,1,-1)$, we have $(A-I)e_2=u$ and $(B-I)e_3=w$. The vectors $u,w$ are independent and span the plane of zero coordinate sum. Hence $W=\mathbb C u\oplus\mathbb C w$.
3. In the ordered basis $(u,w)$ the matrices of $A$ and $B$ are $\begin{pmatrix}-1&1\\0&1\end{pmatrix}$ and $\begin{pmatrix}1&0\\1&-1\end{pmatrix}$, since $Au=-u$, $Aw=u+w$, $Bu=u+w$, and $Bw=-w$. The eigenlines of $A$ are $\mathbb C u$ and $\mathbb C(u+2w)$, and those of $B$ are $\mathbb C w$ and $\mathbb C(2u+w)$. They share no line. Thus this plane is the irreducible standard block.
4. In $(x,y,z)=t d+p u+q w$, coordinate sum gives $t=(x+y+z)/3$. The first and last coordinates give $p=x-t$ and $q=t-z$, and the middle coordinate then equals $y$. Thus $P(x,y,z)=t d$. For example $(4,-2,1)=d+3u$ and $P(4,-2,1)=d$.

## Definitions

Let $V$ be a complex vector space and $S\subseteq\operatorname{End}_{\mathbb C}(V)$ any set. A linear subspace $U$ is **$S$-stable** if $s(U)\subseteq U$ for each $s\in S$. The action of $S$ is **completely reducible** if each $S$-stable $U$ has an $S$-stable $U'$ with $V=U\oplus U'$. These are algebraic direct sums. The set $S$ can be empty, infinite, or contain noninvertible operators.

Set $\operatorname{Fix}=\{v\in V:s(v)=v\text{ for all }s\in S\}$ and $W=\operatorname{span}_{\mathbb C}\{s(v)-v:s\in S,\ v\in V\}$. The fixed space is an intersection of kernels of maps $s-I$. The span defining $W$ uses finite linear combinations. The **commutant of $S$** consists of linear $T:V\to V$ with $Ts=sT$ for all $s\in S$.

## Two elementary lemmas

**Lemma 1 (projection along a complement).** Suppose $V=A\oplus B$ and let $\pi(a+b)=a$ for $a\in A$, $b\in B$. Then $\pi$ is linear, fixes $A$, has kernel $B$, and satisfies $v-\pi(v)\in B$. If $T$ preserves $A$ and $B$, then $\pi T=T\pi$.

*Proof.* Addition and scalar multiplication preserve both coordinates, so uniqueness of coordinates gives linearity. The first coordinate of $a$ is $a$ and that of $b$ is zero. Conversely, a zero first coordinate puts the vector in $B$. Since $\pi(v)\in A$, we have $\pi(v-\pi(v))=\pi(v)-\pi(\pi(v))=0$, so the residual lies in $B$. Finally $T(a+b)=Ta+Tb$ with $Ta\in A$ and $Tb\in B$, giving $\pi T(a+b)=Ta=T\pi(a+b)$. [Archive projection lemmas](../sources/SOURCES.md#ch09-reynolds-complements-sources)

**Lemma 2 (stability of the differences).** The subspace $W$ is $S$-stable. Each operator in the commutant preserves both $W$ and $\operatorname{Fix}$.

*Proof.* For $s,t\in S$ and $v\in V$, put $x=t(v)-v$. Then $s(x)=x+(s(x)-x)$. Both terms are generators of $W$, the second using input $x$. Expanded by linearity this is the archive’s identity $s(t(v)-v)=(s(t(v))-t(v))+(t(v)-v)-(s(v)-v)$. The argument works whether or not $st$ belongs to $S$. For a finite linear combination of generators, apply $s$ to each term and use closure of $W$ under linear combinations. Hence $s(W)\subseteq W$.

If $T$ commutes with every $s$, then $T(s(v)-v)=s(Tv)-Tv$, another generator. By the same linearity argument $T(W)\subseteq W$. If $x\in\operatorname{Fix}$, then $s(Tx)=T(sx)=Tx$ for every $s$, so $T(x)\in\operatorname{Fix}$. Members of $S$ themselves can fail to commute with one another.

## The Reynolds theorem

**Theorem.** If every $S$-stable subspace has an $S$-stable complement, then $V=\operatorname{Fix}\oplus W$. There is a unique complex-linear projection $P=\operatorname{Rey}:V\to V$ with these properties.

- $P(v)\in\operatorname{Fix}$ for all $v$, and $P(v)=v$ on $\operatorname{Fix}$.
- $P\circ s=P$ for every $s\in S$.
- $v-P(v)\in W$ for all $v$.
- $P\circ T=T\circ P$ for every $T$ in the commutant of $S$.
- $P(U)\subseteq U$ for every $S$-stable subspace $U$.

Its image is $\operatorname{Fix}$ and its kernel is $W$.

### Proof

**First project onto the intersection.** Let $Z=\operatorname{Fix}\cap W$. Every $s$ fixes each vector of $Z$, so $Z$ is stable. Take a stable complement $Z'$ and let $Q$ be the projection onto $Z$ along $Z'$. Both summands are stable, so Lemma 1 gives $Qs=sQ$. Since $Q(v)\in Z$, it is fixed by $s$, giving $Q(s(v)-v)=s(Q(v))-Q(v)=0$. By linearity $Q(W)=0$. For $z\in Z$ we have $Q(z)=z$, while $z\in W$ gives $Q(z)=0$. Hence $Z=0$.

**Identify the stable complement of $W$.** By Lemma 2 and the hypothesis, take a stable complement $C$ to $W$. For $c\in C$, the difference $s(c)-c$ lies in $C$ by stability and in $W$ by definition. Their intersection is zero, so $c$ is fixed. Conversely, decompose any fixed $v$ as $v=c+w$ in $C\oplus W$. Since $c$ is fixed, so is $w=v-c$. This gives $w\in Z=0$, hence $v\in C$. This identifies every such $C$ with $\operatorname{Fix}$ and yields $V=\operatorname{Fix}\oplus W$.

**Project onto $\operatorname{Fix}$ along $W$.** Let $P$ be this second projection. Lemma 1 gives fixed output, the identity on fixed vectors, and the residual condition, as well as $P^2=P$, its image and its kernel. Each $s(v)-v$ lies in the kernel, so $P(s(v))=P(v)$. By Lemma 2 each $T$ in the commutant preserves both summands, so Lemma 1 gives $PT=TP$.

**Preserve every stable subspace.** For a stable $U$ choose a stable complement $U'$ and let $Q_U$ project onto $U$ along $U'$. By Lemma 1 it commutes with each $s$, so $P Q_U=Q_U P$. For $v\in U$ we get $P(v)=P(Q_U(v))=Q_U(P(v))\in U$. This auxiliary projection can depend on the choice of $U'$.

**Uniqueness.** Any map $R$ with fixed output and $v-R(v)\in W$ supplies a decomposition of $v$ in the same two summands. Uniqueness of the fixed component gives $R(v)=P(v)$. For linear maps the identity $Rs=R$ also forces $R(W)=0$. Together with the identity on $\operatorname{Fix}$ this already determines $P$. Equivalently $\operatorname{Fix}\to V/W$, $f\mapsto f+W$, is a linear isomorphism, and $P(v)$ is the unique fixed representative of $v+W$.

## Notes

### Removing complete reducibility

On $\mathbb C^2$ take $S=\{s\}$ with $s=I+N$, where $N(e_1)=0$ and $N(e_2)=e_1$. Here $N\ne0$ and $N^2=0$. Since $s(xe_1+ye_2)=(x+y)e_1+ye_2$, we have $\operatorname{Fix}=\ker N=\mathbb C e_1$ and $W=\operatorname{im}N=\mathbb C e_1$. A complement to the fixed line would be spanned by $a e_1+e_2$ for some $a$. Stability would put the difference $e_1$ in that complementary line, which is impossible. The identity on the fixed line would give $P(e_1)=e_1$, whereas $Ps=P$ would give $P(e_1)=P((s-I)e_2)=0$. Here $s$ is invertible with inverse $I-N$.

### Invariant polynomials and the ClassFin uses

Kraft and Procesi describe the canonical projection and its multiplication law for a completely reducible action on a coordinate ring. The following archive applications use these same properties of the projection. [Kraft–Procesi, §1.6, p. 13](https://dmi.unibas.ch/fileadmin/user_upload/dmi/Personen/Kraft_Hanspeter/Classical_Invariant_Theory.pdf#page=16)

The archive defines $\operatorname{ltr}(g)f$ by substituting $(gY)_{ij}$ for the variable $Y_{ij}$ in a polynomial $f$. Invariance means $f(gY)=f(Y)$ for every complex matrix $Y$ and every $g\in\Gamma$. Polynomial evaluation over $\mathbb C$ detects equality, so the invariants are the common fixed vectors of these substitutions. If $a$ is invariant, multiplication by $a$ commutes with each substitution since $\operatorname{ltr}(g)(af)=a\,\operatorname{ltr}(g)f$. The commutant clause gives $P(af)=aP(f)$. The polynomial Reynolds record also includes preservation of all stable linear subspaces. The proof uses the stable-complement statement for the polynomial action as an input. [Declaration map](../sources/SOURCES.md#ch09-reynolds-complements-sources)

A second proof uses the theorem on two spaces. It projects the coefficient rows for degree $n$ under right multiplication by the $n$th Kronecker power, and it projects the full polynomial ring under left substitution. Each coefficient-to-polynomial map intertwines the paired operators, so it sends a coefficient difference to a polynomial difference, which the polynomial projection kills. Applying the polynomial projection to an invariant homogeneous polynomial expressed as a sum over coefficient rows lets the proof replace each row by its fixed component. This uses the residual clause for coefficient rows and the equal-output and fixed-vector clauses for polynomials. [Declaration map](../sources/SOURCES.md#ch09-reynolds-complements-sources)

These two routes enter the construction of a closed tensor orbit with prescribed stabilizer used in the class-finiteness proof. That proof has a separate arithmetic hypothesis for a commutative $\mathbb Q$-algebra $R$ and subring $R_0$. An adelic pair in the archive requires that a rational scalar whose image lies in $R_0$ be an integer. It also requires that, for each positive integer $M$, every $r\in R$ be the image of a rational scalar plus $Ma$ for some $a\in R_0$. With its group and splitting hypotheses the class-finiteness proof obtains a finite family of representatives for rational-left and integral-right matrix factorization over $R$. The linear projection theorem applies before these arithmetic hypotheses enter. [Declaration map](../sources/SOURCES.md#ch09-reynolds-complements-sources)

For the next use of invariant-linearity in ClassFin, see [Closed images of generating invariants](13-closed-images-of-generating-invariants.md). There the Reynolds operator replaces ambient coefficients by invariant ones to show that every tuple satisfying the generator relations has a matrix lift.
