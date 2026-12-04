# Birkhoff’s pointwise ergodic theorem in $L^1$

**[Expository]**

## Motivation

Take a transformation $T$ of a probability space and a real observable $f$. Starting at $x$, record $f(x),f(Tx),f(T^2x),\ldots$. What can the average of that record tell us about the space mean of $f$? If the orbit is confined to one invariant part of the space, its average can retain information about that part. The invariant $\sigma$-algebra describes exactly how much information survives in the limit.

The [unitary Cesàro companion](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md) concerns norm convergence for each input vector. Here we want convergence of the real numbers along almost every orbit of one given observable. A norm bound at one time controls the set where the error is large at that time. The pointwise proof needs a single bound for the set where the error is large at **any** time.

The [finite Markov chain companion](07-finite-markov-chains.md#notes-on-the-three-averaging-operations) distinguishes a trajectory average from its expected value. In the example with two absorbing states the empirical limit picks one destination, while the matrix mean records the probabilities of both.

## Examples by hand

**A cycle with three points.** Give $X=\{0,1,2\}$ mass $1/3$ at each point and use all subsets as measurable sets. Let $T(i)=i+1\bmod 3$ and take $(f(0),f(1),f(2))=(4,-2,1)$. The permutation preserves the uniform measure. A full turn has sum $3$ from every starting point, so for $N=3q+r\ge1$ the three averages are obtained by dividing the following row by $N$.

| $r$ | Starting at $0$ | Starting at $1$ | Starting at $2$ |
| --- | ---: | ---: | ---: |
| $0$ | $3q$ | $3q$ | $3q$ |
| $1$ | $3q+4$ | $3q-2$ | $3q+1$ |
| $2$ | $3q+2$ | $3q-1$ | $3q+5$ |

Every row gives the limit $1$ at each point as $N\to\infty$, hence also in $L^1$. An invariant set that contains any one point contains all three. There are no nonempty null sets, so the invariant $\sigma$-algebra is $\{\varnothing,X\}$. Its conditional mean is the constant $(4-2+1)/3=1$.

**Two components with a noninvertible transformation.** On $X=\{0,1\}\times[0,1)$ use Lebesgue measure on each copy of the interval, with respective weights $1/3$ and $2/3$. Let $D(x)=2x\bmod 1$ and $T(i,x)=(i,D(x))$. For a Lebesgue measurable $B\subseteq[0,1)$, the two disjoint pieces of $D^{-1}B$ are $B/2$ and $(B+1)/2$, of measure $|B|/2$ each. Thus $T$ preserves the probability measure, and each point has two preimages in its component. Both components are invariant and have positive mass.

Set $c_0=2$, $c_1=-1$ and $f(i,x)=c_i+x-D(x)$. The $k$th summand is $c_i+D^k(x)-D^{k+1}(x)$, where $D^k(x)=2^kx-\lfloor 2^kx\rfloor$. Hence for every starting point and $N\ge1$,
$$
A_N f(i,x)=c_i+\frac{x-D^N(x)}{N}.
$$
The numerator of the remainder has absolute value at most $1$, so both pointwise and $L^1$ limits are $c(i,x)=c_i$. The function $c$ is constant on each invariant component. On an invariant event $A$, let $B_i$ be its section in component $i$. We have $1_{B_i}\circ D=1_{B_i}$ almost everywhere, so preservation gives
$$
\int_{B_i} D(x)\,dx
=\int_0^1 \bigl(1_{B_i}(x)x\bigr)\circ D\,dx
=\int_{B_i}x\,dx.
$$
Consequently $\int_A f\,d\mu=\int_A c\,d\mu$ for every such $A$. This computes the conditional mean by its defining tests. On the whole space $\int_X f\,d\mu=(1/3)2+(2/3)(-1)=0$, while the limit takes the two distinct values $2$ and $-1$.

## Definitions

Let $(X,\Sigma,\mu)$ be a probability space. A **probability-preserving transformation** is a measurable map $T:X\to X$ satisfying $\mu(T^{-1}A)=\mu(A)$ for every $A\in\Sigma$. Here $T^{-1}A$ means the preimage, and $T$ may be noninvertible. Write $U h=h\circ T$. Preservation first gives $\int_X h\circ T\,d\mu=\int_X h\,d\mu$ for indicators, then for nonnegative measurable $h$ by simple approximation, and finally for integrable real $h$ by taking positive and negative parts. The same identity applied to $|h|^p$ makes $U$ a linear isometry of $L^p$ for $p=1,2$. For a finite real measurable representative define
$$
S_0 h=0,\qquad S_n h(x)=\sum_{j=0}^{n-1}h(T^jx),\qquad A_n h=S_n h/n\quad(n\ge1).
$$
In particular $\|A_n h\|_1\le\|h\|_1$. Throughout, an almost-everywhere finite representative can be made finite everywhere by assigning zero on its measurable exceptional set.

The **invariant $\sigma$-algebra** is
$$
\mathcal I=\{A\in\Sigma:\ \mu(T^{-1}A\mathbin{\triangle}A)=0\}.
$$
It is a $\sigma$-algebra because preimages commute with complements and countable unions, and the symmetric difference for a union is contained in the union of the individual symmetric differences. It contains every $\Sigma$-measurable null set, since its preimage is null as well. The system is **ergodic** if each $A\in\mathcal I$ has measure $0$ or $1$. For $f\in L^1$, the conditional mean $\mathbb E(f\mid\mathcal I)$ is the unique almost-everywhere class admitting an integrable $\mathcal I$-measurable representative whose integrals on all $A\in\mathcal I$ equal those of $f$. Here the restricted measure on $\mathcal I$ is finite, so the existence and uniqueness theorem of Chapter 2 applies. [Chapter 2, conditional expectation in $L^1$](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

### Representatives and completion

If two representatives agree off a measurable null set $N$, their values along every forward iterate agree off the single null set $\bigcup_{j\ge0}T^{-j}N$. Thus all sums, suprema of averages and pointwise limits used below are independent of the representative almost everywhere. If we complete $\Sigma$, every completed event $A$ differs from a $\Sigma$-event $B$ by a subset of a $\Sigma$-measurable null set $N$. Its preimage differs from $T^{-1}B$ by a subset of $T^{-1}N$. This proves that the same map is measurable and preserves the completed measure. It also shows that $A$ is invariant modulo null sets in the completion exactly when $B\in\mathcal I$. Since $N\in\mathcal I$, the completed invariant algebra is the completion of $\mathcal I$ under the restricted measure. A measurable representative on the original space stays valid upon completion because the integral tests on the additional invariant events agree with the tests on their original versions.

An event $A\in\mathcal I$ also has an **exactly** invariant version. Every $T^{-j}A$ agrees with $A$ modulo null sets, by induction using preservation. The event $\bigcup_{m\ge0}\bigcap_{j\ge m}T^{-j}A$ agrees with $A$ off the union of the discrepancies. Taking its preimage shifts all the tail indices by one and leaves it unchanged. Hence requiring exact invariance of test events gives the same tests up to null sets.

## Lemmas

**Lemma 1 (finite maximal ergodic inequality).** Let $h\in L^1$ be real and $N\ge1$. For $E_N=\{x:\max_{1\le n\le N}S_nh(x)>0\}$,
$$
\int_{E_N}h\,d\mu\ge0.
$$
In particular, for any real $\lambda$ and $E_N(\lambda)=\{x:\max_{1\le n\le N}A_nh(x)>\lambda\}$,
$$
\lambda\mu(E_N(\lambda))\le\int_{E_N(\lambda)}h\,d\mu.
$$

**Proof.** Put $M_N=\max_{0\le n\le N} S_n h$ and $M_0=0$. These functions are nonnegative and integrable because $M_N\le S_N|h|$. For $1\le n\le N$, $S_nh=h+(S_{n-1}h)\circ T$. Therefore $M_N=\max(0,h+M_{N-1}\circ T)$. On $E_N=\{M_N>0\}$ this gives $M_N\le h+M_N\circ T$ since $M_{N-1}\le M_N$. On the complement, $M_N=0\le M_N\circ T$. Combining the two inequalities gives $M_N-M_N\circ T\le h1_{E_N}$. The left-hand side integrates to zero by preservation. For the threshold inequality, apply the first assertion to $h-\lambda$, using $S_n(h-\lambda)=n(A_nh-\lambda)$.

Apply the threshold inequality to $|h|$ with $\lambda>0$. Since $|A_n h|\le A_n|h|$, and the events for $\max_{1\le n\le N}A_n|h|>\lambda$ increase to the corresponding supremum event, continuity of measure from below gives
$$
\mu\{x:\sup_{n\ge1}|A_n h(x)|>\lambda\}
\le\mu\{x:\sup_{n\ge1}A_n|h|(x)>\lambda\}
\le\frac{\|h\|_1}{\lambda}.
$$
The same bound holds with each supremum replaced by the finite maximum. This is the uniform control on exceptional sets that will permit approximation in $L^1$. [Tao, Lecture 9, Theorem 1 and Corollary 1](https://terrytao.wordpress.com/2008/02/04/254a-lecture-9-ergodicity/)

**Lemma 2 (a dense class with pointwise convergence).** The class of functions $p+b-b\circ T$, with $p,b\in L^\infty$ real and $p\circ T=p$ almost everywhere, is dense in the real $L^1$ space. For each member its averages converge almost everywhere to $p$.

**Proof.** On the complement of $\bigcup_{j\ge0}T^{-j}\{p\circ T\ne p\}$ all iterates of $p$ equal $p(x)$. Choose a bounded representative of $b$ by clipping it at an essential bound. Then
$$
A_n(p+b-b\circ T)(x)=p(x)+\frac{b(x)-b(T^n x)}{n}
$$
on that conull set, so the displayed averages converge there.

For density let $a$ be bounded and measurable. On the real Hilbert space $L^2$ the same $U$ is a contraction. By the [Hilbert contraction version of the mean ergodic theorem](UNITARY_CESARO_AVERAGES_AND_FIXED_VECTOR_PROJECTION_TEXTBOOK_EN.md#notes-on-hypotheses-and-rates), $A_n a$ converges in $L^2$ to the orthogonal projection $p$ of $a$ onto $\ker(I-U)$. If $|a|\le M$ almost everywhere, then $|A_n a|\le M$ almost everywhere for every $n$. It follows that $\|(|p|-M)_+\|_2\le\|p-A_n a\|_2\to0$, so $p$ is bounded. For each $n$ put
$$
b_n=\frac1n\sum_{j=1}^{n-1}\sum_{k=0}^{j-1} U^k a.
$$
The empty sum for $n=1$ is zero. Each $b_n$ is bounded, and $(I-U)b_n=n^{-1}\sum_{j=1}^{n-1}(a-U^j a)=a-A_n a$. Thus $p+(I-U)b_n$ approaches $a$ in $L^2$ and in $L^1$, since $\|v\|_1\le\|v\|_2$ on a probability space. For general $f\in L^1$, its bounded truncations converge to $f$ in $L^1$ by dominated convergence. Approximating a truncation first proves the density claim.

## Proof of the pointwise ergodic theorem

**Theorem (Birkhoff, discrete probability-space form).** For every probability-preserving $T$ and real $f\in L^1(X,\Sigma,\mu)$, the averages $A_n f$ converge almost everywhere and in $L^1$ to $\mathbb E(f\mid\mathcal I)$. The limit admits an everywhere finite, exactly $T$-invariant representative. In an ergodic system the limit equals the constant $\int_X f\,d\mu$ almost everywhere. [Birkhoff, 1931, pp. 656, 659–660, historical flow theorem](https://pmc.ncbi.nlm.nih.gov/articles/PMC1076138/?page=5) · [Tao, Lecture 9, Theorem 2, discrete formulation](https://terrytao.wordpress.com/2008/02/04/254a-lecture-9-ergodicity/)

**Almost-everywhere convergence.** Fix a finite representative of $f$, and choose $d_j$ from Lemma 2 with $\|f-d_j\|_1\to0$. On one conull set all sequences $A_n d_j(x)$ converge, because there are countably many $j$. Define the measurable tail oscillation by
$$
\omega_f(x)=\inf_{m\ge1}\sup_{n,k\ge m}|A_n f(x)-A_k f(x)|.
$$
At each point of that conull set, for every $j$ the triangle inequality and convergence for $d_j$ give $\omega_f(x)\le2\sup_{n\ge1}|A_n(f-d_j)(x)|$. Thus for every $\epsilon>0$, Lemma 1 gives
$$
\mu\{\omega_f>2\epsilon\}\le\frac{\|f-d_j\|_1}{\epsilon}
$$
for each $j$. Taking $j\to\infty$ leaves zero on the right. Use $\epsilon=1/r$ for positive integers $r$ to conclude that $\omega_f=0$ almost everywhere. At each such point the real sequence is Cauchy, hence has a finite limit. This argument controls the tails of the entire sequence.

**Invariance of the limit.** The set $C=\{\omega_f=0\}$ is measurable and conull. For every $x$,
$$
A_n f(Tx)=\frac{n+1}{n}A_{n+1}f(x)-\frac{f(x)}n .
$$
If the sequence at $x$ has a finite limit, the sequence at $Tx$ has the same limit. Conversely, solving for $A_{n+1}f(x)$ gives the same conclusion from convergence at $Tx$. Thus $T^{-1}C=C$ exactly. Define $g$ as the limit on $C$ and zero outside $C$. This is a finite measurable function with $g\circ T=g$ everywhere. Every real sublevel set of $g$ is then exactly invariant, so $g$ is $\mathcal I$-measurable.

**Convergence in $L^1$.** Fatou’s lemma and contraction give $\|g\|_1\le\liminf_n\|A_n f\|_1\le\|f\|_1$. For the bounded truncation $a_m=\max(-m,\min(f,m))$, the just-proved pointwise result supplies a limit $g_m$ with $|g_m|\le m$ almost everywhere. The bound $2m$ on $|A_n a_m-g_m|$ gives $L^1$ convergence by dominated convergence. For fixed $m$, Fatou’s lemma applied to $|A_n(f-a_m)|$ gives $\|g-g_m\|_1\le\|f-a_m\|_1$. Therefore
$$
\|A_n f-g\|_1
\le 2\|f-a_m\|_1+\|A_n a_m-g_m\|_1 .
$$
First take the upper limit in $n$ for that fixed $m$, and then let $m\to\infty$. The resulting bound is zero.

**Identification on the invariant algebra.** If $A\in\mathcal I$, then $1_A\circ T^j=1_A$ almost everywhere for each $j$, by preservation and iteration. Consequently
$$
\int_A f\circ T^j\,d\mu
=\int_X (1_A f)\circ T^j\,d\mu
=\int_A f\,d\mu .
$$
Average these identities and pass to the $L^1$ limit to obtain $\int_A g\,d\mu=\int_A f\,d\mu$. By the defining characterization from Chapter 2, $g=\mathbb E(f\mid\mathcal I)$ almost everywhere. If $T$ is ergodic and $\alpha=\int_X f\,d\mu$, then either $\mu(A)=0$ and $\int_A f\,d\mu=0$, or $\mu(A)=1$ and $\int_A f\,d\mu=\alpha$, for every $A\in\mathcal I$. Hence the constant $\alpha$ satisfies the same tests and is the limit by uniqueness. [Chapter 2, conditional expectation in $L^1$](02-functional-equations-and-primitive-characters.md#l1-conditional-expectation)

## Notes

**What fails without preservation.** On $X=\{0,1,2,\ldots\}$ with all subsets measurable, give $k$ mass $2^{-k-1}$ and let $T(k)=k+1$. The preimage of $\{0\}$ is empty even though $\mu\{0\}=1/2$. Set $N_j=2^{2^j}$ for $j\ge0$. Define $f=0$ on $[0,N_0)$ and on each block of integers $[N_{j-1},N_j)$ with $j\ge1$ even, and set $f=1$ on the odd blocks. This is a bounded observable. At the starting point $0$, when $j$ is odd, $A_{N_j}f(0)\ge1-N_{j-1}/N_j$. When $j$ is even, $A_{N_j}f(0)\le N_{j-1}/N_j$. Since $N_{j-1}/N_j=2^{-2^{j-1}}\to0$, the averages have subsequences tending to $1$ and $0$ on an atom of mass $1/2$. They also fail to converge in $L^1$, since the $L^1$ distance between two averages is at least half the difference of their values at $0$. In Lemma 1, this change of measure under pullback removes the integral cancellation.

**The Hilbert projection and the pointwise limit.** In $L^2$, an almost-everywhere fixed function has invariant rational sublevel sets modulo null sets, and hence its measurable representative is $\mathcal I$-measurable. Conversely, for an $\mathcal I$-measurable representative, remove the countable union of discrepancies for its rational sublevel sets and their preimages. On the remaining set $p\circ T=p$. The fixed subspace of $U$ is thus the $L^2$ space of $\mathcal I$-measurable classes. The finite-measure comparison from Chapter 2 identifies its orthogonal projection with conditional expectation on square-integrable inputs. The increasing-observations theorem there concerns a sequence of observation algebras and a norm limit. Here the algebra $\mathcal I$ is fixed, and almost-everywhere convergence comes from the maximal inequality. [Chapter 2, $L^2$ comparison and increasing observations](02-functional-equations-and-primitive-characters.md#l2-increasing-observations)

**Fixed Mathlib and the Chapter 7 entry.** The fixed Mathlib statement <code>ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection</code> gives convergence in the ambient complete Hilbert space for each input of a contraction. In that statement the observable is the identity and the averaging starts from a Hilbert vector, so with $U$ on $L^2$ the averaged objects are entire function classes. The four pinned <code>Dynamics.BirkhoffSum</code> files supply finite orbit sums, normalized averages, endpoint identities, restricted convergence lemmas and almost-everywhere equality under changes of observable. The source search did not locate the full probability-space pointwise theorem or its finite maximal inequality at this pin. [Pinned sources and reading boundaries](../sources/SOURCES.md#ch07-birkhoff-pointwise-sources)

In the [original Chapter 7 cell argument](07-chains-of-theta-lifts.md#74329-why-fixed-vectors-complement-the-coinvariant-relations), <code>fixedProj</code> is the algebraic projection onto the vectors fixed by a compact open subgroup $B$ of the cell unipotent group. The coefficient module $W$ in the direct consumer is a complex module. The finite coset averages produce $u\in W^B$ and a relation $v-u$ for the same $B$. The consumer identifies $u$ with the projection of $v$, and the relation for $v$ itself then makes the projection vanish. This is a finite quotient calculation. Birkhoff’s theorem here is classical companion reading [Expository]. [Archive declaration and consumer record](../sources/SOURCES.md#ch07-birkhoff-pointwise-sources)
