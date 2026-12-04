# Kolmogorov extension for finite-state paths

**Chapter 12 · P14 probability companion · [Expository] · 60–120 minutes**

## Motivation

A finite Markov model assigns a probability to each finite history. To ask whether the chain ever hits a state is to ask about an event on infinite paths, even when each possible first-hit time can be checked from a finite history. We want one measure that gives all those finite histories their prescribed weights and can also take the countable union over hit times. This is the path-space step behind that question. The finite-chain companion supplies transition matrices, and the weak convergence companion constructs a measure as the limit of integrals against continuous tests. In this companion, exact finite-dimensional marginals specify the path law. [Finite Markov chains](07-finite-markov-chains.md) · [Weak sequential compactness](12-weak-sequential-compactness-of-probabilities.md)

A finite independent product takes one law for each coordinate and multiplies their weights. Mathlib's finite `Measure.pi` has this rectangle formula. A compatible family can also contain dependence, with no factorization assumed. Its data are full joint laws on each finite prefix. [Pinned declarations and uses](../sources/SOURCES.md#ch12-finite-state-extension-sources)

## Example: two transition rules on the same state set

Start in state $0$ at time $1$. Use the first matrix for the transitions out of odd times and the second for those out of even times. Rows and columns are ordered $0,1$.
$$
K_{\mathrm{odd}}=\begin{pmatrix}1/2&1/2\\1/4&3/4\end{pmatrix},
\qquad
K_{\mathrm{even}}=\begin{pmatrix}1/3&2/3\\3/4&1/4\end{pmatrix}.
$$
Write $K_t$ for the matrix used between $t$ and $t+1$. The word $001$ is assigned mass $1\cdot(1/2)\cdot(2/3)=1/3$. At the next length its two continuations have masses $1/12$ for $0010$ and $1/4$ for $0011$. The masses add back to $1/3$. The same row-sum calculation will give compatibility at every length. The extension theorem explains why these numbers can all be used under one probability measure.

## Definitions and theorem

Fix a nonempty finite set $E$ with the discrete topology. Use times $1,2,\ldots$ and let $\Omega=E^{\mathbb N}$ with the product topology. For $m\ge n$, let $r_{m,n}\colon E^m\to E^n$ forget the coordinates after time $n$, and let $\pi_n\colon\Omega\to E^n$ take the first $n$ coordinates. The empty word makes $E^0$ a singleton. We take $\mu_0$ to be its unit mass. A family of probabilities $\mu_n$ on all subsets of $E^n$ is **compatible** if for each $n\ge0$ and $A\subseteq E^n$,
$$
\mu_{n+1}(r_{n+1,n}^{-1}(A))=\mu_n(A).
$$
On atoms this says $\mu_n(\{u\})=\sum_{a\in E}\mu_{n+1}(\{(u,a)\})$. Summing over $u\in A$ gives the displayed condition. Repeated restriction gives $(r_{m,n})_{\#}\mu_m=\mu_n$ for all $m\ge n$. For any finite set of times, choose a prefix that contains it and project to those times. This defines its joint law independently of the chosen prefix by the repeated restriction identity.

A **cylinder** here is $[A]_n=\pi_n^{-1}(A)$ with $A\subseteq E^n$. Write $[u]$ for $[\{u\}]_n$ when $u\in E^n$. Let $\mathcal A$ be the collection of all these cylinders. An event described by finitely many coordinates belongs to $\mathcal A$ because it can be described in a prefix ending at its largest coordinate.

**Theorem (finite-state Kolmogorov extension).** Given compatible probabilities $\mu_n$ as above, there is exactly one probability $P$ on $\mathcal B(\Omega)$ such that $(\pi_n)_{\#}P=\mu_n$ for every $n$. The Borel σ-algebra of the product topology is the product σ-algebra.

## Lemma: the cylinder algebra and its weights

The collection $\mathcal A$ is an algebra of sets, and
$$
p([A]_n)=\mu_n(A)
$$
defines a finitely additive probability on it.

**Proof.** Choose $e_0\in E$. Each $\pi_m$ is surjective because any word can be continued by repeating $e_0$. A cylinder can be represented at any larger level $m$ by pulling its base back along $r_{m,n}$. If $[A]_n=[B]_k$, take $m=\max(n,k)$. The two pulled-back bases in $E^m$ have the same inverse image under $\pi_m$ and are therefore equal by surjectivity. Compatibility gives
$$
\mu_n(A)=\mu_m(r_{m,n}^{-1}(A))
       =\mu_m(r_{m,k}^{-1}(B))=\mu_k(B).
$$
Complements are taken in a single level, and a finite union or intersection can be taken after bringing all bases to a common level. The empty and full bases give $\varnothing$ and $\Omega$. If two cylinders are disjoint, their common-level bases are disjoint by surjectivity. The ordinary measure rule at that level proves finite additivity. Also $p(\varnothing)=0$ and $p(\Omega)=1$. Since $p$ is nonnegative and finitely additive, it is monotone on the algebra. If $B\subseteq C$, then $p(C)=p(B)+p(C\setminus B)\ge p(B)$. □

## Lemma: decreasing cylinders and the premeasure

If $D_1\supseteq D_2\supseteq\cdots$ are nonempty members of $\mathcal A$, then $\bigcap_{j\ge1}D_j$ is nonempty. Consequently $p$ is a premeasure on $\mathcal A$, meaning that it is countably additive whenever a disjoint sequence and its union all belong to $\mathcal A$.

**Proof.** Pick $x^{(j)}\in D_j$ for each $j$. For the first coordinate, finitely many values are available, so it is constant on an infinite set of indices $I_1$. Within $I_1$ retain an infinite set $I_2$ on which the second coordinate is constant. Continue to obtain nested infinite sets $I_r$, with the first $r$ coordinates fixed on $I_r$. Choose strictly increasing indices $j_r\in I_r$. Define $x$ by taking its $i$th coordinate to be the value fixed at stage $i$. Then for each $m$, the first $m$ coordinates of $x^{(j_r)}$ agree with those of $x$ for every $r\ge m$.

Fix $k$ and write $D_k=[A]_m$. Choose $r\ge m$ large enough that $j_r\ge k$. Then $x^{(j_r)}\in D_{j_r}\subseteq D_k$. The matching prefix puts $x$ in $D_k$. This holds for every $k$, proving the intersection claim. In particular, if a decreasing sequence in $\mathcal A$ has empty intersection, some member is empty and every later member is empty.

Now let $C_i\in\mathcal A$ be pairwise disjoint and let $C=\bigcup_{i\ge1}C_i\in\mathcal A$. For $N\ge1$ put
$$
R_N=C\setminus\bigcup_{i=1}^{N}C_i.
$$
These remainders belong to $\mathcal A$, decrease and have empty intersection. Hence $p(R_N)=0$ for all sufficiently large $N$. Finite additivity gives
$$
p(C)=\sum_{i=1}^{N}p(C_i)+p(R_N).
$$
Taking $N\to\infty$ proves $p(C)=\sum_{i\ge1}p(C_i)$. □

## Proof of the extension theorem

**Existence by Carathéodory.** The extension theorem for premeasures on an algebra states that a nonnegative countably additive set function on the algebra, with value zero at the empty set, extends to a measure on the generated σ-algebra. Here countable additivity is required for disjoint unions that stay in the algebra. To see the extension step explicitly, use the outer measure
$$
p^*(S)=\inf\left\{\sum_{i\ge1}p(A_i):
S\subseteq\bigcup_{i\ge1}A_i, A_i\in\mathcal A\right\}.
$$
There is always the cover by $\Omega$ and empty sets. The cover consisting of empty sets gives zero at $\varnothing$, and monotonicity follows from inclusion of the classes of covers. For countable subadditivity, cover the $i$th set within $\varepsilon 2^{-i}$ of its infimum and combine the covers. Let $\varepsilon$ decrease to zero.

For $A\in\mathcal A$ the single-set cover gives $p^*(A)\le p(A)$. For any cover of $A$ by $A_i\in\mathcal A$, the sets
$$
B_i=(A\cap A_i)\setminus\bigcup_{j<i}A_j
$$
are disjoint, belong to $\mathcal A$ and have union $A$. The premeasure identity and monotonicity yield $p(A)=\sum_i p(B_i)\le\sum_i p(A_i)$, proving the reverse inequality. To see that $A$ is Carathéodory measurable, split each member $A_i$ of a cover of $S$ into $A_i\cap A$ and $A_i\setminus A$. Finite additivity and the infimum give $p^*(S\cap A)+p^*(S\setminus A)\le p^*(S)$, and outer subadditivity gives the reverse inequality. By the Carathéodory outer measure theorem, the sets satisfying this equality for every $S\subseteq\Omega$ form a σ-algebra and $p^*$ is a measure there. Restrict to $\sigma(\mathcal A)$. The resulting $P$ has $P(\Omega)=p(\Omega)=1$ and $P([A]_n)=\mu_n(A)$, which is precisely the claimed pushforward.

**Borel identification.** Each cylinder is clopen, since it is a finite union of open prefix cylinders with an open complement. The single-word cylinders form a countable base. For any neighborhood specified on finitely many coordinates, a word through the largest specified coordinate gives a basic neighborhood inside it. Thus every open set is a countable union of cylinders. These two inclusions give $\mathcal B(\Omega)=\sigma(\mathcal A)$. The product σ-algebra contains $\mathcal A$ because a word cylinder is a finite intersection of single-coordinate events and each finite base is a union of words. Conversely, each single-coordinate event is a cylinder, so the σ-algebra it generates together with the other coordinate events is contained in $\sigma(\mathcal A)$.

**Uniqueness by π–λ.** Let $Q$ be another such probability on $\mathcal B(\Omega)$. The sets $S\in\mathcal B(\Omega)$ with $P(S)=Q(S)$ form a Dynkin system. They include $\Omega$, are closed under complements by subtraction from the common finite mass one, and are closed under countable disjoint unions by countable additivity of the measures. This system contains $\mathcal A$ by the marginal identities. The π–λ theorem says that a Dynkin system containing a family closed under finite intersections contains the σ-algebra generated by that family. The cylinder algebra is such a family, so $P=Q$ on $\mathcal B(\Omega)$. □

## Hand calculations on the resulting path spaces

### A nonstationary Markov chain

For the alternating matrices above set $\lambda(0)=1$ and $\lambda(1)=0$. For every $n\ge1$ and word $(x_1,\ldots,x_n)$ define
$$
\mu_n(\{(x_1,\ldots,x_n)\})
=\lambda(x_1)\prod_{t=1}^{n-1}K_t(x_t,x_{t+1}).
$$
Extend the weights to subsets by finite summation. The empty product at $n=1$ gives $\lambda$. For a fixed word $u\in E^n$ with last letter $u_n$, summing weights of its extensions gives
$$
\sum_{a\in E}\mu_{n+1}(\{(u,a)\})
=\mu_n(\{u\})\sum_{a\in E}K_n(u_n,a)
=\mu_n(\{u\}).
$$
The weights are nonnegative. Summing this identity over $u$ shows inductively that each level has mass one and proves the required compatibility before the path measure is constructed.

Under the resulting $P$, let $X_t(x)=x_t$. On every positive-probability history $u$ through time $n$, the conditional probability of $X_{n+1}=a$ is the ratio of the two cylinder weights, namely $K_n(u_n,a)$. This gives the Markov property, since the law for the next state on each positive history only depends on its last state and the time. In particular $P(X_1=1)=0$ and $P(X_2=1)=1/2$, so the law is nonstationary. The probability of the three-transition path $0\to0\to1\to0$ is
$$
P([0010])=1\cdot\tfrac12\cdot\tfrac23\cdot\tfrac14=\tfrac1{12}.
$$

Let $\tau=\inf\{t\ge1:X_t=1\}$ with value $\infty$ if there is no hit. For $m\ge2$, $\{\tau=m\}=[0^{m-1}1]$ where $0^{m-1}$ denotes $m-1$ repeated zeros. In particular,
$$
P(\tau=4)=\tfrac12\cdot\tfrac13\cdot\tfrac12=\tfrac1{12},
\qquad
P(\tau\le4)=\tfrac12+\tfrac13+\tfrac1{12}=\tfrac{11}{12}.
$$
Indeed the complement through time $4$ has the sole prefix $0000$, of mass $(1/2)(1/3)(1/2)=1/12$. For general $m\ge1$,
$$
P(\tau>m)
=(1/2)^{\lceil (m-1)/2\rceil}(1/3)^{\lfloor (m-1)/2\rfloor}.
$$
This tends to zero. The event $\{\tau=\infty\}$ is the decreasing intersection of these measurable survival events, so continuity from above under the constructed probability gives $P(\tau<\infty)=1$. This countable intersection is a singleton in the binary path space and is outside the cylinder algebra, since any all-zero prefix can be continued by a later $1$.

### Identical one-time laws, different dependence

At each length give mass $1/2$ to each of the two constant words for one family. For a second family give mass $1/2$ to each of the alternating words, one starting with $0$ and the other with $1$. Dropping the last letter leaves each of the two designated prefixes, with the same weights, so both families are compatible. At each time exactly one word of each pair has a $1$, and hence both probabilities give a fair one-coordinate marginal at every time. But $P(X_1=X_2)=1$ for the constant family and $P(X_1=X_2)=0$ for the alternating family. Their indicators have covariance $1/4$ and $-1/4$, respectively. Independent fair coordinates would give $P(X_1=X_2)=1/2$.

### Incompatible data

Take $\mu_1=\delta_0$ and take $\mu_n$ for $n\ge2$ to be the point mass on the all-ones word of length $n$. Every finite law is a probability and the laws from length two onward are compatible with each other. Yet $[\{0\}]_1=[\{00,01\}]_2$ has prescribed mass $1$ at level one and $0$ at level two. The cylinder assignment already fails to be single-valued, so these marginals cannot come from any path measure.

## Notes on the proof and its sources

The diagonal argument applies to **sets of paths**. For example, the decreasing cylinders $[0^n]$ have the single all-zero path in their intersection, although each allows a later $1$. The eventual-emptiness conclusion requires an empty intersection. The proof of countable additivity applies to a disjoint union in the algebra. The extension is what gives probabilities to additional events, including the all-zero path in the binary example.

The theorem and finite-state proof above are classical exposition. In the fixed Mathlib source, a projective family supplies an additive cylinder content and there is a finite-measure uniqueness theorem for an existing projective limit. There are separate existence constructions from independent factors and from a sequence of Markov kernels. The pinned definition of `Measure.pi` handles independent finite products. For example, A2 uses it for a finite product of restricted interval volumes and proves that replacing one coordinate by a fresh interval sample preserves that measure. The source record traces the concrete uses and the extension and uniqueness ingredients. [Declaration and attribution record](../sources/SOURCES.md#ch12-finite-state-extension-sources)
