# Janson’s inequality for no occurrences

[Expository] This Chapter 17 companion gives a complete classical proof in a finite Bernoulli product. The pinned sources supply the measure interfaces and a fair-bit correlation theorem. The search of those pins did not locate a full proof of this Janson bound. [Declaration map](../sources/SOURCES.md#ch17-janson-sources) · [Mother chapter](17-behrends-sphere-lemma-and-host-geometry.md#p13-janson-companion)

## Motivation and first example

A random subset can contain many candidate configurations. The mean tells us how many occur on average. How often does the subset contain none? Two configurations that use the same coordinate can occur together when that coordinate is selected, so an upper bound needs to account for overlaps.

For example, a graph on four labeled vertices has six possible edges and four candidate triangles. Choose each edge independently with probability $1/2$. A fixed triangle occurs with probability $1/8$. Two distinct triangles share one edge, and their joint occurrence has probability $1/32$. The expected number of triangles is $1/2$. We will use the joint probabilities to bound the chance that all four triangles are absent, then count that chance exactly.

## The product law and the overlap sum

Let $V$ be a finite coordinate set, with parameter $p_v\in[0,1]$ for each $v\in V$. On $\Omega=\{0,1\}^V$, write $Y_v$ for the coordinate and give a state $y$ the mass
$$
w(y)=\prod_{v\in V} w_v(y_v),
\qquad w_v(1)=p_v,\quad w_v(0)=1-p_v.
$$
Summing over all states gives $\prod_{v\in V}(w_v(0)+w_v(1))=1$. Thus these masses define a probability $P$, and $\mathbb E$ denotes expectation under $P$. Write $P(E\mid F)=P(E\cap F)/P(F)$ whenever $P(F)>0$. Empty intersections are $\Omega$, empty sums are zero, and empty products are one.

An event determined by a block $S\subseteq V$ has membership decided by the restriction $y|_S$. If events $E,F$ are determined by disjoint blocks $S,T$, there are sets of allowed patterns $U\subseteq\{0,1\}^S$ and $W\subseteq\{0,1\}^T$ for them. With $w_S(s)=\prod_{v\in S}w_v(s_v)$ and the same convention for $T$, the product law gives
$$
P(E\cap F)=
\left(\sum_{s\in U}w_S(s)\right)
\left(\sum_{t\in W}w_T(t)\right)=P(E)P(F).
$$
The sum over the remaining coordinates is one. This argument works for any allowed pattern set on either block, including events obtained by taking arbitrary Boolean combinations of tests on that block.

For each index $i$ in a finite set $I$, fix a nonempty support $B_i\subseteq V$. Define $A_i=\{y:Y_v(y)=1\text{ for every }v\in B_i\}$, and set
$$
X=\sum_{i\in I}\mathbf 1_{A_i},
\qquad \mu=\mathbb E X=\sum_{i\in I} P(A_i),
\qquad
\Delta=\sum_{\substack{(i,j)\in I\times I\\ i\ne j,\ B_i\cap B_j\ne\varnothing}}P(A_i\cap A_j).
$$
The two orientations of each overlapping pair appear in $\Delta$. The finite expectation sum gives the formula for $\mu$, and summing out unrestricted coordinates gives
$$
P(A_i)=\prod_{v\in B_i}p_v,
\qquad
P(A_i\cap A_j)=\prod_{v\in B_i\cup B_j}p_v.
$$
Distinct indices may list the same support. Their indicators then agree, and the two ordered overlap terms are both $P(A_i)$.

## Harris association by induction

Use the coordinate order on $\Omega$. An event is increasing if it contains every state above each of its members, and decreasing if it contains every state below each member. The events $A_i$ and their intersections are increasing. Their complements and intersections of those complements are decreasing.

**Lemma.** If $f,g$ are real functions on $\Omega$ that are both increasing or both decreasing, then $\mathbb E(fg)\ge\mathbb E f\,\mathbb E g$. If one is increasing and the other decreasing, the inequality reverses.

**Proof.** Start with two increasing functions and induct on $|V|$. For $|V|=0$ there is one state and equality holds. Otherwise choose $v\in V$ and put $q=p_v$. For $b=0,1$, write $f_b,g_b$ for the functions with coordinate $v$ fixed at $b$, and let $a_b=\mathbb E' f_b$, $c_b=\mathbb E' g_b$, with $\mathbb E'$ taken under the product on $V\setminus\{v\}$. These section averages are defined even when the original probability of $Y_v=b$ is zero.

The sections are increasing in the remaining coordinates. Induction gives $\mathbb E'(f_bg_b)\ge a_b c_b$. Also $a_0\le a_1$ and $c_0\le c_1$ by pointwise comparison on the same smaller cube. Splitting the finite expectation sum according to the last bit yields $\mathbb E(fg)\ge(1-q)a_0c_0+qa_1c_1$, and
$$
\begin{aligned}
&(1-q)a_0c_0+qa_1c_1-
  \big((1-q)a_0+qa_1\big)\big((1-q)c_0+qc_1\big)\\
&\qquad=q(1-q)(a_1-a_0)(c_1-c_0)\ge0 .
\end{aligned}
$$
The two bracketed factors are $\mathbb E f$ and $\mathbb E g$. For two decreasing functions apply the increasing result to $-f,-g$. For an increasing $f$ and a decreasing $g$ apply it to $f,-g$ and reverse the sign. This proves all cases. In particular, indicators of increasing $E$ and decreasing $F$ give $P(E\cap F)\le P(E)P(F)$, so $P(E\mid F)\le P(E)$ if $P(F)>0$. Indicators of two decreasing events give the opposite inequality for their intersection probability. [Zhao, Theorems 7.1.1 and 7.1.5 and Corollary 7.1.6, pp. 107–109](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=113)

## The finite no-occurrence theorem

**Theorem.** For the product and supports above,
$$
\prod_{i\in I}(1-P(A_i))
\ \le\ P(X=0)\ \le\
\exp\!\left(-\mu+\frac{\Delta}{2}\right).
$$

**Upper bound.** Order the indices as $1,\ldots,m$ and write $F_i=\bigcap_{j\le i}A_j^c$, with $F_0=\Omega$. If $P(F_m)=0$, the bound holds since the exponential is strictly positive. Otherwise $P(F_{i-1})\ge P(F_m)>0$ and we may define $r_i=P(A_i\mid F_{i-1})$. In particular $P(F_i)=P(F_{i-1})(1-r_i)$.

For fixed $i$, put
$$
N_i=\{j<i:B_i\cap B_j\ne\varnothing\},\qquad
D_i=\bigcap_{\substack{j<i\\j\notin N_i}}A_j^c,\qquad
C_i=\bigcap_{j\in N_i}A_j^c.
$$
Then $F_{i-1}=D_i\cap C_i$ and $P(D_i)\ge P(F_{i-1})>0$. All tests defining $D_i$ use coordinates in $V\setminus B_i$. The disjoint-block formula gives $P(A_i\mid D_i)=P(A_i)$ even if the tests defining $D_i$ share coordinates with one another. This factors the probability against their entire joint avoidance event.

Since $P(C_i\mid D_i)=P(F_{i-1})/P(D_i)\in(0,1]$, we can divide by it. The numerator is nonnegative, so
$$
\begin{aligned}
r_i&=\frac{P(A_i\cap C_i\mid D_i)}{P(C_i\mid D_i)}
\ge P(A_i\cap C_i\mid D_i)\\
&=P(A_i)-P(A_i\cap C_i^c\mid D_i)\\
&\ge P(A_i)-\sum_{j\in N_i}P(A_i\cap A_j\mid D_i)
\ge P(A_i)-\sum_{j\in N_i}P(A_i\cap A_j).
\end{aligned}
$$
The first sum uses the union bound, since $C_i^c=\bigcup_{j\in N_i}A_j$. For each summand, $A_i\cap A_j$ is increasing and $D_i$ is decreasing, so mixed Harris gives the last step. The overlapping pairs enter through their joint probabilities.

On summing over $i$, each unordered overlapping pair contributes exactly once, at its later index. Each such term has two equal copies in $\Delta$, including when the supports coincide. Thus $\sum_i r_i\ge\mu-\Delta/2$. Multiplying the avoidance factors and using $1-t\le e^{-t}$ for $t\in[0,1]$ gives
$$
P(X=0)=P(F_m)=\prod_{i=1}^m(1-r_i)
\le \exp\!\left(-\sum_{i=1}^m r_i\right)
\le \exp\!\left(-\mu+\frac{\Delta}{2}\right).
$$
The comparison is pointwise on the conditional probabilities. [Zhao, Theorem 8.1.2 and proof, pp. 116–117](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec16-17.pdf#page=2)

**Lower bound.** Each $F_{i-1}$ and $A_i^c$ is decreasing, hence same-direction Harris gives
$P(F_i)\ge P(F_{i-1})P(A_i^c)$. Iterate from $P(F_0)=1$. This argument uses no conditional ratios and includes zero-probability intersections. The two bounds are compatible even from their expressions alone: the product is at most $e^{-\mu}$ by $1-t\le e^{-t}$, and $e^{-\mu}\le e^{-\mu+\Delta/2}$ because $\Delta\ge0$. [Zhao, Remark 8.1.3, p. 116](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec16-17.pdf#page=2)

**Endpoints.** If $p_v=0$, a support containing $v$ gives a null event, whose marginal and pair contributions vanish and whose conditional probability is zero on any positive conditioning event. If $p_v=1$, that bit is forced almost surely. It may still appear in both supports of an ordered pair under the stated convention. If a support consists wholly of forced ones, $P(X=0)=0$ and the product lower bound is zero. The proof uses no ratios in $p_v$ or $1-p_v$. With $I=\varnothing$, the two bounds are both equalities. Pairwise disjoint supports give the exact product probability by block factorization applied successively to the joint avoidance on earlier supports.

## Triangles in the random graph

Take $V$ to be the set of unordered edges of the complete graph on $n$ labeled vertices. In $G(n,p)$, all edge bits have parameter $p$. Index the supports by unordered vertex triples, with $B_i$ the three edges spanned by its triple. Then $X$ counts triangles and
$$
\mu=\binom n3p^3.
$$
Distinct triangles share an edge exactly when their triples have two common vertices. When they share only one vertex, their edge supports are disjoint, so they contribute no term to $\Delta$. For triangles sharing an edge there are five distinct edges in the union, giving joint probability $p^5$. Their union has four vertices. On each four-set there are six choices of shared edge and two orders of the remaining vertices, one for each triangle. Hence
$$
\Delta=12\binom n4p^5.
$$
Here $\binom nk=0$ if $k>n$. Substitution gives
$$
(1-p^3)^{\binom n3}
\le P(G(n,p)\text{ has no triangle})
\le \exp\!\left(-\binom n3p^3+6\binom n4p^5\right),
$$
where the left-hand side is an empty product when there are no candidate triangles. [Zhao, Question 8.1.5, p. 117](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec16-17.pdf#page=3)

### The 64 edge states on four vertices

At $p=1/2$ every assignment to the six edge bits has mass $1/64$. Each specified triangle fixes three bits to one and occurs in eight states. Each pair fixes five edges to one and occurs in two states. Any three distinct triangles cover all six edges, since every edge belongs to exactly two of the four triangles. Each triple intersection and the fourfold intersection therefore contains just the complete graph. Inclusion–exclusion gives
$$
64-(4\cdot8-6\cdot2+4\cdot1-1)=41
$$
triangle-free states. The resulting comparison is
$$
\underbrace{\frac{2401}{4096}}_{(1-1/8)^4}
<\frac{41}{64}
<\underbrace{e^{-5/16}}_{\exp(-1/2+(3/8)/2)} .
$$
The lower comparison uses $41\cdot64=2624>2401$. For the upper comparison, $e^{-5/16}\ge1-5/16=44/64>41/64$. Here $\mu=1/2$ and the twelve ordered overlapping pairs give $\Delta=12/32=3/8$.

## Relation avoidance and the local lemma

For a finite $V\subseteq\mathbb N$ and fixed integer bound $L\ge0$, take a support for each three-element subset $B\subseteq V$ that admits a witness. A witness is an ordering $s_1,s_2,s_3$ of $B$ and integers $i,j$ with $0<|i|,|j|\le L$, $i\ne j$, and $j(s_2-s_1)=i(s_3-s_1)$. Let $T=\{v\in V:Y_v=1\}$. Then $X=0$ is exactly the event that $T$ satisfies the mother chapter’s `NoRel T L`. Every violation gives an occurring support, and occurrence of a support brings along its fixed relation witness. Several witnesses on the same triple define the same containment event, so the interface here indexes each forbidden support once. The probability bounds concern the sampled subset under this product law. The mother chapter gets its joint size and relation conditions from the encoded sphere and uses the resulting `NoRel` field together with the range condition for its orbit-window bound. [Mother chapter’s definition and orbit theorem](17-behrends-sphere-lemma-and-host-geometry.md#1732-norel-hostthickorbit-hostthickexists-and-frame-hostthickexistslean-zsmulgeneratoreqzeroofprojectionlean)

The **finite Lovász local lemma** assumes a dependency graph with independence from each event’s full nonneighbor sigma algebra and weights $0\le x_i<1$ satisfying $P(A_i)\le x_i\prod_{j\in\Gamma(i)}(1-x_j)$. It gives $P(X=0)\ge\prod_i(1-x_i)>0$, hence an avoiding state. In its two-coloring example, monochromaticity includes both constant color patterns on an edge and fails to be increasing on the full bit cube for edges of size at least two. General dependency-graph hypotheses supply independence information, while the proof of the Janson upper bound also uses the product law and mixed Harris for increasing occurrences and decreasing avoidance. The Janson theorem above gives a quantitative upper bound; in this same support model Harris certifies existence whenever all the marginals are below one. That positivity can already be seen by setting every unforced bit to zero. [Finite Lovász local lemma companion](17-lovasz-local-lemma.md) · [Moser and Tardos, Theorem 1.1, preprint p. 1](https://arxiv.org/pdf/0903.0544v3#page=1)
