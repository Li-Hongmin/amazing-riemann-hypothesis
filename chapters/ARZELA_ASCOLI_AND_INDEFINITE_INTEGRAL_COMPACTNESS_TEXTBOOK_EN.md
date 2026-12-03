<a id="arzela-ascoli-and-indefinite-integrals"></a>

# §2.3.2.13 Arzelà–Ascoli and compactness of indefinite integrals

## Motivation

In Riesz’s 1910 argument, a bound on the $L^p$ norms of functions on an interval controls how much their indefinite integrals can change over a short subinterval. A few evaluations of each primitive then control the entire primitive to a prescribed accuracy. The Arzelà–Ascoli theorem turns this finite information into a uniformly convergent subsequence. This is the compactness step behind the historical note in the chapter’s Riesz–Fischer discussion. [Riesz–Fischer completeness](02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness)

## Two calculations on $[0,1]$

**An oscillating $L^2$ family. [Expository]** For integers $n\ge1$, put $f_n(t)=1+\cos(2\pi nt)$. Integrating the cosine over $n$ periods gives zero, and integrating its square gives $1/2$. Thus $\|f_n\|_2^2=1+0+1/2=3/2$. Its primitive is
$$
F_n(x)=x+\frac{\sin(2\pi nx)}{2\pi n}.
$$
The error from the identity function has supremum exactly $1/(2\pi n)$, attained at $x=1/(4n)$. Cauchy–Schwarz on $[x,y]$ gives $|F_n(y)-F_n(x)|\le \sqrt{3/2}\sqrt{|y-x|}$ for every $n$. The whole primitive sequence converges uniformly here. The integrands themselves satisfy $\|f_n-1\|_2=1/\sqrt{2}$ and $\|f_n-f_m\|_2=1$ for $n\ne m$. The product of the two different cosine modes integrates to zero by the product-to-sum formula.

**Concentration at the $L^1$ endpoint. [Expository]** For $f_n=n\mathbf 1_{[0,1/n]}$, one has $\|f_n\|_1=n(1/n)=1$ and
$$
F_n(x)=\int_0^x f_n(t)\,dt=\min(nx,1).
$$
These primitives are bounded by $1$. But $|F_n(1/n)-F_n(0)|=1$ with $1/n\to0$, so equicontinuity fails at $0$. Every subsequence has the pointwise limit that is $0$ at $0$ and $1$ at every $x>0$. That limit is discontinuous, so no subsequence converges uniformly. For finite $p>1$ the same integrands have $\|f_n\|_p=n^{1-1/p}$, which diverges.

## Definitions

Let $(K,d)$ be a compact metric space and let $\mathbb F$ be $\mathbb R$ or $\mathbb C$ with its usual absolute value. Write $C(K,\mathbb F)$ for the continuous functions and use the norm $\|f\|_\infty=\sup_{x\in K}|f(x)|$. It is finite by compactness. If $K$ is empty, the function space is the zero space with norm zero and the theorem is immediate.

A family $A\subset C(K,\mathbb F)$ is **equicontinuous** if, for each $x\in K$ and each $\varepsilon>0$, some $r_x>0$ satisfies
$$
d(x,y)<r_x\quad\Longrightarrow\quad |f(x)-f(y)|<\varepsilon
\quad\text{for every }f\in A.
$$
It is **uniformly equicontinuous** if the radius for each $\varepsilon$ works at every $x$. It is **pointwise bounded** if for each $x$ there is $M_x\ge0$ with $|f(x)|\le M_x$ for all $f\in A$. A set is **relatively compact** if its closure in the ambient space is compact. An $r$-net is a set of centers whose open $r$-balls cover the given set. A metric space is **totally bounded** if it has a finite $r$-net for every $r>0$.

## Finite covers and completeness

**Lemma 1 (pointwise control becomes uniform). [Expository]** Equicontinuity on $K$ implies uniform equicontinuity. If $A$ is also pointwise bounded, it has one bound $M$ in the supremum norm.

*Proof.* Given $\varepsilon>0$, choose $r_x$ at $x$ for error $\varepsilon/2$. Take a finite subcover of the balls $B(x,r_x/2)$ with centers $x_1,\ldots,x_m$. Set $\delta=\min_i r_{x_i}/2$. If $d(y,z)<\delta$ and $y\in B(x_i,r_{x_i}/2)$, then both $y,z$ belong to $B(x_i,r_{x_i})$. Inserting $f(x_i)$ between $f(y)$ and $f(z)$ gives $|f(y)-f(z)|<\varepsilon$ for every $f$.

For the bound, choose radii for error $1$ and take a finite subcover with centers $u_1,\ldots,u_k$. If $y$ belongs to a ball centered at $u_i$, then $|f(y)|\le |f(u_i)|+1\le M_{u_i}+1$. The single number $M=1+\max_i M_{u_i}$ works. For the empty family the bound can be taken as zero. $\square$

**Lemma 2 (complete uniform limits). [Expository]** The supremum metric on $C(K,\mathbb F)$ is complete, as is every closed subset with its induced metric.

*Proof.* If $(g_n)$ is Cauchy in that metric, evaluation at each $x$ gives a Cauchy scalar sequence. Write $g(x)=\lim_n g_n(x)$. Given $\varepsilon>0$, choose $N$ with $\|g_n-g_m\|_\infty<\varepsilon/3$ for $m,n\ge N$. Holding $n$ and $x$ fixed and letting $m\to\infty$ gives $|g_n(x)-g(x)|\le\varepsilon/3$ for all $x$. This estimate also bounds $g$ by comparison with $g_N$. At any $x$, continuity of $g_N$ makes $|g_N(y)-g_N(x)|<\varepsilon/3$ for $y$ sufficiently near $x$. Inserting $g_N(y)$ and $g_N(x)$ gives $|g(y)-g(x)|<\varepsilon$. Thus $g$ is continuous and the convergence is in the supremum norm. If all $g_n$ lie in a closed set, so does $g$. $\square$

**Lemma 3 (finite nets in a complete metric space). [Expository]** A complete, totally bounded metric space $S$ is compact. Every sequence in it admits a convergent subsequence.

*Proof.* Starting with all indices of a sequence, cover $S$ by finitely many balls of radius $2^{-j}$ at stage $j\ge1$. Some ball contains infinitely many indices from the preceding infinite set. Retain those indices as $I_j$, so $I_{j+1}\subseteq I_j$. Choose $n_j\in I_j$ strictly increasingly. For $k,\ell\ge j$ the terms at $n_k,n_\ell$ lie in the stage-$j$ ball and are at distance less than $2^{1-j}$. The subsequence is Cauchy and completeness gives its limit in $S$.

For open-cover compactness, suppose a cover had no common radius $r>0$ for which every $B_S(s,r)$ is contained in some member of the cover. Choose $s_j$ with $B_S(s_j,1/j)$ contained in no member. A subsequence converges to $s$. Some cover member contains a ball $B_S(s,\rho)$, and along the subsequence both the distance to $s$ and the radius $1/j$ eventually fall below $\rho/2$. This contradicts the choice of $s_j$. With a common radius $r$ available, take a finite net of radius $r$ with centers in $S$ and choose a cover member containing each net ball. The empty case has an empty subcover. $\square$

## The Arzelà–Ascoli equivalence

**Theorem. [Expository]** For $A\subset C(K,\mathbb F)$, the closure $\overline A$ in the supremum norm is compact if and only if $A$ is equicontinuous and pointwise bounded. Under these equivalent conditions every sequence in $A$ has a uniformly convergent subsequence with limit in $\overline A$.

*Proof of sufficiency.* The empty family is immediate. Fix $\varepsilon>0$ and let $\eta=\varepsilon/8$. By Lemma 1, choose $\delta>0$ for the common oscillation bound $\eta$. The cover of $K$ by balls of radius $\delta$ has a finite subcover, yielding a domain net $x_1,\ldots,x_m$. Lemma 1 also puts every value of every function in the closed scalar ball $D=\{z:|z|\le M\}$. This ball is compact by finite-dimensional closed-ball compactness, over $\mathbb R$ in dimension one or two. Covering it by open $\eta$-balls with centers in $D$ and taking a finite subcover gives the value net $v_1,\ldots,v_N$. [Finite-dimensional compact balls](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology)

Assign to $f$ the tuple of indices obtained by rounding each $f(x_i)$ to the first $v_j$ within $\eta$. There are at most $N^m$ tuples. If $f,g$ have the same tuple, then at each $x_i$ their values differ by less than $2\eta$. For arbitrary $x$ choose $i$ with $d(x,x_i)<\delta$. The estimate
$$
|f(x)-g(x)|\le |f(x)-f(x_i)|+|f(x_i)-g(x_i)|+|g(x_i)-g(x)|<4\eta
$$
gives $\|f-g\|_\infty\le4\eta=\varepsilon/2$. Choose one actual member of $A$ per occupied tuple. These finitely many continuous functions give an $\varepsilon$-net for $A$.

The closure is also totally bounded. For a desired radius $r$, take an $r/2$-net for $A$. Each $h\in\overline A$ is within $r/2$ of some $f\in A$, so it is within $r$ of a net center. Lemma 2 supplies completeness of $\overline A$, and Lemma 3 gives compactness and the asserted subsequence.

*Proof of necessity.* Evaluation at $x$ is continuous since $|f(x)-g(x)|\le\|f-g\|_\infty$. The image of the compact closure under evaluation is compact in the scalar field and therefore bounded. To prove equicontinuity, fix $\varepsilon>0$ and take a finite $\varepsilon/3$-net for the compact closure, with centers $h_1,\ldots,h_N$ in it. Each center is uniformly continuous on $K$. For a common radius $\delta>0$, take the minimum of the finitely many radii for error $\varepsilon/3$. Given $d(x,y)<\delta$ and $f\in A$, choose a center with $\|f-h_j\|_\infty<\varepsilon/3$ and insert its values at $x,y$. The three errors sum to less than $\varepsilon$. $\square$

## A common Hölder modulus for primitives

**Proposition. [Expository]** Let $a\le b$, $1<p<\infty$, and let $\mathcal B$ be a single family in $L^p([a,b];\mathbb F)$ with $\|f\|_p\le M$ for every $f\in\mathcal B$. For $F_f(x)=\int_a^x f(t)\,dt$, all the primitives share the modulus $r\mapsto Mr^{1-1/p}$. Their closure in $C([a,b],\mathbb F)$ is compact, and each sequence $(f_n)$ in this family yields a subsequence $(F_{f_{n_j}})$ converging uniformly.

*Proof.* With $q=p/(p-1)$, Hölder applied to $|f|$ and the indicator of $[a,b]$ gives integrability on the finite interval. The integral is invariant under changes on null sets. If $x\le y$, additivity over intervals, the integral triangle inequality, and Hölder with $\mathbf 1_{[x,y]}$ give
$$
|F_f(y)-F_f(x)|\le\int_x^y|f(t)|\,dt
\le \|f\|_p\,\|\mathbf 1_{[x,y]}\|_q
\le M|y-x|^{1-1/p}.
$$
The bound holds in the opposite order by symmetry and also when $x=y$. Since $F_f(a)=0$, the same estimate gives $\|F_f\|_\infty\le M(b-a)^{1-1/p}$. The positive exponent gives equicontinuity and continuity of every primitive. Apply the theorem to this family on $[a,b]$. The limit has the same Hölder bound, by passing to the limit at the two evaluation points. If $p=\infty$, the estimate follows by integrating the essential bound over $[x,y]$, giving modulus $Mr$ and the same compactness conclusion. [Integral Hölder](02-functional-equations-and-primitive-characters.md#integral-holder-normalization)

## Remarks on the hypotheses and the source proofs

- **Both hypotheses matter. [Expository]** On $[0,1]$, the functions $h_n(x)=x^n$ are pointwise bounded by $1$. Taking $x_n=2^{-1/n}$ gives $h_n(1)-h_n(x_n)=1/2$ with $x_n\to1$, so equicontinuity fails. Every subsequence with strictly increasing indices has a discontinuous pointwise limit, zero on $[0,1)$ and one at $1$. For the other hypothesis, take $h_n(x)=n$ on $[0,1]$. Its oscillation is zero everywhere, yet at each point its values are unbounded. Evaluation or the distance to the zero function rules out compact closure.
- **Riesz’s use of the theorem. [Paper]** In §7 of Frigyes Riesz’s *Untersuchungen über Systeme integrierbarer Funktionen*, *Mathematische Annalen* **69**, issue 4 (1910), 449–497, p. 467, Riesz bounds the oscillation of the real primitives by $G|x-y|^{(p-1)/p}$ under the common bound $\int_a^b|f|^p\le G^p$. Footnote ** on that page cites Cesare Arzelà’s *Sulle serie di funzioni*. The uniform limit is the intermediate object in the proof. Riesz next uses the partition estimates on p. 467 and the criterion from his §5 to identify it as a primitive. On p. 468 he draws the weak-convergence conclusion, then uses the weak subsequence theorem and inequality (15) in the completeness application (18). The proposition above supplies the uniform compactness step. [Original scan, printed p. 467, PDF p. 19](https://real.mtak.hu/214052/1/Riesz_14_Math_Annalen_1910_449-497.pdf#page=19)
- **Mathlib’s finite discretization. [Lean, read]** At the A2 manifest pin, `BoundedContinuousFunction.arzela_ascoli₁` starts with a closed equicontinuous subset of bounded continuous maps from a compact topological domain to a compact pseudometric target. It extracts a finite subcover of oscillation neighborhoods and a finite target net. A map is encoded by its rounded values on the chosen centers, and equal encodings give a supremum distance bound. The proof uses `Metric.totallyBounded_of_finite_discretization` and `TotallyBounded.isCompact_of_isClosed`. The second variant, `BoundedContinuousFunction.arzela_ascoli₂`, restricts the codomain to the compact subtype given by a common compact range. The closure variant `BoundedContinuousFunction.arzela_ascoli` uses closedness of that range, continuity of evaluation and `Equicontinuous.closure'`. In our scalar specialization the common compact range is supplied by Lemma 1. On compact $K$, the supremum distance agrees with the distance on bounded continuous maps. The book gives the converse and sequence argument in the scalar metric setting. [Pinned proof and authors](../sources/SOURCES.md#ch02-arzela-ascoli-sources)
- **The geometric sequence in Mathlib’s $L^p$ proof. [Lean, read]** `MeasureTheory.Lp.completeSpace_lp_of_cauchy_complete_eLpNorm` chooses $B_n=2^{-n}$ and invokes `Metric.complete_of_convergent_controlled_sequences`. Its uniform-space producer chooses points from nested sets of a Cauchy filter, with all sufficiently late pairs in the prescribed entourage. For the filter of a Cauchy sequence one can choose increasing indices using the Cauchy tails. The finite-exponent proof then uses summability of successive pointwise differences almost everywhere. The infinite-exponent branch uses a common conull set of Cauchy bounds. The lower-semicontinuity estimate returns to norm convergence. This production uses Cauchy controls and the completeness of the value space. The source-level A2 consumer `convSpec` uses the complete $L^2$ target of its Bochner integral. The historical Ascoli step concerns the separate family of scalar primitives. [Modern proof and A2 consumers](02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness)
