# Local integers and closed integral closure

At a finite place, the valuation tests whether a completed element is an integer. The field trace needs a different description of the same set: a monic equation with coefficients in the *lower completed* integer ring. An approximation by global integers supplies monic equations for the approximants. To draw the same conclusion for their limit, we will show that the entire integral closure is closed in the upper field.

We work with one place at a time. The [finite-place completion embeddings](05-the-square-root-barrier-core-gm.md#53117-finite-place-completion-embeddings-and-tensor-norm-transport) supply the field map, and the [finite adèle companion](11-finite-adele-tensor-base-change.md#trace-dual-coordinates-and-their-finite-exceptions) uses the resulting trace assertion.

## Three primes in the Gaussian field

Let $K=\mathbb Q$ and $L=\mathbb Q(i)$, with $\mathcal O_L=\mathbb Z[i]$. Both $3$ and $2$ give one upper place, but the same rational integer measures different depths in the two completed rings. We will use the single element $x=(1+i)/5$ to compare the calculations. It is locally integral at both places since $5$ is a unit there. Its rational field norm is $2/25$, so $x$ is outside the global ring $\mathbb Z[i]$.

### At the inert prime $3$

The polynomial $T^2+1$ is irreducible modulo $3$, so $\mathfrak w=(3)$ in $\mathbb Z[i]$ and the residue field is $\mathbb F_9$. Its irreducibility over $\mathbb Q_3$ follows as well, since a root would be a valuation unit and would reduce to a root modulo $3$. Write $I$ for the class of $T$ in $E=\mathbb Q_3[T]/(T^2+1)$. The completion maps are the inclusion of $\mathbb Q_3$ and $a+bi\mapsto a+bI$ on $\mathbb Q(i)$.

For $a,b\in\mathbb Q_3$ with at least one nonzero, put $m=\min(v_3(a),v_3(b))$, using $v_3(0)=+\infty$. After factoring out $3^m$ from both coefficients, the sum of their squares is a unit, since at least one residue is nonzero and $-1$ is nonsquare. Thus $v_3(a^2+b^2)=2m$. In the basis $(1,I)$ the function $m$ is an additive valuation, by multiplicativity of the norm $a^2+b^2$ and the ultrametric inequality in the two coordinates. On $\mathbb Q(i)$ its order agrees with divisibility by $(3)$, first on $\mathbb Z[i]$ and then on fractions. The coordinate metric is complete and $\mathbb Q^2$ is dense in $\mathbb Q_3^2$, establishing this completion model. Its unit ball is $\mathbb Z_3[I]$, with uniformizer $3$, and $e=1$, $f=2$ in this example.

The image $x_3=(1+I)/5$ satisfies
$$
T^2-\frac{2}{5}T+\frac{2}{25}=0
$$
at $T=x_3$, with coefficients in $\mathbb Z_3$. This follows by adding and multiplying $x_3$ and its conjugate. To approximate it by global integers, put
$$
u_n=-\sum_{j=0}^{n-1}6^j,\qquad z_n=u_n(1+i) \quad(n\ge1).
$$
Here $5u_n=1-6^n$, so $x_3-z_n=6^n x_3$ after embedding. Since $1+I$ and $5$ are units, the error has order exactly $n$. The first three coefficients $u_n$ are $-1,-7,-43$, with residues $2,2,11$ modulo $3,9,27$, respectively. Thus we have a global Gaussian integer in each prescribed ball about $x_3$. The same geometric difference also explains why these integers converge to a limit outside $\mathbb Z[i]$.

### At the ramified prime $2$

Put $\pi=1+i$. In $\mathbb Z[i]$ we have $\pi^2=2i$ and $\mathbb Z[i]/(\pi)=\mathbb F_2$ via $i\mapsto 1$. Hence $(2)=(\pi)^2$ as ideals, with sole upper prime $\mathfrak w=(\pi)$. Write $P$ for the class of $T$ in $E=\mathbb Q_2[T]/(T^2-2T+2)$. The polynomial is Eisenstein at $2$. The lower completion embeds by constants, and $a+bi\mapsto a+b(P-1)$ on $\mathbb Q(i)$.

For $a,b\in\mathbb Q_2$, multiplication by $a+bP$ in the basis $(1,P)$ has columns $(a,b)^{\mathsf T}$ and $(-2b,a+2b)^{\mathsf T}$. Its norm is $a^2+2ab+2b^2$. If $a$ and $b$ are nonzero, let $r=v_2(a)$ and $s=v_2(b)$. When $r\le s$ the first term has strictly least order $2r$. When $r\ge s+1$ the last term has strictly least order $1+2s$. The formula also holds with one zero coefficient:
$$
\operatorname{ord}_w(a+bP)=v_2(a^2+2ab+2b^2)=\min\{2v_2(a),1+2v_2(b)\}.
$$
The norm gives multiplicativity and the coordinate minimum gives the ultrametric inequality. The formula yields $\mathbb Z_2[P]$ as the unit ball, with residue given by $a\bmod 2$ and kernel $P\mathbb Z_2[P]$, since $P^2=2(P-1)$ and $(P-1)^2=-1$. It gives order $1$ to $P$ and $2$ to $2$, so it restricts on $\mathbb Q(i)$ to the order of $(\pi)$. Coordinate completeness and density of $\mathbb Q^2$ again identify the field with the selected completion. Here $e=2$ and $f=1$.

Now $x_2=P/5$ has order $1$ and satisfies the same displayed monic equation over $\mathbb Z_2$, obtained also by substituting $5T$ into $T^2-2T+2$ and dividing by $25$. Set
$$
u_n=\sum_{j=0}^{n-1}(-4)^j,\qquad z_n=u_n(1+i) \quad(n\ge1).
$$
Since $5u_n=1-(-4)^n$, the error $x_2-z_n=(-4)^n x_2$ has order exactly $4n+1$. The first three coefficients are $1,-3,13$, the inverses of $5$ modulo $4,16,64$ in their indicated residue classes. One extra factor of the uniformizer comes from the numerator $P$. Counting powers of $2$ as if $2$ were the upper uniformizer would give the wrong error depth.

### At the split prime $5$

Let $r\in\mathbb Z_5$ be the root of $T^2+1$ with residue $2$, supplied by Hensel's lemma since $2\cdot 2$ is a unit modulo $5$. The prime $\mathfrak w_+=(5,i-2)=(2-i)$ gives $i\mapsto r$. The prime $\mathfrak w_-=(5,i+2)=(2+i)$ gives $i\mapsto-r$. The ideal descriptions follow by evaluation modulo $5$ and $(2-i)(2+i)=5$. Each selected completion is $\mathbb Q_5$, since its image contains the dense subfield $\mathbb Q$ and the valuation is the one specified by its prime. The lower completion map in each model is the identity. Each upper integer ring is $\mathbb Z_5$ with uniformizer $5$. In both maps $1+i$ has unit image and $(1+i)/5$ has order $-1$. Thus the integrality of our element depends on the chosen place, even though its global field and rational coordinates stay the same. [Gaussian splitting and local-field references](../sources/SOURCES.md#ch06-local-integers-sources)

## The selected completion and its two integer tests

Let $L/K$ be an extension of number fields. Choose a nonzero prime $v$ of $\mathcal O_K$ and a nonzero prime $w$ of $\mathcal O_L$ above it. Write $F=K_v$, $E=L_w$ and $j_w:L\to E$ for the dense map. Use the continuous embedding $F\to E$ agreeing with the given maps on $K$. We inherit its finite degree and the valuation identity
$$
\operatorname{ord}_w(a)=e(w/v)\operatorname{ord}_v(a) \qquad (a\in F^\times).
$$
The orders assign $1$ to their respective uniformizers. For example the absolute value $q_w^{-\operatorname{ord}_w(x)}$, with residue cardinality $q_w$, gives the upper topology and unit ball. The lower absolute value need only give the same comparisons on restriction. The positive exponent relation is what we use. [Completion embeddings and valuation normalization](05-the-square-root-barrier-core-gm.md#53117-finite-place-completion-embeddings-and-tensor-norm-transport)

Write $A=\mathcal O_v=\{a\in F:\operatorname{ord}_v(a)\ge0\}$ and $B=\mathcal O_w=\{x\in E:\operatorname{ord}_w(x)\ge0\}$. The valuation identity embeds $A$ in $B$. Write $C$ for the integral closure of $A$ **in $E$**, the set of elements satisfying a monic polynomial in $A[T]$. In A2, both the adic integer ring and the valuative-relation integer ring are realized inside the completed field. The bridge **mem_valuationInteger_iff** identifies membership through the common inequality that the multiplicatively written value is at most $1$.

**Theorem.** With these maps and the completed valuation topologies,
$$
\overline{j_w(\mathcal O_L)}=B=C\quad\text{inside }E.
$$
The equality with $C$ describes exactly which completed elements are integral over $A$. For the special case with bottom field $\mathbb Q_p$, [§18.3.9, Lemma A](18-auditing-the-published-layer-case-studies.md#1839-counting-the-local-degree-closed-balls-integral-approximation-and-the-power-kernel) gives a separate proof using the spectral value of the minimal polynomial. Here the proof follows the closure argument through the selected prime for a general number-field base.

**Lemma 1 (integral approximants at one place).** For $x\in B$ and any $n\ge1$ there exists $r\in\mathcal O_L$ such that $\operatorname{ord}_w(x-j_w(r))\ge n$.

**Proof.** By density of $L$ in $E$ choose $k\in L$ with $\operatorname{ord}_w(x-j_w(k))\ge n$. Both $x$ and the error have nonnegative order, so $k$ is in the valuation ring of $L$ at $w$, namely $(\mathcal O_L)_w$. Write $k=a/s$ with $a,s\in\mathcal O_L$ and $s\notin w$. The radical of $w^n$ is $w$, so any maximal ideal containing $w^n$ is $w$. Therefore $(s)+w^n=\mathcal O_L$. Choose $t\in\mathcal O_L$ with $1-st\in w^n$. Then $r=at$ satisfies
$$
k-r=\frac{a}{s}(1-st),\qquad \operatorname{ord}_w(k-r)\ge n.
$$
The valuation on $E$ restricts to the original one on $L$, so the ultrametric inequality gives the required precision. The image of $\mathcal O_L$ lies in $B$ by the definition of the prime valuation. The ball $B$ is closed, hence this also proves the first equality. In the archive the two simultaneous strict bounds on the first error keep the first approximant inside the valuation ring and inside the requested neighbourhood. The unit-denominator step then comes from **exists_valuation_sub_lt_of_integer**. $\square$

**Lemma 2 (coefficient transport and the valuation test).** The image $j_w(\mathcal O_L)$ lies in $C$, and $C\subseteq B$.

**Proof.** For $r\in\mathcal O_L$ choose a monic $f\in\mathbb Z[T]$ with $f(r)=0$. Map the coefficients by $\mathbb Z\to A$ and the root by $j_w$. The two coefficient maps to $E$ agree on the integers because they are unital, so the resulting monic equation vanishes at $j_w(r)$. This is **isIntegral_algebraMap_ringOfIntegers**. On the global field $L$, integrality over $\mathcal O_K$ is equivalent to membership in $\mathcal O_L$: one direction uses $\mathbb Z\subseteq\mathcal O_K$ and the other uses transitivity of integrality over $\mathbb Z$. The local map $\mathcal O_K\to A$ also sends any such global equation to a local equation.

For $x\in C$, suppose $\operatorname{ord}_w(x)<0$ and let
$$
x^d+\sum_{j=0}^{d-1}a_jx^j=0,\qquad a_j\in A.
$$
All coefficients have nonnegative order in $E$. Each lower term has order strictly greater than $d\operatorname{ord}_w(x)$, the order of the leading term. A sum with just one term of least order has that same finite order, contradicting the equation. This is the valuation-ring integrally closed argument used in **mem_integer_of_isIntegral**, after extending coefficients to the upper valuation ring. The same argument inside $F$ gives that $A$ is integrally closed in its fraction field. $\square$

**Lemma 3 (the integral closure is closed).** The set $C$ is compact in $E$, hence closed.

**Proof.** The complete DVR $A$ has finite residue field. Its compactness follows from the finite residue quotient at each depth: if $\varpi$ is a uniformizer, the successive quotients $\varpi^j A/\varpi^{j+1}A$ are copies of $A/\varpi A$ by multiplication by $\varpi^j$. Thus finitely many cosets of $\varpi^n A$ cover $A$ at each depth $n$. This is total boundedness in the valuation metric, and $A$ is complete as a closed ball in $F$. Equivalently one can use the established [compact-ball theorem](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology).

For the direction of the finite-place compactness call and the separate DVR instance on the same completion in its valuative-relation presentation, see [the compactness companion](06-compact-valuation-rings-force-discreteness.md#where-the-local-integer-closure-uses-compactness).

Use finite normalization in its classical form: the integral closure of a Noetherian integrally closed domain in a finite separable extension of its fraction field is finite as a module over the domain. Here $A$ is a DVR with fraction field $F$, and $E/F$ is finite and separable, since it is of characteristic zero. This theorem gives $A$-module generators $c_1,\ldots,c_m$ of $C$. The finite-normalization theorem uses a trace-dual lattice to bound this module before invoking Noetherianity. It applies to the algebraically defined $C$ at this step, independently of the equality being proved. [The finite-normalization input in the book](12-normalized-cover-charts-and-localization.md#the-finite-fraction-field-and-smoothness-assertions) · [Milne, Proposition 2.29](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

Equip $A$ with the subspace topology from $F$. The inclusion $A\to E$ is continuous as a composition through $F$. Consequently $(a,z)\mapsto az$ is continuous as a map $A\times E\to E$, by continuity of multiplication in $E$. This is **continuousSMul_integer**. Now
$$
g:A^m\longrightarrow E,\qquad g(a_1,\ldots,a_m)=\sum_{i=1}^m a_i c_i
$$
is continuous by the coordinate projections, scalar multiplication and finite addition. Its image is exactly $C$ by generation and the $A$-module property. The domain is a finite product of compact spaces and the target is Hausdorff, so $C$ is compact and closed in $E$. This is the proof of **isClosed_integralClosure**. $\square$

**Proof of the theorem.** Lemma 2 gives $j_w(\mathcal O_L)\subseteq C\subseteq B$. Since $C$ is closed by Lemma 3, it contains the closure of $j_w(\mathcal O_L)$. Lemma 1 identifies that closure with $B$. Thus $B=C$, and the identity on the underlying elements gives the identification as $A$-algebras. In **isIntegral_of_mem_integer**, the source switches to the adic-integer description to invoke density, then uses **closure_minimal** with exactly this subset and closedness. The proof uses the closed *set* of integral elements, with no need for a single polynomial to annihilate every approximant. $\square$

## Which assumptions make the limit argument work?

**Replacing the completed coefficient ring.** In the actual $3$-adic Gaussian completion the same sequence $z_n$ consists of elements integral over $\mathbb Z$ and converges to $x_3$. The element $x_3$ is the image of a global algebraic number of norm $2/25$. If a monic polynomial in $\mathbb Z[T]$ vanished at $x_3$, it would vanish already in $\mathbb Q(i)$ by injectivity and its norm would be an algebraic integer in $\mathbb Q$, hence an integer. Thus the integral closure of $\mathbb Z$ in $\mathbb Q_3(I)$ is not a closed subset of that field. The fields, embedding, upper topology and local degree are those of the finite example. What has changed is the coefficient ring.

**Removing the compatible Hausdorff target topology.** Keep the fields $\mathbb Q_3\subset\mathbb Q_3(I)$ and their valuation rings as algebraic objects. Put the indiscrete topology on the upper field, leaving the lower field and its coefficient ring with their usual topology. The embedding, scalar multiplication and ring operations into the upper field are continuous, and valuation-theoretic finiteness and all monic equations are unchanged. The integral closure still contains $0$ and excludes $1/3$ by the valuation test. In the indiscrete topology that nonempty proper subset is compact but its closure is the whole upper field. This isolates the target separation step. For any Hausdorff topology with the required continuous scalar action and addition, the compact-image proof would still give closedness.

**Removing finite local degree in the valued-field statement.** Let $F=\mathbb Q_3$, and in a fixed algebraic closure let $F_j/F$ be the unramified extension of degree $2^j$ for $j\ge1$, nested by the residue-field correspondence. Let $E$ be the completion of their union in the extending valuation. Each $F_j$ has uniformizer $3$. The union has value group $\mathbb Z$ in additive notation and completion retains this group: a nonzero element is approximated with error of strictly larger order and has the order of that approximant. Thus $E$ is a complete discretely valued field of characteristic zero with compatible Hausdorff topology, and the embedded lower coefficient ring $\mathbb Z_3$ is compact.

For each $j$, choose a generator of the multiplicative group of the residue field of $F_j$, and let $b_j$ be its Teichmüller lift, the unique root of $T^{3^{2^j}-1}-1$ with that residue. Hensel's lemma applies since the exponent is prime to $3$. The sequence
$$
s_N=\sum_{j=1}^{N}3^{j-1}b_j
$$
consists of elements integral over $\mathbb Z_3$ and converges to an element $s$ of the upper valuation ring. For example each $s_N$ lies in the integer ring of the finite unramified field $F_N$, which is integral over $\mathbb Z_3$ by the previously proved spectral unit-ball criterion.

If $s$ were algebraic over $F$, the finite extension $M=F(s)$ inside $E$ would be complete in its inherited topology and have finite residue field, by the finite local extension theorem. Its nonzero values are integers and it contains $3$, so $3$ is a uniformizer. Reduction of $s$ gives the residue of $b_1$ in the residue field of $M$. Hensel lifting in $M$ recovers $b_1$, because the simple root with that residue is unique also in $E$. Now $(s-b_1)/3$ belongs to the valuation ring of $M$ and reduces to the residue of $b_2$. Repeating the argument would put every residue of $b_j$ in the residue field of $M$. Each such residue generates a subfield of degree $2^j$ over $\mathbb F_3$, impossible for a fixed finite residue field. This proves that $s$ is transcendental over $F$. The integral closure is consequently not closed in $E$, and the upper valuation ring contains an element that is not integral over $\mathbb Z_3$.

This last example concerns the local theorem after allowing infinite degree. It retains the complete discrete valuation, continuous compatible embedding, characteristic zero, compact lower integers and actual convergent integral approximants. The upper residue field is infinite and the upper field is no longer a completion of a number field. Indeed keeping the original number-field setup would force finite local degree. [Unramified extensions](https://www.jmilne.org/math/CourseNotes/ANT.pdf) · [Finite extensions in the inherited valuation topology](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology)

## The input to the integral trace

Take $y\in B$ and use $B=C$ to obtain a monic equation over $A$. The field trace $\operatorname{Tr}_{E/F}(y)$ is integral over $A$: in a splitting field it is the sum of the $F$-conjugates of $y$ with their multiplicities, each satisfying the same monic equation over $A$. Integral elements form a subring. The trace belongs to $F$, so integral closedness of the lower valuation ring gives $\operatorname{Tr}_{E/F}(y)\in A$. For our element $(1+i)/5$ the trace is $2/5$ at $3$ and $2$. The ordinary trace has no degree denominator. For instance in the unramified quadratic extension of $\mathbb Q_2$ generated by a root $\omega$ of $T^2+T+1$, the integral element $\omega$ has trace $-1$, so its trace divided by the degree is $-1/2$.

In **trace_mem_adicCompletionIntegers**, the argument starts with membership in the upper *adic* integer ring, applies **mem_valuationInteger_iff** backwards and **isIntegral_of_mem_integer** forwards, and invokes **Algebra.isIntegral_trace**. The lower integrally closed valuation ring absorbs the trace, and the same membership equivalence goes forwards at $v$. In **localCoord_mem** this is applied to each already-integral product of the local entry and its trace-dual factor. The sum and the restricted-product use are in the [finite adèle companion](11-finite-adele-tensor-base-change.md#trace-dual-coordinates-and-their-finite-exceptions).

**Reading status.** The six main declarations, the integral-closure instance and the indicated trace call are [Lean, read] at the author’s local proof-body level. The general library finite-normalization and compactness supplies retain their named scope. The classical calculations and deletion controls are the book’s own exposition. [Pinned declaration ledger and reading boundaries](../sources/SOURCES.md#ch06-local-integers-sources) · [Contributions](../CONTRIBUTIONS.md#chapter-6-local-integers-and-closed-integral-closure-2026-12-07)
