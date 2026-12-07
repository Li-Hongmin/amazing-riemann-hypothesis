# Noetherian rings, surjective endomorphisms and polynomial presentations

A symmetric polynomial over $\mathbb Q$ in two variables can be written in the first two power sums. If a subsequent calculation asks for the coefficient of the second power sum, it also needs to know that every such expression gives the same coefficient. The archive uses these two facts at different steps. A weighted Schur calculation asks for an expression of a prescribed degree. A remainder calculation compares the coefficients obtained from two decompositions of the same input. The existence theorem answers the first question, and injectivity answers the second. [Chapter 13 outline](../notes/outline.md#chapter-13-noetherian-endomorphisms-and-finite-symmetric-presentations) · [Declaration map](../sources/noetherian-endomorphisms-source-map.md)

## A coefficient in two variables

Let $x,y$ be indeterminates. Put $p_1=x+y$ and $p_2=x^2+y^2$. Expanding the square gives $xy=(p_1^2-p_2)/2$. In a separate polynomial ring with symbols $u_0,u_1$, the polynomial $(u_0^2-u_1)/2$ therefore represents $xy$. Its coefficient of the monomial $u_1$ is $-1/2$. Another expression for $xy$ could change this coefficient only if the difference between the expressions were a nonzero polynomial relation between $p_1$ and $p_2$. We will rule out such relations for the first $N$ power sums in $N$ variables.

## The ascending chain of kernels

All rings in the argument are commutative with identity, and ring maps preserve the identity. A ring is **Noetherian** if every ideal is finitely generated. If $I_0\subseteq I_1\subseteq\cdots$ is an increasing chain of ideals, its union is an ideal. A finite generating set for the union lies together in some $I_m$, so the entire union equals $I_m$. For the zero ideal one can take $m=0$. Thus there is a single index $m$ for which $I_n=I_m$ for all $n\ge m$. This is the ascending chain condition.

Chapter 10's [Krull–Schmidt and Fitting companion](10-finite-length-decomposition.md) gives the invertibility test for **linear** endomorphisms of finite-length modules. To see the difference in hypotheses, view a ring $R$ as a module over itself with its usual multiplication. A ring endomorphism $f$ satisfies $f(ra)=f(r)f(a)$. Linearity for the usual scalar action would require $f(ra)=rf(a)$, and taking $a=1$ would force $f(r)=r$ for all $r$. Even the substitution $t\mapsto t+1$ in $\mathbb Q[t]$ changes the scalar $t$ and fails this test. Moreover, for $N\ge 1$ the ring $\mathbb Q[t_1,\ldots,t_N]$ has the strictly descending chain $(t_1)\supsetneq(t_1^2)\supsetneq\cdots$, by comparison of monomials. It is non-Artinian, and its module over itself has infinite length. Here the ideals of the ring and their ascending chain condition supply the proof.

**Lemma 1 (the kernels of the iterates).** Let $f:R\to R$ be a ring endomorphism. Write $f^0=\operatorname{id}_R$ and $f^{n+1}=f\circ f^n$. Then $K_n=\ker f^n$ is an ideal of the same ring $R$ for every $n$, and $K_m\subseteq K_n$ whenever $m\le n$.

**Proof.** An iterate is a ring map. Its zero fiber is closed under subtraction and under multiplication by arbitrary elements of $R$, since $f^n(ra)=f^n(r)f^n(a)$. If $f^m(a)=0$ and $m\le n$, apply $f^{n-m}$ to that equality. Every iterate sends zero to zero, so $f^n(a)=0$. $\square$

**Theorem 2 (surjective endomorphisms).** Every surjective ring endomorphism of a Noetherian ring is an automorphism.

**Proof.** Apply the ascending chain condition to the ideals in Lemma 1. Choose $m$ with $K_n=K_m$ for every $n\ge m$, so in particular $K_{m+1}=K_m$. Each iterate of $f$ is surjective, by composition, including $f^0$. Given $a\in\ker f$, take an actual $b\in R$ with $f^m(b)=a$. Then $f^{m+1}(b)=f(a)=0$, so $b\in K_{m+1}=K_m$. Hence $a=f^m(b)=0$. If $f(x)=f(y)$, applying this conclusion to $x-y$ gives $x=y$. The inverse function of the resulting bijection preserves sums, products and $1$, as is seen by applying $f$ to these identities. $\square$ [The Stacks Project, printed p. 65, Lemma 31.10](https://stacks.math.columbia.edu/download/algebra.pdf#nameddest=06RN)

The stabilization index belongs to the entire chain of ideals. The element $b$ is then chosen using surjectivity at that index. In A2, <code>Flag.injective_of_surjective_endo</code> builds the chain as an order-preserving map from $\mathbb N$ to the ideal lattice. The ideals are submodules of $R$ with its usual scalar action, so Mathlib's <code>monotone_stabilizes_iff_noetherian</code> applies to the chain. Its application places no $R$-linearity requirement on $f$. The equality of consecutive kernels is used on the chosen preimage just as in the hand proof. [A2 and Mathlib line ranges](../sources/noetherian-endomorphisms-source-map.md#the-ring-theorem)

## Comparing polynomial presentations

Fix a Noetherian coefficient ring $A$ and two polynomial rings $U=A[u_1,\ldots,u_r]$ and $E=A[v_1,\ldots,v_s]$ with finite variable sets. Suppose we have a surjective $A$-algebra map $\pi:U\to B$ and an isomorphism $e:E\to B$. Assume also that an $A$-algebra isomorphism $j:U\to E$ is given. For example, a bijection of variable sets gives $j$ by renaming. The two lists of elements in $B$ are two proposed presentations of the same algebra.

**Corollary 3 (transport through a known presentation).** The map $\pi$ is an isomorphism.

**Proof.** Hilbert's basis theorem makes $U$ Noetherian. The composite $j^{-1}\circ e^{-1}\circ\pi$ goes from $U$ to $U$ and is surjective. By Theorem 2 it is injective. If $\pi(F)=\pi(G)$, composing the equality with $j^{-1}\circ e^{-1}$ shows that this endomorphism identifies $F$ and $G$, so $F=G$. Thus $\pi$ is bijective. $\square$ [The Stacks Project, printed p. 63, Lemma 31.1](https://stacks.math.columbia.edu/download/algebra.pdf#nameddest=00FN)

More generally, suppose $U\to E$ and $E\to U$ are specified by polynomial substitutions and are both surjective. Their composite on $U$ is a surjective endomorphism. It is injective, which forces the first substitution to be injective. That substitution is now an isomorphism, and the second is the composite followed on the right by its inverse, so the second is also an isomorphism. Their composite can be an automorphism other than the identity. Merely choosing lifts of the generators in two quotient presentations gives no such conclusion. In the case of Corollary 3 the inverse of $e$ is already a map on all of $B$. It is available before there is any inverse of $\pi$.

## The finite power-sum presentation over the rationals

Fix $N\ge 0$. Use $B_N=\mathbb Q[x_0,\ldots,x_{N-1}]^{\mathfrak S_N}$ for the subalgebra of polynomials fixed by permutations of the $x_i$. Write $e_j$ for the elementary symmetric polynomial of degree $j$, with $e_0=1$, and $p_j=\sum_{i=0}^{N-1}x_i^j$ for $j\ge 1$. In the two formal polynomial rings
$$
U_N=\mathbb Q[u_0,\ldots,u_{N-1}],\qquad
E_N=\mathbb Q[v_0,\ldots,v_{N-1}],
$$
let $\pi_N(u_i)=p_{i+1}$ and $\epsilon_N(v_i)=e_{i+1}$. These substitutions fix rational coefficients. In particular $u_0$ names $p_1$, $u_1$ names $p_2$ when $N\ge 2$, and $u_{N-1}$ names $p_N$ when $N\ge 1$. The elementary presentation has the same indexing shift. For $N=0$ the three algebras are $\mathbb Q$ and the maps are the identity.

**Theorem 4 (existence and uniqueness).** Every element of $B_N$ is $S(p_1,\ldots,p_N)$ for a unique $S\in U_N$.

**Proof.** The [elementary symmetric polynomial theorem](13-conjugation-invariants-of-one-matrix.md#lemmas-for-restriction) makes $\epsilon_N$ an isomorphism. Define $T_0=1$ and, for $1\le k\le N$, set
$$
T_k=\frac{1}{k}\sum_{j=1}^k(-1)^{j-1}T_{k-j}u_{j-1}\in U_N.
$$
The [undivided Newton identities](13-conjugation-invariants-of-one-matrix.md#newton-relations-and-boundary-checks) give $\pi_N(T_k)=e_k$ by induction. At each step the coefficient $1/k$ lies in $\mathbb Q$, and the largest power-sum degree used is $k\le N$. For $P\in B_N$, take its elementary coordinate polynomial $H=\epsilon_N^{-1}(P)$. Substituting $v_{k-1}\mapsto T_k$ into $H$ produces a preimage $S$ of $P$ under $\pi_N$. This proves surjectivity.

Let $j:U_N\to E_N$ be the renaming $u_i\mapsto v_i$. Corollary 3 applies via the surjective endomorphism $j^{-1}\circ\epsilon_N^{-1}\circ\pi_N$. It first substitutes the power sums in the $x_i$, reads the result in the elementary coordinates, and renames those coordinates back to the original polynomial ring. In particular if two candidate preimages evaluate to $P$, their difference maps to zero under that endomorphism and therefore vanishes in $U_N$. $\square$

A2 uses the same type <code>MvPolynomial (Fin N) ℚ</code> for the formal domain, the elementary coordinate ring and the ambient polynomial ring in the $x_i$. The three names above keep their roles visible. The definition <code>powerSumHom N</code> sends <code>X i</code> to <code>psum (Fin N) ℚ (i.val + 1)</code>, with $i=0,\ldots,N-1$. The range proof first puts $p_j$ in the range by evaluating the variable with index $j-1$, then puts $e_k$ in the range by Newton and rational division. Symmetry permits the map to land in <code>symmetricSubalgebra (Fin N) ℚ</code>. This is the map <code>π</code> of the proof, with that smaller codomain. The inverse of <code>esymmAlgEquiv</code> takes it back to the polynomial type. The variable renaming $j$ is implicit because the two formal coordinate rings already have the same Lean type. Injectivity of the resulting endomorphism gives injectivity of <code>powerSumHom N</code> into the ambient polynomial ring. The comparison in the smaller codomain uses equality of the underlying polynomials. [Production bodies and their direct supplies](../sources/noetherian-endomorphisms-source-map.md#the-finite-power-sum-presentation)

The field matters at the existence step. The characteristic-$p$ example in the [one-matrix chapter](13-conjugation-invariants-of-one-matrix.md#newton-relations-and-boundary-checks) already shows that elementary generators can survive where power sums fail to distinguish points. The ring theorem still applies to surjective endomorphisms over a field of characteristic $p$. That example loses surjectivity of the power-sum presentation.

## Two substitutions by hand

The Newton formulas used below come from the one-matrix companion. Here we apply them in both directions and follow an entire polynomial through the two presentations. Write $a:U_N\to E_N$ for $\epsilon_N^{-1}\circ\pi_N$ and $b:E_N\to U_N$ for $v_{k-1}\mapsto T_k$. The construction gives $\pi_N\circ b=\epsilon_N$, hence $a\circ b=\operatorname{id}_{E_N}$. By Theorem 4, $a$ is injective, so $b\circ a=\operatorname{id}_{U_N}$ as well. The following calculations check both identities directly on generators.

**Two variables.** With $e_1=x+y$ and $e_2=xy$, we have $p_1=e_1$ and $p_2=e_1^2-2e_2$. Thus
$$
a(u_0)=v_0,\quad a(u_1)=v_0^2-2v_1,\qquad
b(v_0)=u_0,\quad b(v_1)=(u_0^2-u_1)/2.
$$
Both composites fix their index-zero generator. For the second generator the two substitutions give
$$
b(a(u_1))=u_0^2-2(u_0^2-u_1)/2=u_1,\qquad
a(b(v_1))=(v_0^2-(v_0^2-2v_1))/2=v_1.
$$
Take $P=e_1^2+3e_2=x^2+5xy+y^2$. Its elementary coordinate polynomial is $H=v_0^2+3v_1$. Substitution gives $S=b(H)=(5u_0^2-3u_1)/2$. Applying $a$ gives $(5v_0^2-3(v_0^2-2v_1))/2=H$. Evaluating in $x,y$ gives $(5(x+y)^2-3(x^2+y^2))/2=x^2+5xy+y^2$. Theorem 4 makes $-3/2$ the coefficient of $u_1$ in every preimage of this $P$.

**Three variables.** For $x,y,z$, the additional pair of formulas is $p_3=e_1^3-3e_1e_2+3e_3$ and $e_3=(p_1^3-3p_1p_2+2p_3)/6$. Keep the first two substitution rules and adjoin
$$
a(u_2)=v_0^3-3v_0v_1+3v_2,\qquad
b(v_2)=(u_0^3-3u_0u_1+2u_2)/6.
$$
The first two generators return by the two-variable computation. For the third,
$$
\begin{aligned}
b(a(u_2))&=u_0^3-\tfrac32 u_0(u_0^2-u_1)
               +\tfrac12(u_0^3-3u_0u_1+2u_2)=u_2,\\
a(b(v_2))&=\tfrac16\big(v_0^3-3v_0(v_0^2-2v_1)
                         +2(v_0^3-3v_0v_1+3v_2)\big)=v_2.
\end{aligned}
$$
Take $P=e_1e_2+2e_3$, so $H=v_0v_1+2v_2$. The power-sum coordinate polynomial is
$$
S=b(H)=\frac{u_0(u_0^2-u_1)}2+\frac{u_0^3-3u_0u_1+2u_2}3
     =\frac{5u_0^3-9u_0u_1+4u_2}{6}.
$$
In $a(S)$ the numerator is $5v_0^3-9v_0(v_0^2-2v_1)+4(v_0^3-3v_0v_1+3v_2)=6v_0v_1+12v_2$, recovering $H$. For a direct check in the original variables, $p_1^3$ has coefficient $1$ on each cube, $3$ on each of the six monomials $x^2y,x^2z,y^2x,y^2z,z^2x,z^2y$, and $6$ on $xyz$. The product $p_1p_2$ has coefficient $1$ on every cube and on those six mixed monomials, and zero on $xyz$. The polynomial $p_3$ consists of the three cubes. Hence $S(p_1,p_2,p_3)$ has cube coefficients zero, the six mixed coefficients $1$, and coefficient $5$ on $xyz$. This is exactly $e_1e_2+2e_3$. In particular the coefficient of $u_2$ is uniquely $2/3$.

## Where the two facts are used

**A homogeneous preimage.** Give $u_i$ weight $i+1$ and each $x_i$ degree one. Each monomial $\prod_i u_i^{a_i}$ of weight $\sum_i(i+1)a_i$ maps to a homogeneous polynomial of that ordinary degree. If $P$ is symmetric and homogeneous of degree $d$, take a preimage $S$ by existence and split it into its finitely many weight components. Applying ordinary degree-$d$ projection to $\pi_N(S)=P$ gives $\pi_N(S_d)=P$. A2's <code>SchWeightedPreimage.proof</code> performs this projection using its weight-to-degree supplier. Theorem 4 then gives uniqueness of that homogeneous preimage. For instance every term in the two-variable $S$ above has weight two, and every term in the three-variable $S$ has weight three. [Weighted producer and consumer](../sources/noetherian-endomorphisms-source-map.md#the-weighted-preimage-and-the-remainder)

**Independence of the remainder.** In <code>RestTermWellDefined.proof</code>, fix the same input $F$, the same $k$ with $1\le k\le N$, a block $\tau$ and a test polynomial $G$ of degree $k-1$. The two input decompositions $Q,Q'$ give polynomial representatives $P,P'$ for the same divided difference of $GF$. They agree in the fraction ring and hence in the root polynomial ring by injectivity of its fraction-ring map. Their restrictions to the fixed block agree as well. The two preimages $S,S'$ under <code>powerSumHom N</code> now have the same image, so $S=S'$. The coefficient at the monomial $u_{k-1}$ is therefore the same. The single normalization $c$ provided by <code>LemmaA</code> for the chosen block count and rank multiplies this coefficient, and the definition of the remainder multiplies once more by $k$. This gives the same rational remainder for both decompositions. The assertion compares those coefficient outputs for the specified $G$ and block. [Fixed input and exact calls](../sources/noetherian-endomorphisms-source-map.md#the-weighted-preimage-and-the-remainder)

## What changes when a hypothesis is dropped

**A surjection with growing kernels.** In $R=\mathbb Q[t_0,t_1,\ldots]$ define the left shift $L$ by $t_0\mapsto0$ and $t_{i+1}\mapsto t_i$. Every polynomial has finite support in the variables, so substituting defines a ring endomorphism. A polynomial has a preimage by raising all its variable indices by one. The shift kills the nonzero $t_0$. In fact $L^m$ kills the variables $t_0,\ldots,t_{m-1}$ and renames the remaining variables bijectively onto $t_0,t_1,\ldots$. Evaluating the first $m$ variables at zero has kernel $(t_0,\ldots,t_{m-1})$, since the discarded monomials are exactly those divisible by one of them. The subsequent renaming is an isomorphism, so this ideal is exactly $\ker L^m$, with $(0)$ at $m=0$. The element $t_m$ belongs to $\ker L^{m+1}$ and has image $t_0$ under $L^m$. Every step is strict, exhibiting the failure of the Noetherian hypothesis. For the fixed element $t_0\in\ker L$, its lift $t_m$ at every level is precisely a witness to failure of the kernel cancellation.

**The opposite implication for modules.** The $\mathbb Z$-module $\mathbb Z$ is Noetherian because every subgroup is cyclic. Multiplication by $2$ is an injective $\mathbb Z$-linear map with image $2\mathbb Z$, which omits $1$. Its successive images are $2^m\mathbb Z$ and strictly descend. This shows where the descending chain condition enters the finite-length statement in Chapter 10.

**Finite rank and stable degree.** Theorem 4 fixes $N$ and proves uniqueness in all degrees in the polynomial ring on $u_0,\ldots,u_{N-1}$. In the [stable symmetric-function construction](13-frobenius-characteristic.md), one fixes an ordinary homogeneous degree $d$ and then specializes to $N$ variables. For $N\ge d$ this is an isomorphism on the degree-$d$ piece: the monomial symmetric basis is indexed by partitions of $d$, and each has length at most $d$. Specialization retains precisely the orbit sums whose partitions have length at most $N$. For any fixed $N$ the stable $e_{N+1}$ has zero specialization, yet is nonzero in $N+1$ variables. Thus the degreewise bound allows $N$ to grow with $d$. It gives no single finite rank detecting the entire stable ring.

## Sources and verification

The ring theorem and finite-presentation argument above are classical hand proofs [Expository]. The [source map](../sources/noetherian-endomorphisms-source-map.md) records [Lean, read] for the specified production bodies and direct calls, [Lean] for inherited interfaces, [Paper] for the consulted classical pages, and [Open] for fresh kernel replay and reachability from <code>Main</code> at this reading boundary. The exact rational computations in the two examples can be checked independently of Lean. [Source register](../sources/SOURCES.md#ch13-noetherian-endomorphisms-sources)
