# Newton slope factorization and single-segment irreducibility

## Motivation

A Newton polygon gives the valuations of the roots of a polynomial in a splitting field, with multiplicity. Suppose the polygon has two slopes. Can we separate the roots of one valuation from the roots of the other by factoring over the original field? Over a complete discretely valued field of characteristic zero, the answer is yes. The reason is that conjugation preserves valuation and permutes the roots of each valuation with their multiplicities. The resulting factors also give a way to see what a single segment can force about irreducibility. [Last dominant coefficients and roots in a closed ball](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md#remarks)

## Two hand calculations [Expository]

**Two slopes over $\mathbb Q_3$.** Normalize $v_3(3)=1$. Expanding the product gives
$$
(X^2-3)(X-3)=X^3-3X^2-3X+9.
$$
The coefficient points in increasing degree are $(0,2),(1,1),(2,1),(3,0)$. The segment from $(0,2)$ to $(1,1)$ has slope $-1$. The segment from $(1,1)$ to $(3,0)$ has slope $-1/2$, and its height at $2$ is $1/2<1$. Thus the two segments form the lower boundary. Their horizontal lengths are $1$ and $2$. The root $3$ has valuation $1$, and a root $\alpha$ of $X^2-3$ has $2v_3(\alpha)=v_3(3)=1$ in a splitting field. The two roots of $X^2-3$ therefore both have valuation $1/2$. The slope factors in order are $X-3$ and $X^2-3$. Modulo $3$ they give $X$ and $X^2$, which share the factor $X$.

**One slope over $\mathbb Q_3$.** Set $F=X^3-3^2$. Only the endpoints $(0,2)$ and $(3,0)$ occur, since the intermediate coefficients are zero. The slope is $-2/3$. Every root has valuation $2/3$, also seen directly from $\alpha^3=9$. In any proper factorization over $\mathbb Q_3$ one could choose a monic factor of degree $1$ or $2$. Its nonzero constant term would be, up to sign, the product of that many roots, so its valuation would be $2/3$ or $4/3$. Both values lie outside $v_3(\mathbb Q_3^\times)=\mathbb Z$. Hence $F$ is irreducible. The unshifted Eisenstein test at $3$ fails because $9$ is divisible by $3^2$. [Eisenstein irreducibility and shifted polynomials](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md)

## Definitions and the root-value input

Let $K$ be a field of characteristic zero with an additive discrete valuation $v$ normalized by $v(K^\times)=\mathbb Z$ and $v(0)=+\infty$. Fix $0<c<1$ and set $|a|=c^{v(a)}$ for $a\ne0$, with $|0|=0$. Assume $K$ is complete for this absolute value. Its valuation ring is $\mathcal O_K=\{a:v(a)\ge0\}$. A uniformizer is an element $\pi$ of valuation $1$.

Let $f=\sum_{j=0}^n a_jX^j\in K[X]$ be monic with $a_0\ne0$. For $n>0$ its Newton polygon is the lower convex boundary of the finite points $(j,v(a_j))$ with $a_j\ne0$, from $(0,v(a_0))$ to $(n,0)$. We take maximal straight segments as edges. For an edge of slope $s$, write $m_s$ for its horizontal length, a positive integer. For $f=1$ the polygon has no edges. In an extension carrying $|\cdot|_L$, write $v_L(x)=\log|x|_L/\log c$ for $x\ne0$ and $v_L(0)=+\infty$. This normalization gives $v_L|_K=v$. If the extension is discretely valued, its own uniformizer can have fractional value in this normalization.

**Root-value dictionary (from the preceding companion).** In a nonarchimedean extension where $f$ splits and the absolute value restricts to the given one on $K$, there are exactly $m_s$ roots of valuation $-s$, counted with multiplicity, for each slope $s$. These account for all roots. The abscissa here is $j$, so the minus sign converts the edge slope to an additive root valuation. We use the existing dictionary with logarithms to the common base set by $c$. [The slope dictionary](NONARCHIMEDEAN_CLOSED_BALL_ROOT_COUNT_TEXTBOOK_EN.md#remarks)

## Lemmas for descent

**Lemma 1 (valuation under conjugation) [Expository].** If $L/K$ is a finite field extension, each $K$-automorphism of $L$ preserves the extension $v_L$ of $v$.

*Proof.* Use the classical finite-extension theorem in its absolute-value form. If the base field is complete for a nontrivial real-valued nonarchimedean absolute value and the extension is finite, there is a unique absolute value on the extension restricting exactly to the given one. Here $|\pi|=c$ makes the base absolute value nontrivial, and completeness is a hypothesis. The extension theorem used in Chapter 11 is independent of slope factorization. In the complete DVR formulation, its formula is $|x|_L=|N_{L/K}(x)|^{1/[L:K]}$. [Finite-extension norm in Chapter 11](11-the-window-bound-vwin.md#114321-why-finite-extensions-are-local-fields-in-the-same-valuation-topology) · [Sutherland, Lecture 10, Theorem 10.4](https://math.mit.edu/classes/18.785/2021fa/LectureNotes10.pdf#page=1)

For $\sigma\in\operatorname{Aut}_K(L)$, the function $x\mapsto|\sigma(x)|_L$ is an absolute value because $\sigma$ is a field automorphism. It restricts to $|\cdot|$ because $\sigma$ fixes every element of $K$. Uniqueness gives $|\sigma(x)|_L=|x|_L$ for every $x$. Taking logarithms off zero and using $\sigma(0)=0$ proves the assertion.

**Lemma 2 (descent of a root group) [Expository].** Suppose $L/K$ is finite Galois and $f$ splits in $L$. For a real number $t$, the monic product over all roots of valuation $t$, with their multiplicities in $f$, has coefficients in $K$.

*Proof.* Identify $K$ with its image in $L$. If a root $\alpha$ has multiplicity $e$, write $f=(X-\alpha)^e q$ in $L[X]$ with $q(\alpha)\ne0$. Apply $\sigma\in\operatorname{Gal}(L/K)$ to the coefficients. Since $\sigma$ fixes $f$, this gives $f=(X-\sigma(\alpha))^e\sigma(q)$, where $\sigma(q)(\sigma(\alpha))=\sigma(q(\alpha))\ne0$. Thus $\sigma(\alpha)$ has the same multiplicity. By Lemma 1 it also has the same valuation. The inverse automorphism gives a bijection of the root multiset with valuation $t$ onto itself. Therefore each $\sigma$ fixes the monic product
$$
G_t=\prod_{\alpha:\,v_L(\alpha)=t}(X-\alpha)^{e_\alpha},
$$
where $\alpha$ runs through the distinct roots and $e_\alpha$ denotes its multiplicity in $f$. This applies also to an empty group, with product $1$. If $b_j$ is the coefficient of $X^j$ in $G_t$, coefficientwise invariance gives $\sigma(b_j)=b_j$ for every $\sigma$. The fixed-field theorem for the finite Galois extension gives $L^{\operatorname{Gal}(L/K)}=K$, so every $b_j$ lies in $K$. Consequently there is a unique polynomial in $K[X]$ with image $G_t$ in $L[X]$, since inclusion of coefficients is injective.

## Factorization and irreducibility

**Theorem (Newton slope factorization) [Expository].** Under the stated assumptions there is a unique family of monic factors $(f_s)_s$ in $K[X]$, indexed by the distinct slopes of $f$, with
$$
f=\prod_s f_s,\qquad \deg f_s=m_s,\qquad v_L(\alpha)=-s\quad\text{for every root }\alpha\text{ of }f_s.
$$
The last condition refers to the extended valuation on a splitting field of $f$. Each $f_s$ has a single Newton edge of slope $s$.

*Proof.* The monic constant case is the empty product. Otherwise take a splitting field $L$ of $f$ over $K$. Adjoining the finitely many algebraic roots gives a finite extension. A splitting field is normal, and characteristic zero makes the extension separable, even when the polynomial has repeated roots. Thus $L/K$ is finite Galois. Give it the extended valuation from Lemma 1.

For each slope $s$, the root-value dictionary assigns exactly $m_s$ roots with multiplicity to valuation $-s$. Lemma 2 descends their product to $f_s\in K[X]$. Its degree is $m_s$ and it is monic because its leading coefficient in $L$ is $1$. In $L[X]$ the product over the slopes includes every linear factor with its full exponent. Both this product and $f$ are monic, so they are equal in $L[X]$, and injectivity gives equality in $K[X]$. The product for each $s$ has nonzero constant term. Applying the same published dictionary to that split polynomial gives a single edge of slope $s$ and length $m_s$.

For uniqueness, any other such family can be mapped into $L[X]$. Every factor divides the split polynomial $f$ there, so unique factorization in the polynomial ring over a field expresses it as a product of the same monic linear factors with exponents between zero and their exponents in $f$. A root of value $-s$ can occur only in the factor at slope $s$. Its full exponent must therefore occur in that factor. Monicity fixes the scalar, so the candidate factor equals $G_{-s}$ in $L[X]$, and injectivity gives equality in $K[X]$. For another splitting field the same construction gives the same factorization. Indeed a $K$-isomorphism between splitting fields carries the extended absolute value to an extension of the same base absolute value, so uniqueness makes it preserve the root values.

**Corollary (Dumas-type single-segment criterion) [Expository].** Suppose $n\ge1$ and the polygon of $f$ consists of one segment from $(0,h)$ to $(n,0)$, with $h=v(f(0))\in\mathbb Z$. If $\gcd(|h|,n)=1$, then $f$ is irreducible in $K[X]$.

*Proof.* Every root has value $h/n$ in the splitting field. Take any positive-degree divisor of $f$ in $K[X]$ and make it monic by dividing by its leading coefficient. Write $g$ for this monic divisor and $d$ for its degree. Its roots, counted with multiplicity, form a submultiset of those of $f$. In $L[X]$, evaluating its linear factorization at zero gives
$$
g(0)=(-1)^d\prod_{i=1}^{d}\beta_i,\qquad
k:=v(g(0))=v_L(g(0))=\sum_{i=1}^{d}v_L(\beta_i)=\frac{dh}{n}.
$$
Here $g(0)\ne0$ since $g$ divides $f$ and $f(0)\ne0$. The sign has valuation zero, and $k$ is an integer because $g(0)\in K^\times$. Thus $dh=nk$. Set $b=\gcd(|h|,n)$. The integers $h/b$ and $n/b$ are coprime, so $n/b$ divides $d$. Explicitly, choose integers $u,w$ with $u(h/b)+w(n/b)=1$. Multiplication by $d$ gives $d=(n/b)(uk+wd)$. If $b=1$, then $n$ divides $d$. There is no divisor with $0<d<n$. A factorization into nonunits would contain such a divisor because the units of $K[X]$ are the nonzero constants. This proves irreducibility. The argument uses integrality of the value of the constant term and permits negative $h$.

## Notes

**What a nonprimitive segment allows.** Over $\mathbb Q_3$, $X^2-9=(X-3)(X+3)$ has endpoints $(0,2),(2,0)$, so $\gcd(2,2)=2$. The denominator bound is $2/2=1$ and permits both linear factors. The polynomial $X^2+9$ has the very same segment and is irreducible. A root $x\in\mathbb Q_3$ would have $v_3(x)=1$. Then $u=x/3$ would be a unit satisfying $u^2=-1$, whose reduction would square to $2$ in $\mathbb F_3$. Every nonzero square in $\mathbb F_3$ is $1$. There is no root in $\mathbb Q_3$, which suffices in degree two. These two examples show that when the coprimality condition fails, the same polygon can occur for either a reducible or an irreducible polynomial.

**Comparison with Eisenstein and Hensel lifting.** For a monic Eisenstein polynomial, $h=1$ and each intermediate nonzero coefficient has valuation at least $1$. All such points lie above the segment from $(0,1)$ to $(n,0)$, so the criterion applies over the complete field here. The Eisenstein companion gives its own proof over the fraction field of a UFD. The complete-DVR Hensel companion starts with prescribed *coprime* monic residue factors and constructs their lifts in $\mathcal O_K[X]$. Newton slope factorization starts with a polygon and produces monic factors in $K[X]$ by root value. In the first calculation these factors are integral and their reductions share $X$. In the other direction, $(X-1)(X+1)$ over $\mathbb Q_3$ has a single horizontal edge, since both roots are units. Its reduction has the coprime factors $X-1$ and $X+1$, so this factorization lies within the Hensel theorem. [Eisenstein](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md) · [Coprime factor lifting](COMPLETE_DVR_COPRIME_FACTOR_HENSEL_TEXTBOOK_EN.md)

**Classical sources [Paper].** In the original 1906 journal printing, Gustave Dumas gives the one-edge restriction on factor degrees and its irreducibility consequence in §8, no. 3, pp. 237–238. His discussion concerns rational polynomials and their factors in the domain of a prime. In Kiran S. Kedlaya’s MIT 18.787 notes (Fall 2007), Corollary 3 on p. 2 gives the split root-value rule, and Theorem 7 on p. 4 gives slope factorization, specializing to ordinary polynomials when the derivation is zero. Kedlaya uses abscissa $-j$. His proof uses a weighted coefficient iteration, and §5 uses that factorization in studying extension of absolute values. The proof here takes the extension theorem as an independent input and descends via the Galois fixed field. [Dumas, journal scan](https://www.numdam.org/item/JMPA_1906_6_2__191_0/) · [Kedlaya, Newton polygons](https://kskedlaya.org/18.787/newton-poly.pdf)

**A2 and P8 [Lean, read].** The archive’s two linear-factor declarations used in the closed-ball count concern the last maximizing coefficient at a given radius. The subsequent P8 proofs use lower and upper bounds to obtain a unit-ball solution and separated roots of a finite additive polynomial over $\mathbb C_\ell$, then use those roots in the untilt series. The Chapter 6 crystalline Gauss supply also uses the largest tied index, after reducing an infinite Witt calculation to a finite comparison near the endpoint. The slope factorization and the irreducibility proof above are the book’s classical exposition. The source ledger gives the specific archived calls and the pinned Mathlib proofs for norm uniqueness and polynomial descent. [Closed-ball consumer map](../sources/SOURCES.md#closed-ball-root-count-source) · [Crystalline Gauss slope](06-stepanovs-method-and-multiplicity.md#acris-gauss-slope) · [Declaration map](../sources/SOURCES.md#newton-slope-factorization-sources)
