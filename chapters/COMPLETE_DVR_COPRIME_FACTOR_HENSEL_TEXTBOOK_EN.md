# Lifting coprime monic factors over a complete DVR

## Motivation

A simple residue root specifies a degree-one factor. A residue factorization into two coprime blocks can specify a split even when neither block has a root in the residue field. For a linear factor, the derivative supplies the inverse needed to correct one coefficient. For two general monic factors, the linearization of multiplication is a square map on their lower coefficients. Its reduction is invertible by Bézout. Each application of this inverse recovers one more uniformizer digit of the ordered factors. This gives a coefficient construction between the simple-root argument and the universal parameter space. [Chapter 6 simple-root lifting](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution) · [Chapter 12 coprime factorizations](12-galois-representations-and-local-langlands.md#the-universal-coprime-factorization-ring-and-its-residue-points)

## Two hand calculations

**Two irreducible quadratic blocks over $\mathbb Z_5$ [Expository].** Take
$$
f=X^4+5X^3+5X^2+6,qquad G_1=X^2+2,qquad H_1=X^2+3.
$$
The squares in $\mathbb F_5$ are $0,1,4$, so the two reductions are irreducible. Their difference is $1$, and $f-G_1H_1=5X^3$. We seek a correction $u=aX+b$ to the first factor and $v=cX+d$ to the second. Over $\mathbb F_5$, their linear contribution is
$$
\bar H_1 u+\bar G_1 v=(a+c)X^3+(b+d)X^2+(3a+2c)X+3b+2d.
$$
At precision $5$, divide the error by $5$ and match this contribution to $X^3$. The equations give $a+c=1$, $3a+2c=0$, $b+d=3b+2d=0$. Choose integer representatives $a=-2$, $c=3$, $b=d=0$. Then
$$
G_2=X^2-10X+2,qquad H_2=X^2+15X+3,qquad
G_2H_2=G_1H_1+5X^3-150X^2.
$$
The error is now $150X^2$, a multiple of $25$. For the lift from $25$ to $125$, the divided error $6X^2$ reduces to $X^2$. The same coefficient equations now give $a+c=3a+2c=0$, $b+d=1$, $3b+2d=0$. Choose $a=c=0$, $b=-2$, $d=3$. Thus
$$
G_3=X^2-10X-48,qquad H_3=X^2+15X+78.
$$
Direct multiplication gives $G_3H_3=X^4+5X^3-120X^2-1500X-3744$, so
$$
f-G_3H_3=125(X^2+12X+30).
$$
The pair agrees with the preceding pair modulo $25$. Its coefficients are the unique ordered lifts modulo $125$, as the proof below shows. Further digits come from the same four coefficient equations with a new right-hand side.

**A repeated block over $\mathbb Z_2$ [Expository].** For $f=X^2+2$ the residue pair is $(X,X)$. Any monic linear lifts have the form $X+a,X+b$ with $a,b\in2\mathbb Z_2$. Their product has constant coefficient $ab\equiv0\pmod4$, whereas $f$ has constant coefficient $2\pmod4$. Thus lifting fails already modulo $4$. The linear correction also detects this obstruction. At the initial pair $(X,X)$ the divided error is $1$, and the correction map on constants over $\mathbb F_2$ is $(u,v)\mapsto (u+v)X$, whose image contains only multiples of $X$. Repeated blocks can also give more than one lift. For $X^2-2X$ the ordered pairs $(X,X-2)$ and $(X-2,X)$ are distinct and both reduce to $(X,X)$.

## Definitions

Let $\mathcal O$ be a complete discrete valuation ring, with uniformizer $\pi$, maximal ideal $(\pi)$ and residue field $k=\mathcal O/(\pi)$. A bar denotes coefficientwise reduction to $k$. Congruence of polynomials modulo $\pi^r$ means congruence of every coefficient. Completeness refers to the $\pi$-adic topology. This topology is separated since each nonzero element of a DVR has finite valuation. For a ring $A$, write $A[X]_{<d}$ for the module spanned by $1,X,\ldots,X^{d-1}$, with $A[X]_{<0}=0$.

Fix a monic $f\in\mathcal O[X]$ and an ordered decomposition $\bar f=\bar g\bar h$ into coprime monic polynomials in $k[X]$. Here coprime means that the two factors generate the unit ideal in $k[X]$. Put $m=\deg\bar g$, $n=\deg\bar h$. Monicity gives $\deg f=m+n$. If $m=0$, the monic factor of degree zero must be $1$, so the only lift is $(1,f)$. If $n=0$, the only lift is $(f,1)$. These agree when both degrees are zero, in which case $f=1$. Henceforth $m,n>0$.

## The residue correction map

**Lemma [Expository].** The Sylvester map
$$
L:k[X]_{<m}\oplus k[X]_{<n}\longrightarrow k[X]_{<m+n},
\qquad (u,v)\longmapsto\bar h u+\bar g v
$$
is an isomorphism. The first summand corrects the first factor, so it is multiplied by the second factor, and conversely.

*Proof.* The degree bounds give the claimed target. Choose $b,a\in k[X]$ with $b\bar h+a\bar g=1$. For a target $E\in k[X]_{<m+n}$ let $u$ be the remainder of $bE$ on division by $\bar g$. Then $\bar h u\equiv E\pmod{\bar g}$, so $v=(E-\bar h u)/\bar g$ is a polynomial. The numerator has degree less than $m+n$ if nonzero, giving $v\in k[X]_{<n}$. This solves $L(u,v)=E$. If $L(u,v)=0$, the inverse $b$ to $\bar h$ modulo $\bar g$ forces $u\equiv0\pmod{\bar g}$. Its degree bound forces $u=0$, and cancellation of $\bar g$ gives $v=0$. The Bézout identity and the division by $\bar g$ take place in $k[X]$. The algorithm lifts the resulting bounded coefficient corrections to $\mathcal O$.

## Hensel lifting for factors

**Theorem [Expository].** There exists a unique ordered pair of monic polynomials $g,h\in\mathcal O[X]$ of degrees $m,n$ with the specified reductions and $f=gh$.

*One step.* Lift the lower coefficients of $\bar g,\bar h$ to arbitrary representatives, with leading coefficients $1$, to obtain $G_1,H_1$. Suppose $G_r,H_r$ have the specified degrees and reductions and $f-G_rH_r\in\pi^r\mathcal O[X]$ for some $r\ge1$. The leading terms cancel. Coefficientwise division gives the unique polynomial $E_r=(f-G_rH_r)/\pi^r\in\mathcal O[X]_{<m+n}$, since $\pi$ is nonzero in a domain. Solve $L(u_r,v_r)=\overline{E_r}$, and choose coefficient lifts $U_r,V_r$ of the solution of degrees less than $m,n$, respectively, allowing the zero polynomial. Set
$$
G_{r+1}=G_r+\pi^r U_r,qquad H_{r+1}=H_r+\pi^r V_r.
$$
The leading coefficients and degrees are unchanged. The product satisfies
$$
f-G_{r+1}H_{r+1}
 =\pi^r(E_r-H_rU_r-G_rV_r)-\pi^{2r}U_rV_r.
$$
The expression in parentheses has zero reduction by the defining equation, and $2r\ge r+1$. Thus the new error is in $\pi^{r+1}\mathcal O[X]$. Changing a coefficient representative in $U_r,V_r$ changes the updated pair by multiples of $\pi^{r+1}$.

*Existence.* For $s\ge r$, summing the increments gives $G_s\equiv G_r$ and $H_s\equiv H_r$ modulo $\pi^r$. The finitely many lower coefficient sequences are Cauchy. Completeness supplies their limits and the leading coefficients remain $1$, giving polynomials $g,h$ of the prescribed degrees. The ideals $\pi^r\mathcal O$ are closed, since each is an open subgroup of the additive group and its complement is a union of open cosets. Therefore $g\equiv G_r$ and $h\equiv H_r$ modulo $\pi^r$ for every $r$, including the prescribed reductions at $r=1$. The identity
$$
gh-G_rH_r=(g-G_r)h+G_r(h-H_r)
$$
puts the product difference in $\pi^r\mathcal O[X]$ for each $r$. The error $f-gh$ is thus in every $\pi^r\mathcal O[X]$, and separation gives $f=gh$.

*Uniqueness.* More generally, for any $N\ge1$, two monic pairs of the prescribed degrees and reductions whose products agree with $f$ modulo $\pi^N$ agree coefficientwise modulo $\pi^N$. At level $1$ this is the hypothesis. If pairs $(g,h)$ and $(g',h')$ agree modulo $\pi^r$ for $1\le r<N$, write $g'=g+\pi^r U$ and $h'=h+\pi^r V$. Their leading coefficients cancel, so $U\in\mathcal O[X]_{<m}$ and $V\in\mathcal O[X]_{<n}$. The product difference is
$$
g'h'-gh=\pi^r(hU+gV)+\pi^{2r}UV.
$$
Divide by $\pi^r$ and reduce modulo $\pi$. The left side after division reduces to zero since $N\ge r+1$, and the last term after division also reduces to zero. Hence $L(\bar U,\bar V)=0$. The lemma gives $\bar U=\bar V=0$, proving agreement modulo $\pi^{r+1}$. For exact factorizations this holds for all $N$, so separation gives equality. This also proves that the finite precision output is independent of the starting representatives.

## How the constructions meet

**Factorization by root value [Expository].** Roots of different valuations can give distinct monic factors even when their reductions share a factor. Over $\mathbb Q_3$, the factors $X-3$ and $X^2-3$ reduce to $X$ and $X^2$. The slope companion proves descent over the complete fraction field and gives an example where a coprime residue split occurs within a single slope. [Newton slope factorization and single-segment irreducibility](NEWTON_SLOPE_FACTORIZATION_TEXTBOOK_EN.md#notes)

**The simple-root case [Expository].** For monic $f$ and a simple residue root $\bar a$, write $\bar f=(X-\bar a)\bar h$. Differentiating and evaluating at $\bar a$ gives $\bar h(\bar a)=\bar f'(\bar a)\ne0$, so the factors are coprime. The lifted first factor is $X-a$ and yields $f(a)=0$. Conversely, a root $a$ in that residue class gives the ordered factorization by monic division, with quotient reducing to $\bar h$. This recovers the monic simple-root conclusion. The scalar Newton proof and its local norm application are given in the preceding chapter section. [Chapter 6 §6.4.17.1](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution)

**The parameter space [Expository].** In lower coefficient coordinates the differential of $(G,H)\mapsto GH$ at the residue point is $L$. When the equations are written as coefficients of $f-GH$, the differential acquires a minus sign. Chapter 12 identifies the presentation Jacobian with the signed resultant and inverts it on the coprime locus. Here the unique solution modulo $\pi^r$ gives a point in that parameter space over $\mathcal O/(\pi^r)$, since the determinant has nonzero residue and is therefore a unit. The coefficient limits give the point over $\mathcal O$ on the same locus. [Universal coprime factorization and its residue points](12-galois-representations-and-local-langlands.md#the-universal-coprime-factorization-ring-and-its-residue-points)

**Henselian rings beyond the complete DVR [Paper].** For a Henselian local ring, lifting a coprime monic residue factorization is a general characterization of being Henselian. For a general commutative Henselian pair $(A,I)$ in the Stacks Project formulation, the corresponding existence property uses monic factors generating the unit ideal in $(A/I)[X]$ and $I$ contained in the Jacobson radical. The calculation above uses a principal maximal ideal in a domain, coefficientwise division by its generator and completeness to produce the actual factors. The general existence result is available without those hypotheses. [Stacks, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG) · [Stacks, Tag 09XE](https://stacks.math.columbia.edu/tag/09XE) · [Stacks, Tag 09XI](https://stacks.math.columbia.edu/tag/09XI)

**The interface in the archived proof [Lean, read].** In the fixed Mathlib, `HenselianRing R I` stores Jacobson containment and monic simple-root lifting with a derivative unit in the quotient. For `HenselianLocalRing R` the ideal is the maximal ideal and the derivative is a unit in $R$. The instance `IsAdicComplete.henselianRing` supplies the pair interface by scalar Newton iteration. In Chapter 6, `PI.LocalEndW.isAdicComplete` supplies adic completeness for the valuation integers and `PI.LocalEndW.henselRoot` calls the pair interface on $X^\ell-u$ at $1$. The local endomorphism assembly passes that power-root result as an input. The norm argument uses the local-ring interface on quadratic polynomials. [Pinned declarations and consumers](../sources/SOURCES.md#chapter-6-coprime-factor-hensel-lifting)

**The A2 projector [Lean, read].** In Chapter 12, `GlobalTheory.exists_idempotent_notMem_iff_of_henselian` starts with a Henselian local base $R$, a finite $R$-algebra $S$ and a maximal ideal $q$ of $S$. It obtains a projector in an étale neighborhood with the same base residue field. It lifts the residue map from that neighborhood to $R$ using a standard étale presentation and the simple-root interface, then sends the projector through $R'\otimes_R S\to S$. In the complete-DVR consumer `GlobalTheory.HenselLift.exists_dvr_of_finite_etale`, adic completeness of $V$ supplies `HenselianLocalRing V`, and the projector selects a local quotient of $V\otimes_A R$. The neighborhood comes from the Chapter 12 construction, which applies the universal algebra to the residue split of the annihilator $X\,\operatorname{minpoly}_R(s)$ for an integral separator $s$. Independent review and kernel replay remain [Open]. [Chapter 12 idempotent lifting](12-galois-representations-and-local-langlands.md#lifting-idempotents-in-finite-algebras) · [Declaration register](../sources/SOURCES.md#chapter-6-coprime-factor-hensel-lifting)
