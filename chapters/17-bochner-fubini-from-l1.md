# Bochner Fubini from $L^1$

*Chapter 17 companion. Living draft.*

## Motivation

In the Gaussian frequency exchange, a scalar cutoff depends on the frequency, a vector-valued input depends on position, and a character couples the two. To change the order of integration we need a single Bochner integrable function of both variables. We also need the functions produced by the inner integrals to be Bochner integrable. Even when their norms are controlled, their measurability requires an argument. We build that argument from finite-valued functions and then use the $L^1$ norm to pass the equality to arbitrary integrable inputs. [Gaussian frequency exchange](17-gaussian-frequency-cutoffs-and-fourier-exchange.md)

## Examples

**A complex vector on a square.** Give $\mathbb C^2$ the norm $\|(z_1,z_2)\|=|z_1|+|z_2|$. Use Lebesgue measure on $(0,1)$ in both slots and put
$$
F(x,y)=(x+iy,xy+ix^2).
$$
The function is continuous with separable range, and its norm is at most $x+y+xy+x^2$, of integral $19/12$. Integrating each component in the inner variable gives
$$
\int_0^1 F(x,y)\,dy=(x+i/2,x/2+ix^2),\qquad
\int_0^1 F(x,y)\,dx=(1/2+iy,y/2+i/3).
$$
The outer integrals of these two expressions are both $(1/2+i/2,1/4+i/3)$. To compute the joint integral independently, use the scalar rectangle masses on finite step products. For bounded nonnegative one-variable factors on $(0,1)$ approximate each uniformly by finite-valued functions. Each step product has joint integral equal to the product of the two integrals, and uniform convergence on the unit square passes this identity to the monomials. Thus the joint integrals of $x,y,xy,x^2$ are $1/2,1/2,1/4,1/3$ respectively. Combining the four fixed vectors gives the same joint value.

**A triangle inside an infinite product.** On $\mathbb R^2$ take $G(x,y)=(x+2y)\mathbf 1_{\{0<y<x<1\}}$. It is measurable, bounded by $3$, and supported in the unit square. For $0<x<1$ its vertical integral is
$$
\int_0^x (x+2y)\,dy=2x^2,
$$
and for $0<y<1$ its horizontal integral is
$$
\int_y^1(x+2y)\,dx=\frac{1-y^2}{2}+2y(1-y)
 =\frac12+2y-\frac52y^2.
$$
The two outer integrals are $2/3$ and $1/2+1-5/6=2/3$. For the joint calculation use the disjoint rectangles with $k/n\le x<(k+1)/n$ and $0<y<k/n$, for $0\le k<n$. Endpoints of the square have measure zero. The part of the triangle omitted lies inside $n$ squares of side $1/n$. Its integral is at most $3/n$. On the $k$th rectangle the joint integral is
$$
\frac{k}{n}\frac{2k+1}{2n^2}+\frac1n\left(\frac{k}{n}\right)^2
 =\frac{2k^2+k/2}{n^3}.
$$
Here the two monomials are integrated by the same product rule for step approximations. Summing gives $(n-1)(8n-1)/(12n^2)$, which tends to $2/3$.

## Definitions and inputs

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be sigma-finite measure spaces. Write $P=\mu\otimes\nu$ on the product sigma-algebra. If a factor is exhausted by countably many measurable sets of finite mass, disjointifying them expresses its measure as a countable sum of finite restrictions. This is the implication from sigma-finiteness to Mathlib's `SFinite`. The reverse can fail. The countable sum of copies of the unit point mass on a one-point space is $s$-finite and gives that point infinite mass. The pinned equality `integral_prod`, its reverse `integral_integral` and the two-order swap use `SFinite` for both measures and the particular product `Measure.prod`. The slice criterion `integrable_prod_iff` for $y$ integrated first uses `SFinite` of $\nu$ alone. The book uses sigma-finiteness on both sides, as it does in the Fourier consumer. [Chapter 3 product measure](03-landau-window-criterion.md#why-rectangles-determine-the-product-measure) · [Pinned measure classes](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean#L30-L34)

Take a real Banach space $E$. A complex Banach space is allowed by restricting scalars. A strongly measurable function is a pointwise norm limit of finite-valued measurable functions. The closure of the union of their finite ranges is separable and contains the range of the limit. Almost everywhere strong measurability means equality almost everywhere with such a function. A Borel measurable representative with values in a separable subspace is strongly measurable by choosing nearest points from successively larger finite subsets of a countable dense set. Separability is thus needed on the effective range of the integrand. The ambient Banach space may be nonseparable. A function is Bochner integrable when it is almost everywhere strongly measurable and its norm has finite integral. The Bochner integral is the continuous extension of the integral on integrable simple functions, sending $\mathbf 1_S v$ to $P(S)v$ when $S$ is measurable of finite mass. Completeness of $E$ ensures that a Cauchy sequence of simple integrals converges in $E$. In the pinned library the integral is totalized by zero for an incomplete target or an input outside the integrable class. In the theorem below, zero extension on an exceptional set of slices is a choice of representative of the outer integrable function. [Bochner extension](02-functional-equations-and-primitive-characters.md#banach-dense-extension) · [Simple-function density](14-masullos-trace-formula-route.md#144231-finite-measure-simple-functions-in-lp)

We use the [Chapter 3 section formula](03-landau-window-criterion.md#slice-lemma-for-fubini) and its [product construction and coordinate exchange](03-landau-window-criterion.md#why-rectangles-determine-the-product-measure). For a product-measurable set $S$, the section $S_x=\{y:(x,y)\in S\}$ is measurable, $x\mapsto\nu(S_x)$ is measurable, and $P(S)=\int_X\nu(S_x)\,d\mu(x)$ as an extended nonnegative integral. For any nonnegative measurable function the corresponding formula follows by the section identity on its simple approximants and scalar monotone convergence, first inside and then outside. We use this scalar Tonelli formula only on nonnegative functions. The lower-level construction of measure-valued bind and pushforward, the measurable hull of an outer-null set, and the one-space scalar monotone and dominated convergence theorems enter by their existing statements.

## Lemma. Integrable slices and the outer function

Suppose that $F:X\times Y\to E$ is almost everywhere strongly measurable for $P$. Then $F$ is Bochner integrable for $P$ if and only if $F(x,\cdot)$ is Bochner integrable for almost every $x$ and the real-valued function given there by $x\mapsto\int_Y\|F(x,y)\|\,d\nu(y)$ is integrable. Extend the latter by zero on the exceptional set. When these conditions hold, the map $T_Y F$ given almost everywhere by the vector integral of the slice belongs to $L^1(\mu;E)$ and satisfies
$$
\|T_Y F\|_{L^1(\mu)}\le \|F\|_{L^1(P)}.
$$
The map on $L^1$ classes is linear, and the same holds in the opposite order.

**Proof.** Choose a strongly measurable representative $H$ of $F$ on the product sigma-algebra. The set where $H$ and $F$ differ lies in a measurable $P$-null set $N$. The section formula gives $\nu(N_x)=0$ for $\mu$-almost every $x$. For each such $x$, the equality $F(x,y)=H(x,y)$ holds for $\nu$-almost every $y$. These are the two levels of the null-set argument. For the opposite order, apply the same argument to the swapped measurable null hull. The section of the simple-function sequence for $H$ also shows that $H(x,\cdot)$ is strongly measurable at every $x$.

Put $a(x)=\int_Y\|H(x,y)\|\,d\nu(y)$, allowing infinity in this scalar integral. It is measurable and $\int_X a\,d\mu=\int_{X\times Y}\|H\|\,dP$ by the scalar section formula for functions. If the right side is finite, the set $A=\{a<\infty\}$ is conull and each slice of $H$ there is Bochner integrable. Conversely, almost everywhere integrability of the slices of $F$ makes $A$ conull by the null-hull argument. On $A$ the finite scalar integral equals the norm integral used in the criterion, almost everywhere. Its integrability makes $\int_X a\,d\mu$ finite. The extended value $+\infty$ on $X\setminus A$ has integral zero there, as does the zero extension.

It remains to produce the strongly measurable outer representative. From the separable range of $H$ use the nearest-point simple approximants $s_n$ of Chapter 14, with zero among the candidates. Then $s_n\to H$ pointwise, $\|s_n-H\|\le\|H\|$, and $\|s_n\|\le2\|H\|$. Write $s_n=\sum_j v_{n,j}\mathbf 1_{S_{n,j}}$ using just its nonzero values. For $x\in A$, each nonzero section level has finite measure, since $\|s_n(x,\cdot)\|$ is integrable. Hence the outer function at stage $n$ is
$$
t_n(x)=\sum_j b_{n,j}(x)v_{n,j},\qquad
b_{n,j}(x)=\begin{cases}\nu(S_{n,j,x})&x\in A,\\0&x\notin A.\end{cases}
$$
Each coefficient is a real measurable function with finite value at every point. The resulting $t_n$ is strongly measurable, since its image lies in the finite-dimensional real span of the $v_{n,j}$. On $A$ the one-space scalar dominated convergence theorem applied to $\|s_n(x,\cdot)-H(x,\cdot)\|$ and the Bochner norm inequality give $t_n(x)\to\int_Y H(x,y)\,d\nu(y)$. Off $A$ the sequence is zero. The pointwise limit is Borel measurable with range in the closure of the span of countably many vectors, hence is strongly measurable. By the two-level null-set argument it represents the desired inner integral of $F$ almost everywhere.

On $A$, the norm of the inner integral is at most $a(x)$. Integration and scalar Tonelli prove the stated bound. For two integrable inputs, intersect the two outer conull sets of integrable slices. The slice integral of their sum or difference there obeys the usual algebraic rule. The same bound applied to the difference gives $\|T_Y F-T_Y G\|_1\le\|F-G\|_1$. Null modifications give equality in the target $L^1$ by the section argument, so this is a well-defined linear contraction on classes. Reversing the coordinates gives the other map. $\square$

## Theorem. Bochner Fubini

If $F$ is Bochner integrable on $(X\times Y,P)$, the slices in both orders are Bochner integrable almost everywhere, the two inner-integral functions are Bochner integrable, and
$$
\int_X\left(\int_Y F(x,y)\,d\nu(y)\right)d\mu(x)
 =\int_{X\times Y}F\,dP
 =\int_Y\left(\int_X F(x,y)\,d\mu(x)\right)d\nu(y).
$$

**Proof.** The lemma gives all the integrability assertions. On a measurable rectangle $B\times C$ with $\mu(B),\nu(C)<\infty$, the integral of $\mathbf 1_{B\times C}v$ by either procedure is $\mu(B)\nu(C)v$. For an arbitrary product-measurable set $S$ of finite $P$-mass, apply the same indicator calculation on its sections. For almost every $x$, $\nu(S_x)<\infty$ by the section formula. The inner integral is $\nu(S_x)v$ there. Integrating a real integrable scalar times a fixed vector gives its scalar integral times that vector, by linearity of the finite simple sums and their norm limit. Thus the outer integral is $P(S)v$, the joint integral of the indicator. This step covers nonrectangular level sets, including sets that meet infinitely many finite covering rectangles.

By linearity the identity holds for integrable simple functions. Each nonzero level set has finite measure, since the integral of the norm dominates the mass of that level times the norm of its value. For general $F$, choose integrable simple $s_n\to F$ in $L^1(P)$ using the already established simple-function density. The joint integral and the integral after $T_Y$ are continuous on $L^1(P)$, by the one-space norm bound and the lemma. In particular,
$$
\left\|\int F\,dP-\int_X T_YF\,d\mu\right\|
 \le \|F-s_n\|_1+\|T_Y(F-s_n)\|_1
 \le 2\|F-s_n\|_1\longrightarrow 0 .
$$
Both maps respect almost everywhere equality, including the nested equality used by $T_Y$. This is the closed equality argument on the $L^1$ quotient. Finally the measurable coordinate swap pushes $P$ to $\nu\otimes\mu$. The Bochner change of variables follows on indicators by the definition of pushforward, then on integrable functions by $L^1$ approximation and the norm bound. Apply the first equality to the swapped function to get the other order. $\square$ [Earlier rectangle proof](03-landau-window-criterion.md#fubini-and-the-box-comparison-on-a-rectangle)

## Corollary. Moving a continuous linear map through an integral

Let $E,H$ be real Banach spaces, and let $L:E\to H$ be continuous and real-linear. For a Bochner integrable $u$ on any single measure space $(Z,\rho)$, the function $Lu$ is Bochner integrable and
$$
\int_Z Lu\,d\rho=L\left(\int_Zu\,d\rho\right).
$$
Continuity preserves strong measurability of the representative, and $\|Lu\|\le\|L\|\|u\|$ gives the norm bound. On finite-mass indicators the equality is real homogeneity, and additivity gives it for integrable simple functions. If $s_n\to u$ in $L^1$, then $Ls_n\to Lu$ in $L^1$ by the same norm bound, while $L(\int s_n)$ tends to $L(\int u)$ by continuity. This gives the equality. The argument includes complex-linear maps between complex Banach spaces, as well as complex conjugation viewed as a real-linear map. On the square above, $L(z_1,z_2)=z_1+2iz_2$ gives the integral $-1/6+i$. On products the corollary applies jointly and to each integrable slice. The outer exceptional sets from the lemma suffice for both applications. [Pinned linear and semilinear statements](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L45-L70)

## The absolute integrability condition

The [Chapter 3 counterexample](03-landau-window-criterion.md#fubini-and-the-box-comparison-on-a-rectangle) uses $q(x,y)=(x^2-y^2)/(x^2+y^2)^2$. On the open unit square each slice is genuinely integrable. The two antiderivatives from that calculation, $y/(x^2+y^2)$ in $y$ and $-x/(x^2+y^2)$ in $x$, give inner integrals $1/(1+x^2)$ and $-1/(1+y^2)$. Thus their outer integrals are $\pi/4$ and $-\pi/4$. On $0<y<x<1$, $q$ is positive and its $y$ integral up to $x$ is $1/(2x)$. The integral of the absolute value therefore diverges by scalar Tonelli. The real product Bochner integral does not exist. The library's default zero there is an assigned value, with no convergence assertion. [Shkoller, §1.13, p. 15](https://www.math.ucdavis.edu/~hunter/m218a_09/Lp_and_Sobolev_notes.pdf#page=15)

## The formal production proof and the Gaussian consumer

**[Lean, read] From the norm to iterability.** `integrable_prod_iff` first assumes joint almost everywhere strong measurability. For a strongly measurable representative, `hasFiniteIntegral_prod_iff` applies scalar Tonelli to the norm in the extended nonnegative reals. Finiteness almost everywhere then permits the conversion to the real norm integral. Its primed form transports the criterion by sectionwise almost everywhere equality. Independently, `StronglyMeasurable.integral_prod_right` invokes `StronglyMeasurable.setToFun_prod_right`. There the integrable-slice set is measurable by the parametric lower integral. On that set the producer integrates slices of nearest-point simple functions, using measurable section masses and their finite sum, and takes the dominated limit. The almost everywhere version uses the measurable representative and the same nested null-set argument. The target's second countability does not occur as a hypothesis of `integral_prod`. [Slice criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Prod.lean#L196-L256) · [Parameter measurability](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/SetToL1.lean#L1393-L1451)

**[Lean, read] From $L^1$ to equality.** In the complete branch, `integral_prod` uses `Integrable.induction`, the $p=1$ specialization of `MemLp.induction`. The induction goes from finite-measure indicators and disjoint simple sums through density and then almost everywhere congruence. The indicator computation in the library starts with an arbitrary finite-measure measurable set. In the closure step `continuous_integral_integral` rewrites a difference of inner integrals on integrable slices, bounds its norm by the integrated norm of the difference, and uses scalar Tonelli to identify the bound with the input $L^1$ distance. The joint integral is continuous by the existing Bochner extension. `integral_integral` reverses the resulting equality, and `integral_integral_swap` composes it with the symmetric product formula. The incomplete-target branch gives the equality of totalized zeros. [Induction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean#L910-L932) · [Continuity and Fubini](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Prod.lean#L421-L484)

**[Lean, read] The two fixed-slot maps.** `ContinuousLinearMap.integral_comp_comm` specializes the semilinear statement to the identity scalar homomorphism. The semilinear body requires compatibility with real scalar multiplication, plus complete input and output targets and an integrable input. In the complete-output branch of `VectorFourier.integral_bilin_fourierIntegral_eq_flip`, the first call moves the continuous map with the frequency factor fixed *inside* the spatial integral. The second moves the continuous map with the spatial factor fixed *outside* the frequency integral. Each phased slice is integrable because its phase is continuous of modulus one and its input factor is integrable. Between the two calls, `integral_fourierIntegral_swap` uses `integral_integral_swap` with a jointly integrable uncurried function. The majorant is the operator norm of the bilinear map times the product of the two input norms. [Fourier exchange implementation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Fourier/FourierTransform.lean#L175-L247)

In the Gaussian application $V$ is a finite-dimensional real inner-product space with Borel volume in each slot, and $E$ is a complete complex normed space. Orthonormal coordinates identify volume with Lebesgue measure, with a countable cover by finite boxes. Both domain topologies are second countable, which supplies the Fourier wrapper's second-countability condition on at least one domain. The inner product and the circle character are continuous. For $c>0$ the scalar factor $g_{c,v}(\xi)=e^{-\|\xi\|^2/c}\exp(2\pi i\langle v,\xi\rangle)$ is integrable. Its modulus has mass $(\pi c)^{\dim V/2}$ by the existing scalar Gaussian formula. The other input is $f\in L^1(V;E)$. Their strongly measurable representatives pull back to the joint space along the projections. Indeed a null cylinder stays null by the rectangle evaluation, or by taking its union over the finite cover of the other factor. Continuity of the phase and of scalar multiplication then gives joint almost everywhere strong measurability. For the joint integrand with the extra Fourier phase of modulus one,
$$
\int_{V\times V}\big\|g_{c,v}(\xi)\exp(-2\pi i\langle w,\xi\rangle)f(w)\big\|\,d(\xi,w)
 = (\pi c)^{\dim V/2}\|f\|_1 .
$$
Scalar Tonelli gives the product of norms here. The fixed-slot maps are $u\mapsto g_{c,v}(\xi)u$ and $a\mapsto af(w)$, with complete scalar and vector targets as required. The fixed-$c$ exchange consumes the joint $L^1$ estimate. The separate limit in the cutoff chapter consumes integrability of the Fourier transform. [Scalar Gaussian proof](01-statement-and-fidelity.md#1227-from-poisson-summation-to-theta-inversion) · [Cutoff identity and limit](17-gaussian-frequency-cutoffs-and-fourier-exchange.md) · [Source register](../sources/SOURCES.md#ch17-bochner-fubini-sources)
