# Riesz–Thorin interpolation on measure spaces

## Motivation

A bound on an integral operator can come from absolute integration at one exponent and from a Hilbert-space argument at another. Riesz–Thorin turns these two bounds for the same operator into a continuum of bounds. As in the finite-matrix lesson, the path is affine in reciprocal exponents, and the analytic object is a scalar pairing. On measure spaces the outputs are classes modulo equality almost everywhere. A bound proved with simple functions must therefore do two jobs. It must put the output in the claimed intermediate space, and it must identify the norm limit with the output of the original operator. [Finite-matrix lesson](FINITE_MATRIX_RIESZ_THORIN_INTERPOLATION_TEXTBOOK_EN.md#the-finite-matrix-theorem)

## Two calculations

**1. Averaging on a finite interval.** Give $X=[0,1]$ and $Y=[0,2]$ Lebesgue measure. Let
$$
(Tf)(y)=\int_0^1 f(x)\,dx \qquad (y\in Y).
$$
The $L^1(X)\to L^\infty(Y)$ norm is $1$ and the $L^\infty(X)\to L^1(Y)$ norm is $2$. Integration gives the first bound and the length of $Y$ gives the second. The constant input $1$ attains both. At $\theta=1/2$ both intermediate exponents are $2$, and the predicted bound $\sqrt{2}$ is again attained by $1$.

For a simple approximation to $f(x)=x$, take $s_N(x)=k/N$ on $[k/N,(k+1)/N)$ for $0\le k<N$, and set $s_N(1)=1$. The squared $L^2$ error is $N\int_0^{1/N}t^2\,dt=1/(3N^2)$. The output $Ts_N$ is the constant $(N-1)/(2N)$, converging in $L^2(Y)$ to the constant $1/2$. Changing $f(1)$ to any complex value preserves the input class and the answer. The constant output class also allows arbitrary changes at any single point of $Y$.

**2. Averaging on an infinite union of unit intervals.** On $X=Y=[0,\infty)$ with Lebesgue measure, let $I_n=[n-1,n)$ for $n\ge1$. Put $(Pf)(x)=\int_{I_n} f(t)\,dt$ for $x\in I_n$. This is defined on $L^1+L^\infty$ since each $I_n$ has finite measure. Changing a representative on a null set changes none of the cell integrals. Summing the absolute values of those integrals gives the $L^1\to L^1$ bound $1$. Taking their supremum gives the $L^\infty\to L^\infty$ bound $1$. Indicators of single cells give equality in both estimates, as well as in the interpolated $L^2\to L^2$ estimate.

For $f=\sum_{n\ge1}n^{-1}\mathbf 1_{I_n}$, we have $Pf=f$. Its zero-filled truncation to the first $N$ cells is simple and has squared $L^2$ error $\sum_{n>N}n^{-2}$, between $1/(N+1)$ and $1/N$ by the integral test. The $L^1$ integral diverges by the harmonic series, so $f$ illustrates an intermediate class outside one endpoint. Changes at the set of cell boundaries leave the norms and integrals unchanged. For comparison, the constant $1$ has $L^\infty$ distance at least $1$ from any simple function whose nonzero set has finite measure, since its complement has infinite measure.

## Definitions

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be σ-finite measure spaces. Write $L^0(X)$ for the vector space of finite complex measurable functions modulo equality almost everywhere. Every a.e. measurable function under consideration is represented by a measurable function, including on a space whose measure is incomplete. In expressions involving integration or level sets we use measurable representatives. Changing one on a null set preserves the class, the norm and any integral that exists. For $1\le r<\infty$ set $\|f\|_r=(\int_X |f|^r\,d\mu)^{1/r}$, and set $\|f\|_\infty=\operatorname{ess\,sup}_X |f|$. The space $L^r(X)$ comprises the classes with finite norm. We use $1/\infty=0$ and $1/r'=1-1/r$. The same conventions apply on $Y$.

For two exponents $r_0,r_1$, define $L^{r_0}+L^{r_1}$ inside $L^0$ by sums of endpoint classes. Give it the norm
$$
 \|f\|_{L^{r_0}+L^{r_1}}
 =\inf_{f=f_0+f_1}\bigl(\|f_0\|_{r_0}+\|f_1\|_{r_1}\bigr).
$$
Each decomposition is an equality of classes. To see definiteness, on every measurable $E$ of positive finite measure, Hölder gives
$$
 \|u\|_{L^1(E)}\le \mu(E)^{1-1/r}\|u\|_r \qquad (u\in L^r(X)).
$$
For $r=1$ use restriction, and for $r=\infty$ integrate the essential bound. Applying the inequality to both summands bounds the $L^1(E)$ norm by the sum-space norm times the larger of the two constants. Vanishing on every set in a countable finite-measure exhaustion of $X$ is vanishing almost everywhere. Null sets of the exhaustion contribute zero to the restricted integral. Homogeneity follows by scaling decompositions and the triangle inequality by adding them. The same restriction bound holds on $Y$ with $\nu$.

A **simple function** has finite range and measurable fibers. In the common finite-exponent core we use simple functions whose nonzero sets have finite measure. Their classes form a vector space and belong to every $L^r$, including $L^\infty$. For finite $r$, their density is the existing finite-measure simple density theorem. One can see the scalar approximation on an exhaustion $X_N\uparrow X$ by truncating $f$ to $X_N\cap\{|f|\le N\}$ and quantizing its bounded values there. The error from truncation tends to zero by dominated convergence. A uniform quantization error at most $\delta$ on $X_N$ costs at most $\delta\mu(X_N)^{1/r}$ in norm. At infinity we use all simple classes, with no support restriction. An $L^\infty$ class admits a representative bounded everywhere after setting it to zero on the null superlevel set of its essential supremum. Quantizing the bounded complex disk produces uniform approximants. [Finite-measure simple density](14-masullos-trace-formula-route.md#144231-finite-measure-simple-functions-in-lp)

## Two measure-theoretic lemmas

**Lemma 1 (compatible endpoints and the intermediate inclusion).** Two complex linear maps $T_j:L^{p_j}(X)\to L^{q_j}(Y)$ induce a single linear map $T:L^{p_0}(X)+L^{p_1}(X)\to L^{q_0}(Y)+L^{q_1}(Y)$ with these restrictions exactly when $T_0f=T_1f$ in $L^0(Y)$ for every $f$ in the input intersection. If the endpoint bounds have constants $M_j$, then the sum-space operator has norm at most $\max(M_0,M_1)$. For every $p$ between $p_0$ and $p_1$, the inclusion of $L^p$ into the input sum is continuous.

**Proof.** Define $Tf=T_0f_0+T_1f_1$. If $f_0+f_1=g_0+g_1$, the class $h=f_0-g_0=g_1-f_1$ belongs to the intersection. The difference of the two candidate outputs is $T_0 h-T_1 h=0$. Linearity and uniqueness follow from the formula, and restrictions of one map agree on the intersection. The endpoint bounds and the infimum give the sum norm estimate.

Write $r=\min(p_0,p_1)$ and $s=\max(p_0,p_1)$. When $p=r$ or $p=s$, the inclusion follows by using a single summand. Otherwise normalize $\|f\|_p=1$ and split at $|f|=1$. On $\{|f|>1\}$, $|f|^r\le |f|^p$, so that part has $L^r$ norm at most $1$. On $\{|f|\le1\}$ use $|f|^s\le |f|^p$ for finite $s$, or use the bound $1$ in $L^\infty$ for $s=\infty$. Rescaling gives $\|f\|_{L^{p_0}+L^{p_1}}\le 2\|f\|_p$, including the zero class. $\square$

**Lemma 2 (recovering the norm from simple tests).** Suppose $h$ is integrable on each measurable set of finite measure in $Y$. Let $1\le q\le\infty$ and $C\ge0$. If
$$
 \left|\int_Y h w\,d\nu\right|\le C\|w\|_{q'}
 \quad\text{for every simple } w \text{ with finite-measure nonzero set},
$$
then $h\in L^q(Y)$ and $\|h\|_q\le C$.

**Proof.** A bounded measurable $w$ supported in a finite-measure set $E$ can be quantized there and set to zero off $E$. Its simple approximants converge in $L^{q'}$ by the uniform error estimate, also when $q'=\infty$. The error of the integral is at most the uniform error times $\int_E |h|\,d\nu$. The same inequality thus holds for these bounded tests.

Write $\omega=\overline h/|h|$ where $h\ne0$ and set $\omega=0$ at zeros. If $1<q<\infty$, let $Y_n\uparrow Y$ be a finite-measure exhaustion, put $E_n=Y_n\cap\{|h|\le n\}$ and test with $w=\mathbf 1_{E_n}\omega |h|^{q-1}$. With $A_n=\int_{E_n}|h|^q\,d\nu$, the inequality becomes $A_n\le C A_n^{1/q'}$. For $A_n>0$ this gives $A_n^{1/q}\le C$, and the same bound holds if $A_n=0$. Monotone convergence gives the desired bound on $Y$. At $q=1$, test with $\mathbf 1_{Y_n}\omega$, whose $L^\infty$ norm is at most $1$. The integral is $\int_{Y_n}|h|\,d\nu$, so monotone convergence again gives the bound.

At $q=\infty$, if $\{|h|>C+\varepsilon\}$ has positive measure for some $\varepsilon>0$, it has a subset $E$ of positive finite measure by intersection with an exhaustion set. The test $w=\mathbf 1_E\omega/\nu(E)$ has $L^1$ norm $1$, and the pairing is greater than $C+\varepsilon$. Thus every such superlevel set is null. Using $\varepsilon=1/n$ shows $|h|\le C$ almost everywhere and directly gives $\|h\|_\infty\le C$. $\square$

## The Riesz–Thorin theorem

**Theorem (classical, [Expository]).** Let $1\le p_0,p_1,q_0,q_1\le\infty$. Let
$$
 T:L^{p_0}(X)+L^{p_1}(X)\longrightarrow L^{q_0}(Y)+L^{q_1}(Y)
$$
be complex linear and suppose its restrictions satisfy $\|Tf\|_{q_j}\le M_j\|f\|_{p_j}$ for $f\in L^{p_j}(X)$, where $M_0,M_1$ are finite and nonnegative. For $0<\theta<1$ define
$$
 \frac1{p_\theta}=\frac{1-\theta}{p_0}+\frac{\theta}{p_1},
 \qquad
 \frac1{q_\theta}=\frac{1-\theta}{q_0}+\frac{\theta}{q_1}.
$$
Then $T$ restricts to a bounded operator $L^{p_\theta}(X)\to L^{q_\theta}(Y)$ and
$$
 \|Tf\|_{q_\theta}\le M_0^{1-\theta}M_1^\theta\|f\|_{p_\theta}.
$$
At $\theta=0,1$ the statement is the corresponding supplied bound.

**Proof on simple functions.** Abbreviate $p=p_\theta$ and $q=q_\theta$. If $p<\infty$, use input simple functions with finite-measure nonzero set. If $p=\infty$, both input endpoints are $\infty$, so use all simple functions on $X$. In either case use simple output tests with finite-measure nonzero set. The inputs are in both endpoint domains. If either $M_j=0$, the bound at that endpoint gives $Tf=0$ on the input core, as an a.e. class. Since both interpolation weights are positive, the claimed constant is then zero. The extension argument below applies also in that case.

Assume $M_j>0$. Choose $\|f\|_p=1$ and $\|w\|_{q'}=1$. The zero classes give zero pairings by linearity. Write $f=\sum_k a_k\mathbf 1_{A_k}$ and $w=\sum_l b_l\mathbf 1_{B_l}$ with disjoint measurable nonzero fibers in each sum. Drop null fibers. For a nonzero fiber value $c$ of a simple class of interpolated exponent $r<\infty$, with endpoint exponents $r_0,r_1$, use the coefficient
$$
 c(z)=\frac{c}{|c|}
 \exp\left(r\left(\frac{1-z}{r_0}+\frac{z}{r_1}\right)\log |c|\right).
$$
The exponent is affine in the complex parameter $z$, with a real logarithm of a positive number. Zero values stay zero on the whole plane. At $z=\theta$ this recovers $c$. On the line $z=j+it$, the modulus on each nonzero fiber is $|c|^{r/r_j}$ for finite $r_j$. The $r_j$-th power of the norm is the sum of $|c|^r$ weighted by the measures of the fibers, which equals $1$. If $r_j=\infty$, the modulus is $1$ on the nonzero fibers and hence the endpoint norm is $1$. When $r=\infty$, both endpoints are $\infty$ and we use the original unit simple function as a constant family. In every case each coefficient is bounded on the closed strip, because its modulus depends only on $\Re z$ and is continuous for $0\le\Re z\le1$.

Apply this construction to $f$ with input exponents $p_0,p_1$ and to $w$ with $q_0',q_1'$, since $1/q'=(1-\theta)/q_0'+\theta/q_1'$. Denote the resulting families by $f_z,w_z$. Use the bilinear integral pairing to define
$$
 F(z)=\int_Y (T f_z) w_z\,d\nu
     =\sum_{k,l} a_k(z)b_l(z)\int_{B_l} T\mathbf 1_{A_k}\,d\nu.
$$
Each $\mathbf 1_{A_k}$ belongs to both input endpoints, even when an $A_k$ has infinite measure in the double-$L^\infty$ input case. Each $B_l$ has finite measure. The local $L^1$ estimate makes every coefficient integral finite and representative independent. Thus $F$ is an entire finite sum and is bounded on the closed strip. If a Hermitian pairing is preferred, start with the conjugate of the desired output test as the initial value of $w_z$. Conjugating the moving family inside $F$ would generally change holomorphic dependence to antiholomorphic dependence.

For every real $t$, Hölder and the endpoint estimate give
$$
 |F(j+it)|\le \|T f_{j+it}\|_{q_j}\|w_{j+it}\|_{q_j'}
 \le M_j \qquad (j=0,1).
$$
These are bounds on the same scalar function because both endpoint restrictions act as $T$ on the simple input families. The bounded three-lines theorem gives $|F(\theta)|\le M_0^{1-\theta}M_1^\theta$. Scaling the inputs and the tests gives the hypothesis of Lemma 2 for $h=Tf$ with $C=M_0^{1-\theta}M_1^\theta\|f\|_p$. Since $Tf$ belongs to both endpoint spaces on the core, it is integrable on finite-measure sets. Lemma 2 proves the full output bound on the core, with the essential-supremum argument when $q=\infty$. [Bounded three lines](04-vertical-strip-phragmen-lindelof.md#two-different-boundary-bounds)

**Passage to all classes.** Put $K=M_0^{1-\theta}M_1^\theta$. If $p<\infty$, take a sequence $f_n$ in the finite-measure simple core converging to $f$ in $L^p(X)$. Linearity and the core bound give $\|Tf_n-Tf_m\|_q\le K\|f_n-f_m\|_p$. By completeness of $L^q(Y)$, including $q=\infty$, $Tf_n$ has a limit $g$ in that norm. Applying the same inequality to two approximating sequences yields the same $g$. Norm limits preserve addition and scalar multiplication, and $\|g\|_q\le K\|f\|_p$ follows by taking limits in the core bound. Any bounded operator on $L^p$ that agrees with $T$ on the core must have these same limits. This proves uniqueness of the bounded extension from the core.

To identify $g$, Lemma 1 implies $f_n\to f$ in the input sum norm and $Tf_n\to Tf$ in the output sum norm. For every finite-measure exhaustion set in $Y$, the sum norm controls the restricted $L^1$ norm. So does the $L^q$ norm. The restrictions of $Tf$ and $g$ are therefore limits of the same sequence in the same $L^1$ space. They agree there, and the countable exhaustion gives equality in $L^0(Y)$. Hence the extension is the restriction of the originally given $T$. [Riesz–Fischer completeness](02-functional-equations-and-primitive-characters.md#lp-riesz-fischer-completeness)

If $p=\infty$, the original input sum is already $L^\infty(X)$. For $f$ in this domain choose arbitrary bounded simple approximants in $L^\infty$ norm, allowing infinite-measure nonzero sets. The core estimate gives a limit $g$ in $L^q$ and $\|g\|_q\le K\|f\|_\infty$. The existing endpoint estimate, for example the one into $L^{q_0}$, gives $Tf_n\to Tf$ in $L^{q_0}$. Comparing the two limits in restricted $L^1$ on the exhaustion again gives $g=Tf$ as a class. The result in this branch is the bound on $T$ on its original domain, all of $L^\infty(X)$. $\square$

## Notes

**Compatibility can fail even on the unit interval.** On $[0,1]$ take $T_0=0$ on $L^1$ with output in $L^1$ and $T_1=I$ on $L^\infty$ with output in $L^\infty$. Both endpoint estimates hold with constant $1$ and their exact norms are $0$ and $1$. On the common input $1$ they give different classes. Assigning the input decomposition $1+0$ or $0+1$ gives different outputs, so there is no single operator with those restrictions. The strip proof cannot use these two estimates as boundary estimates for the pairing built from either prescribed map.

**Where the measure enters.** In the matrix lesson the pairing has fixed entries and a finite sum. Here the fixed entries are integrals of output classes on finite-measure sets. The coefficient sum needs no exchange of differentiation and integration. σ-finiteness permits a positive-measure superlevel set to be tested on a finite-measure piece, and permits local identities to return to one global a.e. class. The $q=\infty$ argument uses only the essential bound, even when pointwise values of a chosen representative exceed it.

**Chapter 14 and the source boundary.** In the Bochner construction, the $L^2$ translation operator has an a.e. representative, finite output restrictions give local $L^1$, and equality of representatives gives equality of classes. These are the same measure-theoretic tools used here. The Young companion supplies separate convolution estimates and the Bochner sections prove the convolution representative identities. The general interpolation theorem on this page is a classical Expository proof. The pinned source ledger records the Lean definitions and proof bodies for the measure-theoretic tools, alongside the older matrix and three-lines inputs. [Bochner production](14-masullos-trace-formula-route.md#bochner-production-of-convolution-and-its-representatives) · [Young companion](14-young-convolution.md) · [Source ledger](../sources/SOURCES.md#ch14-lp-interpolation-sources)
