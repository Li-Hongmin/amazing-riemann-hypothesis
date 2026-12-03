# Lusin’s theorem on large compact sets

[Expository] A measurable complex function on a finite Radon space becomes continuous when its domain is restricted to a suitable compact set of almost full measure. “Continuous” here uses the topology of the retained set. The original function can still be discontinuous at every point of the ambient space.

## Motivation from the Gamma integral

The Euler kernel $x\mapsto e^{-x}x^{s-1}$ is already continuous for $x>0$. In the pinned proof of `Complex.GammaIntegral_convergent`, continuity on that ray gives almost-everywhere strong measurability for Lebesgue measure restricted to the ray. A separate argument compares the norm with $e^{-x}x^{\Re s-1}$ and integrates that real function. The A2 Hecke–Mellin substitution uses the resulting `IntegrableOn` proof. The finite-measure theorem below addresses the reverse question in a different setting: given a measurable function, where can we recover continuity? The full positive ray with Lebesgue measure has infinite mass. [Euler’s integral in Chapter 2](02-functional-equations-and-primitive-characters.md#2323-eulers-integral-for-gamma-convergence-at-both-ends-and-what-gamma_eq_integral-actually-proves) · [Fixed-source record](../sources/SOURCES.md#ch02-lusin-large-compact-sources)

## Two examples

**The rational indicator.** On $[0,1]$ with Lebesgue measure, let $f=\mathbf 1_{\mathbb Q\cap[0,1]}$. Rational and irrational points occur in every relative neighborhood, including neighborhoods of the two endpoints, so $f$ is discontinuous everywhere. Enumerate the rational points as $q_1,q_2,\ldots$. For $\eta=\min(\varepsilon,1)$ put
$$
r_j=\eta\,2^{-j-2},\qquad U_j=(q_j-r_j,q_j+r_j)\cap[0,1],
\qquad K=[0,1]\setminus\bigcup_{j\ge1} U_j .
$$
The $U_j$ are relatively open, so $K$ is compact. The discarded measure is at most $\sum_{j\ge1}2r_j=\eta/2<\varepsilon$. For instance, $\varepsilon=1/8$ leaves measure at least $15/16$. Every rational point is removed and $f|_K=0$. The very same $f$ represents the zero element of each Lebesgue $L^p$, even though this representative has no ambient continuity points.

**An unbounded endpoint function.** Put $f(0)=0$ and $f(x)=1/x$ for $0<x\le1$. For $\varepsilon>0$ let $\delta=\min(\varepsilon/2,1/2)$ and $M=1/\delta$. Define $f_M(0)=M$ and $f_M(x)=\min(1/x,M)$ for $x>0$. This truncation is constant on $[0,\delta]$ and continuous across $\delta$. On $K=[\delta,1]$ one has $f=f_M$, and the lost measure is $\delta<\varepsilon$. For $\varepsilon=1/8$, take $M=16$, retain $[1/16,1]$ and spend $1/16$ of the $1/8$ budget. On this same $K$ the finite-valued functions
$$
x\longmapsto 2^{-n}\lfloor 2^n f_M(x)\rfloor
$$
have error strictly below $2^{-n}$, including at $x=\delta$, where the error is zero. Their jump boundaries need care if one uses them to *prove* continuity by uniform limits. The compact-fibre lemma below supplies that step for arbitrary measurable functions. Here the explicit truncation proves continuity on $K$ directly. The integral of $|f|$ is infinite, since $\int_a^1 dx/x=-\log a$ as $a\downarrow0$.

## Definitions and regularity input

Let $X$ be locally compact, second-countable and Hausdorff. We use a finite Radon measure $\mu$ on the Borel $\sigma$-algebra $\mathcal B(X)$, with the Borel convention that completeness is optional. The regularity input is compact inner regularity on measurable sets. In the Borel case, for each $A\in\mathcal B(X)$ and $\rho>0$ there is a compact $C\subseteq A$ with $\mu(A\setminus C)<\rho$. All such compact sets are closed in $X$. If regularity is stated using compact inner approximation of open sets and open outer approximation of Borel sets, the finite-measure passage to Borel sets is supplied by the book’s regularity discussion. [Compact inner approximation in Chapter 3](03-landau-window-criterion.md#from-compact-exhaustions-to-radon-inner-regularity) · [Chapter 14 regularity and continuous density](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle)

A measurable function has measurable inverse images of open sets in $\mathbb C$. A simple function is measurable with finite range. Its fibres over individual values are measurable, since singletons in $\mathbb C$ are closed. For $K\subseteq X$, $f|_K$ is a function on $K$ with the subspace topology. Its continuity means that, for any open $V\subseteq\mathbb C$, $K\cap f^{-1}(V)$ is open in $K$.

## Compact fibres of one simple function

**Lemma.** Suppose $A\subseteq X$ is Borel, $u$ is a simple function on $A$ for the trace Borel $\sigma$-algebra, and $\rho>0$. There is a compact $L\subseteq A$ with $\mu(A\setminus L)<\rho$ on which $u$ is continuous.

**Proof.** If $A=\varnothing$, take $L=\varnothing$. Otherwise let $c_1,\ldots,c_m$ be the distinct values of $u$, and put $A_j=\{x\in A:u(x)=c_j\}$. Apply inner regularity to each Borel $A_j$ to find compact $C_j\subseteq A_j$ with $\mu(A_j\setminus C_j)<\rho/m$. Set $L=\bigcup_{j=1}^m C_j$. This is compact and
$$
\mu(A\setminus L)=\sum_{j=1}^m\mu(A_j\setminus C_j)<\rho.
$$
Each $C_j$ is closed in $L$, and its complement there is the union of the other finitely many closed pieces. Thus $C_j$ is also open in $L$. The preimage of an open set under $u|_L$ is the union of the $C_j$ whose values it contains. $\square$

## Lusin’s theorem and proof

**Theorem (Lusin).** Let $X$ and $\mu$ be as above and let $f:X\to\mathbb C$ be Borel measurable. For every $\varepsilon>0$ there is a compact $K\subseteq X$ such that
$$
\mu(X\setminus K)<\varepsilon\qquad\text{and}\qquad f|_K\text{ is continuous}.
$$
The same conclusion holds for the specified pointwise function if $f$ is measurable for the completion of $\mu$ or has a Borel measurable representative equal to it almost everywhere. [Paper] Nikolai Lusin proved an interval version in 1912. [Fremlin, §§256F and 418J](../sources/SOURCES.md#ch02-lusin-large-compact-sources)

**Proof for a Borel function.** The measurable sets $\{|f|>m\}$ decrease to the empty set as the integer $m$ tends to infinity, because each $f(x)$ is a finite complex number. Continuity from above for the finite measure gives an integer $M\ge1$ such that the Borel set $A=\{|f|\le M\}$ satisfies $\mu(X\setminus A)<\varepsilon/4$. Take a compact $K_0\subseteq A$ with $\mu(A\setminus K_0)<\varepsilon/4$. This provides a compact starting domain even for noncompact $X$.

For every integer $n\ge1$ use a dyadic grid on $A$. More explicitly, define
$$
u_n(x)=2^{-n}\bigl(\lfloor 2^n\Re f(x)\rfloor
                 +i\lfloor 2^n\Im f(x)\rfloor\bigr).
$$
The coordinate floors have Borel half-open interval fibres and take finitely many values on $A$. Thus each $u_n$ is a simple function on $A$. Each coordinate error has absolute value less than $2^{-n}$, giving $|f(x)-u_n(x)|<\sqrt{2}\,2^{-n}$ for all $x\in A$. The half-open convention also assigns every point on the grid boundaries to exactly one fibre.

Apply the lemma with budget $\rho_n=\varepsilon\,2^{-n-2}$ to choose compact $L_n\subseteq A$ where $u_n$ is continuous, with $\mu(A\setminus L_n)<\rho_n$. Use the same set for every approximation by taking
$$
K=K_0\cap\bigcap_{n\ge1}L_n .
$$
Each $L_n$ is closed in $X$, so $K$ is closed in the compact set $K_0$ and is compact. The measure estimate is
$$
\begin{aligned}
\mu(X\setminus K)
&\le \mu(X\setminus A)+\mu(A\setminus K_0)
       +\sum_{n\ge1}\mu(A\setminus L_n)\\
&< \varepsilon/4+\varepsilon/4+\varepsilon/4
 = 3\varepsilon/4<\varepsilon .
\end{aligned}
$$
Each $u_n|_K$ is continuous by restriction from $L_n$. The grid error gives uniform convergence to $f|_K$. To see continuity directly, fix $x\in K$ and $\tau>0$. Choose $n$ so that $\sqrt{2}\,2^{-n}<\tau/3$, then choose a relative neighborhood of $x$ in $K$ where $|u_n(y)-u_n(x)|<\tau/3$. The two uniform endpoint errors and this middle difference give $|f(y)-f(x)|<\tau$. $\square$

**Completion and almost-everywhere representatives.** A completed-measurable set $E$ has a Borel representative $B$ with $E\mathbin{\triangle}B\subseteq N$ for a Borel null set $N$. The Borel subset $B\setminus N$ lies inside $E$ and has the same completed measure. Apply the existing compact inner regularity to $B\setminus N$ to obtain the compact inner approximation with the same error bound for $E$. The measurable tail and each measurable fibre in the proof can therefore be taken in the completed $\sigma$-algebra. The proof therefore gives continuity for the actual values of the completed-measurable function on the retained compact set.

If a Borel function $g$ is given with $f=g$ off a subset of a Borel null set $N$, first obtain a compact $K'$ for $g$ with loss $<\varepsilon/2$. Then take a compact $K\subseteq K'\setminus N$ with $\mu((K'\setminus N)\setminus K)<\varepsilon/2$. The mass of $K'\cap N$ is zero, so $\mu(X\setminus K)<\varepsilon$, and pointwise equality on $K$ gives $f|_K=g|_K$. A property of a class modulo null sets becomes a statement about a specified restriction only after arranging that pointwise equality. [The completed measure and null sets](03-landau-window-criterion.md#completing-a-borel-measure-and-transporting-integrals)

## Notes on what each theorem delivers

| Result | Input | Output |
| --- | --- | --- |
| Lusin’s theorem here | A single measurable function and a finite compact-inner-regular measure | Exact values of that function on a compact set with small lost measure, with continuity in the subspace topology |
| [Urysohn cutoffs](14-masullos-trace-formula-route.md#14424-urysohn-cutoffs-with-finite-measure) | Disjoint closed sets in a normal space | A continuous function on the whole space taking prescribed values $0$ and $1$ on the two closed sets |
| [Egorov’s theorem](02-functional-equations-and-primitive-characters.md#finite-measure-converse-and-subsequence-criterion) | A sequence converging almost everywhere on a finite measure space, with measurable error tests | Uniform convergence off a measurable set of arbitrarily small measure |
| [Continuous density in $L^p$](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle) | An $L^p$ class and the hypotheses of the density theorem | A continuous approximant with small $L^p$ error |

Egorov controls the convergence of a given sequence. For the constant sequence $f_n=\mathbf 1_{\mathbb Q\cap[0,1]}$, the convergence is uniform on the entire interval, while the limit there is everywhere discontinuous. In the Lusin proof, continuity enters through the finite clopen fibres and uniform convergence comes from the grid estimate. One can also start with pointwise simple approximants, use Egorov to get uniform convergence on a large measurable set, then use regularity for compactness and for continuity of the simple terms.

The pinned Chapter 14 density proof uses inner closed and outer open approximations and a Urysohn cutoff for each indicator, then works in the norm of $L^p$. A norm estimate permits error at every point. For example, approximating the rational indicator by the constant $t$ on $[0,1]$ gives $L^p$ error $|t|$ for $1\le p<\infty$, while for $0<t<1$ the set of exact agreement is empty. The endpoint example above has a Lusin compact set even though it is outside $L^1$. [Chapter 14 density proof](14-masullos-trace-formula-route.md#14423-continuous-functions-are-dense-in-l2-of-the-circle)

**Vitali–Carathéodory.** The preceding Chapter 2 majorant theorem gives a semicontinuous pointwise bound with a small integral excess. Here the requirement is exact agreement on a retained compact set and continuity inside it. [The majorant proof](02-functional-equations-and-primitive-characters.md#2325-the-vitalicarathéodory-majorant-lower-semicontinuous-upper-bounds-for-integrable-functions-and-what-the-one-sided-fundamental-theorem-takes-from-them)

**Whole-space extension.** To obtain $F:X\to\mathbb C$ continuous with $F=f$ on $K$, use a separate extension theorem. A locally compact Hausdorff space is regular, and a second-countable regular Hausdorff space is metrizable by the Urysohn metrization theorem. A metrizable space is normal. Since $K$ is closed and the real and imaginary parts of $f|_K$ are continuous and bounded on it, the real Tietze extension theorem applies to each part. Their complex combination is the required $F$. The constant zero function handles $K=\varnothing$. [Tao, Remark 9](https://terrytao.wordpress.com/2010/09/19/245a-notes-2-the-lebesgue-integral/)

**Hypothesis boundaries.** If arbitrary functions on $[0,1]$ admitted such restrictions with arbitrarily small outer measure loss, choose $K_n$ with loss less than $2^{-n}$ for each $n$. Their union is Borel and conull. Each inverse image of an open set meets $K_n$ in the intersection of $K_n$ with an ambient open set, so it is Borel on the union. The remaining part lies in a null set and is measurable for the completion. This would make every such function Lebesgue measurable, which fails for the indicator of a Vitali set.

Even $f=0$ requires compact sets of arbitrarily nearly full mass. For a finite Borel example without that regularity, take an uncountable set with the co-countable topology. The Borel sets are exactly the countable and co-countable sets. Giving these measure $0$ and $1$, respectively, is countably additive. Every compact set is finite: from an infinite subset choose distinct $x_1,x_2,\ldots$ in it, and the increasing open sets obtained by deleting $\{x_n,x_{n+1},\ldots\}$ cover it with no finite subcover. Thus every compact set loses mass $1$. This space also falls outside the Hausdorff and second-countable setting of the theorem. Within the stated topological class, finite Borel measures have the regularity used here. Finiteness of total mass also matters for the global compact conclusion. On $\mathbb R$ with Lebesgue measure every compact set has complement of infinite measure, even for $f=0$.

**A separate name in Chapter 3.** Lusin separation concerns disjoint analytic sets and a Borel separator. Lusin–Souslin concerns Borel images under injective maps with the stated standard Borel or Polish hypotheses. Neither uses a measure-loss parameter. The change-of-variables discussion uses the measurable-image theorem. [Lusin separation and injective Borel images](LUSIN_SEPARATION_AND_INJECTIVE_BOREL_IMAGES_TEXTBOOK_EN.md)

[Chapter 2 measure reading sequence](02-functional-equations-and-primitive-characters.md#finite-measure-converse-and-subsequence-criterion) · [Sources and verification scope](../sources/SOURCES.md#ch02-lusin-large-compact-sources)
