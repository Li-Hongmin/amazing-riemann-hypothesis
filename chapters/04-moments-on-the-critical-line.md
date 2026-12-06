# Moments of the zeta function on the critical line

> **[Expository]** This companion proves the classical two-term second moment and a fourth-moment upper bound with an absolute constant valid for every $T\ge2$. The fourth-moment bound supplies [(4M) in the Ingham zero-density argument](04-ingham-zero-density.md#ingham-fourth-moment-input). Ingham's sharper fourth-moment asymptotic is recorded from the literature. [Sources and declaration map](../sources/SOURCES.md#ch04-critical-line-moments-sources)

## Motivation

The approximate functional equation replaces $\zeta(\tfrac12+it)$ by two sums of length about $\sqrt{t/(2\pi)}$. Squaring one of those sums makes a Dirichlet polynomial of length about $t/(2\pi)$. Its mean square over an interval of length comparable to $t$ can still be controlled by the Montgomery–Vaughan mean value theorem. The coefficients now count factorizations, so the fourth moment needs a bound for divisor squares. The moving endpoint of the sum requires a separate argument.

For the second moment we want the coefficient of $T$ as well as that of $T\log T$. A smooth formula for the product of the two conjugate zeta values makes that coefficient visible as a residue. The non-diagonal terms then have enough oscillation after integration.

## Examples

The square of $\sum_{n\le3}n^{-1/2-it}$ has frequencies indexed by $k=1,2,3,4,6,9$ and coefficients $r(k)/\sqrt k$, where $r(k)=1,2,2,1,2,1$ respectively. The diagonal in its mean square is $\sum_k r(k)^2/k=193/36$ times the interval length. In particular the terms $(2,3)$ and $(3,2)$ are combined before taking the square of the coefficient. For $k=4$ there is only the pair $(2,2)$, while the unrestricted divisor count is $d(4)=3$.

A moving prefix of the eight slots $12,\ldots,19$ that ends at $18$ is the sum over the three blocks $[12,15]$, $[16,17]$ and $\{18\}$. There is at most one block of each length $4,2,1$. Blocks of a given length across the full array are disjoint. The product identity $12\cdot20=15\cdot16$ shows why, even for a short block such as $12,\ldots,20$, the diagonal contains more than the two permutations of a fixed pair.

At $t=16\pi$ the scale in the smoothed second moment is $\tau=t/(2\pi)=8$. The pair $(m,n)=(2,4)$ sits at the centre of the weight, $V(1)=1/2$. The diagonal coefficient from the pole is $\log8+2\gamma$. The weight and the pole calculation are derived below.

## Definitions and inputs

Set $s_t=\tfrac12+it$, $M_j(T)=\int_0^T\lvert\zeta(s_t)\rvert^j\,dt$ and $d(n)=\sum_{a\mid n}1$. All logarithms are natural. The notation $\int_{(c)}$ means an upward integral on $\Re w=c$.

- For $t\ge2\pi$ put $P(t)=\sum_{n\le\sqrt{t/(2\pi)}}n^{-s_t}$. The symmetric approximate functional equation gives $\zeta(s_t)=P(t)+\chi(s_t)\overline{P(t)}+E(t)$, $\lvert\chi(s_t)\rvert=1$ and $\lvert E(t)\rvert\le73(t/(2\pi))^{-1/4}$. The same page supplies conjugation and the functional equation, which give $\Lambda(s)=\Lambda(1-s)$ for $\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)$. [Approximate functional equation, Lemma 1 and Theorems 1–2](03-riemann-siegel-turing.md#the-approximate-functional-equation)
- For a fixed polynomial $\sum_{k\le K}a_k k^{-it}$ and an interval of length $H$, the integral of its squared modulus is at most $(H+2\pi K)\sum_k\lvert a_k\rvert^2$. [Mean value theorem, Theorem 3](04-mean-value-dirichlet-polynomials.md#mvt-theorem)
- The continuation has a simple pole of residue $1$ at $s=1$. On $\Re s>0$ away from the pole, $\lvert\zeta(s)\rvert\le 1+\lvert s-1\rvert^{-1}+\lvert s\rvert(1+1/\Re s)$. In particular $\lvert\zeta(s_t)\rvert\le3\lvert t\rvert+5$. [Truncated explicit formula, inputs (I3)–(I4)](04-truncated-explicit-formula-pnt.md#definitions-and-inputs)
- For the smooth second-moment calculation we use the log-Gamma expansion through $1/(12z)$ with $O(\lvert z\rvert^{-2})$ remainder on any closed subsector of $\lvert\arg z\rvert<\pi$, and its modulus estimate on fixed vertical strips. [Stirling, Theorem 5 and Corollary 6](02-stirling-in-a-sector.md#theorem-5-the-second-term-112s)

## Divisor squares and products in a short block

**Lemma 1 (Ramanujan's identity).** For $\Re s>1$,
$$
\sum_{n\ge1}d(n)^2 n^{-s}=\frac{\zeta(s)^4}{\zeta(2s)}.
$$

*Proof.* At each prime $p$, $d(p^a)=a+1$. The coefficient of $x^a$ in $(1-x^2)(1-x)^{-4}$ is $\binom{a+3}{3}-\binom{a+1}{3}=(a+1)^2$ with the usual zero convention for small $a$. In particular $d(n)^2\le d_4(n)$ by multiplicativity, where $d_4(n)$ counts ordered factorizations into four positive integers. Thus $\sum_n d(n)^2 n^{-\sigma}\le\zeta(\sigma)^4$ for $\sigma>1$. Multiplication of the absolutely convergent Euler factors proves the identity. [Ramanujan, equation (1), p. 81](../sources/SOURCES.md#ch04-critical-line-moments-sources)

**Lemma 2 (explicit divisor-square sums).** For real $X\ge1$,
$$
\sum_{n\le X}d(n)^2\le X(1+\log X)^3,\qquad
\sum_{n\le X}\frac{d(n)^2}{n}\le(1+\log X)^4.
$$

*Proof.* For an ordered pair of divisors $a,b$ of $n$, write $a=gu$, $b=gv$, $g=\gcd(a,b)$ and $n=guvw$. Conversely, $g,u,v,w$ determine the pair and $n$, with $\gcd(u,v)=1$. Dropping coprimality bounds the first sum by $\sum_{g,u,v\le X}\lfloor X/(guv)\rfloor\le X H_X^3$, where $H_X=\sum_{k\le X}1/k\le1+\log X$. For the second sum each tuple has weight $1/(guvw)$. Dropping the product constraint and keeping each factor at most $X$ gives $H_X^4$. The unweighted bound has an archived counterpart used in a spaced zero count below.

**Lemma 3 (short-block product count).** Let $B$ be any block of $L$ consecutive positive integers exceeding $m\ge1$, with $1\le L\le m$. Define $r_B(k)=\#\{(a,b)\in B^2:ab=k\}$. Then
$$
\sum_k\frac{r_B(k)^2}{k}\le 10\frac{L^2}{m^2}(1+\log L).
$$

*Proof.* In the count of ordered quadruples $a,b,c,d\in B$ with $ab=cd$, the cases $a=c$ or $a=d$ contribute at most $2L^2$ before weighting. For all other cases, write $a=gr$, $c=gs$, $b=hs$, $d=hr$, where $\gcd(r,s)=1$ and $g=\gcd(a,c)$. Here $r\ne s$ and $g\ne h$. Interchanging the ordered pairs allows us to count $r<s$ and double the answer. Both $gs$ and $hs$ lie in $B$. Their nonzero difference implies $s\le L-1$. For a given $s$ there are fewer than $s$ choices for $r$, and there are at most $1+(L-1)/s\le 2L/s$ choices each for $g$ and $h$, using only $gs,hs\in B$. There are therefore at most $8L^2\sum_{s\le L}1/s$ quadruples of this kind. Every product exceeds $m^2$. The same argument includes $L=1$, when there are no nontrivial quadruples. Empty blocks have zero contribution. $\square$

## The second moment

<a id="critical-line-second-moment"></a>

**Theorem 4 (Hardy–Littlewood–Ingham).** As $T\to\infty$,
$$
M_2(T)=T\log\frac{T}{2\pi}+(2\gamma-1)T+O(\sqrt T\log T),
$$
where $\gamma=\lim_{N\to\infty}(\sum_{n\le N}1/n-\log N)$. The argument below derives both terms. For the classical statement [Paper], see [Titchmarsh, §2.23, pp. 35–36](../sources/SOURCES.md#ch04-critical-line-moments-sources).

**The smoothing weight.** For $x>0$ define
$$
V(x)=\frac{1}{2\pi i}\int_{(1)}e^{w^2}x^{-w}\frac{dw}{w}.
$$
Absolute convergence on this line gives $V(x)=O(x^{-1})$. Differentiating with respect to $y=\log x$ cancels $1/w$ and gives a Gaussian integral. We can move the differentiated integral to $\Re w=0$, since there is no pole and the horizontal edges decay as $e^{-(\Im w)^2}$ for fixed $y$. The Fourier transform of the Gaussian, $\int_{\mathbb R}e^{-v^2-ivy}\,dv=\sqrt\pi e^{-y^2/4}$, gives $dV(e^y)/dy=-e^{-y^2/4}/(2\sqrt\pi)$. This transform also follows by differentiating the integral and using integration by parts to obtain the differential equation $F'(y)=-yF(y)/2$, with $F(0)=\sqrt\pi$. The limit at $y=+\infty$ is zero. Thus
$$
V(x)=\frac{1}{2\sqrt\pi}\int_{\log x}^\infty e^{-v^2/4}\,dv,\qquad
0\le V(x)\le 1 .
$$

**A smoothed product formula.** Take $t\ge8$, $\tau=t/(2\pi)$, $s=s_t$, $z=s/2$ and
$$
F_t(w)=\frac{\Lambda(s+w)\Lambda(\bar s+w)}
                 {\pi^{-1/2}\Gamma(z)\Gamma(\bar z)},\qquad
R_t(w)=\pi^{-w}\frac{\Gamma(z+w/2)\Gamma(\bar z+w/2)}
                           {\Gamma(z)\Gamma(\bar z)}.
$$
In particular $F_t(0)=\lvert\zeta(s)\rvert^2$, and $F_t(-w)=F_t(w)$ by the functional equation and $1-s=\bar s$. In $-1\le\Re w\le1$ the only possible poles of $F_t$ are the four points $w=\pm\tfrac12\pm it$. For each completed factor these come from the simple pole at $1$ and its image under the functional equation at $0$.

Move the line of $\frac{1}{2\pi i}\int_{(1)}F_t(w)e^{w^2}\,dw/w$ to $(-1)$ on rectangles of height tending to infinity above $t+1$. On their horizontal edges each completed factor has at most polynomial growth there for fixed $t$. Indeed, reflect each argument separately if its real part is below $1/2$. The positive-real-part growth bound and Stirling then apply in a fixed strip. The Gaussian makes the edge integrals vanish. By substitution $w\mapsto-w$, the integral on $(-1)$ is the negative of the integral on $(1)$. The pole at zero from $1/w$ contributes $F_t(0)$. Each of the other residues is $O((1+t)^C e^{\pi t/2-t^2})$ for some absolute $C$. The residue of one completed factor is fixed, the other is at height $\pm 2t$ and has polynomial growth by reflection and Stirling, and division by $\Gamma(z)\Gamma(\bar z)$ costs at most a power of $t$ times $e^{\pi t/2}$. Thus
$$
\lvert\zeta(s)\rvert^2
=\frac{2}{2\pi i}\int_{(1)}
 R_t(w)\zeta(s+w)\zeta(\bar s+w)e^{w^2}\frac{dw}{w}+O(t^{-1}).
$$

Here is the error incurred in replacing $R_t(w)$ by $\tau^w$. Write $w=1+iv$ and $h=w/2$. For $\lvert v\rvert\le t^{1/4}$ the points $z+h,\bar z+h$ and the straight segments to $z,\bar z$ stay in a fixed closed subsector and have modulus comparable to $t$ for large $t$. Substituting $\log(z+h)=\log z+h/z-h^2/(2z^2)+O(\lvert h/z\rvert^3)$ into Stirling gives
$$
\log\Gamma(z+h)-\log\Gamma(z)
=h\log z+\frac{h(h-1)}{2z}+O\!\left(\frac{(1+\lvert h\rvert)^3}{t^2}\right).
$$
The $1/(12z)$ terms change by $O(\lvert h\rvert/t^2)$. The same expansion holds at $\bar z$. Since $1/z+1/\bar z=O(t^{-2})$ and $\log z+\log\bar z=2\log(t/2)+O(t^{-2})$, their sum after subtracting $w\log\pi$ yields
$$
R_t(w)=\tau^w\left(1+O\!\left(\frac{(1+\lvert w\rvert)^3}{t^2}\right)\right).
$$
The logarithmic error is uniformly bounded on the indicated range, which justifies exponentiation. On the whole line $\Re w=1$, the gamma arguments in the numerator have fixed positive real part. The exponential ratio in Stirling is $\exp(\pi t/2-\pi(\lvert t+v\rvert+\lvert t-v\rvert)/4)\le1$. In a bounded height interval one extends the modulus bound by continuity. Hence the ratio is bounded by a polynomial in $1+t+\lvert v\rvert$. The tails $\lvert v\rvert>t^{1/4}$ for both $R_t$ and $\tau^w$ are then smaller than any fixed negative power of $t$ after Gaussian integration. The product of zeta values on $(1)$ is bounded by $\zeta(3/2)^2$. On the central range the integrated error is $O(\tau/t^2)=O(t^{-1})$. Enlarging the absolute constant covers the remaining compact range of $t\ge8$.

On $(1)$ the two Dirichlet series are absolutely summable against the Gaussian, with absolute coefficient sum $\zeta(3/2)^2$ before the factor $\tau$. Interchanging sums and integral now gives
$$
\lvert\zeta(s_t)\rvert^2
=2\sum_{m,n\ge1}\frac{(n/m)^{it}}{\sqrt{mn}}V(2\pi mn/t)+O(t^{-1}).
$$

**The diagonal.** Its contribution at height $t$ is $\frac{2}{2\pi i}\int_{(1)}\zeta(1+2w)e^{w^2}\tau^w\,dw/w$. This interchange follows from $\sum_{n\ge1}n^{-3}<\infty$. Move the contour to $(-1/2)$. The growth bound on real parts $\ge1/4$ and the functional equation with Stirling below $1/4$ give polynomial growth in this strip at large imaginary part. The Gaussian again kills both horizontal edges, and the new line contributes $O(t^{-1/2})$. For the residue, one may obtain the Laurent constant by subtracting the integral $\int_1^\infty x^{-s}\,dx$ from the Dirichlet series. The resulting sum of differences $n^{-s}-\int_n^{n+1} x^{-s}\,dx$ converges locally uniformly for $\Re s>0$ by the derivative bound $O_s(n^{-1-\Re s})$, and equals $\gamma$ at $s=1$. Hence $\zeta(1+2w)=1/(2w)+\gamma+O(w)$ and the residue including the factor $2$ is $\log\tau+2\gamma$.

**The non-diagonal.** For fixed $T\ge8$ the double series is integrable term by term on $[8,T]$, since $V(2\pi mn/t)\ll T/(mn)$. The weight is nonnegative and nondecreasing as a function of $t$. One integration by parts, bounding the derivative integral by the total increase, gives for $m<n$
$$
\left|\int_8^T(n/m)^{it}V(2\pi mn/t)\,dt\right|
\le \frac{2V(2\pi mn/T)}{\log(n/m)} .
$$
For $X\ge1$ the sum over $m<n$, $mn\le X$ of $1/(\sqrt{mn}\log(n/m))$ is $O(\sqrt X\log(2X))$. For $m<n<2m$ use $\log(n/m)\ge(n-m)/n$. Each summand is at most $\sqrt2/(n-m)$, and $m\le\sqrt X$. For $n\ge2m$ use $\log(n/m)\ge\log2$ and $\sum_{n\le X/m} n^{-1/2}\le 2\sqrt{X/m}$, leaving a harmonic sum in $m\le\sqrt X$. Apply this bound first up to $X=T/(2\pi)$ with $V\le1$, and then to shells $2^jX<mn\le2^{j+1}X$ with $V\ll 2^{-j}$ for $j\ge0$. The series of weights $2^{-j/2}(1+j)$ converges. The transposed terms $m>n$ have the same bound, so the integrated non-diagonal is $O(\sqrt T\log T)$.

Finally the integral of the diagonal main term is $T\log(T/(2\pi))+(2\gamma-1)T$ up to a constant from the fixed lower endpoint. The two error integrals are $O(\sqrt T)$ and $O(\log T)$, and on $[0,8]$ the integral is bounded by $8(3\cdot8+5)^2$. This proves Theorem 4. $\square$

## The fourth-moment input for Ingham

<a id="critical-line-fourth-moment"></a>

**Theorem 5 (all-height fourth-moment bound).** For every real $T\ge2$,
$$
M_4(T)\le C_4 T(\log T)^4,
$$
where one admissible constant is
$$
C_4=\frac{29^4}{(\log 2)^4}
+54(1+1/\log 2)^4
 \left(32+\frac{960}{(1-2^{-1/4})^4}+73^4\right).
$$

*Proof.* First take a subinterval $I\subseteq[U,2U]$ with $U\ge2\pi$. Put $x=\sqrt{U/(2\pi)}$, $m=\lfloor x\rfloor$, $b=\lfloor\sqrt2\,x\rfloor$, $N=b-m$. In particular $b^2\le U/\pi$. Because $m\ge1$ and $\sqrt2(m+1)<2m+1$, we have $N\le m$. Write $P(t)=P_0(t)+P_1(t)$, with $P_0(t)=\sum_{n\le m} n^{-s_t}$ and $P_1(t)$ the prefix of the $N$ slots after $m$ ending at $\lfloor\sqrt{t/(2\pi)}\rfloor$.

For any fixed block $B$ of these indices, $D_B(t)=\sum_{n\in B}n^{-s_t}$ satisfies $D_B(t)^2=\sum_{k\le b^2}r_B(k)k^{-1/2-it}$. Its fourth-power integral over $I$ is bounded by $(U+2\pi\max(B)^2)\sum_k r_B(k)^2/k$. For $P_0$, $r_B(k)\le d(k)$ and $m^2\le U/(2\pi)$, so Lemma 2 gives
$$
\int_I\lvert P_0(t)\rvert^4dt\le 2U(1+\log U)^4 .
$$

If $N>0$, pad the slot array to $P=2^J$, the least power of two at least $N$. Padded slots have coefficient zero. At depth $j=0,\ldots,J$ divide the array into aligned blocks of length $L_j=P/2^j$. Binary expansion of the prefix length gives at most one of these blocks at each depth, including the full prefix of length $P$ at depth zero. Consequently
$$
\left\|\max_{0\le r\le N}\left|\sum_{m<n\le m+r}n^{-s_t}\right|\right\|_{L^4(I)}
\le \sum_{j=0}^J
 \left(\sum_{B\text{ at depth }j}\int_I\lvert D_B(t)\rvert^4dt\right)^{1/4}.
$$
Indeed, pointwise each prefix is bounded by the sum of the block maxima, so use the $L^4$ triangle inequality and bound the fourth power of a maximum by the sum of fourth powers. At depth $j$ let $\ell_B$ be the number of actual slots of a block. They are consecutive after deleting the padding, $\ell_B\le m$, and $\sum_B\ell_B^2\le L_jN\le2m^2\,2^{-j}$. The mean value factor for a tail block is at most $3U$, since $b^2\le U/\pi$ gives $U+2\pi b^2\le3U$. Lemma 3 bounds the sum of the fourth-power integrals at depth $j$ by $60 U(1+\log m)2^{-j}$. This proves a bound of $60U(1+\log m)/(1-2^{-1/4})^4$ for the integral of $\lvert P_1\rvert^4$. If $N=0$, the tail vanishes.

The approximate functional equation gives $\lvert\zeta(s_t)\rvert\le2\lvert P_0(t)\rvert+2\lvert P_1(t)\rvert+73$. Use $(a+b+c)^4\le27(a^4+b^4+c^4)$ for nonnegative $a,b,c$ and $1+\log m\le(1+\log U)^4$. We obtain
$$
\int_I\lvert\zeta(s_t)\rvert^4dt
\le 27U(1+\log U)^4
 \left(32+\frac{960}{(1-2^{-1/4})^4}+73^4\right).
$$
For $t\le2\pi<8$ use $\lvert\zeta(s_t)\rvert\le29$, so the initial interval contributes at most $29^4T$. Cover the rest by $[U,2U]\cap[2\pi,T]$ for $U=2\pi\cdot 2^j$, $j\ge0$, $U\le T$. The sum of those $U$ is at most $2T$. Finally $1+\log U\le (1+1/\log2)\log T$ and $1\le(\log T)^4/(\log2)^4$. These bounds give the stated constant. $\square$

**Remarks.** The fourth-moment calculation uses a short-block estimate before summing the prefix levels. A bound that charges every level the divisor-square sum for the whole interval loses the geometric factor. Also, the mean value theorem is applied to polynomials with fixed support on $I$. The moving truncation enters through the pointwise maximum inequality, which holds for every prefix.

**[Paper]** Ingham's fourth-moment asymptotic is $M_4(T)=\frac{1}{2\pi^2}T(\log T)^4+O(T(\log T)^3)$. The source register gives the original attribution and distinguishes the JFM review’s error term from the leading equivalence printed by [Titchmarsh, §2.43, Theorem 25, pp. 40–41](../sources/SOURCES.md#ch04-critical-line-moments-sources).

## The archive comparison

These comparisons concern the pinned A2 proofs for auxiliary characters. The averages are indexed by primes or by primitive characters, and their consumers use prime sums or the existence of a zero in a thin box.

- **Quadratic family [Lean, read].** In A2's `Development/AutomorphicArithmetic/MeanSquareBounds/`, `MeanSqAbs.lean:8–58` expands the square of the weighted Jacobi-symbol sum over a finite prime family $P$. Reciprocity turns a product of two symbols into a symbol with odd squarefree denominator $\mathrm{soutPart}_{m_0}(nn')$. The proof charges trivial denominators, the possible exceptional denominator, and the rest separately. The general-denominator cancellation is an input of this lemma. `SPsqLe.lean:10–171` bounds the diagonal prime-power sums by $Cy\log y$ for $y\ge3$. Its three ranges are cut at $\lfloor\sqrt y\rfloor$ and $\lfloor y\rfloor$, using the primorial bound in the first two ranges and a reciprocal-square prime tail in the last. Both estimates enter `meanSqK.lean:57,139` for the intermediate range of the prime-sum parameter. The book develops the already published proofs in the [thin mean square section](04-bombieri-vinogradov.md#the-thin-mean-square).
- **Real tail [Lean, read].** `GIntegral.lean:66–166,195–233` obtains an integrable majorant from Siegel–Walfisz at fixed modulus, then matches the finite-interval limits for primitive principal and nonprincipal characters separately. The resulting identity is $G_0(\chi,y)=-y\int_y^\infty\psi_0(\chi,u)u^{-2}\,du$ for $y\ge1$. The principal branch forces modulus one. `Thin.lean:47` uses the identity with a quantitative thin-box estimate for $\psi_0$, and `GaussSumFunctionEq.lean:60` invokes `thin` in the host construction. This is an integral over the real prime-sum variable $u$.
- **Thin box [Lean, read].** In A2's `Formalism/GL3MeanSquares/GenusMeanAsymptotics/JacobiCharacterSums/`, `CountZMoll.lean:79–131` multiplies the finite $L$ sum by the truncated Möbius polynomial. Its convolution has constant coefficient $1$ and vanishes on $2\le n\le Y\le N$. At $\sigma_0=399/400$, `CountZMoll.lean:133–191` uses $d(n)\le Cn^{1/400}$ to get $C^2 U^{-99/100}$ for the dyadic coefficient-square sum and relaxes this to $C^2 U^{-197/200}$ in the interface. `CountZFinal.lean:10–129` handles bounded levels by a finite count. For the other levels it isolates modulus one as at most a single character, selects one zero for each remaining character and one detector block, and sums the block counts over the fibres. The assembly `CountZAll.lean:13–15` connects these inputs to `zero_density_box`, yielding $O(Q^{1/4})$ characters with conductor at most $Q$ and a zero with $\Re\rho>399/400$ and $\lvert\Im\rho\rvert\le Q$. At a selected zero, `CountZDetect.lean:43–76` uses nonprincipal partial sums on the half-plane of positive real part. The box consumers include `CountBadCore.lean:24` and `CountOut.lean:7`. [Chapter 4, §4.7](04-auxiliary-prime-pairs-and-host-fields.md#47-zero-density-mean-squares-and-siegels-lower-bound-from-the-large-sieve-to-pairgood)
- **An arithmetic overlap [Lean, read].** `PNTDensDiv.lean:102–158` proves the unweighted estimate from Lemma 2 by separating the greatest common divisor and uses it on a dyadic mollifier block for the spaced density argument. The analytic estimates follow that argument's own hypotheses. [Ingham companion, comparison of the density statements](04-ingham-zero-density.md#relation-to-the-archives-density-statements)

The classical second and fourth moments in this chapter concern one function integrated along $\Re s=1/2$. Their use here is in the textbook's type II zero detector. The source comparison records local R3 readings at the stated scopes. A2’s inputs here are character-family or prime-sum estimates. The box interface's Main reachability is inherited from the existing export-graph check in the Ingham companion. [Source and evidence boundaries](../sources/SOURCES.md#ch04-critical-line-moments-sources)
