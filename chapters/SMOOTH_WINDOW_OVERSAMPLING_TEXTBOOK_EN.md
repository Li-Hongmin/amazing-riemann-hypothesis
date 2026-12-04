# Smooth-window oversampling: rapid truncation and noise stability

The reconstruction, bounds and examples in this companion are classical textbook mathematics [Expository].

## Motivation

Suppose an instrument takes a sample every $T$ units of time. Its Nyquist frequency is $C=1/(2T)$. If the signal occupies only $[-B,B]$ with $B<C$, then its spectrum vanishes on two intervals inside the Nyquist band. The published sample-coordinate isomorphism identifies the lattice data with a spectrum on the full Nyquist band. The unused intervals give us room to change the reconstruction kernel.

A rectangular frequency cutoff gives a sinc kernel with a $1/|x|$ envelope. Here we let the cutoff fall smoothly from one to zero inside the unused intervals. Each integration by parts transfers a power of the time variable to a derivative of the window. This yields a bound for the contribution of distant samples on any fixed observation interval. [Whittaker–Shannon sampling and aliasing](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md)

## An example to keep in mind

At spacing $T=1$, a signal with $B=1/4$ leaves the interval from $1/4$ to $1/2$ free on the positive frequency side. A window can equal one up to $1/4$, decrease between $1/4$ and $3/8$, and be zero from $3/8$ on. Reflect the same profile at the origin. Every positive-order derivative can vanish at both ends of each transition. The first calculation below builds this window and finds its derivative norms. The second applies it to an asymmetric band and to a single corrupted sample.

## Definitions

Use the book's Fourier pair with Lebesgue measure,
$$
 \widehat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx,
 \qquad
 \check g(x)=\int_{\mathbb R}g(\xi)e^{2\pi i x\xi}\,d\xi .
$$
The transform and its inverse on $L^2$ are the corresponding Plancherel maps. For $f\in PW_B$ we take its canonical continuous representative with $f=\check g$, where $g=\widehat f$ and $g$ is zero almost everywhere off $[-B,B]$. The Paley–Wiener and sampling companions also use the forward transform of a window to describe the same class. In their forward-integral notation the window representing $f$ is $g(-\xi)$. This reflection preserves the band and the sample norm, and matters for asymmetric spectra. [The real-line Paley–Wiener theorem](REAL_LINE_L2_PALEY_WIENER_TEXTBOOK_EN.md)

Fix $T>0$, $0<B<C=1/(2T)$ and $I=[-C,C]$. A window for the problem is a function $\eta\in C_c^\infty((-C,C))$ with $\eta=1$ on $[-B,B]$, extended by zero to $\mathbb R$. Put $K=\check\eta$. The bounds below allow complex windows. We specify separately the constants for real windows with $0\le\eta\le1$.

For a finite set $F\subset\mathbb Z$, define the finite synthesis and its frequency polynomial by
$$
 S_F a(x)=T\sum_{n\in F}a_n K(x-nT),\qquad
 p_F(\xi)=T\sum_{n\in F}a_n e^{-2\pi i nT\xi}\quad(\xi\in I).
$$
When $F=\{n:|n|\le N\}$ write $S_N$ and $p_N$. Sequence norms here use counting measure, so $\|a\|_{\ell^2}^2=\sum_n|a_n|^2$.

## Lemma 1. Kernel decay from derivatives

For every integer $m\ge0$, define $A_m=(2\pi)^{-m}\|\eta^{(m)}\|_{L^1(\mathbb R)}$. Then $|K(x)|\le A_0$ everywhere and
$$
 |K(x)|\le A_m |x|^{-m}\qquad(x\ne0).
$$
In fact $K$ is Schwartz.

**Proof.** Differentiation $j$ times under the defining integral gives $K^{(j)}=\mathcal F^{-1}((2\pi i\xi)^j\eta)$ since the integrand and all its time derivatives have fixed compact frequency support and integrable majorants. Set $h_j(\xi)=(2\pi i\xi)^j\eta(\xi)$. Integrating by parts $m$ times over an interval containing its support in the interior gives
$$
 K^{(j)}(x)=\frac{(-1)^m}{(2\pi i x)^m}
          \int_{\mathbb R} h_j^{(m)}(\xi)e^{2\pi i x\xi}\,d\xi\qquad(x\ne0).
$$
The endpoint terms vanish at each integration. Taking absolute values proves the stated bound at $j=0$ and boundedness of $x^m K^{(j)}(x)$ for $|x|\ge1$ for all $m,j$. For $|x|\le1$ use $|K^{(j)}(x)|\le\|h_j\|_1$. Together these are the Schwartz bounds. $\square$

## Lemma 2. Synthesis of arbitrary square-summable data

For $a\in\ell^2(\mathbb Z)$ the synthesis sums converge in $L^2(\mathbb R)$ and uniformly on $\mathbb R$ to the canonical representative $S_\eta a$. The series converges absolutely at each point, with a uniform bound on the tails of the sums of absolute values. The operator bounds are
$$
 \|S_\eta a\|_2\le \sqrt T\,\|\eta\|_\infty\|a\|_{\ell^2},
 \qquad
 \|S_\eta a\|_\infty\le \sqrt T\,\|\eta\|_2\|a\|_{\ell^2}.
$$
Both constants are the corresponding operator norms. The same inequalities hold for every finite synthesis. On the complex plane, the canonical entire representatives converge uniformly on compact sets.

**Proof.** On $I$ the exponentials $u_n(\xi)=\sqrt T\,e^{-2\pi i nT\xi}$ are the orthonormal basis of the published sampling companion, indexed with this sign. Thus $p_F=\sqrt T\sum_{n\in F}a_n u_n$ tends to $p$ in $L^2(I)$, with $\|p\|_2=\sqrt T\|a\|_{\ell^2}$. In particular every $p\in L^2(I)$ arises. In frequency variables the translation formula gives
$$
 S_F a=\mathcal F^{-1}(\eta p_F),\qquad S_\eta a=\mathcal F^{-1}(\eta p),
$$
where both products are extended by zero off $I$. The products converge in $L^2$ by the bound $\|\eta(p_F-p)\|_2\le\|\eta\|_\infty\|p_F-p\|_2$. Plancherel gives convergence and the norm estimate on the full real line. They also converge in $L^1$ by $\|\eta(p_F-p)\|_1\le\|\eta\|_2\|p_F-p\|_2$. The inverse integral of their difference is bounded uniformly by this $L^1$ norm. This proves uniform convergence and the second bound, including convergence on every compact real interval. The $L^2$ argument uses convergence in frequency norm independently of any pointwise summation. For complex $z$ with $|\operatorname{Im}z|\le H$, the same integral estimate has the extra factor $e^{2\pi CH}$ because $\xi\in I$. This proves convergence on compact complex sets as well.

For absolute convergence, at any $x$ and for any finite set of indices $E$ choose data $|a_n|\overline{K(x-nT)}/|K(x-nT)|$ on $E$ wherever the kernel is nonzero and use zero elsewhere. The finite uniform bound then gives
$$
 T\sum_{n\in E}|a_n|\,|K(x-nT)|\le \sqrt T\,\|\eta\|_2
                 \Big(\sum_{n\in E}|a_n|^2\Big)^{1/2}.
$$
For $E\subset\{|n|>N\}$ the right side is bounded by the norm of the sequence tail, independently of $E$ and $x$. This gives uniform convergence of the absolute-value series by letting finite $E$ exhaust the tail.

For the $L^2$ norm, take $p$ supported where $|\eta|$ is within $\varepsilon$ of its essential supremum, a set of positive measure. Plancherel then gives a ratio at least $\sqrt T(\|\eta\|_\infty-\varepsilon)$. For the uniform norm, at any fixed $x_0$ take $p(\xi)=\overline{\eta(\xi)}e^{-2\pi i x_0\xi}$, for which evaluation equals $\|\eta\|_2^2$. Surjectivity of the coefficient map gives the two data sequences. $\square$

For $0\le\eta\le1$, the nontrivial plateau gives $\|\eta\|_\infty=1$. The $L^2$ gain is exactly $\sqrt T$ for the counting-measure norm. The uniform gain is $\sqrt T\|\eta\|_2<1$, since the compact support lies strictly inside an interval of length $1/T$. For the rescaled data norm $\sqrt T\|a\|_{\ell^2}$, the $L^2$ gain is one, and the uniform gain is $\|\eta\|_2$. Noise concentrated in the passband can attain the $L^2$ gain. The operator suppresses the frequencies where the window is zero.

## Theorem. Exact recovery and a local truncation bound

For $f\in PW_B$ write $a_n=f(nT)$. Then
$$
 f(x)=T\sum_{n\in\mathbb Z} f(nT)K(x-nT)\qquad(x\in\mathbb R)
$$
with the convergence of Lemma 2. For $R\ge0$, an integer $N>R/T$ and every integer $m\ge1$,
$$
 \sup_{|x|\le R}|f(x)-S_N a(x)|
 \le
 \frac{\sqrt{2}\,\|\eta^{(m)}\|_1\,T^{1-m}}{(2\pi)^m\sqrt{2m-1}}\,
     (N-R/T)^{1/2-m}
     \Big(\sum_{|n|>N}|f(nT)|^2\Big)^{1/2}.
$$
The last factor is at most $T^{-1/2}\|f\|_2$ by the inherited sample Parseval identity. For fixed $T$, $R$ and $\eta$, this gives every power of $N^{-1}$ by choosing the order in advance.

**Proof.** The coefficient of $g=\widehat f$ along $u_n$ on $I$ is $\sqrt T f(nT)$ by the inverse integral. This is the published sample-coordinate identification on the wider critical band, applied to the spectrum that is zero off the smaller band. Hence $p=g$ for these data. Since $\eta g=g$ almost everywhere, Lemma 2 identifies the limit with the canonical $f$. The Fourier-series limit here is an $L^2(I)$ limit.

For the error, if $|x|\le R$ and $|n|>N$, then $|x-nT|\ge T(|n|-R/T)>0$. With $r=R/T$, Lemma 1 and the decreasing integral comparison give
$$
 \sum_{|n|>N}|K(x-nT)|^2
 \le 2 A_m^2 T^{-2m}\sum_{k=N+1}^\infty(k-r)^{-2m}
 \le \frac{2 A_m^2 T^{-2m}}{2m-1}(N-r)^{1-2m}.
$$
The last inequality integrates over $[N,\infty)$, by bounding each term by the integral over its preceding unit interval. Multiply the square root by $T$ and the norm of the omitted samples using Cauchy–Schwarz. For instance if $N\ge2R/T$ and $N>0$, then $N-r\ge N/2$, so for any requested power $q\ge1$ one can take $m=q+1$. $\square$

### Perturbed samples

If $\widetilde a=a+e$ for an arbitrary $e\in\ell^2$, then $S_\eta\widetilde a-f=S_\eta e$. Its two norm bounds are those of Lemma 2 with $a$ replaced by $e$. With only the perturbed indices $|n|\le N$ available, the local uniform error is at most the theorem's truncation bound plus
$$
 \sqrt T\,\|\eta\|_2
       \Big(\sum_{|n|\le N}|e_n|^2\Big)^{1/2}.
$$
This follows by applying Lemma 2 to $e$ with zeros at the unobserved indices and using the triangle inequality. The global $L^2$ error has the bound
$$
 \|f-S_N\widetilde a\|_2\le\sqrt T\,\|\eta\|_\infty
 \Big(\sum_{|n|>N}|a_n|^2+\sum_{|n|\le N}|e_n|^2\Big)^{1/2},
$$
because the omitted signal and the retained noise occupy disjoint sets of sequence indices. The local power estimate is an estimate on the specified observation interval. The global bound instead uses the sample energy outside the retained indices.

## Two hand calculations [Expository]

### 1. Build the plateau and compute its constants

For any $B<C$ put $\delta=(C-B)/4$ and $D=B+\delta$. Take
$$
 b(u)=
 \begin{cases}
 e^{-1/(1-u^2)},& |u|<1,\\
 0,&|u|\ge1,
 \end{cases}
 \qquad Z=\int_{-1}^1 b(u)\,du,\qquad
 \rho_\delta(\xi)=\frac{1}{\delta Z}b(\xi/\delta).
$$
The function $e^{-1/s}$ for $s>0$ and zero for $s\le0$ is smooth. At each order the derivative on the positive side is a polynomial in $1/s$ times $e^{-1/s}$, tending to zero even after division by $s$. This proves inductively that all derivatives at zero are zero. Compose it with $1-u^2$ to get smoothness of $b$. On $[-1/2,1/2]$ one has $b(u)\ge e^{-4/3}$, so $Z\ge e^{-4/3}>0$. Change of variables gives $\int\rho_\delta=1$.

Define the window by convolution on the frequency line,
$$
 \eta(\xi)=\int_{\xi-D}^{\xi+D}\rho_\delta(v)\,dv
          =(\mathbf 1_{[-D,D]}*\rho_\delta)(\xi).
$$
For $|\xi|\le B=D-\delta$ the integral includes the whole support of $\rho_\delta$, giving one. For $|\xi|\ge D+\delta$ the integral is zero, and $D+\delta=(B+C)/2<C$. Positivity and unit mass give $0\le\eta\le1$. Exchanging the nonnegative integrals gives $\|\eta\|_1=2D$ and hence $\|\eta\|_2^2\le 2D$. The endpoint derivative is $\eta'(\xi)=\rho_\delta(\xi+D)-\rho_\delta(\xi-D)$. The two translates have disjoint supports since $D>\delta$. Differentiating the endpoint formula gives, for $m\ge1$,
$$
 \|\eta^{(m)}\|_1
       =2\|\rho_\delta^{(m-1)}\|_1
       =\frac{2\delta^{1-m}}{Z}\|b^{(m-1)}\|_1.
$$
In particular $\|\eta'\|_1=2$. Since $b$ increases from zero to $e^{-1}$ on $[-1,0]$ and decreases to zero on $[0,1]$, we have $\|b'\|_1=2e^{-1}$. Thus $\|\eta''\|_1=4e^{-1}/(\delta Z)\le 4e^{1/3}/\delta$.

For the example $T=1$, $B=1/4$, these choices give $C=1/2$, $\delta=1/16$, $D=5/16$ and support in $[-3/8,3/8]$. In particular,
$$
 K(0)=5/8,\qquad \|\eta\|_2\le\sqrt{5/8},\qquad
 A_2\le 16 e^{1/3}/\pi^2 .
$$

### 2. Use an asymmetric spectrum and one noisy sample

Use this window and $g=\mathbf 1_{[0,1/4]}$. Direct integration, with $\operatorname{sinc}(u)=\sin(\pi u)/(\pi u)$ and its continuous value at zero, yields
$$
 f(x)=\tfrac14e^{\pi i x/4}\operatorname{sinc}(x/4),\qquad f(0)=1/4.
$$
The sign of the phase comes from the positive exponent in the inverse transform. Plancherel gives $\|f\|_2=1/2$ and therefore $\|a\|_{\ell^2}=1/2$ at $T=1$. For $n\ne0$, $|a_n|\le1/(\pi|n|)$. The omitted sample norm is at most $\sqrt{2}/(\pi\sqrt N)$ since $\sum_{k>N}k^{-2}\le1/N$. On $[-1/2,1/2]$ the theorem with $m=2$ now gives
$$
 \sup_{|x|\le1/2}|f(x)-S_N a(x)|
 \le \frac{32 e^{1/3}}{\pi^3\sqrt{3N}\,(N-1/2)^{3/2}}.
$$
At $N=16$ the right side is less than $0.0035$. For a rounded upper check, use $e^{1/3}<1.4$, $\pi>3.14$, $\sqrt{48}>6.9$ and $15.5^{3/2}>60.9$.

Suppose the sample at zero is increased by $\varepsilon=1/100$ and the others are exact. The noise contribution to either synthesis is $\varepsilon K$. Its value at zero is $1/160$. Positivity of $\eta$ gives $|K(x)|\le K(0)$, so its uniform norm is exactly $1/160=0.00625$. Its global $L^2$ norm is $\varepsilon\|\eta\|_2\le\sqrt{5/8}/100$. The $33$-sample synthesis on $[-1/2,1/2]$ has total uniform error less than $0.00975$ by adding the preceding truncation bound. The uniform bound of Lemma 2 holds for arbitrary noise, and the single-sample calculation improves it for this specific perturbation.

## Remarks on the Nyquist boundary and the archive

**At the boundary.** For $B=C$ a universal window multiplier supported in $I$ that recovers every spectrum in $L^2(I)$ has to equal one almost everywhere on $I$. Test the equality on indicators of frequency sets of positive measure. Its extension by zero off $I$ is therefore the critical indicator almost everywhere. Continuity already rules out such a window, including one allowed to have support on the closed $I$. For $B<C$ the loss in smoothness constants can be quantified. At $C$ all derivatives of the zero-extended window vanish. Taylor's integral formula from $C$ to $B$ gives
$$
 \|\eta^{(m)}\|_1\ge (m-1)!(C-B)^{1-m}\qquad(m\ge1)
$$
by taking absolute values and using $\eta(B)=1$. Thus the derivative constants for orders $m\ge2$ cannot stay bounded as the available transition shrinks at fixed $T$.

The same critical obstruction can be seen from the already published surjectivity of the critical sample map. Unit data at index zero have the unique critical interpolant $\operatorname{sinc}(x/T)$. Accordingly the kernel in a universal translate synthesis on that full band must satisfy $T K(x)=\operatorname{sinc}(x/T)$. At $x=(j+1/2)T$ the latter has absolute value $1/(\pi|j+1/2|)$. Here is a truncation test for the old sinc series. At $x=T/2$, choose unit $\ell^2$ data supported on $N+1\le n\le2N$ proportional to the conjugates of the sinc weights at that point. By critical surjectivity these are genuine samples. The retained sum is zero and the error there equals the $\ell^2$ norm of the selected weights, at least $1/(2\pi\sqrt N)$ for $N\ge1$. The corresponding signals all have $L^2$ norm $\sqrt T$, so dividing by $\sqrt T$ gives the same lower bound up to a fixed factor on the unit ball. A uniform rapid local rate on the critical unit ball is therefore impossible on an observation interval containing $T/2$. For critical sampling the exact $L^2$ error and pointwise and uniform convergence are those of the original companion. [Critical sampling and truncation](WHITTAKER_SHANNON_SAMPLING_TEXTBOOK_EN.md)

**Valid samples and arbitrary sequences.** For valid $PW_B$ data the plateau makes multiplication the identity on their spectrum. An arbitrary sequence can have energy in the transition band, so its output can have frequencies outside $[-B,B]$. For example the unit sample at zero produces $T K$ and $T K(0)=T\int\eta<1$ for $0\le\eta\le1$. Even that sample need not be interpolated. The orthogonal band projection of the previous companion uses the sharp indicator of $[-B,B]$. The nearby Bernstein theorem gives bounds on derivatives in the real variable at fixed exponential type. Here the derivatives controlling the truncation constants are those of the frequency window. [Bernstein’s derivative inequalities](BERNSTEIN_DERIVATIVE_INEQUALITIES_TEXTBOOK_EN.md)

**Classical sources.** Strohmer and Tanner give the oversampling formula with a smooth reproducing filter and describe decay by repeated integration by parts. Kircheis, Potts and Tasche give the same frequency-window representation under a summable-sample hypothesis. The proof here applies the published $L^2$ coordinates and gives the $\ell^2$ local tail and noise bounds directly, including signals whose samples fail to belong to $\ell^1$. In the second example the subsequence $n=4j+2$ already has a divergent absolute sum. [Classical references and normalization](../sources/SOURCES.md#ch03-smooth-oversampling-sources)

### Fixed formal counterparts [Lean, read]

The A2 convolution argument uses almost-everywhere agreement of the Bochner and $L^2$ Fourier transforms in two places. The multiplier in the convolution proof gives density of a range through almost-everywhere invertibility of its matrix symbol. Weighted Plancherel uses vertical-line symbol decay as an input to a trace estimate. In a separate wave-kernel construction, two integrations by parts move one power of the spectral variable onto a compactly supported test function. The cutoff transform then supplies rapid decay for smooth rows in the functional calculus. Pinned Mathlib supplies a Schwartz Fourier estimate and the $L^2$ circle basis with its Parseval identity.

The reconstruction and its bounds above are classical exposition for Chapter 3. The cited A2 paths use their convolution operators and their cut-off wave transform. The Landau-window argument in the mother chapter uses the half-plane Laplace transform and local pole data. The declaration ledger gives the precise source and consumer ranges. [Pinned declaration map](../sources/SOURCES.md#ch03-smooth-oversampling-sources) · [Chapter 3](03-landau-window-criterion.md)
