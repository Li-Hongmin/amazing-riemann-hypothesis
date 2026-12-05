# Euler–Maclaurin summation to any finite order

A sum on an integer mesh can be compared with an integral one unit interval at a time. The trapezoidal weights give the right answer for affine functions. For curved functions, the discrepancy is itself an integral. Euler–Maclaurin transfers derivatives from that integral to the endpoints, leaving a periodic weight against the last derivative. This is the finite calculation behind the comparison with the right-endpoint power differences in [§4.10.9](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth).

For example, on $[0,1]$ the half-weight sum for $f(x)=x^2$ is $1/2$, while the integral is $1/3$. Their difference, $1/6$, is $1/12$ times the change in slope $f'(1)-f'(0)=2$. We will derive this coefficient and explain why the integral left over vanishes in this example.

## Conventions and definitions [Expository]

Let $a<b$ be integers. For a function $g$ defined at $a,b$, put $[g]_a^b=g(b)-g(a)$. Write the half-weight sum as
$$
T_{a,b}(f)=\tfrac12 f(a)+\sum_{j=a+1}^{b-1}f(j)+\tfrac12 f(b).
$$
An empty sum is zero. The full sum from $a$ through $b$ is $T_{a,b}(f)+(f(a)+f(b))/2$. The sum from $a+1$ through $b$ is $T_{a,b}(f)+[f]_a^b/2$. Derivatives on a closed interval are taken on its interior and extend continuously to its endpoints, where they have their one-sided values. We write $f^{(0)}=f$. Complex-valued functions are allowed, with real-variable differentiation and integration componentwise.

Define the Bernoulli numbers $B_r$ and polynomials $B_r(u)$ by coefficient extraction in formal power series:
$$
\frac{t}{e^t-1}=\sum_{r\ge0}\frac{B_r}{r!}t^r,\qquad
\frac{t e^{ut}}{e^t-1}=\sum_{r\ge0}\frac{B_r(u)}{r!}t^r.
$$
Here $t/(e^t-1)$ is the formal inverse of $(e^t-1)/t=1+t/2!+t^2/3!+\cdots$. Thus multiplication by $e^{ut}$ gives
$$
B_r(u)=\sum_{j=0}^r\binom{r}{j}B_j u^{r-j},\qquad B_r(0)=B_r.
$$
In particular $B_0(u)=1$. Comparing the coefficient of $t^{r+1}$ in $(e^t-1)\sum_{j\ge0}B_jt^j/j!=t$ gives $B_0=1$ and $\sum_{j=0}^r\binom{r+1}{j}B_j=0$ for $r\ge1$. In succession,
$$
\begin{aligned}
1+2B_1&=0,&1+3B_1+3B_2&=0,\\
1+4B_1+6B_2+4B_3&=0,&
1+5B_1+10B_2+10B_3+5B_4&=0.
\end{aligned}
$$
Hence $B_1=-1/2$, $B_2=1/6$, $B_3=0$, $B_4=-1/30$, and
$$
B_1(u)=u-\tfrac12,\qquad
B_2(u)=u^2-u+\tfrac16,\qquad
B_4(u)=u^4-2u^3+u^2-\tfrac1{30}.
$$

For every real $x$, set $\{x\}=x-\lfloor x\rfloor\in[0,1)$ and $\widetilde B_r(x)=B_r(\{x\})$. At an integer $j$, $\widetilde B_1(j)=-1/2$. The left limit at $j$ is $+1/2$, and the right limit is $-1/2$. In integration by parts on the individual cell $[j,j+1]$ we use the polynomial $B_1(x-j)$, with boundary values $-1/2,+1/2$. Replacing one endpoint value by its cell limit leaves the integral unchanged. We use $[j,j+1]$ with the same polynomial convention for all degrees.

## The Bernoulli identities [Expository]

For $r\ge1$,
$$
B_r'(u)=rB_{r-1}(u),\qquad
B_r(u+1)-B_r(u)=r u^{r-1},\qquad
B_r(1-u)=(-1)^r B_r(u).
$$
Differentiating the polynomial generating function in $u$ multiplies it by $t$. Taking the difference between $u+1$ and $u$ gives $t e^{ut}$. Substitution of $-t$ into the generating function at $u$ gives $t e^{(1-u)t}/(e^t-1)$. Coefficient comparison proves the three identities. The difference formula at $u=0$ gives $B_1(1)-B_1(0)=1$ and $B_r(1)=B_r(0)$ for $r\ge2$. In particular $\widetilde B_r$ is continuous for $r\ge2$. For odd $r\ge3$, reflection at $u=0$ now gives $B_r=-B_r$, so $B_r=0$. Finally, for all $r\ge1$,
$$
\int_0^1 B_r(u)\,du=\frac{B_{r+1}(1)-B_{r+1}(0)}{r+1}=0.
$$

## Finite Euler–Maclaurin formula [Expository]

**Theorem.** Let $m\ge1$ be an integer and $f\in C^{2m}[a,b]$. Then
$$
\begin{aligned}
T_{a,b}(f)
 &=\int_a^b f(x)\,dx+
   \sum_{k=1}^{m}\frac{B_{2k}}{(2k)!}[f^{(2k-1)}]_a^b+R_m(f;a,b),\\
R_m(f;a,b)&=-\frac1{(2m)!}\int_a^b\widetilde B_{2m}(x) f^{(2m)}(x)\,dx .
\end{aligned}
$$
The endpoint convention above converts this to either the full sum or the right-endpoint sum.

**Proof.** Set $J_r=\int_a^b \widetilde B_r(x)f^{(r)}(x)\,dx/r!$ for $1\le r\le2m$. On $[j,j+1]$, integration by parts gives
$$
\int_j^{j+1}(x-j-\tfrac12) f'(x)\,dx
 =\frac{f(j+1)+f(j)}2-\int_j^{j+1}f(x)\,dx.
$$
Interior integer values occur twice with weight $1/2$. Summing gives $T_{a,b}(f)-\int_a^b f=J_1$. This first step requires only $C^1$.

For $1\le r<2m$ apply integration by parts on the same closed cell with the primitive $B_{r+1}(x-j)/(r+1)!$ of $B_r(x-j)/r!$. Both primitive endpoint values equal $B_{r+1}/(r+1)!$, since $r+1\ge2$. The boundary contribution is
$$
\frac{B_{r+1}}{(r+1)!}\bigl(f^{(r)}(j+1)-f^{(r)}(j)\bigr),
$$
and the remaining integral is $-\int_j^{j+1} B_{r+1}(x-j)f^{(r+1)}(x)\,dx/(r+1)!$. Sum over $j=a,\ldots,b-1$ to get
$$
J_r=\frac{B_{r+1}}{(r+1)!}[f^{(r)}]_a^b-J_{r+1}.
$$
In particular, $J_{2k-1}=B_{2k}[f^{(2k-1)}]_a^b/(2k)!-J_{2k}$ for $1\le k\le m$, and $J_{2k}=-J_{2k+1}$ for $1\le k<m$ because $B_{2k+1}=0$. Substituting these pairs in order gives the displayed sum and the final term $-J_{2m}$. The last integration by parts differentiates $f^{(2m-1)}$ just once. $\square$

## The periodic bound and the remainder [Expository]

For an integer $\ell\ne0$ put $\lambda=2\pi i\ell$ and define $c_r(\ell)=\int_0^1 B_r(u)e^{-2\pi i\ell u}\,du$. The mean identity gives $c_r(0)=0$ for $r\ge1$. At nonzero frequency, $c_0(\ell)=0$ by direct integration. Using the primitive $-e^{-\lambda u}/\lambda$ and the derivative identity gives
$$
c_r(\ell)=-\frac{B_r(1)-B_r(0)}{\lambda}+
                \frac{r}{\lambda}c_{r-1}(\ell).
$$
The boundary jump gives $c_1(\ell)=-1/\lambda$. For $r\ge2$ it vanishes, so induction yields $c_r(\ell)=-r!/\lambda^r$ for all $r\ge1$. These also are the coefficients of $\widetilde B_r$, since its only possible difference from $B_r$ on $[0,1]$ is at $1$.

For $r\ge2$ the resulting trigonometric series is absolutely and uniformly convergent, by comparison with $\sum_{\ell\ge1}\ell^{-r}$. To identify its sum, let $h$ be $\widetilde B_r$ minus that uniform sum. Both terms are continuous and periodic. Termwise integration and orthogonality of the exponentials give every Fourier coefficient of $h$ equal to zero. To see why this forces $h=0$, use the finite kernel
$$
K_N(u)=\frac1N\left|\sum_{j=0}^{N-1}e^{2\pi iju}\right|^2
      =\sum_{|\ell|<N}(1-|\ell|/N)e^{2\pi i\ell u}.
$$
The second expression follows by counting pairs of indices with difference $\ell$. It gives $\int_{-1/2}^{1/2}K_N=1$. Positivity follows from the first expression, and for $0<\delta\le|u|\le1/2$ the geometric sum gives $K_N(u)\le 1/(N\sin^2(\pi\delta))$. The convolution $\int_{-1/2}^{1/2}h(x-u)K_N(u)\,du$ is identically zero by its finite Fourier expansion and periodicity. Subtracting $h(x)$ inside the integral and splitting at $|u|=\delta$ bounds the difference by
$$
\sup_{\substack{x\in\mathbb R\\ |u|\le\delta}}|h(x-u)-h(x)|
      +\frac{2\|h\|_\infty}{N\sin^2(\pi\delta)}.
$$
Uniform continuity makes the first term arbitrarily small for small $\delta$, and then $N\to\infty$ kills the second. Thus the convolution tends uniformly to $h$, so $h=0$.

Pairing frequencies $\ell$ and $-\ell$ at $r=2m$ yields
$$
\widetilde B_{2m}(x)=
 (-1)^{m+1}\frac{2(2m)!}{(2\pi)^{2m}}
 \sum_{\ell=1}^\infty\frac{\cos(2\pi\ell x)}{\ell^{2m}}.
$$
Using $\zeta(2m)=\sum_{\ell\ge1}\ell^{-2m}$ as a positive real series, we obtain
$$
\sup_{x\in\mathbb R}|\widetilde B_{2m}(x)|
 \le \frac{2(2m)!\zeta(2m)}{(2\pi)^{2m}}.
$$
At an integer the cosines all equal $1$, so the displayed bound equals $|B_{2m}|$. In particular,
$$
|R_m(f;a,b)|\le
 \frac{2\zeta(2m)}{(2\pi)^{2m}}\int_a^b|f^{(2m)}(x)|\,dx
 \le \frac{2\zeta(2m)(b-a)}{(2\pi)^{2m}}\max_{[a,b]}|f^{(2m)}|.
$$

## Exact truncation and a harmonic interval [Expository]

**Constants.** For $f(x)=c$, the endpoint halves add to $c$, the $b-a-1$ interior terms add to $(b-a-1)c$, and the integral equals $(b-a)c$. Every derivative contribution and $R_m$ vanish. The full sum has one more $c$.

**Squares.** At $m=1$ the slope change is $2(b-a)$, and $R_1=-(2/2!)\int_a^b \widetilde B_2=0$ by zero mean on each of the $b-a$ cells. Hence
$$
T_{a,b}(x^2)=\frac{b^3-a^3}{3}+\frac{b-a}{6}.
$$
On $[0,2]$ the sum is $1+2=3$, and the integral plus correction is $8/3+1/3=3$.

**Fourth powers.** At $m=2$, the first and third derivative changes are $4(b^3-a^3)$ and $24(b-a)$. Since the fourth derivative is constant, $R_2=0$ by zero mean, so
$$
T_{a,b}(x^4)=\frac{b^5-a^5}{5}+\frac{b^3-a^3}{3}-\frac{b-a}{30}.
$$
On $[0,2]$ the sum is $1+8=9$, which equals $32/5+8/3-1/15$. Stopping after the first correction on this interval would leave $R_1=-1/15$. A constant highest derivative integrates to zero against the periodic weight on integer cells, so the exact truncations above require only $m=1$ and $m=2$ respectively.

**A harmonic interval.** For $f(x)=1/x$ and integers $1\le a<b$, $f^{(r)}(x)=(-1)^r r! x^{-r-1}$ by differentiation. The formula gives
$$
\begin{aligned}
T_{a,b}(1/x)
 &=\log(b/a)+\sum_{k=1}^m\frac{B_{2k}}{2k}(a^{-2k}-b^{-2k})+R_m,\\
|R_m| &\le \frac{|B_{2m}|}{2m}(a^{-2m}-b^{-2m}).
\end{aligned}
$$
For $[2,4]$, the half-weight sum is $1/4+1/3+1/8=17/24$. The first correction is $(1/4-1/16)/12=1/64$, and the second is $-(1/16-1/256)/120=-1/2048$. Consequently
$$
R_1=\frac{17}{24}-\log2-\frac1{64},\qquad
R_2=\frac{17}{24}-\log2-\frac1{64}+\frac1{2048},
\qquad |R_2|\le\frac1{2048}.
$$
The right-endpoint sum on the same cells is $1/3+1/4=7/12$. It is smaller by $1/8$, exactly the endpoint adjustment $[f]_2^4/2$.

## The right-endpoint power difference in §4.10.9

Take $f_s(x)=x^{-s}=\exp(-s\log x)$ for $x>0$, and put $j=n+1\ge1$ on the archive’s $n$th cell. On this cell use
$$
E_j(s)=\int_j^{j+1} f_s(x)\,dx-f_s(j+1).
$$
The archived identity $d_z(s,n)=(s-1)E_j(s)$ is precisely the integral form of the cell difference [Lean, read, via the body of <code>d_eq</code>]. For $s\ne1$, the integral contributes the two primitive powers $j^{1-s}-(j+1)^{1-s}$ after multiplication by $s-1$. The right endpoint contributes $-(s-1)(j+1)^{-s}$. At $s=1$ the scaled identity is zero on both sides, while the unscaled error is $\log((j+1)/j)-1/(j+1)$.

The two endpoint conventions can be compared before any infinite limit [Expository]. Integrating $(x-j)f_s'(x)$ by parts gives $-E_j(s)$. Splitting $x-j=(x-j-\tfrac12)+\tfrac12$ gives
$$
E_j(s)=-\int_j^{j+1}\widetilde B_1(x)f_s'(x)\,dx-\tfrac12[f_s]_j^{j+1}.
$$
Thus the exact correspondence for any finite block of positive integer cells is
$$
\begin{aligned}
\sum_{n=a-1}^{b-2}d_z(s,n)
 &=(s-1)\left(\int_a^b f_s(x)\,dx-\sum_{j=a+1}^b f_s(j)\right)\\
 &=-(s-1)\left(\tfrac12[f_s]_a^b+
       \sum_{k=1}^m\frac{B_{2k}}{(2k)!}[f_s^{(2k-1)}]_a^b+
       R_m(f_s;a,b)\right).
\end{aligned}
$$
The first line pairs the telescoping power terms and the sampled values. The second line pairs the endpoint adjustment with the transfer from the linear cell weight to the successive Bernoulli kernels. For example, at $s=2$ on $[1,2]$, the power difference is $1-1/2-1/4=1/4$. The unscaled integral defect is $1/2-1/4=1/4$. In the second line the half-endpoint difference is $-3/8$ and the first Bernoulli correction is $7/48$. The half-weight sum gives $R_1=5/8-1/2-7/48=-1/48$, so the negative of the three contributions is $3/8-7/48+1/48=1/4$.

In the harmonic example the cells are $j=2,3$. The unscaled total error is $\log2-7/12=1/8-1/64+1/2048-R_2$. This comparison uses the unscaled errors because $d_z(1,n)=0$.

The archive bounds the integral of $f_s(x)-f_s(j+1)$ using a derivative estimate and sums the resulting real majorant. Its existing half-plane identity $\operatorname{riemannZeta}_1(s)=s-D_z(s)$ and the coarse bound in Lemma 4.10.15 are the analytic inputs here. The principal branches of <code>exLF_growth</code> and <code>dhl_triv_growth</code> call <code>growthBound</code> away from $s=1$. The finite comparison above needs neither that continuation nor any zero information. [Mother section and existing conclusions](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth) · [Declaration map](../sources/SOURCES.md#ch04-euler-maclaurin-sources)

## Finite identities, asymptotic expansions, and series

The theorem holds at each fixed $m$ for which the required smoothness is available. A limit in the order $m$ requires its own analysis. For an example of an asymptotic expansion, take $H_N=\sum_{j=1}^N1/j$. The sequence $H_N-\log N$ decreases, since $\int_N^{N+1}dx/x>1/(N+1)$, and it is bounded below by zero by comparing $\int_1^N dx/x$ with the left-endpoint sum. Denote its limit by $\gamma$. Apply the right-endpoint formula on $[N,b]$ at order $m+1$ and send the integer $b$ to infinity. The remainder integral converges absolutely by the periodic bound and integrability of $x^{-2m-3}$ on $[N,\infty)$. The result, with the last correction and remainder included in the error, is
$$
H_N=\log N+\gamma+\frac1{2N}-\sum_{k=1}^m\frac{B_{2k}}{2kN^{2k}}+O_m(N^{-2m-2}).
$$
Indeed the absolute error is at most $2|B_{2m+2}|N^{-2m-2}/(2m+2)$. This is a statement as $N\to\infty$ at each fixed $m$. For fixed $N$, the absolute value of the $k$th displayed Bernoulli correction is $2(2k-1)!\zeta(2k)/(2\pi N)^{2k}$. The ratio of consecutive absolute values is at least $(2k)(2k+1)/(\zeta(2)(2\pi N)^2)$, by $1\le\zeta(2k+2)$ and $\zeta(2k)\le\zeta(2)$. The terms therefore fail to tend to zero. The finite formula is exact with its remainder, and the Fourier series of a fixed even periodic Bernoulli polynomial is an absolutely convergent series in frequency.

## Sources and reading boundary

The classical proof uses integer endpoints and the stated closed-interval smoothness. For a printed comparison, Abramowitz and Stegun’s *Handbook of Mathematical Functions*, §23.1, gives the Bernoulli and Euler–Maclaurin formulas. The online DLMF v1.2.8 gives the finite formula in (2.10.1), the Bernoulli definitions in §24.2, and the Fourier expansion in (24.8.1). [Printed source and exact locators](../sources/SOURCES.md#ch04-euler-maclaurin-sources)

At the A2 manifest pin, Mathlib proves the Bernoulli endpoint and derivative identities, the Fourier coefficient recurrence and its solution, and the pointwise Fourier expansion for order at least two. The map records these matching results [Lean, read] with their bodies and calls. The finite Euler–Maclaurin theorem, the Fejér argument used here, the explicit remainder bound and the hand calculations are the classical exposition. [Declaration map](../sources/SOURCES.md#ch04-euler-maclaurin-sources) · [Contributions](../CONTRIBUTIONS.md#ch04-euler-maclaurin-contributions)
