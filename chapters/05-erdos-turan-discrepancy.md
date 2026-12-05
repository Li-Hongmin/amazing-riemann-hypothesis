# The Erdős–Turán inequality and a quantitative Weyl criterion

**[Expository]** This Chapter 5 companion follows [Weyl’s criterion and Kronecker–Weyl equidistribution](05-kronecker-weyl.md). That page proves that exponential sums tending to zero force equidistribution, but it gives no rate. This page turns the same exponential sums into an explicit bound on the worst interval error, with the constants derived in full. The [source map](../sources/SOURCES.md#ch05-erdos-turan-sources) records the pinned Fejér, continued-fraction and differencing components and where they are used.

## Motivation

Let $x_1,\ldots,x_N$ be points of $[0,1)$. Weyl’s criterion says that the counts $\#\{n:x_n\in[a,b)\}/N$ approach $b-a$ for every interval exactly when every normalized sum
$$
S_h=\frac1N\sum_{n=1}^N e(hx_n),\qquad e(t)=\exp(2\pi i t),
$$
with $h\ne0$ tends to zero. A finite list of points has no limit, so we want an inequality. How large can the worst interval error be if we know only $|S_1|,\ldots,|S_H|$? Frequencies above $H$ carry information on scales finer than about $1/H$. The answer should therefore contain a resolution term of size about $1/H$ and a weighted sum of the known $|S_h|$. The weight $1/h$ comes from the Fourier coefficients of an interval indicator, which decay like $1/h$. [Chapter 5, finite Fourier projection](05-the-square-root-barrier-core-gm.md#toy-finite-fourier-projection)

## A first calculation: a rational step

Take $\alpha=2/5$ and $x_n=\{n\alpha\}$, where $\{t\}=t-\lfloor t\rfloor$. The points run through $2/5,4/5,1/5,3/5,0$ and then repeat. For $N=10$ each multiple of $1/5$ occurs twice. The interval $[a,1/5)$ with small $a>0$ contains no point and has length close to $1/5$, so the worst error is at least $1/5$. The exponential sums show the same obstruction. At $h=5$ every term is $e(5\cdot 2n/5)=1$, so $S_5=1$ for every $N$. At $h=1,\ldots,4$ the five values over one period are the five fifth roots of unity, in some order, and they cancel. Thus $S_h=0$ whenever $5\mid N$ and $5\nmid h$. The cancellation at the first four frequencies cannot detect the gaps of width $1/5$. Only frequency $5$ sees them.

## Discrepancy and the counting function

**Definition.** The **discrepancy** of $x_1,\ldots,x_N\in[0,1)$ is
$$
D_N=\sup_{0\le a<b\le1}\left|\frac{\#\{n: a\le x_n<b\}}{N}-(b-a)\right|.
$$
For real numbers $x_n$ we use their fractional parts. Always $0\le D_N\le1$.

Put $\Phi(x)=N^{-1}\sum_{n=1}^N\lceil x-x_n\rceil$ for real $x$. Each summand is nondecreasing and increases by exactly $1$ when $x$ increases by $1$. Hence $\Phi$ is nondecreasing and $\Phi(x+1)=\Phi(x)+1$. Define
$$
R(x)=\Phi(x)-x .
$$
Then $R$ has period $1$. For $x\in[0,1)$ and $x_n\in[0,1)$ we have $\lceil x-x_n\rceil=1$ if $x_n<x$ and $0$ otherwise, so $R(x)=\#\{n:x_n<x\}/N-x$.

**Lemma 1 (discrepancy as an oscillation).** (a) $R(x+t)\ge R(x)-t$ for all real $x$ and all $t\ge0$. (b) $D_N=\sup_{\mathbb R}R-\inf_{\mathbb R}R$.

**Proof.** (a) $R(x+t)-R(x)=\Phi(x+t)-\Phi(x)-t\ge-t$. (b) For $0\le a<b\le1$ and $x_n\in[0,1)$, the difference $\lceil b-x_n\rceil-\lceil a-x_n\rceil$ equals $1$ if $a\le x_n<b$ and $0$ otherwise. Therefore $R(b)-R(a)$ is exactly the error for $[a,b)$. Pairs with $a=b$ give zero, and exchanging $a$ and $b$ changes only the sign. So $D_N$ is the supremum of $|R(x)-R(y)|$ over $x,y\in[0,1]$, which equals $\sup_{[0,1]}R-\inf_{[0,1]}R$. Periodicity replaces $[0,1]$ by $\mathbb R$. $\square$

**Lemma 2 (Fourier coefficients of $R$).** Write $\widehat R(h)=\int_0^1R(x)e(-hx)\,dx$. Then $\widehat R(0)=\tfrac12-N^{-1}\sum_n x_n$, and for $h\ne0$
$$
\widehat R(h)=\frac{\overline{S_h}}{2\pi i h},\qquad\text{so}\qquad |\widehat R(h)|=\frac{|S_h|}{2\pi|h|}.
$$

**Proof.** On $[0,1)$ the $n$th summand of $\Phi$ is the indicator of $(x_n,1)$. Its integral against $e(-hx)$ is $\int_{x_n}^1e(-hx)\,dx$. For $h=0$ this is $1-x_n$, and $\int_0^1x\,dx=\tfrac12$. For $h\ne0$ it is $(e(-hx_n)-1)/(2\pi i h)$. Integration by parts gives $\int_0^1x\,e(-hx)\,dx=-1/(2\pi i h)$. Subtracting, the constants $-1/(2\pi ih)$ and $+1/(2\pi ih)$ cancel, and
$$
\widehat R(h)=\frac1N\sum_{n=1}^N\frac{e(-hx_n)}{2\pi i h}=\frac{\overline{S_h}}{2\pi i h}. \qquad\square
$$

**Lemma 3 (the Fejér kernel).** For an integer $M\ge1$ put
$$
F_M(s)=\sum_{|h|<M}\Bigl(1-\frac{|h|}{M}\Bigr)e(hs).
$$
Then (a) $F_M(s)=M^{-1}\bigl|\sum_{j=0}^{M-1}e(js)\bigr|^2\ge0$, (b) $\int_0^1F_M=1$ and $F_M$ is even, (c) $F_M(s)=\sin^2(\pi Ms)/(M\sin^2\pi s)$ for $s\notin\mathbb Z$, and (d) for $0<\delta\le\tfrac12$,
$$
\varepsilon_M(\delta):=\int_{\delta\le|s|\le1/2}F_M(s)\,ds\le\frac1{2M\delta}.
$$

**Proof.** (a) Expanding the square gives $\sum_{j,k=0}^{M-1}e((j-k)s)$. The difference $h=j-k$ occurs for exactly $M-|h|$ pairs. (b) Only $h=0$ survives integration over a period, and the coefficients are symmetric in $h$. (c) The geometric sum is $(e(Ms)-1)/(e(s)-1)$, and $|e(\theta)-1|=2|\sin\pi\theta|$. (d) By concavity of $\sin$ on $[0,\pi/2]$, $\sin\pi s\ge2s$ for $0\le s\le\tfrac12$. So (c) gives $F_M(s)\le1/(4Ms^2)$ there. By evenness,
$$
\varepsilon_M(\delta)\le2\int_\delta^{\infty}\frac{ds}{4Ms^2}=\frac1{2M\delta}.\qquad\square
$$

## The inequality

**Theorem 1 (Erdős–Turán, explicit constants).** For any $x_1,\ldots,x_N\in[0,1)$ and every positive integer $H$,
$$
D_N\le\frac{6}{H+1}+\frac4\pi\sum_{h=1}^H\Bigl(\frac1h-\frac1{H+1}\Bigr)|S_h|
\le\frac{6}{H+1}+\frac4\pi\sum_{h=1}^H\frac{|S_h|}{h}.
$$
Thus one may take $C_1=6$ and $C_2=4/\pi$. The first version of this page had $8$ in place of $6$; see the correction note after the proof.

**Proof.** Put $M=H+1$. If $M\le3$ then $6/M\ge2>1\ge D_N$, so assume $M\ge4$ and set $\delta=2/M\le\tfrac12$. Write $A=\sup R$ and $B=\inf R$, so $D_N=A-B$ by Lemma 1(b). Let $\varepsilon=\varepsilon_M(\delta)$, so $\varepsilon\le1/4$ by Lemma 3(d).

*Smoothing.* $R$ is bounded and piecewise continuous, so the convolution $G(y)=\int_{-1/2}^{1/2}R(y+s)F_M(s)\,ds$ is defined. Because $F_M$ is even and a finite trigonometric sum, each frequency $h$ contributes $(1-|h|/M)\widehat R(h)e(hy)$. Lemma 2 gives
$$
|G(y)-\widehat R(0)|\le\sum_{0<|h|<M}\Bigl(1-\frac{|h|}{M}\Bigr)\frac{|S_h|}{2\pi|h|}
=\frac1\pi\sum_{h=1}^{H}\Bigl(\frac1h-\frac1M\Bigr)|S_h|=:T,
$$
using $|S_{-h}|=|S_h|$. Hence $G(y)-G(y')\le2T$ for all $y,y'$.

*The top.* Let $\eta>0$ and choose $x_0$ with $R(x_0)>A-\eta$. Put $y=x_0+\delta$. For $|s|\le\delta$ we have $y+s=x_0+(\delta+s)$ with $0\le\delta+s\le2\delta$, so Lemma 1(a) gives $R(y+s)\ge A-\eta-\delta-s$. For $\delta<|s|\le\tfrac12$ we use $R\ge B$. Since $F_M\ge0$ and $\int_{|s|\le\delta}sF_M(s)\,ds=0$ by evenness,
$$
G(y)\ge(A-\eta-\delta)(1-\varepsilon)+B\varepsilon=A-\varepsilon(A-B)-(\eta+\delta)(1-\varepsilon) .
$$

*The bottom.* Choose $x_1$ with $R(x_1)<B+\eta$ and put $y'=x_1-\delta$. For $|s|\le\delta$, Lemma 1(a) with $t=\delta-s\in[0,2\delta]$ gives $R(x_1)\ge R(y'+s)-(\delta-s)$, so $R(y'+s)\le B+\eta+\delta-s$. Using $R\le A$ elsewhere,
$$
G(y')\le(B+\eta+\delta)(1-\varepsilon)+A\varepsilon=B+\varepsilon(A-B)+(\eta+\delta)(1-\varepsilon) .
$$

*Conclusion.* Subtracting, $G(y)-G(y')\ge(1-2\varepsilon)D_N-2(\eta+\delta)(1-\varepsilon)$. The smoothing step gave $G(y)-G(y')\le2T$, so letting $\eta\to0$,
$$
(1-2\varepsilon)D_N\le2\delta(1-\varepsilon)+2T .
$$
On $0\le\varepsilon<\tfrac12$ the functions $(1-\varepsilon)/(1-2\varepsilon)$ and $1/(1-2\varepsilon)$ are increasing, with derivatives $1/(1-2\varepsilon)^2$ and $2/(1-2\varepsilon)^2$. At $\varepsilon=\tfrac14$ they equal $\tfrac32$ and $2$. Since $\varepsilon\le\tfrac14$ and $\delta=2/M$,
$$
D_N\le\frac{2\delta(1-\varepsilon)}{1-2\varepsilon}+\frac{2T}{1-2\varepsilon}\le3\delta+4T=\frac6M+4T,
$$
which is the first inequality. The second drops the term $-1/(H+1)$. $\square$

**Correction note (2026-12-05).** The first published version of this page (commit `30e53a3`) bounded the top estimate below by $A-\varepsilon(A-B)-\eta-\delta$ and the bottom estimate above by $B+\varepsilon(A-B)+\eta+\delta$. Those bounds are true, but they discard the factor $1-\varepsilon$ on $\eta+\delta$. The conclusion became $(1-2\varepsilon)D_N\le2\delta+2T$, and Theorem 1 was stated with $8/(H+1)$. That weaker statement is still correct. The first version also said that $8$ and $4/\pi$ were the best values the tail estimate allows. That statement was wrong, because the same tail estimate with the factor kept gives $6$. The factor-preserving step above was supplied by this book’s independent audit of the first version. This revision adopts it and updates every number that depended on $8$. It does not claim that $6$ is the best constant, either for this method or for the inequality.

**Where the constants come from.** Take $\delta=c/M$ with $c>1$ and $M\ge2c$. The tail bound gives $\varepsilon\le1/(2c)$, and the conclusion above becomes
$$
D_N\le\frac{c}{c-1}\Bigl(\frac{2c-1}{M}+2T\Bigr).
$$
The choice $c=2$ gives $6/M+4T$, that is $C_1=6$ and $C_2=4/\pi$, and it is the only choice with coefficient $4$ on $T$. Larger $c$ lowers the coefficient of $T$ but raises the resolution constant above $6$. Smaller $c$ raises the coefficient of $T$. The page does not optimize further. Kuipers and Niederreiter state Theorem 2.5 with the same pair, $6/(m+1)$ and $4/\pi$ (formula (2.33), p. 112), and reach it by a different route. They first shift the points so that the counting function has mean zero. They smooth at one extremum only, with a window whose width is the discrepancy being estimated. This bounds the largest absolute value of the normalized counting function by $3/(m+1)$ plus $2/\pi$ times the weighted sum (p. 114). Doubling gives their formula (2.40) on p. 114, the bound $6/(m+1)$ plus $4/\pi$ times the weighted sum for the discrepancy over all half-open intervals mod 1. Both sides of (2.40) are unchanged by the shift, and this proves (2.33). The two arguments reach the same constants by different smoothings. Erdős and Turán stated the theorem with an unspecified absolute constant (Theorem III, p. 1150). Sharper constants come from the Beurling–Selberg extremal functions studied by Vaaler, which this page does not prove or use.

**Corollary 2 (a two-sided quantitative Weyl criterion).** For every $h\ne0$,
$$
|S_h|\le\pi|h|\,D_N .
$$
Consequently, for an infinite sequence the following are equivalent: (i) $D_N\to0$; (ii) $S_h\to0$ for every $h\ne0$; (iii) the sequence is equidistributed in the sense of the [Kronecker–Weyl companion](05-kronecker-weyl.md#weyls-criterion).

**Proof.** Let $c=(A+B)/2$. Then $|R-c|\le D_N/2$ everywhere, and $\widehat R(h)=\int_0^1(R(x)-c)e(-hx)\,dx$ for $h\ne0$. So $|\widehat R(h)|\le D_N/2$, and Lemma 2 gives $|S_h|=2\pi|h||\widehat R(h)|\le\pi|h|D_N$. This proves (i)$\Rightarrow$(ii). Conversely, given $\epsilon>0$, choose $H$ with $6/(H+1)<\epsilon/2$. The finite sum in Theorem 1 is below $\epsilon/2$ for all large $N$, so $D_N<\epsilon$. Finally (ii)$\Leftrightarrow$(iii) is Theorem 1 of the Kronecker–Weyl companion in dimension one. $\square$

## Rotations and continued fractions

For $x_n=\{n\alpha\}$ the geometric sum gives $|S_h|\le1/(2N\lVert h\alpha\rVert)$, where $\lVert t\rVert$ is the distance to the nearest integer. Theorem 1 then gives
$$
D_N\le\frac6{H+1}+\frac2{\pi N}\sum_{h=1}^H\frac1{h\lVert h\alpha\rVert}.
$$
The sum depends on how well $\alpha$ is approximated by rationals. For $\alpha$ with bounded partial quotients it is $O((\log H)^2)$, giving $D_N=O((\log N)^2/N)$ (not proved here). In Kuipers–Niederreiter the rotation bound, with an unspecified constant, is Lemma 3.2 (pp. 122–123). The bound for the sum is Lemma 3.3 (p. 123), and Example 3.2 (p. 124) applies it to $\alpha$ of constant type, which by their remark on p. 122 means bounded partial quotients. A direct counting argument with the continued fraction removes one logarithm, and we prove that version.

Write $\alpha=[a_0;a_1,a_2,\ldots]$ for irrational $\alpha$, with convergents $p_k/q_k$. We use three classical facts. First, $q_{-1}=0$, $q_0=1$ and $q_{k+1}=a_{k+1}q_k+q_{k-1}$. Second, $p_kq_{k+1}-q_kp_{k+1}=(-1)^{k+1}$, so $\gcd(p_k,q_k)=1$. Third, $|q_k\alpha-p_k|\le1/q_{k+1}$. The pinned Mathlib proofs of the last two are recorded in the source map.

**Lemma 4 (one block).** Let $q\ge1$ and $p$ be coprime integers with $|q\alpha-p|\le1/q$. For every integer $m$ and every interval $[a,b)\subseteq[0,1)$ of length $L$,
$$
\Bigl|\#\{0\le j<q:\ \{(m+j)\alpha\}\in[a,b)\}-qL\Bigr|\le2 .
$$

**Proof.** Put $\theta=\alpha-p/q$, so $|\theta|\le1/q^2$, and $c=m\alpha$. Then $(m+j)\alpha=(c+jp/q)+j\theta$. As $j$ runs over $0,\ldots,q-1$, the residues $jp$ modulo $q$ run over all residues, so the points $z_j=c+jp/q$ modulo $1$ are a translate of the grid $\{0,1/q,\ldots,(q-1)/q\}$. The shifts $t_j=j\theta$ all have the sign of $\theta$ and satisfy $|t_j|\le(q-1)/q^2<1/q$.

Work with arcs of the circle $\mathbb R/\mathbb Z$, viewed as images of real intervals of length at most $1$. A half-open real interval of length $\ell\le1$ contains between $q\ell-1$ and $q\ell+1$ points of a translated grid, and an open one at most $q\ell+1$. Suppose $\theta\ge0$, so $0\le t_j<1/q$. If $(m+j)\alpha$ lies in $[a,b)$ modulo $1$, then $z_j$ lies in the arc $(a-1/q,b)$ of length $L+1/q$. If $L+1/q\le1$, this bounds the count by $qL+2$. Otherwise $L>1-1/q$, and the trivial count $q$ is below $qL+1$. If $z_j$ lies in $[a,b-1/q)$, then $(m+j)\alpha$ lies in $[a,b)$. When $L\ge1/q$ this gives at least $q(L-1/q)-1=qL-2$ points, and when $L<1/q$ the lower bound $qL-2$ is negative. For $\theta<0$ use the arcs $[a,b+1/q)$ and $[a+1/q,b)$ in the same way. $\square$

**Theorem 3 (rotations, with continued fractions).** Let $N\ge1$ and let $K$ be the largest index with $q_K\le N$. The discrepancy of $\{\alpha\},\{2\alpha\},\ldots,\{N\alpha\}$ satisfies
$$
N D_N\le2(a_1+a_2+\cdots+a_{K+1})-2 .
$$
If $a_k\le A$ for all $k\ge1$ and $\varphi=(1+\sqrt5)/2$, then
$$
N D_N\le 2A\Bigl(2+\frac{\log N}{\log\varphi}\Bigr)-2,\qquad\text{so}\qquad D_N=O\Bigl(\frac{\log N}{N}\Bigr).
$$

**Proof.** Expand $N$ greedily. Put $N_K=N$, $b_k=\lfloor N_k/q_k\rfloor$ and $N_{k-1}=N_k-b_kq_k$ for $k=K,K-1,\ldots,0$. Then $N_{k-1}<q_k$. Each $N_k$ is below $q_{k+1}$: for $k=K$ by the choice of $K$ and for smaller $k$ by the previous step. Since $q_{k+1}\le(a_{k+1}+1)q_k$, we get $b_k\le a_{k+1}$. At the bottom $N_0<q_1=a_1$ and $q_0=1$, so $b_0=N_0\le a_1-1$ and $N_{-1}=0$. Thus $N=\sum_{k=0}^Kb_kq_k$ with at most $(a_1-1)+a_2+\cdots+a_{K+1}$ terms.

Cut $1,\ldots,N$ into consecutive blocks: $b_K$ blocks of length $q_K$, then $b_{K-1}$ blocks of length $q_{K-1}$, and so on. For each block of length $q_k$, Lemma 4 applies with $p=p_k$, $q=q_k$, since $|q_k\alpha-p_k|\le1/q_{k+1}\le1/q_k$. For any interval of length $L$, each block’s count is within $2$ of its length times $L$. Adding over the blocks bounds the total error by twice the number of blocks. This is the first inequality.

For the second, $q_0=1\ge\varphi^{-1}$, $q_1=a_1\ge1=\varphi^0$, and $q_{k+1}\ge q_k+q_{k-1}$. Induction gives $q_k\ge\varphi^{k-1}$, using $\varphi^{k-1}+\varphi^{k-2}=\varphi^k$. Then $\varphi^{K-1}\le q_K\le N$ gives $K+1\le2+\log N/\log\varphi$. $\square$

For bounded partial quotients, Theorem 3.4 of Kuipers–Niederreiter (p. 125) proves the same order with a sharper constant. No list of $N$ points does better than $D_N\ge1/N$: an interval $[x_1,x_1+t)$ contains at least one point and has length $t\to0$. So Theorem 3 is optimal up to the logarithm. Kuipers and Niederreiter’s notes on p. 128 credit Behnke with showing that the logarithm cannot be removed for any $\alpha$. We do not use that fact.

## Three worked examples

**Example 1: the periodic failure of a rational step.** Let $\alpha=a/q$ in lowest terms with $q\ge2$. The points $\{n\alpha\}$ lie on the grid $\{0,1/q,\ldots,(q-1)/q\}$. Intervals $[t,1/q)$ with $t\downarrow0$ contain no point, so $D_N\ge1/q$ for every $N$, and the sequence is not equidistributed. Corollary 2 sees the same thing from the other side: $S_q=1$ for every $N$, so $1\le\pi q D_N$. The right side of Theorem 1 does not tend to zero. For $H\ge q$ the term $h=q$ alone contributes $\frac4\pi\bigl(\frac1q-\frac1{H+1}\bigr)$.

For $\alpha=2/5$ and $N=7$ the points are $2/5,4/5,1/5,3/5,0,2/5,4/5$, so the sorted list is $0,1/5,2/5,2/5,3/5,4/5,4/5$. Lemma 1(b) computes $D_7$ from the values just after and at each point. Just after $v$ the function $R$ equals $\#\{x_n\le v\}/7-v$, and at $v$ it equals $\#\{x_n<v\}/7-v$:

| $v$ | $0$ | $1/5$ | $2/5$ | $3/5$ | $4/5$ |
|---|---|---|---|---|---|
| $\#\{x_n\le v\}/7-v$ | $5/35$ | $3/35$ | $6/35$ | $4/35$ | $7/35$ |
| $\#\{x_n<v\}/7-v$ | $0$ | $-2/35$ | $-4/35$ | $-1/35$ | $-3/35$ |

Thus $\sup R=7/35$ and $\inf R=-4/35$, so $D_7=11/35$. The extremal intervals are $[2/5,4/5+t)$ with $t\downarrow0$. Each contains five of the seven points, against an expected $7(2/5+t)$, so the error tends to $5/7-2/5=11/35$. For $N=10$, every grid point occurs twice and $D_{10}=1/5$. Here $S_1=\cdots=S_4=0$, while $S_5=1$. With $H=4$ Theorem 1 gives only the trivial $6/5$. With $H=5$ it gives $1+2/(15\pi)\approx1.042$, still above $1$. Both values are in the [check log](../sources/SOURCES.md#ch05-erdos-turan-sources).

**Example 2: the golden ratio.** Let $\alpha=(\sqrt5-1)/2=[0;1,1,1,\ldots]$. Then $q_k=F_{k+1}$, the Fibonacci numbers $1,1,2,3,5,8,\ldots$. With all $a_k=1$, Theorem 3 gives $ND_N\le2K$, where $F_{K+1}\le N<F_{K+2}$, and therefore
$$
D_N\le\frac{2}{N}\Bigl(1+\frac{\log N}{\log\varphi}\Bigr).
$$
For $N=1000$ we have $F_{16}=987\le1000<1597=F_{17}$, so $K=15$ and $D_{1000}\le30/1000=0.03$. The proof gives more. The greedy expansion is $1000=987+13$, so there are only two blocks, and the error count is at most $4$. Hence $D_{1000}\le0.004$. Similarly $100=89+8+3$ gives $D_{100}\le0.06$.

The [check script](../sources/SOURCES.md#ch05-erdos-turan-sources) computes the points with an 80-digit integer model of $\alpha$, with rounding below $10^{-70}$. It finds $D_{100}\approx0.02692$ and $D_{1000}\approx0.00265$. It also confirms Lemma 4 for every Fibonacci $q\le144$ and every start $m<300$. For comparison, Theorem 1 with the computed $|S_h|$ gives its smallest value at $N=1000$ near $0.0188$, at $H=1363$. With the constant $8$ of the first version the minimum was $0.0201$, at $H=1601$. These are floating-point computations, not proofs. The Erdős–Turán route loses about a factor of seven here, and the block count loses less than a factor of two.

**Example 3: the quadratic sequence $\{n^2\alpha\}$ by Weyl differencing.** The geometric sum no longer applies, because the phase $hn^2\alpha$ is not linear in $n$. Squaring the sum and shifting the index replaces it by sums with the linear phases $h(2rn+r^2)\alpha$.

**Lemma 5 (van der Corput’s inequality).** For complex $u_1,\ldots,u_N$ and $1\le H\le N$, set $u_n=0$ for $n\notin[1,N]$. Then
$$
\Bigl|\sum_{n=1}^Nu_n\Bigr|^2\le\frac{N+H-1}{H}\sum_{|r|<H}\Bigl(1-\frac{|r|}H\Bigr)\sum_{n}u_{n+r}\overline{u_n}.
$$

**Proof.** Each $u_n$ appears exactly $H$ times in $\sum_{m=2-H}^{N}\sum_{j=0}^{H-1}u_{m+j}$, namely once for each $j$, with $m=n-j$. So this double sum equals $H\sum_nu_n$. The outer sum has $N+H-1$ terms. By Cauchy–Schwarz,
$$
H^2\Bigl|\sum_nu_n\Bigr|^2\le(N+H-1)\sum_m\Bigl|\sum_{j=0}^{H-1}u_{m+j}\Bigr|^2=(N+H-1)\sum_{j,k=0}^{H-1}\sum_nu_{n+j-k}\overline{u_n}.
$$
Here we put $n=m+k$. Every nonzero term has $n$ in $[1,N]$ and therefore $m$ in the range of summation. The difference $r=j-k$ occurs $H-|r|$ times. Dividing by $H^2$ proves the lemma. $\square$

**Proposition 6.** If $\alpha$ is irrational, then $\{n^2\alpha\}$ is equidistributed. Equivalently, its discrepancy tends to zero.

**Proof.** Fix $h\ne0$ and $u_n=e(hn^2\alpha)$. Then $u_{n+r}\overline{u_n}=e(h(2rn+r^2)\alpha)$. For each $r\ne0$, the $n$ with both $n$ and $n+r$ in $[1,N]$ form an interval, and $2hr\alpha\notin\mathbb Z$. The geometric sum bound gives $|\sum_nu_{n+r}\overline{u_n}|\le1/|\sin(2\pi hr\alpha)|$. The term $r=0$ equals $N$. Lemma 5, divided by $N^2$, gives
$$
|S_h|^2\le\frac{N+H-1}{NH}\Bigl(1+\frac2N\sum_{r=1}^{H-1}\frac{1-r/H}{|\sin(2\pi hr\alpha)|}\Bigr).
$$
For fixed $H$ the right side tends to $1/H$ as $N\to\infty$. Thus $\limsup_N|S_h|\le H^{-1/2}$ for every $H$, so $S_h\to0$. Corollary 2 converts this into $D_N\to0$. $\square$

The proof is qualitative. Its rate depends on the size of $\lVert2hr\alpha\rVert$ for $r<H$, which is a Diophantine question about $\alpha$. For $\alpha=\sqrt2$ the check script reports $|S_1|\approx0.0099$, $|S_2|\approx0.0030$ and $D_N\approx0.0122$ at $N=10^4$ (double precision). Theorem 1 with $H=30$ and these computed sums gives about $0.223$, against $0.288$ with the constant $8$ of the first version. The same differencing applies $\deg p-1$ times to any polynomial $p$ with an irrational non-constant coefficient (Kuipers–Niederreiter, Theorem 3.2, p. 27). The difference theorem behind it is their Theorem 3.1, p. 26, from Lemma 3.1, p. 25.

## Remarks

**What the inequality measures.** Theorem 1 uses only absolute values of finitely many exponential sums, so it is a statement about one finite multiset of points. The resolution term $6/(H+1)$ cannot be removed. In Example 1 with $H=4$ every $S_h$ vanishes for $N=10$, yet $D_{10}=1/5$. A bound of the form $C_1/(H+1)$ alone must therefore be at least $1/5$ at $H=4$, which holds since $6/5>1/5$. In general, $q$ equally spaced points have $S_h=0$ for $0<h<q$ and discrepancy $1/q$. So the order $1/(H+1)$ of the resolution term is sharp. These examples force only $C_1\ge1$, and the page does not determine the best constant.

**Relation to this book’s main line (remark only).** The arguments in P6 use exact averages over finite groups. There, a nontrivial character sums to zero exactly over a whole subgroup or coset, as in the [Kronecker–Weyl companion’s finite remark](05-kronecker-weyl.md#remarks-and-the-two-chapter-interfaces). No discrepancy estimate is needed. Theorem 1 describes the complementary situation, in which only partial or approximate cancellation is known. Examples include the windowed prime and character sums bounded in Chapter 4 by the [Pólya–Vinogradov](04-polya-vinogradov.md) and [large sieve](04-analytic-large-sieve.md) companions. The Frobenius classes of the host fields obey the Chebotarev density theorem, a finite-group analogue of equidistribution. Its quantitative forms require zero-free information about the corresponding L-functions. This page proves none of those statements and adds no claim about the Riemann Hypothesis or the reading levels of Chapter 5.

**The archive’s versions of the two tools.** The pinned archive does not state the discrepancy inequality. It does contain the two tools used above, in other forms. The nonnegativity of the Fejér kernel appears as `GlobalTheory.fejer_re_ge`: for $|w|\le1$, $\sum_{j=1}^J(1-j/(J+1))\,\mathrm{Re}\,w^j\ge-\tfrac12$. With $w=e(s)$ this is Lemma 3(a). It enters a Turán-type power-sum inequality and, through it, a zero-repulsion statement for Dirichlet L-functions. Van der Corput’s squaring trick appears for integrals with a quadratic phase, `Weyl.weyl_differencing`, used in a Hua-type orbital-integral bound. The [source map](../sources/SOURCES.md#ch05-erdos-turan-sources) gives files, lines and call sites. Both are [Lean, read] as recorded there. The discrete statements on this page are classical [Expository] proofs.

**Attribution.** Erdős and Turán proved the inequality with an unspecified constant in 1948, in a paper on the distribution of the roots of polynomials. They compared it with an earlier finite form due to van der Corput and Koksma and noted that their own statement is sharper (pp. 1150–1151). The Fejér-kernel proof with explicit constants follows the structure of Kuipers–Niederreiter’s proof of Theorem 2.5, through the counting function, its Fourier coefficients and a one-sided slope bound. The tail estimate is worked out here. The constant $6$ comes from keeping the factor $1-\varepsilon$, a step supplied by this book’s audit of the first version, which had $8$ (see the correction note). The block lemma and Theorem 3 are a version of the Ostrowski–Niederreiter argument. [Versions, theorems and pages](../sources/SOURCES.md#ch05-erdos-turan-sources)
