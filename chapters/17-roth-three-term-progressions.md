# Roth’s theorem on three-term arithmetic progressions

## 1. Motivation

How many integers can one select from $[N]=\{1,\ldots,N\}$ while avoiding three equally spaced points? Write $r_3(N)$ for that maximum. Behrend’s sphere supplies a large set by construction. Roth’s theorem gives an upper bound by starting with an arbitrary set $A$. For sufficiently large $N$ at a given density, the absence of progressions forces an unusually large Fourier coefficient. To turn that signal into useful information, we look for a progression on which the corresponding character changes very little. Averaging then finds a progression with increased density. [Behrend’s sphere and the host construction](17-behrends-sphere-lemma-and-host-geometry.md#p13-roth-companion)

## 2. A calculation in $[20]$ [Expository]

Take $A=\{1,4,10,13\}$. The only pairs of distinct endpoints with the same parity are $(1,13)$ and $(4,10)$. Both have midpoint $7$, which is absent. Thus $A$ is progression-free, with density $1/5$.

Work modulo $45$ for this example. The largest possible absolute value of $x+y-2z$ for $x,y,z\in[20]$ is $38$. A congruence to zero mod $45$ with these representatives therefore gives equality in the integers. Put $e(t)=\exp(2\pi it)$, $w=e(-1/3)$ and $v=e(-1/9)$. The coefficient at $r$ is the sum of $e(-rx/45)$ over the four points.

| $r$ | $\widehat{1_A}(r)$ | Calculation |
| --- | --- | --- |
| $0$ | $4$ | All terms are $1$. |
| $15$ | $4w$ | All four integers are $1$ mod $3$. |
| $30$ | $4w^2$ | The terms are the conjugates of those at $15$. |
| $5$ | $2v+2v^4$ | There are two points in each of the classes $1,4$ mod $9$. Since $v^3=w$ and $\lvert 1+w\rvert=1$, the magnitude is $2$. |

The character at $15$ is constant along every progression of step $3$. In $[20]$ its three residue classes have lengths $6,7,7$, with all four points in $P=\{1,4,7,10,13,16,19\}$. This raises density from $1/5$ to $4/7$. The interval itself contributes $w+w^2=-1$ at $15$, since $1,\ldots,18$ make six complete periods. So the coefficient of the interval-balanced function $1_A-\frac15 1_{[20]}$ is $4w+\frac15$, still large. Balancing against the interval is what makes the baseline density $1/5$.

## 3. Characters, normalization and progression counts

Let $G=\mathbb Z/M\mathbb Z$ with $M\ge 1$. A three-term progression has endpoints $x,y$ and midpoint $z$ satisfying $x+y=2z$. Equivalently, its ordered list is $(x,x+d,x+2d)$ with $d=z-x$. The count keeps the endpoints ordered and includes the diagonal $d=0$. On an odd cyclic group, the equation plus equality of any two entries forces all three to coincide. On an integer interval the same property follows by integer cancellation. Define
$$
\widehat f(r)=\sum_{x\in G}f(x)e(-rx/M),\qquad
\Lambda(f,g,h)=\sum_{\substack{x,y,z\in G\\x+y=2z}} f(x)g(y)h(z).
$$
The first two inputs of $\Lambda$ weight the endpoints. We write $\widehat A=\widehat{1_A}$ and $\Lambda(A,A,A)=\Lambda(1_A,1_A,1_A)$.

**Lemma 1 (orthogonality, inversion and Parseval) [Expository].** For $s\in G$,
$$
\frac1M\sum_{r\in G}e(rs/M)=1_{\{0\}}(s),\qquad
f(x)=\frac1M\sum_{r\in G}\widehat f(r)e(rx/M),\qquad
\sum_{r\in G}|\widehat f(r)|^2=M\sum_{x\in G}|f(x)|^2 .
$$

*Proof.* If $s=0$, every summand in the first sum is $1$. Otherwise the ratio $\zeta=e(s/M)$ differs from $1$ and $\sum_{r=0}^{M-1}\zeta^r=(1-\zeta^M)/(1-\zeta)=0$. In the inversion formula, substituting the definition leaves only the input at $x$ by the first identity. For Parseval expand the square and sum over $r$. The term $f(x)\overline{f(y)}$ is multiplied by $\sum_r e(r(y-x)/M)$, which is $M$ when $y=x$ and zero otherwise. $\square$

**Lemma 2 (trilinear count) [Expository].** For all $M\ge1$,
$$
\Lambda(f,g,h)=\frac1M\sum_{r\in G}\widehat f(r)\widehat g(r)\widehat h(-2r).
$$

*Proof.* Insert $M^{-1}\sum_r e(-r(x+y-2z)/M)$ as the constraint. The sums over $x$, $y$ and $z$ then factor. In particular $\Lambda(A,A,A)=M^{-1}\sum_r\widehat A(r)^2\widehat A(-2r)$. The factor is the reciprocal of the group order since the transforms and counts here are unnormalized. $\square$

**Lemma 3 (a large cyclic coefficient) [Expository].** Suppose $M$ is odd, $B\subseteq G$ has density $\delta=|B|/M>0$, and $\delta^2 M\ge 2$. If $B$ has no nontrivial progression in $G$, some $r\ne0$ satisfies $|\widehat B(r)|\ge\delta^2 M/2$.

*Proof.* The diagonal contributes exactly $\delta M$. The frequency zero contributes $\delta^3M^2$. Thus the nonzero frequencies must account for an absolute discrepancy of at least $\delta^3 M^2-\delta M\ge\delta^3M^2/2$. Multiplication by $-2$ permutes the nonzero residues because $M$ is odd. If $H=\max_{r\ne0}|\widehat B(r)|$, the triangle inequality and Parseval bound the discrepancy by
$$
\frac{H}{M}\sum_{r\ne0}|\widehat B(r)|^2\le H\delta M.
$$
Divide by $\delta M$. With even $M$, the frequency $M/2$ would send $-2r$ to zero and the estimate would require different treatment. $\square$

## 4. From a progression deficit to an interval-balanced coefficient

For the rest of the proof let $A\subseteq I=[N]$, $\alpha=|A|/N>0$, and take $M=2N+1$. Reduction mod $M$ is injective on $I$ and for $x,y,z\in I$ one has $|x+y-2z|\le2(N-1)<M$. Hence every progression counted among points of $I$ comes from an integer equality. The padding changes the ambient density to $|A|/M$. If $N\ge6/\alpha^2$, Lemma 3 gives $|\widehat A(r)|\ge |A|^2/(2M)\ge\alpha^2N/6$ for some $r\ne0$. A raw nonzero coefficient in Lemma 3 can detect the interval itself, so the iteration uses the balanced function supported on $I$.

**Lemma 4 (interval balance) [Expository].** If $N\ge4/\alpha^2$ and $A$ has no nontrivial three-term progression, the function $F=1_A-\alpha 1_I$ on $\mathbb Z/(2N+1)\mathbb Z$ satisfies
$$
\max_{r\ne 0}|\widehat F(r)|\ge \frac{\alpha^2 N}{28}.
$$

*Proof.* Write $U=\alpha 1_I$. The pure baseline satisfies $\Lambda(U,U,U)\ge\alpha^3 N^2/2$. Indeed a pair of endpoints admits an integer midpoint in $I$ precisely when its entries have the same parity. If $n_o,n_e$ are the parity class sizes, the number of ordered pairs is $n_o^2+n_e^2\ge(n_o+n_e)^2/2$. The actual count is $\Lambda(A,A,A)=\alpha N\le\alpha^3N^2/4$. Expanding $\Lambda(U+F,U+F,U+F)$ gives seven terms in addition to the baseline, each with at least one copy of $F$. Their sum has absolute value at least $\alpha^3N^2/4$, so one term has absolute value at least $\alpha^3N^2/28$.

For that term take one $F$ factor out of the Fourier sum in absolute value by $\max_r|\widehat F(r)|$. Cauchy–Schwarz bounds the remaining two factors, say from $f_1,f_2\in\{U,F\}$, by
$$
\frac1M\left(\sum_r|\widehat f_1(r)|^2\right)^{1/2}
          \left(\sum_r|\widehat f_2(r)|^2\right)^{1/2}.
$$
Here each occurrence of $-2r$ can be reindexed using oddness of $M$. Parseval converts the displayed expression to the product of the two norms in physical space. The squared norms are $\sum_x|U(x)|^2=\alpha^2N$ and $\sum_x|F(x)|^2=\alpha(1-\alpha)N$, both at most $\alpha N$. Divide the lower bound for the term by $\alpha N$. Finally $\widehat F(0)=|A|-\alpha N=0$. $\square$

## 5. A denser arithmetic progression

**Lemma 5 (Dirichlet approximation and partition) [Expository].** For any real $\theta$ and positive integer $Q$ there is an integer $a$ with $1\le a\le Q$ and $\|a\theta\|_{\mathbb R/\mathbb Z}\le1/Q$, where the norm is distance to the nearest integer. For $Q=\lfloor\sqrt N\rfloor$ and any integer $1\le L\le Q$, the interval $I$ partitions into ordinary arithmetic progressions $P$ of step $a$ and length $L\le |P|<2L$. If $x_P$ is the first term of $P$, then for $x\in P$,
$$
|e(-\theta x)-e(-\theta x_P)|\le \frac{4\pi L}{Q}.
$$

*Proof.* Put the $Q+1$ fractional parts of $0,\theta,\ldots,Q\theta$ into $Q$ half-open bins of width $1/Q$. Two share a bin. The positive difference of their indices gives $a$, since the difference of their fractional parts differs from $a\theta$ by an integer. The ordinary residues mod $a$ partition $I$ into progressions of length at least $\lfloor N/a\rfloor\ge Q$. In each residue class split off blocks of $L$ in order and append any final remainder of size less than $L$ to the last full block. For $x=x_P+ja$, one has $0\le j<2L$ and
$$
|e(-\theta x)-e(-\theta x_P)|
=|e(-j a\theta)-1|\le 2\pi j\|a\theta\|_{\mathbb R/\mathbb Z}\le4\pi L/Q.
$$
The inequality uses $|e(t)-1|=2|\sin(\pi t)|$ after subtracting $j$ times the integer nearest to $a\theta$. $\square$

**Proposition 6 (density increment) [Expository].** Take $K=16384$. If $N\ge(K/\alpha)^2$ and $A$ contains no nontrivial progression, there is an integer progression $P\subseteq I$ with
$$
|P|\ge \frac{\alpha}{K}\sqrt N,\qquad
\frac{|A\cap P|}{|P|}\ge \alpha+\frac{\alpha^2}{112}.
$$

*Proof.* Apply Lemma 4 and put $\theta=r/(2N+1)$ for its frequency. Set $Q=\lfloor\sqrt N\rfloor$ and $L=\lfloor\alpha Q/4096\rfloor$. Since $Q\ge\sqrt N/2$, we have $\alpha Q/4096\ge 2$, so
$$
Q\ge L\ge\frac{\alpha Q}{8192}\ge\frac{\alpha\sqrt N}{K}.
$$
Use Lemma 5 to partition $I$. With $S_P=\sum_{x\in P}F(x)$, freeze the phase at the first point of each block. The triangle inequality gives
$$
\begin{aligned}
\frac{\alpha^2 N}{28}
&\le |\widehat F(r)|\\
&\le \sum_P|S_P| + \frac{4\pi L}{Q}\sum_{x\in I}|F(x)|\\
&\le \sum_P|S_P| + \frac{8\pi}{4096}\alpha^2N
\le \sum_P|S_P| + \frac{\alpha^2N}{56}.
\end{aligned}
$$
Here $\sum_{x\in I}|F(x)|=2\alpha(1-\alpha)N\le2\alpha N$, and $8\pi/4096<1/56$. Because $\sum_P S_P=0$, the positive sums account for half the absolute mass. Hence $\sum_P\max(S_P,0)\ge\alpha^2 N/112$. The lengths sum to $N$, so by weighted averaging there is a block with $\max(S_P,0)/|P|\ge\alpha^2/112$. This block has $S_P>0$ and the claimed density. $\square$

For a fixed density floor $\delta>0$, the retained length is at least $c_\delta\sqrt N$ with $c_\delta=\delta/K$. The dependence on the density floor pays for freezing the phase to accuracy proportional to $\alpha$. Above the threshold $N\ge(K/\alpha)^6$ one may also use the absolute bound $|P|\ge N^{1/3}$.

## 6. Iteration and the double logarithm

**Theorem 7 (Roth’s bound) [Expository].** For $0<\delta\le1$ put
$$
b=\log(K/\delta),\qquad J=\left\lceil113/\delta\right\rceil.
$$
If $\log N\ge 4b\,2^J$, every $A\subseteq[N]$ of density at least $\delta$ contains a nontrivial three-term progression. In particular $r_3(N)\le160N/\log\log N$ for $N\ge3$, with natural logarithms.

*Proof.* Suppose there is a progression-free set of density $\alpha_0\ge\delta$ in $[N_0]$ with $N_0=N$. Apply Proposition 6 and pull the restricted set back along the indexing map $i\mapsto x_P+(i-1)a$ from $[|P|]$. It is injective, and it sends an integer progression of nonzero step $d$ to one of step $ad\ne0$. Thus the new set is again progression-free. Whenever the step can be applied at stage $j$, the resulting size and density satisfy
$$
N_{j+1}\ge(\delta/K)\sqrt{N_j},\qquad
\alpha_{j+1}\ge\alpha_j+\alpha_j^2/112 .
$$
In particular the densities stay at least $\delta$. Repeatedly taking logarithms and substituting the size inequality gives
$$
\log N_j\ge 2^{-j}\log N-b\sum_{i=0}^{j-1}2^{-i}\ge 2^{-j}\log N-2b .
$$
For $0\le j<J$, the hypothesis gives $\log N_j\ge 2b$ whenever stage $j$ has been reached. Therefore $N_j\ge (K/\delta)^2\ge(K/\alpha_j)^2$, which pays for the next application. Induction thus constructs all $J$ stages.

The density inequality gives
$$
\frac1{\alpha_j}-\frac1{\alpha_{j+1}}
\ge\frac1{\alpha_j}-\frac1{\alpha_j(1+\alpha_j/112)}
=\frac1{112+\alpha_j}\ge\frac1{113},
$$
since every density is at most $1$. After $J$ steps this would give $1/\alpha_J\le1/\delta-J/113\le0$. The same estimate at stage $J-1$ gives $1/\alpha_{J-1}\le 1/113<1$, already forcing density above $1$.

For any nonempty progression-free set apply the contrapositive with $\delta=|A|/N$. For $N\ge3$ this yields
$$
\log\log N < J\log 2+\log(4b)
\le \frac{114}{\delta}+\frac{4(\log K+1)}{\delta}
<\frac{160}{\delta}.
$$
We used $J\le114/\delta$, $\log 2<1$, $\log(4b)\le4b$, and $\log(1/\delta)\le1/\delta$. The empty set satisfies the bound directly. $\square$

## 7. The lower bound, the historical bounds and the source boundary

**The two inequalities.** Behrend’s construction proves existence by choosing a large layer of equal squared norm and encoding it without carries. Strict convexity rules out a midpoint of distinct endpoints. Translation by one identifies Mathlib’s interval $\{0,\ldots,N-1\}$ with $[N]$ and preserves the midpoint equation. The pinned Mathlib lower bound and Theorem 7 give
$$
\exp(-4\sqrt{\log N})\le \frac{r_3(N)}{N}
\le \frac{160}{\log\log N}\qquad(N\ge 3).
$$
The ratio of the displayed upper estimate to the displayed lower estimate is $160\exp(4\sqrt{\log N})/\log\log N$, which tends to infinity. The Fourier argument starts with a set assumed to avoid progressions and extracts a denser restriction from it. The contradiction limits the size of such a set. An existence lower bound needs a witness, supplied here by the sphere. The host uses the stronger bounded-ratio relation exclusion and its own range bound to control orbit windows. [Behrend’s proof and host window](17-behrends-sphere-lemma-and-host-geometry.md#p13-roth-companion) · [Pinned lower bound and source map](../sources/SOURCES.md#ch17-roth-sources)

**Historical bounds.** Roth published the double-logarithmic bound in 1953. Ben Green’s *Additive Combinatorics*, Theorem 3.0.1 and §§3.1–3.4, printed pp. 23–28 in the author-hosted PDF, gives a full classical proof using the Fourier transform on $\mathbb Z$. The proof above uses a finite cyclic embedding, with direct constants for the progression length and iteration. [Roth, journal record](https://doi.org/10.1112/jlms/s1-28.1.104) · [Green, Chapter 3, printed p. 23](https://people.maths.ox.ac.uk/greenbj/papers/additive-combinatorics.pdf#page=27)

Heath-Brown and Szemerédi independently obtained $r_3(N)\ll N/(\log N)^c$ for some absolute $c>0$. After the intervening improvements of Bourgain and others, Sanders’s 2011 Annals version, Theorem 1.1, gave $r_3(N)\ll N(\log\log N)^5/\log N$. Bloom and Sisask broke the logarithmic barrier with $r_3(N)\ll N/(\log N)^{1+c}$. Kelley and Meka proved a bound of the form $N\exp(-c(\log N)^{1/12})$, as follows from their Theorem 1.2. Even this latter upper estimate has a slower-decaying density scale than Behrend’s lower estimate. These are historical bounds. [Heath-Brown](https://doi.org/10.1112/jlms/s2-35.3.385) · [Szemerédi](https://doi.org/10.1007/BF01903717) · [Sanders, p. 619](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p20-p.pdf#page=1) · [Bloom–Sisask, p. 1](https://arxiv.org/pdf/2007.03528v2#page=1) · [Kelley–Meka, pp. 1–2](https://arxiv.org/pdf/2302.05537v6#page=2)

**Formal source boundary.** At the archive’s Mathlib pin, Yaël Dillies and Bhavik Mehta’s qualitative theorem is `rothNumberNat_isLittleO_id` [Lean, read]. It uses `rothNumberNat_spec` and `roth_3ap_theorem_nat`. The latter embeds the interval in an odd cyclic group, and `roth_3ap_theorem` applies the corners theorem to pairs $(x,y)$ with $y-x\in A$. The corners theorem uses triangle removal. The pinned Behrend lower bound has a separate finite-fiber proof and actual cardinality consumers. The Fourier coefficient, Dirichlet partition and explicit logarithmic upper bound above are [Expository]. The declaration map records the scope of the source search and the host’s actual sphere call. [Declaration map](../sources/SOURCES.md#ch17-roth-sources)
