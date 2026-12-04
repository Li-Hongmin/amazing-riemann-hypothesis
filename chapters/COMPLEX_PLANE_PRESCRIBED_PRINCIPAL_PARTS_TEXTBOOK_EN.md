# Prescribed principal parts in the complex plane

## Motivation

A pole records the singular part of a function near one point. For example, if
$F(z)=3/(z-a)+h(z)$ near $a$, with $h$ holomorphic there, then both $F$ and
$F+e^z$ have residue $3$ and the same principal part at $a$. Even a list of
complete principal parts at every pole leaves room for an entire summand.
The plane version of Mittag–Leffler's theorem says that every admissible
list occurs and that this is exactly the remaining freedom.

[Canonical products for discrete zeros in the complex plane](COMPLEX_PLANE_CANONICAL_PRODUCTS_TEXTBOOK_EN.md) gives the multiplicative counterpart using prescribed zero orders.

In Chapter 3, the seven clauses of [PoleData](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) include
a simple-pole expansion at each point of $Z$ and an identity with a specific
Laplace transform on $\operatorname{Re}s>2$. The expansion is local.
The transform identity fixes values on an open set. These two kinds of
information have different consequences.

## Example 1. Two poles, one of order two

Prescribe $2/z^2-3/z$ at $0$ and $4/(z-1)$ at $1$. Start with
$$
F(z)=\frac{2}{z^2}-\frac{3}{z}+\frac{4}{z-1}.
$$
At $0$ the last fraction is regular. Its geometric series gives
$$
F(z)=\frac{2}{z^2}-\frac{3}{z}-4-4z-4z^2-\cdots
\qquad (0<|z|<1).
$$
At $1$, write $w=z-1$. The Taylor expansions of the other two terms give
$$
\begin{aligned}
F(1+w)
 &=\frac4w+2(1-2w+3w^2-\cdots)-3(1-w+w^2-\cdots)\\
 &=\frac4w-1-w+3w^2+\cdots
 \qquad (0<|w|<1).
\end{aligned}
$$
Thus the pole orders are $2$ and $1$, and the residues are $-3$ and $4$.
The constant Laurent coefficients are $-4$ and $-1$. Adding $z+5$ changes
these constants to $1$ and $5$, because $z+5$ is $5+z$ at $0$ and $6+w$ at
$1$. Every negative coefficient stays the same.

## Definitions and inputs

Let $A\subset\mathbb C$ have no accumulation point in $\mathbb C$.
Each $a\in A$ carries a finite negative-power sum
$$
P_a(z)=\sum_{j=1}^{m_a}\frac{c_{a,j}}{(z-a)^j}.
$$
For an actual pole take $m_a\ge 1$ and $c_{a,m_a}\ne0$. The residue is
$c_{a,1}$, which may vanish even at an actual pole. We also allow the zero
principal part if a specified point is to be regular.

To have principal part $P_a$ means that $F-P_a$, initially defined near $a$
on a punctured disk, extends holomorphically across $a$. By the Laurent
expansion and its uniqueness this prescribes exactly the negative
coefficients. An entire function is holomorphic on all of $\mathbb C$.
We use the book's existing [Laurent and pole conventions](01-statement-and-fidelity.md#1222-removing-the-gamma-factor-at-zero-and-at-one),
[power-series expansion](03-landau-window-criterion.md#from-complex-differentiability-to-a-power-series),
[holomorphic limit theorem](SCALAR_HOLOMORPHIC_MONTEL_NORMAL_FAMILIES_TEXTBOOK_EN.md#montels-theorem-and-the-common-subsequence),
and [identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity).
The holomorphic limit theorem suffices for the series below. The
[Morera companion](MORERA_LOCAL_PRIMITIVES_AND_COUNTABLE_EXCEPTION_SUPPLY_TEXTBOOK_EN.md)
gives the triangle criterion for holomorphy that also underlies the usual
proof of that limit theorem.

## A Taylor subtraction on one disk

**Lemma.** Let $a\ne0$, $0<r<|a|$ and $\varepsilon>0$. There is a Taylor
polynomial $T$ of $P_a$ at $0$ such that
$$
\sup_{|z|\le r}|P_a(z)-T(z)|\le\varepsilon.
$$
Moreover $P_a-T$ still has principal part $P_a$ at $a$.

**Proof.** The only possible singularity of $P_a$ is at $a$. Write its
Taylor series at $0$ as $\sum_{j\ge0} b_jz^j$ on $|z|<|a|$.
Choose $s$ with $r<s<|a|$ and put $M_s=\max_{|z|=s}|P_a(z)|$.
The Cauchy coefficient estimate gives $|b_j|\le M_s/s^j$.
For $T(z)=\sum_{j=0}^d b_jz^j$ this yields
$$
\sup_{|z|\le r}|P_a(z)-T(z)|
 \le M_s\sum_{j>d}(r/s)^j
 =\frac{M_s(r/s)^{d+1}}{1-r/s}.
$$
Choose $d$ so the last expression is at most $\varepsilon$. The
polynomial $T$ is holomorphic at $a$, so the difference
$(P_a-T)-P_a=-T$ extends there. $\square$

## The plane theorem

**Theorem (Mittag–Leffler).** For every such $A$ and family $(P_a)_{a\in A}$
there is a meromorphic function on $\mathbb C$ with precisely these
principal parts and with no other poles. Its pole set consists exactly
of the points with $P_a\ne0$. If $F$ is one solution, all solutions are
$F+E$ with $E$ entire. [Paper] [Helgason's Fall 2008 lecture, pp. 1–2](https://ocw.mit.edu/courses/18-112-functions-of-a-complex-variable-fall-2008/6acd70c66ac699b03c08f9e1dba247d5_lecture17.pdf)

**Proof.** Every closed disk contains finitely many points of $A$.
Otherwise compactness would give a convergent subsequence of distinct
points in the disk. A point outside $A$ has a neighborhood disjoint from $A$, by the
no-accumulation hypothesis. Thus $A$ is closed. It is countable because
the integer-radius disks exhaust the plane. If $A$ is finite, the
rational sum $\sum_{a\in A}P_a$ works. At each specified point the
remaining fractions are holomorphic. The empty sum is $0$.

For infinite $A$, reserve $P_0$ as a single rational term if $0\in A$,
and put $P_0=0$ otherwise. Enumerate $A\setminus\{0\}$ as
$a_1,a_2,\ldots$ by nondecreasing modulus. Such a listing is obtained
by sorting the finitely many points in successive unit-width annuli,
with any order within ties. Then $|a_n|\to\infty$. Write
$r_n=|a_n|/2$ and $D_n=\{z:|z|\le r_n\}$. The $D_n$ form an increasing
compact exhaustion. Use the lemma on $D_n$ to choose $T_n$ so that,
with $Q_n=P_{a_n}-T_n$,
$$
\sup_{z\in D_n}|Q_n(z)|\le 2^{-n}.
\tag{1}
$$
The candidate on $\mathbb C\setminus A$ is
$$
F(z)=P_0(z)+\sum_{n=1}^{\infty}Q_n(z).
\tag{2}
$$

**Convergence away from $A$.** For any compact
$K\subset\mathbb C\setminus A$, take $N_0$ with $K\subset D_{N_0}$.
Every summand is holomorphic on $\mathbb C\setminus A$, and for
$M>N\ge N_0$ we have
$$
\sup_{z\in K}\left|\sum_{n=N+1}^{M}Q_n(z)\right|
 \le \sum_{n=N+1}^{M}2^{-n}\le 2^{-N}.
\tag{3}
$$
In fact the tail is uniformly absolutely summable on $K$. Completeness
of $\mathbb C$ gives a sum at each point, and letting $M\to\infty$ gives
the same uniform bound for the infinite tail. The holomorphic limit
theorem gives holomorphy on the open complement of $A$.

**The principal part at a specified point.** Fix $a\in A$ and choose
$\eta>0$ with $\{z:|z-a|\le\eta\}\cap A=\{a\}$. Take $N\ge1$ large
enough that this closed disk lies in $D_N$ and, if $a=a_m$, that $N\ge m$.
Every term with $n>N$ is holomorphic on a neighborhood of the closed
disk about $a$, including at $a$ itself. Inequalities (1)–(3) therefore
give uniform convergence of that tail on the whole disk, and its sum
is holomorphic in the interior. Among the finite terms of (2), the
term assigned to $a$ is $P_{a_m}-T_m$ if $a=a_m$, and $P_0$ if $a=0$.
After subtracting $P_a$, the finite contribution is holomorphic on
the disk's interior as well. This proves the required extension of
$F-P_a$. When $c_{a,m_a}\ne0$, $(z-a)^{m_a}F(z)$ extends with value
$c_{a,m_a}$, so the order is exactly $m_a$. When $P_a=0$, the extension
is the value to use at $a$.

**The entire difference.** Let $F_1,F_2$ have the prescribed data and
be holomorphic off $A$. On a small punctured disk about each $a$, write
$F_i=P_a+h_{i,a}$ with $h_{i,a}$ holomorphic on the full disk, shrinking
to a common disk as needed. On the punctured disk,
$$
F_1-F_2=(P_a+h_{1,a})-(P_a+h_{2,a})=h_{1,a}-h_{2,a}.
$$
Define the value of the difference at $a$ to be
$h_{1,a}(a)-h_{2,a}(a)$. Continuity makes this value independent of the
disk and extensions chosen. The extended difference is holomorphic
on each disk and off $A$, hence entire. Conversely, adding an entire
function changes only the holomorphic remainder at each point and
preserves holomorphy off $A$. This also proves the assertion for finite
or empty $A$. $\square$

**Rearrangements.** With the corrections $T_n$ fixed, the sum is
independent of the order of its terms. On any given compact $K$ off
$A$, once a reordered partial sum has included all the original
indices up to $N\ge N_0$, the sum of the omitted terms has absolute
value at most $2^{-N}$, uniformly on $K$. The finite single term
$P_0$ can appear anywhere. A different listing can be used before
choosing corrections, since every listing without repetition satisfies
$|a_n|\to\infty$. The disks may then fail to be nested, but each fixed
compact disk still lies in *every* sufficiently late $D_n$. Choosing
new Taylor polynomials or new approximation radii can change the
solution by an entire function, as the theorem shows.

## Example 2. Simple poles at all positive integers

Prescribe $P_n(z)=1/(z-n)$ for $n=1,2,\ldots$. The uncorrected sum
diverges at $z=0$ as $-\sum_{n\ge1}1/n$. Subtract the constant Taylor
polynomial $P_n(0)=-1/n$ to get
$$
q_n(z)=\frac1{z-n}+\frac1n
      =\frac{z}{n(z-n)}.
$$
For any compact $K$ off the positive integers, choose $R\ge1$ with
$|z|\le R$ on $K$. When $n>2R$, we have $|z-n|\ge n-|z|>n/2$ on
the full disk $|z|\le R$, so
$$
|q_n(z)|\le \frac{2R}{n^2},\qquad
\sup_{z\in K}\left|\sum_{n>N}q_n(z)\right|
 \le 2R\sum_{n>N}\frac1{n^2}\le\frac{2R}{N}\qquad (N\ge 2R).
$$
The last inequality uses $\int_N^\infty t^{-2}\,dt=1/N$. Define
$S=\sum_{n\ge1}q_n$ on the complement. This bound proves local uniform
convergence there.

At a fixed integer $m\ge1$, write $w=z-m$. For $|w|\le 1/2$ the other
terms have denominators $m-n+w$ with $|m-n+w|\ge1/2$. Their sum is
holomorphic in $|w|<1/2$, by the same tail bound with $R=m+1$ and a finite
sum of regular terms. For $0<|w|<1/2$ we obtain
$$
\begin{aligned}
S(m+w)&=\frac1w+H_m(w),\\
H_m(w)&=\frac1m+\sum_{\substack{n\ge1\\n\ne m}}
       \left(\frac1{m-n+w}+\frac1n\right).
\end{aligned}
$$
We can also compute the constant term. Let $h_j=\sum_{k=1}^j1/k$ with
$h_0=0$. For an integer $M>m$,
$$
\begin{aligned}
\frac1m+\sum_{\substack{1\le n\le M\\n\ne m}}
       \left(\frac1{m-n}+\frac1n\right)
 &=\frac1m+h_{m-1}-h_{M-m}+h_M-\frac1m\\
 &=h_{m-1}+h_M-h_{M-m}\ \longrightarrow\ h_{m-1}.
\end{aligned}
$$
Indeed $0\le h_M-h_{M-m}\le m/(M-m+1)$. Thus at $m$ there is a single
negative term $1/w$, the residue is $1$, and the constant term is
$h_{m-1}$. Adding $e^z$ replaces $H_m(w)$ by
$H_m(w)+e^m(1+w+w^2/2+\cdots)$ and makes the constant term
$h_{m-1}+e^m$. The residues and all other negative coefficients agree.
Also $S(0)=0$ term by term, while $(S+e^z)(0)=1$.

## What the data fix

- **Residues alone.** At specified simple poles the nonzero residues
  determine the principal parts. When higher-order poles are allowed,
  $1/z$ and $1/z+2/z^2$ have the same residue at $0$ but different
  principal parts. Even with the order fixed at two, $1/z+2/z^2$ and
  $1/z+5/z^2$ differ in the second-order coefficient.
- **Complete principal parts.** The theorem fixes all finite-plane
  singular coefficients and leaves the entire summand free. One
  regular value still leaves freedom. For instance, the functions $S$
  and $S+z$ agree at $0$ and have the same principal parts.
- **Global growth or open-set values.** These are extra constraints on
  the entire summand. In Example 1 the rational solution is
  $O(1/|z|)$ as $|z|\to\infty$. If a second solution satisfies that same
  decay, their entire difference tends to zero at infinity, is bounded
  on the remaining closed disk, and vanishes by Liouville's theorem.
  An agreement on a nonempty open set also forces an entire difference
  to vanish, by the identity theorem. Growth and normalization
  constraints require their own existence checks.

The plane hypothesis concerns accumulation anywhere in $\mathbb C$.
For example, $\{1/n:n\ge1\}$ has isolated members but accumulates at
$0$, so it cannot be a pole set for a function meromorphic on all of
$\mathbb C$. An essential singularity has infinitely many negative
Laurent coefficients and falls outside the theorem. The construction
uses ordinary Taylor series on disks centered at the origin. Its scope
is the plane.

## Back to PoleData

**[Lean, read]** The A2 producer <code>Deduction.poleData_abstract</code>
starts with an entire function $f$ and $f(1)\ne0$. It forms a corrected
logarithmic derivative $N(s)=f'(s)/f(s)-s f'(1)/f(1)+k(1-s)$ and
constructs $\Phi(s)=-\operatorname{dslope}(N,1)(s)/s$. The divided
slope uses the derivative at $1$ and the quotient off $1$. At a zero
$\rho\ne0,1$, the local logarithmic derivative supplies the term
$m/(s-\rho)$ and an analytic remainder. The resulting coefficient in
$\Phi$ is $-m/(\rho(\rho-1))$. The family producer
<code>Deduction.poleData</code> takes the finite weighted sum of the
character and inverse-character transforms. It verifies the Laplace
identity for that sum and its simple-pole clauses.

The direct consumer <code>Deduction.lemmaL</code> passes the produced
$\Phi$ and its <code>PoleData</code> proof to
<code>Deduction.landau_window</code>. The latter uses
<code>landau_pole_asym</code> on a disk with a single pole, subtracting
its simple principal part and filling in the analytic remainder at
the center of that principal part. Separately, <code>landau_coeff</code>
uses the Laplace identity to compute derivatives of the same $\Phi$.
The structure requires isolation and holomorphy on the positive
half-plane, and its <code>growth</code> field bounds the *real input*
$g(u)$, for $u\ge0$. For a fixed $g$, adding an entire $E$ while
preserving <code>laplace</code> would force $E=0$ on
$\operatorname{Re}s>2$, hence everywhere. [Declaration and source map](../sources/SOURCES.md#chapter-3-prescribed-principal-parts)

**[Expository]** This is a classical companion to the
[PoleData reading](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata).
The A2 production and consumption above use explicit formulas, local
pole subtraction and transform identities. No call to the general
plane interpolation theorem was found on that route. The theorem and
the examples concern meromorphic interpolation and the entire
ambiguity it leaves.
