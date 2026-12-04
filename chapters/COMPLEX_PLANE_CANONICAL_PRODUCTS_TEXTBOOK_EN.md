# Canonical products for discrete zeros in the complex plane

## Motivation

A zero of order $m$ at $a$ fixes a local factor $(z-a)^m$. The remaining
factor is holomorphic and nonzero at $a$. If we prescribe every zero and
its order, can we assemble those local factors into one entire function?
How much of the function does that data determine?

The [principal-parts companion](COMPLEX_PLANE_PRESCRIBED_PRINCIPAL_PARTS_TEXTBOOK_EN.md)
answers the additive question. Subtract a Taylor polynomial from each
prescribed polar term to make the series converge on compact sets. For
zeros, multiply each linear factor by an exponential that cancels its
first few logarithmic terms. The resulting product converges on compact
sets and has exactly the specified zeros. The free entire summand in
Mittag–Leffler interpolation becomes a free exponential of an entire
function. The examples and plane theorem below are **[Expository]**.

## Example 1. Two double zeros and a simple zero

Prescribe double zeros at $0$ and $2$, and a simple zero at $-1$. A finite
product with these zeros is
$$
P(z)=z^2(1-z/2)^2(1+z).
$$
Changing the factor at $2$ from $1-z/2$ to $(1-z/2)e^{z/2}$ gives
$$
F(z)=z^2\bigl((1-z/2)e^{z/2}\bigr)^2(1+z)=e^zP(z).
$$
The quotients by the proposed zero factors at $0$, $2$, and $-1$ are
holomorphic on their respective disks. Their values at the centers are
$$
\begin{aligned}
\left.\frac{F(z)}{z^2}\right|_{z=0}&=1,\\
\left.\frac{F(z)}{(z-2)^2}\right|_{z=2}
 &=\left.\frac{z^2}{4}(1+z)e^z\right|_{z=2}=3e^2,\\
\left.\frac{F(z)}{z+1}\right|_{z=-1}
 &=\left.z^2(1-z/2)^2e^z\right|_{z=-1}=\frac{9}{4e}.
\end{aligned}
$$
These values are nonzero, and all the displayed factors are nonzero
away from the three listed points. On the complement, logarithmic
differentiation gives
$$
\frac{F'}{F}(z)=\frac{2}{z}+\frac{2}{z-2}+\frac{1}{z+1}+1,
\qquad
\frac{P'}{P}(z)=\frac{2}{z}+\frac{2}{z-2}+\frac{1}{z+1}.
$$
Thus the three residues are the three multiplicities. The change adds
$1$ to the logarithmic derivative and multiplies the original function
by $e^z$. Even the value of the regular factor at $0$ stays equal to $1$.

## Example 2. Simple zeros at every integer

With $E_1(w)=(1-w)e^w$, take
$$
P_N(z)=z\prod_{n=1}^N E_1(z/n)E_1(-z/n)
      =z\prod_{n=1}^N(1-z^2/n^2).
$$
The second equality holds for every finite $N$ since the two
exponentials at $n$ and $-n$ cancel. We check convergence of the
individual factors, so pairing is optional.

Fix $R\ge1$. For $n>2R$, choose the logarithms of $E_1(\pm z/n)$ on
$|z|<n$ that vanish at $0$. The existing
[logarithm of a linear factor](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk)
gives their values after the linear Taylor terms cancel.
$$
\ell_{\pm n}(z)=-\sum_{k=2}^{\infty}\frac{(\pm z/n)^k}{k},
\qquad
|\ell_{\pm n}(z)|\le 2R^2/n^2 \quad (|z|\le R).
$$
For $N\ge2R$, the sum over $n>N$ of the two sup norms is at most
$4R^2\sum_{n>N}n^{-2}\le4R^2/N$. The last bound follows by integrating
$t^{-2}$ from $N$ to infinity. With any fixed initial cutoff
$N_0\ge2R$, the product on this disk therefore tends uniformly to
$$
P_{N_0}(z)\exp\left(\sum_{n>N_0}(\ell_n(z)+\ell_{-n}(z))\right).
$$
Here exponentiation preserves uniform convergence because the partial
logarithm sums are uniformly bounded. The exponential is holomorphic
in the disk interior by the holomorphic limit theorem for the
logarithm sums, and it is nonzero everywhere on the disk. Take $R>|m|$
for any integer $m$. Exactly one simple zero factor in the finite part
vanishes at $m$, including the factor $z$ when $m=0$. At all other
points one can take a disk containing the point and read every finite
factor and the exponential as nonzero.

For each nonzero integer $a$, differentiation of the factor gives
$$
q_a(z)=\frac{1}{z-a}+\frac1a
       =\frac{z}{a(z-a)}.
$$
This is its logarithmic derivative off $a$, and it is $\ell_a'(z)$
on the disk where that logarithm was chosen. For $|a|>2R$ we have
$|z-a|\ge |a|-R>|a|/2$ on $|z|\le R$, so
$$
|q_a(z)|\le \frac{2R}{|a|^2},
\qquad
\sum_{|a|>N}\sup_{|z|\le R}|q_a(z)|\le\frac{4R}{N}
\quad (N\ge2R, a\in\mathbb Z).
$$
The derivative tail is uniformly absolutely summable on each compact
set, including disks containing earlier zeros. On compact subsets of
$\mathbb C\setminus\mathbb Z$, the finite part has no poles. The
[locally uniform derivative limit](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit)
identifies the derivative of the logarithm tail with the sum of these
derivatives. Taking the logarithmic derivative of the finite part
times that exponential yields
$$
\frac{P'(z)}{P(z)}
 =\frac1z+\sum_{n=1}^{\infty}\bigl(q_n(z)+q_{-n}(z)\bigr)
 =\frac1z+\sum_{n=1}^{\infty}\frac{2z}{z^2-n^2}
 \qquad(z\notin\mathbb Z).
$$
At any integer, the logarithmic derivative has principal part
$1/(z-m)$. Indeed the finite part contributes this term, and the
remaining finite terms and the infinite tail are holomorphic near
$m$. The positive-index summands $q_n$ are exactly the Taylor-corrected
polar terms in the [positive-integer Mittag–Leffler example](COMPLEX_PLANE_PRESCRIBED_PRINCIPAL_PARTS_TEXTBOOK_EN.md#example-2-simple-poles-at-all-positive-integers).
The inverse-square estimates apply to the individual factors and their logarithmic derivatives. [DLMF §1.10(ix), equation (1.10.22)](https://dlmf.nist.gov/1.10.E22)

## Definitions

An effective zero divisor here is a set of distinct complex points
with no finite accumulation point, with a positive integer multiplicity
at each point. Write its nonzero points as $a_n$ with multiplicities
$m_n\ge1$. Record the order at the origin by an integer $m_0\ge0$,
where $m_0=0$ means the origin is outside the divisor. A zero of order
$m$ means that locally $F(z)=(z-a)^m u(z)$ with $u$ holomorphic and
$u(a)\ne0$. We consider entire functions that are not identically zero.
Their local zero factors come from the first nonzero Taylor
coefficient and the [identity theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-analytic-identity).

For each integer $p\ge0$ define the Weierstrass elementary factor
$$
E_p(w)=(1-w)\exp\left(\sum_{k=1}^p\frac{w^k}{k}\right)
      =(1-w)\exp\left(w+\cdots+\frac{w^p}{p}\right) \quad(p\ge1),
\qquad E_0(w)=1-w.
$$
It is entire and has just the simple zero at $w=1$. We use
*canonical product* for the product of these elementary factors with
orders chosen for convergence, including the separate factor $z^{m_0}$
when writing the complete zero divisor. A fixed common order is
available for some lists, as in Example 2.

## Lemma. A uniform logarithm bound

For every integer $p\ge0$ there is a normalized logarithm $L_p$ of
$E_p$ on $|w|<1$, with $L_p(0)=0$. It satisfies
$$
L_p(w)=-\sum_{k=p+1}^{\infty}\frac{w^k}{k},
\qquad
|L_p(w)|\le 2|w|^{p+1}\le 2^{-p}\quad (|w|\le1/2).
$$

**Proof.** Use the existing [disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk)
with $a=1$ for $1-w$. Add $\sum_{k=1}^p w^k/k$ to that logarithm.
Exponentiation gives $E_p$ and the Taylor terms up to degree $p$
cancel. The remaining absolute sum is bounded by
$|w|^{p+1}/(1-|w|)$, which gives both inequalities on the half disk.
The same argument with the empty sum covers $p=0$. $\square$

## Theorem. Prescribed zeros on the plane

Every effective zero divisor as above occurs as the exact zero divisor
of an entire function $P$. For an infinite list of nonzero points, one
can choose integers $p_n\ge0$ such that
$$
P(z)=z^{m_0}\prod_{n=1}^{\infty}E_{p_n}(z/a_n)^{m_n}
$$
converges uniformly on every compact subset of $\mathbb C$, in the
sense of convergence of its entire partial products.

**Proof.** Every closed bounded disk contains only finitely many
specified points, since any infinite sequence of distinct points there
would have a convergent subsequence. The union over integer-radius
disks gives countability. In any enumeration without repetition we
have $|a_n|	o\infty$. For a finite list choose all $p_n=0$ and take
the finite product. Each factor away from its own zero is nonzero and
has precisely the required order at its own point. The empty product
is $1$, so a divisor supported only at zero gives $z^{m_0}$, and a
completely empty divisor gives $1$.

For the infinite list put $r_n=|a_n|/2$ and choose $p_n$ so that
$m_n2^{-p_n}\le 2^{-n}$. Such an integer exists for each $n$, even for
unbounded multiplicities. The lemma gives
$$
\sup_{|z|\le r_n}|m_n L_{p_n}(z/a_n)|\le 2^{-n}.
$$
Fix $R>0$. Choose $N$ large enough that $r_n\ge R$ for **every** $n>N$.
On $|z|\le R$, for $M\ge N$ write the partial product as
$$
P_M(z)=P_N(z)\exp H_{N,M}(z),\qquad
H_{N,M}(z)=\sum_{N<n\le M}m_n L_{p_n}(z/a_n).
$$
The series of sup norms is bounded by $\sum_{n>N}2^{-n}=2^{-N}$,
and the omitted tail after $M$ has norm at most $2^{-M}$. Thus
$H_{N,M}$ converges uniformly to $H_N$ on the closed disk, and $H_N$
is holomorphic in the interior by the
[locally uniform holomorphic limit theorem](04-auxiliary-prime-pairs-and-host-fields.md#p13-derivative-limit).
For complex $u,v$ of modulus at most $B$, integration of the
exponential along the segment from $u$ to $v$ gives
$|e^u-e^v|\le e^B|u-v|$. With $B=2^{-N}$ and $P_N$ bounded on the
closed disk, this proves uniform convergence of $P_M$ to
$P_N\exp H_N$ there. Every compact lies in such a disk. The limits
agree where the disks overlap because they are limits of the same
partial products, so they give one entire function.

At a specified point choose the disk with the point in its interior.
All the zero factors for that point occur in $P_N$, since the late
points satisfy $|a_n|\ge2R$. At $a_j$ the factor
$1-z/a_j=-(z-a_j)/a_j$ yields the order $m_j$ and a nonzero regular
factor. At $0$ every elementary factor is $1$, and the exponential
tail also has value $1$. The power $z^{m_0}$ therefore gives exactly
the prescribed order there, with value $1$ if $m_0=0$. At a point
outside the divisor every factor of $P_N$ and the exponential tail
are nonzero. This proves both the exact multiplicities and the absence
of extra zeros. $\square$

## Theorem. The remaining entire factor

Let $F_1$ and $F_2$ be entire functions with the same effective zero
divisor, neither identically zero. Then $F_1/F_2$ extends to a zero-free
entire function $U$, and $U=e^g$ for an entire $g$.

**Proof.** Near each common zero $a$ of order $m$, write
$F_i(z)=(z-a)^m u_i(z)$ on a common disk with both $u_i$ holomorphic
and nonzero there. Then
$$
\frac{F_1(z)}{F_2(z)}=\frac{u_1(z)}{u_2(z)}
$$
on the punctured disk. The right side extends with nonzero value
$u_1(a)/u_2(a)$. The extensions agree with the original quotient
off the divisor and with one another by continuity, giving $U$.

Choose $c\in\mathbb C$ with $e^c=U(0)$. On each open disk $|z|<j$,
$j=1,2,\ldots$, the cited disk theorem gives a holomorphic logarithm
$h_j$ of $U/U(0)$ normalized by $h_j(0)=0$. On a smaller disk the
difference between two such logarithms has exponential $1$, so its
values lie in $2\pi i\mathbb Z$. The difference is continuous on a
connected disk and vanishes at $0$, hence it vanishes everywhere on
that disk. The $h_j+c$ therefore give one entire $g$ with $e^g=U$.
Conversely, multiplying by $e^g$ for any entire $g$ preserves every
zero order and introduces no zeros. $\square$

For a chosen product $P$, all entire solutions are $P e^g$ with $g$
entire. For example, $P$ and $e^z P$ share the divisor and differ as
functions. Zero data alone therefore leave an arbitrary entire
exponent. Growth bounds, when available, are extra information.
Agreement on a nonempty open set fixes the function by the identity
theorem.

## Principal parts and zeros, term by term

At a nonzero point $a_n$, the additive datum is a finite negative-power
sum $A_n(z)$, and the multiplicative datum is a positive integer $m_n$.
The convergence corrections are
$$
\begin{aligned}
Q_n(z)&=A_n(z)-T_n(z)
 &&	ext{with }T_n	ext{ a Taylor polynomial of }A_n,\\
B_n(z)&=(1-z/a_n)^{m_n}
        \exp\left(m_n\sum_{k=1}^{p_n}\frac{(z/a_n)^k}{k}\right)
 &&	ext{with }\log B_n(z)=m_n L_{p_n}(z/a_n)	ext{ near }0.
\end{aligned}
$$
The displayed logarithm is the normalized logarithm on $|z|<|a_n|$.
Subtracting $T_n$ preserves the principal part at $a_n$. Multiplying
by the exponential preserves the order of the zero at $a_n$. On the
half-modulus disk the additive construction controls $Q_n$ by
$2^{-n}$, and the multiplicative construction controls $\log B_n$
by $2^{-n}$. Thus the former adds the small tails and the latter adds
logarithms of small tails before exponentiating. The additive formula
keeps the single principal part at $0$ as a separate summand. The
product keeps $z^{m_0}$ as a separate factor.

On a punctured disk at a specified point, the two local cancellations are
$$
\begin{aligned}
F_i &= A+h_i, & F_1-F_2&=h_1-h_2,\\
P_i &= (z-a)^m u_i, & P_1/P_2&=u_1/u_2.
\end{aligned}
$$
Here the $h_i$ and $u_i$ are holomorphic across $a$, with $u_i(a)\ne0$. The interpretation of $A$ uses the existing [Laurent and pole conventions](01-statement-and-fidelity.md#1222-removing-the-gamma-factor-at-zero-and-at-one). These cancellations give, respectively, the entire
difference and the zero-free entire ratio. Where a product solution
$P$ is nonzero,
$$
\frac{(P e^g)'}{P e^g}=\frac{P'}P+g'.
$$
Locally, $P'/P=m/(z-a)+u'/u$. The multiplicity therefore becomes the
residue of a simple pole of the logarithmic derivative. The free
holomorphic remainder survives this operation.

**Rearrangement and choice of orders.** For every fixed assignment of
orders satisfying the displayed log bounds and every permutation of its
factors, the product is the same. Fix a compact disk and an initial
segment through $N$ as in the proof. In the permuted sequence, every
sufficiently long partial product contains those first $N$ original
factors. Its other factors are the exponential of a finite subsum of
the original tail logarithms. Given any $J>N$, once the permuted
partial product contains all original factors through $J$, the omitted
logarithm sum has norm at most $2^{-J}$ on the disk. This proves the
same limit, including at zeros in the finite part. The same argument
with $Q_n$ works for fixed Taylor corrections on compact subsets off
the poles. In Example 2 the summable inverse-square bounds give
independence of order for the individual positive and negative factors.

For every enumeration there exists an assignment of orders that
works. For every two choices that yield entire products with the given
divisor, the quotient is $e^g$ for some entire $g$. The products can
differ even when both choices satisfy the displayed log bounds.
Increasing just one valid order $p_j$ to $p_j+1$ multiplies the product
by
$$
\exp\left(\frac{m_j}{p_j+1}(z/a_j)^{p_j+1}\right).
$$
This follows from the definition at the finite-product stage and
passes to the limit. Rechoosing Taylor corrections in the additive
construction can change its limit by an entire summand.

## What the Landau proof uses

**[Lean, read]** The structure <code>Deduction.PoleData</code> concerns
an already specified triple $(g,\Phi,Z)$. In the positive half-plane
it gives isolated poles of the specified $\Phi$ at $Z$, each with
punctured expansion $c/(s-\rho)+h(s)$. When $\rho$ is real the residue
is positive real. On $\operatorname{Re}s>2$ the same $\Phi$ agrees with
the Laplace transform of the specified real input $g$.

The producer <code>poleData_abstract</code> starts from a given entire
$f$ with $f(1)\ne0$. It uses <code>logDeriv_local</code> on that
function to get $m/(s-\rho)$ plus an analytic remainder near a zero
$\rho$. The expression for the constructed $\Phi$ off the zeros of
$f$ and the points $0,1$ is
$$
-\frac{f'(s)/f(s)-s f'(1)/f(1)+k(1-s)}{s(s-1)}.
$$
At a zero $\rho\ne0,1$ its residue is
$-m/(\rho(\rho-1))$. To verify this, write $r(s)=1/(s(s-1))$
and split $r(s)/(s-\rho)$ into $r(\rho)/(s-\rho)$ and
$(r(s)-r(\rho))/(s-\rho)$. The second term is analytic at $\rho$ by
<code>poleData_dslope</code>. The finite weighted family sum in
<code>poleData</code> supplies both the local pole clauses and the
Laplace identity.

In P5, <code>lemmaL</code> obtains this $\Phi$ from
<code>poleData F</code> and passes its package to
<code>landau_window</code>. The latter uses <code>landau_pole_asym</code>
to subtract the known simple principal part on a one-pole disk and
estimate derivatives of the holomorphic remainder. Its
<code>landau_coeff</code> input uses the Laplace identity to evaluate
derivatives of the same $\Phi$. P4 consumes the resulting window
criterion. The shared calculation with this companion is the local
passage from a zero factor of a given function to a pole of its
logarithmic derivative. The plane product theorem and the
Mittag–Leffler construction are classical companion results.
[Chapter 3 §3.3.3](03-landau-window-criterion.md#333-abstract-laplace-pole-packages-poledata) · [Declaration and source map](../sources/SOURCES.md#chapter-3-canonical-products)

The [Hadamard factorization for entire functions of exponential type](ENTIRE_EXPONENTIAL_TYPE_HADAMARD_FACTORIZATION_TEXTBOOK_EN.md) companion uses Jensen’s formula and bounds on selected circles to determine the degree of the entire exponent under an exponential-type bound.
