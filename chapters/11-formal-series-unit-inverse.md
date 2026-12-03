<a id="formal-series-unit-inverse"></a>

# 11.4.9.13 Units in formal power series, coefficient by coefficient

**[Lean, read]** The complete local algebra constructions in Chapter 11 begin with a simple test for units by taking the constant coefficient. The test is useful even before a topology or a weight decomposition enters the argument. Its proof also works with noncommuting coefficients, where solving for a right inverse and proving it is a left inverse are separate steps.

For instance, over $\mathbb Z/4\mathbb Z$, the coefficient $2$ of $Y$ in $3(1-X-2Y)$ is nilpotent, and the series nevertheless has a multiplicative inverse because its constant $3$ is a unit. Its inverse has infinitely many nonzero coefficients. With matrix coefficients, even the order of the factors in the first positive-degree coefficient matters. Both examples are worked out below.

## Coefficients and finite products

Let $R$ be an associative unital ring and let $\sigma$ be any type of variable labels. Put $E=\mathbb N^{(\sigma)}$, the additive monoid of functions $\alpha:\sigma\to\mathbb N$ with finite support. A formal series is a function $E\to R$, written $f=\sum_{\alpha\in E}f_\alpha X^\alpha$. This notation specifies the array of coefficients. Equality is coefficientwise. The variables commute with one another and with coefficients, and the coefficient products retain their order in $R$. Write $c(f)=f_0$ and let $C(r)$ denote the series with constant $r$ and all positive-degree coefficients zero.

For an exponent $\nu$, define $D_\nu=\{(\alpha,\beta)\mid\alpha+\beta=\nu\}$. Outside the support of $\nu$ both summands are zero. On each label $s$ in that support, $\alpha(s)$ can take the $\nu(s)+1$ values from $0$ to $\nu(s)$ and $\beta(s)=\nu(s)-\alpha(s)$. The choices give a bijection with the product of these finite sets, so $D_\nu$ has exactly $\prod_{s\in\operatorname{supp}\nu}(\nu(s)+1)$ elements. In particular, $D_0$ consists of $(0,0)$. The coefficient of a product is
$$
(fg)_\nu=\sum_{(\alpha,\beta)\in D_\nu} f_\alpha g_\beta.
$$
The identity has coefficient $1$ at $0$ and $0$ elsewhere. Associativity follows by indexing either iterated product by $\alpha+\beta+\gamma=\nu$ and using $(f_\alpha g_\beta)h_\gamma=f_\alpha(g_\beta h_\gamma)$. The triple index set is finite by first choosing $(\alpha+\beta,\gamma)$ in $D_\nu$ and then $(\alpha,\beta)$ in $D_{\alpha+\beta}$. The pair formula at $0$ gives $c(fg)=c(f)c(g)$, and addition and the identity also respect $c$. In particular $c$ is a unital ring map with section $C$. [Pinned Mathlib coefficients and multiplication](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L195-L300)

Define $|\nu|=\sum_{s\in\operatorname{supp}\nu}\nu(s)$. The sum is additive on exponents. In the pointwise order, $\beta<\nu$ means $\beta\le\nu$ and $\beta\ne\nu$, hence $|\beta|<|\nu|$. In $D_\nu$, $\beta<\nu$ holds exactly when $\alpha\ne0$. In that case $\beta\le\nu$ and $|\nu|-|\beta|=|\alpha|\ge1$. These facts apply even if there are infinitely many exponents of the same degree.

## The unit theorem

**Theorem 11.4.9.13.** For every associative unital ring $R$, variable type $\sigma$ and $f\in R[[X_s:s\in\sigma]]$, there exists a two-sided multiplicative inverse if and only if $c(f)\in R^\times$. If $c(f)=u$ is a unit, its inverse series $g$ is the unique solution of $fg=1$, and also the unique solution of $gf=1$.

*Proof.* If $fh=hf=1$, take constants to obtain $f_0h_0=h_0f_0=1$. For the converse let $v=u^{-1}$, so $uv=vu=1$. Set
$$
g_0=v,\qquad
g_\nu=-v\sum_{\substack{(\alpha,\beta)\in D_\nu\\\alpha\ne0}}
          f_\alpha g_\beta\quad(\nu\ne0).
$$
For each exponent the right side is a finite sum of previously defined coefficients. Induct on the natural number $|\nu|$, defining every coefficient of degree $d$ from degrees strictly below $d$. This constructs the array with no choices of an order within a degree. The same recursion with any initial value $v\in R$ is the auxiliary array `inv.aux`. Its coefficient lemma `coeff_inv_aux` writes the excluded summands as zero with the guard $\beta<\nu$. The source defines the recursion by the well-founded order on finitely supported exponents. Total degree exhibits why its calls descend. The displayed Lean coefficient lemmas use decidable equality for the finite sums. The definitions and unit theorem choose it classically and quantify over arbitrary $\sigma$. The specialization `invOfUnit f u` uses the inverse of the supplied coefficient unit. Its definition accepts any $u\in R^\times$, and the product theorems require the compatibility $f_0=u$. [Pinned recursion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L53-L102)

To prove $fg=1$, its coefficient at $0$ is $uv=1$. For $\nu\ne0$, write $S_\nu$ for the sum in the recurrence. The pair $(0,\nu)$ gives $u g_\nu$ and every other pair gives a term of $S_\nu$. Thus
$$
(fg)_\nu=u g_\nu+S_\nu
=u(-vS_\nu)+S_\nu
=-(uv)S_\nu+S_\nu=0.
$$
The recursion multiplies by $-v$ on the left because $u$ occurs on the left of $g_\nu$. Each summand keeps $f_\alpha$ before $g_\beta$. This is `mul_invOfUnit`. [Pinned right inverse proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L104-L127)

Here is the cancellation used to prove the other product. If $r$ is a series and $d\,r_0=0$ implies $d=0$ for every $d\in R$, then $zr=0$ implies $z=0$. Indeed, induct on $|\nu|$ in
$$
0=(zr)_\nu=z_\nu r_0+
   \sum_{\substack{(\alpha,\beta)\in D_\nu\\\beta\ne0}} z_\alpha r_\beta.
$$
Every $\alpha$ in the sum has smaller degree, so the sum vanishes. At degree zero the sum is empty. The implication in $R$ gives $z_\nu=0$ in every degree. Therefore $ar=br$ gives $(a-b)r=0$ and then $a=b$. The left-sided version uses $rz=0$, isolates $r_0 z_\nu$ from $(0,\nu)$ and uses $|\beta|<|\nu|$ in all other pairs. Thus a coefficient that cancels on both sides gives a series that cancels on both sides. In Lean these are `mem_nonZeroDivisorsRight_of_constantCoeff`, `mem_nonZeroDivisorsLeft_of_constantCoeff` and their conjunction `mem_nonZeroDivisors_of_constantCoeff`. Membership in `nonZeroDivisorsRight` means right multiplication has zero kernel. The ring lemma `mul_cancel_right_mem_nonZeroDivisors` uses that component to turn equality of products into equality of their left factors. [Pinned lifting of cancellation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/NoZeroDivisors.lean#L50-L101) · [Pinned right cancellation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Ring/NonZeroDivisors.lean#L102-L118)

Apply right cancellation to $r=g$. Its constant $v$ cancels because $dv=0$ implies $d=(dv)u=0$. Now
$$
(gf)g=g(fg)=g\,1=g=1g.
$$
Cancel $g$ on the right to obtain $gf=1$. This is the order of operations in `invOfUnit_mul`. The factor cancelled is $g$, whose right regularity was proved directly from its constant coefficient. Finally, if $fh=1$ then $h=(gf)h=g(fh)=g$. If $hf=1$ then $h=h(fg)=(hf)g=g$. The two equalities $fg=gf=1$ give the unit witness in `isUnit_iff_constantCoeff`. This argument includes the empty variable type, where only degree zero occurs, and the zero ring, where $1=0$ is its unique unit. $\square$ [Pinned left inverse and unit criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L129-L145)

## Two all-degree calculations

**Example 1 (a nilpotent coefficient).** Let $R=\mathbb Z/4\mathbb Z$ and take $f=3(1-X-2Y)=3-3X-6Y$. The inverse has constant $3$, since $3^2=1$ in $R$. With $g_{ij}=0$ if either index is negative, the positive-degree recurrence becomes $g_{ij}=g_{i-1,j}+2g_{i,j-1}$. Induction on $i$ first gives $g_{i0}=3$. For $j=1$, $g_{i1}=g_{i-1,1}+6$ gives $g_{i1}=6(i+1)=2(i+1)$ in $R$. At $j=2$, the contribution $2g_{i1}$ is zero since $2^2=0$, and induction from $i=0$ gives $g_{i2}=0$. Induction on $j$ then gives $g_{ij}=0$ for $j\ge2$. In series notation,
$$
g=\sum_{i\ge0}3 X^i+\sum_{i\ge0}2(i+1)X^iY.
$$

The coefficient of $X^iY^j$ in $fg$ is $3(g_{ij}-g_{i-1,j}-2g_{i,j-1})$. In $gf$ the convolution gives $g_{ij}3-g_{i-1,j}3-g_{i,j-1}6$, which is the same expression by commutativity in $R$. At $(0,0)$ the value is $9=1$. For $j=0$ and $i>0$, the difference of the two coefficients $3$ is zero. For $j=1$ the difference of the first two coefficients is $2$ for every $i\ge0$, including $i=0$, and $2g_{i0}=6=2$. For $j=2$ the only possible contribution is a multiple of $2g_{i1}=0$. For $j\ge3$ all three terms are zero. Both products equal $1$ in every bidegree.

**Example 2 (ordered matrix coefficients).** In $R=M_2(\mathbb Q)$ take
$$
A=\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad
D=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B=AD=\begin{pmatrix}0&2\\1&0\end{pmatrix}.
$$
Here $AB=\begin{pmatrix}0&4\\1&0\end{pmatrix}$ and $BA=\begin{pmatrix}0&2\\2&0\end{pmatrix}$. For $f=A+BX$ the recurrence is $g_0=A^{-1}$ and $g_n=-A^{-1}B g_{n-1}=-Dg_{n-1}$ for $n\ge1$. Thus $g_n=(-D)^n A^{-1}$. Since $D^2=I_2$, the even coefficients are $\operatorname{diag}(1/2,1)$ and the odd coefficients are
$$
-D A^{-1}=\begin{pmatrix}0&-1\\-1/2&0\end{pmatrix}.
$$
Moving $A^{-1}$ to the left in the odd coefficient would put $-1/2$ in the top right and $-1$ in the bottom left.

In degree zero the two products give $AA^{-1}=I_2$ and $A^{-1}A=I_2$. For every $n\ge1$,
$$
\begin{aligned}
(fg)_n
 &=A g_n+B g_{n-1}\\
 &=A\bigl((-D)^n+D(-D)^{n-1}\bigr)A^{-1}=0,\\
(gf)_n
 &=g_n A+g_{n-1}B\\
 &=(-D)^n+(-D)^{n-1}D=0.
\end{aligned}
$$
The last cancellation uses powers of the single matrix $D$ and the factorization $B=AD$. The products retain the order of $A$ and $B$ from the original convolution.

## The maximal ideal and the original consumers

**Corollary.** If $R$ is a commutative local ring with maximal ideal $\mathfrak m$, the formal series ring is local for every $\sigma$, with maximal ideal $c^{-1}(\mathfrak m)$ and residue field $R/\mathfrak m$.

*Proof.* The theorem identifies the nonunits with $c^{-1}(\mathfrak m)$. The composite $f\mapsto c(f)\bmod\mathfrak m$ is onto by constants and has this kernel, so the preimage ideal is maximal. Every proper ideal consists of nonunits and is contained in this ideal, giving uniqueness. In the pinned local instance, locality of $R$ gives a unit among $c(f)$ and $1-c(f)=c(1-f)$. By `mul_invOfUnit` and commutativity of the series ring, this gives a unit among $f$ and $1-f$. That is the criterion used by `IsLocalRing.of_isUnit_or_isUnit_one_sub_self`. The series ring is nontrivial because it contains the constant copy of $R$. $\square$ [Pinned local instance](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L147-L158)

**The same complete local algebra.** [Lean, read] In A2 `CoMvps.lean:21–40`, `co_mvps` takes $R$ with `IsCO O R` and the original finite label type $\sigma$. Its local field at line 29 is precisely the instance above. The structure map stays $O\to R\overset{C}{\longrightarrow}R[[X_s]]$. At lines 34–36 taking constants of a unit proves reflection along this map because $O\to R$ reflects units. At lines 37–40 the residue representative of $c(f)$ in $O$ represents $f$ itself under the residue test just proved. The one-variable wrapper `PowerSeries.isUnit_iff_constantCoeff` at `PowerSeries/Inverse.lean:111–113` forwards to the multivariable criterion. A2 `MemMaxPow.lean:7–10` uses it to detect the maximal ideal in $O[[X]]$. In the existing power criterion the test pays the constant-term condition on the maximal-ideal factor at lines 40–43 and puts $X$ in that ideal at line 60. `adicComplete.lean:12–17` uses the resulting test at each depth. The separate completeness and Noetherian fields use the earlier arguments on the same variables and coefficient ring. [Complete local closure](11-the-window-bound-vwin.md#114910-from-coefficient-limits-to-complete-local-power-series-and-quotients) · [Noetherianity](11-the-window-bound-vwin.md#formal-power-series-noetherian)

**The same weighted presentation.** [Lean, read] In `PartClosed.lean:95–105`, let $r\in\mathfrak m_R$ and lift it to $f$ along the original $W.\pi:O[[X_s:s\in W.\sigma]]\to R$. If $c(f)$ were a unit in $O$, $f$ would be a unit by the theorem and $W.\pi(f)=r$ would be a unit under the ring map. Hence $c(f)\in\mathfrak m_O$. The existing finite-variable lemma for the constant-free part places $f-C(c(f))$ in the ideal generated by the variables. The constant belongs to the image of $\mathfrak m_O$ under $C$. Write $J$ for the ideal of the presentation ring generated by the variables and $C(\mathfrak m_O)$. The lift shows $\mathfrak m_R\subseteq W.\pi(J)$. The hypotheses on the variable images and unit reflection along $O\to R$ give $W.\pi(J)\subseteq\mathfrak m_R$ at lines 88–94. Line 110 uses the powers of this same image ideal. The established all-depth projection argument at lines 106–134 gives weight closure. `ContSection.lean:99–108` applies it to the same kernel element in every depth. [Weighted sections](11-the-window-bound-vwin.md#11499-how-continuous-weighted-matrix-lifts-preserve-the-same-form)

**The same local chart.** [Lean, read] For the field $E$ of `LocGood.lean:10–15`, the preimage formula is $\mathfrak m_{E[[X_s]]}=\ker c$. Lines 60–65 use it to annihilate both terms in a linear coefficient of the product of two maximal-ideal elements. Lines 67–80 use the established finite-variable factorization and this same membership test on each factor for the converse. The production theorem consumes these implications on the chart over $E=\operatorname{Frac}(O)$, with labels $\operatorname{Fin}(12)$, at lines 114–124. [Local chart](11-the-window-bound-vwin.md#11494-local-conjugacy-stability-and-the-nondegenerate-tangent-chart)

## Boundaries of the construction

**Infinitely many variables.** [Expository] On labels $\mathbb N$, let $S$ be the array with coefficient $1$ at each unit exponent $e_s$ and zero otherwise. The series $1-S$ has inverse with coefficients $g_\nu=|\nu|!/\prod_{s\in\operatorname{supp}\nu}\nu(s)!$, read as natural integers mapped to $R$. The integer counts words containing $\nu(s)$ copies of each label $s$. The empty word gives $g_0=1$. For $\nu\ne0$, first letters partition this finite set into the sets counted by $g_{\nu-e_s}$ for $s\in\operatorname{supp}\nu$. Thus the coefficient in $(1-S)g$ is $g_\nu-\sum_{s\in\operatorname{supp}\nu}g_{\nu-e_s}=0$. Partition by last letters for the same calculation in $g(1-S)$. Over a nonzero $R$ the degree-one part of $S$ has infinitely many terms, while every convolution at a fixed $\nu$ has the finite set $D_\nu$ computed above.

**Which inverse?** [Lean, read] Over a field $k$, the pinned totalized `Inv` uses `inv.aux` with $v=(c(f))^{-1}$. For $X=X_s$ this seed is $0^{-1}=0$, and the recurrence has zero constant and the left factor $-0$ at every other exponent. Thus Mathlib gives $X^{-1}=0$ in the series ring. Its product with $X$ is zero. In fact, the constant of $Xh$ is zero for every $h$, so $X$ has no multiplicative unit inverse. In one variable, $X$ is its own inverse under substitution since it is the identity for composition. For a general one-variable series with zero constant over a commutative ring, the criterion for a substitution inverse with zero constant is that its linear coefficient be a unit. In the Laurent series field $k((X))$, the monomial of exponent $-1$ is the multiplicative inverse of $X$. The present recurrence uses nonnegative exponents throughout. Analytic reciprocals require an analytic function on a domain and are defined wherever the function is nonzero. Over $\mathbb C$, for example, the array $1+\sum_{n\ge1}n!X^n$ is a formal unit, whereas its series diverges at every complex $X\ne0$ by the term test. [Pinned totalized inverse](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L184-L242) · [Pinned variable case](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/MvPowerSeries/Inverse.lean#L281-L285)

**A cross-chapter use.** [Lean, read] In the formal-group logarithm discussion, `HomPsSubstMvSubst.lean:92–103` applies the criterion to the substituted divided difference, whose constant is $1$ in the normalized source. This permits cancellation from $(a-b)D(a,b)=0$. That use is multiplication by a unit. The Chapter 8 constructions of inverses under composition and their integrality are separate results. [Chapter 8, §8.4.24](08-divisibility-at-inert-primes.md#8424-existence-uniqueness-and-all-orders-integrality-of-the-formal-group-logarithm-law)

**Sources and reading scope.** Peter J. Cameron, *Notes on counting*, author-hosted April 2003 PDF, §1.2, printed pp. 5–7 and Proposition 1.1 on p. 7, gives the commutative one-variable recurrence. The proof here follows the pinned Mathlib construction and its right-cancellation supply for arbitrary rings and variable types. The examples are textbook calculations. The underlying `DFinsupp.wellFoundedLT` and multiset antidiagonal stay at their named interfaces. The local and weighted applications inherit the established Noetherian, completeness, Krull and weight-closure inputs. Independent review and Lean kernel replay remain [Open]. [Cameron, p. 7](https://webspace.maths.qmul.ac.uk/p.j.cameron/notes/counting.pdf#page=13) · [Declaration map and attribution](../sources/SOURCES.md#chapter-11-formal-series-unit-inverse)
