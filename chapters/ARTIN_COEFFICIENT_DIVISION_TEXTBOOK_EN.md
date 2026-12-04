# 10.4.9.1 Finite Artin coefficient division in Step

## Motivation

A presentation matrix in [§10.4.9](10-congruence-modules-to-sha.md#1049-positive-order-induction-and-the-determinant-coefficient-bound) may have zero determinant after specialization. The argument still needs a row of its adjugate that survives multiplication by a specified scalar. The initial adjugate test from [§10.4.7.6](10-congruence-modules-to-sha.md#10476-producing-the-initial-adjugate-seed-scalar-descent-unused-left-places-and-the-ramified-ideal-threshold) supplies a low-degree unit coefficient after deleting the unused left coordinates. Step converts that input into a divisibility relation in a finite ring. It also arranges that the same ring retains an element that detects the desired nonvanishing.

## Two divisions by hand [Expository]

**Over $\mathbb Z/9$.** Extend the calculation of Example 10.16. Put $S=\mathbb Z/9$, $A=S[t]/(t^6)$ and $P=t+3$. Modulo $P$ we substitute $t=-3$, so $t^2=0$ there. The explicit quotient for $t^2$ is $t-3$, since
$$
(t+3)(t-3)=t^2-9=t^2.
$$
For $G=t^3+5t^2+4t+2$, subtract $t^2P$, leaving $2t^2+4t+2$. Subtract $2tP$, leaving $7t+2$. Subtract $7P$, leaving $8$. Thus
$$
G=P(t^2+2t+7)+8 .
$$
The remainder agrees with $G(-3)=2-12=8$ in $S$. For $\lambda=3$, $b=2$ and $h=6$, we have $3t^5\ne0$. Multiplying $3t^3P$ by $t-3$ gives $3t^5$, so $3t^3P\ne0$. The remainder algorithm below gives the same quotient: its first shifted part is $t^2+5t+4$, the next error is $-3(t^2+5t+4)=6t^2+3t+6$, and the next shifted part is $6t+3$. The two low parts are $2$ and $6$. The top coefficient $3t^5$ vanishes if we reduce the constants modulo $(3)$ or truncate by $t^5$. The nonzero nonunit divisor $3t$ fails the corresponding power test: all coefficients in its multiples are divisible by $3$, so $t^j\notin(3t)$ for $0\le j<6$. The same obstruction holds even with the nonzero constant divisor $3$.

**Over a ramified coefficient ring.** Continue the ramified example of §10.4.7.6. Take $O=\mathbb Z_2[\zeta_3,\varpi]$, with $\zeta_3^2+\zeta_3+1=0$ and $\varpi^2=2$, and put $S=O/(\varpi^3)$. Here $\varpi^2=2\ne0$, $\varpi^3=0$ and $S/(\varpi)=\mathbb F_4$. Use $A=S[t]/(t^8)$ and the divisor $P=(1+t)(t+\varpi)$. Its constant term $\varpi$ is in the maximal ideal, and its coefficient of $t$ is the unit $1+\varpi$. Since
$$
(t+\varpi)(t^2-\varpi t+\varpi^2)=t^3+\varpi^3=t^3,
$$
a quotient for $t^3$ by $P$ is $(t^2-\varpi t+\varpi^2)\sum_{j=0}^7(-t)^j$ in $A$. For $G=t^4+\varpi t^2+1$, first divide by $t+\varpi$. Subtracting $t^3(t+\varpi)$ leaves $-\varpi t^3+\varpi t^2+1$. Subtracting $-\varpi t^2(t+\varpi)$ leaves $(\varpi+\varpi^2)t^2+1$. Subtracting $(\varpi+\varpi^2)t(t+\varpi)$ leaves $-\varpi^2t+1$. Subtracting $-\varpi^2(t+\varpi)$ leaves $1$. The quotient for $P$ is therefore
$$
\bigl(t^3-\varpi t^2+(\varpi+\varpi^2)t-\varpi^2\bigr)\sum_{j=0}^7(-t)^j ,
$$
with remainder $1$. In $A/(P)\cong S$, evaluation at $-\varpi$ shows that $t^2$ survives as $\varpi^2$, so the power $3$ is sharp. With $\lambda=2=\varpi^2$, $b=3$ and $h=8$, the surviving product is $\lambda t^7$. The ideal $(4)=(\varpi^4)$ would retain the coefficient $\varpi^3$, whose valuation exceeds $v_\varpi(2)=2$. Reduction by $(2)=(\varpi^2)$ would kill $\lambda$. In the shorter truncation $S[t]/(t^2)$ the identity $(t+\varpi)(t-\varpi)=-\varpi^2$ shows why degree-zero remainders can lose uniqueness: $\varpi^2$ and $0$ represent the same class modulo $P$ there.

## The finite coefficient ring and its truncation

Let $S$ be a finite commutative local ring with maximal ideal $\mathfrak n$, residue field $k$ and $\mathfrak n^N=0$ for some $N\ge1$. For $h\ge1$, set $A_h=S[t]/(t^h)$. The same ring is obtained by taking the first $h$ coefficients of a formal power series. Every class is represented uniquely by $\sum_{j=0}^{h-1} c_jt^j$. This follows by separating polynomial terms of degree $<h$ from multiples of the monic $t^h$. Thus, for $c\in S$ and $j\ge0$,
$$
ct^j\ne0\quad\Longleftrightarrow\quad c\ne0\text{ and }j<h .
$$

The kernel of $A_h\to k$ given by taking the constant coefficient and reducing is $\mathfrak n A_h+(t)$. Its $(N+h-1)$-st power vanishes: every product has at least $N$ factors from $\mathfrak n$ or at least $h$ from $(t)$. For an element $V$ with unit constant term $v_0$, write $V=v_0(1+z)$ with $z\in(t)$. The inverse is $v_0^{-1}\sum_{j=0}^{h-1}(-z)^j$. An invertible element must have invertible image in $k$. Hence $A_h$ is finite local and the unit test is exactly the constant-coefficient residue test.

### Lemma. A low unit coefficient gives a power divisor [Lean, read]

Suppose $P=\sum_i p_it^i\in S[t]$ has a unit coefficient at some degree $d_*\le w$. Let $d$ be the least index with nonzero residue. For a principal maximal ideal $\mathfrak n=(\pi)$, the archive proves that the image of $P$ divides $t^{Nw}$ in $A_h$ whenever $\pi^N=0$. The formulation for a general nilpotent maximal ideal follows by the same quotient argument [Expository].

*Proof.* Split $P=L+t^d V$ with $L=\sum_{i<d}p_it^i\in\mathfrak n S[t]$ and $V(0)=p_d\in S^\times$. Write the same letters for their images in $A_h$. In $A_h/(P)$,
$$
t^d=-LV^{-1}\in \mathfrak n\bigl(A_h/(P)\bigr).
$$
Taking the $N$-th power gives $t^{Nd}=0$ in that quotient. Since $d\le w$, multiplying by $t^{N(w-d)}$ gives $t^{Nw}=0$ there. Membership in $(P)$ is precisely divisibility by $P$. The archive uses $L=\pi A'$ and the vanishing of $\pi^N$. [A2 declarations and source reading](../sources/SOURCES.md#chapter-10-finite-artin-coefficient-division)

### Explicit quotient and finite remainder [Expository]

For the power division let $D=t^d$, $a=LV^{-1}$, so $P=V(D+a)$ and $a^N=0$. Multiplication of the finite geometric sum gives
$$
P\left(V^{-1}\sum_{j=0}^{N-1}D^{N-1-j}(-a)^j\right)=D^N.
$$
Multiply the displayed quotient by $t^{N(w-d)}$ for the quotient of $t^{Nw}$. This identity holds for every $h\ge1$. Its target for exponent $Nw$ is nonzero precisely when $Nw<h$. If all visible coefficients of $P$ belong to $\mathfrak n$, then $(P)$ maps to zero in $k[t]/(t^h)$, whereas each $t^j$ for $0\le j<h$ survives there. A unit coefficient among the visible degrees is therefore necessary for division of any nonzero pure power. For $d=0$, $P$ is a unit and division has remainder zero. For $d\ge h$, all visible coefficients of $P$ belong to $\mathfrak n$, and $t^{Nd}$ is already zero.

For a remainder algorithm suppose $d<h$. On representatives of degree $<h$, define $\rho_d(G)$ by keeping degrees $<d$ and $\sigma_d(G)$ by shifting the other coefficients down by $d$. For $f=V^{-1}P=t^d+a$, begin with $E_0=G$ and form
$$
E_{j+1}=-a\,\sigma_d(E_j).
$$
The identity $E_j=f\sigma_d(E_j)+\rho_d(E_j)+E_{j+1}$ follows by splitting the coefficients. Each new error has one additional factor from $\mathfrak n$, so $E_N=0$. Summing gives
$$
G=P V^{-1}\sum_{j=0}^{N-1}\sigma_d(E_j)+
  \sum_{j=0}^{N-1}\rho_d(E_j).
$$
The second sum has degree $<d$. For $0<d<h$, apply the procedure to $G=t^d$. The quotient for $f$ is $1$ modulo $\mathfrak n A_h$, hence a unit, and its remainder $R_d$ belongs to $\mathfrak n S[t]$. Consequently $W=t^d-R_d$ is monic in $S[t]$ and generates $(P)$ in $A_h$.

For the particular divisor $P$, uniqueness holds exactly when $t^h\in(W)$ in $S[t]$. Indeed $A_h/(P)=S[t]/(W,t^h)$, and the unique degree-$<d$ representatives for $S[t]/(W)$ stay distinct precisely when imposing $t^h=0$ kills no class. If $h\ge Nd$, then $t^h\in(W)$ already in $S[t]$: in the quotient $t^d=R_d\in\mathfrak n(S[t]/(W))$. Therefore $A_h/(P)\cong S[t]/(W)$ and the remainder of degree $<d$ is unique by monic polynomial division. Multiples of $P$ can have several quotients in $A_h$; two quotients for the same dividend and remainder differ by an element annihilated by $P$. The bound $h\ge Nd$ is uniform in $P$. When $0<d<h<Nd$, take $S=k[\pi]/(\pi^N)$ and $P=t^d-\pi$. Write $h=ud+v$ with $v<d$. The remainder of $t^h$ in $S[t]/(P)$ is the nonzero $\pi^u t^v$, so truncating further by $t^h$ makes that low remainder represent zero. The same example has $t^{Nd-1}=\pi^{N-1}t^{d-1}\ne0$ in $S[t]/(P)$, showing sharpness of the power bound when $h\ge Nd$ and $d>0$. [Monic division and quotient power bases](../sources/SOURCES.md#chapter-10-finite-artin-coefficient-division)

## From the adjugate polynomial to one finite ring [Lean, read]

Let $O$ be a DVR with finite residue field $k$, uniformizer $\varpi$ and a nonzero $\lambda$ of valuation $e<\infty$. Then
$$
I=(\lambda)\mathfrak m_O=(\varpi^{e+1}).
$$
The quotient $R=O/I$ is finite, since its $e+1$ consecutive filtration factors are copies of the finite residue field. It kills $I$, and the image of $\lambda$ is nonzero. For any $c\in O$, the condition $c\notin I$ says $v_\varpi(c)\le e$. In Step $\lambda=\ell^\nu$, so even in the ramified case the valuation of this element is exactly the retained threshold.

Let $F$ be a polynomial in a finite set of variables, and let $K$ be the set to be assigned zero. Suppose a monomial of degree $d_*\le w$ avoiding $K$ has unit coefficient. Kill $K$ and reduce modulo $\varpi$. The homogeneous part $H$ of degree $d_*$ is nonzero since the selected monomial keeps its coefficient. Over an algebraic closure of $k$, the polynomial $H\prod_{q\notin K}X_q$ is nonzero. A nonzero polynomial over an infinite field has a nonzero evaluation, by induction on the number of variables and the finite root bound in one variable. This gives a point $\beta$ with all its surviving coordinates nonzero and $H(\beta)\ne0$. The finitely many coordinates generate a finite field extension $k'/k$. The extension matters: over $\mathbb F_3$, $X^2-Y^2$ vanishes at every pair of nonzero coordinates, but at $(\alpha,1)$ with $\alpha^2=-1$ in $\mathbb F_9$ it is nonzero.

Choose a primitive element of $k'/k$ and lift its monic minimal polynomial to a monic $g\in R[Z]$. Take $S=R[Z]/(g)$. By monic division this ring is finite free over $R$ with basis starting at $1$, so the map $R\to S$ is injective. Reduction modulo $\varpi S$ gives $k'$. The ideal $\varpi S$ is nilpotent, so every element of $S$ with nonzero residue is a unit: lift an inverse of the residue and invert the resulting $1$ plus a nilpotent. In particular $S$ is local. Choose lifts $a_q$ of $\beta_q$ and enforce $a_q=0$ for $q\in K$. Every other $a_q$ is a unit. In $P(T)=F(a_qT)$ the coefficient of $T^{d_*}$ reduces to $H(\beta)$ because substituting $X_q=a_qT$ sends each monomial of total degree $j$ to a scalar times $T^j$.

Now set $b=(e+1)w$, $h=2b+2$ and $A=A_h$ over this $S$. The power-divisor lemma, the inclusion of constants and the unique truncated representatives give simultaneously
$$
IA=0,\qquad t^h=0,\qquad
\lambda t^{2b+1}\ne0,\qquad F(a_qt)\mid t^b .
$$
A2 proves these assertions in §10.4.9's actual supplier, using a monic lift and then an adjoining-root quotient for $t^h$. [Supplier and wrapper](../sources/SOURCES.md#chapter-10-finite-artin-coefficient-division)

## What Step uses in the same ring [Lean, read]

The determinant test asks for a coefficient outside $I$ in each lift of each computed determinant. The adjugate test in positive size fixes an entry for each presentation, with a unit coefficient avoiding the unused coordinates in every lift of that entry.

1. **The old matrix.** Write $O=O_0(i)$, $J=\ell^{M-\nu-1}$ and $r=D.R.r$. The assumptions of Step include $\nu>0$, $\nu+2\le M$ and $h+2r\le J$. In the branch where the old determinant test $\mathrm{NF}(P_{\rm places},h)$ fails, select a matrix $\Phi$ and a determinant lift $F_0$ with all coefficients of degree $<h$ in $I$. For that same matrix, $\mathrm{NFit}(P_{\rm places},w+1)$ gives the adjugate entry and its lift $F_1$ with a unit coefficient avoiding $K$. The empty matrix would give determinant $1$ under the zero specialization, which contradicts the bad constant coefficient. Apply the finite-ring construction to $F_1$.
2. **The evaluation map.** Since $I$ is killed, $\ell^{\nu+1}=0$ in the target. For every substituted element $\xi$ with $\xi^J=0$, the terms of degree $\ge J$ in $(1+\xi)^{\ell^M}$ vanish. For $0<j<J$, the identity $j\binom{\ell^M}{j}=\ell^M\binom{\ell^M-1}{j-1}$ gives $v_\ell(\binom{\ell^M}{j})\ge M-v_\ell(j)\ge \nu+1$. Thus the group-ring generator may be sent to $1+\xi$. The old evaluation uses $\xi_q=a_qt$ and $h\le J$. All terms of $F_0$ of degree $<h$ are killed by the coefficient quotient, and all terms of degree $\ge h$ carry $t^h$. Therefore the specialized matrix $\Psi$ has determinant zero. Mapping the adjugate gives an entry $u$ satisfying $uc=t^b$ for some $c\in A$.
3. **The nonzero scalar.** The identity $\operatorname{adj}(\Psi)\Psi=0$ makes the corresponding adjugate row a left kernel row. The dual-class call tests its entry $u$ after multiplication by $\lambda t^b$ and $t$. If $\lambda t^btu=0$, multiplying by $c$ gives $\lambda t^{2b+1}=0$, a contradiction. In a truncation at an arbitrary height $h$ over the same $S$, this certificate survives exactly for $2b+1<h$ and nonzero image of $\lambda$. This explains the choice $h=2b+2$. The arithmetic selection of a suitable dual class, nonzero pairing and new prime uses the hypotheses of Step and the suppliers discussed in [§10.4.10](10-congruence-modules-to-sha.md#10410-from-an-adjugate-entry-to-a-frobenius-witness).
4. **The new matrix.** For $m=2r>0$, use $B=A[x,y]/(x^2,y^m)$. The actual construction uses dual numbers over $A[y]/(y^m)$. Multiplication by $xy^{m-1}$ detects the augmentation to $A$ because the monomials $1,y,\ldots,y^{m-1},x,\ldots,xy^{m-1}$ are a basis. The new right coordinate is $x$, the newly used left coordinate is $y$, and the other substitutions are multiples of $t$. Each has $J$-th power zero because $h,2,m\le J$. In each substituted monomial count the exponents of $t,x,y$. Its total degree equals their sum, and a surviving term requires these exponents to be at most $h-1,1,m-1$, respectively. Hence all terms of total degree $\ge h+m$ vanish, while $\lambda t^{h-1}xy^{m-1}$ shows the degree $h+m-1$ can survive. This is a total-degree cutoff for polynomial vanishing. The per-coordinate bound $J$ serves the separate group-ring map. Once the row and reciprocity calculation of [§10.4.11](10-congruence-modules-to-sha.md#10411-the-local-presentation-at-the-new-pair-of-places) gives a nonzero evaluated determinant, every lift of that determinant must have a coefficient outside $I$ in degree $<h+m$.

For the two examples above, use $\nu=1$. Over $\mathbb Z/9$, taking $r=1$ and $M=4$ gives $h+2r=8\le 9=J$. In the ramified model, taking $r=2$ and $M=6$ gives $h+2r=12\le 16=J$. At $M=5$ the latter ring fits the old cutoff $h\le J$ but fails the full new-matrix inequality $h+2r\le J$. These choices illustrate the numerical constraints of the interface.

If the old determinant already satisfies $\mathrm{NF}(P_{\rm places},h)$, Step instead passes it to Grow at cutoff $h$. Grow also transports the adjugate test through the extension using its own Fitting and coefficient comparison in §10.4.9. Start supplies the unit input, Step uses the finite ring in the bad branch, and the positive-order recurrence uses Step and Grow on the common place family. The finite calculation proves the scalar and degree tests conditional on their matrix inputs. The deeper Selmer hypotheses retain their status.

**Source note.** The former shorthand `unit_mul_pow_of_deg` in §10.4.7.6 does not resolve to a declaration in the pinned archive or in the Step import chain. The actual entry point is `GlobalTheory.T.exists_finiteLocalRing_poly_divides_var_pow`, which calls `GlobalTheory.NewPrime.LocalRing.exists_finite_local_ring` through its statement wrapper, with `exists_truncation` providing the power divisibility. The extension of coefficients and truncation belong to the same construction. The geometric quotient and remainder algorithm above are finite textbook additions. The recorded reading concerns source bodies and their local call sites. [Pinned declaration map](../sources/SOURCES.md#chapter-10-finite-artin-coefficient-division)
