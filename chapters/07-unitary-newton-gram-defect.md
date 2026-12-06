<a id="unitary-newton-gram-defect"></a>

# 7.4.3.37.1. Quadratic cancellation of the Gram defect

**Motivation.** The modulo-uniformizer start of weighted integral Witt lifting has an integral matrix whose Gram matrix agrees with the target form modulo the uniformizer. We want to improve that agreement without changing its action on any column modulo the uniformizer. If the defect is $sE$, one can change the Gram matrix to first order by adding $sJX$ and $sX^\dagger J$. The archived Newton step assigns half of the negative defect to each term. The remaining error then carries two powers of $s$. [Weighted integral Witt lifting](07-chains-of-theta-lifts.md#weighted-integral-witt)

**First example [Expository].** On a Hermitian line with $J=1$, an integral scalar $F$ with norm $1+sE$ is changed to $F(1-sE/2)$. The quotient $E$ is fixed by conjugation. The square of the correction factor in the new norm contributes $-sE$ at first order. The line calculation below evaluates the full remaining error.

The surrounding family step uses a Cayley supplier with its own integral and modulo-uniformizer premises. The general form-preserving matrix calculation is in the [Chapter 12 Cayley companion](12-cayley-transform-and-unitary-charts.md#boundaries-and-the-archived-use).

## Definitions and hypotheses

Let $L$ be a field with a multiplicative valuation $v$ in the multiplicative copy of $\mathbb Z$ with zero adjoined. Write $\mathcal O=\{x\in L:v(x)\le 1\}$ for the archive's `intL`. The original `IsUnramInv` on $\varpi\in L$, $\sigma:L\to L$ a ring endomorphism, and $q\in\mathbb N$ asserts all seven conditions.

1. $\sigma(\sigma(x))=x$ for all $x\in L$.
2. $v(\sigma(x))=v(x)$ for all $x\in L$.
3. $\sigma(\varpi)=\varpi$.
4. $v(\varpi)$ is the nonzero multiplicative value corresponding to $-1\in\mathbb Z$.
5. There is $t\in\mathcal O$ with $v(\sigma(t)-t)=1$.
6. $q\ge2$.
7. The residue field of $\mathcal O$ has cardinality $q^2$.

Thus $\varpi$ is a nonzero integral uniformizer. The separate hypothesis `Odd q` makes $2$ an integral unit. Indeed, the residue field is finite of odd size. If $v(2)<1$, then $2=0$ in this field, whereas the odd cardinality $q^2$ vanishes there as an integer multiple of $1$. In characteristic two an odd multiple of $1$ equals $1$, a contradiction. Since $2$ is integral, $v(2)=1$. This is the argument of `Inh.v_two`.

Fix $n\ge0$ and $J\in\mathrm{GL}_n(L)$ with $J^\dagger=J$. Here $A^\dagger=(\sigma(A_{ji}))_{ij}$ is the archive's `cT σ A`, so $(AB)^\dagger=B^\dagger A^\dagger$, $(aA)^\dagger=\sigma(a)A^\dagger$, and $(A^\dagger)^\dagger=A$. The original entry condition is $\sigma(J_{ij})=J_{ji}$. Its `GLint` hypothesis puts **this** $J$ in the image of $\mathrm{GL}_n(\mathcal O)$, giving integral entries for both $J$ and its actual inverse $J^{-1}$. Taking the adjoint of $JJ^{-1}=I$ gives $(J^{-1})^\dagger J=I$, and multiplying by $J^{-1}$ gives $(J^{-1})^\dagger=J^{-1}$.

Put $\mathcal A=\operatorname{Mat}_n(\mathcal O)$. The archive's `DvdPow` for a scalar $d$ means $d=\varpi^m b$ with $b\in\mathcal O$ at depth $m$. For a matrix $D$, the condition is entrywise, equivalently $D\in\varpi^m\mathcal A$. The quotient is integral and unique because $\varpi\ne0$. Products of integral matrices remain integral by the finite entry sums. The adjoint preserves integrality by valuation invariance. [Fixed definitions and dependencies](../sources/SOURCES.md#ch07-unitary-newton-gram-defect-sources)

## The Newton step

**Lemma [Lean, read].** Keep these hypotheses, let $k\ge0$, and take $F\in\mathcal A$ with $F^\dagger JF-J\in\varpi^{k+1}\mathcal A$. There is a single $F'\in\mathcal A$ with
$$
F'-F\in\varpi^{k+1}\mathcal A,\qquad F'^\dagger JF'-J\in\varpi^{k+2}\mathcal A .
$$
The construction gives the stronger defect bound $\varpi^{2k+2}\mathcal A$. The input and output of the archived step are matrices. The lemma requires no completeness of $L$.

**Proof.** Let $s=\varpi^{k+1}$ and $G=F^\dagger JF$. Assemble the entrywise integral quotients into $E\in\mathcal A$, so that $G=J+sE$. Both $G$ and $J$ are Hermitian. Since $\sigma(s)=s$, taking the adjoint gives $J+sE^\dagger=J+sE$. Cancelling $s\ne0$ gives $E^\dagger=E$.

Set $c=2^{-1}$. It is fixed by the ring map $\sigma$, is integral by $v(2)=1$, and satisfies $c+c=1$. Define
$$
X=-cJ^{-1}E,\qquad F'=F+sFX=F(I+sX).
$$
Here $X\in\mathcal A$ by integrality of $c,J^{-1},E$. Also $X^\dagger=-cEJ^{-1}$, so the order of the two factors reverses. This gives the two exact equations
$$
JX=-cE,\qquad X^\dagger J=-cE .
$$
The same $F'$ is integral and $FX$ is the integral quotient of $F'-F$ by $s$.

The archived algebraic lemma `newton_identity` takes $s,c$ with $c+c=1$, matrices $G_c,F,J,X,X_c,E$, and the three relations $G_cJF=J+sE$, $JX=-cE$, $X_cJ=-cE$. Expanding $(G_c+sX_cG_c)J(F+sFX)$ gives four terms
$$
G_cJF+s(G_cJF)X+sX_c(G_cJF)+s^2 X_c(G_cJF)X .
$$
The proof substitutes $J+sE$ in the first three terms. After subtracting $J$, the terms with a single $s$ are $s(E+JX+X_cJ)=s(1-c-c)E=0$. The exact remainder is $s^2(EX+X_cE+X_c(G_cJF)X)$. This calculation uses distributivity, associativity and scalar arithmetic, with the matrix products in their displayed order.

For the actual correction, $(F')^\dagger=F^\dagger+sX^\dagger F^\dagger$ because $s$ is fixed. Substitute $G_c=F^\dagger$ and $X_c=X^\dagger$ into the identity. It gives
$$
F'^\dagger JF'-J=s^2R,\qquad
R=EX+X^\dagger E+X^\dagger GX .
$$
The term $EX$ comes from the old defect in the right linear term $sGX$. The term $X^\dagger E$ comes from the old defect in the left linear term $sX^\dagger G$. The two corrections contribute $X^\dagger GX$, with the full old Gram matrix $G=F^\dagger JF$ in the middle. If expanded further, that term is $X^\dagger JX+sX^\dagger EX$. Every matrix in each product is integral, including $F^\dagger,X^\dagger$ by valuation invariance and $G$ by integrality of $F$ and $J$. Thus $R$ is integral. At the requested depth, the integral quotient is $\varpi^kR$ because $s^2=\varpi^{k+2}\varpi^k$.

At $k=0$ the step changes $F$ by a multiple of $\varpi$ and yields a defect divisible by $\varpi^2$. The quotient at the new depth is exactly $R$. For $k>0$ the proof supplies $k$ further powers beyond the requested depth. At $n=0$, all entry conditions are vacuous and both matrices are the unique empty matrix. The matrix formulas, including the two inverse identities, hold in this size as well. The wrapper `GlobalTheory.T.unitaryGroup_newton_lift_step` forwards this witness with the three stated properties. [Production and wrapper](../sources/SOURCES.md#ch07-unitary-newton-gram-defect-sources)

## Two first corrections by hand [Expository]

For both computations take $L=\mathbb Q_5(\eta)$ with $\eta^2=2$, $\sigma(\eta)=-\eta$, and $\varpi=5$. The nonsquare $2$ in $\mathbb F_5$ gives residue field $\mathbb F_{25}$. The order of $a+b\eta$ is the smaller of the two coefficient orders, with zero of infinite order. To see multiplicativity, normalize each factor by its smaller power of $5$. The reductions of the normalized factors are nonzero in $\mathbb F_{25}$ and so is their product. Hence $\mathcal O=\mathbb Z_5[\eta]$, conjugation preserves the valuation, and $\sigma(\eta)-\eta=-2\eta$ is a unit. Thus $q=5$ and all the field hypotheses hold.

**Rank one.** At $k=0$ use $J=1$ and $F=6+5\eta$. The old Gram matrix is the scalar $(6-5\eta)(6+5\eta)=-14$, so the defect is $-15$, with $E=-3$ and $X=3/2$. Then
$$
F'=\tfrac{17}{2}(6+5\eta),\qquad (F'-F)/5=\tfrac32(6+5\eta).
$$
The quotient is a unit because its residue is $3/2$. The new norm is $(-14)(17/2)^2=-2023/2$, so the new defect is $-2025/2=25(-81/2)$. The three terms of $R$ are $-9/2,-9/2,-63/2$, giving $R=-81/2$. The displacement has order one, and the new defect has order exactly two.

**Rank two.** Use the hyperbolic Hermitian form $J=\begin{pmatrix}0&1\\1&0\end{pmatrix}=J^{-1}$ and $F=\begin{pmatrix}1&5\\0&1+5\eta\end{pmatrix}$. At $k=0$ the respective Gram matrix, defect quotient, and correction are
$$
G=\begin{pmatrix}0&1+5\eta\\1-5\eta&10\end{pmatrix},\qquad
E=\begin{pmatrix}0&\eta\\-\eta&2\end{pmatrix},\qquad
X=\begin{pmatrix}\eta/2&-1\\0&-\eta/2\end{pmatrix}.
$$
Right multiplication gives
$$
(F'-F)/5=FX=
\begin{pmatrix}
\eta/2&-1-5\eta/2\\
0&-(1+5\eta)\eta/2
\end{pmatrix},
\qquad
F'=\begin{pmatrix}1+5\eta/2&-25\eta/2\\0&-24+5\eta/2\end{pmatrix}.
$$
For an upper triangular matrix with entries $a,b,0,d$, its Gram matrix with $J$ has mixed entry $\sigma(a)d$ and lower diagonal entry $\sigma(b)d+\sigma(d)b$. Here these are $(-73+125\eta)/2$ and $125$. Thus
$$
(F'^\dagger JF'-J)/25=
\begin{pmatrix}0&(-3+5\eta)/2\\(-3-5\eta)/2&5\end{pmatrix}.
$$
The top left entry of $FX$ is a unit. The mixed entry of the new quotient is a unit, so the displacement and new defect again have orders one and two. The mixed entries also exhibit why the adjoint must conjugate as well as transpose.

## Remarks on the hypotheses and the original call

**When $2$ is outside the unit group [Expository].** In characteristic two the scalar equation $c+c=1$ is impossible. If $2\ne0$ and lies in the maximal ideal, the same formula for $X$ exists over $L$. For unimodular $J$ it is integral exactly when $E\in2\mathcal A$, by multiplying the formula by $J$ in one direction and by $J^{-1}$ in the other. If $X$ is integral, the displayed identity still applies. To see actual failure of the formula, take the unramified $2$-adic quadratic field with $\theta^2+\theta+1=0$ and $\sigma(\theta)=\theta^2$. Reduction of this polynomial modulo $2$ is irreducible, and the difference $\theta^2-\theta$ reduces to $1$. The uniformizer is $2$, and the residue field has four elements. With $J=1$, $F=1+2\theta$, and $k=0$, the norm is $1+2(\theta+\theta^2)+4\theta^3=3$. Thus $E=1$, $X=-1/2$, and the proposed $F'$ is $0$. The displacement is a unit and the new defect is $-1$. In this example $1$ itself is an exact isometry congruent to $F$ modulo $2$. The failure concerns the archived half-defect construction.

**When $J^{-1}$ is outside the integral matrix ring [Expository].** Keep the field with $q=5$ above and set $J=\operatorname{diag}(1,5)$, $F=\operatorname{diag}(1,2)$. The form is Hermitian and integral, and invertible over $L$. At $k=0$, the defect is $\operatorname{diag}(0,15)$, giving $E=\operatorname{diag}(0,3)$ and $X=\operatorname{diag}(0,-3/10)$. The formula gives $F'=\operatorname{diag}(1,-1)$, whose second diagonal entry changes by $-3$, a unit. In fact the congruence conclusion and the improved defect are incompatible for this input. Any integral matrix congruent to $F$ modulo $5$ has second column $(5a,2+5b)^t$ with $a,b\in\mathcal O$. Its second diagonal Gram entry is
$$
25\,\sigma(a)a+5\,\sigma(2+5b)(2+5b)\equiv20\pmod{25\mathcal O}.
$$
The intended entry is $5$, and $20-5=15$ has order one. This isolates the loss of inverse integrality even with $F$ itself integrally invertible.

**Return to the same modulo-uniformizer call [Lean, read].** In `IntWittBase.witt_mod_base` the residual pairing call provides $g_0$, its depth-one Gram defect, and all initial column congruences. Line 32 specializes the wrapper to the same $L,\varpi,\sigma,q,n',J_T$ with the same integral and Hermitian form data. Lines 39–47 use the predicate $P(k,g)$ consisting of integrality of $g$ and depth $k+1$ for $g^\dagger Jg-J$, where $J$ is the matrix of that $J_T$. On $P(k,g)$ the original call is `hstep k g hP.1 hP.2`. Its one output $g'$ supplies $P(k+1,g')$ from the first and third conclusions and the depth-$k+1$ increment from the second. In the false branch the conditional implication is vacuous and the proof uses $g$ as placeholder.

The choice function (called `F` in that consumer) gives the sequence $f$ via $f_0=g_0$ and $f_{k+1}=F(k,f_k)$. Its induction stays in the true branch. The explicit correction in the producer is a witness for each existential call, with the equality and divisibility shown above. The consumer recurses on its chosen witness and uses the stated properties. In particular every increment is zero modulo $\varpi$, so all integral columns still see the same first residues simultaneously. Lines 57–63 pass the actual scalar sequences $k\mapsto(f_k)_{ij}$ and their increments to the named completeness input. The remainder of the base proof, including its exact isometry and column conclusions, is supplied in the parent section. [Original modulo-uniformizer construction](07-chains-of-theta-lifts.md#weighted-integral-witt)

**Reading scope.** This is an author-level local R3 [Lean, read] of `newton_identity`, `newton_step`, the forwarding wrapper and the local dependencies identified in the source map. The residue pairing, completeness, integral dual rows, skew-Hermitian lift and Cayley transform remain named inputs at the scope of the parent section. That section supplies the base assembly, family Hensel step and weighted induction. The weighted section's same-source preliminary review retains its scope. Review of this Newton production, different-source final review, pinned Lean kernel replay and compiled Main reachability remain [Open].

Shuichiro Takeda's historical Conjecture 6.6 supplies lattice-model context for the parent section. The Newton production above is attributed to Levent Alpöge with Claude in A2. [Takeda, arXiv:1206.3589v2, §6, printed p. 21](https://arxiv.org/pdf/1206.3589v2#page=21) · [A2 declarations and credit](../sources/SOURCES.md#ch07-unitary-newton-gram-defect-sources)
