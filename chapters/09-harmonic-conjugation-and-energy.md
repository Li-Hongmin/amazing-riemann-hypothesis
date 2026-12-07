# Harmonic conjugation and logarithmic energy

## Motivation

In the Hermitian metric of Chapter 9, the Gram matrix $g^\dagger g$ records the squared lengths and inner products of the columns of an invertible matrix $g$. Its eigenvalues are the squared singular values. If we change the metric to $\langle x,y\rangle_P=(Px)^\dagger Py$, the matrix for $g$ in an orthonormal frame for that metric is $PgP^{-1}$. One metric therefore changes the Gram matrices of the entire family at once. [Chapter 9, Gram matrices and metrics](09-heights-slopes-and-near-orthogonality.md#harmonic-conjugation-of-matrices)

The eigenvalues of the Hermitian logarithm of a Gram matrix are the logarithms of the squared singular values. Their sum records volume change, while their squares give an energy that also detects stretching in opposite directions. Can one choose a metric in which the **matrix** logarithms sum to zero? The answer below uses a full linear span to keep a minimizing conjugator bounded, then uses inverse pairing to identify what the first variation tests. The resulting harmonic model is the input used in the Chapter 12 tensor argument. [Finite spans and diagonal tensors](12-finite-spans-diagonal-tensors.md#notes-on-existence-hypotheses-and-the-archive)

The orthonormal eigenbasis, positive spectrum and unique Hermitian logarithm used here are proved in the [finite-dimensional spectral companion](09-hermitian-spectral-foundation.md).

## Worked examples

Write $E_{ij}$ for the standard matrix units, and let $\dagger$ denote conjugate transpose.

### A common metric that makes a full-span family unitary

Start with five matrices $I,Z,X,J,-J$, where
$$
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
J=ZX=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
The first three are their own inverses and $J^2=-I$, so $J$ and $-J$ are paired. All five are unitary. Set $P_0=\operatorname{diag}(2,1/2)$ and present the family in distorted coordinates as $g_s=P_0^{-1}h_sP_0$, with $h_s$ the five matrices just listed. The first two matrices stay $I,Z$ and the next two become
$$
X'=\begin{pmatrix}0&1/4\\4&0\end{pmatrix},
\qquad
J'=\begin{pmatrix}0&1/4\\-4&0\end{pmatrix}.
$$
Pairing persists by similarity. The half-sum and half-difference of $I,Z$ are $E_{11},E_{22}$. Also $2(X'+J')=E_{12}$ and $(X'-J')/8=E_{21}$. Thus the distorted family linearly spans $M_2(\mathbb C)$.

Each of $X',J',-J'$ has orthogonal columns of lengths $4$ and $1/4$, so each Gram is $\operatorname{diag}(16,1/16)$. Write $b=\log 16$. The other two Gram matrices are identities, so the log sum in these coordinates is $3bZ$ and the energy is $6b^2$. Conjugating the entire family by the same determinant-one $P_0$ recovers all five unitary matrices, whose Gram logs vanish. The metric on the initial coordinates has matrix $P_0^\dagger P_0=\operatorname{diag}(4,1/4)$ and the minimum energy is zero. In particular a pair of inverse matrices can initially contribute **equal**, nonzero Gram logs, as $J'$ and $-J'$ do.

### A harmonic family with nonzero Gram logarithms

Take
$$
U=I+E_{12},\qquad L=I+E_{21}=U^\dagger,\qquad D=\operatorname{diag}(2,1/2)
$$
and the six matrices $U,U^{-1},L,L^{-1},D,D^{-1}$. Pair each with its inverse. The sum $U+U^{-1}=2I$ supplies $I$ and the two half-differences supply $E_{12},E_{21}$. Since $D$ has distinct diagonal entries, $I,D$ supply both diagonal units.

In these coordinates the first two Gram matrices are
$$
G=U^\dagger U=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
K=(U^{-1})^\dagger U^{-1}=\begin{pmatrix}1&-1\\-1&2\end{pmatrix}.
$$
The Gram matrices of $L^{-1}$ and $L$ are $G^{-1}$ and $K^{-1}$, respectively, as is checked by the two-by-two inverse formula. The characteristic polynomial of each of $G,K$ is $x^2-3x+1$. Put $\lambda=(3+\sqrt5)/2$ and $b=\log\lambda$. On the two eigenvalues $\lambda,\lambda^{-1}$ the polynomial $p(x)=b(2x-3)/\sqrt5$ takes the two values $b,-b$. Hence
$$
\log G=\frac b{\sqrt5}\begin{pmatrix}-1&2\\2&1\end{pmatrix},
\qquad
\log K=\frac b{\sqrt5}\begin{pmatrix}-1&-2\\-2&1\end{pmatrix}.
$$
The logs of $G^{-1},K^{-1}$ are the negatives of these two matrices. The final two Gram matrices are $\operatorname{diag}(4,1/4)$ and its inverse, so their logs cancel as well. The family is harmonic at $P=I$. The energy there is $8b^2+4(\log4)^2$, since each of the first four logs has eigenvalues $b,-b$. No common conjugation can make this family unitary. Indeed $U$ has only the eigenvalue $1$ and $U-I$ is a nonzero square-zero matrix, so it is not diagonalizable.

## Definitions and theorem

For a positive definite Hermitian matrix $A$, choose a unitary eigenbasis and write $A=V\operatorname{diag}(x_i)V^\dagger$ with $x_i>0$. Its Hermitian logarithm is
$$
\log A=V\operatorname{diag}(\log x_i)V^\dagger.
$$
On a repeated eigenspace the logarithm acts as a scalar, so the choice of eigenbasis does not affect it. The archive's relation $\operatorname{IsLog}(H,A)$ writes this with real entries $d_i=\log x_i$ and $x_i=e^{d_i}$ in the same unitary basis. In particular $H$ is Hermitian and commutes with $A$. An invertible $g$ has a positive definite Gram because $v^\dagger g^\dagger gv=\|gv\|^2>0$ for $v\ne0$.

For a finite index set $S$, an **inverse pairing** is a permutation $\tau$ of $S$ with $g_{\tau(s)}g_s=I$. The identity already implies that every $g_s$ is invertible, by taking determinants. A family $(h_s)_{s\in S}$ of invertible matrices is **harmonic** when $\sum_s\log(h_s^\dagger h_s)=0$. Indexed repetitions count in this sum. Define
$$
h_s(P)=Pg_sP^{-1},\qquad
H_s(P)=\log(h_s(P)^\dagger h_s(P)),\qquad
\mathcal E(P)=\sum_{s\in S}\operatorname{Re}\operatorname{tr}(H_s(P)^2).
$$
The Frobenius norm satisfies $\|B\|_F^2=\sum_{i,j}|B_{ij}|^2=\operatorname{tr}(B^\dagger B)$. Thus each summand of $\mathcal E$ is $\|H_s(P)\|_F^2$.

**Theorem (harmonic conjugation for a full linear span).** Suppose the finite family $(g_s)$ of complex $n$-by-$n$ matrices has an inverse pairing and $\operatorname{span}_{\mathbb C}\{g_s:s\in S\}=M_n(\mathbb C)$. There is a single $P\in\mathrm{SL}_n(\mathbb C)$ such that
$$
\sum_s\log\big((Pg_sP^{-1})^\dagger(Pg_sP^{-1})\big)=0.
$$

The linear span uses sums of scalar multiples of the given matrices. The unital algebra they generate also allows products. For example, $I,X,Z$ from the first calculation span a three-dimensional space of symmetric matrices. The generated algebra contains the fourth basis vector $J=ZX$. The proof below bounds conjugates of matrix units by taking linear combinations of **the actual family**. If one separately exhibits every unit as a fixed linear combination of words in a finite generating family, bounded conjugates also bound each of those words by matrix multiplication. That is an additional estimate. The archive's stated input and its two tensor calls use the linear span.

## Attaining the energy minimum

### Determinant-one coordinates and the closed log relation

Suppose $n\ge1$. If $P$ is invertible, choose $c\in\mathbb C$ with $c^n=\det P$. For instance take an $n$th root of its modulus and divide an argument by $n$. Then $c\ne0$, $Q=c^{-1}P$ has determinant one, and $Q^{-1}=cP^{-1}$ gives $Qg_sQ^{-1}=Pg_sP^{-1}$. Also $Q^{-1}=\operatorname{adj}Q$ when $\det Q=1$, and the adjugate is polynomial in the entries. Hence $P\mapsto Pg_s\operatorname{adj}P$ is continuous on the full matrix space and agrees with conjugation on the determinant-one locus.

To prove the log relation closed, take a convergent sequence $(H_k,A_k)\to(H,A)$ with $\operatorname{IsLog}(H_k,A_k)$. Choose unitary witnesses $V_k$ and real lists $d_{k,i}$. Each entry of $V_k$ has modulus at most one, and the equations of unitarity are closed, so some subsequence converges to a unitary $V$. Since
$$
d_{k,i}=\operatorname{Re}(V_k^\dagger H_k V_k)_{ii},
$$
the same subsequence has $d_{k,i}\to d_i=\operatorname{Re}(V^\dagger H V)_{ii}$ for all $i$. Taking limits of both spectral formulas gives $H=V\operatorname{diag}(d_i)V^\dagger$ and $A=V\operatorname{diag}(e^{d_i})V^\dagger$. The eigenvalues remain strictly positive because they are exponentials of those finite limits. This proves closedness in the product of the two matrix spaces. The archive expresses the same argument by projecting a closed set along compact unitary coordinates.

### Bounds from the energy and from the span

Suppose $\mathcal E(P)\le E_0$ with $E_0\ge0$. Each summand is nonnegative, so for each $s$ the eigenvalues $d_i$ of $H_s(P)$ satisfy $\sum_i d_i^2\le E_0$. In particular $|(H_s(P))_{ij}|\le\sqrt{E_0}$ by the Frobenius norm. The conjugated matrices are bounded as well, because
$$
\|h_s(P)\|_F^2=\operatorname{tr}(h_s(P)^\dagger h_s(P))
=\sum_i e^{d_i}\le n e^{\sqrt{E_0}}.
$$
In particular every entry of every $h_s(P)$ has modulus at most $C=\sqrt{n e^{\sqrt{E_0}}}$.

Now express each matrix unit $E_{kl}$ as $\sum_s a_{kl,s}g_s$ using the full span. Fix a determinant-one $P$ and put $B=C\max_{k,l}\sum_s |a_{kl,s}|$. Then
$$
P_{ik}(P^{-1})_{lj}=(PE_{kl}P^{-1})_{ij}
=\sum_s a_{kl,s}(h_s(P))_{ij},\qquad
|P_{ik}(P^{-1})_{lj}|\le B.
$$
For fixed $i,k$ these are exactly the entries, as $l,j$ vary, of $P_{ik}P^{-1}$. In the determinant expansion there are $n!$ products of $n$ entries, each of modulus at most $B^n$. Since $\det(P^{-1})=1$,
$$
|P_{ik}|^n=|\det(P_{ik}P^{-1})|\le n!B^n.
$$
Taking the $n$th root bounds each entry of $P$ in the same coordinates. The determinant-one condition removes the otherwise unbounded scalar multiples that all produce the same conjugates.

### The compact sublevel

Set $E_0=\mathcal E(I)$ and consider pairs $(P,(H_s)_{s\in S})$ in the finite-dimensional space $M_n(\mathbb C)\times M_n(\mathbb C)^S$. Impose $\det P=1$, the log relations
$$
\operatorname{IsLog}\big(H_s,(Pg_s\operatorname{adj}P)^\dagger(Pg_s\operatorname{adj}P)\big)
\quad(s\in S),
$$
and $\sum_s\operatorname{Re}\operatorname{tr}(H_s^2)\le E_0$. The identity with its Gram logarithms belongs to this set. The determinant and trace conditions are closed by continuity, and the log conditions are closed preimages under continuous maps by the preceding lemma. The entry estimates bound both coordinates, so the set is compact by finite-dimensional Heine–Borel. The trace-square sum is continuous on the entire product and attains a minimum on this nonempty compact set. On the determinant-one locus it equals $\mathcal E(P)$ by uniqueness of the logs. Every determinant-one point outside the sublevel has energy greater than $E_0$, and scalar normalization transfers the comparison to every invertible conjugator. We have proved the minimum claim with invertibility and full span alone.

## The first variation of the trace of a squared log

Let $A>0$ be Hermitian. For a Hermitian perturbation $Y$ with sufficiently small entries and $B=A+Y>0$, put $F(A)=\operatorname{tr}((\log A)^2)$. We will prove an upper estimate
$$
F(B)\le F(A)+2\operatorname{Re}\operatorname{tr}((\log A)A^{-1}Y)+C_A\|Y\|_F^2.
$$
The upper estimate suffices because at a minimum we can vary in both real directions.

**Scalar estimate.** Fix $a>0$, take $x,y\ge a$, and write $d=\log y-\log x$ and $q=(y-x)/x$. The inequality $\log u\le u-1$ follows by minimizing $u-1-\log u$ on $u>0$ using its derivative. Applied to $y/x$ and $x/y$, it gives $(y-x)/y\le d\le q$. Consequently
$$
0\le q-d\le\frac{(y-x)^2}{xy}\le\frac{(y-x)^2}{a^2},
\qquad
d^2\le\frac{(y-x)^2}{a^2}.
$$
For the last inequality, both endpoints bounding $d$ have modulus at most $|y-x|/a$. Expand the remainder of the squared logarithm as
$$
(\log y)^2-(\log x)^2-2(\log x)q
=d^2+2(-\log x)(q-d).
$$
Since $-\log x\le |\log a|$, the remainder is at most $C(a)(y-x)^2$, where $C(a)=(2+2|\log a|)/a^2$ also works for the stronger bound on $d^2$ above.

**Two spectral bases.** Choose orthonormal eigenvectors $u_i$ for $A$, of eigenvalues $x_i\ge m>0$, and $v_j$ for $B$, of eigenvalues $y_j>0$. Write $w_{ij}=|u_i^\dagger v_j|^2$. Each row and each column sums to one by expansion in an orthonormal basis. If $|Y_{kl}|\le \delta=m/(2(n^2+1))$ in the original coordinates then $|v_j^\dagger Yv_j|\le n^2\delta$, since every coordinate of a unit vector has modulus at most one. Thus
$$
y_j=\sum_i x_i w_{ij}+v_j^\dagger Yv_j\ge m/2.
$$
Apply the scalar estimate with $a=m/2$ to each pair $x_i,y_j$ and multiply by $w_{ij}$. The two sums of squared logarithms are $F(B)$ and $F(A)$, by the column and row sums, respectively. In the $u_i$ basis,
$$
u_i^\dagger Yu_i=u_i^\dagger Bu_i-x_i=\sum_j w_{ij}(y_j-x_i).
$$
Because $(\log A)A^{-1}$ has diagonal entries $(\log x_i)/x_i$ in this basis, summing the linear terms gives $2\operatorname{Re}\operatorname{tr}((\log A)A^{-1}Y)$. For the square-error terms, expand their sum:
$$
\begin{aligned}
\sum_{i,j}w_{ij}(y_j-x_i)^2
 &=\operatorname{tr}(B^2)+\operatorname{tr}(A^2)-2\operatorname{tr}(AB)\\
 &=\operatorname{tr}(Y^2)=\|Y\|_F^2.
\end{aligned}
$$
Here $\operatorname{tr}(AB)=\sum_i x_i u_i^\dagger Bu_i=\sum_{i,j}x_i y_j w_{ij}$, and cyclicity gives $\operatorname{tr}(BA)=\operatorname{tr}(AB)$. Summing proves the estimate with $C_A=C(m/2)$. The argument allows repeated eigenvalues and compares different spectral bases directly.

## Square-zero variations and the harmonic equation

Fix a minimizing $P$ and abbreviate $h_s=h_s(P)$, $A_s=h_s^\dagger h_s$, $H_s=\log A_s$, and $M=\sum_s H_s$.

**Transport through the inverse.** For positive definite matrices related by a similarity, their logarithms are related by that same similarity. To see this, take a polynomial $p$ with $p(x)=\log x$ on the union of the two finite spectra. For each distinct point $x$ of that union the product $\prod_{y\ne x}(z-y)/(x-y)$ has value one at $x$ and zero at the other points, so the sum of these products weighted by $\log x$ constructs $p$. Diagonalizing either positive matrix shows that its log equals its evaluation at $p$. Evaluation of a polynomial respects similarity by cancellation in each power. Also $\log(A^{-1})=-\log A$ by the eigenbasis formula. Now $h_{\tau(s)}=h_s^{-1}$, so
$$
A_{\tau(s)}^{-1}=h_sh_s^\dagger=h_s A_s h_s^{-1},
\qquad
-H_{\tau(s)}=h_s H_s h_s^{-1}.
$$
Taking traces and summing over the permutation gives $\operatorname{tr} M=-\operatorname{tr} M$, hence $\operatorname{tr} M=0$.

**Vary the conjugator.** Take any complex matrix $N$ with $N^2=0$ and set $R(t)=I+tN$ for real $t$. Its inverse is $I-tN$ for both signs of $t$. The conjugator $R(t)P$ is allowed in the global energy comparison. Fix $s$, suppress the subscript, and set $T=N+N^\dagger$, $C_1=h^\dagger T h$ and $C_2=h^\dagger N^\dagger N h$. Since $R(t)^\dagger R(t)=I+tT+t^2N^\dagger N$, the new Gram is
$$
A(t)=(I-tN^\dagger)(A+tC_1+t^2 C_2)(I-tN).
$$
Distributing these three factors gives $A(t)-A=\sum_{k=1}^4t^kY_k$ with
$$
\begin{aligned}
Y_1&=C_1-N^\dagger A-AN,\\
Y_2&=C_2-N^\dagger C_1-C_1N+N^\dagger A N,\\
Y_3&=-N^\dagger C_2-C_2N+N^\dagger C_1 N,\\
Y_4&=N^\dagger C_2N.
\end{aligned}
$$
This Gram is positive definite for every real $t$ because it comes from conjugating the invertible $h$. For $|t|\le1$, the Frobenius norm of the perturbation is at most $|t|\sum_k\|Y_k\|_F$. Choose $|t|$ small enough for the entry bound in the variation estimate. Writing $\ell_s=\operatorname{Re}\operatorname{tr}(H_s A_s^{-1}Y_1)$ for this $s$, that estimate gives
$$
F(A_s(t))\le F(A_s)+2t\ell_s+K_st^2.
$$
For example one may take $K_s=2\sum_{k=2}^4|\operatorname{tr}(H_s A_s^{-1}Y_k)|+C_{A_s}(\sum_k\|Y_k\|_F)^2$, by bounding the higher powers in the linear trace and the square-error term. For a common small interval take the minimum of the finitely many radii and $1$. Minimality now gives $0\le 2t\sum_s\ell_s+t^2\sum_s K_s$. Divide by $t>0$ and take the right limit to get $\sum_s\ell_s\ge0$. Divide by $|t|$ when $t<0$ and take the left limit to get $\sum_s\ell_s\le0$. Therefore the linear coefficient vanishes.

**Identify the coefficient.** Again abbreviate the data at one $s$. Use $A^{-1}h^\dagger=h^{-1}$, cyclicity, and the inverse-pair logarithm:
$$
\operatorname{tr}(HA^{-1}C_1)
=\operatorname{tr}(hHh^{-1}T)=-\operatorname{tr}(H_{\tau(s)}T).
$$
The second contribution satisfies
$\operatorname{tr}(HA^{-1}N^\dagger A)=\operatorname{tr}(AHA^{-1}N^\dagger)=\operatorname{tr}(HN^\dagger)$ since $A$ commutes with $H$. The third is $\operatorname{tr}(HA^{-1}AN)=\operatorname{tr}(HN)$. Inserting the signs in $Y_1$ and summing over $s$ yields
$$
\sum_s\ell_s=-2\operatorname{Re}\operatorname{tr}(M(N+N^\dagger)).
$$
This trace pairing is therefore zero for every square-zero $N$.

**Recover the matrix.** The sum $M$ is Hermitian. For $i\ne j$, the tests $N=E_{ij}$ and $N=iE_{ij}$ give respectively $2\operatorname{Re} M_{ij}=0$ and $2\operatorname{Im} M_{ij}=0$ by $\operatorname{tr}(M E_{ij})=M_{ji}$. To compare diagonal entries use $N=(e_i+e_j)(e_i-e_j)^\dagger$. Its square is zero because $(e_i-e_j)^\dagger(e_i+e_j)=0$, and $N+N^\dagger=2(E_{ii}-E_{jj})$. The pairing gives $M_{ii}=M_{jj}$, the diagonal entries being real. Thus $M$ is a scalar matrix. Since $\operatorname{tr}M=0$, that scalar vanishes for $n\ge1$. This proves the theorem.

## Notes and boundaries

**Small dimensions and permutations.** In dimension zero the unique endomorphism is both the identity and the zero matrix. Its determinant is the empty product $1$ and its Hermitian log is the unique empty matrix, so the theorem includes even an empty index set. In dimension one every scalar conjugation is trivial. For a nonzero scalar $g_s$ the log is $\log |g_s|^2$ and the inverse pairing sends it to its negative. Thus $P=1$ works directly. For any $n$, $g_{\tau^2(s)}=g_s$ even if $\tau^2(s)\ne s$. An even cycle can repeat an inverse pair, for example the scalar cycle $2,1/2,2,1/2$. An odd cycle has constant matrix value $g=g^{-1}$. Such a matrix can be nonunitary in the original coordinates, and its Gram log has trace zero by inverse transport. All the sums in the proof use only reindexing by the permutation.

**Dropping full span.** Take $g_+=I+E_{12}$ and $g_-=I-E_{12}$ in dimension two. They remain inverse-paired, with span $\operatorname{span}\{I,E_{12}\}$. For $P_r=\operatorname{diag}(r,r^{-1})$, $r>0$, the conjugates are $I\pm r^2E_{12}$. Their Gram matrices have determinant $1$ and trace $2+r^4$. The roots of $x^2-(2+r^4)x+1$ both tend to $1$ as $r\downarrow0$, and their squared logarithms tend to zero. The energy has infimum zero. If it attained zero, both conjugates would be unitary, which is impossible for a nonidentity matrix with a single eigenvalue and a nonzero square-zero part. The sequence has an entry $r^{-1}$ that diverges.

The same family has no harmonic conjugate, even at positive energy. For any conjugate $h$ of $g_+$ the other matrix is $h^{-1}$, and its Gram is $(hh^\dagger)^{-1}$. A zero log sum would give $\log(h^\dagger h)=\log(hh^\dagger)$. A positive definite matrix is recovered from its log by exponentiating the eigenvalues, so this would imply $h^\dagger h=hh^\dagger$. Such a normal matrix is unitarily diagonalizable. Here its only eigenvalue is $1$ and $h\ne I$, a contradiction.

**Dropping inverse pairing.** The four matrices $2I,2X,2Z,2J$ have full linear span and are invertible. At $I$ all their Gram logs equal $(\log 4)I$. After any simultaneous conjugation, each Gram log still has trace $\log|\det g_s|^2=\log16$, by multiplying the positive Gram eigenvalues. The total trace is nonzero, so no conjugation makes it harmonic. The compact minimum argument still applies.

**The tensor consumer.** In `ss_kronecker_of_span_top`, a common inverse-closed finite sample spans both factor images and the actual diagonal tensor image in their respective spaces. The archive uses the present theorem twice, on the same index set and permutation with two separate conjugators. Only the factor spans have to be full matrix algebras. The existing Chapter 12 proof starts from these harmonic models, and the existing logarithmic compression proof supplies the equality step for stable subspaces. [Chapter 12 tensor argument](12-finite-spans-diagonal-tensors.md) · [Logarithms and compression](09-logarithms-and-compression.md)

**Source and status.** The hand proof follows A2's `GlobalTheory.ClassFin.exists_conj_harm_of_span` (`ExistsConjHarmOfSpan.lean:294–421`), `exists_energy_min` (`ExistsEnergyMin.lean:63–116`), and `LogSqVar.first_variation` (`HermitianLogTraceSqFirstVariationBound.lean:163–293`). The spectral polynomial description also appears in classical matrix-function theory. The present minimum and square-zero argument follows the pinned archive. The English proof and examples are [Expository], with the specified archive bodies [Lean, read]. The prior A2 export gives inherited [Checked] reachability from `riemannHypothesis` for the existence theorem, the minimum and the trace estimate. Independent review and local Lean kernel replay for this companion remain [Open]. [Declaration register and classical reference](../sources/SOURCES.md#ch09-harmonic-conjugation-sources)

[Back to Chapter 9](09-heights-slopes-and-near-orthogonality.md#harmonic-conjugation-of-matrices)
