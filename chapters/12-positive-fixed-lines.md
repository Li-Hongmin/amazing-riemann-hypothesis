# Positive fixed lines of Hermitian similitudes

*Chapter 12 companion to §12.4.4. Living draft.*

## Motivation

A projective fixed point remembers a line. An eigenvalue attached to that point can serve as a weight in a fixed-point sum. To assign one weight to an entire conjugacy class in Chapter 12, we need to know that two positive fixed vectors of the same representative determine the same line. There are two ways uniqueness could fail. A repeated eigenvalue can have several independent eigenvectors, and distinct eigenvalues can each have an eigenvector. The first possibility is controlled by the characteristic polynomial. The second is controlled by the signature of the form. [The marked fixed-point count in Chapter 12](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums)

## Two hand calculations [Expository]

Write $x^{\dagger}$ for the conjugate transpose of a column vector and $[x]$ for the line it spans. In both examples, an invertible change of coordinates makes the signs of the fixed lines easy to compute.

**Example 1 (signature $(1,1)$).** Take
$$
 A=\operatorname{diag}(1,-1),\qquad Z=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 H=Z^{\dagger}AZ=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
$$
Indeed, the quadratic form for $H$ is $|x_1+x_2|^2-|x_2|^2$. Put $D=\operatorname{diag}(2,2i)$. Then
$$
 g_0=Z^{-1}DZ=\begin{pmatrix}2&2-2i\\0&2i\end{pmatrix},\qquad
 D^{\dagger}AD=\operatorname{diag}(4,-4)=4A.
$$
Multiplying by $Z^{\dagger}$ and $Z$ gives $g_0^{\dagger}Hg_0=4H$. The two diagonal entries of $g_0$ give the distinct roots $2,2i$ of its characteristic polynomial. Solving the two triangular eigenvector equations gives $x=(1,0)^{\mathsf T}$ at $2$ and $y=(-1,1)^{\mathsf T}$ at $2i$. Their $H$-values are $1,-1$, respectively. The sole positive fixed line is $[x]$. Under $Z$ the two eigenvectors become the standard basis vectors. This is the direction of transport used below.

**Example 2 (signature $(1,2)$).** Take
$$
 A=\operatorname{diag}(1,-1,-1),\qquad
 T=\begin{pmatrix}5/4&3/4&0\\3/4&5/4&0\\0&0&1\end{pmatrix},\qquad
 D=\begin{pmatrix}3&0&0\\0&0&-3\\0&3&0\end{pmatrix}.
$$
The first two columns of $T$ have $A$-values $25/16-9/16=1$ and $9/16-25/16=-1$ and pair to $15/16-15/16=0$. The third column is orthogonal to those two and has value $-1$. Thus $T^{\dagger}AT=A$. The lower block of $D$ is three times a quarter-turn, so $D^{\dagger}AD=9A$. It follows that $g=TDT^{-1}$ has multiplier $9$. Explicitly,
$$
 g=\begin{pmatrix}
 75/16&-45/16&-9/4\\
 45/16&-27/16&-15/4\\
 -9/4&15/4&0
 \end{pmatrix}.
$$
The characteristic polynomial is $(X-3)(X^2+9)$, from the one-dimensional block and the quarter-turn block of $D$. The eigenvectors of $D$ are $e_1$ at $3$ and $e_2\mp i e_3$ at $\pm 3i$. Multiplying by $T$ gives the three lines of $g$. Their displayed generators have $A$-values $1,-2,-2$ because $T$ preserves $A$. In particular, all three roots have squared modulus $9$, but only $[Te_1]$ is positive.

## Definitions

For a Hermitian matrix $A=A^{\dagger}$, write $B_A(x,y)=x^{\dagger}Ay$ and $q_A(x)=B_A(x,x)\in\mathbb R$. The form is nondegenerate if $\det A\ne 0$. Its positive inertia index counts the positive eigenvalues of $A$ with multiplicity. A line $[x]$ is positive if $q_A(x)>0$, a condition independent of the nonzero representative since $q_A(cx)=|c|^2q_A(x)$.

A similitude of $A$ with multiplier $s>0$ satisfies $g^{\dagger}Ag=sA$. This equation implies $g$ is invertible since $A$ and $sA$ are invertible. Its fixed projective lines are its eigenlines $[x]$, where $x\ne 0$ and $gx=\mu x$ for some $\mu\in\mathbb C$. The relation `FixL` in the archive is the eigenvector equation with an existential scalar. The positivity premise there supplies the nonzero vector needed for a projective line. The characteristic polynomial $\chi_g(X)=\det(XI-g)$ is separable if it has no repeated root over $\mathbb C$. [Declaration map](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

## Lemmas and theorem

**Lemma 1 (the orthogonal complement of a positive vector).** Let $A$ be nondegenerate of positive inertia index one. If $q_A(x)>0$, $B_A(x,y)=0$ and $y\ne 0$, then $q_A(y)<0$. [Lean, read] [`re_form_neg_of_orth_of_sigPosH_eq_one`](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Lemma 2 (one eigendirection at a simple root).** If $\chi_g$ is separable, then every eigenspace of $g$ has dimension at most one. Consequently, if $x\ne 0$ and $gx=\mu x$, every solution of $gy=\mu y$ is a scalar multiple of $x$. [Lean, read] [`exists_smul_eq_of_eigvec_of_charpoly_separable`](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Theorem (positive fixed-line uniqueness).** Let $A$ be a nondegenerate Hermitian matrix of positive inertia index one. For every complex matrix $g$ of the same size and every real $s>0$, assume $g^{\dagger}Ag=sA$ and $\chi_g$ is separable. For any two positive vectors $x,y$ and any eigenvalues $\mu,\nu$ with $gx=\mu x$ and $gy=\nu y$, there is $c\in\mathbb C^{\times}$ with $y=cx$. In particular, the set of positive fixed lines has at most one element. [Lean, read] [`eigvec_pos_unique_of_similitude`](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

## Proofs

**Lemma 1.** Use the Hermitian spectral theorem to write $A=U\operatorname{diag}(\lambda_j)U^{\dagger}$ with $U$ unitary and all $\lambda_j$ real. Then
$$
 q_A(w)=\sum_j\lambda_j\left|(U^{\dagger}w)_j\right|^2.
$$
There is a single positive index $j_0$. Every other $\lambda_j$ is strictly negative because $\det A\ne 0$. A nonzero $w$ with $(U^{\dagger}w)_{j_0}=0$ therefore has negative form value. This gives the negative hyperplane in spectral coordinates.

Set $a=(U^{\dagger}x)_{j_0}$ and $b=(U^{\dagger}y)_{j_0}$. Positivity of $x$ implies $a\ne 0$. The combination $w=bx-ay$ has zero $j_0$-coordinate. If it were zero, pairing with $x$ would give $bq_A(x)=0$ because $B_A(x,y)=0$. Then $b=0$ and $ay=0$, contradicting $y\ne 0$. By Hermitian symmetry both mixed terms in $q_A(w)$ vanish, so
$$
 0>q_A(w)=|b|^2q_A(x)+|a|^2q_A(y).
$$
The first term on the right is nonnegative and $|a|^2>0$. This proves $q_A(y)<0$. In the archive, the sum formula and strict negativity on the zero-coordinate hyperplane are separate lemmas. The final proof assumes $q_A(y)\ge 0$ and uses this same combination to obtain the contradiction. [`form_re_eq_sum`, `form_re_neg` and the orthogonality proof](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Lemma 2.** If $E=\ker(g-\mu I)$ has dimension $d$, extend a basis of $E$ to a basis of the whole space. The matrix of $g$ has diagonal blocks $\mu I_d$ and the induced map on the quotient by $E$. The determinant of $XI-g$ is the product of the two diagonal-block determinants, hence $(X-\mu)^d$ divides $\chi_g$. Separability gives $d\le 1$ for every $\mu$. A nonzero $x\in E$ then spans $E$. The Lean proof bounds the dimension of the maximal generalized eigenspace by the multiplicity of $\mu$ in $\chi_g$, places both vectors there using exponent one, and uses $x\ne 0$ to get dimension exactly one. [Same-eigenvalue proof](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Theorem.** The similitude identity gives, for every $u,v$,
$$
 B_A(gu,gv)=u^{\dagger}g^{\dagger}Agv=sB_A(u,v).
$$
If $\mu=\nu$, Lemma 2 gives $y=cx$. Positivity of $y$ gives $c\ne 0$. If $\mu\ne \nu$, apply the identity separately to $(x,x)$ and $(y,y)$. Both quadratic values are positive, so cancellation gives $|\mu|^2=|\nu|^2=s$. Applying the identity to $(x,y)$ gives
$$
 (\overline{\mu}\nu-s)B_A(x,y)=0.
$$
Since $\overline{\mu}\mu=s>0$, equality $\overline{\mu}\nu=s$ would allow cancellation of $\overline{\mu}$ and yield $\nu=\mu$. So $B_A(x,y)=0$, and Lemma 1 contradicts the positivity of $y$. This branch needs the signature and the multiplier identity. Separability enters in the same-eigenvalue branch. [Similitude proof](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

### From the form group to the matrix theorem [Lean, read]

Fix a prime $p$, an archive host $G:\texttt{HTGroup} p$, and an infinite place $v$ of $F=G.F$. Put $n=G.n$, $C=G.C$, $\psi=G.\mathrm{psi}\,v$ and $A=G.\mathrm{gram}\,v$. The host supplies $A=A^{\dagger}$, $\det A\ne 0$ and the involution compatibility $\psi(\operatorname{sh} a)=A^{-1}\psi(a)^{\dagger}A$. The theorem assumes the positive index of $A$ at this particular place is one. For every unit $\beta$ with $\operatorname{sh}(\beta)=\beta$, assume there exists a real tensor unit $t$ satisfying $\operatorname{Triv}(G,\mathbb R,\beta,t,1)$. For every $y_0=(u,s)\in\operatorname{grp}(G,\beta)$ the group membership condition gives $u\beta \operatorname{sh}(u)=s\beta$ and $s\in\mathbb Q_{>0}$. In the matrices below we use the real or complex image of that same $s$. The two matrices at this stage are
$$
 H=\operatorname{herm}(G,v,\beta)=A\psi(\beta^{-1}),\qquad
 g_0=\operatorname{toV}(G,v,\beta)(y_0)=\psi(u).
$$

**Congruence and similitude.** The real extension $\psi_{\mathbb R}$ sends $r\otimes a$ to $r\psi(a)$. The extended involution becomes the adjoint $A^{-1}(\cdot)^{\dagger}A$. The proof checks this on simple tensors using $\psi$ and the reality of $r$, then extends by additivity. Let $Z=\psi_{\mathbb R}(t)$, which is invertible because $t$ is a unit. The trivialization says that $t(1\otimes\beta)\operatorname{sh}_{\mathbb R}(t)=1$. Applying $\psi_{\mathbb R}$ to this identity gives $Z\psi(\beta)A^{-1}Z^{\dagger}A=I$. Left multiplying by $Z^{-1}$, then by $\psi(\beta)^{-1}$, and right multiplying by $Z$, gives $\psi(\beta^{-1})=A^{-1}Z^{\dagger}AZ$. Thus $H=Z^{\dagger}AZ$ is Hermitian and nondegenerate. On the group side, the membership identity, multiplied on the left by $(u\beta)^{-1}$ and on the right by $\beta^{-1}u$, gives $\operatorname{sh}(u)\beta^{-1}u=s\beta^{-1}$. Applying $\psi$ and multiplying on the left by $A$ gives $g_0^{\dagger}Hg_0=sH$. [Congruence and similitude supplies](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**The polynomial and its quantifiers.** For every host $G$ at a prime $p$, every infinite place $v$, and every $a\in C$, the condition $\deg m=n$ for $m=\min_F(a)$ gives $\chi_{\psi(a)}=m^{v}$, where $m^{v}$ applies $v.\mathrm{embedding}$ to each coefficient. Here $\min_F(a)$ means the minimal polynomial of the algebra element over $F$. The characteristic-polynomial formula needs the degree condition alone. Separability of $m$ is an additional hypothesis when concluding separability of $\chi_{\psi(a)}$.

To see the equality, extend $\psi$ to a unital algebra map from $\mathbb C\otimes_F C$ to $M_n(\mathbb C)$, using the place embedding as the $F$-algebra structure on $\mathbb C$. The map is injective by simplicity of this scalar extension of the central simple algebra $C$ and nontriviality of $M_n(\mathbb C)$, since $n>0$. Because $\deg m=n$, the powers $1,a,\dots,a^{n-1}$ are independent over $F$. Scalar extension preserves the independence, and the injective map carries them to $I,\psi(a),\dots,\psi(a)^{n-1}$. Thus the monic minimal polynomial $q$ over $\mathbb C$ of $\psi(a)$ has degree at least $n$. Evaluating $m^{v}$ at $\psi(a)$ gives zero by compatibility with polynomial evaluation and the embedding, so $q$ divides $m^{v}$. Also $q$ divides the characteristic polynomial by Cayley–Hamilton. Both targets are monic of degree $n$, giving $q=m^v=\chi_{\psi(a)}$. A Bézout identity for $m$ and its derivative maps to the same identity for $m^v$ and its derivative, so separability is preserved. Apply this with $a=u$. The group theorem assumes the degree and separability for the underlying algebra element of the first coordinate of $y_0$. [Characteristic polynomial supplies](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Transport there and back.** Set $W=Z^{-1}$, so $WZ=ZW=I$, and $g=Zg_0W$. Then
$$
 g^{\dagger}Ag=W^{\dagger}g_0^{\dagger}Z^{\dagger}AZg_0W
 =sW^{\dagger}HW=s(ZW)^{\dagger}A(ZW)=sA.
$$
Conjugation preserves the characteristic polynomial since $XI-g=Z(XI-g_0)W$. For every vector $z$ we have $q_A(Zz)=q_H(z)$, and when $g_0 z=\mu z$ we have $g(Zz)=Zg_0WZz=\mu Zz$. Conversely, the inverse $W$ transports an eigenvector of $g$ to one of $g_0$ with the same eigenvalue and the same form value. For two positive fixed vectors $z,z'$ of $g_0$, the matrix theorem gives $Zz'=cZz$. Multiplying by $W$ gives $z'=cz$, as required. The archive dispatch exports the scalar relation with $c\in\mathbb C$. Its nonvanishing follows from the positivity of $z'$. [`fixL_pos_unique_of_sep` and its statement wrapper](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

## Remarks

**Uniqueness and existence.** With $A=\operatorname{diag}(1,-1)$ the matrix
$$
 g=\begin{pmatrix}5/4&3/4\\3/4&5/4\end{pmatrix}
$$
preserves $A$. The diagonal products give $25/16-9/16=1$ and its negative, with zero cross term. Its two eigenvalues are $2$ and $1/2$, with respective eigenvectors $(1,1)^{\mathsf T}$ and $(1,-1)^{\mathsf T}$. Both vectors have form value zero, so there are no positive fixed lines. In a fixed-point count a positive witness must come from the summand or another existence argument.

**Deleting separability.** Let $A=\operatorname{diag}(1,-1,-1)$ and $g=\operatorname{diag}(2,2,-2)$. Then $g^{\dagger}Ag=4A$ and $\chi_g=(X-2)^2(X+2)$. The independent vectors $e_1$ and $2e_1+e_2$ have form values $1$ and $3$ and both have eigenvalue $2$. Even the minimal polynomial of this complex matrix is separable, namely $(X-2)(X+2)$. Its degree is only two. This shows why separability of a lower-degree minimal polynomial cannot take the place of separability of the characteristic polynomial.

**Deleting positive index one.** Let $A=\operatorname{diag}(1,1,-1)$ and $g=\operatorname{diag}(2,2i,-2)$. Then $g^{\dagger}Ag=4A$ and the three diagonal entries give distinct roots. The orthogonal eigenvectors $e_1,e_2$ have positive value $1$ and distinct eigenvalues. Their lines are distinct. The higher positive index allows the orthogonal pair that Lemma 1 excludes.

**Where the class weight uses the theorem.** In `complex_count_regular_marked_points`, the final argument to `cxSumAtM_unfold` is a uniqueness function with two positivity and two `FixL` premises. It obtains full degree and separability from `CxReg.sep_of_regAf`, using the nonzero away-from-$p$ test factor and the first positive fixed vector. The [centralizer companion](12-regular-centralizer-minimal-polynomial.md#the-call-in-the-positive-fixed-line-count-lean-read) follows the full-degree call in `MinpolyOfRegAfOfFixL.lean:39`. The [positive-similitude companion](12-positive-similitudes-and-separability.md) explains the separability input at lines 31–38. The other two arguments supply finite sets and are separate inputs. In `cls_part`, a contributing projective representative itself gives the existence witness for `muOf`. Uniqueness then relates that representative to the chosen witness by a nonzero scalar. Since `eigL_smul` preserves the eigenvalue under such rescaling, the weight $w(m,\operatorname{\mu Of}(y_0))$ can leave the centralizer sum. The branch with no positive witness uses the zero convention. [Chapter 12, regular fixed-line counts](12-galois-representations-and-local-langlands.md#why-regular-fixed-line-counts-become-marked-pair-sums)

**Where the marking uses the theorem.** In `muOf_eq_mark`, a mark supplies a positive vector with its eigenvalue at a signature-one infinite place. The hypothesis $G.a=1$ lets the proof identify that place with the chosen $v$. The pair's regularity supplies full degree and separability. The positive vector gives an existence witness for `muOf`, and the dispatch compares it with the chosen vector. Rescaling and cancellation at a nonzero vector give $\operatorname{\mu Of}(r)=\mu$. Comparing both marks to this value yields `mark_unique`. There is also a direct production call in `finite_pts_conj_fixL_sep`: after transport by conjugation and a centralizer element, the theorem identifies the transported line with a fixed reference line already chosen from a nonempty orbit set. The local and global finite coset covers there supply separate finiteness arguments. [Chapter 12, marked pair weights](12-galois-representations-and-local-langlands.md#from-marked-fixed-point-counts-to-root-weights-on-definite-pairs) · [Call-site map](../sources/SOURCES.md#chapter-12-positive-fixed-lines)

**Classical comparison [Paper].** Parker uses signature $(2,1)$ and negative projective lines as interior points. Negating the form gives our $(1,2)$ convention. His Lemma 3.9 (printed pp. 16–17) gives the pairing identities for multiplier one with his sesquilinear convention. Lemma 3.12 (p. 18) treats three distinct unit-modulus eigenvalues and yields the unique negative eigenline in that case. The proof here works in all finite dimensions, with a positive real multiplier and an explicit at-most-one conclusion. [John R. Parker, *Notes on Complex Hyperbolic Geometry*, §§2.1–2.2 and §3.2](https://www.maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf#page=16)

**Reading status.** The marked proof bodies and direct supplies have author-level local R3 source reading at the pinned A2 archive. The examples and deletion controls are book exposition. The full dependency cone, `FixK_holds`, `TraceDefinitePairsEqAutomorphicTrace`, compiled reachability from `Main`, kernel replay and independent review of this companion remain open here. [Source map and retained inputs](../sources/SOURCES.md#chapter-12-positive-fixed-lines)
