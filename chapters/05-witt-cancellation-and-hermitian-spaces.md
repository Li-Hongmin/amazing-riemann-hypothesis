# Witt cancellation and Hermitian spaces

**Motivation.** Over the host field a Hermitian Gram matrix determines a unitary group and its isotropic subspaces. With an integral lattice it also governs which vectors pair integrally. The field geometry starts with two questions. How do we split off a hyperbolic plane, and what remains after all such planes have been removed? These questions explain the space and rank data used in [Chapter 7](07-chains-of-theta-lifts.md) and the field geometry behind the Hermitian-lattice background of [Chapter 5](05-the-square-root-barrier-core-gm.md).

## Two Gram matrices over the Gaussian rationals

**Example 1 [Expository].** In column coordinates over $\mathbb Q(i)$, write $h(x,y)=\overline{x}^{\,t}Gy$. For the first Gram matrix below, $e_1$ has self-pairing zero and $h(e_1,e_2)=1+i$. Put $y_0=(1-i)e_2/2$. Then $h(e_1,y_0)=1$ and $h(y_0,y_0)=2(1+i)(1-i)/4=1$. Set $f=y_0-e_1/2$. Its self-pairing is $1-1/2-1/2=0$. In the ordered basis $(e_1,f)$,
$$
G_1=\begin{pmatrix}0&1+i\\1-i&2\end{pmatrix},\qquad
P_1=\begin{pmatrix}1&-1/2\\0&(1-i)/2\end{pmatrix},\qquad
\overline{P_1}^{\,t}G_1P_1=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
The determinant $(1-i)/2$ of $P_1$ is nonzero. This is a hyperbolic plane.

**Example 2 [Expository].** Start with the coupled matrix $G_2$ below. Put $e=e_1$, $f=e_2-e_1$ and $z=e_3-(1+i)e_1$. The self-pairing of $f$ is $2-1-1=0$, and $h(e,f)=1$. The subtraction in $z$ gives $h(f,z)=(1+i)-(1+i)=0$ and leaves $h(e,z)=0$ and $h(z,z)=3$. Thus
$$
G_2=\begin{pmatrix}0&1&0\\1&2&1+i\\0&1-i&3\end{pmatrix},\qquad
P_2=\begin{pmatrix}1&-1&-(1+i)\\0&1&0\\0&0&1\end{pmatrix},\qquad
\overline{P_2}^{\,t}G_2P_2=\begin{pmatrix}0&1&0\\1&0&0\\0&0&3\end{pmatrix}.
$$
Here $\det P_2=1$. The remaining line has self-pairing $3\bar a a$ on scalar coordinates, which is nonzero for $a\ne0$. The decomposition theorem will show that any complete extraction leaves a line isometric to this one.

## Definitions and orthogonal splitting

**Definitions [Expository].** Let $E$ be a field of characteristic different from $2$, with a specified automorphism $\sigma$ whose square is the identity. The automorphism may be the identity. Write $\bar a=\sigma(a)$ and $F=E^\sigma$. A Hermitian form on a finite-dimensional $E$-vector space $V$ is additive in both arguments, satisfies $h(ax,by)=\bar a b\,h(x,y)$, and obeys $h(y,x)=\overline{h(x,y)}$. Thus $h(x,x)\in F$. Nondegeneracy means that $h(x,y)=0$ for all $y$ forces $x=0$. Conjugate symmetry gives the same condition with the arguments exchanged. An isometry is an $E$-linear bijection preserving the pairing on all pairs. A change of basis with column matrix $P$ transports a Gram matrix $G$ to $\overline P^{\,t}GP$.

Put $t(a)=a+\bar a$ and $N(a)=a\bar a$. If $\sigma$ is nontrivial, choose $\delta=b-\bar b\ne0$. Then $\bar\delta=-\delta$ and
$$
a=\frac{a+\bar a}{2}+\delta\frac{a-\bar a}{2\delta}.
$$
Both coefficients are fixed. Consequently $E=F\oplus F\delta$ and $\delta^2\in F$. For $a=u+v\delta$ the matrix of multiplication on this basis has trace $2u$ and determinant $u^2-\delta^2v^2$. Thus $t$ and $N$ are the quadratic field trace and norm. For the identity involution $t(a)=2a$ is the involution sum. In both cases $t(c/2)=c$ for $c\in F$.

For a subspace $U$, define $U^\perp=\{v:h(u,v)=0\text{ for every }u\in U\}$. We write $\perp$ for orthogonal direct sums. An isotropic vector is a nonzero $e$ with $h(e,e)=0$. A subspace $L$ is *totally isotropic* if $L\subseteq L^\perp$, so the pairing vanishes on every pair in $L$. A space is *anisotropic* if it contains no nonzero isotropic vector. This includes the zero space.

**Lemma 1 (orthogonal complement) [Expository].** If $h|_U$ is nondegenerate, then $V=U\perp U^\perp$. If $h$ is nondegenerate on $V$, then $h|_{U^\perp}$ is nondegenerate.

*Proof.* The map $u\mapsto h(-,u)|_U$ into the $E$-space of conjugate-linear functionals on $U$ is linear and injective. Evaluating on a basis identifies the target with one copy of $E$ per basis element, hence the map is surjective. For $v\in V$ take the unique $u\in U$ mapping to $h(-,v)|_U$. Then $v-u\in U^\perp$, and the intersection is zero by injectivity. Conjugate symmetry makes the cross terms vanish in both orders. A vector in the radical of $h|_{U^\perp}$ pairs to zero with $U$ as well, hence with $V$. This proves the second assertion. The argument uses conjugate symmetry and finite dimension. Neither a trace equation nor division by $2$ occurs.

**Lemma 2 (diagonalization) [Expository].** Every nondegenerate $V$ has an orthogonal basis with diagonal entries in $F^\times$.

*Proof.* If $V\ne0$ and all self-pairings vanish, choose $x,y$ with $b=h(x,y)\ne0$ by nondegeneracy. Sesquilinearity and symmetry give $h(x+ay,x+ay)=t(ab)$. Take $a=(2b)^{-1}$ to obtain $t(1/2)=1$, a contradiction. The line of a vector of nonzero self-pairing splits by Lemma 1. Repeat on its nondegenerate complement, ending at the zero space. The involution fixes the diagonal entries and turns the cross terms into an involution sum. The scalar $1/2$ supplies the value one.

## From an isotropic vector to a hyperbolic plane

**Lemma 3 (a hyperbolic partner) [Expository].** Every isotropic vector $e$ of a nondegenerate space belongs to a hyperbolic plane, a plane with an ordered basis $(e,f)$ and Gram matrix $H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The plane splits off orthogonally.

*Proof.* Choose $y$ with $h(e,y)\ne0$ and set $y_0=h(e,y)^{-1}y$. Linearity in the second slot and conjugate symmetry give $h(e,y_0)=h(y_0,e)=1$. Let $c=h(y_0,y_0)\in F$. If $f=y_0-ae$, then
$$
h(e,f)=1,\qquad h(f,f)=c-a-\bar a=c-t(a).
$$
Take $a=c/2$. The vectors are independent since any multiple of $e$ pairs to zero with $e$. The Gram determinant is $-1$, so Lemma 1 gives the splitting. The projection onto the plane is $v\mapsto h(f,v)e+h(e,v)f$. The trace equation removes the partner's self-pairing while retaining the unit cross term.

**Remark.** An isotropic line has zero restricted form. A hyperbolic plane has two distinct isotropic coordinate lines and a nondegenerate cross pairing. The zero vector alone places no condition on a space.

## Witt cancellation

**Lemma 4 (aligning a vector of prescribed length) [Expository].** Suppose $V$ is nondegenerate and $h(x,x)=h(y,y)=s\ne0$. There is an isometry of $V$ carrying $x$ to $y$.

*Proof.* For $w\in V$ and $c\in E$, define the $E$-linear map $R_{w,c}(z)=z-c\,h(w,z)w$. Expanding the two slots gives
$$
h(R_{w,c}z,R_{w,c}z')-h(z,z')=
\bigl(-c-\bar c+c\bar c\,h(w,w)\bigr)h(z,w)h(w,z').
$$
Conjugate symmetry changes $\overline{h(w,z)}$ into $h(z,w)$. If the coefficient vanishes, $R_{w,c}$ preserves the form. An element of its kernel pairs to zero with the whole space, so the kernel vanishes and finite dimension gives bijectivity. This argument also allows $w$ isotropic.

If $d=s-h(y,x)\ne0$, put $w=x-y$ and $c=d^{-1}$. Then $h(w,x)=d$ and $h(w,w)=d+\bar d$. Hence $R_{w,c}x=y$ and $c+\bar c=c\bar c\,h(w,w)$. The involution sum here is an identity from expansion. If $d=0$, use $-y$ as the target. Its self-pairing is $s$ and $s-h(-y,x)=2s\ne0$. The first case now sends $x$ to $-y$. Composing with multiplication by $-1$, an isometry since $N(-1)=1$, sends $x$ to $y$. The characteristic assumption pays for this last choice of target.

**Theorem 5 (Witt cancellation) [Expository].** If $A,B,C$ are finite-dimensional nondegenerate Hermitian spaces and $A\perp C\simeq B\perp C$, then $A\simeq B$.

*Proof.* If $C=Ee$, the image of the source $e$ has the same nonzero self-pairing as the target $e$. Postcompose the given isometry with the isometry of Lemma 4 so that it sends this source generator to the target generator. It carries the perpendicular of the source line onto the perpendicular of the target line, since the map and its inverse both preserve the pairing. Those perpendiculars are $A$ and $B$. For an arbitrary $C$, diagonalize it by Lemma 2, then cancel one line with both sides enlarged by the remaining lines. Iterate until the common summand has dimension zero. This proves cancellation using only the two-vector transport, with the uses of the trace and $2$ given in Lemmas 2 and 4.

**Remark (extension on nondegenerate subspaces).** Given an isometry $\phi:U\to U'$ between nondegenerate subspaces of $V$, split both by Lemma 1 and identify $U$ with $U'$ via $\phi$. Theorem 5 gives an isometry of their complements, which can be joined to $\phi$ on the two direct sums. This extension is a consequence of cancellation.

## Witt decomposition and uniqueness

The *Witt index* $i(h)$ is the maximum $E$-dimension of a totally isotropic subspace. The zero subspace qualifies and all dimensions are bounded by $\dim_E V$.

**Theorem 6 (Witt decomposition) [Expository].** Every nondegenerate $V$ has a decomposition $H^{\perp r}\perp A$ with $A$ anisotropic. The integer $r$ is $i(h)$ and the isometry class of $A$, called the *anisotropic kernel*, is unique. Every totally isotropic subspace can be spanned by first vectors of some hyperbolic pairs in such a decomposition. Every inclusion-maximal totally isotropic subspace has dimension $i(h)$.

*Proof of existence and uniqueness.* If $V$ contains a nonzero isotropic vector, apply Lemma 3 and repeat on the perpendicular. The dimension drops by two per iteration, leaving an anisotropic residual space. If a second decomposition has $s\ge r$ planes and residual space $B$, cancel $H^{\perp r}$ by Theorem 5. We obtain $A\simeq H^{\perp(s-r)}\perp B$. When $s>r$ the right side contains a nonzero isotropic vector, contrary to anisotropy. Thus $s=r$ and $A\simeq B$. The proof gives uniqueness up to isometry and allows different embedded complements.

*Proof of the dimension and adaptation assertions.* Given a totally isotropic $L$ containing $e\ne0$, split $P=Ee+Ef$ by Lemma 3. For any $z\in L$ the $f$-coordinate of its projection to $P$ is $h(e,z)=0$. The vector $z-h(f,z)e$ lies in $L\cap P^\perp$, giving $L=Ee\oplus(L\cap P^\perp)$. Induction on $\dim L$ now extracts $\dim L$ planes with $L$ spanned by their first vectors. Finish extraction on the residual space. By uniqueness of the plane count, $\dim L\le r$. The first vectors from all $r$ planes attain that bound and enlarge any given $L$ of smaller dimension in the adapted construction. Here the trace and $2$ enter through partner construction and cancellation.

**Example 3 [Expository].** Over $\mathbb R$ with identity involution let $G=\operatorname{diag}(1,1,1,-1,-1)$. Call the first three coordinate vectors $p_j$ and the last two $n_j$. For $j=1,2$ set $e_j=p_j+n_j$ and $f_j=(p_j-n_j)/2$. Each pair has Gram entries $0,1,1,0$. The two pairs are mutually orthogonal and perpendicular to $p_3$, which has length $1$. The signature is $(3,2)$, the Witt index is two and the kernel is the positive line. For a normalized diagonal of $p$ positive and $q$ negative entries the same pairing gives $\min(p,q)$ planes. Equivalently, projection of a totally isotropic subspace onto either definite coordinate subspace is injective, giving the upper bound $\min(p,q)$.

## Where the hypotheses enter

**Skew-Hermitian forms.** A skew-Hermitian form $k$ has the same scalar rules and satisfies $k(y,x)=-\overline{k(x,y)}$. Its self-pairings are anti-fixed. For a nontrivial involution the nonzero anti-fixed $\delta$ above makes $\delta k$ Hermitian. Scaling by $\delta$ leaves the isometries and totally isotropic subspaces unchanged. Multiplying the Hermitian hyperbolic matrix by $\delta^{-1}$ gives its skew version. For the identity involution a skew form is alternating in characteristic different from $2$, so every self-pairing vanishes and diagonalization into nondegenerate lines is unavailable.

**Degeneracy.** In the form $\operatorname{diag}(0,1)$ over $\mathbb R$, the first coordinate vector is in the radical. It has no partner pairing to $1$. This is where nondegeneracy is needed in Lemma 3.

**Characteristic two.** Over $\mathbb F_2$ with the identity involution, the symmetric matrix $\begin{pmatrix}0&1\\1&1\end{pmatrix}$ is invertible. A vector pairs to $1$ with $e_1$ precisely when its second coordinate is $1$, and then its self-pairing is $1$. The involution sum is identically zero, so the partner correction fails. Cancellation can also fail for these symmetric bilinear forms. In the form $I_3$, the basis $(1,1,0),(0,1,1),(1,1,1)$ has Gram matrix $H\perp[1]$. Hence $H\perp[1]\simeq I_2\perp[1]$. All self-pairings on $H$ vanish while $I_2$ represents $1$, so $H\not\simeq I_2$.

**Integral lattices.** Over $\mathbb Q(i)$ the lattice form $\operatorname{diag}(1,-1)$ is hyperbolic in the basis $(e_1+e_2,(e_1-e_2)/2)$. Over $\mathbb Z[i]$, this Gram matrix represents $1$, while the lattice with Gram matrix $H$ has only even self-pairings $2\operatorname{Re}(\bar a b)$. Integral cancellation can fail here as well. In the lattice with Gram matrix $\operatorname{diag}(1,1,-1)$, use columns $(1,0,1),(0,1,-1),(1,-1,1)$. The change of basis has determinant $-1$. The first two columns have length zero and pair to $1$. The third is perpendicular to both and has length $1$. This gives an integral isometry
$$
\operatorname{diag}(1,-1)\perp[1]\simeq H\perp[1]
$$
after reordering the original diagonal. The two rank-two lattices have different self-pairing parity as above. The field proof permits the half-length correction and uses vector-space complements. Integral cancellation needs a separate argument with arithmetic hypotheses.

## The unitary group and the Weil model

**Relative rank [Expository].** For a nontrivial quadratic involution $U(h)$ is the algebraic group over $F$ of $E$-linear automorphisms preserving $h$, with the same defining equation after scalar extension. Its $F$-split rank, the largest dimension of an $F$-split torus in it, equals $i(h)$. Scale $e_j$ by $t_j$ and $f_j$ by $t_j^{-1}$ in each hyperbolic pair and fix the anisotropic part. This realizes the lower bound $r$.

For the upper bound let $T=(\mathbb G_m)^d$ be a split torus in $U(h)$. Its action on $V$ decomposes into character spaces $V_\chi$ over $E$. Indeed, expand the action in Laurent monomials on $T$. Multiplicativity makes their coefficients pairwise orthogonal projections and evaluation at the identity makes their sum the identity. The characters have coefficients fixed by the involution, so $h$ on $V_\chi\times V_\eta$ acquires the multiplier $\chi\eta$. Invariance forces the pairing to vanish unless $\chi\eta=1$. This equality of Laurent polynomials works also over finite $F$. Nondegeneracy makes the occurring nonzero weights come in inverse pairs. Choose a real functional on the character lattice that vanishes on none of the nonzero weights. The sum of the positive-weight spaces is totally isotropic, as no two positive weights multiply to the trivial character. The occurring weights span rank $d$, since otherwise an integral cocharacter annihilating them would act trivially, contradicting the inclusion of $T$. The positive weights span the same rational space by the inverse pairing. Thus $d$ is at most the dimension of their weight-space sum, which is at most $i(h)$. The relative rank measures rational isotropy over $E/F$. Definiteness at even one complex embedding of a CM host field rules out nonzero isotropic vectors over that host field.

**The symplectic input [Expository].** If $h$ is Hermitian and $k$ skew-Hermitian, their tensor pairing $b$ over $E$ is skew-Hermitian, with $b(v\otimes w,v'\otimes w')=h(v,v')k(w,w')$. When both forms are nondegenerate the tensor Gram matrix is invertible, with inverse the tensor of the inverses. The $F$-bilinear form $\omega=t\circ b$ on the underlying $F$-space is alternating because $b(z,z)$ is anti-fixed. If $z\ne0$, choose $u$ with $b(z,u)\ne0$ and replace $u$ by $(2b(z,u))^{-1}u$. The new value of $\omega(z,u)$ is $1$. Both unitary groups preserve $\omega$. A polarization or Darboux coordinates and an additive character enter the Schrödinger model. Over a local field the Weil representation uses a central extension of the symplectic group, with splitting data when restricting to the unitary pair. See pp. 143 and 148–150 of the original paper [Paper]. [Weil 1964](https://doi.org/10.1007/BF02391012)

## Reading the fixed archive

The hand proofs have the [Expository] tag. The analytic matching and convergence inputs enter the archive separately. The following references record the corresponding fixed Lean declarations and the boundaries of the comparison. Full paths and the archive SHA-256 are in the [source register](../sources/SOURCES.md#ch05-witt-cancellation-sources).

- **Forms, splitting and cancellation [Lean, read].** HermitianSpaces.lean 60–90 uses a bijective semilinear map to the dual. HermitianOrthogonal.lean 87–122 supplies isometries, scalar rules, the radical criterion and symmetry. Its anisotropic-vector proof at 315–333 uses a separable-trace input at 20–26. HermitianWitt.lean 244–281 proves orthogonal splitting via surjectivity onto the restricted dual. Lines 69–145 give rank-one adjustment and equal-length transport. In the vanishing-denominator branch the archive uses a norm-one scalar distinct from one, supplied by HermitianOrthogonal.lean 62–77. Lemma 4 uses $-1$ as a direct choice in characteristic different from two. Lines 147–242 prove single-line and arbitrary cancellation. Lines 293–335 use cancellation to extend an isometry of nondegenerate subspaces. These local R3 readings concern quadratic-extension data, with a separability hypothesis in the archived cancellation statement.
- **Decomposition producers [Lean, read].** IsotropicVectorSplitsHyperbolicPlane.lean 37–69 chooses a nonzero coordinate of the pairing row and uses the same half-length correction. Its CM split uses the perpendicular kernel, a basis matrix and determinant calculations at 71–109 and 111–190. MajorantExistsAndWittDecomposition.lean 25–128 takes a maximal isotropic frame, calls the named splitting and hyperbolic-completion inputs, and concatenates isotropic frames to force an anisotropic remainder. This producer gives existence together with a majorant. WittIndexEqZeroIff.lean 596–641 expresses the index as a supremum of dimensions and proves the zero-index criterion via a vector and its span. The general uniqueness argument in Theorem 6 is [Expository].
- **Host and Weil interfaces.** ConjEMemHostFIff.lean 174–199 gives the fixed-field and complex-conjugation dictionary for the host passed to CoreGm.lean 12–74. The latter is a Fourier and size-bound argument with the host and chain packages supplied [Lean, read]. The host assembly in hostOfFieldOf.lean retains its input host, fixes level primes and adjoins the sampled cosets. [Source map](../sources/witt-cancellation-source-map.md#host-and-weil-interfaces) WeilTensorModels.lean 160–215 defines the matrix convention with linearity in the first slot [Lean]. Reversing the arguments gives the convention of the hand proofs. The archive also stores a lattice, Cartan choices and local bases. Its tensor trace has a separate scaling parameter, set to $-1$ in the Darboux field of the model. The adapted plane at 532–548 has the zero diagonal, unit pairing, perpendicular inclusion and Gram transport, together with lattice splitting, fractional ideal, Cartan and local-basis clauses. On a skew-Hermitian space the reverse cross term is $-1$ by skew symmetry. Both step propositions at 559–579 use adapted data for a pair of spaces. Local matching and theta-integral agreement at 581–592 have their own statements. The adapted-basis consumer in AdaptedPlaneAutomorphicFunctionTwist.lean 21–41 uses lattice spanning to obtain surjectivity and the rank identity for bijectivity [Lean, read]. MatchingOfParts.lean 36–43 constructs the two packages from distinct supplied analytic ingredients [Lean, read]. The field geometry explains the linear algebra of those interfaces. Matching, integrability and the later theta chain retain their existing reading boundaries.

The original arithmetic inputs are treated in [Hermitian trace realization](01-statement-and-fidelity.md#12214-from-a-rational-hermitian-trace-form-to-a-euclidean-lattice), [Gaussian lattice summability](01-statement-and-fidelity.md#12213-from-a-rational-trace-form-to-gaussian-summability) and [finite-place tensor norm transport](05-the-square-root-barrier-core-gm.md#53117-finite-place-completion-embeddings-and-tensor-norm-transport). For the classical history, Witt's original cancellation and the removal of a plane concern the symmetric bilinear case. [Witt 1937 and the modern Hermitian comparison](../sources/SOURCES.md#ch05-witt-cancellation-sources) · [Declaration map](../sources/witt-cancellation-source-map.md)
