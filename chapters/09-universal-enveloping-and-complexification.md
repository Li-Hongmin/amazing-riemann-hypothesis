# Universal enveloping algebras and complexification

[Chapter 9, §9.4.8](09-heights-slopes-and-near-orthogonality.md#948-analytic-orbits-and-conditional-schur-formal-degree) uses words in infinitesimal operators at a real place. If $X$ acts on a complex vector space by $D_X$, then $D_XD_Yv$ means applying $D_Y$ first. Interchanging the two operators changes the result by $D_{[X,Y]}v$. The universal enveloping algebra records this rule before a vector or an operator model is chosen. Complexification lets the same construction handle complex coefficients even when the original directions $X$ form a real Lie algebra.

## Two examples of the word rule

Write $E_{ab}$ for the matrix unit sending the $b$-th coordinate vector to the $a$-th. Then $E_{ab}E_{cd}=\delta_{bc}E_{ad}$.

On $\mathbb C^3$ take $P=E_{12}$ and $Q=E_{23}$. The product $PQ=E_{13}$ sends $e_3$ to $e_1$ through $e_2$, while $QP=0$. The difference is a third operator $Z=E_{13}$, which commutes with both. These are the relations of the three-dimensional Heisenberg algebra.

On $\mathbb C^2$ take $E=E_{12}$ and $F=E_{21}$. Then $EF=E_{11}$ and $FE=E_{22}$. Their difference is $H=E_{11}-E_{22}$, the diagonal generator of $\mathfrak{sl}_2$. Here both words act nontrivially, on different coordinates. We will construct the algebra that acts by these products and then check what happens when the generators carry complex coefficients.

## The tensor algebra and its Lie relations

Let $k$ be a field, $\mathfrak g$ a Lie algebra over $k$ and $A$ a unital associative $k$-algebra. Scalars act centrally in $A$. Write $A_{\mathrm{Lie}}$ for its underlying Lie algebra with $[a,b]=ab-ba$. This bracket is alternating, and the terms in the cyclic sum of the three iterated brackets cancel in pairs by associativity.

The **tensor algebra** $T_k(\mathfrak g)=\bigoplus_{m\geq 0}\mathfrak g^{\otimes_k m}$ uses concatenation as multiplication and has degree-zero part $k$. Denote the degree-one map by $j$. Put
$$
r(x,y)=j(x)j(y)-j(y)j(x)-j([x,y]).
$$
Let $I$ consist of finite sums of terms $a\,r(x,y)\,b$ with $a,b\in T_k(\mathfrak g)$. This set is closed under addition, additive inverses and multiplication on either side. Every ideal containing the relations contains those sums, so $I$ is the two-sided ideal they generate. Define the **universal enveloping algebra** $U_k(\mathfrak g)=T_k(\mathfrak g)/I$, the quotient map $q$, and $\iota=q\circ j$. In the quotient,
$$
\iota(x)\iota(y)-\iota(y)\iota(x)=\iota([x,y]).
$$
Thus $\iota$ is a Lie map to $U_k(\mathfrak g)_{\mathrm{Lie}}$. Every element is a finite linear combination of words in $\iota(\mathfrak g)$, including the empty word $1$, because pure tensors span every tensor power and $q$ is onto.

### Lemma 1. Evaluating tensor words

Every $k$-linear $f:\mathfrak g\to A$ extends uniquely to a unital $k$-algebra map $T(f):T_k(\mathfrak g)\to A$.

**Proof.** For each $m\geq 1$ the rule $(x_1,\ldots,x_m)\mapsto f(x_1)\cdots f(x_m)$ is multilinear by distributivity and centrality of scalars. It therefore defines a linear map on the $m$-th tensor power. In degree zero send $c$ to $c1_A$. Assemble the maps on the direct sum. On two pure tensors the image of the concatenation equals the product of the images, including degree zero by central scalar multiplication. Bilinearity proves multiplicativity on arbitrary finite sums. Any extension has these values because pure tensors are products of degree-one elements. $\square$

### Lemma 2. Lifting and restricting are inverse

The operation $f\mapsto\widehat f$ is a bijection
$$
\operatorname{Hom}_{k\text{-Lie}}(\mathfrak g,A_{\mathrm{Lie}})
\longrightarrow
\operatorname{Hom}_{k\text{-alg}}(U_k(\mathfrak g),A),
$$
where algebra maps preserve the unit. It is characterized by $\widehat f\circ\iota=f$.

**Proof.** If $f$ preserves brackets, then
$$
T(f)(r(x,y))= f(x)f(y)-f(y)f(x)-f([x,y])=0.
$$
Multiplicativity kills every $a\,r(x,y)\,b$ and linearity kills their sums. Hence $\widehat f(q(t))=T(f)(t)$ is well defined: two representatives differ by an element of $I$. The quotient operations show that $\widehat f$ is a unital $k$-algebra map. The reverse operation takes $\Phi$ to $\Phi\circ\iota$. This is linear and preserves brackets because $\iota$ does and $\Phi$ preserves products and subtraction.

Restricting the lift sends $x$ to $T(f)(j(x))=f(x)$. In the other direction, $T(\Phi\circ\iota)$ and $\Phi\circ q$ agree on $j(\mathfrak g)$, so Lemma 1 makes them equal on the tensor algebra. Surjectivity of $q$ then gives $\widehat{\Phi\circ\iota}=\Phi$. In particular agreement on $\iota(\mathfrak g)$ implies equality of algebra maps. $\square$

### Corollary. Lie representations and unital left modules

Let $V$ be a $k$-vector space. A Lie action $\rho:\mathfrak g\to\operatorname{End}_k(V)_{\mathrm{Lie}}$ gives $u\cdot v=\widehat\rho(u)(v)$. Evaluation is additive in each variable, the unit acts as identity, and $(uv)\cdot w=u\cdot(v\cdot w)$ by multiplicativity with composition. The action of $c1$ is the given scalar action. Conversely, for a unital left $U_k(\mathfrak g)$-module, let $c\in k$ act through $c1$ to obtain its $k$-vector space structure. Centrality of $c1$ makes each operator $v\mapsto u\cdot v$ linear over $k$. The module axioms give a unital algebra map to $\operatorname{End}_k(V)$, which restricts along $\iota$ to a Lie action. The two inverses in Lemma 2 recover each original action. A linear map intertwines Lie actions exactly when it intertwines these module actions, since commuting with the generators implies commuting with finite sums of their products. For the same reason a $k$-subspace stable under all the infinitesimal operators is stable under every word.

## Complexifying a real action

### Lemma 3. Scalar extension and its inverse

Let $L$ be a real Lie algebra and $A$ a unital complex associative algebra. Every real-linear bracket-preserving map $\rho:L\to A_{\mathrm{Lie}}$, with real scalars acting on $A$ by restriction, determines a unique complex algebra map
$$
\Pi:U_{\mathbb C}(\mathbb C\otimes_{\mathbb R}L)\longrightarrow A
\qquad
\text{with}\qquad
\Pi(\iota(1\otimes x))=\rho(x).
$$

**Proof.** Set $L_{\mathbb C}=\mathbb C\otimes_{\mathbb R} L$, with $c(a\otimes x)=(ca)\otimes x$. Define the bracket on pure tensors by
$$
[a\otimes x,b\otimes y]=ab\otimes[x,y].
$$
The expression is additive in each tensor factor by distributivity and bilinearity. For $r\in\mathbb R$ the two replacements in the first input agree because $(ar)b\otimes[x,y]=ab\otimes[rx,y]$. In the second input, $a(br)\otimes[x,y]=ab\otimes[x,ry]$. Both equalities use balancing in the output tensor product. Applying the tensor property to each pair of slots makes the bracket well defined and complex bilinear. For an arbitrary finite sum, its bracket with itself vanishes because each diagonal term vanishes and distinct pairs cancel by antisymmetry. On three pure tensors the Jacobi sum is $abc$ times the image of the real Jacobi sum under $z\mapsto 1\otimes z$. Trilinearity proves Jacobi on all triples.

Now $(a,x)\mapsto a\rho(x)$ is additive in both variables and balanced, since $(ar)\rho(x)=a\rho(rx)$. It gives an additive map $\rho_{\mathbb C}$ on the tensor product with $\rho_{\mathbb C}(a\otimes x)=a\rho(x)$. It is complex linear on pure tensors by the scalar rule and therefore on all sums. On pure tensors,
$$
\begin{aligned}
\rho_{\mathbb C}([a\otimes x,b\otimes y])
 &=ab\rho([x,y])\\
 &=ab\bigl(\rho(x)\rho(y)-\rho(y)\rho(x)\bigr)\\
 &=[a\rho(x),b\rho(y)].
\end{aligned}
$$
The last step uses centrality and $ab=ba$. For $u=\sum_j a_j\otimes x_j$ and $v=\sum_\ell b_\ell\otimes y_\ell$, both sides are the corresponding double sum of these equalities.

Restricting along $x\mapsto 1\otimes x$ recovers $\rho$. Conversely a complex Lie map on $L_{\mathbb C}$ is recovered from that restriction because $a\otimes x=a(1\otimes x)$ and pure tensors span. Apply Lemma 2 to $\rho_{\mathbb C}$. Any complex algebra map with the required real generator values restricts to the same $\rho_{\mathbb C}$ and hence is $\Pi$. In particular, the whole composite correspondence is reversible. Because each pure tensor is a complex multiple of $1\otimes x$, expanding products shows that the real generators $\iota(1\otimes x)$ already span the enveloping algebra by their words with complex coefficients, including the empty word. $\square$

## Worked calculations

### Heisenberg: a three-dimensional nilpotent matrix action

Let $L$ have real basis $x,y,z$ with $[x,y]=z$ and $z$ central. Give $\mathbb C^3$ the action $\rho(x)=P$, $\rho(y)=Q$, $\rho(z)=Z$ from the opening example. The products $PZ,ZP,QZ,ZQ$ all vanish by the matrix-unit formula. Together with $PQ=Z$, $QP=0$, this verifies the bracket on a basis. Every matrix in the image is strictly upper triangular, with any product of three such matrices equal to zero.

Write $\bar x=\iota(1\otimes x)$ and similarly $\bar y,\bar z$. Take $u=(1+i)\otimes x$ and $v=(2-i)\otimes y$. The coefficient is $(1+i)(2-i)=3+i$, so $[u,v]=(3+i)\otimes z$. The lift evaluates $\iota(u)\iota(v)$ as $(3+i)Z$ and $\iota(v)\iota(u)$ as zero. Applying the first product to $e_3$ gives $(3+i)e_1$. The quotient relation is $\iota(u)\iota(v)-\iota(v)\iota(u)=(3+i)\bar z$. The matrix relation is its image. For a longer word, $\bar y\bar x\bar y=\bar y^2\bar x+\bar y\bar z$ by the same relation. Its image is zero from $QP=0$, and the reordered expression has image $Q^2P+QZ=0$. As a balancing check, $i\otimes 2x=(2i)\otimes x$ and both give $2iP$.

For the first round trip, lift $\rho$ and then restrict. The images of $\bar x,\bar y,\bar z$ are exactly $P,Q,Z$. For the other round trip, start with the descended word-evaluation map, restrict to these values and lift again. The empty word still gives $I_3$, the two mixed words give $(3+i)Z$ and zero again, and the longer word again gives zero. Every other word is recovered by multiplying the same generator values and extending linearly.

### The standard two-dimensional action of $\mathfrak{sl}_2$

Take $L=\mathfrak{sl}_2(\mathbb R)$ with basis $e=E_{12}$, $f=E_{21}$, $h=E_{11}-E_{22}$ and act on $\mathbb C^2$ by the same real matrices $E,F,H$. In addition to $EF=E_{11}$ and $FE=E_{22}$, one has
$$
HE=E,\qquad EH=-E,\qquad HF=-F,\qquad FH=F.
$$
The three differences are $H,2E,-2F$, so the basis brackets are $[e,f]=h$, $[h,e]=2e$, $[h,f]=-2f$. Complexifying extends the same basis to all traceless complex two-by-two matrices. Indeed every such matrix has a unique expression $ae+bf+ch$ with complex coefficients.

Let $u=(1+i)\otimes e$ and $v=i\otimes f$. Under the lift the words $\iota(u)\iota(v)$ and $\iota(v)\iota(u)$ give $(-1+i)E_{11}$ and $(-1+i)E_{22}$, respectively. Their difference is $(-1+i)H$, the image of $\iota((-1+i)\otimes h)$. The two words act differently on $e_2$, giving zero and $(-1+i)e_2$. For the length-three words the quotient gives
$$
\bar e\bar f\bar e=\bar f\bar e^2+\bar h\bar e,
\qquad
\bar f\bar e\bar f=\bar e\bar f^2-\bar h\bar f,
$$
where bars again denote $\iota(1\otimes-)$ on the named generators. Evaluation gives $0+HE=E$ and $0-HF=F$. Directly, $EFE=E_{11}E=E$ and $FEF=E_{22}F=F$. For the real-scalar balance, $(1+i)\otimes(-2f)=(-2-2i)\otimes f$ gives $(-2-2i)F$ either way.

Lifting and restricting recovers $E,F,H$ on $e,f,h$. Starting from the algebra map and restricting, the new lift has these generator values and the same unit $I_2$. It therefore recovers both scaled length-two products and both length-three products computed above, and its value on every other word follows from those generator values by multiplicativity.

### Deleting the bracket hypothesis

On the real Heisenberg algebra set $f(x)=P$, $f(y)=Q$ and $f(z)=0$ and extend by real linearity. The scalar extension still exists as a complex linear map, and Lemma 1 still evaluates tensor words. Yet the relation for $1\otimes x,1\otimes y$ maps to $PQ-QP-0=Z\neq 0$. Any factorization through the enveloping quotient would send that relation to zero. This single failed relation prevents descent.

## The real unitary input

For a Hermitian Gram matrix $J$, set
$$
\mathfrak u(J)=\{X\in M_n(\mathbb C): X^\dagger J+JX=0\}.
$$
Addition and real scalar multiplication preserve the equation because conjugate transpose is additive and real linear. If $X,Y\in\mathfrak u(J)$, then
$$
(XY)^\dagger J=Y^\dagger X^\dagger J=-Y^\dagger JX=JYX,
\qquad
(YX)^\dagger J=JXY.
$$
Taking the difference gives $[X,Y]^\dagger J=-J[X,Y]$. This is the real Lie subalgebra used in the archive. The bracket check uses the defining matrix equation even if $J$ is singular. For a nonsingular Hermitian $J$ one also sees the real form explicitly. The conjugate-linear map $\sigma(M)=-J^{-1}M^\dagger J$ satisfies $\sigma^2=1$ and has fixed points $\mathfrak u(J)$. Each matrix has the unique decomposition $M=X+iY$, where $X=(M+\sigma(M))/2$ and $Y=(M-\sigma(M))/(2i)$ are fixed by $\sigma$. Indeed applying $\sigma$ to a second such decomposition and adding and subtracting recovers its two parts. Thus $a\otimes X\mapsto aX$ identifies the complexification with $\mathfrak{gl}_n(\mathbb C)$ in this case, with brackets preserved by the pure-tensor formula.

Whenever the real operators $D_X$ are additive, real-linear and satisfy $D_{[X,Y]}=D_XD_Y-D_YD_X$, Lemma 3 applies with $A=\operatorname{End}_{\mathbb C}(V)$. More generally the target can be any unital complex algebra. In the archive the unitary version assumes the bracket identity for $X,Y,Z$ when the underlying matrix of $Z$ equals $XY-YX$. The computation above supplies exactly that $Z=[X,Y]$. In particular the homomorphism evaluates a list of real generators in its given order, and linear combinations of lists are evaluated with complex coefficients.

## Notes on sources and use

**Classical proof [Expository].** Anthony W. Knapp, *Lie Groups Beyond an Introduction*, Digital Second Edition (2023), uses the same printed pagination as the 2002 second edition. Chapter III, equations (3.1a–b) and (3.2), p. 214, gives the quotient and the bracket relation. Proposition 3.3 and Corollary 3.6, pp. 215–216, give the mapping property and module correspondence. Appendix A, Proposition A.14, p. 644, evaluates tensor words. Chapter I, §3, pp. 34–35, constructs scalar extension and its bracket, writing the tensor factors in the opposite order. [Author edition](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**PBW [Paper].** The weakly increasing words from a totally ordered basis of $\mathfrak g$, including the empty word, form a basis of $U_k(\mathfrak g)$ in the classical theorem. For the complex case see Knapp, Theorem 3.8, printed p. 217, with proof through p. 221. Its linear independence and the resulting injectivity of $\iota$ are separate results. The argument here only needs generation by all words and the quotient property. [Author edition](https://www.math.stonybrook.edu/~aknapp/download/Beyond2-clickable.pdf)

**Archive proof [Lean, read].** In A2, `ExistsEnvelopingAlgHomUnitaryLieAlgebra.lean` builds the real linear map, uses `LinearMap.liftBaseChange`, checks brackets by tensor induction in both variables and applies `UniversalEnvelopingAlgebra.lift`. Its unitary specialization passes the actual bracket as the matrix commutator. The `Statement` file delegates to that proof. At the pinned Mathlib revision, `Rel` identifies $j([x,y])+j(y)j(x)$ with $j(x)j(y)$ through a generated ring congruence. In a ring this gives the same quotient as killing their differences: equality modulo a two-sided ideal is a ring congruence, and the class of zero of any ring congruence is a two-sided ideal. Indeed $s$ and $t$ are congruent exactly when $s-t$ is congruent to zero, by adding $-t$ or $t$. The generating pairs thus force the zero class to contain $I$, and congruence modulo $I$ already contains every generating pair. The least congruence has zero class $I$. Mathlib's `lift` is the equivalence of Lemma 2, and `lift_unique` and `hom_ext` express its uniqueness. [Pinned declarations and reading scope](../sources/SOURCES.md#ch09-enveloping-sources)

**Consumers [Lean, read].** In `ExistsSigmaList.lean`, the real-place map $X\mapsto\texttt{opInf}(R,\texttt{atPlace}(V,\tau,X))$ acts on `SmF`, the smooth function submodule. The three `opAt` lemmas supply additivity, real scaling and the commutator on that submodule. The call produces `envRep`, and `envRep_envOf` evaluates a finite sum of words as the corresponding sum of products of operators. The separate word-surjectivity theorem uses the same spanning argument to realize an arbitrary element by a finite coefficient family of words. In `ExistsPlaceRep.lean` the input is the matrix derivation `matDer` on `PolyE`. Its place action `placeRep` supplies the summands of `polyLie`, and another enveloping lift gives `polyRep`. These are local source readings. Kernel replay for these declarations and their declaration-level reachability from `Main` are [Open] in this reading. The differentiability and arithmetic inputs retain their cited scopes. The source record for the published [Chapter 12 Lie theorem companion](12-lie-theorem-solvable-lie-algebras.md) mentions the unitary archive statement as a boundary. Its proof concerns solvable Lie algebra weights and invariant flags. The tensor quotient and scalar extension are proved in the present chapter. [Chapter 12 source record](../sources/SOURCES.md#ch12-lie-theorem-sources)
