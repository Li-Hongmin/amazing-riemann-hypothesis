# Local stabilizers and conjugate roots

**[Expository]** for the classical proofs and calculations in this companion. **[Lean, read]** for the specified A2 proof bodies. The reading boundary and the community inputs are recorded in the [source register](../sources/SOURCES.md#ch06-local-stabilizers-sources).

## Motivation

A global automorphism sends a primitive element to one of its rational conjugates. At a prime $\ell$, a chosen embedding selects one factor of the rational minimal polynomial over $\mathbb Q_\ell$. Which conjugates belong to that factor? The answer identifies the global automorphisms that act on the completion at the chosen prime. The proof below detects that factor using only a strict norm inequality on global integers and approximation by rational polynomials. This is the finite input to the [cyclotomic inertia companion](11-infinite-cyclotomic-inertia.md).

## Three places for the same generator

Use $E=\mathbb Q(i)$ and $i^2=-1$ throughout. The global group is $\{1,\kappa\}$, where $\kappa(i)=-i$. Its ring of integers is $\mathbb Z[i]$. Indeed, for an integral element $a+bi$ with $a,b\in\mathbb Q$, the traces of $a+bi$ and $i(a+bi)$ give $2a,2b\in\mathbb Z$. The integral norm $a^2+b^2$ then forces both $2a$ and $2b$ even by the squares modulo $4$. Conversely $i$ is integral. The rational minimal polynomial of $i$ is $X^2+1$.

**Split at $5$.** Modulo $5$ the roots are $2$ and $-2$, and the derivative $2X$ is a unit at each. Hensel's lemma gives a unique $u\in\mathbb Z_5$ with $u^2=-1$ and $u\equiv2\pmod5$, and the other lift is $-u$. Evaluation modulo $5$ identifies the two residue fields with $\mathbb F_5$ through $i\mapsto 2$ and $i\mapsto-2$. Their kernels are
$$
P_+=(5,i-2),\qquad P_-=(5,i+2).
$$
They are comaximal, and the factorization of $X^2+1$ modulo $5$ gives $(5)=P_+P_-$. Choose $c_+:i\mapsto u$ into $\overline{\mathbb Q}_5$. Reduction of $a+bi$ gives $a+2b$, so $c_+$ selects $P_+$. The completion in this embedding is $\mathbb Q_5$, since $c_+(E)\subseteq\mathbb Q_5$ contains the dense subfield $\mathbb Q$. Equally, $c_-:i\mapsto-u$ selects $P_-$ and realizes its completion as $\mathbb Q_5$ by a different map on $E$.

Conjugation interchanges $P_+$ and $P_-$, so $D_{P_+}=D_{P_-}=\{1\}$. The local minimal polynomial for $c_+(i)$ is $X-u$, and
$$
(X-u)(c_+(\kappa i))=-2u\ne0.
$$
There is an explicit norm witness. The product $(u-2)(u+2)=-5$ and $u+2\equiv4\pmod5$ give $|c_+(i-2)|_5=1/5$. But $|c_+(\kappa(i-2))|_5=|-u-2|_5=1$. Therefore $\kappa$ acts between the two marked completions. In the coordinates $c_+$ and $c_-$, the isomorphism from the first completion to the second is the identity on $\mathbb Q_5$, because $c_-\circ\kappa=c_+$. Neither completion has a nonidentity $\mathbb Q_5$-automorphism. [Hensel lifting in Chapter 6](06-stepanovs-method-and-multiplicity.md#64171-from-adic-completeness-to-a-local-norm-solution)

**Inert at $3$.** The only squares modulo $3$ are $0$ and $1$, so $X^2+1$ is irreducible over $\mathbb F_3$. Hence $P_3=(3)$ is the unique prime over $3$, with residue field $\mathbb F_3[t]/(t^2+1)$ of order $9$. Over $\mathbb Q_3$ any root would be a unit and would reduce to a root modulo $3$. Thus $X^2+1$ is also irreducible over $\mathbb Q_3$. Choose a root $j_3$ in $\overline{\mathbb Q}_3$ and use $c_3:i\mapsto j_3$. Then $|j_3|_3=1$. If $a,b\in\mathbb Z$ are not both divisible by $3$, the integer $a^2+b^2$ is a unit at $3$. Each of $a+bj_3$ and $a-bj_3$ has absolute value at most $1$ and their product is $a^2+b^2$. Both absolute values are therefore $1$. Factoring out the common power of $3$ gives, for any $a,b\in\mathbb Q_3$,
$$
|a+bj_3|_3=\max(|a|_3,|b|_3).
$$
Indeed the same reduction calculation applies after scaling $a,b$ into $\mathbb Z_3$ with one a unit. The formula identifies $\mathbb Z_3[j_3]$ as the valuation ring, with maximal ideal $3\mathbb Z_3[j_3]$. It also shows that the closure of $c_3(E)$ is $\mathbb Q_3(j_3)$, by density of $\mathbb Q$ in each coordinate and completeness of the two-coordinate norm.

Both $1$ and $\kappa$ fix $P_3$. Their actions over $\mathbb Q_3$ are determined by $j_3\mapsto j_3$ and $j_3\mapsto-j_3$, the two roots of the local minimal polynomial $X^2+1$. The second induces $t\mapsto-t=t^3$ on the residue field, so it is arithmetic Frobenius and the inertia kernel is trivial. The uniformizer $3$ has ramification index $1$ and the two-dimensional residue field has residue degree $2$.

**Ramified at $2$.** Take $P_2=(1+i)$ and $\pi=1+i$. Since $\pi^2=2i$ and $i$ is a unit, $(2)=P_2^2$. The quotient by $P_2$ is $\mathbb F_2$ with $i\mapsto1$, so $P_2$ is prime and the factorization gives uniqueness. Choose $c_2:i\mapsto j_2$ with $j_2^2=-1$ in $\overline{\mathbb Q}_2$. Put $\varpi=1+j_2$. Then
$$
\varpi^2-2\varpi+2=0,\qquad |\varpi|_2=2^{-1/2}.
$$
The norm follows from $\varpi^2=2j_2$ and $|j_2|_2=1$. The shifted polynomial is Eisenstein at $2$, so the local minimal polynomial of $j_2$ is still $X^2+1$ and the local extension has degree $2$. For $a,b\in\mathbb Q_2$, the nonzero terms $a$ and $b\varpi$ have valuations in disjoint classes modulo $\mathbb Z$ (integers for $a$, half-integers for $b\varpi$). Thus $|a+b\varpi|_2=\max(|a|_2,|b|_2\,2^{-1/2})$. This gives the closure of $c_2(E)$ as $\mathbb Q_2(j_2)$, the valuation ring as $\mathbb Z_2[\varpi]$, and the maximal ideal as $(\varpi)$, since $\varpi^2=2j_2$ with $j_2$ a unit. Reduction sends $a+b\varpi$ to $a\bmod2$, giving residue degree $1$ and ramification index $2$. On $a+bi$ with $a,b\in\mathbb Z$, this reduction is $a+b\bmod2$, the kernel $P_2$.

Here $\kappa(1+i)=1-i=-i(1+i)$, so $D_{P_2}=\{1,\kappa\}$. The local conjugation sends $j_2$ to the distinct root $-j_2$. Their difference $2j_2$ has norm $1/2$, and both roots reduce to $1$ in $\mathbb F_2$. Conjugation acts trivially on the residue field, so the inertia group is all of $D_{P_2}$. [Eisenstein irreducibility](EISENSTEIN_IRREDUCIBILITY_AND_SHIFTED_POLYNOMIALS_TEXTBOOK_EN.md)

## The place selected by an embedding

Fix a prime $\ell$, a finite Galois extension $E/\mathbb Q$, and an embedding $c:E\hookrightarrow\Omega$, where $K=\mathbb Q_\ell$ and $\Omega=\overline K$ is an algebraic closure. Use the extension of the $\ell$-adic absolute value with $|\ell|=\ell^{-1}$. Write $A=\mathcal O_E$ and
$$
P=\{x\in A:|c(x)|<1\},\qquad
D_P=\{s\in\operatorname{Gal}(E/\mathbb Q):sP=P\}.
$$
The algebraic closure here is the object called `PadicAlgCl` in Mathlib. The completion associated to $c$ is the finite field $F_c=K(c(E))$ inside $\Omega$, with the norm induced by $\Omega$. We use the existing completion comparison for the identification $E_P\simeq F_c$. In particular, $c(E)$ is dense there. The finite-field calculation below describes the action on this specific copy. The general comparison and the definition of inertia are covered in the earlier companions. [Finite and absolute completion comparison](KRASNER_APPROXIMATION_AND_LOCAL_DECOMPOSITION_TEXTBOOK_EN.md#from-finite-completions-to-the-absolute-group-expository) · [Decomposition and inertia in Chapter 11](11-kronecker-weber.md#definitions-and-local-global-setup)

**Lemma 1 (integral elements and the selected prime).** For $x\in A$ we have $|c(x)|\le1$. The ideal $P$ is a nonzero prime of $A$ above $(\ell)$.

*Proof.* The image $c(x)$ satisfies a monic polynomial over $\mathbb Z$. If its norm exceeded $1$, the leading term evaluated there would have strictly larger norm than each lower term, since all integer coefficients have norm at most $1$. The ultrametric inequality rules out cancellation against a sum of terms of strictly smaller norm. In `norm_int_le` one regards the image as integral over the valuation ring and applies the valuation-ring integrality criterion. The norm bound makes $P$ closed under multiplication by $A$, and the ultrametric inequality makes it closed under addition. It contains $\ell$ and excludes $1$. If $|c(ab)|<1$, multiplicativity implies $|c(a)|<1$ or $|c(b)|<1$. The contraction to $\mathbb Z$ is proper and contains the maximal ideal $(\ell)$, so it equals $(\ell)$. In particular $d\in A\setminus P$ has $|c(d)|=1$. $\square$

**Lemma 2 (transfer of the strict test).** Suppose $c,c':E\hookrightarrow\Omega$ induce the same prime $P$ on $A$. For every $x\in E$,
$$
|c(x)|<1\quad\Longleftrightarrow\quad |c'(x)|<1.
$$

*Proof.* The case $x=0$ is immediate. For nonzero $x$, the DVR $A_P$ contains $x$ or $x^{-1}$. In the second case write $x^{-1}=t/d$ with $t\in A$ and $d\in A\setminus P$. If $|c(x)|<1$, the identity $x=d/t$ contradicts $|c(d)|=1$ and $|c(t)|\le1$. Thus in proving the forward implication one may use $x=t/d\in A_P$. Its norm is $|c(t)|$, so smallness says $t\in P$, which gives $|c'(x)|=|c'(t)|<1$. Swap $c$ and $c'$ for the reverse implication. In `exists_compare`, write $x=a/b$ and clear a denominator from the valuation-ring comparison. The two possible equations are $db=ta$ and $da=tb$, giving the two fractions above. This is the exact input to `lt_one_of_lt_one`. $\square$

**Remark.** The test for all $x\in E$ also determines the whole normalized norm. For $x\ne0$, apply it to $x^n/\ell^m$ for $n\ge1$ and $m\in\mathbb Z$. The test is $\log_\ell|c(x)|<-m/n$. These rational cuts determine the logarithm. In particular a prime stabilizer preserves the normalized norm of the chosen embedding.

## From the prime to a local conjugate

Fix $\alpha\in E$ and set $\beta=c(\alpha)$ and $g=\min_K(\beta)\in K[X]$, the monic minimal polynomial. If $s\in D_P$, the embedding $c'=c\circ s$ induces $P$ again, because $|c(sx)|<1$ on $A$ is equivalent to $sx\in P$, hence to $x\in P$.

**Lemma 3 (the norm test gives the local root).** For $s\in D_P$ we have $g(c(s\alpha))=0$. This implication holds for any $\alpha$.

*Proof.* Put $\gamma=c(s\alpha)$. For a polynomial $f=\sum_{k=0}^d a_k X^k\in K[X]$ and $\delta>0$, a single rational polynomial $G=\sum_{k=0}^d b_k X^k$ approximates its evaluations at both $\beta$ and $\gamma$ to within $\delta$. For each $k$ choose $b_k\in\mathbb Q$ so that
$$
|a_k-b_k|<\frac{\delta}{(d+1)(1+|\beta|^k+|\gamma|^k)}.
$$
Rational density and the triangle inequality give the simultaneous bound. The archive proves this using polynomial induction, splitting the error budget in the sum case.

If $g(\gamma)\ne0$, choose $m\ge0$ with $\delta=\ell^{-m}<|g(\gamma)|/2$. Apply the approximation with $f=g$. Since $g(\beta)=0$, we have $|G(\beta)|<\delta$. Set $x=G(\alpha)/\ell^m\in E$. Evaluation commutes with both rational embeddings, so $|c(x)|<1$. Lemma 2 gives $|c'(x)|<1$, hence $|G(\gamma)|<\delta$. It follows that
$$
|g(\gamma)|\le |G(\gamma)|+|G(\gamma)-g(\gamma)|<2\delta,
$$
contrary to the choice of $m$. The scale $\ell^{-m}$ is what lets one test arbitrary precision with the single threshold $1$. This is `root_of_stab`. $\square$

## From a local root to a global automorphism

From here take $\alpha$ primitive, so $E=\mathbb Q(\alpha)$. The forward direction of Lemma 3 and the existence part of Lemma 5 below have their own independent statements for general $\alpha$.

**Lemma 4 (equality on a generator and the converse).** Ring homomorphisms $f,h:E\to B$ into a characteristic-zero field that agree on $\alpha$ agree everywhere. If $s\in\operatorname{Gal}(E/\mathbb Q)$ satisfies $g(c(s\alpha))=0$, then $s\in D_P$.

*Proof.* Both maps fix the rational scalars in $B$. The irreducible polynomial $m=\min_{\mathbb Q}(\alpha)$ makes $\mathbb Q[X]/(m)$ a field and evaluation identifies it with $E$. Consequently each element is represented by a rational polynomial in $\alpha$, and equality follows by evaluating the same representative. The archive implements this by passing from field adjoin to algebra adjoin and applying extensionality.

For the converse, put $\gamma=c(s\alpha)$. The root condition on $g$ gives the $K$-isomorphism $K(\beta)\to K(\gamma)$ sending $\beta$ to $\gamma$, by evaluation from $K[X]/(g)$. Extend this isomorphism to a $K$-automorphism $\sigma$ of $\Omega$ by the usual algebraic-closure extension theorem. This is the root-extension input in `stab_of_root`. Now $\sigma\circ c$ and $c\circ s$ are maps on $E$ agreeing on $\alpha$, so they agree on every element of $E$. Moreover $\sigma$ preserves the norm. On each finite extension of $K$ this follows from uniqueness of the extension of the absolute value, and in A2 the corresponding spectral-norm equality follows from invariance of the minimal polynomial. Thus for every $x\in A$,
$$
sx\in P\quad\Longleftrightarrow\quad |c(sx)|<1
\quad\Longleftrightarrow\quad|\sigma c(x)|<1
\quad\Longleftrightarrow\quad x\in P .
$$
This proves $s^{-1}P=P$, hence $sP=P$. $\square$ [Specified-root extension in Chapter 6](06-stepanovs-method-and-multiplicity.md#normal-closure-from-conjugate-images) · [Milne, *Algebraic Number Theory*, Theorem 7.38](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Lemma 5 (recovering a global conjugate).** Every root $r\in\Omega$ of $g$ is $c(s\alpha)$ for some $s\in\operatorname{Gal}(E/\mathbb Q)$.

*Proof.* Injectivity of $c$ gives $\min_{\mathbb Q}(\beta)=m$. The polynomial $g$ divides $m$ after extension of coefficients to $K$, since the latter annihilates $\beta$. Therefore $r$ also annihilates $m$. Normality of $E/\mathbb Q$ splits $m$ into linear factors over $E$. Applying $c$ to that factorization shows $r=c(e)$ for a root $e\in E$ of $m$. Evaluation gives a $\mathbb Q$-isomorphism $\mathbb Q(\alpha)\to\mathbb Q(e)$, $\alpha\mapsto e$, which extends to a $\mathbb Q$-automorphism of $E$ by normality. If $\alpha$ is primitive, the evaluation map already gives the global automorphism since both subfields have degree $[E:\mathbb Q]$. The archive uses root extension on $E$, so the existence claim `exists_aut_of_root` also covers nonprimitive $\alpha$. With a primitive $\alpha$, Lemma 4 puts this automorphism in $D_P$ and gives uniqueness since $c$ is injective. $\square$

## The automorphisms of the chosen completion

**Theorem.** For primitive $\alpha$, $s\mapsto c(s\alpha)$ is a bijection from $D_P$ to the distinct roots of $g$ in $\Omega$. Each $s\in D_P$ induces a unique $K$-automorphism $\widehat s$ of $F_c$ with $\widehat s\circ c=c\circ s$. Every $K$-automorphism of $F_c$ arises in this way, and
$$
[F_c:K]=\deg g=|D_P|.
$$

*Proof.* Lemma 3 defines the map to the roots, Lemma 4 and injectivity of $c$ give injectivity, and Lemma 5 provides every root and Lemma 4 puts the resulting automorphism in $D_P$. Since $E=\mathbb Q[\alpha]$, we have $F_c=K(c(E))=K(\beta)$. The evaluation kernel $(g)$ gives a $K$-basis $1,\beta,\ldots,\beta^{\deg g-1}$. The characteristic is zero, so $g$ is separable, and there are exactly $\deg g$ roots in $\Omega$.

For $s\in D_P$, the root $c(s\alpha)$ lies in $c(E)\subset F_c$. Evaluation at that root gives a $K$-embedding $F_c\to F_c$ which is onto by finite dimension. Its value on $\beta$ determines the whole map. Equality with $c\circ s$ on $E$ follows by Lemma 4. Under the chosen identification with $E_P$, this also gives the unique continuous extension from the dense global image, since the extended norm is preserved. Conversely any $K$-automorphism of $F_c$ sends $\beta$ to a root of $g$. The root bijection gives its unique $s\in D_P$. Composing the equalities on $c(E)$ shows $\widehat{st}=\widehat s\,\widehat t$. This proves the group identification on the given completion. The field $F_c$ is Galois over $K$, since it contains all the roots of $g$ and is generated by one of them. $\square$

## What fails when the hypotheses are deleted

**Using the rational polynomial in place of the local factor.** At the fixed embedding $c_+$ over $5$, $c_+(\kappa i)=-u$ is a root of the rational minimal polynomial transported to $\mathbb Q_5[X]$. The local polynomial for $c_+(i)$ is $X-u$. The two norm values of $i-2$ in the split calculation show exactly where preservation of the chosen prime fails. At the new embedding $c_-=c_+\circ\kappa$, the local polynomial is $X+u$ and the selected prime is $P_-$. This change transports the entire embedding and its place. At $3$, sending $j_3$ to $-j_3$ changes the image of the generator while keeping $P_3$, because both values belong to the same local factor. At $2$ the two roots even have the same residue, so root conjugacy can occur inside inertia.

**Using a nonprimitive element for the converse.** Still at the split prime, use $\alpha=1$ and $s=\kappa$. The two embedded values agree and both satisfy $X-1$, while $sP_+=P_-$. The identity and $\kappa$ agree on the chosen element but differ on $i$. The converse and uniqueness require a generator of the entire global field.

## Reading the original call

The producer `UpperTheory.HF.loc_onto` starts with the embedding $J$ and selects $P$ by the strict norm test. Its construction at `locOnto.lean:13–67` uses `norm_int_le` for closure under multiplication by a global integer, then records the prime, the contraction and the defining norm condition.

- At lines 72–80 it applies `root_of_stab`, uses the irreducible monic local polynomial to identify the two local minimal polynomials, and obtains $\sigma\in\operatorname{Aut}_K(\Omega)$ from the normal orbit criterion. It extends $\sigma(J\alpha)=J(\tau\alpha)$ to all $x\in E$ with `ringHom_ext`.
- At lines 81–84, an existing $\sigma$ with the full equality supplies the local root by evaluation and gives prime stability via `stab_of_root`.
- At lines 85–90, starting with any $\sigma\in\operatorname{Aut}_K(\Omega)$ gives the local root $\sigma(J\alpha)$. The lemma `exists_aut_of_root` finds a global $s$ with that image. The equality again extends by `ringHom_ext`, so this yields the unique global restriction in the chosen coordinates. The global restriction lies in $D_P$ by the preceding equivalence. An ambient lift of a given $s$ is determined on $J(E)$ and on $K(J(E))$, with freedom possible beyond that field.
- The final clause at line 91 uses `finrank_adjoin_range_eq_card_stabilizer`. Its proof identifies the adjoin of the entire range with the simple adjoin, takes the degree of the local minimal polynomial, and counts the roots via the same stabilizer bijection as above.

At `locRoots.lean:68`, the caller chooses $E$ to be the rational cyclotomic field of conductor $M$. It keeps the prime and its lies-over data, the stabilizer equivalence and surjectivity of restriction. It discards the separate norm-test and dimension outputs. At lines 73–77 it restricts an ambient automorphism and tests the resulting exponent through the stabilizer. At lines 79–80 it lifts from the stabilizer and reads its action on the roots. The ensuing inertia argument is in the [Chapter 11 companion](11-infinite-cyclotomic-inertia.md#definitions-and-the-finite-layer).

The use of the DVR of a localized ring of integers, the spectral norm construction on the algebraic closure, and extension of algebraic embeddings through a normal field are inherited inputs. The [source register](../sources/SOURCES.md#ch06-local-stabilizers-sources) names the precise suppliers and gives their reading limits.
