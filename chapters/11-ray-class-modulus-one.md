<a id="ch11-ray-class-modulus-one"></a>

# Modulus one, the ordinary class group, and real places

*Chapter 11 companion. Living draft. The cited production bodies have been read at the pinned source. Independent review of this companion and Lean kernel replay are pending.*

## Motivation and a first example

A prime ideal gives a class in an ideal quotient and an arithmetic Frobenius in an unramified abelian extension. Chapter 11 needs both meanings of this label. It also needs to know what happens to a real complex-conjugation element when a character of the ideal quotient is pulled back to the absolute Galois group. The answer depends on the infinite part of the modulus. A unit finite ideal can be paired either with the empty set of real places or with a nonempty set.

For a first example take $\mathbb Q$. The fractional ideal $(1/2)$ is allowed at modulus $1$, and its class is the identity because $1/2$ is an allowed principal generator. Even if we impose positivity at the one real place, every fractional ideal still has a positive generator, since $-1$ is a unit. In a field with two real embeddings, multiplying by $-1$ reverses both signs together. A generator with mixed signs can be made totally positive only if some unit has mixed signs too.

## Ideals and the two quotient maps

**Definitions.** Let $K$ be a number field, $R=\mathcal O_K$, and $I_K$ the multiplicative group of nonzero fractional ideals of $R$. Since $R$ is Dedekind, these are exactly the invertible fractional ideals. Write $(a)=aR$ for $a\in K^\times$, and $P_K=\{(a):a\in K^\times\}$. The ordinary class group is $\mathrm{Cl}(K)=I_K/P_K$. For a finite prime $\mathfrak p$ write $\operatorname{ord}_{\mathfrak p}(I)$ for its exponent in $I$ and normalize $\operatorname{ord}_{\mathfrak p}$ on $K_{\mathfrak p}$ by assigning value $1$ to a uniformizer.

A modulus is a pair $\mathfrak m=(\mathfrak m_0,S)$ with $\mathfrak m_0$ a nonzero integral ideal and $S$ a set of real places. For a real place $v$ write $\sigma_v:K\to\mathbb R$ for its real embedding. Put $n_{\mathfrak p}=\operatorname{ord}_{\mathfrak p}(\mathfrak m_0)$. The group $I(\mathfrak m)$ consists of the fractional ideals whose exponent is zero at each $\mathfrak p\mid\mathfrak m_0$. Its principal ray subgroup $P(\mathfrak m)$ consists of $(a)$ with
$$
a\in K^\times,\qquad
\operatorname{ord}_{\mathfrak p}(a-1)\ge n_{\mathfrak p}
\quad(\mathfrak p\mid\mathfrak m_0),\qquad
\sigma_v(a)>0\quad(v\in S),
$$
where the order of zero is $+\infty$. At a prime in the finite part, the congruence makes $a$ a local unit, so $(a)$ belongs to $I(\mathfrak m)$. The ray class group on the ideal side is $\mathrm{Cl}_{\mathfrak m}(K)=I(\mathfrak m)/P(\mathfrak m)$. Lean's $\mathfrak m.\mathrm{rayUnits}$ consists of the elements $a$ in this definition and sits in $K^\times$. Global integral units form the different group $R^\times$.

**Lemma 1 (ordinary classes at modulus one).** For $1=(R,\varnothing)$ there is a multiplicative equivalence
$$
\Phi:\mathrm{Cl}_1(K)\longrightarrow\mathrm{Cl}(K)
$$
sending the ray class of each nonzero prime ideal to its ordinary ideal class.

**Proof.** For any proper prime $\mathfrak p$, divisibility $\mathfrak p\mid R$ would imply $R\subseteq\mathfrak p$. Hence $I(1)$ includes every $I\in I_K$. Both restrictions on $a$ are vacuous, so the map $a\mapsto(a)$ has the same range on the ray side as on the ordinary side. The principal ideals form a subgroup because $(ab)=(a)(b)$ and $(a)^{-1}=(a^{-1})$. Equality $(a)=(b)$ holds exactly when $a/b\in R^\times$, since equality gives both $a/b$ and $b/a$ in $R$.

Write $[I]_1$ for the class of $I$ equipped with its vacuous coprimality condition and $[I]$ for its ordinary class. Define
$$
\Phi([I]_1)=[I],\qquad \Psi([J])=[J]_1.
$$
If $[I]_1=[I']_1$, then $I'I^{-1}=(a)$ for an allowed ray generator, and it is principal in the ordinary sense. If $[J]=[J']$, then $J'J^{-1}=(b)$ with $b\in K^\times$, and this very $b$ satisfies both modulus-one conditions. These checks make the maps independent of their representatives. Both preserve products since they keep the underlying ideals. Their composites return the original representative class in each direction. Both maps keep the prime $\mathfrak p$ as the same underlying ideal, giving the claimed label.

The homomorphism before quotienting is $I(1)\to\mathrm{Cl}(K)$, $I\mapsto[I]$. Its kernel is $P(1)$ by the same generator test. Surjectivity follows by lifting any fractional representative. One may also take an integral representative $dI$ after clearing denominators by a nonzero $d\in R$, since $dI=(d)I$. $\square$

**Remark (the Lean construction).** [Lean, read] In the archive's `TrivialModulus.lean:119–173`, `one` packages the top ideal and the empty real set. `not_dvd_one_ideal` supplies the vacuous prime test to `coprimeIdeals_one`. `idelesOneMod_one` makes `rayUnits_one` the pullback of the whole idèle group. `toClassGroup` composes the subtype inclusion with `ClassGroup.mk`, while `toClassGroup_surjective` lifts an integral representative using `mk0_surjective` and compares the two representatives using `mk_mk0`. The kernel proof transports the Mathlib quotient from its canonical fraction ring to $K$ and compares the two existential assertions about a principal generator. `classGroupEquiv` first rewrites the quotient subgroup using the kernel equality and then uses the surjective quotient-by-kernel equivalence. The forward representative formula `classGroupEquiv_mk` is reflexive. The prime formula unfolds `primeClass` and identifies its fractional prime with `FractionalIdeal.mk0` of the integral prime.

## Idèles and the narrow quotient

**Definitions.** Write $J_K=\mathbb A_K^\times$ for the idèles, the product of $K_v^\times$ at all infinite places and the restricted product at finite places with respect to $\mathcal O_{\mathfrak p}^\times$. Write $C_K=J_K/K^\times$ for their quotient by diagonal elements and $q:J_K\to C_K$ for the projection. The standard open subgroup is
$$
U=\prod_{\mathfrak p}\mathcal O_{\mathfrak p}^\times
   \times\prod_{v\ \mathrm{real}}\mathbb R^\times
   \times\prod_{v\ \mathrm{complex}}\mathbb C^\times.
$$
Its finite coordinates and their inverses are integral. Its infinite coordinates can be arbitrary nonzero elements. At finite places let level zero mean $\mathcal O_{\mathfrak p}^\times$ and level $n\ge1$ mean $1+\mathfrak p^n\mathcal O_{\mathfrak p}$. The subgroup $U_{\mathfrak m}$ has level $n_{\mathfrak p}$ at each finite place and positive components at the real places of $S$, with the remaining infinite factors unrestricted.

**Lemma 2 (where the real signs go).** At $\mathfrak m=(R,S)$ let $K_S^+=\{a\in K^\times:\sigma_v(a)>0\text{ for }v\in S\}$ and $P_S=\{(a):a\in K_S^+\}$. Then
$$
J_K/(K^\times U_{\mathfrak m})\ \simeq\ I_K/P_S .
$$
For $S=\varnothing$ this is $\mathrm{Cl}(K)$. For the set $S$ of all real places it is the narrow class group $\mathrm{Cl}^+(K)$.

**Proof.** The map
$$
x\longmapsto \left(\prod_{\mathfrak p}\mathfrak p^{\operatorname{ord}_{\mathfrak p}(x_{\mathfrak p})},
                   (\operatorname{sgn}x_v)_{v\in S}\right)
$$
has kernel $U_{\mathfrak m}$. The ideal product is finite because $x$ is an idèle. Uniformizer powers on the finite support and chosen signs at $S$ show surjectivity onto $I_K\times\{\pm1\}^S$. Every sign vector is realized by an element of $K^\times$: choose a primitive element $\theta$ of $K$, interpolate a real polynomial with the desired values at the distinct real numbers $v(\theta)$ for $v\in S$, then approximate its coefficients by rationals closely enough to preserve the signs. For $S=\varnothing$ one can use $1$.

For an idèle $x$ with ideal component $I(x)$, choose $a\in K^\times$ with the sign vector of $x$ and send $x$ to $[I(x)(a)^{-1}]$ in $I_K/P_S$. Another $a$ changes the result by the principal ideal of a quotient of two elements with matching signs. Multiplying $x$ by a diagonal $b$ allows the new choice $ba$, leaving the resulting ideal unchanged. Multiplying by $U_{\mathfrak m}$ preserves the ideal and signs. This yields a homomorphism on the idèle quotient, since the product of two choices is a valid choice for the product.

In the opposite direction, choose for $I$ an idèle with ideal component $I$ and signs all positive at $S$. Two such choices differ by $U_{\mathfrak m}$. Replacing $I$ by $I(b)$ for $b\in K_S^+$ lets us multiply its chosen idèle by the diagonal $b$. Thus the class of the idèle depends only on $[I]$. Multiplication of representatives shows that this map is a homomorphism. The first map applied to this chosen idèle returns $[I]$ by taking $a=1$. For an arbitrary $x$, the idèle $xa^{-1}$ meets the positive-sign prescription for $I(x)(a)^{-1}$, and has the same quotient class as $x$. This proves both inverse identities. $\square$

**Remark (the standard subgroup in the archive).** [Lean, read] `idelesOneMod` tests the finite levels only at primes dividing the modulus and tests positivity only at the specified real places. `congruenceSubgroup_eq_inf` intersects it with the standard subgroup. In the reverse inclusion the missing finite tests are supplied by level zero. At $1$ the first subgroup is the whole group, giving `congruenceSubgroup_one`. At $(R,S)$ it is the sign subgroup, so intersecting it with $U$ gives $U_{\mathfrak m}$. In particular the single-place idèle with $-1$ at a real $v$ and $1$ everywhere else belongs to $U$. Its image in the narrow quotient may survive because it fails positivity at $v$.

The map $\mathrm{Cl}^+(K)\to\mathrm{Cl}(K)$ forgets positivity and has kernel $P_K/P_S$ for $S$ the full real set. This kernel is $\{\pm1\}^S/\operatorname{sgn}(R^\times)$. Indeed $a\mapsto[(a)]$ is onto $P_K/P_S$ and an element maps to the identity precisely if $(a)=(b)$ for a totally positive $b$. This is equivalent to the sign vector of $a$ being the sign vector of a unit. The sign realization in the proof gives every coset. This also explains the effect of forgetting a subset of the sign conditions. [Milne, *Class Field Theory*, V, Example 1.8](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

## The local symbols and the Hilbert class field

**Lemma 3 (real-place test).** [Lean, read] Let $L/K$ be a finite abelian extension. The infinite local symbol $\operatorname{rec}_{L/K,v}:K_v^\times\to\mathrm{Gal}(L/K)$ is trivial exactly when $v$ is unramified in $L$. At a real place this means every place above $v$ is real.

**Proof.** The symbol at a complex base place is the homomorphism with constant value $1$. Every place above a complex place is complex and the completions upstairs and downstairs are both $\mathbb C$, so the place is unramified. At a real $v$, choose a complex embedding $w$ of $L$ over the real embedding $v$. The image of $L$ under $w$ is preserved by complex conjugation by normality over $K$. Conjugation pulls back to $c_w\in\mathrm{Gal}(L/K)$ with $c_w^2=1$. It is the identity for a real image and is nonidentity for a complex image, by applying it to an element with nonreal image. Changing $w$ to its complex conjugate gives the same $c_w$. Changing to another embedding over $v$ conjugates $c_w$ by a Galois element, which leaves it unchanged because the group is abelian.

On the completion at a real $v$, the map is $x\mapsto 1$ for $x>0$ and $x\mapsto c_w$ for $x<0$. The sign of a product and $c_w^2=1$ prove multiplicativity, including the product of two negatives. If the symbol is trivial, evaluation at $-1$ forces $c_w=1$ for every $w$, and hence every $w$ is real. Conversely a real place above $v$ has $c_w=1$, so if all places above $v$ are real the whole formula is trivial. At a real place that stays real the extension of completions is $\mathbb R/\mathbb R$, with trivial decomposition group. $\square$

**Archive correspondence.** [Lean, read] `InfiniteNormIndex/LocalSymbol.lean:25–39` checks the four sign pairs for `realSignHom`. In `NormResidueSymbol/Infinite.lean:18–118,153–170`, `conjOfEmbedding` selects the unique conjugating automorphism when it exists and defaults to the identity. The proofs give independence of the representative embedding and of the place over $v$, using the Galois action and commutativity. `infiniteLocalSymbol` composes the real sign homomorphism with the completion embedding on units, using the constant identity on the nonreal branch. In `TrivialModulus.lean:38–66` the forward real implication tests $-1$ at any candidate ramified place, the reverse chooses a place above $v$, and the complex case uses the complex base place criterion.

**Class field inputs.** Use ray class field existence (with the order-reversing norm subgroup correspondence), global reciprocity in the form $\ker(\operatorname{rec}_{L/K})=N_{L/K}C_L$, and the arithmetic Frobenius convention for the local and ray Artin maps. The global map on $C_K$ is given on idèles by the product of the local symbols. At a finite place the image of $\mathcal O_{\mathfrak p}^\times$ under local reciprocity is the inertia group. Equivalently, the local symbol kills all units exactly when the ramification index is one. These are the class field inputs below. [Milne, *Class Field Theory*, I and V](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

<a id="hilbert-field-and-artin-consumers"></a>

**Proposition 4 (the two triviality tests at modulus one).** With these inputs, let $H=K_1$ be the ray class field of $1$. Then $N_{H/K}C_H=q(U)$, $H/K$ is unramified at every finite place, and every real place splits in $H$. Conversely any finite abelian extension with both properties lies in $H$. The ordinary Artin isomorphism for $H/K$ is
$$
\mathrm{Cl}(K)\xrightarrow{\ \Psi\ }\mathrm{Cl}_1(K)
   \xrightarrow{\ \operatorname{Art}_1\ }\mathrm{Gal}(H/K),
\qquad
[\mathfrak p]\longmapsto\operatorname{Frob}_{\mathfrak p}^{\mathrm{arith}}.
$$
**How the existing proof uses the lemmas.** The ray class field norm subgroup is $q(U_1)=q(U)$ by the congruence subgroup calculation. Insert a local finite unit in its coordinate and put $1$ elsewhere. This idèle belongs to $U$ and maps to the identity by the norm-kernel theorem. The local unit image is therefore trivial, which is the finite inertia statement. This is the branch implemented by `ramificationIdx_rayClassField_eq_one`, since every finite prime is outside the finite modulus. At any infinite place insert an arbitrary local nonzero element alone. It belongs to $U$ for the same norm-kernel argument, and its image is precisely the infinite local symbol. Lemma 3 gives the real splitting statement. In particular the real argument tests the negative component as well as the positive one.

Conversely, suppose $L/K$ is finite abelian, unramified at every finite place, and split at the real places. Each finite unit component of any $x\in U$ maps to the identity under its local symbol. Every infinite component maps to the identity by Lemma 3. The product formula gives $\operatorname{rec}_{L/K}(q(x))=1$. Hence $N_{H/K}C_H=q(U)\subseteq N_{L/K}C_L$ and the order-reversing norm correspondence gives $L\subseteq H$. Unramifiedness also descends in a tower. At finite places this follows by multiplying ramification indices and choosing a prime above a given prime of the intermediate field. At real places extend an embedding of the intermediate field to the upper field. If this upper embedding is real, so is its restriction. Finally every finite prime has a ray class at $1$. By Lemma 1 the inverse $\Psi$ sends its ordinary class to that ray class. The ray Artin map then gives arithmetic Frobenius, which acts on the residue field by raising to $|\mathcal O_K/\mathfrak p|$. $\square$

**Reading the existing consumers.** The norm subgroup identity is `HilbertClassField.lean:25–29`. Its two branches at lines 31–47 use the finite ramification supply and the norm-kernel argument on a single infinite component, respectively. Lines 49–67 use descent and the product of trivial local symbols. Lines 69–81 compose the inverse of `Modulus.classGroupEquiv` with ray Artin and use the prime formula. At `TrivialModulus.lean:68–85`, the converse uses a place over the finite prime to invoke the unit-kernel supply, and uses `infiniteLocalSymbol_eq_one_iff` for every infinite projection. Lines 93–111 perform descent by contracting an upper place and using the finite descent theorem. The general ray-field construction from global reciprocity and existence is proved in the companion. [Ray class fields from norm subgroups](11-ray-class-fields-from-norm-subgroups.md)

In [Chapter 11, §11.4.3.23](11-the-window-bound-vwin.md#114323-artin-pullback-preserves-unramified-split-and-equivariant-characters), `artCl` is restriction to $H$ followed by the inverse of the displayed isomorphism. The finite inertia and real conjugation tests in `ArtIne.lean:18–62,64–74` enter separately: inertia restricts trivially by finite unramifiedness, and conjugation fixes the real image of $H$. In the reverse direction, `ArtKer.lean:61–109` uses the two tests on an open normal kernel to put its finite abelian fixed field inside $H$, so the character descends through the ordinary Artin quotient. The [class-rank descent companion](11-class-group-rank-descent.md) uses that same quotient. There $N=1$ also clears the additional test requiring splitting at primes dividing $(N)$. It leaves the real-conjugation requirement of the ordinary quotient in force.

## Hand calculation A: the two classes of $\mathbb Q(\sqrt3)$ with signs

For both hand calculations the radicand $d$ is squarefree and $d\equiv3\pmod4$. If $\alpha=a+b\sqrt d$ is integral, its trace $A=2a$ and norm are integers. Thus $d(2b)^2=A^2-4N_{K/\mathbb Q}(\alpha)$ is an integer. If $2b$ had denominator $m>1$ in lowest terms, then $m^2$ would divide the squarefree $d$. Hence $B=2b$ is an integer. The condition $A^2-dB^2\equiv0\pmod4$ forces $B$ even because a square is never $3\bmod4$, and then forces $A$ even. Conversely all elements of $\mathbb Z[\sqrt d]$ are integral. The basis $1,\sqrt d$ has trace-pairing matrix $\left(\begin{smallmatrix}2&0\\0&2d\end{smallmatrix}\right)$ and discriminant $4d$.

Put $s=\sqrt3$, so $D=12$. We use Minkowski's ideal-class bound. In degree $n$, with $r_2$ complex places and discriminant $D$, each ordinary class has an integral ideal of norm at most $(4/\pi)^{r_2}(n!/n^n)\sqrt{|D|}$. Here it is $\sqrt3<2$, so a representative must have norm $1$ and be the whole ring. Thus $\mathrm{Cl}(K)=1$.

On the basis $1,s$, multiplication by $a+bs$ has determinant $a^2-3b^2$. The absolute determinant is the index of the principal integral ideal. In particular a unit has norm $1$ or $-1$. The second case would give $a^2\equiv-1\pmod3$, whose residue $2$ is neither of the squares $0,1$. Every unit has equal signs at the two embeddings, and $1,-1$ realize both equal-sign pairs. The elements $1,-1,s,-s$ realize all four pairs in $K^\times$. The sign quotient is therefore
$$
\mathrm{Cl}^+(K)\simeq
\{\pm1\}^2/\{(1,1),(-1,-1)\}\simeq C_2 .
$$
The ideal $(s)$ has norm $3$ and is prime because $R/(s)\simeq\mathbb F_3$. Each of its generators is $s$ times a unit. They have mixed signs, so this ideal gives the nontrivial narrow class. The idèle with $-1$ at the embedding $s\mapsto-s$ and $1$ elsewhere gives the same narrow class by Lemma 2, using $a=s$ and $[(s)^{-1}]=[(s)]$. Indeed $(s)^2=(3)$ has a totally positive generator. This verifies the order directly. The ordinary projection sends the class of $(s)$ to the identity. [Milne, *Algebraic Number Theory*, Theorem 4.3](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

**Control with the real-place test removed.** As in the pullback chapter, take $E=K(i)=K(\zeta_3)$, with $\zeta_3=(-1+is)/2$. The extension has degree two. At every finite prime away from $3$, the integral generator $\zeta_3$ has polynomial discriminant $-3$, a unit there. At the primes over $3$, the generator $i$ has polynomial discriminant $-4$, a unit there. The local relative discriminant divides the discriminant of each full-rank order, so $E/K$ is unramified at all finite primes. At either real embedding $i$ becomes nonreal and complex conjugation is the nontrivial automorphism. Therefore the nontrivial character to $\mathbb Z/2\mathbb Z$ of $\mathrm{Gal}(E/K)$ passes every finite inertia test and fails both real tests. It cannot descend to $\mathrm{Cl}(K)=1$. Under the class field inputs it is a narrow class character: the subgroup with both real coordinates positive lies in its reciprocity kernel and the narrow quotient has order two. At $(s)$ the polynomial $X^2+1$ is irreducible in $\mathbb F_3[X]$, and $i^3=-i$ there, giving the nontrivial arithmetic Frobenius on the narrow generator. On the ideal side, deleting the positivity requirement kills precisely the mixed-sign class computed above.

## Hand calculation B: the two Artin labels over $\mathbb Q(\sqrt{-5})$

Put $t=\sqrt{-5}$, so $D=-20$. For $a+bt$ the multiplication determinant is $a^2+5b^2$, the norm of its principal integral ideal when the generator is nonzero. Minkowski's bound is $4\sqrt5/\pi<3$, so each ordinary class has a representative of norm $1$ or $2$. Any ideal of norm $2$ has quotient $\mathbb F_2$, where $t^2+5$ reduces to $(t+1)^2$. Thus the only candidate is $\mathfrak p=(2,1+t)$, which has that quotient. No principal ideal has norm $2$: if $b\ne0$, the norm is at least $5$, and otherwise it is a square. An integral principal fractional ideal has an integral generator because that generator belongs to the ideal. The ideal $\mathfrak p^2$ is contained in $(2)$ since its generators $4$, $2(1+t)$, $(1+t)^2=-4+2t$ all lie there. Both ideals have norm $4$ by multiplicativity and the determinant for the principal ideal $(2)$, so $\mathfrak p^2=(2)$. This gives precisely $\mathrm{Cl}(K)=\{1,[\mathfrak p]\}\simeq C_2$. There are no real places, so the narrow quotient is the same.

To identify the field, take $H'=K(i)=\mathbb Q(i,\sqrt5)$ of degree two over $K$. The element $i$ is absent from $K$ since the quadratic fields $\mathbb Q(i)$ and $\mathbb Q(t)$ are distinct. Away from primes over $2$, the polynomial $X^2+1$ for $i$ has unit discriminant. At primes over $2$ use $u=(1+\sqrt5)/2$, an integral generator with polynomial $X^2-X-1$ of discriminant $5$. Its discriminant is a unit there, so $H'/K$ is unramified at every finite prime. There is no real-place test. Proposition 4 places $H'$ in $H$, and the Artin isomorphism gives $[H:K]=2$. Hence $H'=H$. [Milne, *Class Field Theory*, Theorem 0.4 and V, Example 3.9](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

At $\mathfrak p$ the polynomial of $u$ reduces to $X^2+X+1$ in $\mathbb F_2[X]$, which has no root. Its degree is two, so the residue field above $\mathfrak p$ is $\mathbb F_4$. The nontrivial automorphism $\sigma$ of $H/K$ sends $i$ to $-i$ and $\sqrt5=t/i$ to $-\sqrt5$, so $\sigma(u)=1-u$. In the residue field $\bar u^2=1+\bar u=1-\bar u$, verifying $\operatorname{Frob}^{\mathrm{arith}}_{\mathfrak p}=\sigma$. For a prime carrying the other label use $\mathfrak q=(t)$, of norm $5$ with quotient $\mathbb F_5$. Here $X^2+1$ has the distinct roots $2,-2$ in $\mathbb F_5$, hence it splits in the completion by Hensel lifting and $\mathfrak q$ splits in $H$. Its Frobenius is the identity, as required by $[\mathfrak q]=1$. The two prime labels, and the multiplicative rule sending $[\mathfrak p]^2$ to $\sigma^2=1$, now agree both by calculation and by the quotient map.

## Reading boundary

The [source register](../sources/SOURCES.md#ch11-modulus-one-sources) records the declaration-level readings and the fixed archive hash. The two quotient proofs and the hand calculations are the book's exposition of classical mathematics. Ray class field existence, global reciprocity, and the finite local norm and inertia theorems are named inputs. The Hilbert class field assembly and Artin pullback are used at their previous reading scope.
