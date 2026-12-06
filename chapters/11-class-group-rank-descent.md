# Descending an $\ell$-rank bound from a cyclotomic field

*Companion to Chapter 11, §11.4.3. Living draft.*

## Motivation

A uniform class-group bound on the full cyclotomic fields $\mathbb Q(\zeta_{f\ell^m})$ is useful only if it controls the layers $K'=K(\zeta_{\ell^n})$ over the field of interest. Kronecker–Weber lets us put $K'$ inside a suitable full cyclotomic field $L$. A character of the class group of $K'$ then gives a Galois character that we can restrict to $L$. Some characters disappear on restriction. The degree $[L:K']$ bounds how many can disappear, and a bound for the class group of $L$ controls the characters that remain. [Kronecker–Weber companion](11-kronecker-weber.md) · [Chapter 11, the full cyclotomic bound](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound)

## Two calculations with finite groups

**Example 1 (a power quotient).** Write $C=C_{12}\times C_{18}\times C_5$ additively, with $C_j=\mathbb Z/j\mathbb Z$, and take $\ell=3$. The image $3C$ has order $4\cdot6\cdot5=120$, so $C/3C$ has order $9$. An element killed by $3$ has first coordinate $0,4,8$, second coordinate $0,6,12$, and third coordinate $0$. A character $C\to\mathbb F_3$ can send the first two generators independently to any element of $\mathbb F_3$ and must send the last one to zero. The quotient, torsion subgroup and character group each have cardinality $9$, and the $3$-rank is $2$.

**Example 2 (restriction to a nonnormal subgroup).** Take the dihedral group $\Gamma=\langle r,s\mid r^4=s^2=1,\ srs=r^{-1}\rangle$ of order $8$, and $U=\langle s\rangle$. Since $rsr^{-1}=r^2s$, the subgroup $U$ is nonnormal. A character $\Gamma\to\mathbb F_2$ can give $r$ and $s$ any two values $a,b\in\mathbb F_2$. All defining relations hold in the additive target. Restriction to $U$ retains $b$. Its kernel has two elements, its image has two elements, and there are four original characters. Here the kernel bound is $2\le[\Gamma:U]=4$. The four left cosets are available for counting even though they have no quotient group law induced from $\Gamma$.

## Power quotients and their characters

For a number field $F$, put $\mathrm{Cl}_F=\mathrm{Cl}(\mathcal O_F)$, the ordinary ideal class group. A class is a nonzero fractional ideal modulo principal fractional ideals. In the descent inequality the group on each side is $\mathrm{Cl}$: the power is taken **on ideal classes**.

For a finite abelian group $C$ written multiplicatively, let $p_j:C\to C$ send $c$ to $c^j$. Write $C^j=p_j(C)$ and $C[j]=\ker p_j$. These are precisely the archive's `powR C j` and `torK C j`. In particular, `powR (Cl F) l` is the range of `(powMonoidHom l : Cl F →* Cl F)`, with `Cl F` defined as `ClassGroup (𝓞 F)`. The index counts the cosets of this range. For prime $\ell$, we set
$$
d_\ell(C)=\dim_{\mathbb F_\ell}(C/C^\ell),\qquad X_\ell(C)=\operatorname{Hom}(C,\mathbb Z/\ell\mathbb Z).
$$
The target of a character is additive. Lean uses `Multiplicative (ZMod l)` to express the same map as a monoid homomorphism. [Source register](../sources/SOURCES.md#ch11-classrank-descent-sources)

**Lemma 1 (torsion, quotient and character counts).** For every $j\ge 0$ one has $[C:C^j]=|C[j]|$. For a prime $\ell$ one has
$$
[C:C^\ell]=|X_\ell(C)|=\ell^{d_\ell(C)}.
$$

**Proof.** The fibers of $p_j$ are cosets of $C[j]$, so $|C|=|C^j||C[j]|$. The quotient $V=C/C^\ell$ has exponent dividing $\ell$. With its operation written additively it is a vector space over $\mathbb F_\ell$ by repeated addition. Every character kills $C^\ell$ because $\chi(c^\ell)=\ell\chi(c)=0$, so it factors uniquely through $V$. Every additive map $V\to\mathbb F_\ell$ is linear, again by repeated addition. A basis of $d_\ell(C)$ elements gives $\ell^{d_\ell(C)}$ vectors and the same number of assignments of values to a basis by a linear functional. This proves both identities.

**Archive correspondence.** [Lean, read] `CardTors.lean:22–34` compares the index of the kernel with the cardinality of the range. Lines 35–58 factor through the power quotient and show it is killed by $\ell$. Lines 5–20 and 59–60 use the equality of the dimensions of a finite-dimensional space and its dual.

## Characters vanishing on a subgroup

**Lemma 2 (finite-index restriction kernel).** For a group $\Gamma$ and a subgroup $U$ of finite index, at most $[\Gamma:U]$ homomorphisms $\Gamma\to\mathbb F_\ell$ vanish on $U$, for any prime $\ell$.

**Proof.** Let $S$ be the vector space of these homomorphisms. Its members are constant on each left coset $gU$, so $S$ is finite by its injection into the functions on the finite coset set. Consider the evaluation map
$$
\operatorname{ev}:\Gamma\longrightarrow S^\vee,\qquad
\operatorname{ev}(g)(\chi)=\chi(g).
$$
Evaluation is additive under multiplication in $\Gamma$. Its image is an additive subgroup, hence an $\mathbb F_\ell$-subspace, because $\mathbb F_\ell$ is a prime field. If the image were proper, a nonzero linear functional on $S^\vee$ would vanish on it. Finite-dimensional biduality identifies this functional with some nonzero $\chi\in S$, but then $\chi(g)=0$ for every $g$. Thus evaluation is onto. It is constant on $gU$, so the coset set surjects onto $S^\vee$. We obtain $|S|=|S^\vee|\le[\Gamma:U]$. In fact $|S|$ divides $[\Gamma:U]$ since $U\subseteq\ker\operatorname{ev}$ and the indices multiply.

**Archive correspondence.** [Lean, read] `HomLe.lean:5–50` establishes coset constancy and builds the finite space. Lines 51–86 prove evaluation surjective via the bidual. Lines 87–97 conclude by comparing cardinalities. The divisibility observation follows additionally from the evaluation map.

## The class-field input

Fix a finite extension $K\subseteq L$ of number fields and choose $\Omega$ to be an algebraic closure of $L$. It is also an algebraic closure of $K$. Write $G_F=\operatorname{Gal}(\Omega/F)$ for $F=K,L$, with the Krull topology. Identify $G_L$ with the subgroup $U$ of $G_K$ fixing $L$ pointwise. This is an open subgroup with $[G_K:U]=[L:K]$. Indeed the left cosets correspond to $K$-embeddings $L\hookrightarrow\Omega$ by restriction, and their number is the separable degree. In the topology, pointwise stabilizers of finite subsets of $\Omega$ form a neighborhood basis, and a finite set spanning $L$ gives openness. The same basis gives the subspace topology on $U$ from $G_K$. [Lean, read] `GalEmbTop.lean:5–30,32–69` uses finite bases and the fixing-subgroup index. The corresponding subgroup and inclusion are `galOf` and `galEmb`.

Let $H_F$ be the **ordinary Hilbert class field** of $F$. The class-field theorem supplies a finite abelian extension $H_F/F$, maximal among the abelian extensions unramified at finite primes and split at real places. The Artin isomorphism sends classes to automorphisms of $H_F/F$. The map $a_F:G_F\to\mathrm{Cl}_F$ is restriction to $H_F$ followed by the **inverse** of that isomorphism, as in `artCl`. It is surjective, locally constant and trivial on finite inertia. A continuous character of $G_F$ into the discrete group $\mathbb F_\ell$ comes from $\mathrm{Cl}_F$ exactly when it vanishes on finite inertia and on all real complex conjugations. For the reverse implication its open kernel fixes a finite abelian extension, and the two local tests place that extension inside $H_F$. The factorization through $a_F$ is unique by surjectivity. [Milne, *Class Field Theory*, v4.03, Theorem 0.4, p. 4, and Example V.3.9, p. 159](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

The modulus-one companion proves the ordinary ideal quotient and follows the sign of a real idèle into the norm-kernel test used here. [Modulus one and real places](11-ray-class-modulus-one.md#hilbert-field-and-artin-consumers)

**The specialization of `pullOnto`.** [Lean, read] `KummerTheory/PullOnto.lean:11–57` proves an equality of character spaces for the whole fixing subgroup. At the call in `FW.desc` its lower and upper fields are $K,L$, its subgroup is $U=\mathrm{galOf}(K,L,\Omega)$, and the arguments are $N=1$ and $R=M=\mathbb F_\ell$. Both subgroup inequalities are reflexive. `ClDual L 1` then consists of all additive-valued class characters since there are no primes over $1$. `XDual 1 U` consists of the locally constant characters killing $U\cap I_A(K)$ for every finite inertia group $I_A(K)$ at a valuation ring $A$ of $\Omega$. The extra decomposition-group test asks for $|1|_A<1$ and is vacuous. Under $U\simeq G_L$, the absolute inertia at $A$ over $L$ is precisely the intersection with $U$: both definitions fix the valuation ring and act trivially on its residue field. Thus the image equality says that these characters on $U$ come from $\mathrm{Cl}_L$ under the real-place hypothesis. In the proof, `artKer` supplies the kernel inclusion after the open-kernel, inertia and real-place tests. The general $N$ proof also uses the Frobenius dictionary for the splitting conditions. [Chapter 11, Artin pullback](11-the-window-bound-vwin.md#114323-artin-pullback-preserves-unramified-split-and-equivariant-characters)

If $L$ is totally complex, the real-place test is empty. An automorphism fixing $L$ and realized as complex conjugation under an embedding of $\Omega$ into $\mathbb C$ would make the restriction of that embedding to $L$ real. For odd $\ell$ the same test is automatic for a different reason: any such automorphism has order at most two, and $\mathbb F_\ell$ has no nonzero element killed by $2$. The latter argument fails for $\ell=2$. The real field $\mathbb Q(\sqrt3)$ and its extension $\mathbb Q(\sqrt3,i)$ in the Artin pullback section give a binary character that kills finite inertia but is nonzero at real conjugation, so it belongs to the narrow class-field setting. For restriction of an **ordinary** class character, any real conjugation over $L$ also acts as real conjugation over $K$ and is already killed. This observation gives a direct class-field variant without the totally complex hypothesis. The source proof of `FW.desc` uses the totally complex branch of `pullOnto` for both parities.

## The class-group descent theorem

**Theorem 3 (class-group rank descent, `UpperTheory.V.FW.desc`).** [Lean, read over the named class-field inputs] Let $\ell$ be prime and $L/K$ a finite extension of number fields with $L$ totally complex. Then
$$
[\mathrm{Cl}_K:\mathrm{Cl}_K^\ell]
   \le [L:K]\,[\mathrm{Cl}_L:\mathrm{Cl}_L^\ell].
$$
Equivalently, $\ell^{d_\ell(\mathrm{Cl}_K)}\le [L:K]\ell^{d_\ell(\mathrm{Cl}_L)}$.

**Proof.** For $\varphi\in X_\ell(\mathrm{Cl}_K)$, define
$$
\Psi(\varphi)=(\varphi\circ a_K)|_U.
$$
This is restriction on the Galois side after precomposition with $a_K$. The map $\Psi$ is a homomorphism under pointwise addition, with its image a group of functions on $U$. By the properties of $a_K$, its image consists of locally constant characters vanishing on finite inertia over $L$. The extension $L/K$ itself may ramify. Vanishing is inherited from inertia over $K$ by intersecting with $U$.

The map from $\ker\Psi$ to the space in Lemma 2, given by $\varphi\mapsto\varphi\circ a_K$, is injective because $a_K$ is surjective. Hence
$$
|\ker\Psi|\le [G_K:U]=[L:K].
$$
This applies with $U$ nonnormal.

For $x\in\operatorname{im}\Psi$, the specialization of `pullOnto` gives a character $\theta_x:\mathrm{Cl}_L\to\mathbb F_\ell$ with $x=\theta_x\circ a_L$ on $U\simeq G_L$. If $\theta_x=\theta_y$, composing with $a_L$ gives $x=y$. Thus assigning the lifts is injective on the image. Surjectivity of $a_L$ even makes each lift unique. The resulting bound is
$$
|\operatorname{im}\Psi|\le |X_\ell(\mathrm{Cl}_L)|.
$$
The fibers of $\Psi$ are cosets of $\ker\Psi$. Multiplying the kernel and image bounds and applying Lemma 1 on each side gives the theorem.

**Archive correspondence.** [Lean, read] `CardClDualOne.lean:10–22` fixes the common closure and rewrites the two power indices as character counts. Lines 23–39 define $\Psi$ and verify membership in `XDual`. Lines 40–56 use `homLe` and surjectivity of $a_K$. Lines 57–92 choose the preimages in `ClDual` and check injectivity by comparing their pullbacks. Lines 93–94 multiply the bounds. The group-ring descent `FW.descZ` in `DescZRetr.lean:43–61` is used in the earlier finite independence argument of §11.4.3.1.

**Remark (when the degree factor is needed).** The kernel bound in the proof can be replaced by $1$ when $\ell\nmid[L:K]$, by the divisibility observation in Lemma 2. For general degrees, the following example attains the degree factor.

### Counterexample to omitting the degree factor

Take $\ell=2$, $K=\mathbb Q(\sqrt{-5})$ and $L=K(i)=\mathbb Q(i,\sqrt5)$. The ordinary Hilbert class field of $K$ is $L$ and $|\mathrm{Cl}_K|=2$. We use this classical computation. Because $L/K$ is unramified at finite primes and $D_K=-20$, the discriminant tower formula gives $|D_L|=400$. [Milne, *Class Field Theory*, Theorem 0.4 and the example after it, p. 4, and Example V.3.9, p. 159](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

To compute the upper class group, $L$ has degree $4$ and two complex places. The Minkowski bound is
$$
\frac{4!}{4^4}\left(\frac4\pi\right)^2\sqrt{400}
   =\frac{30}{\pi^2}<4.
$$
There is no prime of $L$ of norm $2$ or $3$. The algebraic integer $(1+\sqrt5)/2$ satisfies $X^2-X-1=0$, and the polynomial has no root in $\mathbb F_2$ or $\mathbb F_3$. An ideal of norm $2$ or $3$ would give such a root by reduction. Every class has an integral representative of norm $1$, $2$ or $3$ by the bound, so every class is principal. [Milne, *Algebraic Number Theory*, v3.08, Theorem 4.3, p. 70](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

The nonzero class character of $K$ becomes zero on $G_L$ because $L=H_K$. The kernel has two elements and the image has one. The index upstairs is $1$ while the index downstairs is $2=[L:K]\cdot1$.

## Applying descent in the cyclotomic tower

**Corollary 4 (the call in `FW.ferreroWashington`).** [Lean, read for the assembly] Fix a prime $\ell$ and an abelian number field $K/\mathbb Q$. With the inputs of `FW.embed` and `FW.cyc`, there is an integer $r\ge 0$, depending on $\ell,K$, such that for every $n\ge0$ and every $\{\ell^n\}$-cyclotomic extension $K'$ of $K$,
$$
[\mathrm{Cl}_{K'}:\mathrm{Cl}_{K'}^\ell]\le \ell^r.
$$

**Proof.** The order of choices is as follows.

1. From `FW.embed` choose $f,D$ once for $\ell,K$, with $f>1$ and $(f,\ell)=1$. The construction starts with a Kronecker–Weber embedding into conductor $N_{\mathrm{KW}}=\ell^e f_0$ and takes $f=f_0(\ell+1)$ and $D=f\ell^e$. The embedding statement allows a threshold to be supplied later. [Kronecker–Weber companion, Theorem 13](11-kronecker-weber.md)
2. For this $\ell,f$, `FW.cyc` chooses $B,n_0$ before any full layer is specified. Its quantifiers are $\exists B,n_0\ \forall m\ge n_0\ \forall L$ that are $\{f\ell^m\}$-cyclotomic over $\mathbb Q$. The output is that $L$ is totally complex and $[\mathrm{Cl}_L:\mathrm{Cl}_L^\ell]\le B$. Internally, `memZ` with $c=2f\ell+1$ produces a fixed power $N$ and $n_0\ge2$, with a group element $\gamma$ available for each $m\ge n_0$. The call to `ambCyc` produces a uniform ambiguity constant $B_F$. The returned $B$ is $\ell(B_F^N)^2$ for odd $\ell$ and $(2^{\varphi(4f)N}B_F^N)^2$ for $\ell=2$, where $\varphi$ is Euler's totient. The large-level inequalities also ensure $f\ell^m>2$, so a primitive root of that order cannot lie in a real embedding. [Chapter 11, Theorem 9 and its inputs](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound)
3. Now fix arbitrary $n\ge0$ and $K'/K$ of the indicated type. Feed the **same** $n_0$ to the embedding theorem. The actual choice in `EmbedDeg.lean:33–53` is $m=n+e+n_0$ and $L=K'(\zeta_{f\ell^m})$. It contains $K'$ and is $\{f\ell^m\}$-cyclotomic over $\mathbb Q$. The uniform degree bound is $[L:K']\le D\ell^{n_0}$. In particular, even for $n=0$ one asks `cyc` about the full layer $m=e+n_0\ge n_0$. No inequality $n\ge n_0$ is required on the original tower.
4. Apply `cyc` to $(m,L)$ using $m\ge n_0$, then Theorem 3 to $L/K'$. This gives
   $$
   [\mathrm{Cl}_{K'}:\mathrm{Cl}_{K'}^\ell]
     \le [L:K']\,[\mathrm{Cl}_L:\mathrm{Cl}_L^\ell]
     \le D\ell^{n_0}B.
   $$
   The natural number $r=D\ell^{n_0}B$ was available before fixing $n,K'$. For $\ell\ge2$ one has $r<\ell^r$: the base case is $0<1$, and $r<\ell^r$ implies $r+1\le\ell^r<\ell^{r+1}$. This converts the index bound to the displayed rank bound.

[Lean, read] `FerreroWashingtonIndex/FerreroWashington.lean:104–119` makes precisely these calls. Line 116 identifies the cardinality of the quotient by the range of `powMonoidHom l` with the power index by definitional equality. The published interface includes a root-of-unity premise on $K$ (a primitive fourth root at $\ell=2$, a primitive $\ell$-th root otherwise). Line 106 introduces that premise. The subsequent calls take no argument from it. [Published statement and source register](../sources/SOURCES.md#ch11-classrank-descent-sources)

## Notes on sources and scope

The classical context is Ferrero and Washington's vanishing theorem for $\mu_\ell$, and Sinnott's later $\Gamma$-transform proof (§4, pp. 279–282). This companion follows the archive's finite-layer character argument and uses the earlier chapters for the full cyclotomic estimate and the embedding. [Ferrero–Washington, *Annals of Mathematics* 109 (1979), pp. 377–395](https://annals.math.princeton.edu/1979/190-2/p05) · [Sinnott, *Inventiones Mathematicae* 75 (1984), pp. 273–282](https://gdz.sub.uni-goettingen.de/id/PPN356556735_0075?tify=%7B%22pages%22%3A%5B282%5D%7D)

The source readings here are fixed to the external A2 archive, joined tarball SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. The reading covers the stated finite counting, Galois inclusion, class-character factorization, and final assembly. It uses the Hilbert class-field Artin isomorphism, the deeper reciprocity and ramification supplies behind `artKer`, and the existing proofs feeding `cyc` and `embed` as imports. The tags record proof-body reading. Kernel replay and independent review are outside this reading. [Declaration-by-declaration source register](../sources/SOURCES.md#ch11-classrank-descent-sources)
