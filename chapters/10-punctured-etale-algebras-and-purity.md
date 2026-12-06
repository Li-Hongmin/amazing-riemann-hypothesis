# Punctured étale algebras and local freeness

This companion to [Chapter 10](10-congruence-modules-to-sha.md) uses the
[regular sequences and Cohen–Macaulay companion](10-regular-sequences-and-cohen-macaulay-rings.md).
A finite algebra over a local ring may be étale everywhere away from the
closed point. What ensures that its underlying module has a basis at that
last point? Depth controls how the given algebra extends across the puncture.

## Two calculations

**The surface.** Let $k$ be any field, $R=k[[x,y]]$ and $A=R[t]/(t^2-t)$.
Every class has a unique representative $a+bt$. Evaluation at $0$ and $1$
sends it to $(a,a+b)$, with inverse $(u,v)\mapsto u+(v-u)t$. Thus $A$
is free of rank two over $R$, with basis $1,t$. It is split finite étale,
and the evaluation isomorphism persists at every prime. The element $x$
acts injectively on the two coordinates. On $A/xA=k[[y]]\times k[[y]]$,
the element $y$ does the same, with final quotient $k\times k$. The list
$x,y$ witnesses depth two.

**A slice of a threefold.** Set $C=k[[x,y,z]]$ and $D=C[t]/(t^2-t-z)$.
The monic relation gives the basis $1,t$. The derivative $2t-1$ has
square $1+4z$ in $D$, a unit in every characteristic. This gives finite
étaleness by the monic polynomial criterion. Now take $f=z$. Its class
is a basis vector of the cotangent space, and $C/(z)=k[[x,y]]$.
The quotient $D/zD$ is the split algebra of the first calculation.
On the two coefficient coordinates of $D$, the list $z,x,y$ acts
regularly, with final quotient $k[t]/(t^2-t)$. Cutting by $z$ leaves
the depth-two witnesses $x,y$. Conversely, lifting the reduced basis
gives $1,t$. A relation has both coefficients divisible by $z$.
Cancelling $z$ on $D$ and iterating puts both coefficients in every
power of $(z)$, where their power series expansions force them to vanish.

## The depth predicate and the puncture

Let $(R,\mathfrak m)$ be a Noetherian local ring. Set
$U_R=\operatorname{Spec}(R)\setminus\{\mathfrak m\}$ and
$A_{\mathfrak p}=R_{\mathfrak p}\otimes_R A$. For a commutative
$R$-algebra $A$ finite as an $R$-module, put

$$
E_R(A):\qquad
\text{for every prime }\mathfrak p\ne\mathfrak m,\quad
A_{\mathfrak p}\text{ is étale over }R_{\mathfrak p}.
$$

The test is over primes of the base. It expresses finite étaleness over
$U_R$. In particular, each tested module is finite flat over a local
ring and is therefore free.

**Definition [Lean, read].** The archive's `ModDepthGE` asks for a list
of length $n$ in $\mathfrak m$ that acts regularly on a module $M$.
Multiplication is injective on each preceding quotient and the final
quotient is nonzero, including for the empty list. We write this for
finite modules as $\operatorname{depth}_R M\ge n$. It is a condition on
the module over the base. The archive defines $\operatorname{PurityFree}(R)$
for a commutative local base as the proposition

$$
\text{for every finite commutative }R\text{-algebra }A,\qquad
(\operatorname{depth}_R A\ge2\ \text{ and }\ E_R(A))
\ \Longrightarrow\ A\text{ is free over }R.
$$

The depth notation here means the list predicate even in the definition's
generality. The algebra ranges over all commutative finite algebras,
including products. The conclusion is module freeness. The universal
quantifier will let us use the same induction hypothesis for two
different algebras on a slice.

## Regular scalars, the slice and basis lifting

**Lemma 1 (Positive depth gives regular scalars) [Lean, read].**
Let $R$ be regular local and $A$ finite over $R$, with depth at least one
and $E_R(A)$. Every nonzero $f\in R$ acts injectively on $A$.

**Proof.** A regular element in $\mathfrak m$ excludes $\mathfrak m$
from $\operatorname{Ass}_R(A)$. If $f$ were a zero divisor on $A$, it
would belong to an associated prime $\mathfrak p$. Choose $b\in A$
with annihilator $\mathfrak p$. Then $b/1\ne0$ in $A_{\mathfrak p}$,
because every scalar annihilating $b$ belongs to $\mathfrak p$.
But the nonzero element $f/1$ of the domain $R_{\mathfrak p}$ acts
injectively on the free module $A_{\mathfrak p}$. This contradicts
$f b=0$.

**Lemma 2 (Reduction by a parameter) [Lean, read].** For $f\in\mathfrak m$,
write $S=R/(f)$ and $A_0=A/fA$. If $A$ is finite and satisfies $E_R(A)$,
then $A_0$ is finite over $S$ and satisfies $E_S(A_0)$. If $f$ is also
$A$-regular, depth at least $n+1$ on $A$ gives depth at least $n$ on $A_0$.
If $R$ is regular and $f\in\mathfrak m\setminus\mathfrak m^2$, then
$S$ is regular local and $\dim S=\dim R-1$.

**Proof.** The extended ideal $(f)A$ has underlying $R$-submodule $fA$.
Module generators descend. For $\mathfrak q\in U_S$ its preimage
$\mathfrak p$ belongs to $U_R$ and
$(A_0)_{\mathfrak q}\cong S_{\mathfrak q}\otimes_{R_{\mathfrak p}}
A_{\mathfrak p}$. Étaleness follows by base change. The inherited
regular-sequence lemma gives the depth drop. Taking the remaining
witnesses modulo $(f)$ preserves the action and each successive
quotient. The regularity and dimension comparison for the base
quotient are the parameter lemma of the mother companion.
[Regular sequences and regular local quotients](10-regular-sequences-and-cohen-macaulay-rings.md)

**Lemma 3 (Basis lifting) [Lean, read].** Let $M$ be a finite module
over a Noetherian local ring $R$. If $f\in\mathfrak m$ acts injectively
on $M$ and $M/fM$ is free over $R/(f)$, then $M$ is free.

**Proof.** Lift a basis to a map $R^r\to M$, surjective by Nakayama.
Any element of its kernel $K$ lies in $fR^r$ by independence of the
reduced basis. If that element is $fv$, then $v\in K$ by cancellation
on $M$. Thus $K=fK$. Noetherianity makes $K$ finite, so Nakayama
gives $K=0$. Apply this to $A$ using the quotient identification
in Lemma 2.

## Completion comparison

**Lemma 4 [Lean, read].** If $\operatorname{PurityFree}$ holds for
all complete regular local rings of dimension $d$, it holds for
all regular local rings of dimension $d$.

**Proof.** Put $C=\widehat R$, the $\mathfrak m$-adic completion.
The completion facts give regularity, dimension $d$, faithful flatness,
and maximal ideal $\mathfrak m C$. For $A_C=C\otimes_R A$, the
depth-two list persists: flatness preserves the multiplication
injections, and faithfulness keeps the final quotient nonzero.
For $P\ne\mathfrak m C$ in $\operatorname{Spec}(C)$, its contraction
$\mathfrak p$ differs from $\mathfrak m$, since otherwise $P$ contains
$\mathfrak m C$. The tested localization is
$C_P\otimes_{R_{\mathfrak p}}A_{\mathfrak p}$, which is étale.
Apply $\operatorname{PurityFree}(C)$ to the finite algebra $A_C$.
Its freeness gives flatness, which descends by faithful flatness.
Finite flat modules over the Noetherian local base $R$ are free.

## Raising depth from two to three

Suppose $R$ is complete regular local of dimension $d\ge3$ and
$f\in\mathfrak m\setminus\mathfrak m^2$. Let $S=R/(f)$ have maximal
ideal $\mathfrak n$. Assume $\operatorname{PurityFree}(S)$, with its
quantifier over all finite $S$-algebras. The step uses the following
specific supplies.

- **Depth-two hull.** For regular local $S$ with $\dim S\ge2$, every
  finite $S$-algebra $F$ of depth at least one satisfying $E_S(F)$ admits
  an injection $i:F\to H$ of $S$-algebras. The algebra $H$ is finite,
  has depth at least two, satisfies $E_S(H)$, and $\mathfrak n^k H
  \subseteq i(F)$ for one $k\ge0$. The producer places $H$ inside
  $\operatorname{Frac}(S)\otimes_S F$: an element belongs to $H$
  if multiplication by some power of $\mathfrak n$ carries it into
  $F$. Finiteness, the integrality estimate behind it, and the
  no-socle test used for depth are inherited at their named interfaces.
- **Height-one test after freeness.** Over a Noetherian integrally
  closed domain that is not a field, a finite free algebra étale
  at every height-one prime of the base is étale. At each such
  prime its trace discriminant is a unit by reduction to the residue
  field. The principal ideal theorem puts every nonzero nonunit
  in a height-one prime. A nonzero nonunit exists in the base,
  so there is a prime at which even a putative zero discriminant
  can be tested. The resulting unit discriminant gives a trace-dual
  basis and the separability element used in the production proof.
- **Lifting the étale algebra.** Over a complete Noetherian local $R$,
  for $f\in\mathfrak m$, every finite étale $S$-algebra $H$ lifts to
  a finite free étale $R$-algebra $B$ with an $S$-algebra isomorphism
  $e:B/fB\to H$. The producer passes through the common residue field.
  The finite étale comparison and lifting of maps for Henselian rings
  are inherited.
- **Lifting a prescribed map.** Over a complete regular local $R$
  with $d\ge3$, for every nonzero $f\in\mathfrak m$, finite $A$ with
  $E_R(A)$, finite free $R$-algebra $B$, and $R$-algebra map
  $\phi:A\to B/fB$, there is an $R$-algebra map $\psi:A\to B$
  reducing to $\phi$. The producer builds compatible maps into
  $B/f^jB$. The transition kernels are square-zero. The depth of the
  quotients, the square-zero lifting theorem for punctured formally
  étale algebras and the adic completeness comparison are inherited.
- **Finite-length cokernel.** Over a Noetherian local domain $R$,
  let $A,B$ be finite $R$-algebras satisfying $E_R(A),E_R(B)$.
  If $\psi:A\to B$ is an injective $R$-algebra map and one nonzero
  scalar annihilates $B/\psi(A)$, then some power of $\mathfrak m$
  annihilates that cokernel. The producer compares traces after
  localization and uses the trace pairing to get surjectivity on the
  puncture. The trace and localization comparisons are inherited.

[Declaration and supplier locations](#source-line-dictionary)

**Lemma 5 (Depth three) [Lean, read].** In this setting, if $A$ is a
finite $R$-algebra of depth at least two satisfying $E_R(A)$, then its
depth is at least three, using the stated supplies.

**Proof.** The scalar $f$ is nonzero and $A$-regular by Lemma 1.
Lemma 2 gives depth at least one and $E_S(A_0)$. Apply the hull
supply to $A_0$ and obtain $i:A_0\to H$. The inductive property
$\operatorname{PurityFree}(S)$ makes $H$ free. Since $S$ is regular local
of dimension $d-1\ge2$, it is a normal domain and every height-one
prime belongs to $U_S$. The height-one test makes this finite free
$H$ étale. Lift $H$ to $B$, and lift the composite

$$
A\longrightarrow A_0\xrightarrow{i} H\xrightarrow{e^{-1}} B/fB
$$

to $\psi:A\to B$. Its reduction on $A_0$ is injective. Multiplication
by $f$ is injective on the free module $B$. If $\psi(a)=0$, then
$a=fa'$ by injectivity of the reduction, and cancellation in $B$
gives $\psi(a')=0$. Nakayama applied to the finite kernel gives
$\ker(\psi)=0$. If $fb=\psi(a)$, the same argument gives $a=fa'$
and $b=\psi(a')$. Thus $f$ acts injectively on $Q=B/\psi(A)$.

Now $Q/fQ\simeq H/i(A_0)$, so $\mathfrak m^kQ\subseteq fQ$ for the
single exponent supplied by the hull. Choose a nonmaximal prime
$\mathfrak p$ containing $f$, possible since $\dim S\ge2$. Some
$u\in\mathfrak m^k$ lies outside $\mathfrak p$. At $\mathfrak p$
the containment gives $Q_{\mathfrak p}=fQ_{\mathfrak p}$ and thus
$Q_{\mathfrak p}=0$ by Nakayama. A common denominator for a finite
set of generators of $Q$ gives $s\notin\mathfrak p$ with $sQ=0$.
The archive obtains this scalar by the determinant trick: multiplication
by $u$ carries $Q$ into $fQ$, so a monic relation evaluated at $u$
annihilates $Q$, with lower coefficients in $(f)$. Its value modulo
$\mathfrak p$ is a power of $u$ and is nonzero.

Apply the finite-length cokernel supply to $\psi$, using the étaleness
of $B$ to get $E_R(B)$. It gives $\mathfrak m^\ell Q=0$, then
$f^\ell Q=0$. Injectivity of $f$ on $Q$ yields $Q=0$. Hence
$\psi$ is an isomorphism and $A$ is finite free. The original depth
witness gives $A\ne0$. The first three entries of a regular generating
list for $\mathfrak m$ act regularly on the finite free module $A$,
giving the depth-three witness used by the next step.

This argument produces an isomorphism with an étale algebra in the
complete case of dimension at least three under all the displayed
hypotheses. The producer exports the depth bound to the induction. In the example
with $f=z$, the reduced algebra already has depth two, so it can serve
as its own hull. The lift $B=D$ and the identity comparison give $Q=0$.

## Local freeness by induction

**Theorem 6 (Conditional local freeness) [Lean, read].** With the supplies
in Lemma 5 and the inherited depth and completion facts, every regular
local ring $R$ satisfies $\operatorname{PurityFree}(R)$. In particular,
for each finite commutative $R$-algebra $A$, depth at least two over $R$
and $E_R(A)$ imply that $A$ is free over $R$.

**Proof.** Induct on $d=\dim R$. For $d\le2$ use the
depth-versus-embedding-dimension lemma: a finite module with a regular
list of length $n$ over a Noetherian local base of embedding dimension
at most $n$ is free. Its proof inducts on $n$. A zero maximal ideal
means the base is a field, which includes the case $n=0$. Otherwise,
positive depth excludes the maximal ideal from the associated primes.
Prime avoidance with those primes and the single extra ideal
$\mathfrak m^2$ gives a module-regular $x\in\mathfrak m\setminus
\mathfrak m^2$. The cotangent space of the quotient loses one
dimension, and depth drops by one. Apply the induction hypothesis
over the quotient, then Lemma 3. Regularity gives embedding dimension
$d$, so $n=2$ works throughout this base case. In dimensions zero and
one the depth-two predicate is vacuous by the depth bound by dimension.
In dimension two this is freeness of maximal Cohen–Macaulay modules.
The low-dimensional proof uses depth alone.
[Stacks Project, Tag 00NT](https://stacks.math.columbia.edu/tag/00NT)

For $d\ge3$, it suffices by Lemma 4 to handle the complete rings of
dimension $d$. The cotangent space is nonzero, since otherwise
Nakayama makes the ring a field. Choose $f\in\mathfrak m\setminus
\mathfrak m^2$. Then $S$ is regular local of dimension $d-1$, so the
induction hypothesis supplies $\operatorname{PurityFree}(S)$. Given
$A$ of depth at least two with $E_R(A)$, Lemma 5 gives it depth at
least three. Lemmas 1 and 2 now give depth at least two and punctured
étaleness on $A_0$. Apply the induction hypothesis to $A_0$ itself,
then lift its freeness by Lemma 3. This proves the complete case and
hence the claim for every $R$ of dimension $d$.

**Corollary 7 (The final archive interface) [Lean, read].** Let $R$
be a Noetherian local domain with $\operatorname{edim}R=\dim R\ge3$.
Let $A$ be a commutative integrally closed domain finite over $R$ with
faithful $R$-scalar action. If $E_R(A)$ holds, then $A$ is free over $R$.

**Proof.** The dimension equality supplies regularity. The integrally
closed-domain supplier gives depth at least two for these $R,A$ whenever
$\dim R\ge2$. Its producer uses faithfulness to make $R\to A$ injective
and chooses $0\ne x\in\mathfrak m$, regular on the domain $A$. If
there is no second regular element in $\mathfrak m$ on $A/xA$, prime
avoidance gives a nonzero class killed by $\mathfrak m$. An associated
prime over $A$ containing the annihilator of this class lies over
$\mathfrak m$. The inherited principal-quotient result for Noetherian
normal domains makes that prime height one. Going down over the
normal domain $R$ produces a strictly smaller prime above a nonzero
nonmaximal prime of $R$. The only prime strictly below a height-one
prime in the domain $A$ is zero, whose contraction is zero by injectivity.
This contradiction gives the second regular element. Theorem 6 applies.
This is `GlobalTheory.PurityStep.free_of_etale_punctured`.

## What fails at depth one

Let $R=k[[x,y]]$ and $A=R\times_k R$, the pairs of power series
with equal constant term, with the diagonal $R$-algebra structure.
The map $(a,b)\mapsto(a,b-a)$ identifies its module with
$R\oplus\mathfrak m$. It is finite, faithful and torsion-free over the
complete regular local base. The construction also works over
$k[[x,y,z]]$, with three cotangent generators in place of two. At every $\mathfrak p\ne\mathfrak m$,
some element of $\mathfrak m$ becomes a unit. Localizing the inclusion into $R\times R$ kills its cokernel $k$, so
$A_{\mathfrak p}=R_{\mathfrak p}\times R_{\mathfrak p}$ as an algebra,
verifying $E_R(A)$.

The generic rank is two, while the dimension of $A/\mathfrak m A$ is
three by $k\oplus\mathfrak m/\mathfrak m^2$. Thus $A$ cannot be free.
Each nonzero $g\in\mathfrak m$ acts injectively, but the class of $g$
in the summand $\mathfrak m/g\mathfrak m$ of $A/gA$ is nonzero and
killed by $\mathfrak m$. Indeed, $g=gh$ for $h\in\mathfrak m$ would
force $h=1$, and $ag\in g\mathfrak m$ for every $a\in\mathfrak m$.
Consequently the depth is exactly one. This removes just the depth-two
premise of Theorem 6.

## Classical branch purity [Paper]

The pointwise version in the Stacks Project, Lemma 58.21.4 (Tag 0BMB),
takes a morphism $h:X\to Y$ of locally Noetherian schemes and a point
$x\in X$ with $y=h(x)$. It assumes that $\mathcal O_{X,x}$ is normal,
$\mathcal O_{Y,y}$ is regular, $h$ is quasi-finite at $x$, and the two
local dimensions are equal and at least one. It further assumes
unramifiedness at each $x'$ specializing to $x$ with
$\dim\mathcal O_{X,x'}=1$. It concludes étaleness at $x$. The
height-one condition here is on the source and includes $x$ in
dimension one. [Stacks Project, Tag 0BMB](https://stacks.math.columbia.edu/tag/0BMB)

The discriminant step uses height-one primes of the
base and already has freeness of $H$. A finite étale cover on
$U_R$ and the choice of an algebra extending it across $\mathfrak m$
are distinct data. The equivalence of categories of covers in
Tag 0BMA concerns extension in the finite étale category. The same
page has a comment on the clause concerning a given normal finite
algebra: a component supported only at the closed point is invisible
on the puncture. The pointwise result above explicitly includes the
local dimension hypothesis. [Stacks Project, Tag 0BMA](https://stacks.math.columbia.edu/tag/0BMA)

The depth-one example explains why punctured étaleness alone
cannot force the given finite algebra to be étale at the closed
point. At that point it fails even the flatness required by étaleness.

## Source-line dictionary

The [archive A2](../sources/SOURCES.md#a2) has joined SHA-256
`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`.
Below `DP/` means `src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/`.
The tags apply to the bodies at the stated reading boundary. Inherited
supplies are listed at their interfaces. Kernel replay and reachability
from the top-level exports are [Open] for this reading.

| Mathematical step | Declaration and file lines |
| --- | --- |
| Depth list and universal property | `ModDepthGE`, `src/ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/ModDepthGE.lean:7–9`. `GlobalTheory.PurityFree`, `DP/PurityFree.lean:8–12`. |
| Regular scalars | `GlobalTheory.isSMulRegular_of_etale_punctured_of_depth_pos`, `DP/IsSMulRegularOfEtalePuncturedOfDepthPos.lean:10–53`. Wrapper at `DP/IsSMulRegularOfEtalePuncturedOfDepthPosStatement.lean:8–9`. |
| Finite quotient, depth and base change | `finite_quot`, `DP/FreeOfEtalePunctured.lean:18–19`. `modDepthGE_quotient_map_span_singleton`, `DP/ModDepthGEQuotientMapSpanSingleton.lean:12–32`. `etale_quotient_of_etale_punctured`, `DP/EtaleQuotientOfEtalePunctured.lean:8–53`. |
| Basis lift and low dimensions | `GlobalTheory.AnnRegSeq.free_of_free_quotient_map`, `DP/ModuleFreeOfRegularOfFreeQuotientLocal.lean:9–30`. `free_of_free_quotient` and `free_of_modDepthGE`, `DP/AnnihilatorQuotientSmulTopOfFree.lean:47–106,108–147`. `lowDim`, `DP/FreeOfEtalePunctured.lean:21–29`. |
| Completion | `GlobalTheory.PurityComplete`, `DP/PurityFreeOfCompleteRegularLocal.lean:12–67`. `GlobalTheory.PurityStep.purityFree_of_complete`, same file at `73–83`. |
| Hull | `GlobalTheory.exists_finite_depth_two_hull_of_etale_off_closed_point`, `DP/ExistsFiniteDepthTwoHullOfEtalePuncturedSpectrum.lean:16–92`. Inherited integrality, finiteness and no-socle calls at `49,71`. |
| Height-one test | `GlobalTheory.PurityDisc.etale_of_etale_height_one`, `DP/EtaleOfEtaleAtHeightOnePrimes.lean:167–199`. Trace-dual criterion at `65–151`. |
| Étale algebra lift | `GlobalTheory.EtaleLiftQuot.exists_lift` and `exists_finite_free_etale_lift`, `DP/ExistsFiniteFreeEtaleLift.lean:33–118,126–137`. Inherited Henselian comparison at `46–47,88–113`. |
| Prescribed map lift | `GlobalTheory.LiftHom.liftHom_of_etale_punctured`, `DP/LiftHomOfEtalePunctured.lean:13–89`. Inherited formal étaleness, adic, depth and square-zero calls at `15,21–32,78–80`. |
| Injectivity and saturation | `GlobalTheory.injective_and_saturated_of_injective_mod_regular`, `DP/InjectiveAndSaturatedOfInjectiveModRegular.lean:7–57`. |
| Cokernel controls | `GlobalTheory.cokernel_torsion_of_finiteLength_mod`, `DP/CokernelTorsionOfFiniteLengthModElement.lean:26–67`. `GlobalTheory.EtaleCoker.main`, `DP/FiniteLengthCokerOfEtalePuncturedSpectrum.lean:12–24`, with inherited comparisons at `14–23`. |
| Depth three and induction | `GlobalTheory.LocalLefschetz.depth_three`, `DP/DepthGeThreeFiniteEtalePuncturedRegular.lean:38–158`. `DP/ModDepthGEThreeOfFreeRegularLocal.lean:8–27` transfers the regular list. `hyperplane` and `purityFree_of_ringKrullDim`, `DP/FreeOfEtalePunctured.lean:31–42,44–75`. |
| Normal-domain input and final theorem | `GlobalTheory.modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing`, `DP/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean:35–118`, using the inherited height result at `104`. `GlobalTheory.PurityStep.free_of_etale_punctured`, `DP/FreeOfEtalePunctured.lean:77–80`. |

[Source register and attribution](../sources/SOURCES.md#ch10-punctured-purity-sources)
