# The snake lemma: connecting homomorphism, naturality, and lengths of kernels and cokernels of multiplication

[Chapter 10, length and Fitting ideals](10-congruence-modules-to-sha.md#the-fitting-ideal-step-relations-force-determinants-into-the-congruence-ideal) · [Finite-length companion](10-finite-length-decomposition.md) · [Smith normal form companion](10-smith-normal-form.md) · [Source map](../sources/SOURCES.md#chapter-10-snake-lemma-and-length-sources)

> **Status tags used on this page.** `[Lean, read]` marks declarations whose proof bodies we read line by line in the pinned Mathlib revision `0df444a` and in archive A2: the module-level `SnakeLemma.δ`, `δ_eq`, `exact_δ_right`, `exact_δ_left` and their primed wrappers, `Module.length_eq_add_of_exact`, and A2's `UpperTheory.V.abelian₂.snake_len`, `GlobalTheory.scalar_snake_length` and the connecting map `E1.delta` of `EulerAdditivityExactSequence.lean`. `[Lean]` marks the abstract naturality statement `ShortComplex.SnakeInput.naturality_δ`, read at statement level only. Everything proved on this page is `[Expository]`: the classical proofs are ours, written against Altman–Kleiman's Lemma 5.13 and the two Stacks Project tags cited in the source map. The page makes no statement about Selmer groups or about the Riemann Hypothesis.

## Motivation

A short exact sequence $0\to A\to B\to C\to 0$ of modules says that $B$ is assembled from $A$ and $C$. An endomorphism of the whole situation, that is, compatible maps $\alpha,\beta,\gamma$ on $A,B,C$, has kernels and cokernels on each piece. One would like to say that the kernels form a short exact sequence and the cokernels form another. Neither statement is true in general: the kernel sequence can fail to be surjective on the right, and the cokernel sequence can fail to be injective on the left. The snake lemma measures both failures with a single map, the connecting homomorphism $\delta:\ker\gamma\to\operatorname{coker}\alpha$, and shows that the two failures are the same: the image of $\ker\beta\to\ker\gamma$ is exactly the kernel of $\delta$, and the kernel of $\operatorname{coker}\alpha\to\operatorname{coker}\beta$ is exactly the image of $\delta$.

In Chapter 10 the vertical maps are multiplication by a fixed ring element $s$, and the invariant of interest is the length of $M/sM$ compared with the length of $M[s]=\{x\in M: sx=0\}$. The snake lemma turns additivity of length in short exact sequences into additivity of the difference $\chi_s(M)=\ell(M/sM)-\ell(M[s])$. Archive A2 proves exactly this additivity, in the form of seven relations among six lengths valued in $\mathbb N\cup\{\infty\}$, and consumes it in the Herbrand-type length computations recorded in the source map. This page proves the classical statements in full, specializes them to multiplication by $s$, and aligns the result line by line with the archived theorem, including the point where the archive must avoid subtracting infinite lengths.

## Two calculations first

### Example 1. The integers modulo $n$, with vertical multiplication by $m$ [Expository]

Take $R=\mathbb Z$, the top row $0\to\mathbb Z\xrightarrow{\,n\,}\mathbb Z\to\mathbb Z/n\to 0$, the same bottom row, and let every vertical map be multiplication by $m$. Put $g=\gcd(n,m)$. The kernels of multiplication by $m$ are $0$, $0$ and $(\mathbb Z/n)[m]=\tfrac ng\mathbb Z/n\mathbb Z$, a cyclic group of order $g$. The cokernels are $\mathbb Z/m$, $\mathbb Z/m$ and $(\mathbb Z/n)/m(\mathbb Z/n)=\mathbb Z/g$.

Chase an element. A class $x\bmod n$ lies in the kernel of $\gamma$ exactly when $n\mid mx$, that is, when $x=k\,\tfrac ng$. Lift it to the integer $x$ in the middle of the top row. Multiply by $m$ to get $mx$ in the middle of the bottom row. Since $n\mid mx$, the integer $mx$ is the image of $mx/n=km/g$ under the first bottom map, multiplication by $n$. Reduce modulo $m$:
$$
\delta\bigl(k\tfrac ng \bmod n\bigr)= k\tfrac mg \bmod m .
$$
For $n=6$, $m=4$ we get $g=2$, $\ker\gamma=\{0,3\}$, and $\delta(3)=2\bmod 4$, which is nonzero. For $n=12$, $m=18$ we get $g=6$ and $\delta(2k)=3k\bmod 18$, so $\delta$ sends $2,4,6,8,10$ to $3,6,9,12,15$. The six-term sequence is
$$
0\to 0\to 0\to \mathbb Z/g\ \xrightarrow{\ \delta\ }\ \mathbb Z/m\ \xrightarrow{\ n\ }\ \mathbb Z/m\ \to\ \mathbb Z/g\to 0 .
$$
Here $\delta$ is injective because $\ker\beta=0$, its image is the subgroup $\tfrac mg\mathbb Z/m\mathbb Z$ of order $g$, and that subgroup is exactly the kernel of multiplication by $n$ on $\mathbb Z/m$. Over $\mathbb Z$ the length of $\mathbb Z/N$ is $\Omega(N)$, the number of prime factors counted with multiplicity, so the alternating sum of the six lengths is $0-0+\Omega(g)-\Omega(m)+\Omega(m)-\Omega(g)=0$. With $\chi_m(M)=\ell(M/mM)-\ell(M[m])$ this reads $\chi_m(\mathbb Z)=\Omega(m)$, $\chi_m(\mathbb Z/n)=0$ and $\chi_m(\mathbb Z)=\chi_m(\mathbb Z)+\chi_m(\mathbb Z/n)$. The script `check.py` in the run directory verifies the table of $\delta$, its independence of the lift, additivity, and both exactness statements for all $1\le n,m\le 12$ [Checked].

### Example 2. A discrete valuation ring with $s=\pi$ [Expository]

Let $R$ be a discrete valuation ring with uniformizer $\pi$ and residue field $k=R/\pi R$. The length of $R/\pi^aR$ is $a$. For a module $M$ write $M[\pi]$ for the $\pi$-torsion and $M/\pi M$ for the cokernel of multiplication by $\pi$.

*Free middle term.* Take $0\to R\xrightarrow{\,\pi^b\,}R\to R/\pi^b\to 0$ with $b\ge 1$ and vertical multiplication by $\pi$. The kernels are $0$, $0$, $(R/\pi^b)[\pi]=\pi^{b-1}R/\pi^bR\simeq k$. The cokernels are $k$, $k$, $(R/\pi^b)/\pi=k$. The connecting map sends the class of $\pi^{b-1}$ to the class of $1$ in $R/\pi R$: lift $\pi^{b-1}$ to $R$, multiply by $\pi$ to get $\pi^b$, and $\pi^b$ is the image of $1$ under multiplication by $\pi^b$. So $\delta$ is an isomorphism $k\to k$. The next map $R/\pi\xrightarrow{\pi^b}R/\pi$ is zero, with kernel $k=\operatorname{im}\delta$, and the last map $R/\pi\to(R/\pi^b)/\pi$ is an isomorphism. Lengths: $0-0+1-1+1-1=0$, and $\chi_\pi(R)=1$, $\chi_\pi(R/\pi^b)=0$, $1=1+0$.

*Torsion rows.* Take $0\to R/\pi^a\xrightarrow{\,\pi^b\,}R/\pi^{a+b}\to R/\pi^b\to0$ with $a,b\ge1$, again with vertical multiplication by $\pi$. All six kernels and cokernels are copies of $k$. The connecting map is again an isomorphism, by the same chase, and the alternating sum is $1-1+1-1+1-1=0$. Here $\chi_\pi$ vanishes on all three modules, which is the general fact that $\chi_\pi$ vanishes on finite-length modules (Corollary 18 below). `check.py` verifies both tables in the model $R/\pi^a\simeq\mathbb Z/3^a$ for $1\le a,b\le 3$ and $1\le b\le 4$ [Checked].

## Definitions

Throughout, $R$ is a commutative ring and all modules are $R$-modules. A sequence $M_1\xrightarrow{u}M_2\xrightarrow{v}M_3$ is *exact at $M_2$* when $\operatorname{im}u=\ker v$. For a linear map $\phi:M\to N$ put $\ker\phi=\{x: \phi x=0\}$ and $\operatorname{coker}\phi=N/\operatorname{im}\phi$, with $[y]$ the class of $y\in N$.

**Definition 1 (snake diagram).** A *snake diagram* consists of two rows and three vertical maps
$$
\begin{array}{ccccccccc}
 & & A & \xrightarrow{\ f\ } & B & \xrightarrow{\ g\ } & C & \longrightarrow & 0\\
 & & \big\downarrow{\scriptstyle\alpha} & & \big\downarrow{\scriptstyle\beta} & & \big\downarrow{\scriptstyle\gamma} & & \\
 0 & \longrightarrow & A' & \xrightarrow{\ f'\ } & B' & \xrightarrow{\ g'\ } & C' & &
\end{array}
$$
such that the top row is exact at $B$ and $g$ is surjective, the bottom row is exact at $B'$ and $f'$ is injective, and both squares commute: $f'\alpha=\beta f$ and $g'\beta=\gamma g$. The diagram is *short exact* when in addition $f$ is injective and $g'$ is surjective. Every arrow in the display is read in the direction drawn: rightwards along rows, downwards along columns.

**Definition 2 (induced maps).** In a snake diagram, $f$ maps $\ker\alpha$ into $\ker\beta$ because $\beta f a=f'\alpha a=0$ for $a\in\ker\alpha$; write $f_K:\ker\alpha\to\ker\beta$ for the restriction. Likewise $g_K:\ker\beta\to\ker\gamma$. Dually $f'$ maps $\operatorname{im}\alpha$ into $\operatorname{im}\beta$ because $f'\alpha a=\beta fa$, so it induces $f'_C:\operatorname{coker}\alpha\to\operatorname{coker}\beta$, $[a']\mapsto[f'a']$; likewise $g'_C:\operatorname{coker}\beta\to\operatorname{coker}\gamma$. These are well defined and linear.

**Definition 3 (multiplication diagram).** For a short exact sequence $0\to A\xrightarrow fB\xrightarrow gC\to0$ and an element $s\in R$, the *multiplication diagram* is the snake diagram with the same row on top and bottom and with $\alpha,\beta,\gamma$ all equal to multiplication by $s$. The squares commute because $f,g$ are linear. Write $M[s]=\ker(s:M\to M)$ and $M/sM=\operatorname{coker}(s:M\to M)$.

**Definition 4 (length and $\chi_s$).** $\ell(M)=\ell_R(M)\in\mathbb N\cup\{\infty\}$ is the length of $M$, the supremum of the lengths of chains of submodules; it is finite exactly when $M$ has a composition series. When $\ell(M[s])$ and $\ell(M/sM)$ are both finite, put $\chi_s(M)=\ell(M/sM)-\ell(M[s])\in\mathbb Z$. In A2 the two lengths are `invLen g M` and `coinvLen g M`, and the signed difference, formed with `toNat`, is `theta`.

## The connecting homomorphism

Fix a snake diagram as in Definition 1. The construction of $\delta$ proceeds in four steps, each of which uses one hypothesis.

**Lemma 5 (a lift exists).** For every $c\in\ker\gamma$ there is $b\in B$ with $g(b)=c$.

*Proof.* $g$ is surjective. $\square$

**Lemma 6 (the preimage exists and is unique).** For every $b\in B$ with $g(b)\in\ker\gamma$ there is a unique $a'\in A'$ with $f'(a')=\beta(b)$.

*Proof.* By the right square, $g'\beta(b)=\gamma g(b)=0$. By exactness of the bottom row at $B'$, $\beta(b)\in\ker g'=\operatorname{im}f'$, so some $a'$ exists. It is unique because $f'$ is injective. $\square$

**Lemma 7 (independence of the lift).** Let $c\in\ker\gamma$, let $b_1,b_2\in B$ be two lifts of $c$, and let $a'_1,a'_2$ be the elements given by Lemma 6. Then $[a'_1]=[a'_2]$ in $\operatorname{coker}\alpha$.

*Proof.* $g(b_1-b_2)=0$, so by exactness of the top row at $B$ there is $a\in A$ with $f(a)=b_1-b_2$. Apply $\beta$ and the left square: $f'\alpha(a)=\beta f(a)=\beta(b_1)-\beta(b_2)=f'(a'_1)-f'(a'_2)=f'(a'_1-a'_2)$. Injectivity of $f'$ gives $a'_1-a'_2=\alpha(a)\in\operatorname{im}\alpha$. $\square$

**Definition 8 (connecting homomorphism).** For $c\in\ker\gamma$ choose a lift $b$ (Lemma 5), take the unique $a'$ with $f'(a')=\beta(b)$ (Lemma 6), and set $\delta(c)=[a']\in\operatorname{coker}\alpha$. By Lemma 7 this does not depend on $b$.

**Lemma 9 (linearity).** $\delta:\ker\gamma\to\operatorname{coker}\alpha$ is $R$-linear.

*Proof.* Let $c_1,c_2\in\ker\gamma$ and $r\in R$. Choose lifts $b_1,b_2$ and the corresponding $a'_1,a'_2$. Then $rb_1+b_2$ is a lift of $rc_1+c_2$, and $f'(ra'_1+a'_2)=r\beta(b_1)+\beta(b_2)=\beta(rb_1+b_2)$, so by uniqueness in Lemma 6 the element attached to the lift $rb_1+b_2$ is $ra'_1+a'_2$. By Lemma 7 the value of $\delta$ may be computed with this lift, hence $\delta(rc_1+c_2)=[ra'_1+a'_2]=r\delta(c_1)+\delta(c_2)$. $\square$

*Reading against Lean.* Mathlib's module-level `SnakeLemma.δ` is defined by the formula $\pi_1(\rho(i_2(\sigma(\iota_3 x))))$ with a set-theoretic section $\sigma$ of $g$ (our lift) and a set-theoretic retraction $\rho$ of $f'$ (our unique preimage); `δ_aux` is Lemma 6 and `eq_of_eq` is Lemma 7, and linearity is proved exactly as in Lemma 9 by feeding the sum or scalar multiple of the chosen lifts to `eq_of_eq`. The lemma `δ_eq` states that any lift and any preimage compute the same value, which is the content of Definition 8. The noncomputable `δ'` chooses $\sigma,\rho$ by `surjInv` and `invFun`; A2 uses only `δ'`. [Lean, read] `Mathlib/Algebra/Module/SnakeLemma.lean:65–70, 73–83, 112–123, 125–128, 229–235`.

## Exactness

**Theorem 10 (snake lemma).** In a snake diagram, the sequence
$$
\ker\alpha\xrightarrow{\ f_K\ }\ker\beta\xrightarrow{\ g_K\ }\ker\gamma\xrightarrow{\ \delta\ }\operatorname{coker}\alpha\xrightarrow{\ f'_C\ }\operatorname{coker}\beta\xrightarrow{\ g'_C\ }\operatorname{coker}\gamma
$$
is exact at its four interior terms. If $f$ is injective then $f_K$ is injective; if $g'$ is surjective then $g'_C$ is surjective. In particular a short exact snake diagram yields the eight-term exact sequence
$$
0\to\ker\alpha\to\ker\beta\to\ker\gamma\xrightarrow{\delta}\operatorname{coker}\alpha\to\operatorname{coker}\beta\to\operatorname{coker}\gamma\to0 .
$$

*Proof.* We prove the six statements in turn.

*(i) Exactness at $\ker\beta$.* $g_Kf_K=0$ since $gf=0$. Conversely let $b\in\ker\beta$ with $g(b)=0$. By exactness of the top row there is $a\in A$ with $f(a)=b$. Then $f'\alpha(a)=\beta f(a)=\beta(b)=0$, and $f'$ is injective, so $\alpha(a)=0$ and $b=f_K(a)$.

*(ii) Exactness at $\ker\gamma$.* First $\delta g_K=0$: if $c=g(b)$ with $b\in\ker\beta$, then $b$ is a lift of $c$ with $\beta(b)=0=f'(0)$, so $\delta(c)=[0]$. Conversely let $c\in\ker\gamma$ with $\delta(c)=0$. Take a lift $b$ and the preimage $a'$ with $f'(a')=\beta(b)$. Since $[a']=0$ there is $a\in A$ with $\alpha(a)=a'$. Put $b_0=b-f(a)$. Then $g(b_0)=g(b)=c$ and $\beta(b_0)=\beta(b)-f'\alpha(a)=f'(a')-f'(a')=0$. So $b_0\in\ker\beta$ and $c=g_K(b_0)$.

*(iii) Exactness at $\operatorname{coker}\alpha$.* First $f'_C\delta=0$: with $b,a'$ as in Definition 8, $f'_C\delta(c)=[f'(a')]=[\beta(b)]=0$ in $\operatorname{coker}\beta$. Conversely let $a'\in A'$ with $[f'(a')]=0$ in $\operatorname{coker}\beta$, so $f'(a')=\beta(b)$ for some $b\in B$. Put $c=g(b)$. Then $\gamma(c)=g'\beta(b)=g'f'(a')=0$, so $c\in\ker\gamma$, and by construction $\delta(c)=[a']$.

*(iv) Exactness at $\operatorname{coker}\beta$.* $g'_Cf'_C=0$ since $g'f'=0$. Conversely let $b'\in B'$ with $[g'(b')]=0$ in $\operatorname{coker}\gamma$, so $g'(b')=\gamma(c)$ for some $c\in C$. Lift $c$ to $b\in B$. Then $g'(b'-\beta(b))=\gamma(c)-\gamma g(b)=0$, so by exactness of the bottom row $b'-\beta(b)=f'(a')$ for some $a'\in A'$, and $[b']=[f'(a')]=f'_C[a']$ in $\operatorname{coker}\beta$.

*(v) Left end.* If $f$ is injective, then $f_K$ is a restriction of $f$ and is injective.

*(vi) Right end.* If $g'$ is surjective, then every class in $\operatorname{coker}\gamma$ is $[g'(b')]=g'_C[b']$. $\square$

*Where each hypothesis was used.* Surjectivity of $g$: Lemma 5, (iv). Exactness of the top row at $B$: Lemma 7, (i), (ii). Exactness of the bottom row at $B'$: Lemma 6, (iv). Injectivity of $f'$: Lemmas 6 and 7, (i). The left square: Lemma 7, (i), (ii). The right square: Lemma 6, (iii), (iv). Neither end condition is used in the interior.

*Reading against Lean.* Mathlib's module file proves (ii) as `exact_δ_right` and (iii) as `exact_δ_left`, in both cases with the kernel and cokernel presented abstractly: a module $K_3$ with an injective map $\iota_3$ to $C$ whose composite with $\gamma$ is exact, and a module $C_1$ with a surjective map $\pi_1$ from $A'$ exact against $\alpha$. The proof of (ii) at lines 157–167 is the argument above: from $\delta x=0$ it obtains $y$ with $\pi_1 y=\delta x$, forms $\sigma(\iota_3x)-f_1y$, and shows it lies in the kernel; the converse uses `δ_eq` with the lift $\iota_2 y$ and preimage $0$. The proof of (iii) at lines 194–204 lifts along $\pi_1$, uses exactness against $\pi_2$ to find $y$ with $g_1 x = i_2 y$, and places $f_2 y$ in the kernel of $i_3$ via the right square. The file does **not** contain (i), (iv), (v), (vi) or naturality; A2 proves (i), (iv), (v), (vi) by hand at each use (see the alignment below). [Lean, read] `Mathlib/Algebra/Module/SnakeLemma.lean:152–167, 191–204, 259–262, 286–289`.

## Naturality

**Definition 11 (morphism of snake diagrams).** A morphism from a snake diagram $(A,B,C,A',B',C';\alpha,\beta,\gamma)$ to a second one $(A_2,B_2,C_2,A_2',B_2',C_2';\alpha_2,\beta_2,\gamma_2)$, where the subscript $2$ marks the target, is a family of six linear maps $u:A\to A_2$, $v:B\to B_2$, $w:C\to C_2$, $u':A'\to A_2'$, $v':B'\to B_2'$, $w':C'\to C_2'$ making the seven resulting squares commute (two in each row and three vertical ones): $f_2 u=vf$, $g_2 v=wg$, $f_2'u'=v'f'$, $g_2'v'=w'g'$, $\alpha_2 u=u'\alpha$, $\beta_2 v=v'\beta$, $\gamma_2 w=w'\gamma$. The map $w$ carries $\ker\gamma$ into $\ker\gamma_2$ because $\gamma_2 w c=w'\gamma c=0$; write $w_K$ for the restriction. The map $u'$ carries $\operatorname{im}\alpha$ into $\operatorname{im}\alpha_2$ because $u'\alpha a=\alpha_2 ua$; write $u'_C:\operatorname{coker}\alpha\to\operatorname{coker}\alpha_2$ for the induced map.

**Theorem 12 (naturality of $\delta$).** For a morphism of snake diagrams as in Definition 11,
$$
\delta_2\circ w_K = u'_C\circ\delta\qquad\text{as maps }\ker\gamma\to\operatorname{coker}\alpha_2 .
$$

*Proof.* Let $c\in\ker\gamma$, choose a lift $b$ and the preimage $a'$ with $f'(a')=\beta(b)$, so $\delta(c)=[a']$ and $u'_C\delta(c)=[u'(a')]$. Now $v(b)$ is a lift of $w(c)$ in the target diagram, since $g_2 v(b)=wg(b)=w(c)$. Moreover $f_2'(u'(a'))=v'f'(a')=v'\beta(b)=\beta_2 v(b)$. So $u'(a')$ is the unique preimage attached to the lift $v(b)$, and $\delta_2(w(c))=[u'(a')]$ by Definition 8 applied in the target diagram. $\square$

Together with the evident naturality of $f_K,g_K,f'_C,g'_C$, Theorem 12 says that the six-term sequence of Theorem 10 is a functor from snake diagrams to exact sequences.

*Reading against Lean.* The pinned module-level file has no naturality statement. The abstract version `ShortComplex.SnakeInput.naturality_δ` in `Mathlib/Algebra/Homology/ShortComplex/SnakeLemma.lean:532–534` states $S_1.\delta\gg f_3.\tau_1 = f_0.\tau_3\gg S_2.\delta$, with $\gg$ composition in diagrammatic order, that is $f_3.\tau_1\circ S_1.\delta=S_2.\delta\circ f_0.\tau_3$, for a morphism $f$ of snake inputs in an abelian category, which is Theorem 12 in categorical notation; it is cited at statement level only [Lean]. The argument there cancels an epimorphism from the pullback object `P` and uses `naturality_φ₁`; our proof is the element chase. No A2 declaration uses naturality of $\delta$ in the three files read for this page.

## Multiplication by $s$ and lengths

**Lemma 13 (length is additive).** If $0\to N\xrightarrow{u}M\xrightarrow{v}P\to0$ is exact, then $\ell(M)=\ell(N)+\ell(P)$ in $\mathbb N\cup\{\infty\}$. In particular, for any linear map $\phi:M\to P$, $\ell(M)=\ell(\ker\phi)+\ell(\operatorname{im}\phi)$, and for an exact sequence $M_1\xrightarrow{u}M_2\xrightarrow{v}M_3$ one has $\ell(M_2)=\ell(\operatorname{im}u)+\ell(\operatorname{im}v)$.

*Proof.* If $N$ and $P$ have composition series $0=N_0\subset\dots\subset N_p=N$ and $0=P_0\subset\dots\subset P_q=P$, then $u(N_0)\subset\dots\subset u(N_p)=\ker v=v^{-1}(P_0)\subset\dots\subset v^{-1}(P_q)=M$ is a chain in $M$ with simple quotients, of length $p+q$; conversely a composition series of $M$ intersects with $u(N)$ and projects to $P$ to give series of lengths summing to its length, after removing repetitions. If $N$ has infinite length, so does $M$, since chains in $N$ map injectively to chains in $M$; if $P$ has infinite length, so does $M$, since chains in $P$ pull back. In each infinite case both sides are $\infty$. The two consequences apply the first statement to $0\to\ker\phi\to M\to\operatorname{im}\phi\to0$ and then use $\ker v=\operatorname{im}u$. $\square$

*Reading against Lean.* `Module.length_eq_add_of_exact` (`Mathlib/RingTheory/Length.lean:171–195`) is this statement with values in `ℕ∞`: the finite case smashes two composition series via `comap` and `map`, and the two infinite branches rewrite both sides to `⊤`. The consequences are A2's `len_mid` (`SnakeLen.lean:7–21`) and `GlobalTheory.ScalarSnakeLength.length_eq_ker_add_range`, `length_mid` (`LengthEqKerAddRange.lean:9–22`), proved by `rangeRestrict` and `ker_rangeRestrict`. [Lean, read]

**Corollary 14 (alternating sum).** If $0\to M_1\to M_2\to\dots\to M_n\to0$ is exact and every $\ell(M_i)$ is finite, then $\sum_{i=1}^n(-1)^i\ell(M_i)=0$.

*Proof.* Write $I_i$ for the image of $M_i\to M_{i+1}$, with $I_0=0$ and $I_n=0$. Lemma 13 gives $\ell(M_i)=\ell(I_{i-1})+\ell(I_i)$ for every $i$, all terms finite because $I_{i-1}\subseteq M_i$ and $I_i\subseteq M_{i+1}$ are submodules of modules of finite length. The alternating sum telescopes to $\pm\ell(I_0)\pm\ell(I_n)=0$. $\square$

**Theorem 15 (snake lemma for multiplication by $s$).** Let $0\to A\xrightarrow fB\xrightarrow gC\to0$ be short exact and $s\in R$. Then
$$
0\to A[s]\to B[s]\to C[s]\xrightarrow{\ \delta\ }A/sA\to B/sB\to C/sC\to0
$$
is exact, where the unnamed maps are induced by $f$ and $g$, and $\delta$ sends the class of $c\in C[s]$ to the class of the unique $a\in A$ with $f(a)=s\,b$ for any $b$ with $g(b)=c$.

*Proof.* The multiplication diagram of Definition 3 is a short exact snake diagram, so Theorem 10 applies, and Definition 8 reads as stated with $\alpha=\beta=\gamma=s$. $\square$

**Theorem 16 (seven length relations).** In the situation of Theorem 15, with all lengths in $\mathbb N\cup\{\infty\}$,
$$
\ell(A[s])+\ell(C[s])+\ell(B/sB)=\ell(B[s])+\ell(A/sA)+\ell(C/sC),
$$
and the six inequalities
$$
\ell(B[s])\le\ell(A[s])+\ell(C[s]),\quad \ell(B/sB)\le\ell(A/sA)+\ell(C/sC),\quad \ell(A[s])\le\ell(B[s]),
$$
$$
\ell(C/sC)\le\ell(B/sB),\quad \ell(A/sA)\le\ell(C[s])+\ell(B/sB),\quad \ell(C[s])\le\ell(B[s])+\ell(A/sA).
$$

*Proof.* Name the images in the sequence of Theorem 15: $p=\ell(A[s])$, which equals the length of the image of $A[s]\to B[s]$ because that map is injective; $x=\ell(\operatorname{im}(B[s]\to C[s]))$; $y=\ell(\operatorname{im}\delta)$; $z=\ell(\operatorname{im}(A/sA\to B/sB))$; $q=\ell(C/sC)$, which equals the length of the image of $B/sB\to C/sC$ because that map is surjective. Lemma 13 at the four interior terms gives
$$
\ell(B[s])=p+x,\qquad \ell(C[s])=x+y,\qquad \ell(A/sA)=y+z,\qquad \ell(B/sB)=z+q .
$$
The equation becomes $p+(x+y)+(z+q)=(p+x)+(y+z)+q$, which holds in $\mathbb N\cup\{\infty\}$ by associativity and commutativity of addition. Each inequality is of the form $u\le u+w$ with $w\ge0$: for instance $\ell(B[s])=p+x\le p+(x+y)=\ell(A[s])+\ell(C[s])$, and $\ell(A/sA)=y+z\le (x+y)+(z+q)$. No subtraction and no cancellation is used, so the statements hold when some lengths are infinite. $\square$

*Reading against Lean.* This is A2's `UpperTheory.V.abelian₂.snake_len` (`SnakeLen.lean:51–146`) verbatim: `invLen g M` is $\ell(M[s])$ and `coinvLen g M` is $\ell(M/sM)$ (defined in `IsCharOneOfSubsingleton.lean:189–193` as lengths of `torsionBy` and `QuotSMulTop`). The body builds the induced maps `tmap`, `G`, `H`, proves the rows `ex_tors`, `ex_quot`, calls Mathlib's `exact_δ'_right` and `exact_δ'_left` for exactness at $C[s]$ and $A/sA$ (lines 80–87), proves exactness at $B[s]$ (`e1`), injectivity at $A[s]$ (`i1`), exactness at $B/sB$ (`e4`) and surjectivity at $C/sC$ (`s4`) by hand (lines 88–126), applies `len_mid` four times (`L1`–`L4`), identifies the two end lengths (`r1`, `r4`), and closes with the purely arithmetic lemma `arith` in the variables $p,x,y,z,q$ (lines 136–143), which is the display above. [Lean, read]

The same theorem is proved a second time in `GlobalTheory.scalar_snake_length` (`LengthEqKerAddRange.lean:136–163`) with `LinearMap.lsmul` in place of `torsionBy`/`QuotSMulTop`; it states the equation and only the first inequality, through the lemmas `kerMap_injective`, `exact_kerMap`, `exact_quotMap`, `quotMap_surjective` (lines 62–109) and the Mathlib calls at `delta`, `exact_kerMap_delta`, `exact_delta_quotMap` (lines 111–132). A third instance, `E1.delta` with `delta_eq`, `exact_ann_delta`, `exact_delta_quot`, `exact_ann`, `exact_quot` (`EulerAdditivityExactSequence.lean:192–270`), repeats the construction for graded modules and adds `delta_gr`, which checks by `δ'_eq` that $\delta$ shifts degrees as multiplication by a homogeneous $s$ of degree $d$ does. [Lean, read]

**Corollary 17 (finite case and $\chi_s$).** In the situation of Theorem 15, suppose $A[s]$, $A/sA$, $C[s]$ and $C/sC$ have finite length. Then $B[s]$ and $B/sB$ have finite length, the six lengths satisfy
$$
\ell(A[s])-\ell(B[s])+\ell(C[s])-\ell(A/sA)+\ell(B/sB)-\ell(C/sC)=0 ,
$$
and
$$
\chi_s(B)=\chi_s(A)+\chi_s(C).
$$

*Proof.* The first two inequalities of Theorem 16 bound $\ell(B[s])$ and $\ell(B/sB)$ by finite sums. With all six lengths finite, Corollary 14 applied to the eight-term sequence of Theorem 15 gives the alternating sum; rearranging gives $\ell(B/sB)-\ell(B[s])=(\ell(A/sA)-\ell(A[s]))+(\ell(C/sC)-\ell(C[s]))$. Equivalently, subtract $\ell(A[s])+\ell(C[s])+\ell(B[s])$ from both sides of the equation of Theorem 16, which is legitimate because that quantity is a finite natural number. $\square$

*Why the finiteness hypothesis cannot be dropped.* In $\mathbb N\cup\{\infty\}$ the equation of Theorem 16 is true but uncancellable when a term is infinite. Take $s=0$ on $0\to\mathbb Z\xrightarrow{n}\mathbb Z\to\mathbb Z/n\to0$ over $\mathbb Z$: all kernels and cokernels are the modules themselves, and the equation reads $\infty+\Omega(n)+\infty=\infty+\infty+\Omega(n)$. Nothing about $\chi_0$ follows, and indeed $\chi_0$ is undefined on $\mathbb Z$. This is exactly why A2's consumers first prove finiteness: in `UpperTheory.V.Alg.M.th_holds` (`HerbrandFinLen.lean:226–244`) the exact-sequence step of the induction extracts the conjuncts `s1, s2, s3` of `snake_len`, derives `invLen a N₂ ≠ ⊤` and `coinvLen a N₂ ≠ ⊤` from `s2`, `s3` and the inductive finiteness of the outer terms, and only then applies `ENat.toNat_add` four times to `s1` and casts to $\mathbb R$ to obtain the additivity of `theta`. The same pattern appears in `GlobalTheory.HerbrandLength.concl_ext` (`LengthCokerLsmulEqLengthKerAddSum.lean:82–100`), which takes `hle` from `scalar_snake_length` to prove `≠ ⊤` for the middle kernel and then cancels a finite sum with `WithTop.add_right_cancel`. [Lean, read]

**Corollary 18 (finite-length modules have $\chi_s=0$).** If $\ell(M)<\infty$ then $\ell(M[s])=\ell(M/sM)$.

*Proof.* Lemma 13 for $s:M\to M$ gives $\ell(M)=\ell(M[s])+\ell(sM)$ and for $0\to sM\to M\to M/sM\to0$ gives $\ell(M)=\ell(sM)+\ell(M/sM)$. All terms are finite, so cancel $\ell(sM)$. $\square$

This is the base case `herbrand_finLen` in `HerbrandFinLen.lean:25–33`, which cites A2's `KStar.Selmer.length_ker_eq_length_coker`; we have not read that body and record it at [Lean]. The torsion rows of Example 2 illustrate the corollary.

**Remark 19 (an isomorphism preserves the two lengths).** Applying Theorem 16 to the short exact sequences $0\to M\xrightarrow{e}N\to0\to0$ and $0\to0\to M\xrightarrow{e}N\to0$ for an isomorphism $e$ gives $\ell(M[s])\le\ell(N[s])$ and $\ell(N/sN)\le\ell(M/sM)$; applying it to $e^{-1}$ gives the reverse inequalities. This is how A2's `herbrand_equiv` (`HerbrandFinLen.lean:35–47`) obtains invariance of `invLen` and `coinvLen` under linear equivalence, with `PUnit` as the zero module. [Lean, read]

## Controls: what goes wrong without the hypotheses [Expository]

**Control 1 (a square that does not commute).** Take the two rows of Example 1 with $n=2$, let $\alpha=\beta=\mathrm{id}$ and $\gamma=0$. The right square fails: $\gamma g(1)=0$ but $g\beta(1)=1\bmod2$. The chase for $1\bmod2\in\ker\gamma$ lifts to $b=1\in\mathbb Z$ and asks for $a'$ with $2a'=\beta(1)=1$. There is none. Lemma 6 used exactly the right square to guarantee $\beta(b)\in\ker g'$, and $\delta$ is not defined.

**Control 2 (the bottom-left map is not injective).** Take the top row $\mathbb Z/2\xrightarrow{\,\cdot2\,}\mathbb Z/4\to\mathbb Z/2$ (exact, with $f$ injective and $g$ the reduction), the bottom row $\mathbb Z/4\xrightarrow{\,\cdot2\,}\mathbb Z/4\to\mathbb Z/2$ (exact at the middle term, but $\cdot2$ has kernel $\{0,2\}$), and $\alpha=0$, $\beta=\cdot2$, $\gamma=0$. Both squares commute: $2\cdot\alpha(x)=0=\beta(2x)$ and $g\beta(y)=2y\bmod2=0=\gamma g(y)$. For $1\bmod2\in\ker\gamma$ the lifts are $1$ and $3$ in $\mathbb Z/4$, both with $\beta(y)=2$, and the preimages of $2$ under $\cdot2$ on $\mathbb Z/4$ are $1$ and $3$. Since $\alpha=0$, $\operatorname{coker}\alpha=\mathbb Z/4$ and the two candidate values $1$ and $3$ differ. Lemma 6's uniqueness, hence Lemma 7, used injectivity of $f'$, and without it $\delta$ is not well defined. `check.py` verifies the exactness of both rows, the commutativity of both squares, and the two distinct candidate values [Checked].

**Control 3 (infinite lengths).** The $s=0$ example after Corollary 17 satisfies every hypothesis of Theorem 16, which therefore holds, but it gives no information about $\chi_0$. The failure is not of the snake lemma but of subtraction in $\mathbb N\cup\{\infty\}$.

## Remarks and the return to Chapter 10

**What the archive proves and what it reuses.** Mathlib supplies $\delta$ and the two exactness statements that involve it. A2 supplies, three times over, the four remaining exactness statements, the eight-term specialization to multiplication, and the seven length relations in $\mathbb N\cup\{\infty\}$. Its consumers never cancel in $\mathbb N\cup\{\infty\}$: they prove finiteness from the two inequalities and then pass to $\mathbb N$ or $\mathbb R$. The reading on this page stops at those call sites. The arithmetic meaning of `theta` in `th_holds`, the Noetherian induction `IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime`, the prime case, and the Selmer-side consumers of `GlobalTheory.length_coker_lsmul_eq_length_ker_add_sum` are not read here and keep their reading levels from the source map of [§10.4.7](10-congruence-modules-to-sha.md).

**Why the connecting map has the sign and direction it has.** The chase goes up a column and then right-to-left along the bottom row: from $C$ lift up to $B$, go down to $B'$, then back along $f'$ to $A'$. That is the snake. Reversing all arrows exchanges kernels with cokernels and $\delta$ with itself, which is how the abstract Mathlib file proves the second half of the sequence from the first by duality (`L₂'_exact` from `L₁'_exact` through `op_δ`). The module file instead proves both halves directly.

**Relation to the finite-length companion.** The [finite-length companion](10-finite-length-decomposition.md) uses one endomorphism and its stable kernel and image. Here the endomorphism is multiplication by $s$ on three modules at once, and the content is in how the kernels and cokernels of the three are tied together. Corollary 18 is the common ground: on a finite-length module the two lengths agree, which is also what Fitting's lemma gives for the stable parts.

**Scope.** The page proves the snake lemma for modules over a commutative ring; the same chase proves it for abelian groups and, replacing elements by generalized elements, in any abelian category, which is the setting of the Stacks tag and of Mathlib's abstract file. No claim is made beyond these.
