# Periodic weights and rapidly decaying ideal-lattice remainders

*Chapter 17 companion. Living draft. A classical proof of the lattice estimate used between the choice of coprime representatives and the continuation of ray-class L-functions.*

## Motivation

As a lattice is shrunk inside a fixed smooth window, its points sample the integral of the window. If each point also carries a weight depending on a residue class, we can sample on each residue class separately. The density of each class is the same, and the sum of the weights determines whether their leading terms cancel. The estimate needed in Chapter 18 lets the ideal vary after the common leading coefficient has been fixed. [Coprime representatives and their use in continuation](17-coprime-class-representatives.md#using-the-choice-in-the-continuation) · [Ray-class L-functions at one](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation)

## Two sample sums

We use a single smooth window in both examples. Choose a nonnegative smooth bump $\rho$ supported in $[-1/4,1/4]$ with integral one, and set $h(x)=\int_0^1\rho(x-u)\,du$. Differentiation under this bounded integral shows that $h$ is smooth. It is supported in $[-1/4,5/4]$ and has integral one by Fubini. The intervals $[k,k+1]$ tile the line up to endpoints, so $\sum_{k\in\mathbb Z}h(x-k)=\int_{\mathbb R}\rho(x-u)\,du=1$. Splitting the integers into $N$ residue classes therefore gives, for every positive integer $N$ and real $a$,
$$
\sum_{k\in\mathbb Z} h((k+a)/N)
=\sum_{j=0}^{N-1}\sum_{q\in\mathbb Z}h(q+(j+a)/N)=N .
$$

**Over $\mathbb Q$ (vanishing main term).** Take $\mathfrak b=2\mathbb Z$, $\mathfrak m=3\mathbb Z$, and the weights $(0,1,-1)$ at the residues $0,1,2$. The lifts $0,4,2$ in $2\mathbb Z$ give the cosets modulo $6\mathbb Z$. With $f=h$ the sum is
$$
\sum_{k\in\mathbb Z} h(t(6k+4))-\sum_{k\in\mathbb Z} h(t(6k+2)).
$$
Each progression has main term $1/(6t)$ because its step is $6$, and these terms cancel. At $t=1/(6N)$ each sum is exactly $N$ by the window identity, with shifts $2/3$ and $1/3$ respectively. The theorem below gives a bound $C_A t^A$ for the difference on the entire interval $0<t\le1$.

**Over $\mathbb Q(i)$ (nonzero main term).** Take $\mathcal O=\mathbb Z[i]$, $\mathfrak b=(1+i)$, and $\mathfrak m=(3)$. The identity $2(1-i)(1+i)-3=1$ gives coprimality. The nine classes modulo $(3)$ have two coordinates modulo $3$. Give weight $2$ to $0$, weight $1$ to $1$, and weight zero to the other seven classes. Put $f(z)=h(x)h(y)$ for $x+iy=z/(1+i)$. Multiplication by $1+i$ has real determinant $2$, so $\int_{\mathbb C} f(z)\,d\operatorname{area}(z)=2$. The vectors $3(1+i)$ and $3i(1+i)$ have determinant $18$, giving the covolume of $\mathfrak b\mathfrak m$. Use the lifts $0$ and $1+3i=(1+i)(2+i)$ for the two nonzero weights. The sum becomes
$$
2\sum_{p,q\in\mathbb Z} h(3tp)h(3tq)
 +\sum_{p,q\in\mathbb Z}h(t(3p+2))h(t(3q+1)).
$$
At $t=1/(3N)$ each double sum is $N^2$ by the two one-dimensional identities, so the answer is $3N^2$. The main term on $0<t\le1$ is $(2+1)\cdot2/(18t^2)=1/(3t^2)$, with an error bounded by $C_A t^A$ at each order. In the theorem's notation $D_K=2^{-1}\sqrt{4}=1$, $N\mathfrak b=2$, $N\mathfrak m=9$, and $\kappa=2/3$.

## Definitions and the estimate

Let $K$ be a number field with ring of integers $\mathcal O$ and degree $d=[K:\mathbb Q]$. Use all real embeddings and one embedding from each conjugate pair of complex embeddings to form $\iota:K\to V=\mathbb R^{r_1}\times\mathbb C^{r_2}$. This is the mixed embedding, with $\dim_{\mathbb R}V=r_1+2r_2=d$. Write $\lambda$ for product Lebesgue measure, using ordinary area at each complex place, and $D_K=2^{-r_2}\sqrt{\lvert\operatorname{disc}(K)\rvert}$. For a nonzero integral ideal $\mathfrak a$, write $N\mathfrak a=[\mathcal O:\mathfrak a]$. The covolume of a full lattice is the measure of any fundamental parallelepiped. We use the mixed ideal-lattice comparison $\operatorname{covol}_{\lambda}(\iota(\mathfrak a))=N\mathfrak a\,D_K$ from Chapter 17. Taking one translate of an $\iota(\mathcal O)$ fundamental cell per class modulo $\iota(\mathfrak a)$ gives a fundamental domain for $\iota(\mathfrak a)$. [Chapter 17, §17.4.18.1](17-behrends-sphere-lemma-and-host-geometry.md#174181-why-ideal-norm-is-a-covolume-ratio) · [Milne, *Algebraic Number Theory*, Proposition 4.26, pp. 79–80](https://www.jmilne.org/math/CourseNotes/ANT.pdf)

Fix a nonzero integral ideal $\mathfrak m$. A function $\psi:\mathcal O\to\mathbb C$ is periodic modulo $\mathfrak m$ if $a-b\in\mathfrak m$ implies $\psi(a)=\psi(b)$. Denote the descended function on the finite quotient by $\bar\psi$. Fix $f\in C_c^\infty(V,\mathbb C)$, meaning smooth with compact support. For a nonzero integral ideal $\mathfrak b$, put $S_{\mathfrak b}(t)=\sum_{\alpha\in\mathfrak b}\psi(\alpha) f(t\iota(\alpha))$ for $t>0$. This includes the summand at $\alpha=0$.

**Theorem (periodic ideal-lattice dilation) [Lean, read].** For these fixed $K,\mathfrak m,\psi,f$, set
$$
\kappa=\frac{\bigl(\sum_{r\in\mathcal O/\mathfrak m}\bar\psi(r)\bigr)\int_V f\,d\lambda}
{N\mathfrak m\,D_K}.
$$
For every nonzero integral $\mathfrak b$ with $\mathfrak b+\mathfrak m=\mathcal O$, and each integer $A\ge0$, some $C_{\mathfrak b,A}\ge0$ satisfies
$$
\left|S_{\mathfrak b}(t)-\frac{\kappa}{N\mathfrak b\,t^d}\right|\le C_{\mathfrak b,A}t^A
\qquad (0<t\le1).
$$
The quantifiers choose $\kappa$ before $\mathfrak b$, and $C_{\mathfrak b,A}$ after $\mathfrak b,A$. The fixed data are suppressed in the subscript on $C_{\mathfrak b,A}$. The theorem includes the unit modulus, whose quotient has one class.

## From residues to translated lattices

**Lemma (the finite quotient) [Lean, read].** Reduction induces an isomorphism of $\mathcal O$-modules $\mathfrak b/(\mathfrak b\mathfrak m)\simeq\mathcal O/\mathfrak m$. For each residue $r$ choose a lift $s_r\in\mathfrak b$. Then $(r,\beta)\mapsto s_r+\beta$ gives a bijection from $(\mathcal O/\mathfrak m)\times(\mathfrak b\mathfrak m)$ to the elements of $\mathfrak b$.

**Proof.** Choose $u\in\mathfrak b$, $v\in\mathfrak m$ with $u+v=1$. For any $a\in\mathcal O$, $ua$ belongs to $\mathfrak b$ and reduces to the residue of $a$. The kernel of reduction on $\mathfrak b$ is $\mathfrak b\cap\mathfrak m$. The product is contained in this intersection, and for any $x$ in the intersection the identity $x=ux+vx$ puts $x$ in the product. This proves the isomorphism. Given $\alpha\in\mathfrak b$, its residue fixes $r$ and the kernel identity gives $\beta=\alpha-s_r$ in $\mathfrak b\mathfrak m$. Conversely, reduction of $s_r+\beta$ recovers $r$, and subtraction of $s_r$ recovers $\beta$. The isomorphism is canonical, while the displayed bijection uses the chosen lifts. $\square$

**Lemma (support and reindexing) [Lean, read].** For each $t>0$ the nonzero terms of $S_{\mathfrak b}(t)$ form a finite set. With $L=\iota(\mathfrak b\mathfrak m)$ and $x_r=\iota(s_r)$ one has
$$
S_{\mathfrak b}(t)=\sum_{r\in\mathcal O/\mathfrak m}\bar\psi(r)
\sum_{\ell\in L} f(t(\ell+x_r)).
$$

**Proof.** If the support of $f$ lies in a closed ball of radius $R$ about zero, $f(t\iota(\alpha))\ne0$ puts $\iota(\alpha)$ in the ball of radius $R/t$. The image of $\mathcal O$ is a closed discrete lattice. In lattice coordinates a bounded set lies in a bounded box, which contains only finitely many integer vectors. Injectivity of $\iota$ gives finiteness for $\mathcal O$ and for the summands on $\mathfrak b$. In each translated lattice the same argument uses the bounded set $t^{-1}\operatorname{supp}(f)-x_r$. Thus regrouping by the bijection is an exchange of finitely supported sums at each fixed $t$. The general source lemma `tsum_ideal_eq_sum_classes` uses unordered summability of the original weighted family and the product-index summation rule, then changes the outer sum to a finite sum. Here compact support also settles each unweighted inner sum, even for a class whose weight is zero. Since $\beta\in\mathfrak b\mathfrak m\subseteq\mathfrak m$, periodicity replaces $\psi(s_r+\beta)$ by $\bar\psi(r)$. Finally $\beta\mapsto\iota(\beta)$ is a bijection onto $L$, and additivity identifies $\iota(s_r+\beta)=x_r+\iota(\beta)$. This last reindexing is `tsum_idealLattice` in the source. $\square$

## Rapid remainder for a translated full lattice

**Lemma [Lean, read].** Let $W$ be a finite-dimensional real normed vector space with its Borel measurable structure, $\mu$ an additive Haar measure, and $L$ a full lattice. Write $n=\dim_{\mathbb R}W$. For $f\in C_c^\infty(W,\mathbb C)$ and an integer $A\ge0$, there is a constant $C_{L,f,A}$ such that, for every $x_0\in W$ and every $0<t\le1$,
$$
\left|\sum_{\ell\in L}f(t(\ell+x_0))-
  \frac{\int_W f\,d\mu}{\operatorname{covol}_\mu(L)t^n}\right|
 \le C_{L,f,A}t^A .
$$

**Euclidean proof.** Work first in Euclidean coordinates with Lebesgue measure. The zero-dimensional case is exact, since there is one point and its mass is the covolume. In positive dimension define the dual lattice $L^\vee=\{y:\langle y,\ell\rangle\in\mathbb Z\text{ for all }\ell\in L\}$ and $\widehat f(y)=\int f(x)e^{-2\pi i\langle x,y\rangle}\,dx$. If the columns of $B$ are a lattice basis then $L=B\mathbb Z^n$ and $L^\vee=B^{-T}\mathbb Z^n$. The Poisson summation input for a Schwartz function $g$ with translation $x_0$ is
$$
\sum_{\ell\in L}g(\ell+x_0)
 =\frac{1}{\operatorname{covol}(L)}
   \sum_{y\in L^\vee}\widehat g(y)e^{2\pi i\langle y,x_0\rangle}.
$$
Both sides are absolutely summable. This is the named input `Formalism.H.poissonSchwartz` [Lean]. Classically the formula on $L$ follows from the integer-lattice identity applied to $z\mapsto g(Bz+x_0)$. On $\mathbb Z^n$ the one-dimensional formula can be applied in each coordinate, with absolute convergence and exchange ensured by Schwartz decay of the function and its partial Fourier transforms. The change of variables contributes $\lvert\det B\rvert^{-1}$ and sends the dual frequencies to $B^{-T}\mathbb Z^n$. [DLMF §1.8(iv), (1.8.14)](https://dlmf.nist.gov/1.8.E14)

Apply it to $g(x)=f(tx)$, which is again smooth and compactly supported. The substitution $u=tx$ in the transform gives $\widehat g(y)=t^{-n}\widehat f(y/t)$. The Jacobian is $t^n$ because every real coordinate scales by $t$. At $y=0$ the phase is $1$ and $\widehat f(0)=\int f$, yielding exactly the displayed main term. For $y\ne0$ the phases have absolute value $1$ for every $x_0$, so after subtracting the main term the absolute remainder is bounded by
$$
\frac{t^{-n}}{\operatorname{covol}(L)}
  \sum_{y\in L^\vee\setminus\{0\}} |\widehat f(y/t)|.
$$
For any positive integer $k$ there is a $D_k$ with $|\widehat f(z)|\le D_k\|z\|^{-k}$ for $z\ne0$. For instance take a coordinate $j$ with $|z_j|\ge\|z\|/\sqrt n$ and integrate by parts $k$ times in that coordinate. Compact support kills the boundary terms, giving $D_k=(\sqrt n/(2\pi))^k\max_j\|\partial_j^k f\|_{L^1}$. The source uses the order-$k$ decay seminorm of the Schwartz transform.

Choose $k=A+2n+1$, as in the source once the dual rank is identified with $n$. The sum of $\|y\|^{-k}$ over $y\ne0$ converges. Indeed, in the integer coordinates of the dual basis, norm equivalence bounds the number of vectors of norm at most $R$ by a constant times $(1+R)^n$, and the dyadic shells for $R\ge1$ give a geometric series with ratio $2^{n-k}<1$. The nonzero vectors of norm less than one are finite. We obtain the bound
$$
\frac{D_k}{\operatorname{covol}(L)}
   \left(\sum_{y\in L^\vee\setminus\{0\}}\|y\|^{-k}\right)t^{k-n}
\le C_{L,f,A}t^A.
$$
The last inequality uses $t\le1$ and $k-n\ge A$. The coefficient involves the fixed lattice and function and is independent of $x_0$.

**Transport to Haar measure.** Take a real linear isomorphism $e:\mathbb R^n\to W$, and let $\nu$ be the pushforward of Lebesgue measure. Apply the Euclidean estimate to $e^{-1}L$, $f\circ e$ and $e^{-1}x_0$. Reindex the lattice via $e$, which commutes with scalar multiplication and addition. The pushforward transports the integral and sends a fundamental parallelepiped for $e^{-1}L$ to one for $L$, so their respective covolumes agree. Any additive Haar measure $\mu$ on $W$ is $c\nu$ for some $c>0$. Both the integral and the covolume are multiplied by $c$, so the ratio in the lemma is independent of that choice. In particular the same constant works for all translations after the measure comparison. $\square$

## Proof of the theorem

Apply the lemma with $L=\iota(\mathfrak b\mathfrak m)$ and $\mu=\lambda$. The ideal product is nonzero, and its lattice has real dimension $d$. Multiplicativity of the ideal norm gives
$$
\operatorname{covol}_\lambda(L)=N(\mathfrak b\mathfrak m)D_K
=N\mathfrak b\,N\mathfrak m\,D_K .
$$
Use the bound at each $x_r$ in the residue decomposition. The sum of the zero-frequency contributions is
$$
\frac{\sum_r\bar\psi(r)\int_V f\,d\lambda}
{N\mathfrak b\,N\mathfrak m\,D_K,t^d}
=\frac{\kappa}{N\mathfrak b\,t^d}.
$$
The remaining finite sum is bounded by $C_{L,f,A}\bigl(\sum_r|\bar\psi(r)|\bigr)t^A$. The weight mass is independent of the lifts. The analytic constant comes from the lattice with this $\mathfrak b$, so it is selected only after $\mathfrak b,A$ are given. There is one real dilation factor per real embedding and two per complex embedding, accounting for the exponent $d$. $\square$

## Notes on the hypotheses and the source

**Deleting coprimality.** In general the map $\mathfrak b/(\mathfrak b\mathfrak m)\to\mathcal O/\mathfrak m$ has kernel $(\mathfrak b\cap\mathfrak m)/(\mathfrak b\mathfrak m)$ and image $(\mathfrak b+\mathfrak m)/\mathfrak m$. Over $\mathbb Q$, take $\mathfrak b=2\mathbb Z$ and $\mathfrak m=4\mathbb Z$. Reduction sends the classes $0,2,4,6$ modulo $8\mathbb Z$ to $0,2,0,2$ modulo $4\mathbb Z$. The kernel has two elements and the image misses both odd residues, even though both quotients have size four. Give even residues weight $1$ and odd residues weight $-1$, and use $f=h$ above. The sum of weights over the full quotient is zero. On $\mathfrak b$, all weights are $1$, so $S_{\mathfrak b}(t)=\sum_k h(2tk)$. At $t=1/(2N)$ this is exactly $N$. The putative bound at order $A=0$ with the full-quotient coefficient $\kappa=0$ would therefore fail. The four classes of $\mathfrak b/(\mathfrak b\mathfrak m)$ still have covolume $8$ each and all carry weight $1$, giving the actual leading term $1/(2t)$.

**Where the common coefficient is used.** The theorem fixes $\kappa$ for a given periodic weight and window. The published [coprime-representative companion](17-coprime-class-representatives.md#using-the-choice-in-the-continuation) explains how the classwise radii turn the denominator into one common smoothing parameter and why the same witness can be used for two choices of class representatives. Chapter 18 uses that comparison in its [continuation argument](18-ray-class-l-nonvanishing.md#from-the-smoothed-lattice-estimate-to-the-entire-continuation).

**Reading scope.** The joined Alpöge–Claude archive A2 has SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Under `lean/src/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/` the bodies read are `IdealSumPeriodicDilate.lean:8–149`, `LatticeSumDilateHaarAsymptotic.lean:8–62` and `ZlatticeTsumDilateSubIntegralLeRapid.lean:10–88`, together with the two forwarding declarations. The deeper `Formalism.H.poissonSchwartz` and `Formalism.H.dualIsLattice` supply the Poisson identity and the full dual lattice at the interface. The declaration map records these inherited inputs and the Mathlib calls. The chapter records a classical author proof and local source reading. Independent mathematical review, Lean kernel replay and reachability from Main remain unverified here. [Pinned declaration map](../sources/SOURCES.md#ch17-periodic-ideal-lattice-sources)
