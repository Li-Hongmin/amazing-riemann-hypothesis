# Siegel’s lemma: small integer solutions of linear systems

A homogeneous linear system with more unknowns than equations has a nonzero rational solution, hence a nonzero integer solution. Siegel’s lemma says how small that integer solution can be taken. It is the counting tool behind auxiliary-function constructions in Diophantine approximation and transcendence. In this chapter it is the arithmetic counterpart of the lattice companions on [successive minima](./09-minkowski-second-theorem.md) and [duality and transference](./09-euclidean-lattice-transference.md): those pages bound short vectors of a lattice through volume, this page bounds a short vector of the specific lattice $\ker A\cap\mathbb Z^N$ through the size of the coefficients. The Siegel zero runs of Chapter 4 concern a different object, Siegel’s theorem on exceptional real zeros of Dirichlet $L$-functions, and are not cited here.

Throughout, $M<N$ are positive integers, $A=(a_{ij})$ is an $M\times N$ matrix, and the height of $x\in\mathbb Z^N$ is $|x|=\max_j|x_j|$. We write $\lfloor t\rfloor$ for the integer part of a real $t\ge0$.

## Two hand calculations

**One equation in three unknowns.** Take $3x_1+5x_2-7x_3=0$, so $N=3$, $M=1$ and the coefficient bound is $A=7$. The theorem below promises a nonzero integer solution of height at most $(NA)^{M/(N-M)}=21^{1/2}<4.6$, so of height at most $4$. Searching heights $1$ and $2$ by hand: height $1$ requires $3x_1+5x_2\in\{0,\pm7\}$ with $|x_1|,|x_2|\le1$, impossible since $3x_1+5x_2\in\{0,\pm2,\pm3,\pm5,\pm8\}$. At height $2$, $x=(1,-2,-1)$ gives $3-10+7=0$. The minimal height is $2$.

**Two equations in four unknowns.** Take
$$
\begin{aligned}
x_1+2x_2+3x_3+4x_4&=0,\\
2x_1+3x_2+x_3+5x_4&=0,
\end{aligned}
$$
so $N=4$, $M=2$, $A=5$ and the promised height is $(NA)^{M/(N-M)}=20$. The solution space is the kernel of a rank-two matrix, a plane. Subtracting twice the first equation from the second gives $-x_2-5x_3-3x_4=0$, so $x_2=-5x_3-3x_4$ and then $x_1=-2x_2-3x_3-4x_4=7x_3+2x_4$. Every integer solution is $x=x_3(7,-5,1,0)+x_4(2,-3,0,1)$ with $x_3,x_4\in\mathbb Z$. The height of this vector is $\max(|7x_3+2x_4|,|5x_3+3x_4|,|x_3|,|x_4|)$. With $(x_3,x_4)=(1,-2)$ it is $\max(3,1,1,2)=3$, giving $x=(3,1,1,-2)$: indeed $3+2+3-8=0$ and $6+3+1-10=0$. No solution has height $1$ or $2$: such a solution needs $|x_3|,|x_4|\le2$ and $|7x_3+2x_4|\le2$; for $x_3=\pm1$ the quantity $7x_3+2x_4$ lies in $\pm[3,11]$, for $x_3=\pm2$ in $\pm[10,18]$, and for $x_3=0$ the conditions $|2x_4|\le2$, $|3x_4|\le2$ force $x_4=0$. The minimal height is $3$, far below the bound $20$. The script in the run directory confirms both minima by exhaustive search.

A third example shows the bound can be nearly attained. For $x_1-3x_2=0$, $x_3-3x_4=0$, with $N=4$, $M=2$, $A=3$, every solution is $(3t,t,3u,u)$ and the minimal height is $3$. The bound is $(4\cdot3)^{1}=12$. The family in the sharpness section shows that the exponent $1=M/(N-M)$ in this bound cannot be lowered.

## Definitions

A lattice point $x\in\mathbb Z^N$ is a **solution** of the system if $Ax=0$. The set $\Lambda=\ker_{\mathbb R}A\cap\mathbb Z^N$ of solutions is a subgroup of $\mathbb Z^N$. Since $A$ has rational entries, $\ker_{\mathbb Q}A$ has dimension at least $N-M$, and clearing denominators in a rational basis gives $N-M$ linearly independent integer solutions. So $\Lambda$ has rank at least $N-M$, with equality exactly when $A$ has rank $M$.

For a number field $K$ of degree $d$ with ring of integers $\mathcal O_K$, the $d$ field embeddings $\sigma_1,\ldots,\sigma_d\colon K\to\mathbb C$ are distinct, and the trace is $\operatorname{Tr}_{K/\mathbb Q}(\beta)=\sum_k\sigma_k(\beta)$, a rational number that is an integer for $\beta\in\mathcal O_K$. The **house** of $\beta\in K$ is $\lceil\beta\rceil=\max_k|\sigma_k(\beta)|$. An **integral basis** is a $\mathbb Z$-basis $\omega_1,\ldots,\omega_d$ of $\mathcal O_K$; it is also a $\mathbb Q$-basis of $K$. The matrix $\Omega=(\sigma_k(\omega_l))_{k,l}$ is invertible, because $\det(\Omega)^2$ is the discriminant of $K$, a nonzero integer. These facts are standard algebraic number theory; the chapter uses them without reproof and cites them below.

## The basic lemma

**Theorem 1 [Expository] (Siegel’s lemma).** Let $M<N$ and let $A=(a_{ij})$ be an $M\times N$ integer matrix, not the zero matrix, with $|a_{ij}|\le A$ for all $i,j$, where $A\ge1$ is a real number. Then there is $x\in\mathbb Z^N$, $x\neq0$, with $Ax=0$ and
$$
|x|=\max_j|x_j|\le (NA)^{M/(N-M)}.
$$
If $A$ is the zero matrix, every $x$ is a solution and $x=e_1$ has height $1$. The hypothesis $A\ge1$ is harmless: a nonzero integer matrix has an entry of absolute value at least $1$.

*Proof.* Put $B=\lfloor (NA)^{M/(N-M)}\rfloor$. Since $NA\ge1$, we have $(NA)^{M/(N-M)}\ge1$, so $B\ge1$.

*Boxes.* Let $\mathcal X=\{x\in\mathbb Z^N: 0\le x_j\le B\text{ for all }j\}$. It has exactly $(B+1)^N$ elements.

*Values.* For $x\in\mathcal X$ and each row $i$, split the row into its positive and negative coefficients: $P_i=\sum_{a_{ij}>0}a_{ij}$ and $Q_i=\sum_{a_{ij}<0}|a_{ij}|$. Then $P_i+Q_i\le NA$, and
$$
-Q_iB\le L_i(x)=\sum_{j}a_{ij}x_j\le P_iB .
$$
So $L_i(x)$ is an integer in an interval containing at most $P_iB+Q_iB+1\le NAB+1$ integers. The vector $(L_1(x),\ldots,L_M(x))=Ax$ therefore takes at most $(NAB+1)^M$ values on $\mathcal X$.

*The strict inequality.* We claim $(B+1)^N>(NAB+1)^M$. By the definition of the integer part, $B+1>(NA)^{M/(N-M)}$. Raising both sides to the positive power $N-M$ gives $(B+1)^{N-M}>(NA)^M$. Multiply by $(B+1)^M>0$:
$$
(B+1)^N>(NA)^M(B+1)^M=\bigl(NA(B+1)\bigr)^M=(NAB+NA)^M\ge(NAB+1)^M,
$$
the last step because $NA\ge1$ and $t\mapsto t^M$ is increasing on $t\ge0$. This is the only place where $A\ge1$ enters, and the strictness comes from the strict inequality $B+1>(NA)^{M/(N-M)}$, which holds whether or not $(NA)^{M/(N-M)}$ is an integer.

*Pigeonhole.* There are more points of $\mathcal X$ than possible values of $Ax$, so two distinct points $x',x''\in\mathcal X$ satisfy $Ax'=Ax''$. Put $x=x'-x''$. Then $x\neq0$, $Ax=0$, $x\in\mathbb Z^N$, and each coordinate is a difference of two integers in $[0,B]$, so $|x_j|\le B\le(NA)^{M/(N-M)}$. $\square$

**Remarks on the constant.** The proof gives slightly more: $|x|\le B=\lfloor (NA)^{M/(N-M)}\rfloor$. Published statements of the lemma differ from one another by at most an additive $1$ in the bound; the integer-part form is the sharpest output of this counting argument. The count $NAB+1$ can be replaced by $(P_i+Q_i)B+1$ row by row, which improves the constant when rows are sparse, but not the exponent. In the one-equation example above, $P_1=8$, $Q_1=7$, and the box argument with $B=4$ compares $5^3=125$ boxes with at most $15\cdot4+1=61$ values.

## The number-field version

Let $K$ be a number field of degree $d$ with integral basis $\omega_1,\ldots,\omega_d$. Let $\omega_1^*,\ldots,\omega_d^*\in K$ be the **trace-dual basis**, defined by $\operatorname{Tr}_{K/\mathbb Q}(\omega_l\omega_k^*)=\delta_{lk}$. It exists because the trace form $(\beta,\gamma)\mapsto\operatorname{Tr}(\beta\gamma)$ has Gram matrix $\Omega^T\Omega$ in the basis $\omega$, and $\det(\Omega^T\Omega)=\det(\Omega)^2\neq0$. Define two constants of the field and basis:
$$
c_K=\max_{k}\sum_{m=1}^d|\sigma_m(\omega_k^*)|,\qquad
C_K=\max_{l,k}\sum_{m=1}^d|\sigma_m(\omega_l)\,\sigma_m(\omega_k^*)|,\qquad
w_K=\max_l\lceil\omega_l\rceil .
$$

**Lemma 2 [Expository] (coordinates through the trace).** For $\beta\in\mathcal O_K$ write $\beta=\sum_k b_k\omega_k$ with $b_k\in\mathbb Z$. Then $b_k=\operatorname{Tr}(\beta\omega_k^*)$ and $|b_k|\le c_K\lceil\beta\rceil$.

*Proof.* $\operatorname{Tr}(\beta\omega_k^*)=\sum_l b_l\operatorname{Tr}(\omega_l\omega_k^*)=b_k$. Then $|b_k|=|\sum_m\sigma_m(\beta)\sigma_m(\omega_k^*)|\le\lceil\beta\rceil\sum_m|\sigma_m(\omega_k^*)|\le c_K\lceil\beta\rceil$, using that each $\sigma_m$ is a ring homomorphism. $\square$

**Theorem 3 [Expository] (Siegel’s lemma over a number field, rational unknowns).** Let $\alpha_{ij}\in\mathcal O_K$ for $1\le i\le M$, $1\le j\le N$, not all zero, with $\lceil\alpha_{ij}\rceil\le H$, and suppose $N>dM$. Then there is $x\in\mathbb Z^N$, $x\neq0$, with $\sum_j\alpha_{ij}x_j=0$ for every $i$ and
$$
|x|\le\bigl(N c_K H\bigr)^{dM/(N-dM)} .
$$

*Proof.* Write $\alpha_{ij}=\sum_{k=1}^d a_{ijk}\omega_k$ with $a_{ijk}\in\mathbb Z$. For $x\in\mathbb Z^N$,
$$
\sum_j\alpha_{ij}x_j=\sum_k\Bigl(\sum_j a_{ijk}x_j\Bigr)\omega_k ,
$$
and since $\omega_1,\ldots,\omega_d$ are $\mathbb Q$-linearly independent, this vanishes if and only if $\sum_j a_{ijk}x_j=0$ for all $k$. So the $M$ equations over $\mathcal O_K$ are equivalent to $dM$ equations over $\mathbb Z$ in the same $N$ unknowns. By Lemma 2, $|a_{ijk}|\le c_KH$, and the new matrix is nonzero because some $\alpha_{ij}\neq0$ has a nonzero coordinate. Theorem 1 with $dM$ in place of $M$ and $c_KH$ in place of $A$ gives the bound; note $c_KH\ge1$ automatically for a nonzero integer matrix, and if $c_KH<1$ we could enlarge $H$ without changing the hypothesis, since Theorem 1 only needs an upper bound. $\square$

**Theorem 4 [Expository] (unknowns in $\mathcal O_K$).** Under the same hypotheses but with only $N>M$, there is $x\in\mathcal O_K^N$, $x\neq0$, with $\sum_j\alpha_{ij}x_j=0$ for every $i$ and
$$
\lceil x_j\rceil\le d\,w_K\,\bigl(dN\,C_K H\bigr)^{M/(N-M)}\quad\text{for every }j .
$$

*Proof.* Write the unknowns as $x_j=\sum_{l=1}^d y_{jl}\omega_l$ with $y_{jl}\in\mathbb Z$, so there are $dN$ integer unknowns. For each $i,j,l$ expand the algebraic integer $\alpha_{ij}\omega_l=\sum_k b_{ijlk}\omega_k$ with $b_{ijlk}\in\mathbb Z$. Then
$$
\sum_j\alpha_{ij}x_j=\sum_{j,l}y_{jl}\alpha_{ij}\omega_l=\sum_k\Bigl(\sum_{j,l}b_{ijlk}y_{jl}\Bigr)\omega_k ,
$$
which vanishes if and only if $\sum_{j,l}b_{ijlk}y_{jl}=0$ for all $i,k$: a system of $dM$ integer equations in $dN$ unknowns, with $dM<dN$. By Lemma 2 applied to $\beta=\alpha_{ij}\omega_l$ and the product formula for embeddings,
$$
|b_{ijlk}|=\Bigl|\sum_m\sigma_m(\alpha_{ij})\sigma_m(\omega_l)\sigma_m(\omega_k^*)\Bigr|\le H\sum_m|\sigma_m(\omega_l)\sigma_m(\omega_k^*)|\le C_KH .
$$
Theorem 1 gives $y\neq0$ in $\mathbb Z^{dN}$ with $|y|\le(dN\,C_KH)^{dM/(dN-dM)}=(dN\,C_KH)^{M/(N-M)}$. Since the $\omega_l$ are linearly independent, $y\neq0$ gives $x\neq0$. Finally $|\sigma_m(x_j)|\le\sum_l|y_{jl}||\sigma_m(\omega_l)|\le d\,w_K|y|$. $\square$

The constants pay for three things: the integral basis through $w_K$, the trace-dual basis through $c_K$ or $C_K$, and the number of embeddings $d$, which multiplies the number of equations in Theorem 3 and the number of unknowns in Theorem 4. In Theorem 3 the exponent degrades from $M/(N-M)$ to $dM/(N-dM)$ because the unknowns stay rational; in Theorem 4 the exponent is the same as over $\mathbb Z$ because the unknowns are allowed to be algebraic integers.

**Example in $\mathbb Q(i)$.** Here $d=2$, $\omega=(1,i)$, $\operatorname{Tr}(1)=2$, $\operatorname{Tr}(i)=0$, $\operatorname{Tr}(i\cdot i)=-2$, so the trace-dual basis is $\omega^*=(1/2,-i/2)$ and $c_K=1$, $C_K=1$, $w_K=1$. For the single equation $(1+i)x_1+2x_2+ix_3=0$ we have $N=3$, $M=1$, $H=\max(\lceil 1+i\rceil,\lceil 2\rceil,\lceil i\rceil)=\max(\sqrt2,2,1)=2$, and $N=3>dM=2$. Expanding in the basis $(1,i)$ gives the two integer equations $x_1+2x_2=0$ and $x_1+x_3=0$, so every integer solution is $t(2,-1,-2)$, of minimal height $2$. Theorem 3 promises height at most $(3\cdot1\cdot2)^{2/(3-2)}=36$.

## Sharpness of the exponent

**Proposition 5 [Expository] (a family attaining $A^{M/(N-M)}$).** Let $r,s\ge1$ and an integer $A\ge2$. Put $N=r(s+1)$, $M=rs$, so $N-M=r$ and $M/(N-M)=s$. Group the unknowns into $r$ chains $y_{k,0},\ldots,y_{k,s}$ ($1\le k\le r$) and impose
$$
y_{k,t}-A\,y_{k,t+1}=0\qquad(1\le k\le r,\ 0\le t<s).
$$
This is a system of $M$ equations in $N$ unknowns with coefficients bounded by $A$. Every nonzero integer solution has height at least $A^s=A^{M/(N-M)}$, and $A^s$ is attained.

*Proof.* In chain $k$, $y_{k,t}=A^{s-t}y_{k,s}$ for all $t$, so the chain is $y_{k,s}(A^s,A^{s-1},\ldots,1)$. A nonzero solution has some $y_{k,s}\neq0$, hence $|y_{k,0}|=A^s|y_{k,s}|\ge A^s$. Taking $y_{1,s}=1$ and all other $y_{k,s}=0$ gives height exactly $A^s$. $\square$

The bound of Theorem 1 for this family is $(NA)^s$, so the lemma is sharp up to the factor $N^{s}$, and no bound of the form $c(N,M)A^{\theta}$ with $\theta<M/(N-M)$ can hold whenever $N-M$ divides $M$. In particular, for $N=M+1$ the exponent $M$ is necessary for every $M$. The examples $(N,M,A)=(2,1,A)$ and $(4,2,3)$ are the cases $(r,s)=(1,1)$ and $(2,1)$; the one-chain case $(r,s)=(1,2)$ is $x_1-Ax_2=0$, $x_2-Ax_3=0$ with minimal solution $(A^2,A,1)$.

## Note: the geometric form of Bombieri and Vaaler

Bombieri and Vaaler replaced the pigeonhole count by the geometry of numbers. Suppose $A$ has rank $M$, so that $V=\ker_{\mathbb R}A$ has dimension $N-M$ and $\Lambda=V\cap\mathbb Z^N$ is a lattice of rank $N-M$ spanning $V$. Let $\lambda_1\le\cdots\le\lambda_{N-M}$ be the successive minima of $\Lambda$ with respect to the body $Q=[-1,1]^N\cap V$, which is compact, convex, symmetric about $0$ and has nonempty interior in $V$ because $V$ meets the open cube. Then $\lambda_1$ is the smallest height of a nonzero solution. Their statement is
$$
\prod_{i=1}^{N-M}\lambda_i\le\frac{\sqrt{\det(AA^T)}}{D},
$$
where $D$ is the greatest common divisor of the $M\times M$ minors of $A$, and in particular $\min_{x\in\Lambda\setminus0}|x|=\lambda_1\le\bigl(\sqrt{\det(AA^T)}/D\bigr)^{1/(N-M)}$. The steps are as follows.

1. **Minkowski’s second theorem in $V$** [consumed from the published companion]. Applied to the lattice $\Lambda$ and the body $Q$ inside the $(N-M)$-dimensional Euclidean space $V$, it gives $\operatorname{vol}_V(Q)\prod_i\lambda_i\le2^{N-M}\operatorname{covol}(\Lambda)$. This is the upper inequality of [Minkowski’s second theorem on successive minima](./09-minkowski-second-theorem.md), used for a lattice and body in $V$ with the volume normalized by any orthonormal coordinates of $V$.
2. **Vaaler’s cube-slicing inequality** [cited, not proved here]. Every $(N-M)$-dimensional linear section of $[-1,1]^N$ has $(N-M)$-volume at least $2^{N-M}$. Hence $\prod_i\lambda_i\le\operatorname{covol}(\Lambda)$.
3. **Covolume of the solution lattice** [cited, not proved here]. For a rational subspace $V$ the primitive lattices $V\cap\mathbb Z^N$ and $V^\perp\cap\mathbb Z^N$ have the same covolume, and the row lattice $A^T\mathbb Z^M$ is a full-rank sublattice of $V^\perp\cap\mathbb Z^N$ of index $D$. Since $\operatorname{covol}(A^T\mathbb Z^M)=\sqrt{\det(AA^T)}$ by the Gram-determinant formula (Chapter 9 §9.4.1), $\operatorname{covol}(\Lambda)=\sqrt{\det(AA^T)}/D$.
4. **Comparison with Theorem 1** [proved here]. Hadamard’s inequality bounds $\det(AA^T)$ by the product of the squared row lengths: if $AA^T=G$ is the Gram matrix of the rows $a_1,\ldots,a_M$, then $\det G=\prod_i\|a_i^{\perp}\|^2$ where $a_i^\perp$ is the component of $a_i$ orthogonal to $a_1,\ldots,a_{i-1}$ (Gram–Schmidt), and $\|a_i^\perp\|\le\|a_i\|\le\sqrt N A$. Hence $\sqrt{\det(AA^T)}\le(\sqrt N A)^M$ and $D\ge1$, so $\lambda_1\le(\sqrt NA)^{M/(N-M)}$, which improves the factor $N$ of Theorem 1 to $\sqrt N$ and adds the product over all $N-M$ minima.

For the two-equation example above, $AA^T=\begin{pmatrix}30&31\\31&39\end{pmatrix}$, $\det(AA^T)=209$, the six $2\times2$ minors are $-1,-5,-3,-7,-2,11$ with $D=1$, so the geometric bound on $\lambda_1$ is $(\sqrt{209})^{1/2}=209^{1/4}\approx3.80$, which forces the minimal height to be at most $3$, equal to the true value $3$, against the pigeonhole bound $20$; the bound $\sqrt{209}\approx14.5$ is the one for the product $\lambda_1\lambda_2$. For the one-equation example, $\det(AA^T)=9+25+49=83$ and $D=1$, so $\lambda_1\le83^{1/4}\approx3.02$, which already forces the minimal height to be at most $3$, against the pigeonhole bound $4$ and the true value $2$.

Step 1 is the only step consumed from a proof in this book. Steps 2 and 3 are classical inputs with the references below. Step 4 is complete above. The archive behind this book has no declaration of Siegel’s lemma, of Vaaler’s inequality, or of the covolume identity of step 3; see the reading note at the end.

## Where the lemma is used

**Thue, Siegel, Roth.** In the proof of Roth’s theorem on approximation of algebraic numbers, an auxiliary polynomial in several variables is required to vanish to high order at a chosen point. The vanishing conditions are homogeneous linear equations in the unknown coefficients with algebraic-integer coefficients of controlled house, and the number of unknowns exceeds the number of conditions by a fixed proportion. Siegel’s lemma, in the number-field form, produces nonzero integer coefficients whose size is bounded by a power of the coefficient height, and this bound is what makes the later nonvanishing step work. Thue used the counting argument implicitly in 1909; Siegel stated it as a lemma in 1929.

**Gelfond and Schneider.** The 1934 proofs of the transcendence of $\alpha^\beta$ for algebraic $\alpha\neq0,1$ and algebraic irrational $\beta$ construct an auxiliary function, a polynomial in $z$ and $\alpha^{z}$ or in $\alpha^{z}$ and $\alpha^{\beta z}$, with integer coefficients not all zero, vanishing at many points of the form $z=u+v\beta$ with small integers $u,v$. The vanishing conditions are again linear in the $c_{ab}$ with algebraic coefficients, and Siegel’s lemma supplies small nonzero coefficients. This chapter only records the attribution; the transcendence proofs themselves are not developed here.

## Reading the archive and the pinned Mathlib

The archive behind this book was searched for statements of Siegel’s lemma, of small-solution bounds for integer linear systems, and of the Bombieri–Vaaler inequality. None exists. The nearest bodies are:

- The pigeonhole principle. The pinned Mathlib proves `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` by contradiction from the injective cardinality bound, and `Fintype.exists_ne_map_eq_of_card_lt` as its universal-set instance. The archive uses the `Fintype` form in the adapted-basis construction of the successive-minima companion and the `Finset` form in a real-interval separation lemma. Both are consumers of the principle, not statements about linear systems.
- The height-Minkowski bound `max_slope_minkowski`. It proves an upper bound for the maximal slope of a Hermitian $\mathcal O_K$-lattice from a lower bound on the average logarithmic norm of its nonzero vectors, through the arithmetic-geometric mean inequality and the slope-theoretic Minkowski bound. It is a slope inequality, not an existence statement for solutions of a linear system, and the heights are Hermitian norms, not the sup norm used here.

So every theorem on this page is [Expository]. The chapter registers the pinned declarations read in the [source map](../sources/SOURCES.md#ch09-siegel-lemma-sources) and changes no status in the deep P9 slope and height entries.

## References and scope

- Carl Ludwig Siegel, *Über einige Anwendungen diophantischer Approximationen*, Abhandlungen der Preußischen Akademie der Wissenschaften, Physikalisch-mathematische Klasse 1929, Nr. 1; reprinted in *Gesammelte Abhandlungen* I, Springer, 1966, pp. 209–266. The lemma is stated on p. 213 of the reprint. The reprint page is taken from Evertse’s citation and the Wikipedia reference below; the original was not read for this chapter.
- Axel Thue, *Über Annäherungswerte algebraischer Zahlen*, J. reine angew. Math. 135 (1909), 284–305. The counting argument appears implicitly at pp. 288–289, as cited by Evertse.
- Enrico Bombieri and Jeffrey Vaaler, *On Siegel’s lemma*, Inventiones Mathematicae 73 (1983), 11–32. The integer statement with $\sqrt{\det(AA^T)}/D$ is cited as Theorem 1 in the secondary literature; Evertse recalls Theorem 3 (the adelic Minkowski step) and Theorem 9 (the number-field version with the discriminant constant). The article body was not read for this chapter.
- Jeffrey Vaaler, *A geometric inequality with applications to linear forms*, Pacific Journal of Mathematics 83 (1979), no. 2, 543–553. Every $k$-dimensional central section of the unit-volume cube has $k$-volume at least $1$.
- Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, New Mathematical Monographs 4, Cambridge University Press, 2006. §2.9 “Siegel’s lemma”, pp. 72–80; §C.2 “Minkowski’s second theorem”, pp. 608 ff.; Chapter 6 “Roth’s theorem”, pp. 150–175. Section numbers and pages are from the published table of contents; the internal lemma numbers were not checked.
- Jan-Hendrik Evertse, *A variation on Siegel’s lemma*, appendix to R. G. Ferretti, *Quantitative Diophantine approximations on projective varieties*. Recalls Bombieri–Vaaler Theorems 3 and 9 and the Siegel and Thue attributions.

This page proves Theorems 1, 3, 4 and Proposition 5 completely and proves step 4 of the Bombieri–Vaaler note. It cites steps 2 and 3 of that note and does not prove the full Bombieri–Vaaler theorem or any transcendence result.
