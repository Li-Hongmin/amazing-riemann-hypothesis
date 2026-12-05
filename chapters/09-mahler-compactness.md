# Mahler’s compactness criterion for unimodular lattices

A lattice of covolume one in $\mathbb R^d$ can be deformed in many ways, but there is only one way to leave every compact set of such lattices: a nonzero lattice vector must become arbitrarily short. Volume is fixed, so a very short vector forces the lattice to spread out in the complementary directions. In the modular picture for $d=2$ this is the walk up the cusp. Mahler proved that this is the only obstruction. The P9 interfaces of [Chapter 9](./09-heights-slopes-and-near-orthogonality.md) use a Hermitian, conditional form of the same statement: a uniform lower bound for the lengths of nonzero lattice vectors puts every lattice and its archimedean frame into finitely many orbits with compact representatives. This page proves the Euclidean criterion on $X_d=\mathrm{SL}_d(\mathbb R)/\mathrm{SL}_d(\mathbb Z)$ in full and then compares it, item by item, with the archived Hermitian interfaces. The two are related but neither is a special case of the other, and no equivalence between them is claimed.

The published [Minkowski’s second theorem](./09-minkowski-second-theorem.md) is used only in a remark, and dual lattices are left to the [transference companion](./09-euclidean-lattice-transference.md). The basis lemma that the criterion really needs is proved below from first principles.

## Five hand calculations

Throughout, $\|x\|$ is the Euclidean norm and a lattice vector is called short when its length is small.

- **Dimension one.** A lattice in $\mathbb R$ is $a\mathbb Z$ with $a>0$, and its covolume is $a$. The only lattice of covolume one is $\mathbb Z$, so $X_1=\mathrm{SL}_1(\mathbb R)/\mathrm{SL}_1(\mathbb Z)$ is a single point and the criterion holds trivially. Without the normalization the lattices $a\mathbb Z$ with $a\ge 1$ have no nonzero vector shorter than $1$, but $a$ is unbounded. The covolume is the obstruction, and the last item below shows this in every dimension.
- **The cusp family.** For $t>0$ let $\Lambda_t=a_t\mathbb Z^2$ with $a_t=\mathrm{diag}(t,t^{-1})\in\mathrm{SL}_2(\mathbb R)$. The vector $a_t(m,n)$ has squared length $t^2m^2+t^{-2}n^2$. Let $t\ge 1$. If $m\ne 0$ the squared length is at least $t^2\ge t^{-2}$. If $m=0$ and $n\ne 0$ it is at least $t^{-2}$, with equality at $(0,1)$. Hence the shortest nonzero vector of $\Lambda_t$ has length $t^{-1}$, and by symmetry it has length $\min(t,t^{-1})$ for every $t>0$. For $1\le t\le T$ the lengths stay at least $T^{-1}$, and the family is the image of a compact interval under a continuous map. For $t\to\infty$ the shortest length tends to $0$, so by the easy direction of the theorem below no sequence $\Lambda_{t_n}$ with $t_n\to\infty$ converges in $X_2$.
- **Rotations and integer shears.** For a rotation $k_\theta$ the lattice $k_\theta\mathbb Z^2$ has the same lengths as $\mathbb Z^2$, so its shortest length is $1$. For the shear $u_s=\begin{pmatrix}1&s\\0&1\end{pmatrix}$ the vector $u_s(m,n)=(m+sn,n)$ has length at least $|n|\ge 1$ when $n\ne 0$, and length $|m|\ge 1$ when $n=0$. Thus every $u_s\mathbb Z^2$ has shortest length exactly $1$, although $u_s$ is unbounded in $\mathrm{SL}_2(\mathbb R)$. The theorem predicts a bounded representative, and the integer shear supplies it: $u_s=u_{s-\lfloor s\rfloor}u_{\lfloor s\rfloor}$ with $u_{\lfloor s\rfloor}\in\mathrm{SL}_2(\mathbb Z)$, so $u_s\mathbb Z^2=u_{s_0}\mathbb Z^2$ with $s_0=s-\lfloor s\rfloor\in[0,1)$. The columns of $u_{s_0}$ have lengths $1$ and $\sqrt{1+s_0^2}<\sqrt2$.
- **Independent short vectors need not form a basis.** Let $\Lambda=\mathbb Z\frac{1}{\sqrt2}(1,1)+\mathbb Z\frac{1}{\sqrt2}(1,-1)$, the square lattice rotated by $45$ degrees. The generator determinant is $-1$, so $\Lambda$ has covolume one, and replacing the second generator by its negative gives a matrix of determinant $+1$. The vectors $\sqrt2 e_1$ and $\sqrt2 e_2$ are sums and differences of the two generators, so they lie in $\Lambda$, are independent and have length $\sqrt2$. Their matrix $\sqrt2 I$ has determinant $2$, and the sublattice they span has index $2$. The point $\frac1{\sqrt2}(1,1)$ is not an integer combination of them. Bounded independent vectors therefore do not by themselves give a representative of $\Lambda$ in $\mathrm{SL}_2(\mathbb R)$. The basis lemma below closes exactly this gap.
- **Dropping the covolume normalization.** In $\mathbb R^d$ the lattices $s\mathbb Z^d$ with $s\ge1$ have shortest length $s\ge 1$. Their covolumes $s^d$ are unbounded. In the space $\mathrm{GL}_d(\mathbb R)/\mathrm{GL}_d(\mathbb Z)$ of all full-rank lattices the function $g\mathrm{GL}_d(\mathbb Z)\mapsto|\det g|$ is well defined and continuous, because $|\det|$ is continuous and invariant under right multiplication by integer matrices of determinant $\pm1$. A relatively compact set has bounded image under it, so this family is not relatively compact. A uniform lower bound for lengths therefore controls compactness only together with a covolume bound. The final remark of the page proves the corrected statement.

## Lattices, bases and covolume

Let $V$ be a finite-dimensional real inner-product space. A **lattice in a subspace** $U\subseteq V$ of dimension $k$ is a subgroup $\Gamma=\mathbb Zb_1+\cdots+\mathbb Zb_k$ where $b_1,\ldots,b_k$ is a real basis of $U$. Such a list is a **$\mathbb Z$-basis** of $\Gamma$. Its Gram matrix is $G(b)=(\langle b_i,b_j\rangle)_{i,j}$, which is positive definite because the $b_i$ are independent. A subgroup $\Gamma\subseteq V$ is **$\mu$-separated**, for $\mu>0$, if $\|x\|\ge\mu$ for every nonzero $x\in\Gamma$. For a full-rank lattice $\Lambda=A\mathbb Z^d\subset\mathbb R^d$, with the columns of $A\in\mathrm{GL}_d(\mathbb R)$ as basis, the covolume is $|\det A|$, the volume of the cell $A[0,1)^d$.

**Lemma 1 (change of integer basis) [Expository].** Two $\mathbb Z$-bases $b$ and $b'$ of the same lattice $\Gamma$ satisfy $b'=bP$ for an integer matrix $P$ with integer inverse, so $\det P=\pm1$. Consequently $\det G(b')=\det G(b)$, and we write $\operatorname{covol}(\Gamma)=\sqrt{\det G(b)}$. For a full-rank lattice $A\mathbb Z^d$ this equals $|\det A|$.

*Proof.* Each $b'_j$ is an integer combination of the $b_i$, so $b'=bP$ with $P$ integral, and likewise $b=b'Q$ with $Q$ integral. Then $b=bPQ$, and since the $b_i$ are linearly independent, $PQ=I$. The integers $\det P$ and $\det Q$ multiply to $1$, so both are $\pm1$. Bilinearity gives $G(b')=P^{\mathsf T}G(b)P$, whose determinant is $(\det P)^2\det G(b)=\det G(b)$. For $b=A$ the Gram matrix is $A^{\mathsf T}A$, with determinant $(\det A)^2$. $\square$

**Lemma 2 (finitely many points in a ball) [Expository].** If $\Gamma$ is $\mu$-separated, then $\Gamma$ meets every closed ball $\{\|x\|\le r\}$ in a finite set. If $\Gamma\ne 0$, there is a nonzero $v\in\Gamma$ with $\|v\|\le\|x\|$ for all nonzero $x\in\Gamma$.

*Proof.* Suppose infinitely many distinct points $x_1,x_2,\ldots$ of $\Gamma$ lie in the ball. The ball is compact, so a subsequence converges, and two distinct terms $x_i\ne x_j$ of it are at distance less than $\mu$. Then $x_i-x_j$ is a nonzero element of $\Gamma$ of length less than $\mu$, a contradiction. For the second claim choose any nonzero $x_0\in\Gamma$. The nonzero points of $\Gamma$ of length at most $\|x_0\|$ form a finite nonempty set, and a shortest one among them is shortest in $\Gamma$. $\square$

Fix a nonzero $v$ and let $\pi(x)=x-\frac{\langle v,x\rangle}{\|v\|^2}v$ be the orthogonal projection onto $v^\perp$.

**Lemma 3 (projecting away a shortest vector) [Lean, read].** Let $\Gamma$ be $\mu$-separated and let $v$ be a shortest nonzero vector of $\Gamma$. For $x\in\Gamma$ let $n$ be an integer nearest to $\langle v,x\rangle/\|v\|^2$.

1. $x-nv\in\Gamma$ and $\|x-nv\|^2=\|\pi(x)\|^2+s^2\|v\|^2$ for some real $s$ with $|s|\le\frac12$.
2. If $\pi(x)=0$, then $x=nv$. Thus $\Gamma\cap\ker\pi=\mathbb Zv$.
3. If $\pi(x)\ne0$, then $\|\pi(x)\|\ge\frac{\sqrt3}{2}\|v\|\ge\frac{\mu}{2}$.
4. The vector $y=x-nv$ lies in $\Gamma$, satisfies $\pi(y)=\pi(x)$, and has $\|y\|\le\|\pi(x)\|+\frac12\|v\|$.

*Proof.* Put $s=\langle v,x\rangle/\|v\|^2-n$. Then $x-nv=\pi(x)+sv$, the two summands are orthogonal, and Pythagoras gives item 1. If $\pi(x)=0$, then $\|x-nv\|=|s|\|v\|\le\frac12\|v\|<\|v\|$, and minimality of $v$ forces $x-nv=0$. If $\pi(x)\ne0$, then $x-nv\ne0$, because $\pi(x-nv)=\pi(x)$. Minimality gives $\|v\|^2\le\|\pi(x)\|^2+\frac14\|v\|^2$, which is item 3, and $\|v\|\ge\mu$ finishes it. Item 4 is the triangle inequality applied to $y=\pi(x)+sv$. $\square$

**Lemma 4 (Gram determinant after projection) [Lean, read].** Let $v\ne0$, let $c_1,\ldots,c_m$ be orthogonal to $v$, and let $w_i=c_i+t_iv$ with real $t_i$. Then $\det G(v,w_1,\ldots,w_m)=\|v\|^2\det G(c_1,\ldots,c_m)$.

*Proof.* As column lists, $(v,w)=(v,c)E$ where $E$ is the upper unitriangular matrix with first row $(1,t_1,\ldots,t_m)$. Hence $G(v,w)=E^{\mathsf T}G(v,c)E$ and $\det E=1$. The matrix $G(v,c)$ is block diagonal with blocks $\|v\|^2$ and $G(c)$. $\square$

## Bounded integer bases from a separation bound

Define $g_0(\mu)=1$ and $R_0(\mu,C)=0$, and recursively for $k\ge1$
$$
g_k(\mu)=\mu^2\,g_{k-1}(\mu/2),\qquad
R_k(\mu,C)=R_{k-1}\!\left(\frac{\mu}{2},\frac{C}{\mu^2}\right)+\sqrt{\frac{C}{g_{k-1}(\mu/2)}}.
$$
Unwinding the first recursion gives $g_k(\mu)=\mu^{2k}2^{-k(k-1)}$.

**Theorem 5 (bounded bases) [Lean, read].** Let $\mu>0$ and let $\Gamma$ be a $\mu$-separated subgroup of $V$ whose real span $U$ has dimension $k$.

1. $\Gamma$ is a lattice in $U$, that is, it has a $\mathbb Z$-basis of $k$ vectors forming a real basis of $U$.
2. $\operatorname{covol}(\Gamma)^2\ge g_k(\mu)$.
3. If $\operatorname{covol}(\Gamma)^2\le C$, then $\Gamma$ has a $\mathbb Z$-basis $b_1,\ldots,b_k$ with $\|b_i\|\le R_k(\mu,C)$ for every $i$.

*Proof.* We argue by induction on $k$, for all $\mu$ and $C$ at once. If $k=0$, then $\Gamma=0$, the empty list is a basis, its Gram determinant is $1=g_0(\mu)$, and item 3 is vacuous.

Let $k\ge1$. Then $\Gamma\ne0$, and Lemma 2 gives a shortest nonzero $v\in\Gamma$. Put $U'=U\cap v^\perp$, of dimension $k-1$, and $\Gamma'=\pi(\Gamma)$. Since $v\in U$, the projection maps $U$ into $U'$, and it fixes $U'$ pointwise. Hence $\pi(U)=U'$. The group $\Gamma'$ is a subgroup of $U'$ because $\pi$ is linear, and it spans $\pi(U)=U'$ because $\Gamma$ spans $U$. By Lemma 3(3) it is $\mu/2$-separated.

*Item 1.* By induction $\Gamma'$ has a $\mathbb Z$-basis $c_1,\ldots,c_{k-1}$. Choose $w_i\in\Gamma$ with $\pi(w_i)=c_i$. We claim that $v,w_1,\ldots,w_{k-1}$ is a $\mathbb Z$-basis of $\Gamma$. Given $x\in\Gamma$, write $\pi(x)=\sum n_ic_i$ with integers $n_i$. Then $x-\sum n_iw_i$ lies in $\Gamma\cap\ker\pi$, which is $\mathbb Zv$ by Lemma 3(2). So the $k$ vectors generate $\Gamma$ as a group. They therefore span $U$ over $\mathbb R$, and since $\dim U=k$ they are a real basis of $U$.

*Item 2.* By Lemma 1 the covolume may be computed in this basis. Write $w_i=c_i+t_iv$, where $c_i\perp v$. Lemma 4, the bound $\|v\|\ge\mu$ and the induction hypothesis for $\Gamma'$ give
$$
\operatorname{covol}(\Gamma)^2=\|v\|^2\operatorname{covol}(\Gamma')^2\ge\mu^2g_{k-1}(\mu/2)=g_k(\mu).
$$

*Item 3.* Assume $\operatorname{covol}(\Gamma)^2\le C$. The same identity gives $\|v\|^2g_{k-1}(\mu/2)\le C$, so $\|v\|\le\sqrt{C/g_{k-1}(\mu/2)}$. It also gives $\operatorname{covol}(\Gamma')^2\le C/\|v\|^2\le C/\mu^2$. The induction hypothesis, with $\mu/2$ and $C/\mu^2$, gives a $\mathbb Z$-basis $c'_1,\ldots,c'_{k-1}$ of $\Gamma'$ with $\|c'_i\|\le R':=R_{k-1}(\mu/2,C/\mu^2)$. Lemma 3(4) lifts each $c'_i$ to $y_i\in\Gamma$ with $\pi(y_i)=c'_i$ and $\|y_i\|\le R'+\frac12\|v\|$. The argument of item 1, with $c'_i$ and $y_i$ in place of $c_i$ and $w_i$, shows that $v,y_1,\ldots,y_{k-1}$ is a $\mathbb Z$-basis of $\Gamma$. Every vector in it has length at most $R'+\sqrt{C/g_{k-1}(\mu/2)}=R_k(\mu,C)$. $\square$

**Remark (what Minkowski’s theorem gives) [Expository].** For a full-rank $\mu$-separated lattice $\Lambda\subset\mathbb R^d$ with $\operatorname{covol}(\Lambda)\le c$, the upper half of [Minkowski’s second theorem](./09-minkowski-second-theorem.md) for the closed unit ball, of volume $\kappa_d$, gives independent lattice vectors $u_1,\ldots,u_d$ with $\|u_i\|\le\lambda_i(\Lambda)$ and $\kappa_d\prod_i\lambda_i(\Lambda)\le 2^dc$. As $\lambda_1(\Lambda)\ge\mu$, every $u_i$ has length at most $2^dc/(\kappa_d\mu^{d-1})$, and taking $c=\operatorname{covol}(\Lambda)$ also yields the alternative lower bound $\operatorname{covol}(\Lambda)\ge\kappa_d\mu^d2^{-d}$ in place of item 2. The integer span of the $u_i$ can still be a proper sublattice, as the fourth hand calculation shows. Theorem 5 avoids this gap because each new vector is chosen in the original lattice above a basis of the projected lattice.

## The space of unimodular lattices

Let $G=\mathrm{SL}_d(\mathbb R)$ with the topology of $M_d(\mathbb R)\cong\mathbb R^{d^2}$, let $\Gamma_{\mathbb Z}=\mathrm{SL}_d(\mathbb Z)$, and let $X_d=G/\Gamma_{\mathbb Z}$ be the set of cosets $g\Gamma_{\mathbb Z}$ with the quotient topology of $p(g)=g\Gamma_{\mathbb Z}$. A set $U\subseteq X_d$ is open exactly when $p^{-1}(U)$ is open in $G$.

**Lemma 6 (cosets are unimodular lattices) [Expository].** The map $g\Gamma_{\mathbb Z}\mapsto g\mathbb Z^d$ is a bijection from $X_d$ onto the set of lattices $\Lambda\subset\mathbb R^d$ of covolume one.

*Proof.* If $\gamma\in\Gamma_{\mathbb Z}$, then $\gamma\mathbb Z^d=\mathbb Z^d$, since $\gamma$ and $\gamma^{-1}$ are integral. So the map is well defined, and its values have covolume $|\det g|=1$. If $g\mathbb Z^d=h\mathbb Z^d$, the columns of $g$ and of $h$ are two $\mathbb Z$-bases of one lattice. Lemma 1 gives $h=gP$ with $P$ integral of determinant $\pm1$, and $\det P=\det h/\det g=1$, so $P\in\Gamma_{\mathbb Z}$ and $h\Gamma_{\mathbb Z}=g\Gamma_{\mathbb Z}$. For surjectivity let $\Lambda=A\mathbb Z^d$ with $|\det A|=1$. If $\det A=-1$, replace the first column of $A$ by its negative. The new matrix has the same integer span and determinant $+1$. $\square$

In particular every unimodular lattice has an oriented basis, and changing one oriented basis to another is right multiplication by $\mathrm{SL}_d(\mathbb Z)$. We identify $X_d$ with the set of unimodular lattices. For $\Lambda=g\mathbb Z^d$ and nonzero $z\in\mathbb Z^d$, the bound $\|z\|\le\|g^{-1}\|_{\mathrm{op}}\|gz\|$ and $\|z\|\ge1$ show that $\Lambda$ is $\|g^{-1}\|_{\mathrm{op}}^{-1}$-separated. By Lemma 2 its shortest nonzero length $\lambda_1(\Lambda)$ is attained and positive.

**Lemma 7 (the quotient topology) [Expository].**

1. $p$ is continuous and open.
2. $X_d$ is Hausdorff.
3. Every compact $Q\subseteq X_d$ is contained in $p(K)$ for a compact $K\subseteq G$.
4. For every compact $K\subseteq G$ the set $p(K)$ is compact and closed.

*Proof.* Continuity of $p$ is the definition of the quotient topology. If $W\subseteq G$ is open, then $p^{-1}(p(W))=\bigcup_{\gamma\in\Gamma_{\mathbb Z}}W\gamma$. Each $W\gamma$ is open because right multiplication by $\gamma$ is a homeomorphism of $G$, with inverse right multiplication by $\gamma^{-1}$. Hence $p(W)$ is open.

For item 2, the subgroup $\Gamma_{\mathbb Z}=G\cap M_d(\mathbb Z)$ is closed, since a matrix with a non-integral entry has a neighborhood in which that entry stays strictly between the same two consecutive integers. On $G$ the inverse is the adjugate, a polynomial map, so $(g,h)\mapsto g^{-1}h$ is continuous and $\{(g,h):g^{-1}h\in\Gamma_{\mathbb Z}\}$ is closed in $G\times G$. If $p(g)\ne p(h)$, the pair $(g,h)$ lies outside this closed set, so there are open $W\ni g$ and $W'\ni h$ with $u^{-1}u'\notin\Gamma_{\mathbb Z}$ for all $u\in W$ and $u'\in W'$. The open sets $p(W)$ and $p(W')$ are then disjoint.

For item 3, let $W_g$ be the set of $h\in G$ at distance less than $1$ from $g$ in $\mathbb R^{d^2}$. Its closure in $G$ lies in a closed ball intersected with $G$, and $G=\{\det=1\}$ is closed in $M_d(\mathbb R)$. So this closure is compact. The open sets $p(W_g)$ cover $X_d$, finitely many of them cover $Q$, and $K$ can be the union of the corresponding closures. Item 4 follows because continuous images of compact sets are compact and compact subsets of a Hausdorff space are closed. $\square$

## Mahler’s criterion

**Theorem 8 (Mahler’s compactness criterion) [Expository].** For a subset $A\subseteq X_d$ the following are equivalent.

1. $A$ is relatively compact, that is, its closure is compact.
2. There is $\varepsilon>0$ such that $\|x\|\ge\varepsilon$ for every $\Lambda\in A$ and every nonzero $x\in\Lambda$.

When item 2 holds, every $\Lambda\in A$ equals $g\mathbb Z^d$ for some $g\in\mathrm{SL}_d(\mathbb R)$ whose columns all have length at most $R_d(\varepsilon,1)$.

*Proof of 1 ⇒ 2.* By Lemma 7(3) the compact closure of $A$ lies in $p(K)$ for a compact $K\subseteq G$. The map $g\mapsto\|g^{-1}\|_{\mathrm{op}}$ is continuous on $G$, so it has a finite maximum $M$ on $K$. Each $\Lambda\in A$ is $g\mathbb Z^d$ for some $g\in K$. For nonzero $z\in\mathbb Z^d$,
$$
1\le\|z\|=\|g^{-1}(gz)\|\le M\|gz\|,
$$
so $\varepsilon=1/M$ works.

*Proof of 2 ⇒ 1.* Let $\Lambda\in A$. It is $\varepsilon$-separated, spans $\mathbb R^d$ and has covolume one. Theorem 5, applied with $k=d$, $\mu=\varepsilon$ and $C=1$, gives a $\mathbb Z$-basis $b_1,\ldots,b_d$ of $\Lambda$ with $\|b_i\|\le R:=R_d(\varepsilon,1)$. The matrix $B$ with these columns satisfies $|\det B|=\operatorname{covol}(\Lambda)=1$ by Lemma 1. If $\det B=-1$, replace $b_1$ by $-b_1$; its length does not change. Then $B\in G$ and $B\mathbb Z^d=\Lambda$. Hence $A\subseteq p(K_R)$, where
$$
K_R=\{g\in\mathrm{SL}_d(\mathbb R):\text{every column of }g\text{ has length at most }R\}.
$$
This set is closed and bounded in $M_d(\mathbb R)$, so it is compact. By Lemma 7(4), $p(K_R)$ is compact and closed. The closure of $A$ is a closed subset of $p(K_R)$, hence compact. The last sentence of the theorem is what this argument proved. $\square$

The proof uses all three ingredients of the problem. Theorem 5 produces an integer basis, not merely independent vectors. Lemma 1 turns covolume one into $\det B=\pm1$. Lemma 6 fixes the sign without changing lengths, so that the representative lies in $\mathrm{SL}_d(\mathbb R)$.

**Corollary 9 (escape to the cusp) [Expository].** A sequence $\Lambda_n$ in $X_d$ has a convergent subsequence if $\inf_n\lambda_1(\Lambda_n)>0$. If $\lambda_1(\Lambda_n)\to0$, no subsequence converges.

*Proof.* In the first case Theorem 8 gives representatives $B_n\in K_R$ with $\Lambda_n=p(B_n)$. A subsequence converges in the compact metric space $K_R$, and $p$ is continuous. In the second case, if $\Lambda_{n_j}\to\Lambda$, the set $\{\Lambda_{n_j}\}\cup\{\Lambda\}$ is compact, because every open cover has a member containing $\Lambda$ and hence all but finitely many terms. Theorem 8 then bounds $\lambda_1$ from below on it, which is impossible. $\square$

**Corollary 10 (maxima of functions that vanish at the cusp) [Expository].** Let $f:X_d\to[0,\infty)$ be continuous and not identically zero. Suppose that for every $\eta>0$ there is $\varepsilon>0$ with $f(\Lambda)<\eta$ whenever $\lambda_1(\Lambda)<\varepsilon$. Then $f$ attains its maximum.

*Proof.* Choose $\Lambda_0$ with $f(\Lambda_0)>0$, take $\eta=f(\Lambda_0)$ and the corresponding $\varepsilon$. The set $A=\{\lambda_1\ge\varepsilon\}$ contains $\Lambda_0$. By Theorem 8 its closure $\overline A$ is compact, so $f$ attains a maximum on $\overline A$ at some $\Lambda^\ast$, with $f(\Lambda^\ast)\ge f(\Lambda_0)$. Outside $A$ we have $f<\eta\le f(\Lambda^\ast)$. $\square$

This is the shape in which the archive’s Hermitian criterion is consumed: the proof of `exists_max` in `BigStatementPfB.lean` uses compact representatives from `reductionTheory_holds` to maximize an invariant function that is small wherever the first minimum is small.

**Remark (lattices of arbitrary covolume) [Expository].** On $Y_d=\mathrm{GL}_d(\mathbb R)/\mathrm{GL}_d(\mathbb Z)$, the space of all full-rank lattices, a set is relatively compact exactly when the lengths of nonzero vectors are bounded below by some $\varepsilon>0$ and the covolumes are bounded above by some $c$. The fifth hand calculation shows that the covolume condition cannot be dropped. The proof of necessity is the argument for $1\Rightarrow2$ together with continuity of $|\det|$. For sufficiency, Theorem 5 gives a basis matrix $B$ with columns of length at most $R_d(\varepsilon,c^2)$ and $|\det B|=\operatorname{covol}\ge\sqrt{g_d(\varepsilon)}$. Then $B^{-1}=\operatorname{adj}(B)/\det B$ has entries bounded in terms of $d$, $\varepsilon$ and $c$. The set of matrices with $B$ and $B^{-1}$ both bounded is compact in $\mathrm{GL}_d(\mathbb R)$, and the analogues of Lemma 7 hold for $Y_d$ with the same proofs.

## Euclidean theorem and archived Hermitian interfaces

The archive works with a quadratic extension $E/F$ of number fields, $F$ totally real and $E$ totally complex, a Hermitian form $h$ on an $E$-vector space $W$, and additive subgroups that are $D$-integral lattices. The real space $X_d$ does not arise as one of these objects, and the archive proves only the direction from a length bound to compact representatives. The comparison below matches roles. It does not identify the two theorems.

| Euclidean textbook | Archived Hermitian interface |
|---|---|
| A point of $X_d$ is one lattice $g\mathbb Z^d$. | A pair of a $D$-integral lattice `La` and an archimedean frame `g : archUnitary h v`, with lengths `M.len (invApply g (vecAt v x))` from a majorant `M`. |
| Item 2 of Theorem 8. | The hypothesis `∀ x ∈ La, x ≠ 0 → t ≤ M.len (invApply g (vecAt v x))` in `MahlerCompactness.Statement`. |
| Item 1, and a representative in $K_R$. | Only one direction: a finite set `S` of lattices, a compact set `K`, and a rational unitary `γ` with `γ • La ∈ S` and `archEmbed h v γ * g ∈ K`. No converse is stated. |
| Theorem 5, unconditional. | `ReducedBasisBound.proof`, the same projection induction, unconditional. `BoundedGenerators.proof` transports it to `W` using the hypotheses `ArchCovolumeBound.Statement` and `MajorantTransport.Statement`, and returns additive generators of `La`. |
| One lattice orbit: $X_d$ is a single $G$-orbit. | Finitely many Gram matrices, from integrality and the archimedean bound `LenCauchySchwarz`, and `GramDetermines` to move equal Gram matrices into each other by a rational unitary. |
| $K_R$ is closed and bounded. | `BoundedInverseCompact.proof` bounds both the frame and its inverse, using positivity of the majorant and the unitary relation. |
| Orientation by flipping one basis vector. | No orientation step. The group is a unitary group. |

The ReciprocityTheory proposition `MahlerCompactnessCriterion` is another Hermitian one-direction form. For every $\varepsilon>0$ it asks for a compact set `K` of frames such that every frame `x` in the domain with `ε ≤ X.la1 x` has an arithmetic translate of a Borel right translate in `K`. Its proof `reductionTheory_holds` reduces a basis with an explicit Hermite-type bound from `IntegralBasisReduction.reduce`. The Euclidean Theorem 8 explains why such statements are expected. It is not a proof of either archived proposition.

## Reading the archive

[Lean, read] The bodies of `ReducedBasisBound.short_basis` and `ReducedBasisBound.proof` follow the induction of Theorem 5. They choose a shortest vector, project, use the half-length bound `half_le_norm_proj`, lift with `exists_lift`, recover the kernel with `mem_zsmul_of_proj_eq_zero`, and compute determinants with `decompose` and `bounds`. The archive’s recursion uses $\lambda/2$ and the same two recursions for the determinant lower bound and the length bound. The archive obtains a basis of the projected group from `exists_basis_of_discrete` and Mathlib’s free-module basis, finiteness in balls from `finite_of_sep`, and basis independence of the Gram determinant from `det_gram_eq_of_span_eq`. The bodies behind these three calls were not read here. The textbook instead proves the basis property from the generation argument, Lemma 2 by compactness and Lemma 1 directly. The determinant identities `det_gram_cons_orth` and `det_gram_cons_add` were read and match Lemma 4. The bodies of `MahlerCompactness.proof`, `BoundedGenerators.proof` and `BoundedInverseCompact.proof` were read for the comparison table. `MahlerCompactness.full` discharges the covolume and transport hypotheses with `ArchCovolumeBound.full` and `MajorantTransport.full`. Those two bodies were not read for this page and remain an unread supply boundary. The consumers `LatticeOrbitsFinite.proof` and `ArithmeticCovolumeFinite.proof` take the statement as a hypothesis. The first applies it with length bound $1$ to the lattices without short vectors. Theorem 8, both corollaries and the final remark are textbook proofs [Expository]. For files, lines, hashes and classical references see the [source register](../sources/SOURCES.md#ch09-mahler-compactness-sources).
