# Finite adèles and tensor base change

## Motivation

When a number field $K$ is extended to $L$, one finite place of $K$ can give several places of $L$. A finite adèle of $L$ packages the values at all of them, with an integrality requirement at almost every place. How can a single $K$-basis of $L$ recover that entire adèle? The local basis gives coordinates at each finite place of $K$. The arithmetic step is to show that each resulting family of coordinates is itself a finite adèle. The topological step is to control the same coordinates on a whole open stage of the restricted product.

This construction supplies the finite factor used in [normalized traces and idèle class injectivity](11-normalized-traces-and-idele-class-injectivity.md). The [earlier idelic norm criterion](11-the-window-bound-vwin.md#11436-the-idelic-norm-as-a-restricted-product-from-local-norms-to-one-idele) uses coordinate compatibility to compare multiplication matrices and their determinants. Here we explain how the coordinates are constructed and how they give the tensor inverse.

## Example 1. One Gaussian basis at three finite places

Take $L=\mathbb Q(i)$, $K=\mathbb Q$ and the ordered basis $(1,i)$. Multiplication by $a+bi$ has matrix
$$
\begin{pmatrix}a&-b\\ b&a\end{pmatrix}.
$$
Its trace is $2a$. The Gram matrix of $(x,y)\mapsto\operatorname{Tr}_{L/K}(xy)$ in the ordered basis is $\operatorname{diag}(2,-2)$, so the ordered trace-dual basis is $(1/2,-i/2)$. In a quadratic field block, multiplying $a+bi$ by these two dual elements gives $a/2+bi/2$ and $b/2-ai/2$. Taking traces gives $(a,b)$.

**The split prime $5$.** Choose $r\in\mathbb Z_5$ with $r^2=-1$ and $r\equiv2\bmod5$. The derivative of $X^2+1$ at $2$ is a unit modulo $5$, so Hensel lifting gives $r$ and the other root $-r$. For example, $r=2+5k\bmod25$ gives $1+4k=0\bmod5$, hence $r\equiv7\bmod25$. Lifting $7+25k\bmod125$ gives $2+14k=0\bmod5$, hence $r\equiv57\bmod125$. Label $w_+$ by $i\mapsto r$ and $w_-$ by $i\mapsto-r$. In the common $\mathbb Q_5$ model, the block has basis vectors $(1,1)$ and $(r,-r)$, with dual vectors $(1/2,1/2)$ and $(-r/2,r/2)$. Each factor has trace the identity. For $(u_+,u_-)$ the coordinates are
$$
\left(\frac{u_++u_-}{2},\,\frac{-ru_++ru_-}{2}\right)
=\left(\frac{u_++u_-}{2},\,\frac{u_+-u_-}{2r}\right).
$$
Indeed, evaluating the two coordinates $c_1,c_2$ as $(c_1+rc_2,c_1-rc_2)$ recovers the ordered pair. For example, $(1,0)$ gives $(1/2,1/(2r))$, both integral at $5$. For the diagonal image of the **single field element** $1+i$, the ordered pair is $(1+r,1-r)$, congruent to $(58,69)\bmod125$, and the coordinates are $(1,1)$. In the original completions these entries are the images of $1+i$ at $w_+$ and $w_-$, respectively. If one instead takes the image of $1+i$ at $w_+$ and the image of $1-i$ at $w_-$, both entries in the common model are $1+r$.

**The inert prime $3$.** The reduction of $X^2+1$ has no root in $\mathbb F_3$, so there is one unramified quadratic completion $\mathbb Q_3(i)$. For $z=2+i$, multiplication by the dual elements gives $1+i/2$ and $1/2-i$. Their traces are $2$ and $1$, respectively. Thus the coordinates are $(2,1)\in\mathbb Z_3^2$ and the reconstruction gives $2+i$.

**The ramified prime $2$.** The element $\pi=1+i$ satisfies $X^2-2X+2$, which is Eisenstein at $2$. There is one quadratic completion and $\pi$ is a uniformizer. With the normalized valuation at this place, $\operatorname{ord}_w(\pi)=1$ and $\operatorname{ord}_w(2)=2$, also seen from $\pi^2=2i$. Take $z=\pi/2$, of valuation $-1$. Multiplication by the dual elements gives $(1+i)/4$ and $(1-i)/4$. Each has trace $1/2$, so the coordinates are $(1/2,1/2)$ and reconstruct $\pi/2$. The dual elements themselves have valuation $-2$ at $w$ and are integral at every odd place. The denominator bound of the proof below excludes $2$ even for inputs whose actual coordinates happen to be integral there. For example, $\pi$ has coordinates $(1,1)$.

Combine the three chosen blocks $(1,0)$, $2+i$ and $\pi/2$ at $5,3,2$, respectively, and put zero at every other finite place of $L$. The resulting finite adèle $y$ has just one nonintegral place. The base adèles $c_1,c_2$ are the two families just calculated, with zero at every other prime. They have no nonintegral coordinates away from $2$. The tensor $1\otimes c_1+i\otimes c_2$ reconstructs $y$. Observe that the split block uses two trace summands for each coordinate, whereas the other two blocks use one field trace each. [Classical completion and splitting references](../sources/SOURCES.md#ch11-finite-tensor-sources)

## The restricted products and the forward map

Write $P_F$ for the finite places of a number field $F$, $F_v$ for its completion and $\mathcal O_v$ for the valuation ring. We use $\delta_F$ for the diagonal map of $F$ into
$$
A_F=\mathbb A_{F,f}=\prod_{v\in P_F}'(F_v,\mathcal O_v).
$$
For a finite set $S\subset P_F$, the open stage
$$
A_F(S)=\prod_{v\in S} F_v\times\prod_{v\notin S}\mathcal O_v
$$
has the product topology with the indicated factors. In the restricted-product topology these stages cover $A_F$ and are open. Equivalently, the basic boxes are products of local opens with the full valuation ring at almost every place. Each $\mathcal O_v$ is open in $F_v$, which also gives the asserted subspace topology on every stage. A map out of $A_F$ is continuous if its restrictions to all these stages are continuous.

Let $\rho:P_L\to P_K$ send a place to its restriction, and write $\iota_{w/v}:K_v\to L_w$ for the completion embedding when $v=\rho(w)$. It is continuous and preserves integrality, since the normalized additive valuations satisfy $\operatorname{ord}_w(\iota_{w/v}(k))=e(w/v)\operatorname{ord}_v(k)$ for $k\ne0$, with $e(w/v)>0$. The [finite completion companion](11-local-completion-decomposition.md) proves the local decomposition with its specified embeddings
$$
\theta_v:K_v\otimes_K L \xrightarrow{\;\sim\;} B_v=\prod_{w\mid v}L_w,\qquad
     a\otimes l\longmapsto (\iota_{w/v}(a)l_w)_{w\mid v}.
$$
Here $l_w$ is the image of $l$ in $L_w$. The finite sets of primes over $v$, this algebra isomorphism, and the local field topology are the local inputs. The topology of each $L_w$ is the finite-dimensional vector-space topology over $K_v$. The proof below uses $\theta_v$ to recover coefficients at one $v$ at a time.

**Lemma 1 (finite exceptions and extension of scalars).** For every finite $D\subset P_K$ the set $\rho^{-1}(D)$ is finite. For every finite $E\subset P_L$ the set $\rho(E)$ is finite. The map
$$
j:A_K\longrightarrow A_L,\qquad j(a)_w=\iota_{w/\rho(w)}(a_{\rho(w)})
$$
is a continuous ring map and satisfies $j\delta_K=\delta_L|_K$.

**Proof.** For each $v\in D$ the fiber consists of the finitely many places over $v$. Hence $\rho^{-1}(D)=\bigcup_{v\in D}\rho^{-1}(\{v\})$ is finite. If $a$ is integral away from $D$, then for **every** $w$ outside this inverse image, $a_{\rho(w)}$ is integral and so is $j(a)_w$. The image assertion holds for any map. In that direction, for **every** $v\notin\rho(E)$ and **every** $w$ above $v$, $w\notin E$. This is the form needed for the inverse construction. For continuity, $j$ sends $A_K(D)$ into $A_L(\rho^{-1}(D))$. Each output component is the composition of projection at $\rho(w)$ and the continuous place embedding, with the subspace topology if the target is a valuation ring. The product topology of the target stage gives continuity, and the open cover gives the global assertion. The ring and diagonal identities hold on every component. $\square$

For each $l\in L$ the diagonal $\delta_L(l)$ belongs to $A_L$. Indeed some nonzero integer $d$ satisfies $dl\in\mathcal O_L$, since $\mathcal O_L$ spans $L$ over $\mathbb Q$. For a finite place $w$ not dividing $d$, the numerator is integral and $d$ is a unit in $\mathcal O_w$. Only finitely many $w$ divide $d$, by factorization of the principal ideal $d\mathcal O_L$. The restricted product is a topological ring: on $A_L(S)\times A_L(T)$, addition and multiplication land in $A_L(S\cup T)$ and are continuous there by the coordinate formulas. The open stages give continuity globally.

The two ring maps $\delta_L:L\to A_L$ and $j:A_K\to A_L$ agree on $K$. By the tensor product of commutative algebras they define the $L$-algebra homomorphism
$$
\Phi:L\otimes_K A_K\longrightarrow A_L,\qquad
\Phi(l\otimes a)=\delta_L(l)j(a).
$$
Its $L$-algebra structure on the source is through $l\mapsto l\otimes1$. The formula also intertwines the $A_K$-algebra structures through $a\mapsto1\otimes a$ on the source and $j$ on the target.

## Trace-dual coordinates and their finite exceptions

The [Chapter 6 integer-ring companion](06-local-integers-and-closed-integral-closure.md#the-input-to-the-integral-trace) proves the integral-closure assertion used in Lemma 2 and follows its call into the trace at each upper place.

Fix a $K$-basis $b_1,\ldots,b_n$ of $L$ and let $d_1,\ldots,d_n$ be its trace-dual basis, characterized by
$$
\operatorname{Tr}_{L/K}(b_j d_i)=\delta_{ij}.
$$
The trace pairing is nondegenerate because the number field extension is separable. Set $b_{i,w}=(b_i)_w$, $d_{i,w}=(d_i)_w$. The $i$th local coordinate $\lambda_{v,i}$ is the coefficient in the basis $\theta_v(1\otimes b_j)$ of $B_v$ over $K_v$. Thus
$$
z_w=\sum_{i=1}^n b_{i,w}\iota_{w/v}\bigl(\lambda_{v,i}(z)\bigr)\qquad(w\mid v).
$$

**Lemma 2 (local formula and integrality).** For $z=(z_w)_{w\mid v}\in B_v$,
$$
\lambda_{v,i}(z)=\sum_{w\mid v}\operatorname{Tr}_{L_w/K_v}(z_w d_{i,w}).
$$
This is a continuous $K_v$-linear map. If $z_w d_{i,w}\in\mathcal O_w$ for every $w\mid v$, then $\lambda_{v,i}(z)\in\mathcal O_v$.

**Proof.** Under scalar extension the matrix for multiplication by $b_jd_i$ has the same entries, now viewed in $K_v$. Its trace is $\delta_{ij}$. Hence multiplication by $1\otimes d_i$ followed by the trace of the tensor algebra agrees with the $i$th coefficient on every scalar-extended basis vector, and both maps are $K_v$-linear. Transport the multiplication operator through $\theta_v$. The resulting operator has blocks given by multiplication in the fields $L_w$, so its trace is the sum of their traces. This proves the formula. Each local trace is a linear functional on a finite-dimensional local vector space with its usual topology. It is continuous in local vector-space coordinates. Multiplication by $d_{i,w}$ is continuous and the sum has finitely many terms. For the integrality assertion, the integers of $L_w$ are integral over $\mathcal O_v$. The trace of such an integer is integral over $\mathcal O_v$, since it is the sum of its conjugates, counted with multiplicity, and lies in $K_v$. The valuation ring $\mathcal O_v$ is integrally closed, so that trace is in $\mathcal O_v$. The sum stays in $\mathcal O_v$. $\square$

**Lemma 3 (global coordinates).** For every $y\in A_L$ and every $i$, the single family
$$
c_i(y)_v=\lambda_{v,i}\bigl((y_w)_{w\mid v}\bigr)\qquad(v\in P_K)
$$
belongs to $A_K$. Moreover $c_i:A_L\to A_K$ is additive and continuous, and is $A_K$-linear when the scalar action on $A_L$ is through $j$.

**Proof.** Choose a nonzero integer $m$ such that $m d_i\in\mathcal O_L$ for every $i$ (multiply the finitely many individual denominators). For every $w\nmid m$ and every $i$, $d_{i,w}$ is integral. Denote by $D_i$ the actual finite set where $d_{i,w}$ is nonintegral. For a given $y$ let $E_y$ be the finite set where $y_w$ is nonintegral. If $v\notin\rho(E_y\cup D_i)$, then for every $w\mid v$ both $y_w$ and $d_{i,w}$ are integral. Lemma 2 applies with this same $i$ at every such $v$. In particular
$$
\{v:c_i(y)_v\notin\mathcal O_v\}
\subseteq \rho\bigl(\{w:y_w d_{i,w}\notin\mathcal O_w\}\bigr)
\subseteq \rho(E_y\cup D_i).
$$
The first inclusion also follows by observing that a bad coordinate must have at least one bad summand input. With all $i$ at once the finite bound is $\rho(E_y\cup\{w:w\mid m\})$. There is no choice of a new local basis or of different coefficients when enlarging that set. Linearity follows on each block, where $j(a)$ acts by the single scalar $a_v$.

For continuity let $S\subset P_L$ be any finite set. **For every** $y\in A_L(S)$ the image $c_i(y)$ lies in $A_K(T_i)$ with the same finite set $T_i=\rho(S\cup D_i)$. Each projection of this stage map is continuous, by projecting to the finitely many $y_w$ with $w\mid v$ and applying Lemma 2. At $v\notin T_i$ its values are in the subspace $\mathcal O_v$, so the projection into that subspace is also continuous. The product topology gives continuity into $A_K(T_i)$, whose inclusion into $A_K$ is continuous. The stage cover of $A_L$ now gives continuity on the whole restricted product. $\square$

## The tensor inverse and the topology

**Theorem (finite adèle tensor base change).** For every extension of number fields $L/K$, the map $\Phi$ is an isomorphism of $L$-algebras and of $A_K$-algebras. Its inverse, for any one $K$-basis of $L$, is
$$
\Psi(y)=\sum_{i=1}^n b_i\otimes c_i(y).
$$
With the finite free $A_K$-module topology on the algebraic tensor product, $\Phi$ is a homeomorphism.

**Proof.** Lemma 3 puts every term of $\Psi(y)$ in the specified tensor product. To compute $\Phi\Psi(y)$ at $w$, fix $v=\rho(w)$. The coordinate of the sum is
$$
\sum_i b_{i,w}\iota_{w/v}(c_i(y)_v)=y_w
$$
by the $w$th component of the expansion in $B_v$. This holds for every $w$, giving the right-inverse identity. For the other identity, write $l=\sum_i b_i k_i$ with $k_i\in K$. In each $B_v$, the tuple of $\Phi(l\otimes a)$ is $a_v\,\theta_v(1\otimes l)$. Its coefficients are $a_v(k_i)_v$. Consequently $c_i(\Phi(l\otimes a))=\delta_K(k_i)a$ as base adèles, and
$$
\Psi\Phi(l\otimes a)
=\sum_i b_i\otimes\delta_K(k_i)a
=\sum_i(b_i k_i)\otimes a=l\otimes a.
$$
Both $\Psi$ and $\Phi$ are additive, so the identity holds for every finite sum of pure tensors. In particular the same $\Phi$ and its unique inverse work with every choice of basis.

Identify the source as an $A_K$-module with $A_K^n$ via $(a_i)_i\mapsto\sum_i b_i\otimes a_i$, and transport the product topology. A change of basis acts by an invertible matrix over $K$ embedded diagonally in $A_K$. Both that matrix and its inverse act by finite sums of continuous scalar multiplications. Hence this topology is basis-independent. In these coordinates $\Phi$ is a finite sum of the maps $a_i\mapsto\delta_L(b_i)j(a_i)$, continuous by Lemma 1 and the topological ring operations. More explicitly, if all $a_i$ are integral away from $S$, this sum is integral outside $\rho^{-1}(S)\cup\bigcup_i\{w:b_{i,w}\notin\mathcal O_w\}$. The first part of that set comes from the base adèles and the second from the chosen basis. In the reverse direction its coordinates are the continuous maps $c_i$. This proves the homeomorphism for the stated topology. The algebra operations in the finite free model are continuous, as their structure constants give finite sums and products in $A_K$. $\square$

## Example 2. Moving the prime denominators by a change of basis

Let $L=\mathbb Q(s)$ with $s^2=2$. Start with $b=(1,s)$ and choose the nonintegral basis $b'=(1/3,5s)$. Multiplication by $a+bs$ has matrix
$$
\begin{pmatrix}a&2b\\ b&a\end{pmatrix}
$$
in the first basis. The trace Gram matrices and their inverse diagonals are
$$
G=\operatorname{diag}(2,4),\qquad G^{-1}=\operatorname{diag}(1/2,1/4),\qquad
G'=\operatorname{diag}(2/9,100),\qquad (G')^{-1}=\operatorname{diag}(9/2,1/100).
$$
Thus the dual bases are $(1/2,s/4)$ and $(3/2,s/20)$. At any block, the coordinate change is $(c_1,c_2)\mapsto(3c_1,c_2/5)$, either by the trace formula or by expanding in the new basis. At $3$ and $5$ the polynomial $X^2-2$ is irreducible modulo the prime and there is one unramified quadratic place at each. The element $s$ is a unit at both. The new primal basis adds the prime $3$ to the places of nonintegrality of the basis elements, since $1/3$ has valuation $-1$ there. The new dual adds $5$, since $s/20$ has valuation $-1$ there. At $2$ the polynomial is Eisenstein. With the normalized valuation there, $\operatorname{ord}_w(s)=1$ and $\operatorname{ord}_w(2)=2$. Both dual bases have valuations $-2,-3$ at this place. Away from $2,3,5$, all four primal and all four dual elements are integral. So the union of actual dual bad places projects to $\{2\}$ for $b$ and $\{2,5\}$ for $b'$. The primal union goes from the empty set to the place over $3$.

For the diagonal $y=\delta_L(1+s)$, the trace tests in the old basis multiply by $1/2$ and $s/4$, giving $(1+s)/2$ and $(s+2)/4$. Their block traces are both $1$. In the new basis the products are $3(1+s)/2$ and $(s+2)/20$ with block traces $3$ and $1/5$. These traces hold at every finite prime, using the sum of the traces when the block splits. Thus $y$ is everywhere integral, the old coordinates are integral everywhere, and the new second coordinate really is nonintegral at $5$. For the forward direction, the single tensor $(1/3)\otimes1$ has an everywhere integral base coefficient and is sent to the diagonal $1/3$, nonintegral over $3$. Both failures are finite. In the tensor product the inverses of $y$ agree:
$$
1\otimes 1+s\otimes1
=\frac13\otimes\delta_K(3)+(5s)\otimes\delta_K(1/5).
$$
Their common image is the same diagonal $y$. The general change of basis works by the same balancing identity for each coefficient adèle. The exceptional sets used for control depend on the basis, while the map and its topology are intrinsic.

## Scope of the restricted product and the trace consumer

**What changes in the full product.** Keep finite degree and replace the target only by $\prod_w L_w$, retaining $A_K$ on the tensor side. Already for $L=K=\mathbb Q$, the family $(1/p)_p$ has a local preimage at every prime, but its only coordinate in the basis $(1)$ fails the integrality condition at every prime. The forward map into the full product therefore fails to be surjective. If both sides are instead full products, finite-dimensional scalar extension still commutes with this product via the same finite basis. In that setting the restricted-product conclusion and topology have been lost. For instance the sequence in $A_{\mathbb Q}$ with value $1/p$ only at its $p$th place and zero elsewhere converges to zero in the product topology as $p$ runs through distinct primes. It stays outside the open neighborhood $\prod_p\mathbb Z_p$ in the restricted-product topology.

**Where finite dimension enters.** At the purely algebraic level, consider an infinite-dimensional $K$-vector space $V$ with distinct basis elements $e_1,e_2,\ldots$. The canonical map $V\otimes_K\prod_{j\ge1}K\to\prod_{j\ge1}V$ has image consisting of families whose values lie in a common finite-dimensional subspace. Each tensor is a finite sum and confines all values to the span of its first factors. Conversely a common finite basis gives one finite sum representing the family. The family $(e_j)_j$ is outside the image. This shows the failure of the finite-basis reconstruction mechanism without finite dimension, independently of any theory of completions of infinite number field extensions.

**The finite part of the normalized trace.** Put $t(l)=[L:K]^{-1}\operatorname{Tr}_{L/K}(l)$. The published all-place construction first splits the tensor into infinite and finite factors, then uses the respective equivalences to reach the adèle ring of $L$. On the finite factor, the inverse just proved gives $\sum_i b_i\otimes c_i(y)$. Restricting the operation $l\otimes a\mapsto t(l)a$ to that factor therefore gives
$$
y\longmapsto \sum_i\delta_K(t(b_i))c_i(y).
$$
To identify the $v$th entry, consider $B_v$ as a $K_v$-algebra. The trace of multiplication by $\theta_v(1\otimes b_i)$ is the scalar extension of $\operatorname{Tr}_{L/K}(b_i)$. Expanding the $v$-block of $y$ and applying this linear trace shows that the $v$th entry of the displayed retraction is
$$
\frac{1}{[L:K]}\sum_{w\mid v}\operatorname{Tr}_{L_w/K_v}(y_w).
$$
In particular $j(a)=\Phi(1\otimes a)$ and the retraction sends it to $a$, since $t(1)=1$. The consumer is the linear map **traceRetraction**, composed with the inverse of **adeleTensorEquiv** in **adeleRetraction**. It uses the global degree as a common denominator. Principal descent, idèle class injectivity and Galois fixed-unit descent use the all-place retraction and their own hypotheses as detailed in the published companion. [Normalized traces and idèle class injectivity](11-normalized-traces-and-idele-class-injectivity.md)

## Reading notes

**[Lean, read], author-level local R3.** The pinned A2 bodies **eventually_localCoord_mem**, **continuous_finiteCoord**, **finiteTensorMap_sum_finiteCoord**, **sum_finiteCoord_finiteTensorMap**, **finiteTensorEquiv** and their finite-coordinate suppliers give the correspondence above. In particular, the Lean integrality proof projects the bad set of the adèle already multiplied by a diagonal trace-dual element. The finite denominator argument explains the same bound in terms of integers of the number field. The continuity proof in Lean works on the stages indexed by principal filters. The finite theorem **finiteTensorEquiv** is an algebra equivalence. The homeomorphism here is proved in the stated finite free coordinate topology. The all-place equivalence and its topological wrapper consume a separate infinite-place construction. The source register identifies the exact lines read and the named local degree, infinite-place and library inputs inherited at their existing scope. [Declaration map and references](../sources/SOURCES.md#ch11-finite-tensor-sources)
