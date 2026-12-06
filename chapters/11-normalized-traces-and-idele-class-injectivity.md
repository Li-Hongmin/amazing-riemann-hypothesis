# Normalized traces and idèle class injectivity

*Chapter 11 companion. Living draft.*

## Motivation

Let $L/K$ be a finite extension of number fields. Extending an idèle of $K$ to $L$ means putting its $v$-component into every completion above $v$. This sends principal idèles to principal idèles. To prove that the map on classes is injective, we need the reverse test: if an extended idèle is the diagonal image of one element of $L^\times$, does the original idèle come from one element of $K^\times$?

The field trace supplies an additive way back. Divide it by $[L:K]$ so that it fixes scalars, then extend the construction to adèles. The decisive feature is that the resulting map takes a diagonal element of $L$ to a diagonal element of $K$. It can therefore recover the original principal element from an equality in the adèle ring. [Chapter 11 context](11-the-window-bound-vwin.md) · [Sources](../sources/SOURCES.md#ch11-trace-descent-sources)

## Example 1. The Gaussian extension at every place

In $L=\mathbb Q(i)$ the multiplication matrix of $a+bi$ in the basis $(1,i)$ is $\begin{pmatrix}a&-b\\ b&a\end{pmatrix}$. Its trace is $2a$. The normalized field trace sends $a+bi$ to $a$. We can compute the same projection on each block of completions over $\mathbb Q$.

**Split odd primes.** If $p\equiv1\bmod 4$, the cyclic group $\mathbb F_p^\times$ has an element of order four. It is a simple root of $X^2+1$ and lifts to a root $r\in\mathbb Z_p$. The roots $r,-r$ give the two factors of $\mathbb Q_p[X]/(X^2+1)=\mathbb Q_p\times\mathbb Q_p$. Multiplication by $(u,v)$ has diagonal matrix with entries $u,v$, so $R_p(u,v)=(u+v)/2$. At $p=5$, take $r\equiv2\bmod 5$. Evaluation sends $a+bi$ to $(a+br,a-br)$ and the average returns $a$. For an independent pair, $R_5(3,7)=5$. The scalar map sends $x$ to $(x,x)$ and the average returns $x$.

**Inert odd primes.** If $p\equiv3\bmod 4$, there is no element of order four in $\mathbb F_p^\times$, so $X^2+1$ is irreducible modulo $p$. Since $\mathcal O_L=\mathbb Z[i]$, the prime is inert and the local integer ring is $\mathbb Z_p[i]$. The matrix above over $\mathbb Q_p$ gives $R_p(a+bi)=a$. In particular $R_3(4+i)=4$, and $R_3(i)=0$ even though $i$ is a local unit. At every odd prime the denominator $2$ is a unit, so integral inputs give integral output. The split example also shows that two units can map to a nonunit.

**The prime $2$.** With $\pi=1+i$, the polynomial $\pi^2-2\pi+2=0$ is Eisenstein and there is a single ramified quadratic completion $\mathbb Q_2(i)$. In the basis $(1,\pi)$ multiplication by $a+b\pi$ has matrix $\begin{pmatrix}a&-2b\\ b&a+2b\end{pmatrix}$. Thus $R_2(a+b\pi)=a+b$. The integer ring $\mathbb Z_2[\pi]$ maps into $\mathbb Z_2$ in this example even though the general restricted-product argument permits a denominator at $2$.

**The real place.** The unique place upstairs is complex. In the real basis $(1,i)$ of $\mathbb C$, multiplication by $u+iv$ has trace $2u$. Hence $R_\infty(z)=(z+\overline z)/2=\operatorname{Re} z$. For example $R_\infty(4+3i)=4$, and real scalars are fixed.

A single principal input uses the same field element at all these places. For $l=3+2i$, the two split entries average to $3$, the inert formula gives $3$, the ramified expression $1+2\pi$ gives $1+2=3$, and the complex formula gives $3$. Thus its full diagonal adèle retracts to the full diagonal adèle of $3$. This principal idèle lies outside the image of the extension map, since its complex coordinate $3+2i$ lies outside the embedded real completion. For a genuine descent test, take the principal idèle of $3$ upstairs. Its two entries at $5$ are $(3,3)$, its coordinates at $3$ and $2$ are both the scalar $3$, and its complex coordinate is real. Its retraction is the principal idèle of $3$ downstairs. [Gaussian integer ring and local decomposition references](../sources/SOURCES.md#ch11-trace-descent-sources)

The inverse of the finite adèle factor is constructed in the companion on trace-dual coordinates. It proves the restricted-product and topological steps used by that factor. [Finite adèles and tensor base change](11-finite-adele-tensor-base-change.md)

## Definitions and the local trace lemma

Write $\mathbb A_K$ for the product of the infinite completions with the restricted product of the finite $K_v$ with respect to their valuation rings $\mathcal O_v$. For a finite or infinite place $w$ of $L$ over $v$, write $\iota_{w/v}:K_v\to L_w$ for the completion embedding. The adèle ring map $j$ has components $j(a)_w=\iota_{w/v}(a_v)$. A finite exceptional set of $v$ gives a finite exceptional set of $w$ since each fiber is finite and $\iota_{w/v}(\mathcal O_v)\subseteq\mathcal O_w$. Write $d_K:K\to\mathbb A_K$ for the diagonal ring map. Then $j(d_K(k))=d_L(k)$, viewing $k$ on the right in $L$.

The idèle group is $I_K=\mathbb A_K^\times$. Its elements have nonzero coordinates everywhere and unit coordinates at almost all finite places. Indeed, for an adèle and its componentwise inverse to both be adèles, both coordinates must be integral away from a finite set. Denote the unit-group map of $j$ by $j^\times$ and the principal map by $\Delta_K:K^\times\to I_K$. The idèle class group is $C_K=I_K/\Delta_K(K^\times)$, with quotient $q_K$. The diagonal compatibility gives a homomorphism $j_C:C_K\to C_L$ sending $[x]$ to $[j^\times(x)]$.

For $n=[L:K]$ put $t(l)=n^{-1}\operatorname{Tr}_{L/K}(l)$, with trace defined by multiplication on the $K$-space $L$. At each $v$ set $B_v=\prod_{w\mid v}L_w$. We use the classical completion isomorphism $L\otimes_K K_v\simeq B_v$ that sends $l\otimes u$ to $(l_w\iota_{w/v}(u))_{w\mid v}$. In particular the $K_v$-dimension of $B_v$ is $n$.

**Lemma (the coordinate retraction).** For every $y\in\mathbb A_L$, the coordinates

$$
R(y)_v=\frac1n\sum_{w\mid v}\operatorname{Tr}_{L_w/K_v}(y_w)
$$

define an adèle of $K$. The map $R$ is $\mathbb A_K$-linear using $j$ for the action on $\mathbb A_L$. For every $a\in\mathbb A_K$ and every $l\in L$ one has $R(j(a))=a$ and $R(d_L(l))=d_K(t(l))$.

**Proof.** At a finite place the ring $\mathcal O_w$ is a finite torsion-free, hence free, module over the discrete valuation ring $\mathcal O_v$. For $y_w\in\mathcal O_w$, the multiplication matrix on an $\mathcal O_v$-basis has integral entries and becomes the field multiplication matrix after inverting the uniformizer. Its trace therefore lies in $\mathcal O_v$. Outside the finite set of primes dividing $n$ and the projections of the finitely many nonintegral places of $y$, each summand is integral and $n$ is a unit. At the infinite places there are finitely many coordinates and no integrality condition. A real completion of $K$ uses a sum of real entries and twice the real parts of complex entries. A complex completion of $K$ uses one contribution of degree one from each complex completion above it, expressed through the chosen completion maps.

Linearity over $K_v$ gives $\mathbb A_K$-linearity coordinate by coordinate. On an embedded scalar, multiplication in $B_v$ by that scalar is a scalar operator on an $n$-dimensional space. Its trace is $na_v$, so normalization gives $a_v$. In particular each whole block is divided by the global degree $n$, even when the block has several factors. On $d_L(l)$, multiplication in $B_v$ is the scalar extension of multiplication by $l$ on $L$. A field basis gives the very same matrix with entries now in $K_v$. Its trace is the image of $\operatorname{Tr}_{L/K}(l)$. Traces of the blocks add, giving the second identity at every $v$. $\square$

**Archive correspondence [Lean, read].** In *Adele/BaseChange.lean:117–153*, **normalizedTrace** scales the field trace by the inverse of the finrank and **normalizedTrace_one** proves $t(1)=1$. Under **adeleTensorEquiv**, **traceRetraction** is $l\otimes a\mapsto t(l)a$. To identify it with the displayed local formula, evaluate on $l\otimes a$. The $w$-coordinate is $l_w\iota_{w/v}(a_v)$, so by the preceding trace computation the formula gives $t(l)_v a_v$. Pure tensors additively span and both formulas are additive. This explains the coordinates of **adeleRetraction** without another construction of the tensor equivalence. The source evaluates $1\otimes a$ for **adeleRetraction_adeleMap**, and evaluates $l\otimes1$ for **adeleRetraction_algebraMap** in *IdeleGroups/IdeleNorms/BaseChange.lean:120–126*. [A2 pin, file prefixes and declarations](../sources/SOURCES.md#ch11-trace-descent-sources)

## Principal descent and the class-map kernel

**Lemma (principal descent, [Lean, read]).** For every finite extension $L/K$ of number fields and every $x\in I_K$, if $j^\times(x)=\Delta_L(l)$ for some $l\in L^\times$, then $k=t(l)$ is nonzero and $x=\Delta_K(k)$. In fact $l$ is the image of $k$ in $L$.

**Proof.** Forget the unit structure in the equality and apply $R$. The two identities of the local trace lemma give $x=d_K(t(l))$ in $\mathbb A_K$. If $t(l)=0$, then $x=0$ in the nonzero ring $\mathbb A_K$, contrary to $x$ having an inverse. Thus $k\in K^\times$ and equality of the underlying adèles gives equality of the units. Applying $j^\times$ to $x=\Delta_K(k)$ gives $\Delta_L(l)=\Delta_L(k)$. The principal map is injective since the map from $L$ into a completion is injective. $\square$

The production body **mem_range_diagonal_of_ideleEmbedding** first extracts $l$, uses the two adèle identities to obtain the underlying equality, derives $t(l)\ne0$ from the unit, and constructs the downstairs witness with **Units.mk0**. The equality of the two generators upstairs is the additional immediate consequence just shown. A nonzero input to $R$ can have zero output. It is the hypothesis that the input is the extension of a unit that makes this particular trace nonzero. [A2, IdeleGroups/IdeleNorms/BaseChange.lean:233–244](../sources/SOURCES.md#ch11-trace-descent-sources)

**Theorem (class-map injectivity, [Lean, read]).** For every finite extension of number fields $L/K$, the homomorphism $j_C:C_K\to C_L$ is injective.

**Proof.** Take $c\in C_K$ with $j_C(c)=1$ and choose $x\in I_K$ with $q_K(x)=c$. Then $q_L(j^\times(x))=1$, which means $j^\times(x)\in\Delta_L(L^\times)$. The lemma gives $x\in\Delta_K(K^\times)$, hence $c=1$. If two classes have equal images, their quotient belongs to this trivial kernel. The formal proof **ideleClassMap_injective** uses **mk_surjective**, the computation rule **ideleClassMap_mk**, and **ker_mk** in both fields. The only descent invoked is the preceding lemma. The finite-subfield wrapper supplies the scalar inclusion and specializes this same theorem. Its injectivity is also used for the maps into the direct limit of idèle class groups. [A2, IdeleGroups/IdeleNorms/BaseChange.lean:246–251 and direct-limit consumer](../sources/SOURCES.md#ch11-trace-descent-sources)

## Fixed idèles in the Galois case

**Theorem (pointwise descent, [Lean, read]).** Suppose now that $L/K$ is Galois and write $G=\operatorname{Aut}_K(L)$. For every $y\in I_L$ one has

$$
(\forall \sigma\in G,\ \sigma y=y)
\quad\Longleftrightarrow\quad
(\exists x\in I_K,\ j^\times(x)=y).
$$

**Proof.** First let $b\in\mathbb A_L$. Use the adelic basis obtained from a $K$-basis $(e_i)$ of $L$ to write $b=\sum_i d_L(e_i)j(a_i)$ with $a_i\in\mathbb A_K$. Automorphisms fix each $j(a_i)$ and act diagonally on $d_L(e_i)$. Summing uses $\sum_{\sigma\in G}\sigma(e_i)=\operatorname{Tr}_{L/K}(e_i)$. It follows that $\sum_{\sigma\in G}\sigma b=j(\sum_i a_i d_K(\operatorname{Tr}_{L/K}(e_i)))$. This is **exists_adeleMap_eq_sum_smul**. If $b$ is fixed then the sum is $|G|b$, so dividing the displayed preimage by $|G|$ gives a preimage of $b$. The opposite implication follows because $j$ has fixed image. This is the adèle theorem **forall_smul_eq_iff_mem_range**.

For a fixed idèle $y$, apply the adèle theorem to the underlying elements of both $y$ and $y^{-1}$. Obtain $a,a'\in\mathbb A_K$ with $j(a)=y$ and $j(a')=y^{-1}$. Then $j(aa')=1=j(1)$. The adèle retraction implies that $j$ is injective, so $aa'=a'a=1$. The unit with value $a$ and inverse $a'$ is the desired $x$. The opposite implication uses that every extended idèle is fixed. The preimage is unique by injectivity of $j$. $\square$ [A2, IdeleGroups/GaloisOnAdeles/Action.lean:105–135,173–176,191–204](../sources/SOURCES.md#ch11-trace-descent-sources)

Principal descent starts with an idèle **downstairs** and assumes its image is principal. Fixed-idèle descent starts with an arbitrary idèle **upstairs** and assumes equality under every automorphism of a Galois extension. A fixed **class** only supplies equalities in the quotient. The existing fixed-class proof produces a fixed representative by a Hilbert 90 correction and then applies pointwise descent. [Fixed classes and their role in norm limitation](11-norm-limitation-and-abelianization.md#3-from-the-product-norm-to-a-divisor-of-the-index)

## Example 2. A non-Galois cubic and its class map

Take $F=\mathbb Q(\alpha)$ with $\alpha=\sqrt[3]{2}$ real. The polynomial $X^3-2$ is Eisenstein at $2$, and its other roots $\alpha\omega,\alpha\omega^2$, with $\omega$ a primitive cube root of unity, are nonreal. They lie outside the chosen real field $F$. Thus $[F:\mathbb Q]=3$, the extension is non-Galois, and every $\mathbb Q$-automorphism of $F$ is the identity. In the basis $(1,\alpha,\alpha^2)$, reduction by $\alpha^3=2$ gives multiplication by $a+b\alpha+c\alpha^2$ as

$$
\begin{pmatrix}
a&2c&2b\\
b&a&2c\\
c&b&a
\end{pmatrix}.
$$

The trace is $3a$ and the normalized trace is $a$. The trace pairing is a different matrix, with $(i,j)$-entry $\operatorname{Tr}(\alpha^{i+j})$ for $0\le i,j\le2$. Since the traces of $1,\alpha,\alpha^2,\alpha^3,\alpha^4$ are $3,0,0,6,0$, the pairing matrix is $\begin{pmatrix}3&0&0\\0&0&6\\0&6&0\end{pmatrix}$, with determinant $-108$. These formulas use the power basis of the field.

**Local checks.** At $2$ the same Eisenstein polynomial gives one field factor of degree three, with the same multiplication matrix over $\mathbb Q_2$. For example the coordinate $7+2\alpha+\alpha^2$ retracts to $7$. At $5$ the simple root $3$ modulo $5$ lifts to $r\in\mathbb Z_5$. Factoring gives $(X-r)(X^2+rX+r^2)$. The second factor has discriminant $-3r^2\equiv3\bmod 5$, a nonsquare, so the factors have degrees $1$ and $2$. If $\beta$ is the root in the quadratic factor, multiplication by $u+v\beta$ in the basis $(1,\beta)$ has columns $(u,v)$ and $(-vr^2,u-vr)$, hence trace $2u-vr$. The block retraction sends $(s,u+v\beta)$ to $(s+2u-vr)/3$. In particular the pair $(4,1+\beta)$ gives $(6-r)/3$, whereas $(x,x)$ gives $x$. At infinity there is a real factor and a complex factor. The retraction is $(s,z)\mapsto (s+2\operatorname{Re}z)/3$, so $(6,3+4i)$ gives $4$. For a diagonal element $a+b\alpha+c\alpha^2$, the three embedding values have sum $3a$, since $1+\omega+\omega^2=0$. At $5$, reduce the quadratic component to $(a-cr^2)+(b-cr)\beta$. Its trace is $2a-br-cr^2$, which added to $a+br+cr^2$ gives $3a$. At $2$ the diagonal trace is given by the cubic matrix. In particular, a rational principal input such as $\Delta_F(7)$ retracts to $\Delta_{\mathbb Q}(7)$ in the underlying adèle rings.

**Class maps.** For the normal closure $M=\mathbb Q(\alpha,\omega)$, extension along the tower gives injections $C_{\mathbb Q}\hookrightarrow C_F\hookrightarrow C_M$. Their composite is the direct extension map, since the completion embeddings compose at each place. The direct map to $C_M$ has image $C_M^{\operatorname{Gal}(M/\mathbb Q)}$ by the Galois fixed-idèle theorem and the cited fixed-class step. The same description with $\operatorname{Aut}_{\mathbb Q}(F)$ would identify the image with all of $C_F$, which fails.

Indeed, let $y$ have complex coordinate $i$, real coordinate $1$, and every finite coordinate $1$. It is an idèle. Every automorphism of $F/\mathbb Q$ fixes it. If its class came from $C_{\mathbb Q}$, one could write $y=j^\times(x)\Delta_F(l)$ with $x\in I_{\mathbb Q}$ and $l\in F^\times$. At the single place over $2$, $y_2=1$ forces $l$ in $\mathbb Q_2$ inside $\mathbb Q_2(\alpha)$. Comparing the coefficients in the $\mathbb Q_2$-basis $(1,\alpha,\alpha^2)$ gives $l\in\mathbb Q$. The complex coordinate would then be the product of the real number $x_\infty$ and the rational number $l$, contradicting $y_{\mathbb C}=i$. This one class exhibits the failure even after allowing principal changes of representative. [Local completion reference and source scope](../sources/SOURCES.md#ch11-trace-descent-sources)

## Remark. The ideal class quotient forgets coordinates

The finite valuation map sends $x\in I_K$ to $\prod_{v\ {\rm finite}}\mathfrak p_v^{\operatorname{ord}_v(x_v)}$. It takes principal idèles to principal fractional ideals and is surjective by inserting local uniformizers at finitely many places. It induces $\rho_K:C_K\to\operatorname{Cl}(K)$ with kernel the image of $\prod_{v\mid\infty}K_v^\times\times\prod_{v\ {\rm finite}}\mathcal O_v^\times$. Indeed, when the ideal of $x$ is $(k)$, division by $\Delta_K(k)$ makes all finite coordinates units. The full infinite components remain arbitrary.

| Level | Over $K$ | Extension to $L$ | Over $L$ |
|---|---|---|---|
| Idèle classes | $C_K$ | $j_C$ | $C_L$ |
| Finite valuations | $\rho_K\downarrow$ | | $\downarrow\rho_L$ |
| Ideal classes | $\operatorname{Cl}(K)$ | $[\mathfrak a]\mapsto[\mathfrak a\mathcal O_L]$ | $\operatorname{Cl}(L)$ |

The square commutes because $\operatorname{ord}_w(\iota_{w/v}(x_v))=e(w/v)\operatorname{ord}_v(x_v)$, precisely the exponents in extension of ideals. Injectivity across the top permits a nonidentity class to land in the kernel of the right vertical map, so it gives no injectivity statement across the bottom.

For a concrete principalization let $K=\mathbb Q(s)$ with $s^2=-5$ and let $E=K(i)$. The integer ring is $\mathbb Z[s]$. The ideal $\mathfrak p=(2,1+s)$ has quotient $\mathbb F_2$. Since its square is generated by $4,2(1+s),(1+s)^2=-4+2s$, all generators lie in $(2)$, and subtracting the last generator from the middle gives $6$, which with $4$ gives $2$. Thus $\mathfrak p^2=(2)$. A generator of $\mathfrak p$ would have norm $2$, but $a^2+5b^2=2$ has no integral solutions. Over $E$, $(1+i)^2=2i$ and $i$ is a unit. The fractional ideal group is freely generated by the finite primes, so equal squares imply $\mathfrak p\mathcal O_E=(1+i)$. The idèle $x$ with uniformizer $1+s$ at $\mathfrak p$ and coordinate $1$ elsewhere maps to $[\mathfrak p]$. Here $1+s$ is in $\mathfrak p$ but outside $\mathfrak p^2=(2)$, so it has valuation one. Its extended class remains nontrivial by the theorem. Dividing the extended idèle by $\Delta_E(1+i)$ makes every finite coordinate a unit, exhibiting exactly where the nontrivial class goes in the square. This describes principalization with one explicit ideal, without invoking a class field existence theorem. [Classical comparison and principalization reference](../sources/SOURCES.md#ch11-trace-descent-sources)

## Reading notes

Neukirch obtains the principal descent and the induced injection for arbitrary finite extensions by passing to a normal closure. The archive gives a direct argument using normalized trace on the original fields. Milne gives the Galois fixed-class comparison using cohomology. The source register specifies the declarations read for this chapter and the inherited tensor and Hilbert 90 inputs. The hand calculations are textbook examples. The Lean tags denote local proof-body reading. Kernel replay and reachability from **Main** are outside that reading. [Declaration dictionary and literature](../sources/SOURCES.md#ch11-trace-descent-sources)
