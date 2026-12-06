# Finite integral closure by the trace pairing

A finite extension of function fields has a finite basis over the smaller field. To pass from fields to coordinate rings we need a stronger assertion: one finite list of module generators must account for every integral element, even though those elements satisfy different monic equations. The trace pairing converts this question into a condition on the coordinates of each integral element. This is the finiteness step in the [normalized cover charts of Chapter 12](12-normalized-cover-charts-and-localization.md#the-finite-fraction-field-and-smoothness-assertions).

Two quadratic extensions illustrate the problem. In $\mathbb Q(\sqrt5)$, the integral elements include $(1+\sqrt5)/2$, so the field basis made of integral elements $1,\sqrt5$ misses elements of the ring of integers in its $\mathbb Z$-span. In the extension given by $s^2=t$ over $\mathbb Q(t)$, the basis $1,s$ spans the entire integral closure over $\mathbb Q[t]$. Its trace dual also contains $1/(2s)$, which has a pole at $s=0$. We will calculate both closures and see where the extra fractions enter.

## Integrality and the trace

Let $A$ be a domain, $K$ its fraction field, and $L/K$ a finite field extension. We view these rings as subrings of $L$. An element is **integral over** $A$ when it satisfies a monic polynomial with coefficients in $A$. The integral elements in an overfield form a subring containing $A$, by the finite-algebra and determinant argument for integrality. Write $B$ for that subring in $L$. Call $A$ **normal** when it contains every element of $K$ integral over $A$. A finite $A$-module means a finitely generated $A$-module. [Integrality and the determinant argument](12-galois-representations-and-local-langlands.md#how-a-finite-set-of-coefficients-makes-integrality-transitive)

For $z\in L$, write $m_z$ for the $K$-linear map $u\mapsto zu$ on $L$. The field trace $\operatorname{Tr}_{L/K}(z)$ is the matrix trace of $m_z$. Its characteristic polynomial lies in $K[X]$. The **trace pairing** is the symmetric $K$-bilinear form
$$
T(z,u)=\operatorname{Tr}_{L/K}(zu).
$$

**Lemma 1 (scaling a finite list to integral elements).** A $K$-basis of $L$ can be multiplied by one nonzero element of $A$ so that all its vectors belong to $B$.

*Proof.* For a vector $v$ in the basis, choose a monic equation $v^r+\sum_{j=0}^{r-1}c_jv^j=0$ over $K$, with $r\ge 1$. Such an equation comes from linear dependence of powers of $v$ in the finite-dimensional space $L$. Write each $c_j=a_j/b_j$ with $a_j,b_j\in A$ and $b_j\ne0$, allowing denominator $1$ for zero coefficients. Across the finitely many basis vectors take the product $a$ of all these denominators. The domain property gives $a\ne0$. In each equation, $ac_j$ lies in $A$, and every $r-j$ is positive. Thus $a^{r-j}c_j=a^{r-j-1}(ac_j)$ lies in $A$. The equation
$$
(av)^r+\sum_{j=0}^{r-1}(a^{r-j}c_j)(av)^j=0
$$
is monic and follows by multiplying the original equation by $a^r$. Multiplication by $a$ has inverse multiplication by $1/a$ on $L$, so the scaled family is still a $K$-basis. [Pinned declarations](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)

**Lemma 2 (trace of an integral element).** If $A$ is normal and $z$ is integral over $A$, then $\operatorname{Tr}_{L/K}(z)\in A$. In fact all coefficients of the characteristic polynomial of $m_z$ belong to $A$.

*Proof.* Take a monic $P\in A[X]$ with $P(z)=0$. Fix an algebraic closure $\Omega$ of $K$ and view the matrix of $m_z$ there. It satisfies $P(m_z)=0$, because composition of multiplication maps is multiplication by the product, including multiplication by scalars for constant terms. For each root $\lambda$ of the characteristic polynomial over $\Omega$, the matrix $\lambda I-m_z$ is singular. Choose a nonzero vector in its kernel. Applying $P(m_z)$ to that vector gives $P(\lambda)$ times the vector, so $P(\lambda)=0$. Thus each eigenvalue is integral over $A$. The coefficients of the characteristic polynomial are signed elementary symmetric polynomials in these roots, counted with their multiplicities. Since the integral elements in $\Omega$ form a subring, the coefficients are integral over $A$. They belong to $K$, so normality puts them in $A$. In $\det(XI-m_z)$ the coefficient one degree below the leading term is minus the sum of the diagonal entries: with exactly one constant entry in a term of the determinant, the other entries must be diagonal, forcing the last entry onto the diagonal as well. This gives the desired trace. In particular $T(z,u)\in A$ for $z,u\in B$, since $zu\in B$. [Pinned trace proof and classical references](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)

**Lemma 3 (nondegeneracy).** If $L/K$ is separable, the trace pairing has zero radical.

*Proof.* The primitive element theorem gives $L=K(\theta)$. Apply the trace-matrix theorem of Chapter 5 to the minimal polynomial of $\theta$. In its power basis the determinant is the square of the Vandermonde determinant in the roots of that polynomial. The roots are pairwise distinct by separability, so this determinant is nonzero over a splitting field and therefore over $K$. The conclusion holds in any $K$-basis. This is the same field input used by Mathlib's <code>traceForm_nondegenerate</code>. [Primitive elements](05-the-square-root-barrier-core-gm.md#5319-primitive-elements-and-power-bases-for-separable-extensions) · [Trace matrix of a quotient presentation](05-the-square-root-barrier-core-gm.md#53110-power-bases-from-the-quotient-ring-remainders-multiplication-matrices-and-transport) · [Pinned declarations](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)

## The trace dual and a common denominator

**Theorem (finite integral closure).** Let $A$ be a normal Noetherian domain with fraction field $K$. If $L/K$ is finite separable, its integral closure $B$ over $A$ is finite as an $A$-module.

*Proof.* Let $e_1,\ldots,e_n$ be a $K$-basis in $B$ from Lemma 1, and put $M=\sum_i Ae_i\subset B$. The Gram matrix $G=(T(e_i,e_j))_{i,j}$ lies in $\operatorname{Mat}_n(A)$ by Lemma 2. It is invertible over $K$ by Lemma 3. The vectors
$$
f_j=\sum_i (G^{-1})_{ij}e_i
$$
satisfy $T(e_i,f_j)=\delta_{ij}$ by matrix multiplication. They form a $K$-basis since $G^{-1}$ is invertible. The trace dual of $M$ is
$$
M^\vee=\{z\in L:T(z,m)\in A\text{ for every }m\in M\}
       =\bigoplus_j Af_j.
$$
Indeed, $T(z,m)\in A$ for all $m\in M$ exactly when $T(z,e_i)\in A$ for all $i$, by $A$-linearity. In the dual basis these values are exactly the coordinates of $z$. In particular every $z\in B$ belongs to $M^\vee$ because each product $ze_i$ is integral over $A$ and has trace in $A$.

Put $\Delta=\det G\in A$. It is nonzero. The adjugate identity is $G\operatorname{adj}(G)=\Delta I$. Each entry of $\operatorname{adj}(G)$ is a signed minor of $G$ in $A$, with the empty minor equal to $1$ for $n=1$. Thus $\Delta f_j=\sum_i\operatorname{adj}(G)_{ij}e_i\in M$ for every $j$. For $z\in B$ the coefficients in its $f_j$ expansion are in $A$, so $\Delta z\in M$. This gives the fixed bounds
$$
M\subseteq B\subseteq M^\vee\subseteq \Delta^{-1}M
$$
with one denominator for the entire ring $B$.

The $A$-module $M^\vee$ is free on the $n$ vectors $f_j$. To see the full role of Noetherianity, every submodule of $A^n$ is finitely generated. For $n=0$ this is immediate. For $n\ge1$, the projection of a submodule to the last coordinate is an ideal of $A$ and has finitely many generators. Choose lifts of those generators in the submodule. Subtracting suitable combinations of the lifts takes any element into the submodule with last coordinate zero. This kernel is a submodule of $A^{n-1}$ and has finitely many generators by induction. Together the two lists generate. Apply this to $B\subseteq M^\vee$. Equivalently, multiplication by $\Delta$ identifies $B$ with the submodule $\Delta B$ of $M$. [Stacks Project, Lemma 10.161.8](https://stacks.math.columbia.edu/tag/032L) · [Pinned source map](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)

The proof uses the Noetherian and normal domain hypotheses in any dimension. The Mathlib declaration <code>IsIntegralClosure.finite</code> lives in a Dedekind-domain file because that file later specializes its results. The local production body first proves that the integral closure injects into the finite span of the trace-dual basis, transfers the Noetherian module property, and then takes finite generation. The adjugate calculation above makes the uniform denominator of that span explicit. Here a basis of $L$ made of integral elements and an $A$-basis of the whole integral closure are two different notions. [Pinned source map](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)

## Worked example over the integers

The base $\mathbb Z$ is a Euclidean domain, hence Noetherian and integrally closed. Write $r=\sqrt5$ and $w=(1+r)/2$. The polynomial $X^2-5$ is irreducible over $\mathbb Q$ since a rational square has even $5$-adic exponent, and it has distinct roots $r,-r$. The basis $1,r$ is integral since $r^2=5$. For $z=a+br$ with $a,b\in\mathbb Q$, multiplication has matrix $\begin{pmatrix}a&5b\\ b&a\end{pmatrix}$. Its characteristic polynomial is $X^2-2aX+a^2-5b^2$. In particular the Gram matrix in $1,r$ and its inverse are
$$
G=\begin{pmatrix}2&0\\0&10\end{pmatrix},\qquad
G^{-1}=\begin{pmatrix}1/2&0\\0&1/10\end{pmatrix}.
$$
For $M=\mathbb Z+\mathbb Zr$, the dual is $\frac12\mathbb Z+\frac1{10}\mathbb Z r$ inside the field. The determinant $\Delta=20$ clears its coordinates in $1,r$.

The dual contains the integral element $w$, whose coordinates in the dual basis are $(1,5)$. To identify the entire closure, use the trace-and-norm parity calculation in Chapter 10 for this same field. It gives $B=\mathbb Z+\mathbb Zw$. The columns of $1,r$ in that basis are $(1,0)^{\mathsf T}$ and $(-1,2)^{\mathsf T}$ since $r=2w-1$. In particular the second coordinate modulo $2$ identifies $B/M$ with $\mathbb Z/2\mathbb Z$. The integral basis has Gram entries $2,1,1,3$ by $w^2=1+w$, so its determinant is $5$ and $\det G=2^2\cdot 5$. The trace-dual bound therefore contains the index-$2$ enlargement, with the norm condition from Chapter 10 recovering the integral closure inside that bound. [The quadratic integral basis and index calculation](10-congruence-modules-to-sha.md#104131-only-finitely-many-places-have-inertia-moving-a-fixed-finite-extension)

## Worked example over a polynomial ring

Let $A=\mathbb Q[t]$, $K=\mathbb Q(t)$, and put $L=\mathbb Q(s)$ with $s$ transcendental and $t=s^2$. The polynomial $X^2-t$ is irreducible over $K$: the exponent of the prime $t$ in the numerator minus its exponent in the denominator of a rational square is even. The polynomial has distinct roots $s,-s$, and $s$ is integral over $A$. The ring $A$ is a Euclidean domain, hence Noetherian and integrally closed. Multiplication by $a+bs$ for $a,b\in K$ has matrix $\begin{pmatrix}a&tb\\ b&a\end{pmatrix}$ in $1,s$. Its trace is $2a$ and its determinant is $a^2-tb^2$. For $M=A+As$,
$$
G=\begin{pmatrix}2&0\\0&2t\end{pmatrix},\qquad
G^{-1}=\begin{pmatrix}1/2&0\\0&1/(2t)\end{pmatrix},\qquad
M^\vee=A\frac12\ \oplus\ A\frac{s}{2t}.
$$
Here $\Delta=4t$ is nonzero and multiplies the dual generators to $2t,2s$ in $M$. Since $2$ is a unit in $A$, the trace conditions for any integral $a+bs$ yield $a\in A$ and $c=tb\in A$. Lemma 2 also gives $a^2-tb^2\in A$. Hence $c^2/t=a^2-(a^2-tb^2)\in A$, so $t\mid c^2$. Primality of $t$ gives $t\mid c$, and $b=c/t$ belongs to $A$. Conversely every element of $A+As$ is integral since $s$ is integral. Every polynomial in $s$ splits uniquely into even and odd powers, so
$$
B=A+As=\mathbb Q[s].
$$
The extra dual generator $s/(2t)=1/(2s)$ is outside $B$, with characteristic polynomial $X^2-1/(4t)$ over $K$. Its trace pairings with $1,s$ are $0,1$. These pairings impose only the linear conditions from the dual, while the constant term imposes another condition on integrality.

## What fails in characteristic p

Take $A=\mathbb F_p[t]$, $K=\mathbb F_p(t)$ and $L=\mathbb F_p(s)$ with $s^p=t$ and $s$ transcendental. The polynomial $X^p-t$ is Eisenstein at $t$, and over an algebraic closure it is $(X-s)^p$. Hence $1,s,\ldots,s^{p-1}$ is a $K$-basis and $L/K$ is purely inseparable, since $(\sum_i a_i s^i)^p=\sum_i a_i^pt^i\in K$ for $a_i\in K$. In this basis, multiplication by $s^i$ for $0<i<p$ moves each exponent to a different residue modulo $p$, inserting a factor of $t$ when it wraps past $p-1$. All its diagonal entries are zero. Multiplication by $1$ has trace $p=0$. By linearity the trace vanishes identically on $L$, so the Gram matrix is zero and there is no trace-dual basis. The set defined by the dual membership condition is all of $L$.

The integral closure in this calculation is still $\mathbb F_p[s]$, free over $A$ on $1,s,\ldots,s^{p-1}$. Indeed $s$ is integral, so $\mathbb F_p[s]=A[s]$ is integral over $A$. Conversely any element of $L$ integral over $A$ satisfies the same monic equation over $\mathbb F_p[s]$. This polynomial ring is integrally closed in its fraction field $L$, so the element belongs to it. The example isolates the failure of the separable input to the trace argument.

## The call in the normalized chart

In Chapter 12 write $A_I\subset F$ for <code>rA k x I</code>. Here $K/F$ is the extension of function fields. Thus the letters $K,L$ in the theorem above correspond here to $F,K$. For $i\in I$, the chart supplies the domain $A_I$ with fraction field $F$ and its Noetherian property via <code>standardOpenCoordinateRing_isFractionRing_isNoetherianRing</code>. It supplies integral closedness via <code>rA_isIntegrallyClosed</code>. The cover assumption <code>h : IsFinCover k K x</code> supplies finite dimensionality and separability through <code>h.fin</code> and <code>h.sep</code>. At <code>BoundaryChartHodgeMatrix.lean:80</code>, <code>rA_finite</code> calls <code>IsIntegralClosure.finite</code> on exactly $A_I,F,K$ and the integral closure of $A_I$ in $K$.

The producer <code>rB_finite_frac_smooth</code> assumes characteristic zero of $k$ and chooses $i\in I$ from nonemptiness. Its three entries are <code>rA_finite h hi</code>, <code>rB_frac h hi</code>, and <code>rB_smooth h hi</code>. The second invokes the library's fraction-field result for an integral closure in a finite extension. The third takes <code>h.smooth i</code>, the smoothness over $k$ of the integral closure on the singleton chart. It applies <code>smooth_of_le_away</code> using the principal localization from the normalized chart comparison, and composition of smooth morphisms. The chart companion gives this localization and records the geometric supply of the singleton hypothesis. [Normalized cover charts and localization](12-normalized-cover-charts-and-localization.md) · [Declaration map](../sources/SOURCES.md#ch12-finite-integral-closure-by-trace)
