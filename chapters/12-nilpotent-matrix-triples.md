# Nilpotent matrices and explicit sl2 triples

## Motivation

Applying a nilpotent operator repeatedly gives a chain of vectors ending at zero. The same chain can carry a representation of the Lie algebra of trace-zero two-by-two matrices. Keep the given operator as the raiser, let a diagonal operator record position in the chain, and solve for the coefficients of the reverse arrows. The difference between the two possible round trips must equal the diagonal weight.

This [Chapter 12](12-galois-representations-and-local-langlands.md#nilpotent-matrix-triples-companion) companion works over $\mathbb C$ in finite dimension. The matrix proofs are classical [Expository]. [Source register](../sources/SOURCES.md#ch12-nilpotent-matrix-triples-sources)

## A first example

Use columns and write $E_{ij}$ for the matrix unit in row $i$, column $j$. In dimension two set $e=E_{12}$ and $f=E_{21}$. The products $ef=E_{11}$ and $fe=E_{22}$ give $h=E_{11}-E_{22}$. Bracketing a diagonal matrix with $E_{ij}$ multiplies that unit by the difference of its diagonal entries in positions $i$ and $j$. The two differences here are $2$ and $-2$. These three matrices are the standard generators of $\mathfrak{sl}_2$.

## Definitions and chains for the given operator

Let $V$ be a finite-dimensional complex vector space. An endomorphism $e$ is *nilpotent* if $e^d=0$ for a positive integer $d$. The bracket is $[A,B]=AB-BA$. A *Jordan chain of length $d$* is an independent list $v_0,\ldots,v_{d-1}$ with $ev_0=0$ and $ev_j=v_{j-1}$ for $1\le j<d$. Its matrix $J_d$ has ones immediately above the diagonal.

**Lemma 1 (chain basis).** Every nilpotent endomorphism of a finite-dimensional space has a basis formed from Jordan chains.

*Proof.* Use the empty basis on the zero space. Otherwise take the least positive $d$ with $e^d=0$ and choose $w$ with $e^{d-1}w\ne0$. Set $v_j=e^{d-1-j}w$. In a nonzero linear relation, applying $e^j$ for the largest index $j$ with nonzero coefficient would leave that coefficient times $v_0$. This proves independence. On the chain span $W$, define $\ell(v_j)=\delta_{0j}$ and extend $\ell$ to a linear functional on $V$. Define
$$
\pi(x)=\sum_{j=0}^{d-1}\ell(e^j x)v_j.
$$
Since $\ell(e^j v_k)=\delta_{jk}$, the map $\pi$ is the identity on $W$. Applying $e$ to the sum shifts the coefficients one place and the final coefficient of $\pi(ex)$ is $\ell(e^d x)=0$. Hence $e\pi=\pi e$. Now $V=W\oplus\ker\pi$ and the kernel is $e$-stable. Apply induction on dimension to the restriction to $\ker\pi$. Each stage chooses a vector, extends a functional and solves a linear kernel in the original space. $\square$

## Solving the three brackets

**Theorem 2 (explicit matrix completion).** Given nilpotent $e\in\operatorname{End}_{\mathbb C}(V)$, there are trace-zero $h,f$ on the same $V$ such that
$$
[h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h.
$$
On each chain of length $d$ the formulas are
$$
hv_j=(d-1-2j)v_j,\qquad
fv_j=(j+1)(d-1-j)v_{j+1}\quad (0\le j<d-1),\qquad
fv_{d-1}=0.
$$

*Proof.* Seek $hv_j=a_jv_j$ and $fv_j=c_jv_{j+1}$, with $c_{-1}=c_{d-1}=0$ as endpoint coefficients. The coefficient in $[h,e]v_j$ for $j\ge1$ is $a_{j-1}-a_j$, so $a_j=a_0-2j$. Both terms vanish on $v_0$. In the two round trips, $efv_j=c_jv_j$ and $fev_j=c_{j-1}v_j$, including both endpoints. Thus $c_j-c_{j-1}=a_j$. Summing all the equations gives $0=da_0-d(d-1)$, so $a_0=d-1$. The partial sums give
$$
c_j=\sum_{k=0}^j(d-1-2k)=(j+1)(d-1-j).
$$
The expression is zero at $j=-1,d-1$. Finally, $[h,f]v_j=c_j(a_{j+1}-a_j)v_{j+1}=-2fv_j$ for $j<d-1$, and both terms vanish at $v_{d-1}$. This determines the coefficients within the chosen diagonal and reverse-shift form.

Use these formulas on each summand of Lemma 1, including every copy of a repeated block. Brackets are blockwise. The telescope gives trace zero for each diagonal block, and both strict shifts have trace zero. If $A$ is the input matrix and $P$ has the chain vectors as columns, then $AP=PJ$ for the direct sum $J$ of the $J_d$. Let $H,F$ be the block matrices just computed. Return $h=PHP^{-1}$ and $f=PFP^{-1}$. Conjugation preserves brackets and trace, and $PJP^{-1}=A$ by the chain equations. Thus the raising matrix in the verified brackets is exactly the input. $\square$

A zero summand of any dimension is represented by length-one chains, with all three actions zero. For $e=0$, the equations force $h=0$ and then $f=0$. The empty sum covers dimension zero. The three brackets give a Lie algebra action by sending the standard generators to $h,e,f$. If $e\ne0$, a block of length at least two shows that their upper, diagonal and lower parts are linearly independent. The action then embeds $\mathfrak{sl}_2$ in $\mathfrak{sl}(V)$. Mathlib's `IsSl2Triple h e f` includes the field $h\ne0$. The all-zero case gives the trivial action.

## Reading modules and orbits

**Corollary 3 (module labels and conjugacy).** Let $\lambda=(\lambda_1,\ldots,\lambda_r)$ be the chain lengths in decreasing order. The constructed module is $\bigoplus_i V_{\lambda_i-1}$, with $V_m$ the complex irreducible of highest weight $m$ and dimension $m+1$. Nilpotent $\operatorname{GL}(V)$ conjugacy classes are indexed by partitions of $\dim V$. The same classes are obtained under $\operatorname{SL}(V)$ for positive dimension.

*Proof.* The vector $v_0$ has weight $d-1$ and is killed by $e$. The nonzero coefficients $c_j$ give the basis $f^jv_0=(\prod_{k=0}^{j-1}c_k)v_j$. On this basis the lowering step has coefficient one and the raising step from index $j+1$ to $j$ has coefficient $c_j$. This is the model $V_{d-1}$ in [the finite-dimensional classification and Clebsch–Gordan companion](12-sl2-clebsch-gordan.md). Complete reducibility and that classification also show that any action with the given $e$ has these same summands, since the raiser on $V_m$ has one block of length $m+1$. An isomorphism of any two such actions commutes with the given $e$.

Put $b_k=\dim\ker e^k$. Each block contributes its first $\min(k,\lambda_i)$ vectors, so $b_k=\sum_i\min(k,\lambda_i)$. With $b_0=0$, the difference $b_k-b_{k-1}$ counts the lengths at least $k$. Successive differences recover the exact multiplicities. Thus the partition is intrinsic. Equal partitions give conjugate matrices by matching ordered chain bases, and the direct sums of $J_d$ realize all partitions. If a conjugator has determinant $\delta$ and $n=\dim V>0$, multiply it by a scalar $c$ with $c^n=\delta^{-1}$. Scalar matrices commute with $e$, so this gives a determinant-one conjugator. The zero space has just the empty partition and the single orbit. $\square$

The [rational canonical form companion](13-rational-canonical-form.md) interprets a chain as the cyclic module $\mathbb C[t]/(t^d)$. The [additive Jordan–Chevalley companion](13-additive-jordan-chevalley.md) explains how the nilpotent part of a general endomorphism arises.

## Centralizers from linear equations

Write $\mathfrak z_{\mathfrak a}(e)=\{X\in\mathfrak a:[X,e]=0\}$ for the centralizer in a matrix Lie algebra $\mathfrak a$.

**Proposition 4 (centralizer dimension).** In the notation of Corollary 3,
$$
\dim\mathfrak z_{\mathfrak{gl}(V)}(e)
=\sum_{i,j}\min(\lambda_i,\lambda_j)
=\sum_{k\ge1}(\lambda'_k)^2,
$$
where $\lambda'_k$ counts the lengths at least $k$. For $n>0$, $\dim\mathfrak z_{\mathfrak{sl}(V)}(e)$ is one less. Both dimensions are zero on the zero space.

*Proof.* In chain coordinates write $X_{ij}$ for the rectangular block from chain $j$ to chain $i$. The equation in this block is $J_{\lambda_i}X_{ij}=X_{ij}J_{\lambda_j}$, independent of the other blocks. Set $a=\lambda_i$, $b=\lambda_j$, and denote the columns by $x_0,\ldots,x_{b-1}$. The equations are
$$
J_a x_0=0,\qquad J_a x_j=x_{j-1}\quad(1\le j<b).
$$
Every column is determined by the last one $u=x_{b-1}$ via $x_j=J_a^{b-1-j}u$. The first equation becomes $J_a^b u=0$. Conversely, any such $u$ gives columns satisfying every equation. The first $\min(a,b)$ vectors of the target chain are killed by $J_a^b$ and the remaining vectors map to distinct basis vectors. Hence $u$ has exactly $\min(a,b)$ independent coordinates. Each ordered pair contributes independently, including both directions between distinct equal-length blocks. Counting each $\min(a,b)$ by the levels $k$ common to both lengths gives the second sum. The identity commutes with $e$ and has trace $n\ne0$ over $\mathbb C$. Therefore the trace-zero condition is one independent linear equation for $n>0$. $\square$

## Worked matrices

Use one-based matrix indices and write $D(a_1,\ldots,a_n)$ for the diagonal matrix with those entries.

### Jordan type (3,2)

The full matrices are
$$
e=E_{12}+E_{23}+E_{45},\qquad
h=D(2,0,-2,1,-1),\qquad
f=2E_{21}+2E_{32}+E_{54}.
$$
Matrix-unit multiplication gives $ef=2E_{11}+2E_{22}+E_{44}$ and $fe=2E_{22}+2E_{33}+E_{55}$. The diagonal differences are $2$ on each forward entry and $-2$ on each reverse entry. Thus
$$
[h,e]=2E_{12}+2E_{23}+2E_{45},\qquad
[h,f]=-4E_{21}-4E_{32}-2E_{54},\qquad
[e,f]=D(2,0,-2,1,-1).
$$
For example, the centralizer block from length three to length two has columns $(0,0)^{\mathsf T},(t,0)^{\mathsf T},(s,t)^{\mathsf T}$ for arbitrary $s,t$. The full dimensions are $3+2+2+2=9$ and $8$ in $\mathfrak{gl}_5$ and $\mathfrak{sl}_5$, and the module is $V_2\oplus V_1$.

### Jordan type (2,2,1)

The full matrices are
$$
e=E_{12}+E_{34},\qquad h=D(1,-1,1,-1,0),\qquad f=E_{21}+E_{43}.
$$
The products are $ef=E_{11}+E_{33}$ and $fe=E_{22}+E_{44}$. The forward differences are $2,2$ and the reverse differences are $-2,-2$. Hence
$$
[h,e]=2E_{12}+2E_{34},\qquad
[h,f]=-2E_{21}-2E_{43},\qquad
[e,f]=D(1,-1,1,-1,0).
$$
The four ordered blocks between the length-two chains contribute $4\cdot2$. The four ordered blocks joining those chains and the length-one chain contribute $4\cdot1$. The length-one diagonal block contributes one. The dimensions are $13$ and $12$, and the module is $V_1\oplus V_1\oplus V_0$.

### A given rational matrix in non-Jordan coordinates

Start with the first matrix below and $w=(0,0,1)^{\mathsf T}$. Multiplication gives $ew=(1/2,2,0)^{\mathsf T}$, $e^2w=(2,0,0)^{\mathsf T}$ and $e^3=0$.
$$
e=\begin{pmatrix}0&1&1/2\\0&0&2\\0&0&0\end{pmatrix},\qquad
P=\begin{pmatrix}2&1/2&0\\0&2&0\\0&0&1\end{pmatrix},\qquad
P^{-1}=\begin{pmatrix}1/2&-1/8&0\\0&1/2&0\\0&0&1\end{pmatrix}.
$$
The columns of $P$ are $e^2w,ew,w$, so $eP=PJ_3$. Multiplying $PD(2,0,-2)P^{-1}$ and $P(2E_{21}+2E_{32})P^{-1}$ gives
$$
h=\begin{pmatrix}2&-1/2&0\\0&0&0\\0&0&-2\end{pmatrix},\qquad
f=\begin{pmatrix}1/2&-1/8&0\\2&-1/2&0\\0&1&0\end{pmatrix}.
$$
The products $ef$ and $fe$ are
$$
ef=\begin{pmatrix}2&0&0\\0&2&0\\0&0&0\end{pmatrix},\qquad
fe=\begin{pmatrix}0&1/2&0\\0&2&0\\0&0&2\end{pmatrix}.
$$
The three commutators in the original coordinates are
$$
[h,e]=\begin{pmatrix}0&2&1\\0&0&4\\0&0&0\end{pmatrix},\qquad
[h,f]=\begin{pmatrix}-1&1/4&0\\-4&1&0\\0&-2&0\end{pmatrix},\qquad
[e,f]=\begin{pmatrix}2&-1/2&0\\0&0&0\\0&0&-2\end{pmatrix}.
$$
They equal $2e,-2f,h$ respectively. The centralizer dimensions are $3$ and $2$, and the module is $V_2$.

## Small characteristic and the general theorem

The block bracket identities have integer coefficients and survive reduction modulo any prime. The consequences for weights and irreducibility can change. Over $\mathbb F_3$ take $J_4$. The weights become $(0,1,2,0)$ and the reverse coefficients $(3,4,3)$ become $(0,1,0)$. Thus $h=D(0,1,2,0)$ and $f=E_{32}$. The brackets are $2J_4$, $E_{32}=-2f$, and $E_{22}-E_{33}=h$. The first and last weights coincide. The three operators kill $v_0$, so its span is a proper invariant line, and the powers of $f$ on $v_0$ cannot generate the block. Over $\mathbb F_2$ the formulas on $J_3$ give $h=f=0$ and $e\ne0$. All three relations hold because $2=0$, while the nonzero-$h$ condition fails for this completion. The step determining $a_0$ by division by $d$ also requires $d$ to be nonzero in the field.

**Background [Paper].** The general Jacobson–Morozov theorem completes a nonzero adjoint-nilpotent element of a complex semisimple Lie algebra $\mathfrak g$ to a triple that generates a copy of $\mathfrak{sl}_2$ inside $\mathfrak g$. Collingwood and McGovern state the general result in Theorem 3.3.1 and treat type A separately in §3.2. Etingof gives the $\operatorname{GL}(V)$ module formulation in Corollary 11.17. Theorem 2 constructs the operators in the full endomorphism algebra and shows that they lie in its trace-zero subalgebra. Membership in an arbitrary embedded semisimple Lie algebra requires a separate argument. [Collingwood–McGovern](https://www.math.utah.edu/~ptrapa/math-library/mcgovern/CollingwoodMcGovern1.6.pdf#page=23) · [Etingof](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=69)

## Where the archive uses the underlying linear algebra

**Highest weights [Lean, read].** A2 starts from supplied matrix-unit operators. In `RootWeights/HighestWeightDominantHolds.lean:13–43`, `highest_weight_dominant_pair` takes $e=E_{ab}$, $f=E_{ba}$ and $h=E_{aa}-E_{bb}$ in that representation. It handles the zero diagonal-difference operator separately and then builds `IsSl2Triple` from the matrix-unit relations at lines 25–32. The given highest vector is primitive, so the call to Mathlib's `HasPrimitiveVectorWith.exists_nat` at line 35 makes its $h$ eigenvalue a natural number. Mathlib's unit lowering steps and this chapter's unit raising steps put the same quadratic coefficient on opposite arrows. `PolBridge.hwv_dominant` consumes dominance on a finite stable slice at `PolBridge.lean:133–143`, then `PolBridge.isoSub_eq_bot` excludes a non-dominant component at lines 145–149. [Pinned declarations](../sources/SOURCES.md#ch12-nilpotent-matrix-triples-sources)

**Cyclic blocks and a nilpotent calculation [Lean, read].** In the Green character-theory files, `primary_structure` supplies cyclic primary summands and a kernel-rank sum. Taking its polynomial to be $t$ gives the chain-length bookkeeping in Corollary 3. The consumer `primary_conj_of_finrank_ker_eq` uses the primary decomposition interface to match exponents and transport conjugacy via a polynomial-module isomorphism. Its kernel-rank formula sums over single blocks. Proposition 4 sums over ordered pairs. Separately, `nilpotent_model_computation_holds` starts with a specified skew matrix $Y$ of rank at most two, proves $Y^3=0$ and uses it in the finite exponential addition identity. `derivative_of_psi_holds` then reads the character on that one-parameter subgroup. These are local applications of the underlying linear algebra. The matrix completion and centralizer dimension in this chapter are hand proofs. [Pinned declarations](../sources/SOURCES.md#ch12-nilpotent-matrix-triples-sources)

The arithmetic `Row0b` and `RecTExists` interfaces keep their existing labels in the parent chapter, including [Lean] or [Open] at the geometry and arithmetic supply boundaries. Declaration-level reachability from this selection to `Main` and kernel replay of the selected proofs remain [Open] for this companion. [Chapter 12](12-galois-representations-and-local-langlands.md)
