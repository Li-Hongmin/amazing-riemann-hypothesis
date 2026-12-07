# Homogeneous invariants as fixed tensors

## Motivation

A degree-$n$ monomial in the entries of a matrix $Y$ is an entry of the $n$th Kronecker power of $Y$. The order in which we list its factors determines a row and a column of that power. Several choices of order may represent the same monomial. When a polynomial is invariant under left multiplication, can we choose a presentation in which every coefficient row is itself fixed?

The [Hilbert finiteness companion](13-hilbert-finiteness-of-invariants.md) yields finitely many homogeneous invariant generators. The [rational descent companion](09-rational-descent-of-invariant-spaces.md) starts from a fixed coefficient row. The argument here supplies the rows needed between these two steps.

## Two quadratic calculations [Expository]

Write $Y=\begin{pmatrix}a&b\\c&d\end{pmatrix}$. Order the words of row and column indices as $11,12,21,22$. Let $e_{ij}$ be the coefficient row with $1$ at word $ij$ and $0$ elsewhere. Right multiplication by $Y^{\otimes 2}$ sends it to the corresponding row of

$$
Y^{\otimes 2}=
\begin{pmatrix}
a^2 & ab & ab & b^2\\
ac & ad & bc & bd\\
ac & bc & ad & bd\\
c^2 & cd & cd & d^2
\end{pmatrix}.
$$

A presentation assigns a row $\ell_\beta$ to each column word $\beta$. It takes the entry at $\beta$ of $\ell_\beta Y^{\otimes 2}$ and adds the four selected entries. We list families in column order $(11,12,21,22)$.

### Common sign change

For $\Gamma=\{I_2,-I_2\}$, take $F(Y)=a^2+2bc$. Under $Y\mapsto -Y$, both monomials pick up $(-1)^2=1$. The family $(e_{11},0,2e_{12},0)$ evaluates to $a^2+0+2bc+0$. The distinct family $(e_{11},2e_{21},0,0)$ evaluates to $a^2+2bc+0+0$. The two presentations order the factors of $bc$ as $Y_{12}Y_{21}$ and $Y_{21}Y_{12}$.

Choose the first family. Both $I_2^{\otimes 2}$ and $(-I_2)^{\otimes 2}$ are $I_4$, since each entry is a product of two entries of the scalar matrix. Thus the chosen rows $(1,0,0,0)$, $(0,0,0,0)$, $(0,2,0,0)$ and $(0,0,0,0)$ are fixed individually. The row projection in degree two is the identity.

### Determinant under $\mathrm{SL}_2$

Take $F(Y)=ad-bc$. For $g=\begin{pmatrix}r&s\\t&u\end{pmatrix}$, direct expansion gives

$$
(ra+sc)(tb+ud)-(rb+sd)(ta+uc)=(ru-st)(ad-bc).
$$

This equals $F(Y)$ for $g\in\mathrm{SL}_2(\mathbb C)$. The family $(0,e_{12},-e_{12},0)$ evaluates to $0+ad-bc+0$. For $g_+=\begin{pmatrix}1&1\\0&1\end{pmatrix}$, the row $e_{12}$ becomes $e_{12}+e_{22}$, so this presentation has nonfixed rows.

Set $w=e_{12}-e_{21}=(0,1,-1,0)$. The rows of $g^{\otimes 2}$ at words $12$ and $21$ are $(rt,ru,st,su)$ and $(tr,ts,ur,us)$. Their difference is $(ru-st)w$. Hence $w$ is fixed, and $(0,w,0,0)$ gives $0+(ad-bc)+0+0$. The projected family $(0,w/2,-w/2,0)$ has the rows $(0,0,0,0)$, $(0,1/2,-1/2,0)$, $(0,-1/2,1/2,0)$ and $(0,0,0,0)$. Its sum is

$$
0+\tfrac12(ad-bc)-\tfrac12(bc-ad)+0=ad-bc .
$$

This second fixed family comes from applying the row Reynolds projection to the unrestricted family. Indeed, $e_{12}g_+^{\otimes 2}-e_{12}=e_{22}$ and $e_{11}g_+^{\otimes 2}-e_{11}=e_{12}+e_{21}+e_{22}$. Subtracting these puts $e_{12}+e_{21}$ in the span of the orbit differences. The projection kills that sum and fixes $w$. Since $2e_{12}=w+(e_{12}+e_{21})$, the projected rows are $w/2$ and $-w/2$.

## Definitions

Let $I$ be a finite index set and put $A=\mathbb C[X_{ij}\mid i,j\in I]$. Denote its homogeneous degree-$n$ subspace by $A_n$, including zero, and let $\Gamma$ be a family of complex matrices indexed by $I$. Set $J=I^{\{1,\ldots,n\}}$, the words of length $n$ in $I$. The coefficient row space is $V=\mathbb C^J$. Write $K_n(M)=M^{\otimes n}$ for the Kronecker power in these coordinates.

$$
K_n(M)_{\alpha,\beta}=\prod_{k=1}^n M_{\alpha_k,\beta_k},
\qquad
S_g(v)=vK_n(g).
$$

Here $\alpha$ records the row indices of the factors and $\beta$ their column indices. For each $\beta\in J$ define the linear map $p_\beta:V\to A_n$ by

$$
p_\beta(v)=\sum_{\alpha\in J}v_\alpha\prod_{k=1}^n X_{\alpha_k,\beta_k}.
$$

Evaluation at $Y$ gives the $\beta$th entry of $vK_n(Y)$. On $A$ use the linear substitution $T_g$ given by $X_{ij}\mapsto\sum_{h\in I}g_{ih}X_{hj}$, with coefficients unchanged. Then $(T_gF)(Y)=F(gY)$, and $T_g$ preserves $A_n$ because it substitutes linear forms for the variables. The entries of $Y$ can be assigned independently. A complex polynomial vanishing on all such assignments is zero by induction on the number of variables using the univariate root bound. Thus $F(gY)=F(Y)$ for all $Y$ is equivalent to $T_gF=F$. The order of composition is $T_hT_g=T_{gh}$, as evaluation at $Y$ gives $F(g(hY))$. We work with common fixed vectors for the family.

When $n=0$, $J$ consists of the empty word even if $I$ is empty. The empty product is $1$, so $K_0(M)=(1)$ and $p_{\varnothing}$ sends a scalar row to the corresponding constant polynomial. If $I=\varnothing$ and $n>0$, then $J=\varnothing$, $V$ is the zero space, $A=\mathbb C$, and $A_n=0$. The empty family presents zero by the empty sum.

## Lemmas [Expository]

### Monomials give a surjection

The sum of the column maps gives a surjection $\Phi:\bigoplus_{\beta\in J}V\to A_n$, defined by $\Phi((v_\beta)_\beta)=\sum_\beta p_\beta(v_\beta)$.

**Proof.** For a monomial of degree $n$ with coefficient $c$, list its variable indices $(i,j)$, repeating each pair as often as its exponent. Write the resulting list as $(\alpha_1,\beta_1),\ldots,(\alpha_n,\beta_n)$. The family with value $c$ at coordinate $\alpha$ of row $\beta$ and zero at every other coordinate maps to that monomial. Degree zero uses the empty list with its single row and column index. Sum the families for the finitely many monomials of $F\in A_n$. If $A_n=0$, the zero family suffices. $\square$

### Left translation and the column maps

For every $g$ and every $\beta\in J$, $T_gp_\beta(v)=p_\beta(S_gv)$.

**Proof.** Expand the entry at $(\alpha,\beta)$ as

$$
\begin{aligned}
K_n(gY)_{\alpha,\beta}
 &=\prod_{k=1}^n\sum_{h\in I}g_{\alpha_k,h}Y_{h,\beta_k}\\
 &=\sum_{\gamma\in J}
   \left(\prod_{k=1}^n g_{\alpha_k,\gamma_k}\right)
   \left(\prod_{k=1}^n Y_{\gamma_k,\beta_k}\right)
  =\bigl(K_n(g)K_n(Y)\bigr)_{\alpha,\beta}.
\end{aligned}
$$

The expansion chooses one intermediate index per slot and keeps the output word $\beta$. Summing against $v_\alpha$ contracts the old row index $\alpha$, leaving coefficients $(vK_n(g))_\gamma$ on the words $\gamma$. The expansion holds with the variables $X$ in place of the entries of $Y$, giving the asserted polynomial identity. It also gives $S_hS_g=S_{gh}$ when the second matrix is $h$. In particular $\Phi$ is equivariant for the action on the family that applies $S_g$ to each row separately. $\square$

### The two Reynolds operators commute with each column map

Assume each stable subspace of $V$ for the $S_g$ has a stable complement, and likewise for $A$ with the $T_g$. The [stable-complement Reynolds theorem](09-reynolds-from-complements.md#the-reynolds-theorem) supplies projections $R_V$ and $R_A$ on these two spaces. Then

$$
R_Ap_\beta=p_\beta R_V \qquad(\beta\in J).
$$

**Proof.** Let $D_V$ be the linear span of $S_gv-v$ for $g\in\Gamma$ and $v\in V$. The row projection has fixed output and satisfies $v-R_Vv\in D_V$. The polynomial projection fixes invariant polynomials and satisfies $R_A(T_gH)=R_A(H)$ for all $H\in A$. By equivariance,

$$
R_Ap_\beta(S_gv-v)
 = R_A\bigl(T_gp_\beta(v)-p_\beta(v)\bigr)=0 .
$$

By linearity $D_V\subseteq\ker(R_Ap_\beta)$. Applying this to $v-R_Vv$ gives $R_Ap_\beta(v)=R_Ap_\beta(R_Vv)$. The polynomial $p_\beta(R_Vv)$ is fixed by equivariance, so $R_A$ acts on it as the identity. This proves the claimed compatibility across the two spaces. $\square$

## The fixed-row theorem [Expository]

Under these stable-complement hypotheses, for every $F\in A_n$ with $F(gY)=F(Y)$ for all $g\in\Gamma$ and all $Y$, there are rows $\ell_\beta\in V$ satisfying

$$
\ell_\beta K_n(g)=\ell_\beta\quad(\beta\in J,\ g\in\Gamma),
\qquad
F(Y)=\sum_{\beta\in J}\bigl(\ell_\beta K_n(Y)\bigr)_\beta
\quad\text{for every }Y.
$$

**Proof.** Choose a monomial presentation $F=\sum_\beta p_\beta(v_\beta)$. Invariance gives $R_A(F)=F$. Apply $R_A$ to the sum and use compatibility for each summand to get

$$
F=\sum_{\beta\in J}R_Ap_\beta(v_\beta)
 =\sum_{\beta\in J}p_\beta(R_Vv_\beta).
$$

Set $\ell_\beta=R_Vv_\beta$. Every row is fixed by construction, and evaluation gives the second identity. Conversely, each fixed row gives an invariant homogeneous polynomial by equivariance and the definition of $p_\beta$. Thus $\Phi$ carries the families of fixed rows onto the invariant part of $A_n$. $\square$

## Notes

### What the hypotheses buy

Even between completely reducible representations, a linear surjection that lacks equivariance can fail to lift fixed vectors. For the group of order two let the nonidentity element act by $(x,y)\mapsto(x,-y)$ on $\mathbb C^2$ and trivially on $\mathbb C$. The surjection $(x,y)\mapsto y$ sends the fixed line to zero. Equivariance fails at $(0,1)$.

For the unipotent group $U=\{\begin{pmatrix}1&t\\0&1\end{pmatrix}:t\in\mathbb C\}$, let the action on columns be $(x,y)^{\mathsf T}\mapsto(x+ty,y)^{\mathsf T}$. The quotient map $(x,y)\mapsto y$ is an equivariant surjection onto a trivial representation. The source fixed space is the line $y=0$, so the fixed target vector $1$ has no fixed lift. A complement would contain a vector with $y=1$. Translating that vector and subtracting it produces $(t,0)^{\mathsf T}$, a nonzero vector in the fixed line for $t\ne0$. This rules out a stable complement. The differences span the fixed line itself, so a projection cannot both kill them and fix the line. This is a counterexample to fixed-vector lifting for general equivariant quotients after dropping complete reducibility.

### How the archive gets the two projections [Lean, read]

In A2, `IsPre Γ` records the identity, multiplication, adjugates, determinant one and stability under entrywise complex field automorphisms. Its `SS Γ` asks for stable complements in the original column space $\mathbb C^I$. The production theorem invokes two supplies from these hypotheses. The first gives stable complements for columns acted on by $(K_n(g))^{\mathsf T}$. Multiplication by the transpose on columns has the same coordinates as right multiplication by $K_n(g)$ on rows. The second gives stable complements for left substitutions on the full polynomial ring. The calls to the general Reynolds theorem are at `InvariantFormEqSumInvariantTensors.lean:17–32`. Together with the hand proof these supplies give the theorem under the archive's original hypotheses.

Lines 37–49 place the span of row differences in the kernel of $R_A\circ p_\beta$. Lines 50–57 use that inclusion and fixedness to identify $R_Ap_\beta$ with $p_\beta R_V$. Lines 58–69 apply this to the original lift and evaluate. The wrapper `GlobalTheory.T.invariant_form_eq_sum_invariant_tensors'` forwards the same hypotheses and returns the fixedness of every row together with the evaluation identity for all matrices. [Pinned declaration map](../sources/SOURCES.md#ch09-homogeneous-fixed-tensors-sources)

### What `good_homog` consumes [Lean, read]

At `ExistsRationalInvariantTensor.lean:78–84`, `good_homog` takes an invariant $F$ of the specified degree $n$ and unpacks that wrapper. It turns the pointwise evaluation equation into an equality of functions and applies `good_coord` to each $\ell_\beta$ with its fixedness witness, keeping the same $n$ and $\beta$. The sum rule `good_sum` then returns `Good Γ (evC F)`.

The predicate `Good` means membership in the complex subalgebra generated by the coordinates of a finite family of degree-tagged rational rows, fixed after embedding into $\mathbb C$. The rows $\ell_\beta$ supplied here are complex. At the next step, `good_coord` uses the `aut_mem` field of `IsPre` to invoke the [rational-span theorem](09-rational-descent-of-invariant-spaces.md#application-to-common-fixed-kronecker-rows). Each rational fixed row gives a singleton witness. Closure under sums and complex scalar multiples handles the span. At lines 89–95, `exists_finite_family` calls `good_homog` with the degree witness for each [Hilbert generator](13-hilbert-finiteness-of-invariants.md#how-classfin-uses-the-generators) and takes the finite union of their row families.

### Classical context and reading scope

Kraft and Procesi give the canonical Reynolds projection for completely reducible coordinate-ring actions in §1.6. Their special-linear first fundamental theorem in §8.4 gives the invariant-ring context for the determinant calculation. Here the degree-two rows and their evaluations are obtained directly. The hand proof and examples are [Expository]. Independent review of this chapter is [Open]. [Sources and verification scope](../sources/SOURCES.md#ch09-homogeneous-fixed-tensors-sources)
