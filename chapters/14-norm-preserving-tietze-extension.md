# Norm-preserving Tietze extension and spectral restriction

A function used in the continuous functional calculus of a self-adjoint
operator is specified on its spectrum, which can have gaps. The Tietze
extension theorem supplies a continuous function on the real line with
the same uniform bound and the prescribed spectral values. Its input is
the Urysohn separation principle used in Chapter 14 for
[finite-measure cutoffs](14-masullos-trace-formula-route.md#14424-urysohn-cutoffs-with-finite-measure).
The [compactly supported density argument](14-masullos-trace-formula-route.md#14425-compactly-supported-continuous-functions-are-dense-in-l2)
controls approximation in an integral norm. Here we need exact agreement
on a closed set and control in the uniform norm.

**Example.** Take the spectrum $K=\{4,16\}$ of the
[two-eigenvalue matrix in Chapter 14](14-masullos-trace-formula-route.md#continuous-functional-calculus-and-the-positive-square-root)
and prescribe $f(4)=1$, $f(16)=-1$. Put
$$
s(t)=\min\bigl(1,\max(0,(t-4)/12)\bigr),\qquad
F_1(t)=1-2s(t),\qquad F_2(t)=1-2s(t)^2.
$$
Both functions are continuous, have values in $[-1,1]$, and match $f$
at both endpoints. Their norms are exactly one, attained at the
endpoints. At $t=10$, their values are $0$ and $1/2$. Thus even with
norm equality and the same range bound, extensions can differ across
a spectral gap. [Expository]

**Definitions.** A space is normal if every pair of disjoint closed
sets has disjoint open neighborhoods. We use the following previously
proved consequence. For disjoint closed $D_-,D_+\subseteq X$ there
is a continuous $u:X\to[0,1]$ with $u=0$ on $D_-$ and $u=1$ on
$D_+$. The statement includes empty sets.

For any space $Y$, write $C_b(Y,\mathbb R)$ for the real-valued
bounded continuous functions on $Y$. Define
$\|h\|_Y=\sup(\{0\}\cup\{|h(y)|:y\in Y\})$, so the empty function
has norm zero. A subset $A\subseteq X$ has its subspace topology.
Restriction $R:C_b(X,\mathbb R)\to C_b(A,\mathbb R)$,
$RG=G|_A$, preserves addition and satisfies
$$
\|RG-RH\|_A\le\|G-H\|_X .
$$
The bound follows by taking the supremum over the smaller domain.
In particular, restriction preserves uniform convergence.

**Lemma (one correction).** Suppose $X$ is normal and $A$ is closed
in $X$. For each $r\in C_b(A,\mathbb R)$, with $M=\|r\|_A$, there
exists $h\in C_b(X,\mathbb R)$ such that
$$
\|h\|_X\le M/3,\qquad \|r-Rh\|_A\le 2M/3.
$$

**Proof.** If $M=0$, take $h=0$. If $M>0$, set
$$
D_-=\{x\in A:r(x)\le -M/3\},\qquad
D_+=\{x\in A:r(x)\ge M/3\}.
$$
Continuity makes these sets closed in $A$. Closedness of $A$ makes them
closed in $X$, and the thresholds are strictly separated. Apply the
Urysohn principle above and set $h=(2u-1)M/3$. It takes values in
$[-M/3,M/3]$, with the left value on $D_-$ and the right value on $D_+$.
At $x\in D_-$, $|r(x)-h(x)|=-M/3-r(x)\le 2M/3$. At $x\in D_+$,
$|r(x)-h(x)|=r(x)-M/3\le 2M/3$. At every remaining point,
$|r(x)-h(x)|\le |r(x)|+|h(x)|\le 2M/3$. Taking suprema proves both
bounds. [Expository]

**Theorem (norm-preserving Tietze extension).** If $X$ is normal and
$A$ is closed in $X$, then every $f\in C_b(A,\mathbb R)$ has an
extension $G\in C_b(X,\mathbb R)$ with $\|G\|_X=\|f\|_A$.

**Proof.** For $A=\varnothing$ or $f=0$, choose $G=0$. Otherwise put
$M=\|f\|_A$, $q=2/3$ and $G_0=0$. At each step form the residual
$r_n=f-RG_n$ on $A$, choose a correction $h_n$ for $r_n$ by the lemma,
and define $G_{n+1}=G_n+h_n$. Each finite partial sum is bounded and
continuous. The residual identity $r_{n+1}=r_n-Rh_n$ gives, by
induction from $r_0=f$,
$$
\|r_n\|_A\le Mq^n,\qquad
\|G_{n+1}-G_n\|_X=\|h_n\|_X\le (M/3)q^n .
$$
For $m>n$, telescoping gives
$$
\|G_m-G_n\|_X\le \frac M3\sum_{j=n}^{m-1}q^j
=Mq^n(1-q^{m-n})\le Mq^n .
$$
At each $x\in X$ the real sequence $G_n(x)$ is Cauchy, so it has a
limit $G(x)$. Passing to that pointwise limit in the last inequality
gives $|G(x)-G_n(x)|\le Mq^n$ for every $x$ with the same bound.
Hence convergence is uniform. With $n=0$ the bound gives
$|G(x)|\le M$. For continuity at $x$, choose $n$ with
$Mq^n<\varepsilon/3$ and a neighborhood where
$|G_n(y)-G_n(x)|<\varepsilon/3$. Adding the two uniform errors and the
middle difference gives $|G(y)-G(x)|<\varepsilon$.

Restriction of the same partial sums and the residual bound give
$$
\|RG-f\|_A\le\|G-G_n\|_X+\|r_n\|_A\le 2Mq^n\longrightarrow 0 .
$$
Thus $RG=f$ pointwise, and $M=\|RG\|_A\le\|G\|_X\le M$. The
argument uses suprema even when the maximum is unattained.
[Expository]

**Corollary (closed interval).** Under the same hypotheses, a
continuous $f:A\to[a,b]$ with $a\le b$ has a continuous extension
$F:X\to[a,b]$.

**Proof.** For $a=b$, take the constant $a$. For $A=\varnothing$,
the constant $(a+b)/2$ works. In the remaining cases, put
$c=(a+b)/2$ and $d=(b-a)/2$. The centered function $f-c$ has norm at
most $d$. Extend it by the theorem to $G$ of that same norm. Then
$F=c+G$ restricts to $f$ and satisfies $c-d\le F\le c+d$ everywhere.
The preserved norm in this argument is that of the centered function.
[Expository]

**Remarks on the hypotheses.** On the nonclosed subspace
$A=\mathbb R\setminus\{0\}$, take $f=-1$ on the negative half-line
and $f=1$ on the positive half-line. This is continuous and bounded
on $A$, but the sequences $-1/n$ and $1/n$ force incompatible values
at $0$ in any continuous extension. The theorem asserts existence
for each real function. The choice of corrections is made separately
for each input.

For a bounded complex-valued function $f=u+iv$, independent
extensions $U,V$ of the coordinates give a bounded complex
extension, with
$\|U+iV\|_X\le (\|u\|_A^2+\|v\|_A^2)^{1/2}$.
This bound can exceed $\|f\|_A$. On $\{4,16\}$ prescribe $1$ and
$i$ respectively. The piecewise affine functions interpolating the
values $(1,1,0)$ and $(0,1,1)$ at $(4,10,16)$, and continued
constantly at the two outer ends, each preserve their coordinate
norm. Together they take the value $1+i$ at $10$, of modulus
$\sqrt{2}$, although $\|f\|_A=1$. [Expository]

**Application (ambient functions in the existing calculus).** Let
$T$ be a bounded self-adjoint operator with compact real spectrum
$K=\sigma(T)$, and use the already constructed
[calculus $\Phi_T$ on $C(K,\mathbb R)$](14-masullos-trace-formula-route.md#positive-square-root-production).
Compactness bounds every $f\in C(K,\mathbb R)$ and makes $K$ closed
in $\mathbb R$. Since $\mathbb R$ is normal, the theorem gives a
bounded ambient extension $F$ with $\|F\|_{\mathbb R}=\|f\|_K$.
More generally, for any continuous ambient function $H$, use
$\Phi_T(H|_K)$ as its operator value. If $F_1|_K=F_2|_K=f$, then
$$
\Phi_T(F_1|_K)=\Phi_T(f)=\Phi_T(F_2|_K).
$$
This holds even if one ambient function is unbounded away from $K$.
It includes the empty spectrum of the zero Hilbert space, where the
operator value is zero. For the matrix in the example both functions
give $P-Q$, with $P$ and $Q$ the chapter's spectral projections at
$4$ and $16$. For the positive root the intrinsic scalar input is
$s\mapsto\sqrt{s}$ on the nonnegative spectrum. Every continuous
ambient representative of that input gives the same already
constructed root. [Expository]

**The ambient interface in Mathlib.** Under the operator predicate and
continuity on the spectrum, `cfc_apply` evaluates the restricted function
with `cfcHom`. The proof of `cfc_congr` equates those restrictions.
The input to `cfc` only needs continuity on the spectrum, so even the
set-theoretic extension in `cfcHom_eq_cfc_extend` works. Tietze supplies
a representative that is continuous and bounded on the entire real
line. [Lean, read, local R3] [Declaration register](../sources/SOURCES.md#chapter-14-norm-preserving-tietze-extension)

**Source and scope.** In the pinned Mathlib proof, precomposition
with a closed embedding bundles restriction. The one-step theorem
uses the same closed threshold sets and the affine bounded Urysohn
lemma. The bundled extension theorem iterates the correction from
zero, uses completeness of bounded continuous functions for the
ambient limit, and transports convergence through precomposition.
It gets the reverse norm inequality by contractivity. The
closed-subset form specializes the embedding to subtype inclusion.
The interval version applies the same theorem to the centered
function. [Lean, read, local R3] [Declaration register](../sources/SOURCES.md#chapter-14-norm-preserving-tietze-extension)

The spectral application is classical textbook background. The
calculus already acts on functions of the spectrum, and Tietze
supplies ambient representatives. The existing A2 trace-class
consumer uses the established positive root and modulus. A direct
A2 Tietze call, compiled Main reachability, and kernel replay for
this source reading remain [Open].
