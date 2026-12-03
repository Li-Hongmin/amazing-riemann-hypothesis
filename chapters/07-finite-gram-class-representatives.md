<a id="finite-gram-class-representative-family"></a>

# 7.4.3.40 Finite Gram-class representatives and separating characters

**Motivation.** The finite character projector needs a single list containing the original matrix $x$. Each character parameter must move that list by integral translations onto a complete set of classes in a self-dual matrix lattice. The resulting phases must detect the Gram comparison at $x$. A scalar clearing two Smith coordinates must reach the larger depth. The sum of the depths has a different role: it is the threshold at which a test contributes only an integral trace. [Finite character projector](07-finite-character-projector.md#gram-class-finite-character-projector)

**Example.** In a hyperbolic plane over $\mathbb Q_3(i)$ with $i^2=-1$, take $a=\operatorname{diag}(3,3^{-1})$ and $x=(1/3,0)$. The nine labels $(r/3,0)$ give phases with exponents $t\,r\bar r$ modulo $3$ when the upper-right correction is $3it$. The equality to the row of $x$ is a norm congruence. The two calculations below verify this model and give a second one with unequal depths.

## Local data and statement

Let $L$ have valuation in $\{0\}\cup\langle v(\varpi)\rangle$, where $v(\varpi)$ corresponds to $-1$ in the multiplicative copy of $\mathbb Z$. Write $\mathcal O=\{u:v(u)\le1\}$, $\mathfrak m=\varpi\mathcal O$, and $F=L^\sigma$. The unramified datum requires $\sigma$ to be a field endomorphism with $\sigma^2=1$, $v\circ\sigma=v$, $\sigma\varpi=\varpi$, an integral $d$ with $v(\sigma d-d)=1$, and residue field of size $q^2$ with $q\ge2$. Assume $q$ odd, so $2\in\mathcal O^\times$. Take integral hermitian units $J_S\in\mathrm{GL}_n(\mathcal O)$ and $J_T\in\mathrm{GL}_{n'}(\mathcal O)$, a unit $\delta$ with $\sigma\delta=-\delta$, and an additive character $\psi:L\to\mathbb C^\times$ satisfying
$$
\psi|_{\mathcal O\cap F}=1,\qquad
\exists f_0\in\mathcal O\cap F:\ \psi(\varpi^{-1}f_0)\ne1.
$$
Use $z^\dagger=(\sigma z)^t$, $\Lambda=\operatorname{Mat}_{n'\times n}(\mathcal O)$, and $\langle p,p'\rangle_T=p^\dagger J_Tp'$. For a matrix $x\in\operatorname{Mat}_{n'\times n}(L)$ put
$$
A_x=J_S^{-1}x^\dagger J_T,\qquad N_x=\{u\in\mathcal O^n:xu\in\mathcal O^{n'}\}.
$$
Then $\operatorname{HomA}(x,y)$ means $N_x\subseteq N_y$ and $yA_x\mathcal O^{n'}\subseteq\mathcal O^{n'}$. The assertion $\operatorname{GramEq}(x,y)$ means
$$
c\big(\langle ym,ym'\rangle_T-\langle xm,xm'\rangle_T\big)\in\mathcal O
$$
for every $m,m'\in\mathcal O^n$ and $c\in\mathcal O$ with $x(cm),x(cm')\in\mathcal O^{n'}$. A matrix $a$ is self-dual if $a^\dagger J_Sa$ and its inverse $a^{-1}J_S^{-1}(a^{-1})^\dagger$ are both integral.

**Theorem [Lean, read].** Assume $xJ_S^{-1}x^\dagger$ is integral. Take one given $a\in\mathrm{GL}_n(L)$ with the four fields
$$
\begin{aligned}
& a\text{ is self-dual},\\
& \operatorname{HomA}(x,y)\ \Longleftrightarrow\ ya\in\Lambda &&\text{for all }y,\\
& \mathcal O^n\cap a\mathcal O^n=N_x,\\
& a\mathcal O^n+\mathcal O^n=\mathcal O^n+A_x\mathcal O^{n'} .
\end{aligned}
\tag{1}
$$
There exist a finite set $Y$ of matrices, a finite additive abelian group $B$, and maps $b_0:B\to\mathrm{GL}_n(L)$ and $\ell:B\times\operatorname{Mat}_{n'\times n}(L)\to\operatorname{Mat}_{n'\times n}(L)$ with the following properties.

1. $x\in Y$, every $y\in Y$ satisfies $\operatorname{HomA}(x,y)$, and $y-y'\in\Lambda$ for $y,y'\in Y$ implies $y=y'$.
2. Each $b_0(b)$ is self-dual. For every $b$, the matrices $y+\ell(b,y)$, $y\in Y$, lie in $K_{b_0(b)}=\Lambda b_0(b)^{-1}$, have $\ell(b,y)\in\Lambda$, and represent every element of $K_{b_0(b)}$ modulo $\Lambda$ exactly once.
3. Put $H(y,u)=\delta\operatorname{tr}(J_S^{-1}u^\dagger J_Ty)$ and $\beta(y,u)=(H(y,u)+\sigma H(y,u))/2$. For $y\in Y$ the function $\chi_y(b)=\psi(-\beta(y,\ell(b,y)))$ is a character of $B$, and
$$
\operatorname{GramEq}(x,y)\quad\Longleftrightarrow\quad
\forall b\in B,\ \chi_y(b)=\chi_x(b).
\tag{2}
$$

The fourth field in (1) is part of the original interface. The production uses the first three directly. The field assumptions are the archived valued-field assumptions. Completeness, characteristic zero, and a choice of vacuum enter elsewhere in the local argument. [Fixed statements and consumer](../sources/SOURCES.md#ch07-gram-class-representative-family-sources)

## Proof

### A finite list containing the original matrix

The first clause of $\operatorname{HomA}(x,x)$ is immediate. The second follows from integrality of $xA_x=(xJ_S^{-1}x^\dagger)J_T$, so $xa$ is integral by (1). Write $K_a=\Lambda a^{-1}$. Choose $h\ge0$ such that $\varpi^h a^{-1}$ is integral. Finite representatives of $\mathcal O/\varpi^h\mathcal O$ come from lifting residue digits successively: subtract the first digit and divide by $\varpi$ to obtain the next. At $h=0$ take zero. Replace the entries of each $u\in\Lambda$ by these representatives to obtain $u'$ with $(u-u')a^{-1}$ integral. The finite set of $u'a^{-1}$ meets every coset in $K_a/(K_a\cap\Lambda)$. Adjoin the actual $x$ and select one element per class, choosing $x$ in its own class. This gives $Y$, its distinctness and its complete coverage. Equation (1) gives $\operatorname{HomA}(x,y)$ for all its labels.

### Smith generators

Put $A=a\mathcal O^n$. Choose integral changes of basis $P,Q\in\mathrm{GL}_n(\mathcal O)$ with $Pa^{-1}Q$ diagonal. The DVR reduction chooses an entry of smallest order, moves it to the first position, and clears its row and column by integral operations since it divides the other entries. Repeat on the residual block. A common denominator can be cleared before this reduction and restored afterwards. The corresponding named archive input is the diagonalization $\mathrm{exists\_diag}$ used by the Smith-generator body.

Keep the diagonal positions of negative order $-e_i$, and let $M$ consist of the corresponding $r$ columns of $Q$, with $e_i\ge1$. For $D=\operatorname{diag}(\varpi^{e_i})$ we have
$$
M,\ a^{-1}MD\text{ integral},\qquad
\forall m\in\mathcal O^n\ \exists\alpha\in\mathcal O^r:\ m-M\alpha\in A.
\tag{3}
$$
Indeed, subtract the contribution of the selected positions of $Q^{-1}m$. The remaining diagonal entries are integral. For $\alpha\in\mathcal O^r$, testing $a^{-1}M\alpha$ after multiplication by $P$ shows
$$
M\alpha\in A\quad\Longleftrightarrow\quad
\alpha_i\in\varpi^{e_i}\mathcal O\ \text{for every }i .
\tag{4}
$$
The reverse implication also follows from $a^{-1}MD$ integral. In particular these columns identify $\mathcal O^n/(\mathcal O^n\cap A)$ with the direct sum of $\mathcal O/\varpi^{e_i}\mathcal O$. Empty Smith data give the zero quotient.

### The finite group and its corrections

Define additive subgroups of $\operatorname{Mat}_r(L)$ by
$$
\begin{aligned}
G=\mathrm{gam}&=\{\Gamma:\Gamma^\dagger=-\Gamma,\quad
          \Gamma_{ij}\in\varpi^{\max(e_i,e_j)}\mathcal O\},\\
G_0=\mathrm{gam0}&=\{\Gamma:\Gamma^\dagger=-\Gamma,\quad
          \Gamma_{ij}\in\varpi^{e_i+e_j}\mathcal O\}.
\end{aligned}
$$
The ideals and skew-hermitian condition are additive, and $G_0\subseteq G$. Reduce all entries modulo $\varpi^h$ for a common $h\ge e_i+e_j$. Matrices with equal reductions differ by a member of $G_0$, so the finite image of reduction surjects onto $B=G/G_0$. This includes the empty-matrix case. Choose any section $b\mapsto\Gamma_b$ of the quotient. Define
$$
E_b=M\Gamma_b M^\dagger J_S,\qquad k_b=1+E_b,\qquad
b_0(b)=k_ba,\qquad \ell(b,y)=y(k_b^{-1}-1).
\tag{5}
$$
Fix $b$, omit its subscript, and put $U=a^{-1}MD$. Since $D^{-1}\Gamma$ and $\Gamma D^{-1}$ are integral, so are
$$
a^{-1}E=U(D^{-1}\Gamma)M^\dagger J_S,\qquad
Ea=M(\Gamma D^{-1})U^\dagger(a^\dagger J_Sa).
$$
Here $D^\dagger=D$ since $\sigma\varpi=\varpi$. All entries of $\Gamma$ lie in $\mathfrak m$ because the selected depths are positive, so $E$ has entries in $\mathfrak m$. Also $E^\dagger J_S=-J_SE$. The determinant of $k$ reduces to $1$, so $k^{-1}$ is integral by the adjugate formula. Now
$$
(ka)^\dagger J_S(ka)=a^\dagger J_Sa+(Ea)^\dagger J_S(Ea).
$$
The right side is integral. The left side has determinant $\sigma(\det k)\det k\det(a^\dagger J_Sa)$, a unit because $k$ and the original Gram have integral inverses. Its inverse is integral, proving self-duality.

For $z\in K_a$, $zE=(za)(a^{-1}E)$ is integral. The identity $k^{-1}-1=-Ek^{-1}$ thus gives $\ell(b,z)\in\Lambda$. In particular $y+\ell(b,y)=yk_b^{-1}=(ya)b_0(b)^{-1}$. If two shifted labels agree modulo $\Lambda$, their original labels agree there as well. For any $u\in\Lambda$, take the old representative $y$ of $ua^{-1}$ and put $z=ua^{-1}-y\in K_a\cap\Lambda$. Then
$$
ub_0(b)^{-1}-(y+\ell(b,y))=zk_b^{-1}=z+\ell(b,z)\in\Lambda .
$$
Every new lattice therefore has the same image modulo $\Lambda$, with the same labels.

### The phase descends to the quotient

Put $\Phi_y=(yM)^\dagger J_T(yM)$ and $w(\Gamma,y)=\delta\operatorname{tr}(\Gamma\Phi_y)$. The first matrix is hermitian. Conjugate transpose and cyclicity show $\sigma(\operatorname{tr}(\Gamma\Phi_y))=-\operatorname{tr}(\Gamma\Phi_y)$, so $w(\Gamma,y)\in F$.

For the phase put $Z=J_S^{-1}y^\dagger J_Ty$ and $R=J_S^{-1}(k^{-1})^\dagger J_S$. Skewness gives $R=(1-E)^{-1}$ and $R-1-E=ERE$. Substitution and cyclicity give
$$
\begin{aligned}
H(y,\ell(b,y))&=\delta\operatorname{tr}((R-1)Z),\\
\delta\operatorname{tr}(EZ)&=w(\Gamma_b,y),\\
H(y,\ell(b,y))-w(\Gamma_b,y)&=\delta\operatorname{tr}(R EZE).
\end{aligned}
$$
The second identity substitutes $E=M\Gamma_b M^\dagger J_S$. For the last trace, $R$ is integral and
$$
EZE=(Ea)(a^{-1}J_S^{-1}(a^{-1})^\dagger)(ya)^\dagger J_T(ya)(a^{-1}E)
$$
is a product of integral matrices for $y\in K_a$. The difference therefore belongs to $\mathcal O$. Its symmetrization by $(1+\sigma)/2$ lies in $\mathcal O\cap F$, giving
$$
\chi_y(b)=\psi(-w(\Gamma_b,y)).
\tag{6}
$$
This is the negative shift phase used by the projector.

For $\Gamma_0\in G_0$, each summand of $\operatorname{tr}(\Gamma_0\Phi_y)$ is integral: column $i$ of $yM$ becomes integral after multiplication by $\varpi^{e_i}$ since $(yM)D=(ya)U$. Thus $\varpi^{e_i+e_j}(\Phi_y)_{ji}$ is integral and pays for $(\Gamma_0)_{ij}(\Phi_y)_{ji}$. The trace times $\delta$ is fixed, so its character value with either sign is $1$. Changing $\Gamma_b$ by any member of $G_0$ may change $b_0$ and $\ell$, while (6) gives the same character value. Applying this to $\Gamma_{b+b'}-\Gamma_b-\Gamma_{b'}\in G_0$ proves the phase multiplication law. The character at zero is $1$ and all values are nonzero because $\psi(s)\psi(-s)=1$.

### The two directions of the Gram test

Write $\Delta=\Phi_y-\Phi_x$. If $\operatorname{GramEq}(x,y)$ holds, use the $i$th and $j$th columns of $M$ and $c=\varpi^{\max(e_i,e_j)}$. Both scaled columns are integral in $A$ by (3), so (1) gives their integrality under $x$. Thus
$$
\varpi^{\max(e_i,e_j)}\Delta_{ij}\in\mathcal O .
\tag{7}
$$
Each product $\Gamma_{ji}\Delta_{ij}$ is integral by the bound defining $G$. Fixedness and the character's integrality condition give equality in (2).

Conversely assume equality of the characters on $B$. By (6) and cancellation, $\psi(w(\Gamma_b,y)-w(\Gamma_b,x))=1$. For any $\Gamma\in G$ use $b=[\Gamma]$ and write $\Gamma_b=\Gamma+\Gamma_0$. The trace for $\Gamma_0$ is integral and fixed separately for $y$ and $x$. Removing its value gives
$$
\psi(\delta\operatorname{tr}(\Gamma\Delta))=1\qquad(\Gamma\in G).
\tag{8}
$$

**Scalar conductor test.** If $s\in L$ satisfies $\psi(ts+\sigma(ts))=1$ for every $t\in\mathcal O$, then $s\in\mathcal O$. Otherwise $(\varpi s)^{-1}$ is integral by discreteness. Set $\eta=d/(d-\sigma d)\in\mathcal O$, so $\eta+\sigma\eta=1$. Taking $t=\eta f_0/(\varpi s)$ yields $ts+\sigma(ts)=\varpi^{-1}f_0$, contradicting the conductor condition.

For a pair $i,j$, put $h=\max(e_i,e_j)$ and $s=\delta\varpi^h\Delta_{ij}$. For each $t\in\mathcal O$ take $u=t\varpi^h$ and the skew matrix $u\,\mathbf E_{ji}-\sigma(u)\,\mathbf E_{ij}$, where $\mathbf E_{ij}$ is a matrix unit. It belongs to $G$, including when $i=j$ and the two entries coincide. Its paired trace is
$$
\delta(u\Delta_{ij}-\sigma(u)\Delta_{ji})=ts+\sigma(ts).
$$
By (8) and the scalar test, $s$ is integral. As $\delta$ is a unit, this gives (7) at every entry with its own maximum depth.

To recover the full vector test, let $m,m',c$ meet the hypotheses of $\operatorname{GramEq}$ and write $m=M\alpha+\nu$, $m'=M\alpha'+\nu'$ as in (3). By (1), $cm,cm'\in A$, hence $M(c\alpha),M(c\alpha')\in A$. Equation (4) gives $c\alpha_i,c\alpha'_i\in\varpi^{e_i}\mathcal O$. By $v\circ\sigma=v$, the same bounds hold for $\sigma(c)\alpha_i$, so $M(\sigma(c)\alpha)\in A$ by (4). For either $z=x$ or $z=y$, $zA$ is integral. Thus the terms incurred by replacing $m,m'$ with $M\alpha,M\alpha'$ are integral:
$$
\langle zM(\sigma(c)\alpha),z\nu'\rangle_T,\qquad
\langle z\nu,zM(c\alpha')\rangle_T,\qquad c\langle z\nu,z\nu'\rangle_T .
$$
The remaining difference is a sum of $\sigma(\alpha_i)\Delta_{ij}\,c\alpha'_j$. If $e_j\ge e_i$, the factor $c\alpha'_j$ supplies $\varpi^{e_j}$. If $e_i>e_j$, the equality $c\,\sigma(\alpha_i)=\sigma(\sigma(c)\alpha_i)$ supplies $\varpi^{e_i}$ from the first factor. In each case (7) makes the term integral. This proves $\operatorname{GramEq}$ for every admissible $m,m',c$, including non-fixed $c$ and $c=0$.

**Remark on the consumer.** Line 71 of the vacuum-sum body opens the local hypotheses. Line 72 takes the first existence supply, and lines 73–74 pass the same $a$, all four fields, and the original $x$ into this second supply. Each shifted set gives a fixed vacuum sum by the published fixedness result, and (2) supplies its character filter. Weighted integral Witt lifting and the integral unitary comparison handle the equal-height terms. The original label and class-space independence give noncancellation there. [Projection and noncancellation](07-finite-character-projector.md#gram-class-finite-character-projector) · [Weighted Witt lifting](07-chains-of-theta-lifts.md#weighted-integral-witt) · [Integral unitary orbits](07-chains-of-theta-lifts.md#equal-height-gram-class-integral-unitary)

## Two local calculations [Expository]

### Common field and the four input fields

Take $L=\mathbb Q_3(i)$, $i^2=-1$, $\mathcal O=\mathbb Z_3[i]$, $\varpi=3$, $\sigma i=-i$, $q=3$ and $\delta=i$. For $u,v\in\mathbb Q_3$, the order of $u+iv$ is $\min(\operatorname{ord}_3 u,\operatorname{ord}_3 v)$: after factoring out the smaller power of $3$, $u^2+v^2$ is a unit because $X^2+1$ is irreducible modulo $3$. The norm gives multiplicativity, and the residue field is $\mathbb F_3[i]$ of size $9$. The witness $d=i$ has $\sigma d-d=-2i$ a unit. Let $\psi(u+iv)=\exp(2\pi i\{u\}_3)$, where $\{u\}_3$ is the class of $u$ in $\mathbb Q_3/\mathbb Z_3\simeq\mathbb Z[1/3]/\mathbb Z$. Then $\psi$ is additive and $\psi(1/3)=\zeta_3\ne1$ for $\zeta_j=\exp(2\pi i/j)$. Write
$$
R_h=\{p+iq:0\le p,q<3^h,\ p,q\in\mathbb Z\}.
$$

In each calculation use $n=2r$, $n'=r$, $J_T=I_r$, and the hyperbolic $J_S=\begin{pmatrix}0&I_r\\I_r&0\end{pmatrix}$. The examples take the explicit input matrices
$$
D=\operatorname{diag}(3^{e_1},\ldots,3^{e_r}),\qquad
a=\operatorname{diag}(D,D^{-1}),\qquad x=(D^{-1},0).
$$
Then $a^\dagger J_Sa=J_S=J_S^{-1}$, $xJ_S^{-1}x^\dagger=0$, and $A_x=\binom{0}{D^{-1}}$. The kernel $N_x=D\mathcal O^r\oplus\mathcal O^r$ is the required intersection. The sum in (1) is $\mathcal O^r\oplus D^{-1}\mathcal O^r$ on both sides. For an arbitrary matrix $y=(P,Q)$ the first clause of $\operatorname{HomA}$ says $PD$ and $Q$ are integral, and the second says $QD^{-1}$ is integral, which already implies $Q$ integral. This is exactly $ya\in\Lambda$. Thus the same given $a$ satisfies all four fields in both examples. The Smith matrix $M=\binom{I_r}{0}$ gives $a^{-1}MD=M$, and the exact orders and generation follow from the displayed $N_x$.

In these coordinates every chosen $\Gamma_b$ gives
$$
E_b=\begin{pmatrix}0&\Gamma_b\\0&0\end{pmatrix},\qquad
b_0(b)=\begin{pmatrix}D&\Gamma_b D^{-1}\\0&D^{-1}\end{pmatrix},\qquad
\ell(b,(P,0))=(0,-P\Gamma_b).
\tag{9}
$$
Since $E_b^2=0$ and $\Gamma_b^\dagger=-\Gamma_b$, $b_0(b)^\dagger J_Sb_0(b)=J_S$ exactly. The full shifted lattice consists of $(UD^{-1},VD-UD^{-1}\Gamma_b)$ for arbitrary integral $r\times r$ matrices $U,V$. Its second block is integral because $D^{-1}\Gamma_b$ is integral. Reducing column $j$ of $U$ modulo $3^{e_j}$ gives the same set of labels for every $b$, with the first blocks distinct modulo integrals. This verifies coverage for arbitrary $U,V$. The quadratic phase error vanishes since $R=1+E_b$ and the trace of $E_bZE_b$ is zero by cyclicity and $E_b^2=0$.

### Calculation 1. One positive depth

Take $r=1$ and $e_1=1$. Here $Y=\{y_r=(r/3,0):r\in R_1\}$ with the label $r=1$ marked $x$. The groups are $3i\mathbb Z_3$ and $9i\mathbb Z_3$, so $B=C_3$ with section $\Gamma_t=3it$ for $t=0,1,2$. The correction $E_t$ has sole possible nonzero entry $3it$ in position $(1,2)$, $b_0(t)=\begin{pmatrix}3&it\\0&1/3\end{pmatrix}$, and $\ell(t,y_r)=(0,-itr)$. Directly,
$$
\Phi_{y_r}=r\bar r/9,\qquad
w(\Gamma_t,y_r)=-t\,r\bar r/3,\qquad
\chi_{y_r}(t)=\zeta_3^{\,t\,r\bar r}.
$$

| All labels $r$ of the row | $r\bar r\bmod 3$ | $t=0$ | $t=1$ | $t=2$ |
|---|---:|---|---|---|
| $0$ | $0$ | $1$ | $1$ | $1$ |
| $1$ (original $x$), $2$, $i$, $2i$ | $1$ | $1$ | $\zeta_3$ | $\zeta_3^2$ |
| $1+i$, $1+2i$, $2+i$, $2+2i$ | $2$ | $1$ | $\zeta_3^2$ | $\zeta_3$ |

The scaled difference is $3(\Phi_{y_r}-\Phi_x)=(r\bar r-1)/3$. Its integrality selects exactly the middle row, containing $x$.

### Calculation 2. Two unequal positive depths

Take $r=2$, $e=(1,2)$, and $D=\operatorname{diag}(3,9)$. The complete list of $9^6=531441$ labels is
$$
y_{A,B}=\big((A/3,\ B/9),0_{2\times2}\big),\qquad
A\in R_1^2,\quad B\in R_2^2,
$$
with original $x$ given by $A=(1,0)^t$, $B=(0,1)^t$. In this calculation the capital column $B$ in $y_{A,B}$ denotes a vector; the group is written $G/G_0$. The test ideals have the following exponents of $3$.
$$
\begin{array}{c|cc}
 &\text{diagonal exponents}&\text{off-diagonal exponent}\\ \hline
G &1,\ 2&2\\
G_0&2,\ 4&3 .
\end{array}
$$
The diagonal entries are purely imaginary and the lower-left entry is determined by the upper-right entry. Thus the group is $C_3\times C_9\times C_3\times C_3$ of size $243$, with all columns indexed by $(t,u,v,w)\in\{0,1,2\}\times\{0,\ldots,8\}\times\{0,1,2\}^2$ and section
$$
z=v+iw,\qquad
\Gamma=\begin{pmatrix}3it&9z\\-9\bar z&9iu\end{pmatrix}.
$$
The full correction matrices $E_b,b_0(b)$ are given by (9) with this $\Gamma$. In particular
$$
\Gamma D^{-1}=\begin{pmatrix}it&z\\-3\bar z&iu\end{pmatrix},\qquad
\ell(b,y_{A,B})=\big(0,\ -itA+\bar z B,\ -3z A-iuB\big),
$$
where the initial zero is a two-column block. Both remaining columns are integral.

The full character table can be printed in factored form. For each label compute the integers $N=A^\dagger A$, $N'=B^\dagger B$, and $C,H$ from $A^\dagger B=C+iH$. Multiplication gives
$$
\Phi_{y_{A,B}}=
\begin{pmatrix}N/9&(C+iH)/27\\(C-iH)/27&N'/81\end{pmatrix},
\qquad
w(\Gamma,y_{A,B})=-tN/3-uN'/9-2(wC-vH)/3 .
$$
Every row of the following table is indexed by $(A,B)$ through the four indicated residues. An entry at $(t,u,v,w)$ is the product of the four entries shown. The integer ranges above specify every row and column, including repetitions.

| Factor | Row index | Column index | Entry |
|---|---|---|---|
| First diagonal | $k=N\bmod3$ | $t=0,1,2$ | $(1,\zeta_3^k,\zeta_3^{2k})_t$ |
| Second diagonal | $k'=N'\bmod9$ | $u=0,\ldots,8$ | $(\zeta_9^{k' j})_{j=0}^{8}$ at $u$ |
| Real part of the test entry | $h=H\bmod3$ | $v=0,1,2$ | $(1,\zeta_3^{-2h},\zeta_3^{-4h})_v$ |
| Imaginary part of the test entry | $c=C\bmod3$ | $w=0,1,2$ | $(1,\zeta_3^{2c},\zeta_3^{4c})_w$ |
| **Original $x$** | $(k,k',h,c)=(1,1,0,0)$ | $(t,u,v,w)$ | $\zeta_3^t\zeta_9^u$ |

The group adds the four coordinates modulo their orders, and the displayed exponents are linear in these coordinates. Checking one generator in each factor shows that a row agrees with the original exactly when $N\equiv1\bmod3$, $N'\equiv1\bmod9$, and $C,H\equiv0\bmod3$. The scaled Gram difference has diagonal entries $(N-1)/3,(N'-1)/9$ and off-diagonal entry $(C+iH)/3$, with its conjugate below. These are exactly the four residue tests. In particular, the off-diagonal maximum is $2$. For $A=(1,0)^t$, $B=(3,1)^t$ one gets $N=1,N'=10,C=3,H=0$, so the characters agree with $x$. The off-diagonal difference $1/9$ becomes integral at depth $2$ and stays nonintegral when multiplied by just $3$. For $A=B=(1,0)^t$ the diagonals agree and the mixed term is detected by the fourth generator.

The original row has $2592$ labels. Modulo $3$, the three norm fibers of $\mathbb F_9$ have sizes $1,4,4$, so the number of columns $A$ of norm $1$ is $1\cdot4+4\cdot1+4\cdot4=24$. For each $A=(a_1,a_2)^t$ of norm $1$, the orthogonal complement has basis $(-\bar a_2,\bar a_1)^t$ of norm $1$, so it has four vectors of norm $1$. For a lift $B_0$ of each of these vectors, the lifts modulo $9$ are $B_0+3d$ with $d\in\mathbb F_9^2$. The correction to the norm modulo $9$ is $3(B_0^\dagger d+d^\dagger B_0)$. This is a surjective linear test on $d$ over $mathbb F_3$, since the trace of the pairing with $B_0$ takes a nonzero value at $d=B_0\bmod3$. Exactly $3^3=27$ lifts give the prescribed norm modulo $9$. Hence the size is $24\cdot4\cdot27$.

## Scope and hypothesis checks

The character condition on fixed integers is what erases both the quadratic phase error and the change of section. The conductor condition is essential for the reverse direction: with the trivial character in Calculation 1, all rows coincide although $r=0$ gives $3(\Phi_0-\Phi_x)=-1/3$. The theorem uses the given same $a$; its construction belongs to the first existence supply. These examples verify all the local arithmetic fields directly in their stated fields. Takeda's lattice-model terminology is the context for self-duality. The archive supplies the particular finite family and the trace tests proved here. [Takeda, arXiv:1206.3589v2, §4, printed p. 13](https://arxiv.org/pdf/1206.3589v2#page=13) · [Fixed sources and credit](../sources/SOURCES.md#ch07-gram-class-representative-family-sources)
