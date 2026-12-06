# Conductors, the top-layer ideal, and the multilayer Stickelberger ideal

*Companion to [Stickelberger's theorem](11-stickelberger-theorem.md) and the [class-group rank bound in §11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound). Living draft.*

## Motivation

Stickelberger's theorem turns certain integral combinations of Galois automorphisms into relations in an ideal class group. An index theorem asks a different question. Inside the integral group ring, how large is the lattice of such combinations? An annihilation statement says what each element does. An index statement also requires enough elements to fill the rational space in which the index is measured.

For a full cyclotomic field of odd prime-power conductor, these questions are often taught together. At a composite conductor the lattice from one Stickelberger element can miss an entire odd character line. It can also span every odd line and still have the wrong integral index. The distinction matters in Chapter 11, where the proof constructs two specific integral operators and proves that each kills ideal classes.

## Three examples to keep in view

[Expository] The ranks and indices below refer to the integral minus lattices defined in the next section. The two composite conductors distinguish a missing rational direction from a missing integral residue class.

| Conductor $M$ | Rank of the ambient minus lattice | Rank of the top-layer minus lattice | Top-layer index | Multilayer index |
| --- | ---: | ---: | ---: | ---: |
| $21$ | $6$ | $5$ | infinite | $1$ |
| $15$ | $4$ | $4$ | $2$ | $1$ |
| $23$ | $11$ | $11$ | $3$ | $3$ |

The $M=21$ rank loss can already be seen in the quadratic character modulo $3$. The prime $7$ removed from the unit sum lies in the $+1$ class of that character. At $M=15$ the top-layer lattice instead satisfies one parity condition. At $M=23$ every nonzero residue is a unit, so both definitions give the same ideal. The calculations below use the original finite lattice certificate and explain how to read its coordinates.

## Definitions and conventions

**Definition 1 (The group ring and its integral minus part).** Let $M>2$ be the conductor of the full cyclotomic field $K=\mathbb Q(\zeta_M)$. In this chapter's conductor convention $M\not\equiv2\pmod 4$. If a cyclotomic presentation uses $2m$ with $m$ odd, the same field has presentation $\mathbb Q(\zeta_m)$, and the index formula below uses its conductor. Put $G=(\mathbb Z/M\mathbb Z)^\times$, identified with $\operatorname{Gal}(K/\mathbb Q)$ by $\sigma_t(\zeta_M)=\zeta_M^t$, and let $R=\mathbb Z[G]$. Use the basis $[t]=\sigma_t^{-1}$ and write $\langle u\rangle_M$ for the least nonnegative residue of an integer or residue class $u$ modulo $M$. Thus $[s][t]=[st]$.

Complex conjugation is $J=[-1]$. It sends $\zeta_M$ to $\zeta_M^{-1}$ and interchanges $[t]$ and $[-t]$. Put

$$
R^-=\{x\in R:Jx=-x\},\qquad L^-=L\cap R^-\quad(L\subseteq R).
$$

If $T=\{t\in G:0<\langle t\rangle_M<M/2\}$, then $d_t=[t]-[-t]$ for $t\in T$ form a $\mathbb Z$-basis of $R^-$. Indeed, on each pair of coordinates an element of $R^-$ has coefficients $(x_t,-x_t)$. This also proves $R^-=(1-J)R$ and $\operatorname{rank}_{\mathbb Z}R^-=\varphi(M)/2$. The rational idempotent $e^-=(1-J)/2$ projects onto the minus space after extending scalars. For instance, $e^-[t]=d_t/2$, so projecting an integral element can introduce a denominator. For an ideal $L$, the group $(1-J)L$ can be smaller than $L^-$, and $e^-L$ can contain nonintegral elements. The index here always uses the intersection.

**Definition 2 (The two ideals).** For $a\in\mathbb Z$, put

$$
\theta'(a/M)=\sum_{t\in G}\left\{\frac{at}{M}\right\}[t],
\qquad \theta(M)=\theta'(1/M).
$$

Braces denote fractional part, so $M\{at/M\}=\langle at\rangle_M$. Define

$$
I(M)=R\cap R\theta(M),\qquad
S(M)=R\cap\sum_{a\bmod M}R\theta'(a/M).
$$

Both intersections take place in $\mathbb Q[G]$. In particular, the multiplier in $R\theta(M)$ has integral coefficients. Replacing that module by $\mathbb Q[G]\theta(M)$ before taking the intersection would give its saturation in $R$ and could erase the integral index we want to compute.

For $a$ a unit, $\theta'(a/M)=\sigma_a\theta(M)$, because $\sigma_a[u]=[a^{-1}u]$. For arbitrary $a$, multiplication by $\sigma_b$ for a unit $b$ sends $\theta'(a/M)$ to $\theta'(ab/M)$. Thus the sum defining $S(M)$ is already the integer span of the listed fractional-part elements. The term with $a=0$ is zero. For $a\ne0$ modulo $M$, write $a/M=b/d$ in lowest terms. The coefficient at $[t]$ depends only on $t\bmod d$. This is the transfer of the level-$d$ element with coefficients $\{bt/d\}$, obtained by assigning its coefficient to every lift of the corresponding unit modulo $d$. For unit $a$, this is the top layer $d=M$. Nonunits give the lower layers. In particular, $I(M)\subseteq S(M)$, with equality at prime $M$.

## Lemmas for evaluating the rank and index

**Lemma 1 (Odd character lines).** Let $\chi:G\to\mathbb C^\times$ denote the character with value $\chi(t)$ on $\sigma_t$. Its evaluation on an element $x=\sum_{t\in G}x_t[t]$ is $x(\chi)=\sum_{t\in G}x_t\chi(t)^{-1}$. The rank of $I(M)^-$ is the number of odd characters $\chi$ for which $\theta(M)(\chi)\ne0$. In particular, a single vanishing odd evaluation implies infinite index.

**Proof.** For each $\chi$, the vector $e_\chi=|G|^{-1}\sum_{g\in G}\chi(g)^{-1}g$, written here in the automorphism basis, satisfies $g e_\chi=\chi(g)e_\chi$. Character orthogonality gives one line $\mathbb C e_\chi$ per character, and multiplication by $x$ acts there by $x(\chi)$. As $J e_\chi=\chi(-1)e_\chi$, the odd lines are exactly the minus eigenspace. The complex span of $I(M)^-$ is the minus part of $\mathbb C[G]\theta(M)$. To see why the integral intersection preserves that span, take any rational minus element $v=\beta\theta(M)$ with $\beta\in\mathbb Q[G]$ and clear denominators in both $v$ and $\beta$. The resulting multiple belongs to $I(M)^-$. This proves the rank count. For a sublattice of $\mathbb Z^r$, the quotient has a free part of rank $r-\operatorname{rank} L$. At full rank the index is the absolute determinant of an integral basis matrix. Thus rank detects finiteness, while a full-rank determinant detects the size of the finite quotient. $\square$

**Lemma 2 (Group-ring rows and lattice coordinates).** Write $v_a=(\langle at\rangle_M)_{t\in G}$. Then $I(M)$ consists of the vectors $z/M$ with $z$ in the integer row span of the $v_a$ for unit $a$ and with every entry divisible by $M$. For $S(M)$ use all $a\bmod M$. The minus lattice is obtained by imposing $z_t+z_{-t}=0$ and taking the half coordinates $(z_t/M)_{t\in T}$.

**Proof.** Multiplication by $\sigma_a$ in $\theta(M)$ gives the row $v_a/M$, and Definition 2 gives that same row for a multilayer generator at any $a$. Integrality is divisibility in these coordinates. In particular, if $\beta=\sum_{s\in G}\beta_s\sigma_s$ and $\gamma=\sum_{t\in G}\gamma_t[t]$, the equation $\gamma=\beta\theta(M)$ is

$$
M\gamma_t=\sum_{s\in G}\beta_s\langle st\rangle_M.
$$

The opposite index on the basis for $\beta$ is deliberate. If its coefficients are taken at $[s]$ instead, the right side uses $\langle s^{-1}t\rangle_M$. The sign condition follows by applying $J$ to the output coordinates. $\square$

Here is a row-reduction recipe for keeping the integer intersections exact. Form rows $(v_a,v_a)$ and $(M e_t,0)$, where $e_t$ is the standard coordinate vector. Their integer span consists of $(z+Mw,z)$ with $z$ in the span of the $v_a$ and $w$ integral. Reduce the rows to row Hermite normal form and keep the rows whose first block is zero. These rows span the required kernel because, in the triangular form, a pivot in the first block forces its row's coefficient to be zero when forming a vector with zero first block. Divide the retained second blocks by $M$. To take the minus intersection, send each resulting row $u$ to

$$
\big((u_t+u_{-t})_{t\in T},\ (u_t)_{t\in T}\big).
$$

Repeat the integer reduction and retain the second blocks of rows with zero first block. The pair-sum and half-coordinate data together determine $u$, so this step retains exactly the minus lattice. At full rank the index is the product of the positive pivots in the reduced half-coordinate basis. The [Smith normal form companion](10-smith-normal-form.md) gives the equivalent description in terms of cyclic factors of the quotient.

**A shortcut for odd $M$.** For the top layer, the pair sums of every $v_a$ are $M$, since $a$ and $t$ are units. Hence $z=\sum_a x_a v_a$ is minus exactly when $\sum_a x_a=0$. First eliminate $x_1$ using that sum. The identity coordinate $t=1$ then says

$$
x_2+\sum_{a\in G,\ a\ne1,2}(a-1)x_a\equiv0\pmod M,
$$

where unit labels in sums are least positive representatives. This condition gives divisibility in all coordinates, since $\langle at\rangle_M\equiv at\pmod M$. The difference $v_2-v_1$ has half coordinates $t$ for $t\in T$. Writing $x_2=Mk-\sum_{a\ne1,2}(a-1)x_a$ now gives the half-coordinate rows

$$
T_0=(t)_{t\in T},\qquad F_a=\big(\lfloor at/M\rfloor\big)_{t\in T}\quad(a\in G,\ a\ne1,2).
$$

In fact $z/M$ has half coordinates $kT_0-\sum_{a\ne1,2}x_a F_a$. Conversely, each choice of $k$ and the $x_a$ gives an allowable $x_2$ and $x_1$, so these rows generate the entire top-layer minus lattice for odd $M$.

## Proofs of the examples

### Conductor 21: a zero Euler factor and a rank drop

Let $\chi_3$ be the primitive quadratic character modulo $3$, with $\chi_3(1)=1$, $\chi_3(2)=-1$, and $\chi_3(0)=0$. Restricted to units modulo $21$, it gives an odd character. Its inverse agrees with itself. Start with the sum over $1\le t\le21$ using the primitive character at every integer, and then remove the multiples of $7$. The terms divisible by $3$ already vanish. For a block $t=3j+u$, $1\le u\le 3$, the $3j$ part cancels because $\sum_{u=1}^3\chi_3(u)=0$. Thus

$$
\begin{aligned}
\theta(21)(\chi_3)
 &=\frac{1}{21}\left(\sum_{j=0}^{6}\sum_{u=1}^3(3j+u)\chi_3(u)
           -\sum_{u=1}^3 7u\,\chi_3(7u)\right)\\
 &=\big(1-\chi_3(7)\big)\,\frac{1}{3}\sum_{u=1}^3u\chi_3(u)=0.
\end{aligned}
$$

Here $\chi_3(7)=1$. The last factor is $-1/3$, the evaluation at level $3$. The zero arises entirely from the extra prime in the top-layer sum. By Lemma 1 this bounds the rank above by $5$.

For the lower bound, use $T=(1,2,4,5,8,10)$ and take these five rows of the odd-conductor calculation.

| Row | $1$ | $2$ | $4$ | $5$ | $8$ | $10$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $T_0$ | 1 | 2 | 4 | 5 | 8 | 10 |
| $F_{11}$ | 0 | 1 | 2 | 2 | 4 | 5 |
| $F_8$ | 0 | 0 | 1 | 1 | 3 | 3 |
| $F_5$ | 0 | 0 | 0 | 1 | 1 | 2 |
| $F_4$ | 0 | 0 | 0 | 0 | 1 | 1 |

The first five columns form a unit triangular matrix, so the rank is exactly $5$. In these coordinates $\chi_3(x)=2(x_1-x_2+x_4-x_5-x_8+x_{10})$. The five rows generate every integral vector in this kernel, since their first five coordinates can be chosen arbitrarily and the sixth is then determined. The quotient $R^-/I(21)^-$ is therefore infinite cyclic.

The multilayer definition includes $\theta'(7/21)$, whose $\chi_3$ evaluation is $6$ times the level-$3$ evaluation, hence $-2$. Each unit modulo $3$ has six lifts, which explains the factor. The combination $\theta'(7/21)+\theta'(1/21)-2\theta'(4/21)$ has pair sums zero, since each of the three generators has pair sums $1$. It is integral because $7+1-2\cdot4=0$, so every numerator is divisible by $21$. The top-layer terms have zero evaluation, leaving evaluation $-2$ on this combination. Its value under the primitive integer functional $x\mapsto\chi_3(x)/2$ is $-1$. Together with the kernel, it generates $R^-$, so the multilayer index is $1$. This last step checks the integer quotient as well as the rational rank.

### Conductor 15: full rank and a parity condition

Here $T=(1,2,4,7)$. The shortcut gives the following generator list.

| Row | $1$ | $2$ | $4$ | $7$ |
| --- | ---: | ---: | ---: | ---: |
| $T_0$ | 1 | 2 | 4 | 7 |
| $F_4$ | 0 | 0 | 1 | 1 |
| $F_7$ | 0 | 0 | 1 | 3 |
| $F_8$ | 0 | 1 | 2 | 3 |
| $F_{11}$ | 0 | 1 | 2 | 5 |
| $F_{13}$ and $F_{14}$ | 0 | 1 | 3 | 6 |

Every generator has even coordinate sum. The four rows $T_0-2F_8$, $F_8-2F_4$, $F_4$, and $F_7-F_4$ are $(1,0,0,1)$, $(0,1,0,1)$, $(0,0,1,1)$, and $(0,0,0,2)$. They generate every vector with even coordinate sum, since after prescribing the first three entries one can adjust the last entry by multiples of $2$. Thus the top-layer lattice has rank $4$ and index $2$.

The lower layer $\theta'(5/15)$ supplies a useful further check. The smoothing operator $2-\sigma_2$ on $\theta'(b/d)$, for $b=1$ and $d=3$ or $15$, has coefficient $\lfloor 2\langle t\rangle_d/d\rfloor$ at $[t]$. Its coefficients on each pair add to $1$. Hence

$$
(2-\sigma_2)\big(\theta'(5/15)-\theta'(1/15)\big)
$$

is integral and minus. On $T$, the top summand after smoothing has all coefficients zero. The level-$3$ summand has half coordinates $(0,1,0,0)$. This odd coordinate sum fills the other coset, giving $S(15)^-=R^-$. The difference between the two lattices at $15$ is integral even though their rational spans agree.

### Conductor 23: the prime-conductor comparison

The half-basis now has labels $1,\ldots,11$. For a check on the input to the lattice calculation, $T_0=(1,2,\ldots,11)$ and $F_3=(0,0,0,0,0,0,0,1,1,1,1)$. The same floor rule gives each row up to $F_{22}$. In the inherited row reduction, the first ten rows of the resulting basis have the form $e_i+\lambda_i e_{11}$, where $e_i$ denotes the $i$-th half-coordinate unit vector and

$$
(\lambda_1,\ldots,\lambda_{10})=(1,1,1,1,2,1,2,1,1,2).
$$

The last row is $3e_{11}$. One way to reproduce the index by hand is to take the square matrix with rows $T_0,F_3,\ldots,F_{12}$ in that order. Eliminate each column with the first available nonzero pivot, swapping rows when needed. The pivot signs and magnitudes are nine $1$'s, then $-1$, then $-3$ under ordinary row subtraction. There are five row swaps, so the determinant is $-3$. For the opposite inclusion, test the integer functional $x_{11}-\sum_{i=1}^{10}\lambda_i x_i$ on $T_0$ and $F_3,\ldots,F_{22}$. Its values divided by $3$, in that order, are

$$
-22,\,-1,\,-2,\,-3,\,-4,\,-5,\,-6,\,-6,\,-8,\,-8,\,-10,\,-10,\,-12,\,-12,\,-13,\,-14,\,-15,\,-16,\,-17,\,-18,\,-18.
$$

Thus the floor rows lie in the kernel modulo $3$, which itself has index $3$. This proves that the displayed reduced basis describes the entire lattice. The quotient can be read by subtracting the first ten rows to eliminate the first ten coordinates, leaving the eleventh modulo $3$. The index is $3$. Here the top and multilayer lists agree up to the zero row. This is the index $h^-(K)=3$ in Iwasawa's theorem. The parent chapter gives a separate [ideal-class example at $M=23$](11-stickelberger-theorem.md#example-2-floor-recurrences-in-qζ7-at-p29-and-a-non-principal-witness-at-m23).

## Notes on the scope of the index theorems

**Iwasawa [Paper].** For $K=\mathbb Q(\zeta_{p^n})$ with $p$ an odd prime and $n\ge1$, the index $[R^-:I(p^n)^-]$ equals the relative class number $h^-(K)=h(K)/h(K^+)$, where $K^+$ is the maximal real subfield. Washington states this in Theorem 6.19 and identifies the larger ideal in the remark immediately following it. [Washington, 2nd ed., `6.4, p. 102](../sources/SOURCES.md#ch11-stickelberger-ideal-layers-sources)

**Sinnott [Paper].** For the full imaginary cyclotomic field $K=\mathbb Q(\zeta_M)$ of conductor $M>2$, $M\not\equiv2\pmod4$, use $S(M)$ from Definition 2. If $r$ is the number of distinct primes dividing $M$, the cyclotomic formula is

$$
[R^-:S(M)^-]=2^{b}h^-(K),\qquad
b=\begin{cases}
0 & r=1,\\
2^{r-2}-1 & r\ge2.
\end{cases}
$$

At $15$ and $21$ there are two prime factors, so $b=0$. The formula concerns $S(M)^-$. For $I(M)^-$, the three examples show why one must first check the odd-character rank and then the integral lattice. The cyclotomic formula is quoted here in its full-field setting. [Sinnott 1978 and Kučera 1986, pp. 7–8](../sources/SOURCES.md#ch11-stickelberger-ideal-layers-sources)

For the plus part, $(1+J)\theta(M)=N=\sum_{t\in G}[t]$ because opposite residues add to $M$. The operator $N$ on ideal classes is the extension of the norm to $\mathbb Q$, whose ideals are principal. On the real subfield the projected operator is again a multiple of its rational norm. This explains why the norm relation supplies no additional information about the real class group.

## The two integral operators in the archive

Use the archive pinned by SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`. Paths below are relative to `src/Development/AutomorphicArithmetic/AutomorphicVarieties/`.

**The coefficient theorem [Lean, read].** `GaloisLibrary/StickelbergerTheorem/StickelbergerAt.lean:28–37,43–55,69–70` defines the class-group action, the inverse-indexed $\theta(M)$, and the proposition `StickelbergerAt`. This proposition asserts that each integral $\gamma=\beta\theta(M)$ with integral $\beta$ acts by zero. The proved theorem `Stick.coef` in `GaloisLibrary/StickelbergerTheorem/ImportsAlt.lean:9–16` gives the integer coefficient test of Lemma 2 and its product identity directly. If $C$ is an ideal class in multiplicative notation, that identity is $\prod_t(\sigma_t^{-1}C)^{\gamma_t}=1$. The proof and named arithmetic inputs are in the parent chapter. Both callers invoke the second component of `Stick.coef`. [Theorem 9 and Corollary 10](11-stickelberger-theorem.md#step-6-stickelbergers-theorem-stickcoef-and-its-two-chapter-11-consumers)

**The half-system operator [Lean, read].** In `GaloisLibrary/FerreroWashingtonIndex/StickH.lean:8–44`, take an odd positive $c$ coprime to $M>2$ and let $k=(c-1)/2$. The class action of $[t]$ is $\sigma_t^{-1}$ by `CycRepApply.lean:16–24`. The theorem `thetaFull` in `ThetaFull.lean:43–59` turns the half sum times $(1-J)$ into the full vector with coefficients

$$
g_c(t)=\left\lfloor\frac{c\langle c^{-1}t\rangle_M}{M}\right\rfloor-k.
$$

The multiplier for $\theta(M)$ in the automorphism basis is $\beta=c\sigma_{c^{-1}}-(k+1)-kJ$. To see the integer equality in Lemma 2, write $c\langle c^{-1}t\rangle_M=Mq+\langle t\rangle_M$. Subtract $(k+1)\langle t\rangle_M+k\langle-t\rangle_M$ to get $M(q-k)$. Thus this signed half-system element is a specific member of $I(M)^-$, acting by zero. The plus/minus size of any other lattice plays no role in the application of `Stick.coef`.

**The weight-one operator [Lean, read].** In `OddResidueBounds/ClKill.lean:7–55`, take an odd positive $a$ coprime to $M$. The multiplier $a\sigma_{a^{-1}}-1$ gives the integral coefficients

$$
j_v(t)=\frac{a\langle a^{-1}t\rangle_M-\langle t\rangle_M}{M}.
$$

The division is exact by reduction modulo $M$. The theorem kills this vector by `Stick.coef`, and it kills the norm element separately by the Galois norm identity. Hence the vector with coefficients $E_1(t)=(a-1)/2-j_v(t)$ acts by zero. The Lean statement permits all positive moduli, including $1$ and $2$. For $M>2$, the displayed norm identity also puts this operator in $I(M)^-$: the pair sums of $j_v$ are $a-1$, and $E_1$ is the coefficient vector of $((a-1)/2)(1+J)\theta(M)-(a\sigma_{a^{-1}}-1)\theta(M)$.

The counterexamples at $21$ and $15$ concern the size of $I(M)^-$ in the group ring. The annihilation theorem and both applications assert that specific integral combinations act by zero, including at composite moduli under their stated hypotheses. In the Ferrero–Washington rank argument, the separate input that controls character projections is the finite-difference and nonvanishing argument in [§11.4.3.1](11-the-window-bound-vwin.md#11431-from-a-finite-difference-to-stickelberger-nonvanishing). This chapter's Lean tags record reading of the cited productions and call sites. The lattice examples and index theorems have the expository and literature sources in the ledger. [Source ledger](../sources/SOURCES.md#ch11-stickelberger-ideal-layers-sources)
