# 11.4.3.5.5 Upper ramification groups and Herbrand’s theorem

**[Expository]** A classical companion to [lower ramification groups and the different](11-lower-ramification-groups-and-the-different.md). We use the [unramified classification](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md), the [integral power coordinates for tame models](11-tame-local-extension-models.md#normalizing-a-uniformizer-and-identifying-the-integer-ring), and the preceding companion’s uniformizer test and different formula.

## Motivation

Lower ramification measures how closely an automorphism fixes every integer of the top field. If we pass from $L/K$ to $L/M$, the integers tested and their valuation stay the same. Restricting automorphisms to $M$ changes both the integers being tested and the normalization of the valuation. A coset of lifts can even contain elements with different displacements. This is why one needs a new index to make restriction to a normal intermediate field preserve the filtration.

**Two examples to keep in mind.** The splitting field of $X^3-5$ over $\mathbb Q_5$ has a residue-field Frobenius and a tame inertia group of order three. Its positive ramification layers have already disappeared. The splitting field $\mathbb Q_2(\zeta_8)$ of $X^4+1$ is totally ramified and has successive wild layers of orders four and two. One of its quadratic quotients has lower break $2$, while the image of the full lower filtration survives up to $3$. We will compute the discrepancy directly, then check that both upper filtrations give the break $2$.

## Real lower indices and the upper parameter

Let $L/K$ be a finite Galois extension of nonarchimedean local fields with group $G$. For each intermediate field $F$, write $v_F$ for its additive valuation with $v_F(\pi_F)=1$ and $v_F(0)=+\infty$. In a tower we use the same extension of the base valuation throughout, rescaled on each field so that
$$
v_L|_F=e(L/F)v_F.
$$
The displacement of $\sigma\in G$ is
$$
i_G(\sigma)=\min_{x\in\mathcal O_L}v_L(\sigma(x)-x).
$$
It is a nonnegative integer for $\sigma\ne1$ and is $+\infty$ for the identity. For a nonidentity automorphism, some integer is moved, since the fraction field of the integer ring is $L$. The finite values have a minimum by discreteness. At integer $n\ge -1$, membership in $G_n$ means $i_G(\sigma)\ge n+1$. These are the kernels of the action on the corresponding truncated integer rings for $n\ge0$. The inertia group is $G_0$ and $|G_0|=e(L/K)$.

For **every real** $u$ put $G_u=G_{\lceil u\rceil}$, with all integer groups at or below $-1$ equal to $G$. Equivalently,
$$
\sigma\in G_u\quad\Longleftrightarrow\quad u+1\le i_G(\sigma).
\tag{1}
$$
In particular $G_u=G_0$ for $-1<u\le0$. The group on $(n,n+1]$ is $G_{n+1}$. A break is the index at which the group still has its old value and becomes strictly smaller immediately to its right. For example, $G_1\ne G_2$ gives a break at $1$, and $G_{-1}\ne G_0$ gives a break at $-1$. Since the nonidentity displacements form a finite set, eventually $G_u=1$.

**Definition.** The Herbrand function and its inverse are denoted by $\varphi_G=\varphi_{L/K}$ and $\psi_G=\psi_{L/K}$. Define
$$
\varphi_G(u)=
\begin{cases}
u,&u\le0,\\[2pt]
\displaystyle\int_0^u \frac{|G_t|}{|G_0|}\,dt,&u\ge0.
\end{cases}
\tag{2}
$$
The integral is the area under a step function. On the whole real line it is equivalently the oriented integral from $0$ to $u$ of $[G_0:G_0\cap G_t]^{-1}$. The intersection gives meaning to the index for $t\le-1$. Serre works on $[-1,\infty)$, and the identity extension on the negative half-line agrees with the full-real archive convention. [Serre, IV §3, pp. 73–74](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=80)

**Lemma 1 (slopes and inverse).** The map $\varphi_G$ is a strictly increasing continuous piecewise linear bijection of $\mathbb R$, fixing $-1$ and $0$. On $[n,n+1]$ for $n\ge0$,
$$
\varphi_G(u)=\frac{\sum_{j=1}^{n}|G_j|+(u-n)|G_{n+1}|}{|G_0|}.
\tag{3}
$$
The inverse $\psi_G$ is continuous and strictly increasing. On $[\varphi_G(n),\varphi_G(n+1)]$ it is given by
$$
\psi_G(v)=n+[G_0:G_{n+1}]\bigl(v-\varphi_G(n)\bigr).
\tag{4}
$$

**Proof.** Split the integral at the integers. A single endpoint contributes zero to the integral, so the constant group on $(n,n+1]$ yields (3) on the closed interval. Adjacent formulas give the same value at the common endpoint. Every slope on the positive side belongs to $[1/|G_0|,1]$ because the identity lies in every group. On the negative side the slope is one. For $a<b$ the increase is at least $(b-a)/|G_0|$, by summing over the finitely many pieces between $a$ and $b$. Thus the function is strictly increasing and tends to $+\infty$ at the positive end. It tends to $-\infty$ at the negative end by its definition there. Continuity and the intermediate value theorem give bijectivity. Inverting each affine piece yields (4), with neighboring inverse pieces agreeing at their common endpoint and with $\psi_G(v)=v$ for $v\le0$. $\square$

**Definition.** The upper ramification group is $G^v=G_{\psi_G(v)}$. It is a decreasing family of normal subgroups. We have $G^{\varphi_G(u)}=G_u$, $G^{-1}=G$, $G^0=G_0$, and $G^v=1$ for sufficiently large $v$. Each lower break $b$ becomes the upper break $\varphi_G(b)$, with the larger group still present at that endpoint. For $\sigma\ne1$,
$$
\sigma\in G^v\quad\Longleftrightarrow\quad v\le\varphi_G(i_G(\sigma)-1).
\tag{5}
$$
Indeed, (1) applied at $\psi_G(v)$ gives (5) by monotonicity and the inverse identity. The identity belongs to all groups.

## The displacement formula in a quotient

Let $H\lhd G$, $M=L^H$, and $Q=\operatorname{Gal}(M/K)=G/H$. Write $q:G\to Q$ for restriction. On $H$ we use the filtration for $L/M$. Since both tests use $\mathcal O_L$ and $v_L$, one has $i_H(h)=i_G(h)$ and
$$
H_u=H\cap G_u
\tag{6}
$$
for every real $u$. This argument also applies to a nonnormal subgroup, since $L/L^H$ is still Galois.

**Lemma 2 (integral generator).** For a finite extension $F/K$ of these local fields there is an $x\in\mathcal O_F$ with $\mathcal O_F=\mathcal O_K[x]$. For a $K$-automorphism $s$ of $F$, such an $x$ realizes the displacement minimum.

**Proof.** Write $r=|k_F|$ and lift a generator of $k_F^\times$ to a root $\theta$ of $T^r-T$ in $\mathcal O_F$. This uses the simple-root form of Hensel’s lemma, since the derivative reduces to $-1$. For a uniformizer $\pi$ of $F$, take $x=\theta+\pi$. The binomial expansion gives $x^r-x\equiv-\pi\pmod{\pi^2}$ since $r$ is zero in $k_F$. Hence $\delta=x^r-x$ is a uniformizer in $A=\mathcal O_K[x]$. The reduction of $A$ surjects onto $k_F$ because the residue of $x$ generates $k_F$ over $k_K$. For any $z\in\mathcal O_F$, choose an element of $A$ matching its residue, subtract it and divide by $\delta$. Iterating this procedure $e(F/K)$ times gives $z\equiv a\bmod\pi_K\mathcal O_F$ for some $a\in A$, since $\delta^{e(F/K)}\mathcal O_F=\pi_K\mathcal O_F$. The finite $\mathcal O_K$-module $\mathcal O_F/A$ equals its product by $\pi_K$, so Nakayama’s lemma gives $\mathcal O_F=A$. Finally, for $z=f(x)$ with $f\in\mathcal O_K[T]$, $s(z)-z=f(s(x))-f(x)$ is divisible by $s(x)-x$. Taking $z=x$ attains the bound. $\square$

**Lemma 3 (coset sum of displacements).** With the quotient valuation normalized on $M$,
$$
e(L/M)i_Q(\bar s)=\sum_{s\in q^{-1}(\bar s)} i_G(s)
\qquad(\bar s\in Q).
\tag{7}
$$

**Proof.** If $\bar s=1$, the lift $1$ makes the sum infinite and the left side is also infinite. Otherwise fix a lift $s$ and take $x$ as in Lemma 2 for $L/K$. Choose $y\in\mathcal O_M$ attaining $i_Q(\bar s)$, for instance a generator of $\mathcal O_M$ over $\mathcal O_K$. Put
$$
P(T)=\prod_{h\in H}(T-h(x)),\qquad
A_0=s(y)-y,\qquad B_0=s(P)(x),
$$
where $s(P)$ applies $s$ to the coefficients. The roots are distinct because $x$ generates $L$ over $K$. The coefficients of $P$ lie in $\mathcal O_M$ by invariance under $H$ and integrality. Every coefficient difference in $s(P)-P$ is divisible by $A_0$ in $\mathcal O_M$, since its $v_M$ is at least $i_Q(\bar s)=v_M(A_0)$. Evaluating at $x$ and using $P(x)=0$ gives $A_0\mid B_0$ in $\mathcal O_L$.

Conversely, write $y=f(x)$ with $f\in\mathcal O_K[T]$. The monic $P$ is the minimal polynomial of $x$ over $M$, since $[L:M]=|H|$. Divide $f(T)-y$ by $P(T)$ in $\mathcal O_M[T]$. The remainder has lower degree than $P$ and vanishes at $x$, hence is zero. Apply $s$ to the resulting factorization and evaluate at $x$. This gives $B_0\mid y-s(y)$. The two divisibilities yield equal $v_L$-values. Now
$$
v_L(A_0)=e(L/M)i_Q(\bar s),\qquad
v_L(B_0)=\sum_{h\in H}v_L(x-sh(x))=\sum_{h\in H}i_G(sh),
$$
by the compatible valuations and the generator test. This proves the sum formula with the ramification index as its normalizing factor, including when $L/M$ has a residue extension. $\square$ [Serre, IV §1, Proposition 3, pp. 63–64](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=70)

## From the best lift to Herbrand’s theorem

**Lemma 4 (the maximum in a coset).** For a nonidentity $\bar s\in Q$, choose a lift $s_*$ maximizing $i_G$ in the coset and write $m=i_G(s_*)$. Then
$$
i_G(s_*h)=\min(m,i_H(h))\qquad(h\in H).
\tag{8}
$$

**Proof.** The identity $ab(x)-x=a(b(x)-x)+(a(x)-x)$ and invariance of $v_L$ give $i_G(ab)\ge \min(i_G(a),i_G(b))$. Also $i_G(a^{-1})=i_G(a)$, by applying $a$ to each difference. If the two displacements differ, rewrite the factor with smaller displacement as a product of $ab$ and the inverse of the other factor, in the appropriate order. The same inequality then forces $i_G(ab)$ to equal the smaller displacement. Thus if $i_H(h)<m$, (8) follows by unequal displacements. For $i_H(h)\ge m$, the lower bound is $m$, and maximality in the coset supplies the upper bound $m$. For the identity coset we may take $s_*=1$, $m=+\infty$, and (8) then holds as well. $\square$

**Lemma 5 (truncated displacement sum).** For $u\ge-1$,
$$
|G_0|\bigl(\varphi_G(u)+1\bigr)=
\sum_{s\in G}\min(i_G(s),u+1).
\tag{9}
$$

**Proof.** For each $s$, the summand is the length of the set of $t\in[-1,u]$ satisfying $t+1\le i_G(s)$. For $s=1$ this length is $u+1$. Sum by (1) to obtain $\int_{-1}^u |G_t|\,dt$. On $(-1,0]$ the group has size $|G_0|$, and on the positive side (2) gives the remaining integral. At $u=-1$ every length is zero. The same formula holds for $H$ and $Q$ with their own valuations and inertia orders. $\square$

Combining (7), (8), and (9) at $m-1$ for $H$, with $|H_0|=e(L/M)$, gives for every nonidentity $\bar s$,
$$
i_Q(\bar s)-1=\varphi_H(m-1).
\tag{10}
$$
This also handles a noninertial coset, where $m=0$ and the right side is $-1$. By (1), the coset meets $G_u$ exactly when $u\le m-1$, which by strict increase is equivalent to $\varphi_H(u)\le i_Q(\bar s)-1$. The identity coset always meets $G_u$. Therefore
$$
q(G_u)=Q_{\varphi_H(u)}.
\tag{11}
$$

**Lemma 6 (transitivity).** For all real parameters,
$$
\varphi_G=\varphi_Q\circ\varphi_H,\qquad
\psi_G=\psi_H\circ\psi_Q.
\tag{12}
$$

**Proof.** Take $u\ge-1$. For a coset with maximal displacement $m$, put $w=\min(m,u+1)$, so $w-1\ge-1$. Equations (8) and (9) give
$$
\sum_{s\in q^{-1}(\bar s)}\min(i_G(s),u+1)
= \sum_{h\in H}\min(i_H(h),w)
= |H_0|\bigl(\varphi_H(w-1)+1\bigr).
$$
When $m$ is finite, strict increase and (10) show that the final factor in parentheses is $\min(i_Q(\bar s),\varphi_H(u)+1)$. For the identity coset the same expression holds because $w=u+1$ and $i_Q(1)=+\infty$. Summing over all cosets and applying (9) first to $G$ and then to $Q$ yields
$$
|G_0|\bigl(\varphi_G(u)+1\bigr)
=|H_0|\,|Q_0|\bigl(\varphi_Q(\varphi_H(u))+1\bigr).
$$
Here $\varphi_H(u)\ge-1$, and $|G_0|=|H_0|\,|Q_0|$ by the ramification-index tower law. One can also count the kernel and image in (11) at $u=0$ using (6). Cancel the common positive factor. For $u<-1$ all three functions on the first line of (12) act as the identity at $u$. Inverting the composition proves the second equality in (12). $\square$

**Theorem 7 (Herbrand).** If $H\lhd G$ and $Q=G/H$ is identified by restriction with $\operatorname{Gal}(L^H/K)$, then for every real $v$,
$$
(G/H)^v=q(G^v)=G^vH/H.
\tag{13}
$$

**Proof.** Take $u=\psi_G(v)$ in (11). By (12), $\varphi_H(u)=\psi_Q(v)$. Consequently $q(G^v)=q(G_u)=Q_{\psi_Q(v)}=Q^v$. The image of a subgroup under the quotient homomorphism is its product with $H$ modulo $H$. $\square$ [Serre, IV §3, Propositions 14–15 and Lemmas 3–5, pp. 74–75](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf#page=81)

## Worked example 1. A tame Galois extension with a residue layer

Continue the splitting-field example from the preceding section. Take $K=\mathbb Q_5$, $U=K(\zeta)$ with $\zeta$ a primitive cube root of unity, and $L=U(\alpha)$ with $\alpha^3=5$. The polynomial $T^2+T+1$ has no root in $\mathbb F_5$, since $\mathbb F_5^\times$ has order four. It is separable there, so the unramified classification gives $[U:K]=2$ and $k_U=\mathbb F_{25}$. Over $U$, $T^3-5$ is Eisenstein. Thus $L/U$ is totally ramified of degree three with uniformizer $\alpha$ and $k_L=k_U$. The valuations satisfy $v_U(5)=1$ and $v_L(5)=3$, all obtained from the base valuation with $v_5(5)=1$.

The automorphism $\rho$ fixes $U$ and maps $\alpha$ to $\zeta\alpha$. The lift $\tau$ of the nontrivial residue automorphism acts by $\zeta\mapsto\zeta^5=\zeta^2$ and fixes $\alpha$, since the defining polynomial has coefficients in $K$. Their orders are three and two, and $\tau\rho\tau^{-1}=\rho^{-1}$. These six automorphisms account for $G$. The inertia group is $I=\langle\rho\rangle$. For $j=1,2$ the displacement of $\rho^j$ is $v_L((\zeta^j-1)\alpha)=1$, by the uniformizer test over $U$ and the nontrivial residue of $\zeta^j$. Each element outside $I$ has displacement zero, detected by $\zeta$. The entire real lower and upper filtrations and change of parameters are
$$
G_u=
\begin{cases}
G,&u\le-1,\\
I,&-1<u\le0,\\
1,&u>0,
\end{cases}
\qquad
\varphi_G(u)=
\begin{cases}u,&u\le0,\\u/3,&u>0,\end{cases}
\qquad
\psi_G(v)=
\begin{cases}v,&v\le0,\\3v,&v>0.\end{cases}
$$
In upper numbering $G^v$ has the same three cases with $v$ in place of $u$. The lower and upper breaks are $-1,0$. The positive slope is $1/3$ because the denominator is the inertia order three. The different formula gives $v_L(\mathfrak D_{L/K})=3-1=2$.

For the normal subgroup $I$ the quotient is $\operatorname{Gal}(U/K)$. Its nontrivial element acts nontrivially on the residue field, so its displacement is zero. The quotient is full at lower and upper indices at most $-1$ and trivial above $-1$. Its Herbrand functions are both the identity, since its inertia is trivial. The relative function for $L/U$ is the same as $\varphi_G$ by the computed positive layers. The image of $G^v$ is the full quotient for $v\le-1$ and trivial on both $-1<v\le0$ and $v>0$, as required.

## Worked example 2. Two wild layers in a biquadratic extension

Let $K=\mathbb Q_2$ and choose a primitive eighth root $\zeta$. Set $L=K(\zeta)$, $i=\zeta^2$, and $s=\zeta+\zeta^{-1}$. Then $s^2=2$ and $\zeta=(1+i)/s$. Hence $L=K(i,\sqrt2)$, with the choice $s=\sqrt2$. The element $\pi=\zeta-1$ is a root of
$$
(1+T)^4+1=T^4+4T^3+6T^2+4T+2,
$$
which is Eisenstein at $2$. So $\pi$ is a uniformizer, $\mathcal O_L=\mathbb Z_2[\pi]$, $k_L=\mathbb F_2$, and $v_L(2)=4$. The four automorphisms are $\sigma_a(\zeta)=\zeta^a$ for $a=1,3,5,7$. Composition multiplies exponents modulo eight, and the three nonidentity elements have order two. All lie in inertia.

For each $a$, the displacement is $v_L(\sigma_a(\pi)-\pi)=v_L(\zeta^{a-1}-1)$. The identity has infinite displacement. For $a=3,7$ the difference inside the valuation is $i-1$ or $-i-1$. The equalities $(i-1)^2=-2i$ and $(i+1)^2=2i$ give value two in both cases. For $a=5$ the difference is $-2$, with value four. Put $J=\langle\sigma_5\rangle$. Then
$$
G_u=\begin{cases}
G,&u\le1,\\
J,&1<u\le3,\\
1,&u>3,
\end{cases}
\qquad
G^v=\begin{cases}
G,&v\le1,\\
J,&1<v\le2,\\
1,&v>2.
\end{cases}
$$
The lower breaks are $1,3$. From the cardinalities the functions and upper breaks are
$$
\varphi_G(u)=\begin{cases}
u,&u\le1,\\
1+(u-1)/2,&1<u\le3,\\
2+(u-3)/4,&u>3,
\end{cases}
\qquad
\psi_G(v)=\begin{cases}
v,&v\le1,\\
1+2(v-1),&1<v\le2,\\
3+4(v-2),&v>2.
\end{cases}
$$
In particular $\varphi_G(1)=1$ and $\varphi_G(3)=2$. The different exponent in $L$ is the sum $2+4+2=8$. In group orders it is $(4-1)+(4-1)+(2-1)+(2-1)=8$.

### Independent calculation in the quadratic quotients

Write $H_a=\langle\sigma_a\rangle$, $M_a=L^{H_a}$, and $Q_a=G/H_a$ for $a=3,5,7$. The action on $i$ is multiplication by the sign determined by $a\bmod4$. On $s=\zeta+\zeta^{-1}$ the sign is positive for $a=1,7$ and negative for $a=3,5$, since $\zeta^3+\zeta^{-3}=-(\zeta+\zeta^{-1})$. This identifies the three fixed fields. Each is a totally ramified quadratic extension of $K$, with $v_{M_a}(2)=2$ and $v_L|_{M_a}=2v_{M_a}$. Its residue field is $\mathbb F_2$. Equivalently the common extension of $v_2$ with $v_2(2)=1$ gives $v_L=4v_2$ on $L$ and $v_{M_a}=2v_2$ on $M_a$.

| $a$ | $M_a$ | Uniformizer $y$ of $M_a$ | Nontrivial displacement $\bar\sigma(y)-y$ | $i_{Q_a}(\bar\sigma)$ | Lower break $b_a$ |
|---|---|---|---|---|---|
| $5$ | $K(i)$ | $i-1$ | $-2i$ | $2$ | $1$ |
| $7$ | $K(s)$ | $s$ | $-2s$ | $3$ | $2$ |
| $3$ | $K(is)$ | $is$ | $-2is$ | $3$ | $2$ |

For the first row the shifted polynomial is $T^2+2T+2$. In the next two rows the polynomials are $T^2-2$ and $T^2+2$. They are all Eisenstein, so the displayed uniformizers generate the integer rings and the computed differences attain the minima. In each row the lower group is $Q_a$ for $u\le b_a$ and $1$ above $b_a$. For clarity, for a totally ramified quadratic group with break $b$, write
$$
\Phi_b(u)=
\begin{cases}
u,&u\le b,\\
b+(u-b)/2,&u>b,
\end{cases}
\qquad
\Psi_b(v)=
\begin{cases}
v,&v\le b,\\
b+2(v-b),&v>b.
\end{cases}
$$
The quotient functions are $(\varphi_{Q_5},\psi_{Q_5})=(\Phi_1,\Psi_1)$ and $(\varphi_{Q_7},\psi_{Q_7})=(\varphi_{Q_3},\psi_{Q_3})=(\Phi_2,\Psi_2)$. Thus the upper group at $v\le b_a$ is $Q_a$ and above $b_a$ it is $1$. The upper breaks are respectively $1,2,2$.

### Check the cosets and all intervals

In the nonidentity coset modulo $H_5=J$, the two $L$-displacements are $2,2$. Their sum divided by $e(L/M_5)=2$ gives $2$, agreeing with the first row. Modulo $H_7$ the values are $2,4$, and modulo $H_3$ they are $4,2$. Both quotients therefore give $(2+4)/2=3$, as computed in the quadratic fields. By the lower subgroup intersection in (6), $H_5$ has lower break $3$ and $H_7,H_3$ have lower break $1$ in their respective extensions $L/M_a$. Their own functions on those edges are $(\Phi_3,\Psi_3)$ for $H_5$ and $(\Phi_1,\Psi_1)$ for $H_7,H_3$.

For $u\le1$, every lower image is the full quotient, and each relative change $\varphi_{H_a}(u)$ equals $u$. For $1<u\le3$, the lower image is trivial modulo $H_5$ and full modulo $H_7$ or $H_3$. Here $\varphi_{H_5}(u)=u>1$, while $\varphi_{H_7}(u)=\varphi_{H_3}(u)=1+(u-1)/2\le2$. For $u>3$ the lower images are all trivial because parameter for $H_5$ exceeds $3$ and the relative parameters for $H_7,H_3$ exceed $2$. This checks (11), including $u=1,3$. It checks the composition (12) as well. For $u\le1$ both factors act as the identity. For $1<u\le3$, the first edge $H_5$ has slope one and its quotient has slope $1/2$, while each of the other first edges has slope $1/2$ and its quotient has slope one. Beyond $3$ both factors have slope $1/2$ in all three cases, so the composition starts from value $2$ at $3$ with slope $1/4$.

| Upper parameter | Image of $G^v$ modulo $H_5$ | Image modulo $H_7$ | Image modulo $H_3$ |
|---|---|---|---|
| $v\le1$ | $Q_5$ | $Q_7$ | $Q_3$ |
| $1<v\le2$ | $1$ | $Q_7$ | $Q_3$ |
| $v>2$ | $1$ | $1$ | $1$ |

These are exactly the independently computed upper groups in all three quotients. For example, at the lower index $u=3$, the image modulo $H_7$ is still $Q_7$, whereas $(Q_7)_3=1$. At the corresponding upper index $v=2$, the image and $(Q_7)^2$ both equal $Q_7$.

## Notes on the two directions and the source reading

**Subgroups and quotients.** Formula (6) keeps the lower parameter because the same upper integers are tested. The subgroup’s own upper numbering is given by $H^w=H\cap G^{\varphi_G(\psi_H(w))}$. In the biquadratic example, $H_5$ has its own upper break $3$, while $H_5\cap G^v$ dies immediately above $2$. At $v=5/2$ the former group is still $H_5$ and the latter is trivial. For a normal quotient, (11) shifts the lower index and (13) preserves the upper index. Normality identifies the target with a Galois group over the original base.

**Different and breaks.** The different exponent uses the sum over all nonidentity displacements. A break measures the disappearance of a layer at an index, and an upper break also accounts for all previous changes in the group sizes. The computed values $8$ and $1,2$ in the biquadratic field illustrate the distinction. For an unramified extension, $G_0=1$ and both functions are the identity. For a totally ramified tame extension of degree $e>1$, there is only the break $0$, with positive slopes $1/e$ for $\varphi$ and $e$ for $\psi$.

**What the archive uses.** In A2, `HerbrandFunction.lean:409–415` gives the within-extension conversion `upperRamificationGroup_herbrandPhi`. The map between extensions is `map_upperRamificationGroup` in `UpperNumbering.lean:216–221`. Its two inputs are the lower image theorem and the inverse tower formula, backed by the coset sum in `LowerIndexQuotient.lean:55–58` and the polynomial production body in `RamificationLowerIndex.lean:156–229`. The proof here uses the same two divisibilities in classical notation. Its generator construction uses a Hensel lift followed by residue approximation, and its affine and integration arguments use finite step functions.

Under total ramification, `CardMulHerbrandPhiNatCastTotallyRamified.lean:7–29` uses (3) at natural numbers in the form
$$
|G|\,\varphi_G(n)=\sum_{t=0}^{n-1}|G_{t+1}|.
$$
In `ExistsMemUpperRamificationGroupJumpSumNotMem.lean:19–45`, the initial segment where the wild groups escape a proper subgroup $B$ has length $n$. The jump sum divided by $|G|$ is $\varphi_G(n)$. The conversion at line 29 sends that endpoint back to $G_n$ and the proof finds an element outside $B$, using $G_0=G$ if $n=0$. This use occurs within a single extension. The separate quotient consumer `CardLeWildJumpSumTotallyRamified.lean:30–44` uses the map at upper indices $0$ and $1$ to transport the inertia and abelian endpoint information. [Declaration and dependency ledger](../sources/SOURCES.md#upper-ramification-and-herbrand-sources)

This section concerns finite local Galois filtrations. The [cohomological Herbrand quotient](11-the-window-bound-vwin.md#11439-the-herbrand-quotient-of-a-finite-local-extension) counts Tate cohomology groups. The [Herbrand–Ribet background](10-congruence-modules-to-sha.md) concerns eigenspaces of cyclotomic class groups. Local reciprocity and Hasse–Arf lie beyond the scope of this section. [Return to the Chapter 11 local companion entries](11-the-window-bound-vwin.md#11435-norms-of-local-units-in-unramified-extensions)
