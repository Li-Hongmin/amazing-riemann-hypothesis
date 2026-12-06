# Regular sequences, Cohen–Macaulay modules, unmixedness, and regular local rings

**[Lean, read] for all eleven files of `ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/` ($1{,}492$ lines total), the upstream definitions and prime-avoidance/annihilator helpers in `ChainConnInDim.lean`, `Lemmata/GeneralBFactRest/Imports.lean`, and `Lemmata/GeneralBFactSide/Imports.lean`, the pinned Mathlib regular-sequence and associated-prime lemmas cited at `0df444a`, and the three downstream consumers `SaturatedChains/RingKrullDimLocalizationQuotientEqHeight.lean`, `ArakelovGeometry/KleimanNefness/AlgDimA.lean`, and `BirationalGeometry/InterDivSuppAB.lean`. [Paper] for classical attributions and page comparisons. [Community] for the export-closure tally against `rh-lean-verify` `v0.2.1`. [Expository] for the four worked examples and counter-controls, the arbitrary-minimal-basis corollary in Theorem 9(2), and the structural design remarks.**

This Chapter 10 commutative-algebra companion reads `ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/` end to end at level R3 (`[Lean, read]`), establishing the local-ring regular-sequence, unmixedness, prime-localization, and catenary-dimension engine that supplies both the Chapter 10–12 local algebra infrastructure and the multi-projective and mixed-characteristic divisor-dimension formulas behind [§18.7](18-auditing-the-published-layer-case-studies.md#187-arithmetic-hilbertsamuel-through-small-sections). Full per-file SHA-256 digests and declaration mappings are recorded in [Sources](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources).

## 1. Motivation

Whenever an algebraic or arithmetic intersection calculation cuts an irreducible variety or arithmetic scheme $\operatorname{Spec}(R/P)$ by $r$ equations $x_1, \dots, x_r$, Krull's height theorem supplies only a **one-sided inequality**: every minimal prime $\mathfrak q$ over $(x_1, \dots, x_r)$ satisfies $\operatorname{ht}(\mathfrak q) \le r$, and in a Noetherian local ring $(R, \mathfrak m)$ quotienting by $r$ elements of $\mathfrak m$ drops Krull dimension by *at most* $r$,

$$
\dim\bigl(R / (x_1, \dots, x_r)\bigr) \ge \dim R - r.
$$

Three pathologies obstruct turning that inequality into an exact codimension calculus on arbitrary Noetherian local rings:

1. **Embedded associated primes (nilpotent or lower-dimensional fuzz).** Even when $(x_1, \dots, x_r)$ cuts out the expected set-theoretic locus, $R/(x_1, \dots, x_r)$ can acquire *embedded* associated primes $\mathfrak q \supsetneq \mathfrak p$ strictly larger than its minimal primes, creating nonzero elements annihilated by $\mathfrak m$ (a nonzero socle) and blocking any further nonzerodivisor cut.
2. **Equidimensional rings whose hyperplane slices still acquire embedded primes.** Even if $R$ is reduced and equidimensional—so $\operatorname{Ass}_R(R) = \operatorname{Min}(R)$ and all minimal primes have the same co-dimension $\dim(R/\mathfrak p) = \dim R$—slicing $R$ by a single nonzerodivisor $u_1 \in \mathfrak m$ can suddenly create an embedded maximal associated prime $\mathfrak m \in \operatorname{Ass}_R(R/u_1 R)$ when two components meet in codimension $\ge 2$ (Hartshorne's two planes meeting at a point, Example 3 below).
3. **Failure of catenarity and prime-height additivity.** In a general Noetherian domain (Nagata 1956), two saturated prime chains between $\mathfrak p \subseteq \mathfrak q$ can have different lengths, and $\operatorname{ht}(P) + \dim(R/P)$ can be strictly smaller than $\dim R$. Yet in Kleiman's nefness criterion (`ArakelovGeometry/KleimanNefness/AlgDimA.lean`) and in mixed-characteristic divisor intersections on $\mathbb Z[y_1, \dots, y_m]/P$ (`BirationalGeometry/InterDivSuppAB.lean`, feeding the arithmetic Hilbert–Samuel cone of [§18.7](18-auditing-the-published-layer-case-studies.md#187-arithmetic-hilbertsamuel-through-small-sections)), cutting a horizontal prime $P$ by a rational prime $\ell$ or a section $s \notin P$ must drop Krull dimension by *exact* $1$, which requires the catenary identity $\operatorname{ht}(\mathfrak q) = \operatorname{ht}(\mathfrak p) + \operatorname{ht}(\mathfrak q/\mathfrak p)$ across prime localizations.

The **Cohen–Macaulay** condition resolves all three obstructions simultaneously. On a finitely generated nonzero module $M$ over a Noetherian local ring $(R, \mathfrak m)$, one compares two invariants:

- the **algebraic** invariant $\operatorname{depth}_R(M)$, measuring how many successive nonzerodivisors $x_1, \dots, x_n \in \mathfrak m$ one can divide out while keeping $M/(x_1, \dots, x_n)M \ne 0$; and
- the **topological** invariant $\dim_R(M) = \dim\bigl(\operatorname{Supp}_R(M)\bigr) = \dim\bigl(R/\operatorname{Ann}_R(M)\bigr)$, measuring the longest chain of prime ideals in $\operatorname{Supp}_R(M)$.

Each regular step forces associated primes strictly upward ($\mathfrak p \subsetneq \mathfrak q$), so every $\mathfrak p \in \operatorname{Ass}_R(M)$ satisfies $\operatorname{depth}_R(M) \le \dim(R/\mathfrak p) \le \dim_R(M)$. When $\operatorname{depth}_R(M) = \dim_R(M)$, the inequality collapses to an equality across all associated primes:

$$
\operatorname{depth}_R(M) = \dim(R/\mathfrak p) = \dim_R(M) \qquad \forall\, \mathfrak p \in \operatorname{Ass}_R(M).
$$

No associated prime can strictly contain another prime of $\operatorname{Supp}_R(M)$, so $\operatorname{Ass}_R(M) = \operatorname{Min}(\operatorname{Ann}_R M)$ (**Macaulay's unmixedness theorem**). Quotienting by any $M$-regular sequence preserves both $\operatorname{depth} = \dim$ and unmixedness; greedy prime avoidance inside any prime ideal $P$ constructs an $R$-regular sequence in $P$ of full length $\operatorname{ht}(P)$; flatness pushes that sequence into $R_P$ to prove that **localization at every prime preserves the Cohen–Macaulay property**; and minimal-prime membership over that sequence yields $\operatorname{ht}(P) + \dim(R/P) = \dim R$. Finally, on any **regular local ring** $(R, \mathfrak m)$ (the local ring of a smooth point, or of $\mathbb Z[y_1, \dots, y_m]$ at a prime ideal), a minimal generating set of $\mathfrak m$ of cardinality $d = \dim_\kappa(\mathfrak m/\mathfrak m^2) = \dim R$ is itself an $R$-regular sequence, placing every regular local ring inside the Cohen–Macaulay world. [Macaulay 1916; Cohen 1946; Kaplansky 1974, Ch. 3; Matsumura 1989, §§16–17, §19; Bruns–Herzog 1998, §§1.1–1.2, §§2.1–2.2](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)

Standard modern textbooks ([Matsumura 1989, Theorem 16.6, pp. 127–128; Bruns–Herzog 1998, Theorem 1.2.5, p. 10; Stacks Project, Tag 00LW](https://stacks.math.columbia.edu/tag/00LW)) prove well-definedness and quotient descent of depth via Rees's homological theorem $\operatorname{depth}_R(M) = \min\{i : \operatorname{Ext}_R^i(R/\mathfrak m, M) \ne 0\}$ or Grothendieck's local cohomology $H_{\mathfrak m}^i(M)$. Following Irving Kaplansky's non-homological presentation of the 1957 Northcott–Rees argument ([Northcott–Rees 1957, pp. 367–374; Kaplansky 1974, Theorem 121, pp. 87–89](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)), the Lean archive avoids derived functors and Koszul complexes altogether by phrasing depth bounds through a list-length existence predicate `ModDepthGE R M n` (Remark 1 in §8).

---

## 2. Worked Examples and Counter-Controls [Expository]

Before developing the general theorems, we verify every invariant from scratch—primary decomposition, prime spectrum, Krull dimension, associated primes, cotangent space, and regular sequences—on three local power-series rings over an arbitrary field $k$ (of any characteristic) and one non-local polynomial ring. All graded Hilbert series, socle kernels, and ideal intersections below are independently checked over both $\mathbb Q$ and $\mathbb F_2$ by the exact rational/modular script `scripts/cm_examples_calc.py` in the companion run record.

### Example 1. Embedded prime kills depth: $R_1 = k[[x, y]] / (x^2, xy)$ is not Cohen–Macaulay

Let $S = k[[x, y]]$, a two-dimensional Noetherian local ring with maximal ideal $\mathfrak n = (x, y)$, and set

$$
I_1 = (x^2, xy) \subseteq S, \qquad R_1 = S / I_1, \qquad \mathfrak m_1 = (\bar x, \bar y) \subseteq R_1.
$$

Geometrically, $\operatorname{Spec}(R_1)$ is the $y$-axis $\{x = 0\}$ carrying a nilpotent "fat point" at the origin $(0, 0)$.

1. **Primary decomposition and canonical normal form.** We claim $I_1 = (x) \cap (x^2, y)$ in $S$. Since $x^2, xy \in (x)$ and $x^2, xy \in (x^2, y)$, we have $I_1 \subseteq (x) \cap (x^2, y)$. Conversely, let $f \in (x) \cap (x^2, y)$. Because $f \in (x)$, write $f(x, y) = x g(x, y)$ with $g \in k[[x, y]]$, and expand $g(x, y) = c + x g_1(x, y) + y g_2(x, y)$ with $c \in k$. Then

   $$
   f = c x + x^2 g_1 + x y g_2 \in (x^2, y) \implies c x \in (x^2, y).
   $$

   Every series in $(x^2, y)$ has coefficient $0$ at the monomial $x^1 y^0$, so $c = 0$ and $f = x^2 g_1 + x y g_2 \in I_1$. By the same expansion, every element of $S$ is congruent modulo $I_1$ to a **unique** representative of the form

   $$
   c_1 x + h(y), \qquad c_1 \in k,\quad h(y) = \sum_{j=0}^\infty b_j y^j \in k[[y]].
   $$

   Indeed, every monomial $x^a y^b$ with $a \ge 2$ or $(a \ge 1, b \ge 1)$ lies in $(x^2, xy)$, while if $c_1 x + h(y) = x^2 u + xy v$ in $k[[x, y]]$, setting $x = 0$ gives $h(y) = 0$ and comparing the $x^1 y^0$ coefficient gives $c_1 = 0$. The graded Hilbert function $H_{R_1}(d) = \dim_k(\mathfrak m_1^d / \mathfrak m_1^{d+1})$ is therefore $(1, 2, 1, 1, 1, \dots)$, with $\dim_k(\mathfrak m_1 / \mathfrak m_1^2) = 2$.
2. **Prime spectrum, minimal primes, and Krull dimension.** In $R_1$, $\bar x^2 = \overline{x^2} = 0$, so $\bar x$ belongs to every prime ideal $\mathfrak p \subseteq R_1$. Under the canonical isomorphism $R_1 / (\bar x) \cong k[[x, y]] / (x) \cong k[[y]]$, prime ideals of $R_1$ correspond order-isomorphically to prime ideals of the discrete valuation ring $k[[y]]$, which are $(0)$ and $(y)$. Lifting back to $R_1$ yields the entire prime spectrum

   $$
   \operatorname{Spec}(R_1) = \bigl\{\mathfrak p_0 = (\bar x),\; \mathfrak m_1 = (\bar x, \bar y)\bigr\}, \qquad \mathfrak p_0 \subsetneq \mathfrak m_1.
   $$

   Hence $\operatorname{Min}(R_1) = \{\mathfrak p_0\}$ and the unique maximal strict chain $\mathfrak p_0 \subsetneq \mathfrak m_1$ has length $1$, so $\dim R_1 = 1$.
3. **Associated primes from definition.** Recall $\mathfrak p \in \operatorname{Ass}_{R_1}(R_1)$ iff $\mathfrak p$ is prime and $\mathfrak p = \operatorname{Ann}_{R_1}(m)$ for some $m \in R_1$.
   - *At $m = \bar y \ne 0$:* Clearly $\bar x \cdot \bar y = \overline{xy} = 0$, so $(\bar x) \subseteq \operatorname{Ann}_{R_1}(\bar y)$. Conversely, if $\overline{c_1 x + h(y)} \cdot \bar y = \overline{y h(y)} = 0$ in $R_1$, uniqueness of the normal form forces $y h(y) = 0$ in $k[[y]]$, hence $h(y) = 0$, so $\overline{c_1 x + h(y)} = c_1 \bar x \in (\bar x)$. Thus $\operatorname{Ann}_{R_1}(\bar y) = \mathfrak p_0$.
   - *At $m = \bar x \ne 0$:* Since $1 \cdot x + 0$ has $c_1 = 1 \ne 0$, $\bar x \ne 0$ in $R_1$. Yet $\bar x \cdot \bar x = \overline{x^2} = 0$ and $\bar y \cdot \bar x = \overline{xy} = 0$, so $\mathfrak m_1 \subseteq \operatorname{Ann}_{R_1}(\bar x) \subsetneq R_1$ (as $1 \cdot \bar x = \bar x \ne 0$). Maximality of $\mathfrak m_1$ gives $\operatorname{Ann}_{R_1}(\bar x) = \mathfrak m_1$.

   Since $\operatorname{Spec}(R_1)$ has only two primes and both occur as point annihilators,

   $$
   \operatorname{Ass}_{R_1}(R_1) = \{\mathfrak p_0,\, \mathfrak m_1\} \supsetneq \{\mathfrak p_0\} = \operatorname{Min}(R_1),
   $$

   and $\mathfrak m_1$ is an **embedded associated prime**.
4. **Depth and failure of `IsCM`.** Every element $r \in \mathfrak m_1 = (\bar x, \bar y)$ satisfies $r \cdot \bar x = 0$ with $\bar x \ne 0$, so $\mathfrak m_1$ contains *no* $R_1$-regular element. Thus `DepthGE R₁ 0` holds (witnessed by the empty list `[]`, since $0 \cdot R_1 \ne R_1$) whereas `DepthGE R₁ 1` is false:

   $$
   \operatorname{depth}(R_1) = 0 < 1 = \dim(R_1),
   $$

   so $R_1$ is **not Cohen–Macaulay** (violating Theorem 5(2) via $\mathfrak m_1 \in \operatorname{Ass}(R_1) \setminus \operatorname{Min}(R_1)$). By contrast, localizing at the minimal prime $\mathfrak p_0 = (\bar x)$ inverts $\bar y$, killing the nilpotent class via $\bar x = \bar y^{-1}(\overline{xy}) = 0$ and yielding $(R_1)_{\mathfrak p_0} \cong k((y))$, a field ($\operatorname{depth} = \dim = 0$, Cohen–Macaulay).

### Example 2. Singular yet Cohen–Macaulay: the quadratic cone $R_2 = k[[x, y, z]] / (xy - z^2)$

Let $S = k[[x, y, z]]$ with maximal ideal $\mathfrak n = (x, y, z)$, and set

$$
f = xy - z^2 \in \mathfrak n^2, \qquad R_2 = S / (f), \qquad \mathfrak m_2 = (\bar x, \bar y, \bar z) \subseteq R_2.
$$

1. **Canonical normal form and integral domain property (arbitrary characteristic).** Using $z^2 \equiv xy \pmod f$, every power $z^{2k}$ rewrites as $(xy)^k + (z^{2k} - (xy)^k)$, where $z^{2k} - (xy)^k = (z^2 - xy)\sum_{j=0}^{k-1} z^{2j}(xy)^{k-1-j} \in \mathfrak n^{2k-2} f$. For any $F(x, y, z) = \sum_{a,b,c \ge 0} \alpha_{a,b,c} x^a y^b z^c \in S$, each bidegree $(p, q)$ receives contributions only from $0 \le k \le \min(p, q)$, so $F$ converges $\mathfrak n$-adically modulo $(f)$ to a **unique** normal form

   $$
   F \equiv A(x, y) + z B(x, y) \pmod{xy - z^2}, \qquad A, B \in k[[x, y]]
   $$

   (uniqueness holds because if $A(x, y) + z B(x, y) = (xy - z^2) H(x, y, z)$, comparing homogeneous pieces of total degree $d$ gives $A_d(x, y) + z B_{d-1}(x, y) = (xy - z^2) H_{d-2}(x, y, z)$; if $H_{d-2} \ne 0$, writing $H_{d-2}(x, y, z) = \sum_{k=0}^m h_k(x, y) z^k$ with $h_m(x, y) \ne 0$ produces the term $-h_m(x, y) z^{m+2} \ne 0$ of $z$-degree $m + 2 \ge 2$ on the right, whereas the left-hand side has $z$-degree at most $1$). Now suppose

   $$
   \bigl(A + z B\bigr)\bigl(C + z D\bigr) \equiv (AC + xy BD) + z(AD + BC) \equiv 0 \pmod{xy - z^2}
   $$

   with $A, B, C, D \in k[[x, y]]$. By uniqueness of normal form, $AC + xy BD = 0$ and $AD + BC = 0$ inside the integral domain $k[[x, y]]$. If $B = 0$, then $AC = 0$ and $AD = 0$: either $A = 0$ (first factor zero) or $C = D = 0$ (second factor zero). Similarly if $D = 0$. If $B \ne 0$ and $D \ne 0$, then $AD = -BC$ gives $C B = -A D$; multiplying $AC + xy BD = 0$ by $B$ yields $-A^2 D + xy B^2 D = 0$, hence $A^2 = xy B^2$ in $k[[x, y]]$ (since $D \ne 0$). Taking $x$-adic valuations $v_x : k[[x, y]] \setminus \{0\} \to \mathbb N$ gives $2 v_x(A) = 1 + 2 v_x(B)$, an even integer equal to an odd integer—impossible! Thus **$R_2$ is an integral domain** over every field $k$ (including $\operatorname{char} k = 2$).
2. **Explicit $R_2$-regular sequence of length $2$, Krull dimension, and `IsCM R₂`.** Check the sequence $[\bar x, \bar y]$ in $\mathfrak m_2$ directly by definition:
   - *Step 1 ($\bar x$ is $R_2$-regular):* Since $R_2$ is a domain and $\bar x \ne 0$ (normal form $x + z \cdot 0 \ne 0$), multiplication by $\bar x$ on $R_2$ is injective.
   - *Step 2 ($\bar y$ is regular on $R_2 / \bar x R_2$):* We have

     $$
     R_2 / \bar x R_2 \cong k[[x, y, z]] / (x, xy - z^2) = k[[x, y, z]] / (x, z^2) \cong k[[y]][z] / (z^2).
     $$

     Every element of $k[[y]][z]/(z^2)$ has unique form $u(y) + z v(y)$ with $u, v \in k[[y]]$, and $\bar y(u(y) + z v(y)) = y u(y) + z y v(y) = 0 \implies y u(y) = y v(y) = 0 \implies u = v = 0$. Thus $\bar y$ is a nonzerodivisor on $R_2 / \bar x R_2$.
   - *Step 3 (Nontrivial Artinian quotient):*

     $$
     R_2 / (\bar x, \bar y) R_2 \cong k[[x, y, z]] / (x, y, z^2) \cong k[z] / (z^2) \ne 0,
     $$

     which is an Artinian local ring of $k$-dimension $2$ and unique prime ideal $(\bar z)$ ($\dim(k[z]/(z^2)) = 0$).

   Therefore $[\bar x, \bar y]$ satisfies `IsRegular R₂ [x̄, ȳ]`, proving `DepthGE R₂ 2`. Because quotienting by each regular element in $\mathfrak m_2$ drops Krull dimension by exact $1$ (Lemma 4 / `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular`), $\dim R_2 = \dim(R_2 / (\bar x, \bar y)R_2) + 2 = 0 + 2 = 2$. (Equivalently, $[\bar z, \bar x + \bar y]$ is a second maximal $R_2$-regular sequence, passing through the one-dimensional reduced nodal curve $R_2/(\bar z) \cong k[[x, y]]/(xy)$ to $k[[x, y]]/(xy, x + y) \cong k[x]/(x^2)$.) Hence $\operatorname{depth}(R_2) = \dim(R_2) = 2$: **$R_2$ is Cohen–Macaulay**.
3. **Why $R_2$ is NOT a regular local ring.** Because $xy - z^2 \in \mathfrak n^2$, we have $\mathfrak m_2^2 = (\mathfrak n^2 + (xy - z^2))/(xy - z^2) = \mathfrak n^2 / (xy - z^2)$, so the cotangent $k$-vector space is

   $$
   \mathfrak m_2 / \mathfrak m_2^2 \cong \mathfrak n / \mathfrak n^2 = k \bar x \oplus k \bar y \oplus k \bar z,
   $$

   of dimension $\mu_{R_2}(\mathfrak m_2) = \dim_k(\mathfrak m_2 / \mathfrak m_2^2) = 3 > 2 = \dim R_2$ (with graded Hilbert function $H_{R_2}(d) = \binom{d+2}{2} - \binom{d}{2} = 2d + 1$ and length $\ell(R_2/\mathfrak m_2^D) = D^2$, multiplicity $2 > 1$). Thus `IsRegularLocalRing R₂` fails: the inclusion $\{\text{regular local rings}\} \subsetneq \{\text{Cohen–Macaulay local domains}\}$ is strict.

### Example 3. Hartshorne's two planes meeting at a point: $R_3 = k[[x, y, z, w]] / \bigl((x, y) \cap (z, w)\bigr)$

Let $S = k[[x, y, z, w]]$ with maximal ideal $\mathfrak n = (x, y, z, w)$, and set $P_1 = (x, y)$, $P_2 = (z, w)$, and

$$
I_3 = P_1 \cap P_2 \subseteq S, \qquad R_3 = S / I_3, \qquad \mathfrak m_3 = (\bar x, \bar y, \bar z, \bar w) \subseteq R_3.
$$

Geometrically, $\operatorname{Spec}(R_3)$ is the union of two planes $\{x = y = 0\}$ and $\{z = w = 0\}$ in four-space meeting transversely at the single point $(0, 0, 0, 0)$. [Hartshorne 1962, p. 506](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)

1. **Explicit generators and canonical normal form.** We prove $I_3 = (xz, xw, yz, yw)$. Clearly each product $xz, xw, yz, yw$ belongs to $(x, y) \cap (z, w)$. Conversely, write any $F \in S$ by grouping its monomials $x^a y^b z^c w^d$ into four disjoint blocks: constant term $c_0 \in k$, pure $(x, y)$-terms $A(x, y) \in (x, y)k[[x, y]]$ ($a + b \ge 1$, $c = d = 0$), pure $(z, w)$-terms $B(z, w) \in (z, w)k[[z, w]]$ ($a = b = 0$, $c + d \ge 1$), and mixed terms ($a + b \ge 1$ and $c + d \ge 1$). Every mixed monomial has either $a \ge 1$ or $b \ge 1$, and either $c \ge 1$ or $d \ge 1$, hence is divisible by one of $xz, xw, yz, yw$. Thus

   $$
   F \equiv c_0 + A(x, y) + B(z, w) \pmod{(xz, xw, yz, yw)}.
   $$

   If $F \in P_1 \cap P_2$, setting $x = y = 0$ kills $P_1$ and $A(x, y)$, forcing $c_0 + B(z, w) = 0$, whence $c_0 = 0$ and $B = 0$; setting $z = w = 0$ kills $P_2$, forcing $A(x, y) = 0$. Therefore $I_3 = (xz, xw, yz, yw)$, and every element of $R_3$ has a **unique** representative $c_0 + A(x, y) + B(z, w)$ (since every series in $I_3$ consists purely of mixed monomials). The graded Hilbert function of $R_3$ is $H_{R_3}(0) = 1$ and $H_{R_3}(d) = (d + 1) + (d + 1) = 2d + 2$ for $d \ge 1$, i.e. $(1, 4, 6, 8, \dots)$.
2. **Reducedness, equidimensionality ($\dim R_3 = 2$), and unmixedness ($\operatorname{Ass}(R_3) = \operatorname{Min}(R_3)$).** Set $\mathfrak p_1 = P_1 / I_3 = (\bar x, \bar y)$ and $\mathfrak p_2 = P_2 / I_3 = (\bar z, \bar w)$. Because $R_3 / \mathfrak p_1 \cong S / P_1 \cong k[[z, w]]$ and $R_3 / \mathfrak p_2 \cong S / P_2 \cong k[[x, y]]$ are two-dimensional regular local domains, $\mathfrak p_1$ and $\mathfrak p_2$ are prime ideals with

   $$
   \dim(R_3 / \mathfrak p_1) = \dim(R_3 / \mathfrak p_2) = 2.
   $$

   Since $\mathfrak p_1 \cap \mathfrak p_2 = (P_1 \cap P_2)/I_3 = (0)$, $R_3$ is **reduced** and embeds via $r \mapsto (r \bmod \mathfrak p_1,\, r \bmod \mathfrak p_2)$ into $k[[z, w]] \oplus k[[x, y]]$. Every prime $\mathfrak q$ of $R_3$ satisfies $\mathfrak p_1 \mathfrak p_2 \subseteq \mathfrak p_1 \cap \mathfrak p_2 = (0) \subseteq \mathfrak q$, so $\mathfrak p_1 \subseteq \mathfrak q$ or $\mathfrak p_2 \subseteq \mathfrak q$; neither contains the other ($\bar x \in \mathfrak p_1 \setminus \mathfrak p_2$, $\bar z \in \mathfrak p_2 \setminus \mathfrak p_1$). Thus $\operatorname{Min}(R_3) = \{\mathfrak p_1, \mathfrak p_2\}$ and

   $$
   \dim R_3 = \max\bigl\{\dim(R_3 / \mathfrak p_1),\, \dim(R_3 / \mathfrak p_2)\bigr\} = \max\{2, 2\} = 2:
   $$

   $R_3$ is **equidimensional of dimension $2$**. Moreover, from the $R_3$-linear injection $R_3 \hookrightarrow k[[z, w]] \oplus k[[x, y]]$, any nonzero $m \in R_3$ has nonzero components in one or both domains, so $\operatorname{Ann}_{R_3}(m)$ is $\mathfrak p_1$ (e.g. $m = \bar z$), $\mathfrak p_2$ (e.g. $m = \bar x$), or $\mathfrak p_1 \cap \mathfrak p_2 = (0)$ (not prime, e.g. $m = \bar x + \bar z$). Hence

   $$
   \operatorname{Ass}_{R_3}(R_3) = \{\mathfrak p_1, \mathfrak p_2\} = \operatorname{Min}(R_3):
   $$

   $R_3$ itself has **no embedded associated primes**!
3. **Why $\operatorname{depth}(R_3) = 1 < 2 = \dim(R_3)$, and how `exch_socle` locks the obstruction.**
   - *`DepthGE R₃ 1` holds:* Take $u_1 = \bar x + \bar z \in \mathfrak m_3$. Multiplying any normal form $c_0 + A(x, y) + B(z, w)$ by $x + z$ modulo $I_3$ kills the mixed products $z A(x, y)$ and $x B(z, w)$, leaving

     $$
     \bigl(c_0 + A(x, y) + B(z, w)\bigr)(x + z) \equiv x\bigl(c_0 + A(x, y)\bigr) + z\bigl(c_0 + B(z, w)\bigr) \pmod{I_3}.
     $$

     By uniqueness of normal form, this vanishes iff $x(c_0 + A) = 0$ in $k[[x, y]]$ and $z(c_0 + B) = 0$ in $k[[z, w]]$, forcing $c_0 + A = 0$ and $c_0 + B = 0$, hence $c_0 = 0, A = 0, B = 0$. Thus $u_1 = \bar x + \bar z$ is $R_3$-regular, witnessing `DepthGE R₃ 1`.
   - *Slicing by $u_1$ creates an embedded prime at $\mathfrak m_3$:* Consider the class $[\bar x]$ in $R_3 / u_1 R_3$. First, $[\bar x] \ne 0$, i.e. $\bar x \notin u_1 R_3$: if $x \equiv x(c_0 + A) + z(c_0 + B) \pmod{I_3}$, matching pure $(x, y)$-terms forces $c_0 + A = 1$ ($c_0 = 1, A = 0$), while matching pure $(z, w)$-terms forces $z(1 + B(z, w)) = 0$, impossible since $1 + B(0, 0) = 1 \ne 0$. Second, every generator of $\mathfrak m_3$ annihilates $[\bar x]$ in $R_3 / u_1 R_3$:

     $$
     \bar x \cdot \bar x = \bar x(\bar x + \bar z) - \overline{xz} = \bar x u_1 \in u_1 R_3, \qquad
     \bar y \cdot \bar x = \bar y(\bar x + \bar z) - \overline{yz} = \bar y u_1 \in u_1 R_3,
     $$

     $$
     \bar z \cdot \bar x = \overline{xz} = 0 \in u_1 R_3, \qquad
     \bar w \cdot \bar x = \overline{xw} = 0 \in u_1 R_3.
     $$

     Consequently $\operatorname{Ann}_{R_3}([\bar x] \in R_3 / u_1 R_3) = \mathfrak m_3$, so **$\mathfrak m_3 \in \operatorname{Ass}_{R_3}(R_3 / u_1 R_3)$**! (In the graded Hilbert function $H_{R_3/(u_1)} = (1, 3, 2, 2, 2, \dots)$, this shows up as the extra degree-$1$ class $[\bar x] = -[\bar z]$ that dies completely in degree $2$.) No element of $\mathfrak m_3$ can be regular on $R_3 / u_1 R_3$.
   - *Independence of the first element (`¬ DepthGE R₃ 2`):* Could a *different* choice of first regular element $v_1 \in \mathfrak m_3$ extend to a regular sequence $[v_1, v_2]$ of length $2$? No! By Lemma 3 (`max_not_mem_ass_swap`, `ExistsIsRegularAppendOfModDepthGE.lean:74–90`), if $[v_1, v_2]$ were $R_3$-regular in $\mathfrak m_3$, the socle-exchange lemma `exch_socle` would transport the nonzero socle witness $a = \bar x \notin u_1 R_3$ of $R_3 / u_1 R_3$ along $v_1 a = u_1 b$ to a nonzero socle witness $b \notin v_1 R_3$ killed by $\mathfrak m_3$ in $R_3 / v_1 R_3$, contradicting $(R_3 / v_1 R_3)$-regularity of $v_2 \in \mathfrak m_3$. (Explicitly, for $v_1 = \bar y + \bar w$, we have $v_1 \bar x = \overline{yx} + \overline{wx} = \overline{xy} = (\bar x + \bar z)\bar y = u_1 \bar y$, producing the exact socle witness $b = \bar y \notin v_1 R_3$ of $R_3 / v_1 R_3$!) Therefore `¬ DepthGE R₃ 2`, $\operatorname{depth}(R_3) = 1 < 2 = \dim(R_3)$, and **$R_3$ is not Cohen–Macaulay**—even though $R_3$ is reduced, equidimensional, unmixed at level $0$, and its localization $(R_3)_{\mathfrak q}$ at *every* non-maximal prime $\mathfrak q \subsetneq \mathfrak m_3$ is regular local (inverting $\bar x$ or $\bar y$ kills $\mathfrak p_2$ and localizes $k[[x, y]]$; inverting $\bar z$ or $\bar w$ kills $\mathfrak p_1$ and localizes $k[[z, w]]$). Notice also that $\operatorname{Spec}(R_3) \setminus \{\mathfrak m_3\}$ disconnects into two disjoint punctured planes, illustrating Hartshorne's theorem that a Cohen–Macaulay local ring of dimension $\ge 2$ has connected punctured spectrum.

### Example 4. Non-local failure of permutation stability in $A = k[x, y, z]$

In the non-local polynomial ring $A = k[x, y, z]$, consider the list $[x,\, y(1 - x),\, z(1 - x)]$ ([Stacks Project, Example 10.68.2, Tag 00LG](https://stacks.math.columbia.edu/tag/00LG); [Bruns–Herzog 1998, Ex. 1.1.13, p. 7](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)):

- $x \ne 0$ is a nonzerodivisor on the domain $A$;
- $A / (x) \cong k[y, z]$, where $\overline{y(1 - x)} = y \ne 0$ is a nonzerodivisor;
- $A / \bigl(x, y(1 - x)\bigr) = A / (x, y) \cong k[z]$, where $\overline{z(1 - x)} = z \ne 0$ is a nonzerodivisor; and
- $A / \bigl(x, y(1 - x), z(1 - x)\bigr) = A / (x, y, z) \cong k \ne 0$.

Thus $[x,\, y(1 - x),\, z(1 - x)]$ is $A$-regular. Now permute it to $[y(1 - x),\, z(1 - x),\, x]$:

- $y(1 - x) \ne 0$ is regular on $A$;
- in $A / \bigl(y(1 - x)\bigr)$, the class $\bar y$ is **nonzero** (every nonzero multiple $g \cdot y(1 - x)$ has $x$-degree $\ge 1$, whereas $y$ has $x$-degree $0$), yet

  $$
  \bar y \cdot \overline{z(1 - x)} = \overline{z \cdot y(1 - x)} = 0 \quad \text{in } A / \bigl(y(1 - x)\bigr)!
  $$

So $z(1 - x)$ is a zero-divisor on $A / \bigl(y(1 - x)\bigr)$, and $[y(1 - x),\, z(1 - x),\, x]$ is **not** $A$-regular. What went wrong? The elements $x$ and $1 - x$ are comaximal ($x + (1 - x) = 1$), so no single maximal ideal contains both $x$ and the associated prime $(1 - x) \in \operatorname{Ass}_A\bigl(A/(y(1 - x), z(1 - x))\bigr)$. Requiring $(R, \mathfrak m)$ to be local with all sequence entries in $\mathfrak m = \operatorname{Jac}(R)$ rules out this escape to infinity via Nakayama's lemma (Lemma 2).

---

## 3. Definitions: Regular Sequences, `ModDepthGE`, and Cohen–Macaulay Modules [Lean, read]

Throughout, all rings are commutative with identity $1$. For a local ring $R$ (`[IsLocalRing R]`), write $\mathfrak m = \text{IsLocalRing.maximalIdeal } R$ for its unique maximal ideal and $\kappa = R / \mathfrak m$ (`ResidueField R`) for its residue field.

### Definition 1 (Regular elements, regular sequences, associated primes, and support dimension) [Lean, read]

Let $R$ be a commutative ring and $M$ an $R$-module (`[AddCommGroup M] [Module R M]`).

1. **$M$-regular elements and scalar-multiple quotients.** An element $x \in R$ is *$M$-regular* (or a *nonzerodivisor on $M$*, Mathlib `IsSMulRegular M x`, `Algebra/Regular/SMul.lean`) if scalar multiplication $m \mapsto x \cdot m$ is injective on $M$; when $M$ is an $R$-module, $x \cdot m_1 = x \cdot m_2 \iff x \cdot (m_1 - m_2) = 0$, so `IsSMulRegular M x` is equivalent to $\ker(m \mapsto x \cdot m) = 0$ (`isSMulRegular_iff_ker_lsmul_eq_bot`, `Mathlib/RingTheory/Regular/IsSMulRegular.lean:130–132`). On $M = R$, `x ∈ nonZeroDivisors R` implies `IsSMulRegular R x` (`isSMulRegular_of_mem_nonZeroDivisors'`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:22–28`). Mathlib writes `QuotSMulTop x M` for the quotient $R$-module $M / (x \cdot \top) = M / xM$; for $M = R$, $(x \cdot \top : \text{Submodule } R\ R) = \text{Ideal.span } \{x\}$, giving the $R$-linear equivalence `QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x}` (`quotSMulTopEquivQuot'`, `:30–32`).
2. **Weakly regular and regular sequences.** For a finite list `rs : List R` $= [x_1, \dots, x_n]$, write `Ideal.ofList rs` for the ideal $(x_1, \dots, x_n)$ generated by its entries. In `Mathlib/RingTheory/Regular/RegularSequence.lean:135–149, 179–196`:
   - `RingTheory.Sequence.IsWeaklyRegular M rs` is defined inductively on `rs`: the empty list `[]` is always weakly $M$-regular, and `x :: rs'` is weakly $M$-regular iff `IsSMulRegular M x` and `IsWeaklyRegular (QuotSMulTop x M) rs'` (`isWeaklyRegular_cons_iff`). Equivalently, $x_i$ is regular on $M / (x_1, \dots, x_{i-1})M$ for every $1 \le i \le n$.
   - `RingTheory.Sequence.IsRegular M rs` extends `IsWeaklyRegular M rs` with the **nondegeneracy clause** `top_ne_smul`:

     $$
     (\text{Ideal.ofList } rs) \cdot (\top : \text{Submodule } R\ M) \ne \top, \qquad \text{i.e., } M / (x_1, \dots, x_n)M \ne 0.
     $$

     In particular, `IsRegular M []` holds if and only if $M$ is nontrivial ($M \ne 0$), and any `IsRegular M rs` implies `Nontrivial M` (`IsRegular.nontrivial`, `RegularSequence.lean:498`). Recursive unfolding satisfies `IsRegular M (x :: rs') ↔ IsSMulRegular M x ∧ IsRegular (QuotSMulTop x M) rs'` whenever $rs' \ne []$, or when $rs' = []$ and $M / xM \ne 0$ (`isRegular_cons_iff`, `RegularSequence.lean:411`); if $M \ne 0$ is finitely generated over a local ring $(R, \mathfrak m)$ and $x \in \mathfrak m$, Nakayama's lemma automatically ensures $M / xM \ne 0$ (`nontrivial_quotSMulTop_of_mem_maximalIdeal`, `RegularSequence.lean:677`).
3. **Associated primes and support dimension.** A prime ideal $\mathfrak p \subseteq R$ belongs to `associatedPrimes R M` (written $\operatorname{Ass}_R(M)$, `Mathlib/RingTheory/Ideal/AssociatedPrime/Basic.lean:44–54`) iff $\mathfrak p$ is prime and $\mathfrak p = \operatorname{Ann}_R(m) = \{r \in R : r \cdot m = 0\}$ (`(⊥ : Submodule R M).colon {m}`) for some $m \in M$ (necessarily $m \ne 0$ since $\mathfrak p \ne R$). The *support* `Module.support R M` $\subseteq \operatorname{Spec}(R)$ consists of those primes $\mathfrak p$ with $M_{\mathfrak p} \ne 0$, and `Module.supportDim R M : WithBot ℕ∞` is the Krull dimension of `Module.support R M` (`Mathlib/RingTheory/Support.lean`). When $M$ is finitely generated, $\operatorname{Supp}_R(M) = V(\operatorname{Ann}_R M)$ (`Module.mem_support_iff_of_finite`) and

   $$
   \operatorname{supportDim}_R(M) = \operatorname{ringKrullDim}\bigl(R / \operatorname{Ann}_R(M)\bigr)
   $$

   (`Module.supportDim_eq_ringKrullDim_quotient_annihilator`), with $\operatorname{supportDim}_R(R) = \operatorname{ringKrullDim}(R)$ (`Module.supportDim_self_eq_ringKrullDim`); note $\operatorname{supportDim}_R(0) = \bot$ (`-∞`).

### Definition 2 (`DepthGE`, `ModDepthGE`, `IsCM`, `IsCMMod`, and regular local rings) [Lean, read]

Let $(R, \mathfrak m)$ be a local ring and $M$ an $R$-module (`ChainConnInDim.lean:27–32`, `CohenMacaulay/ModDepthGE.lean:7–13`, and `Mathlib/RingTheory/RegularLocalRing/Defs.lean:51–60`).

1. **Module and ring depth predicates.** For $n \in \mathbb N$, define

   $$
   \operatorname{ModDepthGE}(R, M, n) \;:\Longleftrightarrow\;
   \exists\, rs : \operatorname{List} R,\;
   rs.\text{length} = n \;\wedge\; (\forall r \in rs,\, r \in \mathfrak m) \;\wedge\; \operatorname{IsRegular}_M(rs),
   $$

   and for the ring itself as an $R$-module, $\operatorname{DepthGE}(R, n) :\Longleftrightarrow \operatorname{ModDepthGE}(R, R, n)$ (`ChainConnInDim.lean:27–28`). Notice that $\operatorname{ModDepthGE}(R, M, 0)$ holds iff $M \ne 0$ (witnessed by $rs = []$).
2. **Cohen–Macaulay modules and local rings.** Define

   $$
   \operatorname{IsCMMod}(R, M) \;:\Longleftrightarrow\;
   \operatorname{IsNoetherianRing}(R) \;\wedge\; \operatorname{Module.Finite}(R, M) \;\wedge\;
   \exists\, n \in \mathbb N,\; \operatorname{supportDim}_R(M) = n \;\wedge\; \operatorname{ModDepthGE}(R, M, n),
   $$

   and

   $$
   \operatorname{IsCM}(R) \;:\Longleftrightarrow\;
   \operatorname{IsNoetherianRing}(R) \;\wedge\;
   \exists\, n \in \mathbb N,\; \operatorname{ringKrullDim}(R) = n \;\wedge\; \operatorname{DepthGE}(R, n).
   $$

   Note that requiring $\operatorname{supportDim}_R(M) = (n : \operatorname{WithBot}\ \mathbb N_\infty)$ (and `ModDepthGE R M n`) forces $M \ne 0$ and finite support dimension: in the archive's convention (matching [Bruns–Herzog 1998, Definition 2.1.1, p. 57](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)), the zero module is *not* `IsCMMod`.
3. **Regular local and regular rings.** Pinned Mathlib's `IsRegularLocalRing R` (`RegularLocalRing/Defs.lean:51–54`) extends `IsLocalRing R` and `IsNoetherianRing R` with the single identity `spanFinrank_maximalIdeal`:

   $$
   \bigl(\operatorname{Submodule.spanFinrank}(\mathfrak m) : \operatorname{WithBot}\ \mathbb N_\infty\bigr) = \operatorname{ringKrullDim}(R),
   $$

   where $\operatorname{spanFinrank}(\mathfrak m) = \mu_R(\mathfrak m) = \dim_\kappa(\mathfrak m / \mathfrak m^2)$ (`spanFinrank_maximalIdeal_eq_finrank_cotangentSpace`). Globally, `IsRegularRing R` (`RegularLocalRing/Defs.lean:92–95`) means $R$ is Noetherian and `IsRegularLocalRing (Localization.AtPrime p)` holds for every prime ideal $\mathfrak p \subseteq R$.

### Lemma 0 (Ring–module and quotient-ring bridges, `Bridge.lean:9–150`) [Lean, read]

Let $(R, \mathfrak m)$ be a local ring.

1. *Self-module equivalence (`isCM_iff_isCMMod`, `:9–15`):* $\operatorname{IsCM}(R) \iff \operatorname{IsCMMod}(R, R)$.
2. *Invariance under linear and ring isomorphisms (`modDepthGE_congr`, `:17–23`; `isCMMod_congr`, `:25–37`; `DepthGE.of_ringEquiv`, `:131–144`; `IsCM.of_ringEquiv`, `:146–150`):* Any $R$-linear isomorphism $e : M \simeq_R N$ preserves $\operatorname{ModDepthGE}(R, -, n)$ and $\operatorname{IsCMMod}(R, -)$, and any ring isomorphism $e : R \simeq_{+\cdot} S$ between local rings preserves $\operatorname{DepthGE}(-, n)$ and $\operatorname{IsCM}$.
3. *Quotient local ring bridge (`depthGE_quotient_iff`, `:93–117`; `isCM_quotient_iff`, `:119–130`):* Let $I \subsetneq R$ be a proper ideal so $R / I$ is a local ring with maximal ideal $\mathfrak m / I$. Then for every $n \in \mathbb N$,

   $$
   \operatorname{DepthGE}(R / I, n) \iff \operatorname{ModDepthGE}(R, R / I, n),
   $$

   and if $R$ is Noetherian, $\operatorname{IsCM}(R / I) \iff \operatorname{IsCMMod}(R, R / I)$.

*Proof.* (1) follows immediately from `Module.Finite.self R` and $\operatorname{supportDim}_R(R) = \operatorname{ringKrullDim}(R)$. (2) transports regular sequences along $e$ via `LinearEquiv.isRegular_congr` and matches supports via injectivity and surjectivity of $e$.

For (3), first let $S$ be any commutative $R$-algebra and $M$ an $S$-module with compatible $R$-scalar tower (`isRegular_map_algebraMap_iff'`, `:39–71`). By induction on `l : List R`, scalar tower compatibility $\varphi(r) \cdot y = r \cdot y$ identifies the $S$-submodule $(\text{Ideal.ofList }(l.\text{map }\varphi)) \cdot \top_S$ with $(\text{Ideal.ofList }l) \cdot \top_R$ as subsets of $M$; combining this with `isWeaklyRegular_map_algebraMap_iff` shows `IsRegular M (rs.map (algebraMap R S)) ↔ IsRegular M rs`. Specialize to $\pi = \text{Ideal.Quotient.mk } I : R \to R/I$ and $M = R/I$. If $r \in \mathfrak m$, then $\pi(r) \in \mathfrak m_{R/I}$ (`mk_mem_maximalIdeal_quot`, `:72–91`): were $\pi(r)$ a unit in $R/I$, say $\pi(r)\pi(s) = 1$, then $rs - 1 \in I$; since $rs \in \mathfrak m$ and $1 \notin \mathfrak m$, we would have $rs - 1 \notin \mathfrak m$, making $rs - 1$ a unit of $R$ whose image $0 = \pi(rs - 1)$ in $R/I$ is a unit—contradicting $1 \ne 0$ in $R/I$. Conversely, any list $\overline{rs}$ in $\mathfrak m_{R/I}$ lifts entrywise via a section of $\pi$ to a list $rs$ in $R$; each lift is a nonunit of $R$ (since units map to units under $\pi$) and hence lies in $\mathfrak m$. This proves `depthGE_quotient_iff`. When $R$ is Noetherian, $R/I$ is Noetherian as a ring and finitely generated over $R$, and $\operatorname{supportDim}_R(R/I) = \operatorname{ringKrullDim}\bigl(R/\operatorname{Ann}_R(R/I)\bigr) = \operatorname{ringKrullDim}(R/I)$ since $\operatorname{Ann}_R(R/I) = I$, giving `isCM_quotient_iff`. $\square$ ([Stacks Project, Lemma 10.103.6, Tag 0AAD](https://stacks.math.columbia.edu/tag/0AAD))

---

## 4. Part I — Zero-Divisors, Prime Avoidance, Permutation Stability, and `ModDepthGE` Descent [Lean, read]

### Lemma 1 (Zero-divisors, associated-prime finiteness, and prime avoidance) [Lean, read]

Let $R$ be a Noetherian commutative ring and $M$ an $R$-module.

1. *Zero-divisors equal the union of associated primes (`biUnion_associatedPrimes_eq_compl_regular`, `Mathlib/RingTheory/Regular/IsSMulRegular.lean:124–128`):* Every nonzero $m \in M$ has $\operatorname{Ann}_R(m) \subseteq \mathfrak p$ for some $\mathfrak p \in \operatorname{Ass}_R(M)$ (`exists_le_isAssociatedPrime_of_isNoetherianRing`, `AssociatedPrime/Basic.lean:137`), and

   $$
   \bigl\{r \in R : \neg\, \operatorname{IsSMulRegular}_M(r)\bigr\} \;=\; \bigcup_{\mathfrak p \in \operatorname{Ass}_R(M)} \mathfrak p.
   $$

   In particular, $M = 0 \iff \operatorname{Ass}_R(M) = \emptyset$.
2. *Minimal primes of the annihilator and finiteness (`minimalPrimes_annihilator_subset_associatedPrimes`; `associatedPrimes.finite`, `AssociatedPrime/Finiteness.lean:158`):* If $M$ is finitely generated over $R$, then $\operatorname{Ass}_R(M)$ is a **finite** set of prime ideals, and $\operatorname{Min}\bigl(\operatorname{Ann}_R(M)\bigr) \subseteq \operatorname{Ass}_R(M)$.
3. *Prime avoidance with up to two non-prime ideals (`Ideal.subset_union_prime`, `Mathlib/RingTheory/Ideal/Operations.lean:1161`):* Let $J \subseteq R$ be an ideal and $I_1, \dots, I_s \subseteq R$ ($s \ge 1$) be ideals such that **at most two** indices $a, b \in \{1, \dots, s\}$ fail to be prime ideals. If $J \subseteq \bigcup_{k=1}^s I_k$, then $J \subseteq I_k$ for some $1 \le k \le s$.
4. *Simultaneous regular element for two modules (`exists_reg_both`, `ExistsIsRegularAppendOfModDepthGE.lean:92–96` via `Bl.general_b_fact_side.goal1`, `Lemmata/GeneralBFactSide/Imports.lean:7–37`):* If $(R, \mathfrak m)$ is a Noetherian local ring and $N_1, N_2$ are finitely generated $R$-modules with $\mathfrak m \notin \operatorname{Ass}_R(N_1)$ and $\mathfrak m \notin \operatorname{Ass}_R(N_2)$, then there exists $z \in \mathfrak m$ that is simultaneously $N_1$-regular and $N_2$-regular.

*Proof.* (1) If $r \in \mathfrak p = \operatorname{Ann}_R(m)$ for $\mathfrak p \in \operatorname{Ass}_R(M)$ (so $m \ne 0$), then $r \cdot m = 0$, so $r$ is not $M$-regular. Conversely, suppose $r$ is not $M$-regular, so $r \cdot m_0 = 0$ for some $m_0 \ne 0$. Consider the nonempty family $\mathcal F = \{\operatorname{Ann}_R(m) : m \in M \setminus \{0\},\, r \in \operatorname{Ann}_R(m)\}$ of proper ideals of the Noetherian ring $R$ (or pass to $N = R m_0$ and take any maximal element $\mathfrak p = \operatorname{Ann}_R(m_1)$ of $\{\operatorname{Ann}_R(m) : m \in M \setminus \{0\},\, \operatorname{Ann}_R(m_0) \subseteq \operatorname{Ann}_R(m)\}$). We check that $\mathfrak p = \operatorname{Ann}_R(m_1)$ is prime: $\mathfrak p \ne R$ since $m_1 \ne 0$; if $ab \in \mathfrak p$ with $b \notin \mathfrak p$, then $b \cdot m_1 \ne 0$ while $\mathfrak p \subseteq \operatorname{Ann}_R(b \cdot m_1)$, so maximality gives $\mathfrak p = \operatorname{Ann}_R(b \cdot m_1)$, and $a \cdot (b \cdot m_1) = (ab) \cdot m_1 = 0$ puts $a \in \operatorname{Ann}_R(b \cdot m_1) = \mathfrak p$. Thus $\mathfrak p \in \operatorname{Ass}_R(M)$ and $r \in \operatorname{Ann}_R(m_0) \subseteq \mathfrak p$.

(2) Since $R$ is Noetherian and $M$ is finitely generated, $M$ is a Noetherian $R$-module. For any short exact sequence $0 \to M' \to M \to M'' \to 0$ and $\mathfrak p = \operatorname{Ann}_R(m) \in \operatorname{Ass}_R(M)$, if $R m \cap M' = 0$ then $R / \mathfrak p \cong R m$ embeds into $M''$ so $\mathfrak p \in \operatorname{Ass}_R(M'')$, whereas if $0 \ne x \in R m \cap M'$ then $x$ is a nonzero element of the domain module $R m \cong R / \mathfrak p$, so $\operatorname{Ann}_R(x) = \mathfrak p \in \operatorname{Ass}_R(M')$. Inductively building a chain $0 = M_0 \subsetneq M_1 \subsetneq \dots \subsetneq M_t = M$ with $M_k / M_{k-1} \cong R / \mathfrak p_k$ ($\mathfrak p_k \in \operatorname{Ass}_R(M / M_{k-1})$) terminates by ACC on submodules and gives $\operatorname{Ass}_R(M) \subseteq \{\mathfrak p_1, \dots, \mathfrak p_t\}$, which is finite. Moreover, for any $\mathfrak p \in \operatorname{Min}(\operatorname{Ann}_R M)$, $\mathfrak p \in V(\operatorname{Ann}_R M) = \operatorname{Supp}_R(M)$ implies $M_{\mathfrak p} \ne 0$, so $\operatorname{Ass}_{R_{\mathfrak p}}(M_{\mathfrak p}) \ne \emptyset$ by (1); any $\mathfrak q R_{\mathfrak p} \in \operatorname{Ass}_{R_{\mathfrak p}}(M_{\mathfrak p})$ contracts to a prime $\mathfrak q \in \operatorname{Ass}_R(M)$ (clearing finitely many denominators on $\mathfrak q$, since $R$ is Noetherian) satisfying $\operatorname{Ann}_R(M) \subseteq \mathfrak q \subseteq \mathfrak p$, whence $\mathfrak q = \mathfrak p$ by minimality of $\mathfrak p$.

(3) Induct on $s$. For $s = 1$ the statement is tautological. For $s = 2$ (where **neither** $I_1$ nor $I_2$ needs to be prime), if $J \not\subseteq I_1$ and $J \not\subseteq I_2$, pick $x_1 \in J \setminus I_1$ and $x_2 \in J \setminus I_2$; from $J \subseteq I_1 \cup I_2$ we have $x_1 \in I_2$ and $x_2 \in I_1$, so $x_1 + x_2 \in J$ lies neither in $I_1$ nor in $I_2$, contradiction. Now let $s \ge 3$. Then at least one ideal, say $I_s$, **is prime**, and removing any single $I_k$ leaves at most two non-prime ideals. If $J$ is already covered by $s - 1$ of the ideals, induction finishes. Otherwise, for each $1 \le k \le s$, pick $y_k \in J \setminus \bigcup_{j \ne k} I_j$ (so necessarily $y_k \in I_k$). Consider

$$
z = y_s + y_1 y_2 \cdots y_{s-1} \in J.
$$

For $1 \le k \le s - 1$, $y_1 \cdots y_{s-1} \in I_k$ (since $y_k \in I_k$) whereas $y_s \notin I_k$, so $z \notin I_k$. For $k = s$, **primality of $I_s$** and $y_1, \dots, y_{s-1} \notin I_s$ imply $y_1 \cdots y_{s-1} \notin I_s$, while $y_s \in I_s$, so $z \notin I_s$. Thus $z \in J \setminus \bigcup_{k=1}^s I_k$, contradiction!

(4) By (2), $\mathcal P = \operatorname{Ass}_R(N_1) \cup \operatorname{Ass}_R(N_2)$ is a finite set of prime ideals (`(associatedPrimes.finite R N₁).union (associatedPrimes.finite R N₂)`). Could $\mathfrak m \subseteq \bigcup_{\mathfrak p \in \mathcal P} \mathfrak p$? When $\mathcal P = \emptyset$ the union is empty while $0 \in \mathfrak m$; when $\mathcal P \ne \emptyset$, (3) (`Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite`) gives $\mathfrak m \subseteq \mathfrak p$ for some $\mathfrak p \in \mathcal P$, and maximality of $\mathfrak m$ with $\mathfrak p \ne R$ forces $\mathfrak p = \mathfrak m$, contradicting $\mathfrak m \notin \operatorname{Ass}_R(N_1) \cup \operatorname{Ass}_R(N_2)$. Hence there exists $z \in \mathfrak m \setminus \bigcup_{\mathfrak p \in \mathcal P} \mathfrak p$, which is both $N_1$-regular and $N_2$-regular by (1). $\square$ ([Matsumura 1989, Theorem 6.1 & Theorem 6.5, pp. 37–39; Bruns–Herzog 1998, Proposition 1.2.1 & Lemma 1.2.2, p. 8; Stacks Project, Tags 00DS, 00LD, 00LL](https://stacks.math.columbia.edu/tag/00LD))

### Lemma 2 (Local permutation stability of regular sequences, `IsLocalRing.isRegular_of_perm`, `RegularSequence.lean:594–670`) [Lean, read]

Let $(R, \mathfrak m)$ be a local ring and $M$ a Noetherian $R$-module (for instance, $(R, \mathfrak m)$ Noetherian local and $M$ finitely generated). If $rs = [x_1, \dots, x_n]$ satisfies `IsRegular M rs` and $rs'$ is any permutation of $rs$ (`List.Perm rs rs'`), then `IsRegular M rs'`.

*Proof.* First observe that every entry $x_i$ of $rs$ automatically lies in $\mathfrak m$: if some $x_i \notin \mathfrak m$, then $x_i$ is a unit of the local ring $R$, so $\text{Ideal.ofList } rs = \top$ and $(\text{Ideal.ofList } rs) \cdot \top_M = \top_M$, violating `h1.top_ne_smul` (`RegularSequence.lean:665–667`). Permutation of `rs` preserves the set of entries, hence preserves $\text{Ideal.ofList } rs$ and the nondegeneracy condition `top_ne_smul` (`:668–669`). Because every permutation is a product of adjacent swaps (`List.Perm.recOn` with `swap` in `IsWeaklyRegular.prototype_perm`, `:594–624`), and swapping $x_i, x_{i+1}$ leaves $(x_1, \dots, x_{i-1})M$ and $(x_1, \dots, x_{i+1})M$ unchanged, passing to the Noetherian quotient $N = M / (x_1, \dots, x_{i-1})M$ reduces the entire lemma to length $2$: given $a, b \in \mathfrak m$ such that $a$ is $N$-regular and $b$ is $(N / aN)$-regular, prove $[b, a]$ is weakly $N$-regular.

1. *$a$ is $(N / bN)$-regular (requires no local or Noetherian hypothesis, [Kaplansky 1974, Theorem 117, p. 86](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)):* Suppose $a \cdot \bar m = 0$ in $N / bN$, i.e. $a \cdot m = b \cdot u$ for some $u \in N$. Projecting modulo $aN$ gives $b \cdot \bar u = 0$ in $N / aN$. Since $b$ is $(N / aN)$-regular, $\bar u = 0$, so $u = a \cdot v$ for some $v \in N$. Then $a \cdot m = b \cdot (a \cdot v) = a \cdot (b \cdot v)$ in $N$; cancelling $a$ by $N$-regularity gives $m = b \cdot v \in bN$, so $\bar m = 0$ in $N / bN$.
2. *$b$ is $N$-regular (where locality and Noetherianity enter!):* Set

   $$
   K = \{m \in N : b \cdot m = 0\} \subseteq N
   $$

   (`torsionBy R N b`, `RegularSequence.lean:596`). Take any $m \in K$. In $N / aN$, $b \cdot \bar m = \overline{b \cdot m} = 0$, so $(N / aN)$-regularity of $b$ forces $m \in aN$, say $m = a \cdot m_1$ with $m_1 \in N$. Applying $b$ gives $a \cdot (b \cdot m_1) = b \cdot (a \cdot m_1) = b \cdot m = 0$; cancelling $a$ by $N$-regularity yields $b \cdot m_1 = 0$, so $m_1 \in K$! Hence $K \subseteq a K \subseteq \mathfrak m K$, i.e. $K = \mathfrak m K$. Because $N$ is a Noetherian $R$-module, its submodule $K$ is finitely generated, and $a \in \mathfrak m = \operatorname{Jac}(R)$, so Nakayama's lemma (`eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator`, `:633–641`) gives $K = 0$. Thus $b$ is $N$-regular. $\square$ ([Kaplansky 1974, Theorem 119, p. 86; Bruns–Herzog 1998, Proposition 1.1.6, p. 5; Stacks Project, Lemma 10.68.4, Tag 00LJ](https://stacks.math.columbia.edu/tag/00LJ))

### Lemma 3 (Northcott–Rees–Kaplansky socle exchange and `ModDepthGE` quotient descent, `ExistsIsRegularAppendOfModDepthGE.lean:10–187`) [Lean, read]

Let $(R, \mathfrak m)$ be a local ring and $M$ an $R$-module.

1. *Monotonicity and upward cons (`ModDepthGE.mono`, `:10–19`; `ModDepthGE.of_quotSMulTop`, `:21–29`):* If $m \le n$ and $\operatorname{ModDepthGE}(R, M, n)$, then $\operatorname{ModDepthGE}(R, M, m)$ (via `rs.take m`). If $x \in \mathfrak m$ is $M$-regular and $\operatorname{ModDepthGE}(R, M/xM, n)$, then $\operatorname{ModDepthGE}(R, M, n + 1)$ (via `x :: rs`).
2. *Socle exchange (`exch_socle`, `:30–48`):* Let $x, y \in R$ be $M$-regular with $y \in \mathfrak m$. If $a \in M \setminus xM$ satisfies $\mathfrak m \cdot a \subseteq xM$ (so $[a] \ne 0$ lies in the socle of $M / xM$), then writing $y \cdot a = x \cdot b$ yields an element $b \in M \setminus yM$ satisfying $\mathfrak m \cdot b \subseteq yM$ (so $[b] \ne 0$ lies in the socle of $M / yM$).
3. *Extending any $M$-regular element to full `ModDepthGE` length (`exists_regular_sequence_cons`, `:105–155`; `exists_isRegular_cons_of_modDepthGE`, `:160–163`):* Assume $R$ is Noetherian and $M$ is finitely generated. If $x \in \mathfrak m$ is $M$-regular and $\operatorname{ModDepthGE}(R, M, n + 1)$ holds, then there exists a list $rs$ of length $n$ in $\mathfrak m$ such that `x :: rs` satisfies `IsRegular M (x :: rs)`.
4. *Quotient descent and prefix extension (`ModDepthGE.quotSMulTop`, `:165–168`; `exists_isRegular_append_of_modDepthGE`, `:170–187`):* Under the same Noetherian/finite hypotheses, if $x \in \mathfrak m$ is $M$-regular and $\operatorname{ModDepthGE}(R, M, n + 1)$ holds, then

   $$
   \operatorname{ModDepthGE}(R, M / xM, n);
   $$

   more generally, any $M$-regular list $rs$ in $\mathfrak m$ under $\operatorname{ModDepthGE}(R, M, rs.\text{length} + n)$ extends to `rs ++ rs'` with $rs'.\text{length} = n$ in $\mathfrak m$ and `IsRegular M (rs ++ rs')`.

*Proof.* (1) Taking the prefix `rs.take m` preserves weak regularity (`isWeaklyRegular_append_iff`), and $(rs.\text{take } m)M \subseteq (rs)M \subsetneq M$ preserves `top_ne_smul`. Prepending `x :: rs` uses `isRegular_cons_iff`.

(2) Since $y \in \mathfrak m$ and $\mathfrak m \cdot a \subseteq xM$, there exists $b \in M$ with $y \cdot a = x \cdot b$ (`:35`). Suppose $b \in yM$, say $b = y \cdot b'$. Then $y \cdot a = x \cdot (y \cdot b') = y \cdot (x \cdot b')$; cancelling $y$ by `ry : IsSMulRegular M y` gives $a = x \cdot b' \in xM$, contradicting $a \notin xM$ (`:37–42`). Next take any $z \in \mathfrak m$. Since $\mathfrak m \cdot a \subseteq xM$, write $z \cdot a = x \cdot c$ with $c \in M$. Then

$$
x \cdot (z \cdot b) = z \cdot (x \cdot b) = z \cdot (y \cdot a) = y \cdot (z \cdot a) = y \cdot (x \cdot c) = x \cdot (y \cdot c)
$$

(`:45–46`); cancelling $x$ by `rx : IsSMulRegular M x` yields $z \cdot b = y \cdot c \in yM$ (`:47–48`).

(3) We first record two consequences of (2) when $R$ is Noetherian:
- If $\mathfrak m \in \operatorname{Ass}_R(N)$, say $\mathfrak m = \operatorname{Ann}_R(a)$, then $a \ne 0$ and $\mathfrak m \cdot a = 0$ (`socle_of_max_mem_ass`, `:54–65`). Hence if $N$ admits an $N$-regular element $w \in \mathfrak m$, then $\mathfrak m \notin \operatorname{Ass}_R(N)$ (`max_not_mem_ass_of_reg`, `:67–72`), for $w \cdot a = 0 \implies a = 0$.
- Consequently, if $x, y, w \in \mathfrak m$, $x$ and $y$ are $M$-regular, and $w$ is $(M / yM)$-regular, then **$\mathfrak m \notin \operatorname{Ass}_R(M / xM)$** (`max_not_mem_ass_swap`, `:74–90`): otherwise lifting a nonzero socle class of $M / xM$ to $a \in M \setminus xM$ with $\mathfrak m \cdot a \subseteq xM$ and applying (2) (`exch_socle`) produces $b \in M \setminus yM$ with $\mathfrak m \cdot b \subseteq yM$, so $[b] \ne 0$ in $M / yM$ satisfies $w \cdot [b] = 0$, contradicting $(M / yM)$-regularity of $w$!

Now prove `exists_regular_sequence_cons` (`:105–155`) by induction on $n \in \mathbb N$, universally quantified over all finitely generated $R$-modules $N$:
- *Base case $n = 0$ (`:110–115`):* A witness for $\operatorname{ModDepthGE}(R, N, 1)$ gives `Nontrivial N`; since $N$ is finitely generated and $x \in \mathfrak m$, Nakayama gives `Nontrivial (QuotSMulTop x N)`, so `rs = []` satisfies `IsRegular N [x]`.
- *Inductive step $n \to n + 1$ (`:116–154`):* A witness `ys0` for $\operatorname{ModDepthGE}(R, N, n + 2)$ has length $n + 2 \ge 2$, so write `ys0 = y :: y' :: ys'` with $y, y' \in \mathfrak m$, $y$ $N$-regular, and `y' :: ys'` $(N / yN)$-regular (`:118–127`); in particular $y'$ is $(N / yN)$-regular and $\operatorname{ModDepthGE}(R, N / yN, n + 1)$ holds (`hdy`, `:131–132`). By the two remarks above, $\mathfrak m \notin \operatorname{Ass}_R(N / yN)$ (`hAy`, `:128`) and $\mathfrak m \notin \operatorname{Ass}_R(N / xN)$ (`hAx`, `:129`). By Lemma 1(4) (`exists_reg_both`, `:130`), choose a **single** element $z \in \mathfrak m$ that is regular on *both* $N / xN$ (`rzx`) and $N / yN$ (`rzy`)!
  1. Apply the induction hypothesis to the finitely generated module $N / yN$ and its regular element $z \in \mathfrak m$ (`:133`): there exists `zs` of length $n$ in $\mathfrak m$ with `z :: zs` $(N / yN)$-regular, hence `y :: z :: zs` $N$-regular (`h1`, `:134`).
  2. Permute the first two entries via Lemma 2 (`IsLocalRing.isRegular_of_perm`, `:135`) to obtain `IsRegular N (z :: y :: zs)` (`h2`). Unpacking the head gives $z$ $N$-regular (`rz`) and `y :: zs` $(N / zN)$-regular, witnessing $\operatorname{ModDepthGE}(R, N / zN, n + 1)$ (`hdz`, `:136, 145–148`).
  3. Because $x$ is $N$-regular and $z$ is $(N / xN)$-regular with $x, z \in \mathfrak m$, `[x, z]` is $N$-regular (`h3`, `:137–141`). Permuting via Lemma 2 again gives `IsRegular N [z, x]` (`h4`, `:142`), which means $x$ is $(N / zN)$-regular (`rxz`, `:143–144`)!
  4. Apply the induction hypothesis a **second** time, now to $N / zN$ and its regular element $x \in \mathfrak m$ (`:149`): there exists `ws` of length $n$ in $\mathfrak m$ with `x :: ws` $(N / zN)$-regular, hence `z :: x :: ws` $N$-regular (`h5`, `:150`).
  5. One final adjacent swap via Lemma 2 (`:151`) yields `IsRegular N (x :: z :: ws)` (`h6`), so `z :: ws` of length $n + 1$ in $\mathfrak m$ completes the induction!

(4) Extracting the tail of `IsRegular M (x :: rs)` via `isRegular_cons_iff` immediately yields $\operatorname{ModDepthGE}(R, M / xM, n)$ (`:165–168`), and inducting on the prefix list `rs` step by step through $M \mapsto M / rM$ gives `exists_isRegular_append_of_modDepthGE` (`:170–187`). $\square$ ([Northcott–Rees 1957, pp. 368–370; Kaplansky 1974, Theorem 121, pp. 87–89](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources))

### Lemma 4 (Strict associated-prime step and the depth–dimension inequality, `AssDim.lean:22–61`) [Lean, read]

Let $(R, \mathfrak m)$ be a Noetherian local ring and $M$ a finitely generated $R$-module.

1. *Strict associated-prime step (`exists_assoc_step`, `AssDim.lean:22–26` via `Bl.general_b_fact_rest.goal1`, `Lemmata/GeneralBFactRest/Imports.lean:7–77`):* For every $\mathfrak p \in \operatorname{Ass}_R(M)$ and every $M$-regular element $x \in \mathfrak m$, there exists $\mathfrak q \in \operatorname{Ass}_R(M / xM)$ such that

   $$
   \mathfrak p \subsetneq \mathfrak q, \qquad x \in \mathfrak q, \qquad x \notin \mathfrak p.
   $$

2. *Depth–dimension inequality (`length_le_of_isRegular_of_mem_associatedPrimes`, `:28–52`; `ModDepthGE.le_ringKrullDim_quotient_of_mem_associatedPrimes`, `:56–61`):* If $\operatorname{ModDepthGE}(R, M, n)$ holds, then for every $\mathfrak p \in \operatorname{Ass}_R(M)$,

   $$
   (n : \operatorname{WithBot}\ \mathbb N_\infty) \le \operatorname{ringKrullDim}(R / \mathfrak p) \le \operatorname{supportDim}_R(M).
   $$

*Proof.* (1) Write $\mathfrak p = \operatorname{Ann}_R(m_0)$ with $m_0 \in M \setminus \{0\}$ (`Imports.lean:19–25`). First, $x \notin \mathfrak p$: if $x \in \mathfrak p$, then $x \cdot m_0 = 0 = x \cdot 0$, contradicting `IsSMulRegular M x` (`:26–29`). Define the $\mathfrak p$-annihilated submodule

$$
N = \{n \in M : \forall r \in \mathfrak p,\, r \cdot n = 0\} \subseteq M
$$

(`Submodule.torsionBySet R M p`, `:30–34`; compare `killedBy`, `AssDim.lean:10–20`). Notice $m_0 \in N \setminus \{0\}$ (`:35–39`). We claim **$N \not\subseteq xM$** (`:40–59`). Suppose toward a contradiction that $N \subseteq xM$. Then for every $n \in N$, write $n = x \cdot m'$ with $m' \in M$. For every $r \in \mathfrak p$,

$$
x \cdot (r \cdot m') = r \cdot (x \cdot m') = r \cdot n = 0,
$$

and $M$-regularity of $x$ cancels $x$ to give $r \cdot m' = 0$, meaning $m' \in N$! Thus $N \subseteq (x) \cdot N$ (`:43–53`). Because $R$ is Noetherian and $M$ is finitely generated, the submodule $N$ is finitely generated, and $(x) \subseteq \mathfrak m = \operatorname{Jac}(R)$, so Nakayama's lemma (`Submodule.eq_bot_of_le_smul_of_le_jacobson_bot`, `:54–56`) forces $N = 0$, contradicting $m_0 \in N \setminus \{0\}$!

Choose $n \in N \setminus xM$, so its coset $z = [n] \in M / xM$ is nonzero (`:60–64`). By Lemma 1(1) (`exists_le_isAssociatedPrime_of_isNoetherianRing`, `:65`), $\operatorname{Ann}_R(z) \subseteq \mathfrak q$ for some $\mathfrak q \in \operatorname{Ass}_R(M / xM)$. Clearly $x \cdot z = [x \cdot n] = 0$, so $x \in \operatorname{Ann}_R(z) \subseteq \mathfrak q$ (`:66–70`); and for every $r \in \mathfrak p$, $r \cdot z = [r \cdot n] = [0] = 0$ (as $n \in N$), so $\mathfrak p \subseteq \operatorname{Ann}_R(z) \subseteq \mathfrak q$ (`:71–75`). Since $x \in \mathfrak q \setminus \mathfrak p$, the inclusion $\mathfrak p \subsetneq \mathfrak q$ is strict (`:76`).

(2) Let `rs` be an $M$-regular list of length $n$ in $\mathfrak m$. We induct on `rs` (`AssDim.lean:28–52`). If `rs = []` ($n = 0$), $\mathfrak p$ is prime so $R / \mathfrak p$ is nontrivial and $0 \le \operatorname{ringKrullDim}(R / \mathfrak p)$ (`:32–35`). If `rs = x :: rs'`, (1) gives $\mathfrak q \in \operatorname{Ass}_R(M / xM)$ with $\mathfrak p \subsetneq \mathfrak q$ and $x \in \mathfrak q \setminus \mathfrak p$. The induction hypothesis on `rs'` and $M / xM$ gives $(rs'.\text{length} : \operatorname{WithBot}\ \mathbb N_\infty) \le \operatorname{ringKrullDim}(R / \mathfrak q)$. In the integral domain $R / \mathfrak p$, the residue $\bar x \ne 0$ is a nonzerodivisor (`mem_nonZeroDivisors_of_ne_zero`, `:48`) lying in the kernel $\mathfrak q / \mathfrak p$ of the surjection $R / \mathfrak p \twoheadrightarrow R / \mathfrak q$, so Mathlib's `ringKrullDim_succ_le_of_surjective` (`:47–49`, `KrullDimension/NonZeroDivisors.lean`) gives

$$
\operatorname{ringKrullDim}(R / \mathfrak q) + 1 \le \operatorname{ringKrullDim}(R / \mathfrak p).
$$

Adding $1$ to the induction hypothesis yields $((x :: rs').\text{length} : \operatorname{WithBot}\ \mathbb N_\infty) \le \operatorname{ringKrullDim}(R / \mathfrak p)$ (`:50–52`). Finally, $\operatorname{Ann}_R(M) \subseteq \operatorname{Ann}_R(m_0) = \mathfrak p$ gives a surjection $R / \operatorname{Ann}_R(M) \twoheadrightarrow R / \mathfrak p$, so $\operatorname{ringKrullDim}(R / \mathfrak p) \le \operatorname{ringKrullDim}(R / \operatorname{Ann}_R M) = \operatorname{supportDim}_R(M)$ (`Unmixed.lean:94–106`). $\square$ ([Bruns–Herzog 1998, Proposition 1.2.13, p. 12; Stacks Project, Lemma 10.72.9, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4))

---

## 5. Part II — Unmixedness, Systems of Parameters, Prime Localization, and the Dimension Formula [Lean, read]

### Theorem 5 (Unmixedness, quotient permanence, and parameter characterization of Cohen–Macaulay modules and rings, `Unmixed.lean:89–326`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:34–67`) [Lean, read]

Let $(R, \mathfrak m)$ be a local ring and $M$ an $R$-module.

1. *Equidimensionality of associated primes (`IsCMMod.ringKrullDim_quotient_eq_supportDim`, `Unmixed.lean:89–108`):* If $\operatorname{IsCMMod}(R, M)$ holds, then for every $\mathfrak p \in \operatorname{Ass}_R(M)$,

   $$
   \operatorname{ringKrullDim}(R / \mathfrak p) = \operatorname{supportDim}_R(M).
   $$

2. *Module and ideal unmixedness (`IsCMMod.associatedPrimes_eq_minimalPrimes`, `:110–150`; `IsCM.associatedPrimes_eq_minimalPrimes`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:34–36`):* If $\operatorname{IsCMMod}(R, M)$ holds, $M$ has **no embedded associated primes**:

   $$
   \operatorname{Ass}_R(M) = \operatorname{Min}\bigl(\operatorname{Ann}_R(M)\bigr)
   $$

   (and $\operatorname{Ass}_R(R) = \operatorname{Min}(R)$ when $\operatorname{IsCM}(R)$ holds).
3. *Two-way quotient permanence and regular-sequence unmixedness (`IsCMMod.quotSMulTop`, `:152–166`; `IsCMMod.of_quotSMulTop`, `:168–183`; `IsCMMod.quotient_ofList`, `:220–234`; `IsCM.quotient_span_singleton`, `isCM_of_quotient_span_singleton`, `IsCM.quotient_ofList`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:38–57`):* For $R$ Noetherian, $M$ finitely generated, and $x \in \mathfrak m$ $M$-regular,

   $$
   \operatorname{IsCMMod}(R, M) \iff \operatorname{IsCMMod}(R, M / xM)
   $$

   (and for $x \in \mathfrak m$ a nonzerodivisor of $R$, $\operatorname{IsCM}(R) \iff \operatorname{IsCM}(R / (x))$). Consequently, if $\operatorname{IsCM}(R)$ holds and $rs = [x_1, \dots, x_r]$ in $\mathfrak m$ satisfies `IsRegular R rs` with $I = \operatorname{Ideal.ofList}(rs) = (x_1, \dots, x_r)$, then $\operatorname{IsCM}(R / I)$, $\operatorname{IsCMMod}(R, R / I)$, and **Macaulay's unmixedness theorem** holds:

   $$
   \operatorname{Ass}_R(R / I) = \operatorname{Min}(I), \qquad
   \operatorname{ringKrullDim}(R / \mathfrak p) + r = \operatorname{ringKrullDim}(R) \quad \forall\, \mathfrak p \in \operatorname{Ass}_R(R / I).
   $$

4. *Dimension-drop and system-of-parameters regularity criteria (`IsCMMod.isSMulRegular_of_supportDim_quotSMulTop_lt`, `:184–218`; `IsCMMod.isRegular_of_supportDim_quotient_le_zero`, `:257–325`; `IsCM.isRegular_of_isArtinianRing_quotient`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:59–67`):* Assume $\operatorname{IsCMMod}(R, M)$.
   - For any $x \in R$, if $\operatorname{supportDim}_R(M / xM) < \operatorname{supportDim}_R(M)$, then $x$ is $M$-regular.
   - For any list $xs = [x_1, \dots, x_d]$ in $\mathfrak m$ with $(d : \operatorname{WithBot}\ \mathbb N_\infty) = \operatorname{supportDim}_R(M)$ and $\operatorname{supportDim}_R\bigl(M / (x_1, \dots, x_d)M\bigr) \le 0$ (on $M = R$: $d = \dim R$ and $R / (x_1, \dots, x_d)$ is an Artinian ring, i.e., $x_1, \dots, x_d$ is a *system of parameters* of $R$), the list $xs$ satisfies `IsRegular M xs`.

*Proof.* (1) Unpack $\operatorname{IsCMMod}(R, M)$ to obtain $n \in \mathbb N$ with $\operatorname{supportDim}_R(M) = n$ and $\operatorname{ModDepthGE}(R, M, n)$. Lemma 4(2) sandwiches $n \le \operatorname{ringKrullDim}(R / \mathfrak p) \le \operatorname{supportDim}_R(M) = n$, forcing equality (`le_antisymm`, `:104–108`).

(2) By Lemma 1(2), $\operatorname{Min}(\operatorname{Ann}_R M) \subseteq \operatorname{Ass}_R(M)$ (`:144–150`). Conversely, let $\mathfrak p \in \operatorname{Ass}_R(M)$ (`:116`). Then $\mathfrak p$ is prime, $\operatorname{Ann}_R(M) \subseteq \mathfrak p$, and $\operatorname{ringKrullDim}(R / \mathfrak p) = n$ by (1). Suppose some prime $\mathfrak q$ satisfies $\operatorname{Ann}_R(M) \subseteq \mathfrak q \subseteq \mathfrak p$ with $\mathfrak q \ne \mathfrak p$, so $\mathfrak q \subsetneq \mathfrak p$ (`:130–132`). Choosing $a \in \mathfrak p \setminus \mathfrak q$, $\bar a \ne 0$ is a nonzerodivisor in the domain $R / \mathfrak q$ killed by $R / \mathfrak q \twoheadrightarrow R / \mathfrak p$, so $\operatorname{ringKrullDim}(R / \mathfrak p) + 1 \le \operatorname{ringKrullDim}(R / \mathfrak q)$ (`unm_dim_succ_le_of_lt`, `:37–62`). On the other hand, $\operatorname{Ann}_R(M) \subseteq \mathfrak q$ gives $\operatorname{ringKrullDim}(R / \mathfrak q) \le \operatorname{ringKrullDim}(R / \operatorname{Ann}_R M) = n$ (`:135–138`). Combining the two gives $(n + 1 : \operatorname{WithBot}\ \mathbb N_\infty) \le n$, i.e. $n + 1 \le n$ in $\mathbb N$ (`:140–143`), impossible! Thus $\mathfrak p \in \operatorname{Min}(\operatorname{Ann}_R M)$. On $M = R$, $\operatorname{Ann}_R(R) = \bot$ gives $\operatorname{Ass}_R(R) = \operatorname{Min}(R)$.

(3) For any $M$-regular $x \in \mathfrak m$ on a finitely generated module $M$ over Noetherian local $R$, Mathlib's `Module.supportDim_quotSMulTop_succ_eq_supportDim` (`Support.lean` / `KrullDimension/Module.lean`) gives

$$
\operatorname{supportDim}_R(M / xM) + 1 = \operatorname{supportDim}_R(M).
$$

- *($\Rightarrow$):* If $\operatorname{supportDim}_R(M) = n$ and $\operatorname{ModDepthGE}(R, M, n)$, then $\operatorname{supportDim}_R(M / xM) + 1 = n$ forces $n = m + 1$ with $m \in \mathbb N$ and $\operatorname{supportDim}_R(M / xM) = m$ (`unm_add_one_eq`, `:10–26`—note $\operatorname{supportDim}_R(M / xM) \ne \bot$ because $\bot + 1 = \bot \ne n$!), while Lemma 3(4) (`ModDepthGE.quotSMulTop`) supplies $\operatorname{ModDepthGE}(R, M / xM, m)$. Hence $\operatorname{IsCMMod}(R, M / xM)$ (`:152–166`).
- *($\Leftarrow$):* If $\operatorname{supportDim}_R(M / xM) = m$ and $\operatorname{ModDepthGE}(R, M / xM, m)$, then $\operatorname{supportDim}_R(M) = m + 1$ and Lemma 3(1) (`ModDepthGE.of_quotSMulTop`) gives $\operatorname{ModDepthGE}(R, M, m + 1)$, proving $\operatorname{IsCMMod}(R, M)$ (`:168–183`).

Inducting along any $M$-regular list `rs` in $\mathfrak m$ via $(M / xM) / (rs') (M / xM) \simeq_R M / (x :: rs')M$ (`Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner`, `:220–234`) yields $\operatorname{IsCMMod}\bigl(R, M / (\text{ofList } rs)M\bigr)$. Specializing to $M = R$ via Lemma 0(1),(3) gives $\operatorname{IsCM}(R / I)$ and $\operatorname{IsCMMod}(R, R / I)$, and applying (2) and (1) to $M' = R / I$ (whose $R$-annihilator is $I$) yields $\operatorname{Ass}_R(R / I) = \operatorname{Min}(I)$ and $\operatorname{ringKrullDim}(R / \mathfrak p) + r = \operatorname{supportDim}_R(R / I) + r = \operatorname{ringKrullDim}(R)$.

(4) Suppose $\operatorname{IsCMMod}(R, M)$ and $\operatorname{supportDim}_R(M / xM) < \operatorname{supportDim}_R(M)$, yet $x$ is *not* $M$-regular (`:184–218`). By Lemma 1(1), $x \in \mathfrak p$ for some $\mathfrak p \in \operatorname{Ass}_R(M)$ (`:191–195`). Since $\operatorname{Ann}_R(M) \subseteq \mathfrak p$ and $x \in \mathfrak p$, we have $\mathfrak p \in \operatorname{Supp}_R(M) \cap V(x) = \operatorname{Supp}_R(M / xM)$ (`Module.support_quotSMulTop`, `:202–207`), so $\operatorname{Ann}_R(M / xM) \subseteq \mathfrak p$ (`:208–209`). Combining the quotient surjection with (1) gives

$$
\operatorname{supportDim}_R(M) \stackrel{(1)}{=} \operatorname{ringKrullDim}(R / \mathfrak p) \le \operatorname{ringKrullDim}\bigl(R / \operatorname{Ann}_R(M / xM)\bigr) = \operatorname{supportDim}_R(M / xM),
$$

contradicting $\operatorname{supportDim}_R(M / xM) < \operatorname{supportDim}_R(M)$!

Next, for any list $ys$ in $\mathfrak m$ and finitely generated $N$, iterating $\operatorname{supportDim}_R(N) \le \operatorname{supportDim}_R(N / yN) + 1$ (`Module.supportDim_le_supportDim_quotSMulTop_succ`, `:245`) proves the general subadditivity bound (`unm_supportDim_le_quotient_add`, `:235–255`):

$$
\operatorname{supportDim}_R(N) \le \operatorname{supportDim}_R\bigl(N / (\text{ofList } ys)N\bigr) + ys.\text{length}.
$$

Now induct on $xs$ in `isRegular_of_supportDim_quotient_le_zero` (`:257–325`). If $xs = []$, $\operatorname{supportDim}_R(M) = 0$, so the $\operatorname{ModDepthGE}(R, M, 0)$ witness inside $\operatorname{IsCMMod}(R, M)$ already gives `IsRegular M []` (`:262–271`). If $xs = x :: xs'$ with $(xs'.\text{length} + 1 : \operatorname{WithBot}\ \mathbb N_\infty) = \operatorname{supportDim}_R(M)$ and $\operatorname{supportDim}_R\bigl(M / (x :: xs')M\bigr) \le 0$, rewrite $M / (x :: xs')M \simeq_R (M / xM) / (xs')(M / xM)$ and apply subadditivity to $N = M / xM$ and $ys = xs'$ (`:293–298`):

$$
\operatorname{supportDim}_R(M / xM) \le 0 + xs'.\text{length} = xs'.\text{length} < xs'.\text{length} + 1 = \operatorname{supportDim}_R(M).
$$

By the first bullet, **$x$ is $M$-regular** (`:310`)! By (3), $\operatorname{IsCMMod}(R, M / xM)$ holds with $\operatorname{supportDim}_R(M / xM) = xs'.\text{length}$ (`:311–323`), so the induction hypothesis gives `IsRegular (M / xM) xs'`, hence `IsRegular M (x :: xs')` (`:324–325`). On $M = R$, `IsArtinianRing (R / Ideal.ofList xs)` is equivalent to $\operatorname{ringKrullDim}(R / \operatorname{ofList} xs) \le 0$ (`Ring.krullDimLE_iff`, `RingKrullDimQuotientOfMemAssociatedPrimes.lean:66`), yielding `IsCM.isRegular_of_isArtinianRing_quotient`. $\square$ ([Matsumura 1989, Theorems 17.3, 17.4 & 17.6, pp. 134–137; Bruns–Herzog 1998, Theorems 2.1.2 & 2.1.3, pp. 58–60; Stacks Project, Tags 00N6, 0C6G, 0BUS, 02JN](https://stacks.math.columbia.edu/tag/02JN))

### Lemma 6 (Regular sequences in ideals of prescribed height, and localization of weak regular sequences, `ExistsIsRegularOfLeHeight.lean:9–83`, `LocDim.lean:7–46`) [Lean, read]

1. *Greedy construction inside a proper ideal (`grade_step_exists`, `ExistsIsRegularOfLeHeight.lean:24–52`; `IsCM.exists_isRegular_of_le_height`, `:66–83`):* Let $(R, \mathfrak m)$ be a local ring satisfying $\operatorname{IsCM}(R)$, $I \subsetneq R$ a proper ideal, and $r \in \mathbb N$ with $(r : \mathbb N_\infty) \le \operatorname{ht}(I)$. Then there exists a list $rs$ of length $r$ with every entry in $I$ such that `IsRegular R rs`.
2. *Localization of weak regular sequences and the height bound (`depthGE_localization_of_isWeaklyRegular`, `LocDim.lean:7–22`; `length_le_height_of_isWeaklyRegular`, `:24–46`):* Let $R$ be *any* commutative ring, $Q \subseteq R$ a prime ideal, and $rs$ a list of elements in $Q$ satisfying `IsWeaklyRegular R rs`. Then

   $$
   \operatorname{DepthGE}\bigl(R_Q,\, rs.\text{length}\bigr),
   $$

   and if $R$ is Noetherian, $(rs.\text{length} : \mathbb N_\infty) \le \operatorname{ht}(Q)$.

*Proof.* (1) Induct on $r \in \mathbb N$ (`:69–82`). For $r = 0$, `rs = []` works because $I \ne R$ implies $R \ne 0$, so $(0) = \text{ofList } [] \ne \top$ (`isRegular_of_isWeaklyRegular_of_mem_ne_top`, `:54–64`). Suppose we have constructed $rs$ of length $k < r$ with entries in $I \subseteq \mathfrak m$ and `IsRegular R rs` (`grade_step_exists`, `:24–52`). By Theorem 5(3), $R / J$ (where $J = \text{Ideal.ofList } rs$) satisfies $\operatorname{IsCMMod}(R, R / J)$ and

$$
\operatorname{Ass}_R(R / J) = \operatorname{Min}(J)
$$

(`:30–34`). By Lemma 1(2), $\operatorname{Ass}_R(R / J)$ is finite (`:35`). Could $I \subseteq \bigcup_{\mathfrak p \in \operatorname{Ass}_R(R/J)} \mathfrak p$? If so, prime avoidance (Lemma 1(3), `:38–41`) gives $I \subseteq \mathfrak p$ for some $\mathfrak p \in \operatorname{Ass}_R(R / J) = \operatorname{Min}(J)$. On the one hand, $I \subseteq \mathfrak p$ gives $\operatorname{ht}(I) \le \operatorname{ht}(\mathfrak p)$ (`Ideal.height_mono`, `:44`). On the other hand, $J$ is generated by at most $k = rs.\text{length}$ elements and $\mathfrak p \in \operatorname{Min}(J)$, so Krull's height theorem (`Ideal.height_le_spanRank_toENat_of_mem_minimal_primes`, `:9–22`, `Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean:181`) gives $\operatorname{ht}(\mathfrak p) \le k$! Chaining the inequalities yields

$$
(r : \mathbb N_\infty) \le \operatorname{ht}(I) \le \operatorname{ht}(\mathfrak p) \le k < r,
$$

contradiction (`:45–46`)! Hence there exists $x \in I \setminus \bigcup_{\mathfrak p \in \operatorname{Ass}_R(R/J)} \mathfrak p$, which is $(R / J)$-regular by Lemma 1(1) (`:47–52`). Appending $x$ gives `rs ++ [x]` of length $k + 1$ in $I$, weakly $R$-regular by `isWeaklyRegular_append_iff`, and since $\text{Ideal.ofList }(rs ++ [x]) \subseteq I \subsetneq R$, it satisfies `IsRegular R (rs ++ [x])` (`:75–82`).

(2) Let $\iota = \text{algebraMap } R\ R_Q : R \to R_Q$ (`Localization.AtPrime Q`). Because $R_Q$ is a **flat** $R$-algebra, tensoring with $R_Q$ preserves exactness of scalar-multiplication kernels and quotients, so Mathlib's `IsWeaklyRegular.of_flat` (`LocDim.lean:15`) sends `reg : IsWeaklyRegular R rs` to `IsWeaklyRegular R_Q (rs.map ι)`. Since $rs \subseteq Q$, every entry of `ss := rs.map ι` lies in the maximal ideal $Q R_Q = \mathfrak m_{R_Q}$ (`to_map_mem_maximal_iff`, `:10–14`), so $\text{Ideal.ofList } ss \subseteq \mathfrak m_{R_Q} \subsetneq R_Q$, ensuring `top_ne_smul` (`:16–22`) and proving $\operatorname{DepthGE}(R_Q, rs.\text{length})$.

When $R$ is Noetherian, $R_Q$ is Noetherian local (`:28–29`), $\operatorname{ringKrullDim}(R_Q) = \operatorname{ht}(Q)$ (`IsLocalization.AtPrime.ringKrullDim_eq_height`, `:31`), and `ss` is $R_Q$-regular in $\mathfrak m_{R_Q}$, so `ringKrullDim_add_length_eq_ringKrullDim_of_isRegular` (`:30`) gives

$$
\operatorname{ringKrullDim}\bigl(R_Q / \operatorname{ofList}(ss)\bigr) + ss.\text{length} = \operatorname{ht}(Q).
$$

Since $\operatorname{ofList}(ss) \subseteq \mathfrak m_{R_Q} \subsetneq R_Q$, the quotient $R_Q / \operatorname{ofList}(ss)$ is nontrivial and has Krull dimension $\ge 0$ (`:37–40`), whence $rs.\text{length} = ss.\text{length} \le \operatorname{ht}(Q)$ (`:41–45`). $\square$ ([Kaplansky 1974, Theorems 136 & 138, pp. 97–99; Bruns–Herzog 1998, Proposition 1.2.14, p. 13](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources))

### Theorem 7 (Prime localization preserves `IsCM`, and $\operatorname{ht}(P) + \dim(R / P) = \dim R$, `LocDim.lean:49–101`) [Lean, read]

Let $(R, \mathfrak m)$ be a Cohen–Macaulay local ring (`h : IsCM R`) and $P \subseteq R$ a prime ideal.

1. *Prime localization (`IsCM.localization_atPrime`, `:55–70`):* The localized local ring $R_P$ (`Localization.AtPrime P`) is Cohen–Macaulay: $\operatorname{IsCM}(R_P)$.
2. *Dimension formula (`IsCM.height_add_ringKrullDim_quotient`, `:72–101`):*

   $$
   (\operatorname{ht}(P) : \operatorname{WithBot}\ \mathbb N_\infty) + \operatorname{ringKrullDim}(R / P) = \operatorname{ringKrullDim}(R).
   $$

*Proof.* (1) Since $R$ is Noetherian and $P \ne R$, Krull's height theorem ensures $\operatorname{ht}(P) \ne \top$ (`Ideal.height_ne_top`, `:58–65`), so write $\operatorname{ht}(P) = (r : \mathbb N_\infty)$ with $r = P.\text{height}.\text{toNat} \in \mathbb N$. By Lemma 6(1), there exists an $R$-regular list $rs$ of length $r$ contained in $P$ (`:51`). By Lemma 6(2), mapping $rs$ to $R_P$ yields $\operatorname{DepthGE}(R_P, r)$ (`IsCM.depthGE_localization_of_le_height`, `:49–53`). Since $R_P$ is Noetherian and $\operatorname{ringKrullDim}(R_P) = \operatorname{ht}(P) = r$ (`:68–70`), all three conjuncts of $\operatorname{IsCM}(R_P)$ hold!

(2) Let $\operatorname{ht}(P) = (n : \mathbb N_\infty)$ with $n \in \mathbb N$ (`:76`), and use Lemma 6(1) to choose an $R$-regular list $rs$ of length $n$ with entries in $P \subseteq \mathfrak m$ (`:77–78`). Put $J = \text{Ideal.ofList } rs \subseteq P$ (`:79–80`). We claim **$P \in \operatorname{Min}(J)$** (`:81–88`): for every minimal prime $Q \in \operatorname{Min}(J)$, $rs \subseteq J \subseteq Q$ and `rs.1 : IsWeaklyRegular R rs`, so Lemma 6(2) (`length_le_height_of_isWeaklyRegular`, `:86–87`) gives $n = rs.\text{length} \le \operatorname{ht}(Q)$. Taking the infimum over $Q \in \operatorname{Min}(J)$ (`height_eq_inf_minimalPrimes`, `:82`) gives $\operatorname{ht}(P) = n \le \operatorname{ht}(J)$; combined with $J \subseteq P$, this forces $P \in \operatorname{Min}(J)$ (`Ideal.mem_minimalPrimes_of_height_le`, `:88`)!

Now invoke Theorem 5(3) on $J = \text{Ideal.ofList } rs$: $R / J$ satisfies $\operatorname{IsCMMod}(R, R / J)$ and $\operatorname{Ass}_R(R / J) = \operatorname{Min}(J)$ (`:89–96`), so **$P \in \operatorname{Ass}_R(R / J)$**! Theorem 5(1) (`hCM.ringKrullDim_quotient_eq_supportDim`, `:97`) then equates

$$
\operatorname{ringKrullDim}(R / P) = \operatorname{supportDim}_R(R / J),
$$

while `Module.supportDim_add_length_eq_supportDim_of_isRegular` (`:98–99`) gives

$$
\operatorname{supportDim}_R(R / J) + n = \operatorname{supportDim}_R(R) = \operatorname{ringKrullDim}(R).
$$

Substituting $n = \operatorname{ht}(P)$ and $\operatorname{supportDim}_R(R / J) = \operatorname{ringKrullDim}(R / P)$ yields $\operatorname{ht}(P) + \operatorname{ringKrullDim}(R / P) = \operatorname{ringKrullDim}(R)$ (`:100–101`). $\square$ ([Kaplansky 1974, Theorems 136 & 139, pp. 97, 101; Matsumura 1989, Theorems 17.3 & 17.4, pp. 134–136; Bruns–Herzog 1998, Theorem 2.1.3(b) & Corollary 2.1.4, pp. 59–60; Stacks Project, Tags 00NA, 00NB](https://stacks.math.columbia.edu/tag/00NB))

---

## 6. Part III — Regular Local Rings Are Integral Domains and Cohen–Macaulay [Lean, read]

### Lemma 8 (Principal cuts in $\mathfrak m \setminus \mathfrak m^2$ and Kaplansky's domain theorem, `RegGensA.lean:11–385`) [Lean, read]

Let $(R, \mathfrak m)$ be a regular local ring (`[IsRegularLocalRing R]`) with residue field $\kappa = R / \mathfrak m$.

1. *Principal cuts outside $\mathfrak m^2$ preserve regularity and drop dimension by $1$ (`spanFinrank_maximalIdeal_quotient_succ_le`, `:75–155`; `spanFinrank_quotient_eq_and_ringKrullDim_add_one`, `:182–216`; `quotient_span_singleton`, `:276–283`; `ringKrullDim_quotient_span_singleton_add_one`, `:284–290`):* For every $x \in \mathfrak m \setminus \mathfrak m^2$, the quotient $S = R / (x)$ is a **regular local ring** satisfying

   $$
   \mu_S(\mathfrak m_S) + 1 = \mu_R(\mathfrak m) \qquad \text{and} \qquad \operatorname{ringKrullDim}\bigl(R / (x)\bigr) + 1 = \operatorname{ringKrullDim}(R).
   $$

2. *Every regular local ring is an integral domain (`isDomain`, `:378–380`; `instIsDomain`, `:382–385`):* `IsDomain R` holds.

*Proof.* (1) Because $x \in \mathfrak m$, $(x) \subsetneq R$ and $S = R / (x)$ is a local ring with maximal ideal $\mathfrak m_S = \mathfrak m / (x)$ (`isLocalRing_quotient_span_singleton`, `:58–74`, `:111–131`). Let $N = \dim_\kappa(\mathfrak m / \mathfrak m^2) = \mu_R(\mathfrak m)$ and fix a $\kappa$-basis $e_1, \dots, e_N$ of $\mathfrak m / \mathfrak m^2$, lifted to $z_1, \dots, z_N \in \mathfrak m$ (`:85–91`). Since $x \in \mathfrak m \setminus \mathfrak m^2$, its cotangent image $\bar x \in \mathfrak m / \mathfrak m^2$ is nonzero (`:81–83`), so in its expansion $\bar x = \sum_{i=1}^N c_i e_i$ at least one coefficient $c_j \ne 0$ in the field $\kappa$ (`exists_repr_ne_zero`, `:21–30`, `:84`). By basis exchange (`span_insert_image_erase_eq_top`, `:32–56`), $\{\bar x\} \cup \{e_i : i \ne j\}$ still spans $\mathfrak m / \mathfrak m^2$ over $\kappa$; by Nakayama's lemma (`CotangentSpace.span_image_eq_top_iff`, `:94–107`), $\{x\} \cup \{z_i : i \ne j\}$ generates $\mathfrak m$ as an ideal of $R$! Projecting modulo $(x)$ kills $x$ and leaves the $N - 1$ residues $\{\bar z_i : i \ne j\}$ generating $\mathfrak m_S$ (`:132–146`), whence (`:147–155`)

$$
d' := \mu_S(\mathfrak m_S) \le N - 1, \qquad \text{i.e., } d' + 1 \le N.
$$

On the other hand, Krull's height theorem on the Noetherian local ring $S$ gives $\operatorname{ringKrullDim}(S) \le d'$ (`ringKrullDim_le_spanFinrank_maximalIdeal`, `:193–196`), while Mathlib's Jacobson principal-quotient bound on $R$ (`ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank`, `:197–209`) gives

$$
N = \operatorname{ringKrullDim}(R) \le \operatorname{ringKrullDim}(S) + 1.
$$

Chaining the three inequalities in $\operatorname{WithBot}\ \mathbb N_\infty$,

$$
(N : \operatorname{WithBot}\ \mathbb N_\infty) \le \operatorname{ringKrullDim}(S) + 1 \le (d' : \operatorname{WithBot}\ \mathbb N_\infty) + 1 \le (N : \operatorname{WithBot}\ \mathbb N_\infty),
$$

forces $\operatorname{ringKrullDim}(S) \in \mathbb N$ with $\operatorname{ringKrullDim}(S) = d' = N - 1$ and $\operatorname{ringKrullDim}(S) + 1 = N = \operatorname{ringKrullDim}(R)$ (`eq_natCast_and_add_one_eq_of_le`, `:157–181, 210–215`). In particular, $\mu_S(\mathfrak m_S) = \operatorname{ringKrullDim}(S)$, so $S = R / (x)$ is a regular local ring (`isRegularLocalRing_iff`, `:276–283`).

(2) We prove `IsDomain R` by strong induction on $\mu_R(\mathfrak m) \in \mathbb N$ (`isDomain_of_forall_spanFinrank_lt`, `:291–360`; `isDomain_of_spanFinrank_le`, `:362–377`):
- *Case A ($\mathfrak m \subseteq \mathfrak m^2$, `:298–299`):* Since $R$ is Noetherian and $\mathfrak m = \operatorname{Jac}(R)$, Nakayama's lemma (`maximalIdeal_eq_bot_of_le_sq`, `:231–237`) gives $\mathfrak m = (0)$. Then $(0) = \mathfrak m$ is a maximal (hence prime) ideal, so $R$ is a field and therefore an integral domain (`isDomain_of_maximalIdeal_eq_bot`, `:224–229`).
- *Case B ($\mathfrak m \not\subseteq \mathfrak m^2$, `:300–360`):* First check that **no minimal prime $\mathfrak p \in \operatorname{Min}(R)$ can contain $\mathfrak m$** (`:300–329`): if $\mathfrak m \subseteq \mathfrak p$ for some $\mathfrak p \in \operatorname{Min}(R)$, then $\mathfrak p = \mathfrak m$; every prime $\mathfrak q$ of $R$ satisfies $(0) \subseteq \mathfrak q \subseteq \mathfrak m = \mathfrak p$, so minimality of $\mathfrak p$ forces $\mathfrak q = \mathfrak m$, making $\operatorname{Spec}(R)$ a subsingleton of Krull dimension $0$ (`:305–317`). Yet $\dim_\kappa(\mathfrak m / \mathfrak m^2) = \operatorname{ringKrullDim}(R) = 0$ would imply $\mathfrak m \subseteq \mathfrak m^2$, contradicting $\mathfrak m \not\subseteq \mathfrak m^2$ (`:318–329`)!

  Now let $\{\mathfrak p_1, \dots, \mathfrak p_t\} = \operatorname{Min}(R)$, which is a finite set of primes since $R$ is Noetherian (`minimalPrimes.finite_of_isNoetherianRing`, `:244`). Apply prime avoidance (Lemma 1(3), `Ideal.subset_union_prime`, `:239–275`) to $J = \mathfrak m$ and the finite family $\{\mathfrak m^2, \mathfrak p_1, \dots, \mathfrak p_t\}$, which has **only one** potentially non-prime ideal ($\mathfrak m^2$)! Since $\mathfrak m \not\subseteq \mathfrak m^2$ and $\mathfrak m \not\subseteq \mathfrak p_i$ for every $1 \le i \le t$, we obtain an element

  $$
  x \in \mathfrak m \setminus \Bigl(\mathfrak m^2 \cup \bigcup_{i=1}^t \mathfrak p_i\Bigr)
  $$

  (`exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes`, `:330–331`). By (1), $R / (x)$ is a regular local ring with $\mu_{R/(x)}(\mathfrak m_{R/(x)}) = \mu_R(\mathfrak m) - 1 < \mu_R(\mathfrak m)$ (`:333–341`). By the strong induction hypothesis, $R / (x)$ is an integral domain (`:342`), so **$(x)$ is a prime ideal of $R$** (`Ideal.Quotient.isDomain_iff_prime`, `:343–344`)!

  Pick a minimal prime $\mathfrak p \in \operatorname{Min}(R)$ contained in the prime $(x)$ (`Ideal.exists_minimalPrimes_le`, `:345–346`). Take any $y \in \mathfrak p \subseteq (x)$, and write $y = x \cdot a$ with $a \in R$ (`:351–352`). Because $\mathfrak p$ is prime and $x \cdot a = y \in \mathfrak p$, either $x \in \mathfrak p$ or $a \in \mathfrak p$; since $x \notin \bigcup_{i=1}^t \mathfrak p_i$ by choice of $x$, we must have $a \in \mathfrak p$ (`:353–356`), hence $y = x \cdot a \in \mathfrak m \mathfrak p$! Thus $\mathfrak p \subseteq \mathfrak m \mathfrak p$. Because $R$ is Noetherian, $\mathfrak p$ is finitely generated and $\mathfrak m = \operatorname{Jac}(R)$, so Nakayama's lemma (`:348–350`) forces $\mathfrak p = (0)$! Therefore $(0) = \mathfrak p$ is prime, proving `IsDomain R` (`:358–360`). $\square$ ([Kaplansky 1974, Theorems 159, 161 & 164, pp. 116–118; Stacks Project, Tag 00NP](https://stacks.math.columbia.edu/tag/00NP); compare the twin proof in [Chapter 12](12-galois-representations-and-local-langlands.md#why-a-regular-local-ring-is-a-domain))

### Theorem 9 (Regular generators of $\mathfrak m$, and every regular local ring is Cohen–Macaulay, `RegGens.lean:11–85`, `IsCMOfIsRegularLocalRing.lean:8–16`) [Lean, read]

Let $(R, \mathfrak m)$ be a regular local ring of Krull dimension $d \in \mathbb N$.

1. *Existence of regular maximal-ideal generators (`exists_regular_generators_maxIdeal`, `RegGens.lean:11–80`; `exists_regular_gens`, `:82–85`):* There exists a list $rs = [x_1, \dots, x_d]$ of length $d$ in $R$ such that `IsRegular R rs` and $\operatorname{Ideal.ofList}(rs) = \mathfrak m$.
2. *Every minimal generating list is regular `[Expository]` (`Stacks 00NQ`):* More strongly, *any* list $[x_1, \dots, x_d]$ of $d$ elements generating $\mathfrak m$ satisfies `IsRegular R [x₁, ..., x_d]`, with every intermediate quotient $R / (x_1, \dots, x_c)$ ($0 \le c \le d$) a regular local domain of dimension $d - c$.
3. *Regular local rings are Cohen–Macaulay (`isCM_of_isRegularLocalRing`, `IsCMOfIsRegularLocalRing.lean:8–16`):* Every regular local ring satisfies $\operatorname{IsCM}(R)$.

*Proof.* (1) Induct on $d \in \mathbb N$, universally over all regular local rings $P$ of Krull dimension $d$ (`RegGens.lean:14–80`).
- *Base case $d = 0$ (`:16–24`):* Here $\mu_P(\mathfrak m_P) = d = 0$, so $\mathfrak m_P = \bot$ (`spanFinrank_eq_zero_iff_eq_bot`, `:22–23`). Then `rs = []` has length $0$, satisfies `IsRegular.nil P P`, and $\text{Ideal.ofList } [] = \bot = \mathfrak m_P$ (`:24`).
- *Inductive step $d \to d + 1$ (`:25–80`):* Could $\mathfrak m_P \subseteq \mathfrak m_P^2$? If so, Nakayama (`maximalIdeal_eq_bot_of_le_sq`, `:29`) gives $\mathfrak m_P = \bot$, forcing $0 = \mu_P(\mathfrak m_P) = d + 1$, impossible (`:30–33`). Pick $x \in \mathfrak m_P \setminus \mathfrak m_P^2$ (`:34–37`) and set $I = (x)$. By Lemma 8(1), $P / I$ is a regular local ring of Krull dimension $d$ (`:39–47`). By the induction hypothesis on $P / I$, there exists a list `rs'` of length $d$ in $P / I$ with `IsRegular (P / I) rs'` and $\text{Ideal.ofList } rs' = \mathfrak m_{P / I}$ (`:48`). Lift `rs'` entrywise via `lift := Quotient.out : P / I → P` (`:49–54`), and form `x :: rs'.map lift` of length $d + 1$:
  - *Regularity (`:56–69`):* Since $x \notin \mathfrak m_P^2$ and $0 \in \mathfrak m_P^2$, $x \ne 0$ (`:58–60`). By Lemma 8(2), $P$ is an integral domain (`RegA.IsRegularLocalRing.instIsDomain`), so every nonzero element of $P$ is $P$-regular (`(IsRegular.of_ne_zero hx0).left`, `:61`)! Identifying `QuotSMulTop x P ≃ₗ[P] P / I` and transporting `hrs'` along the quotient map via `isRegular_cons_iff'` (`:56, 62–69`) yields `IsRegular P (x :: rs'.map lift)`.
  - *Generating $\mathfrak m_P$ (`:70–80`):* Under $\pi : P \to P / I$, the image of $\text{ofList}(rs'.\text{map lift})$ is $\text{ofList}(rs') = \mathfrak m_{P/I}$, whose preimage in $P$ is on the one hand $\text{ofList}(rs'.\text{map lift}) + (x) = \text{ofList}(x :: rs'.\text{map lift})$ (`:71–75`) and on the other hand the unique maximal ideal $\mathfrak m_P$ (`comap_isMaximal_of_surjective`, `:76–80`).

(2) Let $[x_1, \dots, x_d]$ be *any* list of length $d = \dim R$ generating $\mathfrak m$. For $d = 0$, `[]` is $R$-regular. For $d \ge 1$, the cotangent images $\bar x_1, \dots, \bar x_d$ span the $d$-dimensional $\kappa$-space $\mathfrak m / \mathfrak m^2$, hence are $\kappa$-linearly independent; in particular $\bar x_1 \ne 0$, i.e. $x_1 \notin \mathfrak m^2$, and $x_1 \ne 0$ is $R$-regular by Lemma 8(2). By Lemma 8(1), $R / (x_1)$ is a regular local ring of dimension $d - 1$ whose maximal ideal $\mathfrak m / (x_1)$ is generated by $[\bar x_2, \dots, \bar x_d]$, so induction on $d$ completes (2). (Equivalently, once (3) gives $\operatorname{IsCM}(R)$, $R / (x_1, \dots, x_d) = R / \mathfrak m = \kappa$ is a field—hence Artinian—so Theorem 5(4) `IsCM.isRegular_of_isArtinianRing_quotient` immediately implies `IsRegular R [x₁, ..., x_d]`!)

(3) Let $R$ be any regular local ring (`IsCMOfIsRegularLocalRing.lean:8–16`). Set $d = \mu_R(\mathfrak m) \in \mathbb N$, so $\operatorname{ringKrullDim}(R) = (d : \operatorname{WithBot}\ \mathbb N_\infty)$ by `spanFinrank_maximalIdeal` (`:9–10`). Part (1) supplies `rs` of length $d$ with `IsRegular R rs` and $\text{Ideal.ofList } rs = \mathfrak m$ (`:12`), so every $r \in rs$ lies in $\text{Ideal.ofList } rs = \mathfrak m$ (`:13–15`), witnessing $\operatorname{DepthGE}(R, d)$ and hence $\operatorname{IsCM}(R)$ (`:11–16`). $\square$ ([Kaplansky 1974, Theorems 169 & 170, pp. 119–120; Matsumura 1989, Theorem 19.2, p. 155; Bruns–Herzog 1998, §2.2, pp. 65–67; Stacks Project, Lemma 10.106.3, Tag 00NQ](https://stacks.math.columbia.edu/tag/00NQ))

---

## 7. Downstream Consumers in the Archive [Lean, read]

The theorems of `CohenMacaulay/` directly power three geometric dimension and intersection-theory modules across `ReciprocityTheory/`.

### Corollary 10 (Catenarity, Kleiman hypersurface cuts, and mixed-characteristic divisor dimension) [Lean, read]

1. **Catenary prime-height additivity (`SaturatedChains/RingKrullDimLocalizationQuotientEqHeight.lean:147–313` and `PolynomialHeights/PolyCM.lean:39–52`).** For every Cohen–Macaulay local ring $P$ (`h : IsCM P`) and prime ideals $\mathfrak p \subseteq \mathfrak q$ of $P$,

   $$
   \operatorname{ht}(\mathfrak q) = \operatorname{ht}(\mathfrak p) + \operatorname{ht}(\mathfrak q / \mathfrak p) \qquad \text{in } \mathbb N_\infty
   $$

   (`IsCM.height_eq_height_add_height_map_quotient`, `:283–313`). More generally, for any commutative ring $S$ and primes $\mathfrak Q \subseteq \mathfrak N$ such that $\operatorname{IsCM}(S_{\mathfrak N})$ holds, $\operatorname{ht}(\mathfrak N) = \operatorname{ht}(\mathfrak Q) + \operatorname{ht}(\mathfrak N / \mathfrak Q)$ (`height_eq_add_of_isCM_localization`, `PolyCM.lean:39–52`).
2. **Exact codimension-one hypersurface cuts for Kleiman nefness (`ArakelovGeometry/KleimanNefness/AlgDimA.lean:45–129` $\to$ `AlgDim.lean:8`).** Let $F$ be a field, $\sigma$ a finite index type, $V \subseteq F[x_i]_{i \in \sigma}$ a prime ideal, $s \in F[x_i]_{i \in \sigma} \setminus V$, and $W \in \operatorname{Min}\bigl(V + (s)\bigr)$. Then

   $$
   \operatorname{ringKrullDim}\bigl(F[x_i]_{i \in \sigma} / W\bigr) + 1 = \operatorname{ringKrullDim}\bigl(F[x_i]_{i \in \sigma} / V\bigr)
   $$

   (`dimPIT_fin`, `:63–106`; `dimPIT'`, `:108–129`; exported as `KH.dimPIT : DimPITStatement` in `AlgDim.lean:8`).
3. **Mixed-characteristic catenarity and special-fibre / divisor-support dimension over $\mathbb Z$ (`BirationalGeometry/InterDivSuppAB.lean:194–345` $\to$ `InterDivSuppA.lean:8–20`).**
   - For every regular ring $R$ (`[IsRegularRing R]`) and prime ideals $\mathfrak p \subseteq \mathfrak q$ of $R$, $\operatorname{ht}(\mathfrak q) = \operatorname{ht}(\mathfrak p) + \operatorname{ht}(\mathfrak q / \mathfrak p)$ (`DimF.height_eq_height_add_of_isRegularRing`, `InterDivSuppAB.lean:194–207`).
   - Specializing $R = \mathbb Z[x_i]_{i \in \sigma}$ (`[Finite σ]`): for any horizontal prime $P \subseteq \mathbb Z[x_i]_{i \in \sigma}$ ($P \cap \mathbb Z = (0)$), rational prime $\ell$, and minimal prime $\mathfrak q \in \operatorname{Min}\bigl(\ell \cdot (\mathbb Z[x_i]/P)\bigr)$,

     $$
     \operatorname{ringKrullDim}(\mathbb Z[x_i] / P) \le \operatorname{ringKrullDim}\bigl((\mathbb Z[x_i] / P) / \mathfrak q\bigr) + 1
     $$

     (`DimF.specialFibre_dim_ge`, `:230–264`), whence all maximal ideals of $\mathbb Z[x_i] / P$ have the same height (`DimF.height_eq_of_isMaximal_int`, `:322–345`) and every prime inclusion $P \subseteq Q$ in $\mathbb Z[x_i]_{i \in \sigma}$ satisfies the exact codimension formula

     $$
     \operatorname{ringKrullDim}(\mathbb Z[x_i] / Q) + \operatorname{ht}(Q / P) = \operatorname{ringKrullDim}(\mathbb Z[x_i] / P)
     $$

     (`Geo.mvPolynomialInt_dimFormula`, `InterDivSuppA.lean:8–20`, supplying the horizontal and vertical divisor-support dimensions of `DivSuppArithStatement` in `InterSt.lean:42–48`).

*Proof.* (1) Localize $P$ at $\mathfrak q$. By Theorem 7(1), $P_{\mathfrak q}$ satisfies $\operatorname{IsCM}(P_{\mathfrak q})$ (`hL := h.localization_atPrime q`, `RingKrullDimLocalizationQuotientEqHeight.lean:286`). Because $\mathfrak p \subseteq \mathfrak q$ is disjoint from $P \setminus \mathfrak q$, $\mathfrak p P_{\mathfrak q}$ is a prime ideal of $P_{\mathfrak q}$ (`:287–290`). Applying Theorem 7(2) inside $P_{\mathfrak q}$ gives (`:291`)

$$
\operatorname{ht}(\mathfrak p P_{\mathfrak q}) + \operatorname{ringKrullDim}\bigl(P_{\mathfrak q} / \mathfrak p P_{\mathfrak q}\bigr) = \operatorname{ringKrullDim}(P_{\mathfrak q}).
$$

Order-isomorphism of prime ideals disjoint from $P \setminus \mathfrak q$ identifies $\operatorname{ht}(\mathfrak p P_{\mathfrak q}) = \operatorname{ht}(\mathfrak p)$ (`height_map_atPrime_lemma_5`, `:237–281, 292–293`), $\operatorname{ringKrullDim}(P_{\mathfrak q}) = \operatorname{ht}(\mathfrak q)$ (`:294–311`), and—by matching prime chains of $P_{\mathfrak q} / \mathfrak p P_{\mathfrak q}$ with prime chains of $P / \mathfrak p$ below $\mathfrak q / \mathfrak p$—identifies $\operatorname{ringKrullDim}(P_{\mathfrak q} / \mathfrak p P_{\mathfrak q}) = \operatorname{ht}(\mathfrak q / \mathfrak p)$ (`ringKrullDim_localization_quotient_eq_height`, `:147–235, 312`). Substituting these three identifications proves $\operatorname{ht}(\mathfrak q) = \operatorname{ht}(\mathfrak p) + \operatorname{ht}(\mathfrak q / \mathfrak p)$ (`:313`); `PolyCM.lean:39–52` runs the identical four-line rewrite when $\operatorname{IsCM}(S_{\mathfrak N})$ is given directly.

(2) Reindex $\sigma \simeq \operatorname{Fin} N$ (`dimPIT'`, `AlgDimA.lean:108–128`) and set $S = F[x_0, \dots, x_{N-1}]$. Enclose the prime $W$ in a maximal ideal $\mathfrak M \supseteq W$ (`:71`). In `PolynomialHeights/`, `(height_maximal_mvPolynomial_field F N 𝔐).1` (`:72`, built from `PolyCM.isCM_localization_mvPolynomial` by adjoining the polynomial indeterminates to the field $F$) supplies $\operatorname{IsCM}(S_{\mathfrak M})$. Lemma `isCM_atPrime_of_le` (`:45–61`) pushes $W \subseteq \mathfrak M$ to the prime $W S_{\mathfrak M}$, applies Theorem 7(1) (`h.localization_atPrime`) to get $\operatorname{IsCM}\bigl((S_{\mathfrak M})_{W S_{\mathfrak M}}\bigr)$, and transports along the canonical localization isomorphism $(S_{\mathfrak M})_{W S_{\mathfrak M}} \simeq_{+\cdot} S_W$ via Lemma 0(2) (`IsCM.of_ringEquiv`, `Bridge.lean:146`) to obtain **$\operatorname{IsCM}(S_W)$** (`:73`)! Part (1) (`height_eq_add_of_isCM_localization W V hCMW hVW`, `:74`) then gives $\operatorname{ht}(W) = \operatorname{ht}(V) + \operatorname{ht}(W / V)$. In the quotient domain $S / V$, $W / V$ is a minimal prime over the nonzero principal ideal $(\bar s)$ ($s \notin V \implies W / V \ne \bot$), so Krull's principal ideal theorem (`height_le_one_of_isPrincipal_of_mem_minimalPrimes`, `:89–99`) gives $\operatorname{ht}(W / V) = 1$, whence $\operatorname{ht}(W) = \operatorname{ht}(V) + 1$. Combining with $\operatorname{ht}(V) + \dim(S / V) = N$ and $\operatorname{ht}(W) + \dim(S / W) = N$ (`height_add_ringKrullDim_quotient_mvPolynomial_field`, `:100–101`) cancels $\operatorname{ht}(V)$ in $\mathbb N$ (`dimFormula_arith`, `:103–106`) to yield $\dim(S / W) + 1 = \dim(S / V)$.

(3) If $R$ is any regular ring and $\mathfrak p \subseteq \mathfrak q$ are primes of $R$, then $R_{\mathfrak q}$ is a regular local ring by definition of `IsRegularRing`; **Theorem 9(3)** (`isCM_of_isRegularLocalRing`, `InterDivSuppAB.lean:198`) immediately supplies $\operatorname{IsCM}(R_{\mathfrak q})$, and Theorem 7(2) (`hA.height_add_ringKrullDim_quotient`, `:203`) plus `ringKrullDim_localization_quotient_eq_height` (`:205`) yields $\operatorname{ht}(\mathfrak q) = \operatorname{ht}(\mathfrak p) + \operatorname{ht}(\mathfrak q / \mathfrak p)$! In `specialFibre_dim_ge` (`:230–264`), let $S = \mathbb Z[x_i]_{i \in \sigma}$ ($|\sigma| = n$, a regular ring of finite Krull dimension $n + 1$ whose maximal ideals all have height $n + 1$, `:132–192`), and pull $\mathfrak q \in \operatorname{Min}\bigl(\ell \cdot (S / P)\bigr)$ back to a prime $Q \supseteq P$ of $S$ with $Q / P = \mathfrak q$ (`:236–241`). Krull's principal ideal theorem gives $c := \operatorname{ht}(\mathfrak q) \le 1$ (`:244`), and `height_eq_height_add_of_isRegularRing` gives $\operatorname{ht}(Q) = \operatorname{ht}(P) + c$ (`:246–247`). Since $S$ is a Jacobson ring whose maximal ideals all have height $D = n + 1$, `dim_quot_add_height` (`:254–255`) gives $\dim(S / P) + \operatorname{ht}(P) = D$ and $\dim(S / Q) + (\operatorname{ht}(P) + c) = D$; cancelling $\operatorname{ht}(P)$ with $c \le 1$ (`le_add_one_of_add_eq`, `:209–228, 262–264`) gives $\dim(S / P) \le \dim\bigl((S / P) / \mathfrak q\bigr) + 1$. Finally, for any maximal ideal $M$ of $A = S / P$ when $P \cap \mathbb Z = (0)$ (`height_eq_of_isMaximal_int_charZero`, `:266–320`), $M \cap \mathbb Z \ne (0)$ (since $A / M$ is a finite field by Zariski's lemma over the Jacobson ring $\mathbb Z$, `:279–287`), so $M$ contains a rational prime $\ell \ne 0$ in $A$ and hence a minimal prime $\mathfrak q \in \operatorname{Min}(\ell A)$ of height $\ge 1$; combining $\dim A \le \dim(A / \mathfrak q) + 1$, equidimensionality of maximal ideals on the $\mathbb F_\ell$-algebra $A / \mathfrak q$ (`:16–32, 304–311`), and general subadditivity $\operatorname{ht}(\mathfrak q) + \operatorname{ht}(M / \mathfrak q) \le \operatorname{ht}(M)$ (`:65–95, 310–320`) forces $\operatorname{ht}(M) = \dim A$ for every maximal ideal $M$! $\square$

---

## 8. Remarks: Why `ModDepthGE` Avoids Local Cohomology, Namesakes, and Literature Map

### Remark 1 (Why the list-length predicate `ModDepthGE R M n` avoids $\operatorname{Ext}$ and local cohomology) [Expository]

In homological treatments of commutative algebra ([Matsumura 1989, Theorem 16.6, p. 127; Bruns–Herzog 1998, Theorem 1.2.5, p. 10, & Theorem 3.5.7, p. 131; Hartshorne 1977, Ch. III, Ex. 3.4, p. 217; Stacks Project, Tag 00LW](https://stacks.math.columbia.edu/tag/00LW)), depth is tied to derived functors via

$$
\operatorname{depth}_R(M) \;=\; \min\bigl\{i \ge 0 : \operatorname{Ext}_R^i(R/\mathfrak m, M) \ne 0\bigr\} \;=\; \min\bigl\{i \ge 0 : H_{\mathfrak m}^i(M) \ne 0\bigr\}.
$$

While conceptually unifying, routing basic dimension theory through $\operatorname{Ext}_R^i(\kappa, M)$ or local cohomology $H_{\mathfrak m}^i(M) = \varinjlim_k \operatorname{Ext}_R^i(R/\mathfrak m^k, M)$ in a proof assistant requires building projective or injective resolutions on `ModuleCat R`, long exact connecting sequences, filtered colimits, and universe-polymorphic bridges back to bare `Module R M` typeclasses—before proving a single height equality!

The archive's `CohenMacaulay/` module bypasses that entire homological layer through four design choices modeled on Kaplansky's Chapter 3 ([Kaplansky 1974, pp. 84–120](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)):

1. **Threshold predicate instead of a numeric supremum.** `ModDepthGE R M n` (`ModDepthGE.lean:7–9`) never defines $\operatorname{depth}_R(M) \in \mathbb N \cup \{\infty\}$ as a function at all; it asks only for one concrete witness list `rs : List R` of length $n$ in $\mathfrak m$ satisfying `IsRegular M rs`. And `IsCMMod R M` (`ModDepthGE.lean:11–13`) asks only for $\operatorname{supportDim}_R(M) = n$ together with `ModDepthGE R M n`, because the reverse bound $n \le \dim(R/\mathfrak p) \le \operatorname{supportDim}_R(M)$ is already automatic from the inductive associated-prime climb `AssDim.lean:28–61`!
2. **Isolating the single degree-$1$ obstruction via `exch_socle`.** The *only* place in the chain where $\operatorname{Ext}_R^1(\kappa, M) = 0$ would ordinarily be invoked is Lemma 3(4) (`ModDepthGE.quotSMulTop`): showing that if $M$ admits *some* regular sequence $[y, y', \dots]$ of length $\ge 2$ in $\mathfrak m$, then dividing by *any other* $M$-regular $x \in \mathfrak m$ cannot accidentally kill all remaining depth (i.e. $\mathfrak m \notin \operatorname{Ass}_R(M / xM)$). Homologically, $0 \to M \xrightarrow{\cdot x} M \to M/xM \to 0$ embeds $\operatorname{Hom}_R(\kappa, M/xM) \hookrightarrow \operatorname{Ext}_R^1(\kappa, M)$, which vanishes because $y$ and $y'$ force $\operatorname{Hom}_R(\kappa, M/yM) = 0 \implies \operatorname{Ext}_R^1(\kappa, M) = 0$ (assuming one checks multiplication by $x \in \mathfrak m$ kills $\operatorname{Ext}^1(\kappa, M)$!). Elementwise, `exch_socle` (`ExistsIsRegularAppendOfModDepthGE.lean:30–48`) performs that exact $\operatorname{Ext}^1(\kappa, M)$ comparison in **nineteen lines of elementary cancellation**: solving $y \cdot a = x \cdot b$ directly maps a nonzero socle element $[a] \in \operatorname{Hom}_R(\kappa, M/xM)$ to a nonzero socle element $[b] \in \operatorname{Hom}_R(\kappa, M/yM)$!
3. **Simultaneous prime avoidance + local permutation replace higher $\operatorname{Ext}^i$ shifts.** For length $n + 2 \ge 2$, instead of degree-shifting $\operatorname{Ext}^i(\kappa, -)$, `exists_regular_sequence_cons` (`:105–155`) picks one element $z \in \mathfrak m$ avoiding $\operatorname{Ass}_R(M/xM) \cup \operatorname{Ass}_R(M/yM)$ (`exists_reg_both`), uses Mathlib's Nakayama-based `IsLocalRing.isRegular_of_perm` three times (`[y, z, ...] \leftrightarrow [z, y, ...]`, `[x, z] \leftrightarrow [z, x]`, `[z, x, ws] \leftrightarrow [x, z, ws]`), and closes the induction on $M/yM$ and $M/zM$.
4. **Greedy prime avoidance + flat localization replace Bass numbers / $\operatorname{Ext}$ localization.** Proving `IsCM.localization_atPrime` (`LocDim.lean:55–70`) homologically requires localizing finite free resolutions to show $\operatorname{Ext}_{R_P}^i(\kappa(P), R_P) = \operatorname{Ext}_R^i(R/P, R)_P$ and relating ideal grade to $\operatorname{Ext}$. Instead, once Theorem 5(2) gives $\operatorname{Ass}_R(R/(x_1, \dots, x_k)) = \operatorname{Min}((x_1, \dots, x_k))$, Krull's height theorem bounds those associated primes by height $\le k < \operatorname{ht}(P)$, so prime avoidance constructs an $R$-regular sequence of full length $r = \operatorname{ht}(P)$ *already inside $P$* (`IsCM.exists_isRegular_of_le_height`), which flatness pushes into $P R_P$ in fifteen lines (`depthGE_localization_of_isWeaklyRegular`), and minimal-prime membership over that same sequence proves $\operatorname{ht}(P) + \dim(R/P) = \dim R$ (`IsCM.height_add_ringKrullDim_quotient`) without ever leaving list induction!

```
IsRegularLocalRing R
   │  (RegGensA: x ∈ m \ (m² ∪ Min R) + Nakayama ⇒ IsDomain R;
   │   RegGens: minimal generators of m form an R-regular list of length dim R)
   ▼
IsCM R  ◄──►  IsCMMod R R   (ModDepthGE + Bridge: list witness rs in m, zero Ext / H_m^i)
   │
   ├──► Ass(R/(rs)) = Min((rs))   (AssDim + exch_socle + isRegular_of_perm ⇒ Unmixed)
   │         │
   │         ▼  (Krull height ≤ k + prime avoidance in P ⇒ regular list of length ht(P) in P)
   ├──► IsCM (Localization.AtPrime P)      (LocDim: flatness of R → R_P preserves IsWeaklyRegular)
   │
   └──► ht(P) + dim(R/P) = dim R           (LocDim: P ∈ Min(J) = Ass(R/J) ⇒ dim(R/P) = dim R - ht(P))
             │
             ▼  (applied inside R_q for p ≤ q)
        ht(q) = ht(p) + ht(q/p)            (SaturatedChains → AlgDimA & InterDivSuppAB)
```

### Remark 2 (Full archive consumer census and two archive namesakes) [Lean, read]

The [punctured étale companion](10-punctured-etale-algebras-and-purity.md) follows one of these consumer chains, from `PurityFree` to `free_of_etale_punctured`.

A full scan of the $175{,}187$ `.lean` files in `src/` shows that, beyond the three geometric consumers of Corollary 10, `ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/` is imported by five further clusters:

- `CommutativeAlgebra/PolynomialHeights/PolyCM.lean` (`isCM_localization_mvPolynomial` and `height_eq_add_of_isCM_localization`, read in Corollary 10(1)–(2));
- `CommutativeAlgebra/WeakRegularity/RingKrullDimQuotientAddOneLeOfLt.lean` (`CA.Link.ringKrullDim_quotient_add_one_le_of_lt`, read in `AlgDimA.lean:38`);
- `AutomorphicVarieties/AlgebraTools/ConnectedPrimeFields/` (`PsBase.lean`, `ExistsSystemOfParameters.lean`, `DimFormula.lean`) and `CommutativeAlgebraHeight/` (`GDimform.lean`, `CplCm.lean`), which consume `IsCM.isRegular_of_isArtinianRing_quotient` and `LocDim` for system-of-parameters and completion dimension calculations;
- `AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsRegularLocalRingOfFlatOfMapEqMaximalIdeal.lean` (importing `LocDim.lean`) and `IntegralCasts/CapelliIdentities/CapelliComplements/KappaIntegralBound.lean` (importing `Bridge.lean`); and
- thirty-four files in `AbelianVarietyTheory/Proofs/DivisorProofs/` (`PurityFree.lean`, `FreeOfEtalePunctured.lean`, `ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean`, `DepthGeThreeFiniteEtalePuncturedRegular.lean`, etc.), which use `ModDepthGE R M 2`, `ModDepthGE R M 3`, `ModDepthGE.quotSMulTop`, and `Bridge` to formalize Serre's $(S_2)$ depth condition and Zariski–Nagata purity of the branch locus over regular local rings.

Two **namesakes** elsewhere in the archive must not be conflated with the declarations read here:

1. **`ReciprocityTheory.CA.RegA` vs. `ReciprocityTheory.CA.AB.RegA`.** `CohenMacaulay/RegGensA.lean` opens `namespace ReciprocityTheory.CA.RegA`, whereas `CommutativeAlgebra/MaximalIdealSquares/RingKrullDimQuotientSpanSingletonAddOne.lean` (read in [Chapter 12](12-galois-representations-and-local-langlands.md#why-a-regular-local-ring-is-a-domain)) opens `namespace ReciprocityTheory.CA.AB.RegA` with an almost identical twin proof of `IsRegularLocalRing.isDomain`! Both namespaces appear in the export closure of `src/Main.lean` because Jacobian chart regularity in Chapter 12 imports `MaximalIdealSquares/` while `CohenMacaulay/RegGens.lean` imports `CohenMacaulay/RegGensA.lean`.
2. **`ReciprocityTheory.CA.IsCM` vs. `GroundTheory.Heights₂.Heights.IsCohenMacaulayLocalRing`.** `GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StTransverseObjects.lean:11–14` defines a separate typeclass `class IsCohenMacaulayLocalRing (B : Type*) [CommRing B] : Prop extends IsLocalRing B, IsNoetherianRing B` (asking for a weakly regular sequence in $\mathfrak m_B$ of length equal to `ringKrullDim B`) for complex-analytic slice multiplicities (`PLengthTransverseSlice.lean`, `CmOfRegularLocal.lean`). All statements in this chapter refer to `ReciprocityTheory.CA.IsCM` and `ReciprocityTheory.CA.IsCMMod`.

### Remark 3 (Export closure `[Community]` and reading boundary) [Expository]

Checked against James Shore's `rh-lean-verify` `v0.2.1` export-closure list `cone-decls.txt.gz` (`b0c968a99cd89ab1aa8db9d4af2f69722810903181d6f6094553e3420b02f297`, $804{,}912$ declarations, `[Community]`):

- Across all eleven files of `ReciprocityTheory/CommutativeAlgebra/CohenMacaulay/`, **$68$ of the $74$ declarations** ($56/61$ public declarations and $12/13$ `private` helpers) lie inside the transitive dependency cone of `riemannHypothesis` (`True`). The only $6$ declarations outside `cone-decls` (`False`) are the unused definition `killedBy` (`AssDim.lean:10`, superseded inside `Bl.general_b_fact_rest.goal1` by Mathlib's `Submodule.torsionBySet`), the multi-step wrapper `exists_isRegular_append_of_modDepthGE` (`ExistsIsRegularAppendOfModDepthGE.lean:170`), and the ring-level convenience wrappers `IsCM.associatedPrimes_eq_minimalPrimes`, `IsCM.quotient_span_singleton`, `IsCM.quotient_ofList`, and private `annihilator_self_eq_bot'` (`RingKrullDimQuotientOfMemAssociatedPrimes.lean:10, 34, 38, 51`, because downstream proofs invoke the module-level `IsCMMod.associatedPrimes_eq_minimalPrimes` and `IsCMMod.quotient_ofList` directly, while using `isCM_of_quotient_span_singleton` and `IsCM.isRegular_of_isArtinianRing_quotient`, both `True`!).
- Upstream definitions and helpers `DepthGE`, `IsCM` (`ChainConnInDim.lean:27, 30`), `Bl.general_b_fact_rest.goal1`, and `Bl.general_b_fact_side.goal1`, as well as all three downstream consumer theorems (`IsCM.height_eq_height_add_height_map_quotient`, `KH.dimPIT`, and `DimF.height_eq_height_add_of_isRegularRing` $\to$ `Geo.mvPolynomialInt_dimFormula`), are `True` in `cone-decls`.
- Independent whole-archive Lean kernel replay remains tracked at the global boundary of [Chapter 16](16-open-problems-and-what-remains.md) (`[Open]`).

### Remark 4 (Classical literature comparison `[Paper]` and Masullo's counterpart) [Expository]

- **Classical history and textbook alignment `[Paper]`.** F. S. Macaulay proved the unmixedness theorem for polynomial ideals generated by $r$ forms of height $r$ in 1916 ([Macaulay 1916](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)), and I. S. Cohen extended it to complete regular local rings via structure theorems in 1946 ([Cohen 1946, pp. 54–106](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)). D. Rees ([Rees 1957, pp. 28–42](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)) introduced homological grade via $\operatorname{Ext}_R^i(R/I, M)$, while D. G. Northcott and D. Rees ([Northcott–Rees 1957, pp. 367–374](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources)) gave the elementary non-homological invariance proof expounded in [Kaplansky 1974, Chapter 3, §§3-1–3-3, pp. 84–121](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources), which our reading shows matches the Lean archive step for step (Theorems 119, 121, 136, 139, 159, 161, 164, 169, 170). Modern homological treatments appear in [Matsumura 1989, §6 (pp. 37–42), §16 (pp. 123–133), §17 (pp. 133–139), & §19 (pp. 153–161)](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources), [Bruns–Herzog 1998, §§1.1–1.2 (pp. 3–15) & §§2.1–2.2 (pp. 57–72)](../sources/SOURCES.md#ch10-cohen-macaulay-regular-local-sources), and the [Stacks Project, Sections 10.63 (00L9), 10.68 (00LF), 10.72 (00LE), 10.103 (00N2), 10.104 (00N7), & 10.106 (00NP–00NQ)](https://stacks.math.columbia.edu/tag/00N2) (*Commutative Algebra* PDF pp. 147–150, 160–161, 172–174, 246–253). Note that Stacks Project proves `IsRegularLocalRing.isDomain` (`Tag 00NP`, p. 253) via the polynomial associated graded ring $\operatorname{gr}_{\mathfrak m}(R) \cong \kappa[X_1, \dots, X_d]$ and Krull's intersection theorem $\bigcap_{n \ge 0} \mathfrak m^n = 0$, whereas `RegGensA.lean` follows Kaplansky's prime-avoidance-plus-Nakayama induction without constructing $\operatorname{gr}_{\mathfrak m}(R)$.
- **Masullo's counterpart:** *None.* Masullo's analytic spectral/trace-formula draft works entirely on archimedean Hilbert/Banach spaces of functions and distributions (Chapters 14–15) and develops no Noetherian local algebra, Cohen–Macaulay schemes, or arithmetic intersection theory.

### Summary Map of Read Archive Nodes

Prefix `CA/` abbreviates `src/ReciprocityTheory/CommutativeAlgebra/`; prefix `AG/` abbreviates `src/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/`. All paths refer to the pinned archive (`9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`) and Mathlib `0df444a`.

| Chapter item | Archive / Mathlib file and lines | Key declarations | Status |
| --- | --- | --- | --- |
| Definition 1–2 | `CA/ChainConnInDim.lean:27–32`, `CA/CohenMacaulay/ModDepthGE.lean:1–15` | `DepthGE`, `IsCM`, `ModDepthGE`, `IsCMMod` | `[Lean, read]` |
| Lemma 0 | `CA/CohenMacaulay/Bridge.lean:1–152` | `isCM_iff_isCMMod`, `modDepthGE_congr`, `isCMMod_congr`, `depthGE_quotient_iff`, `isCM_quotient_iff`, `DepthGE.of_ringEquiv`, `IsCM.of_ringEquiv` | `[Lean, read]` |
| Lemma 1 | `Mathlib/RingTheory/Regular/IsSMulRegular.lean:124–128`, `Ideal/Operations.lean:1161–1235`, `Lemmata/GeneralBFactSide/Imports.lean:1–38` | `biUnion_associatedPrimes_eq_compl_regular`, `Ideal.subset_union_prime`, `Bl.general_b_fact_side.goal1` (`exists_reg_both`) | `[Lean, read]` |
| Lemma 2 | `Mathlib/RingTheory/Regular/RegularSequence.lean:594–670` | `IsWeaklyRegular.prototype_perm`, `IsLocalRing.isRegular_of_perm` | `[Lean, read]` |
| Lemma 3 | `CA/CohenMacaulay/ExistsIsRegularAppendOfModDepthGE.lean:1–188` | `ModDepthGE.mono`, `ModDepthGE.of_quotSMulTop`, `exch_socle`, `max_not_mem_ass_swap`, `exists_regular_sequence_cons`, `ModDepthGE.quotSMulTop`, `exists_isRegular_append_of_modDepthGE` | `[Lean, read]` |
| Lemma 4 | `CA/CohenMacaulay/AssDim.lean:1–63`, `Lemmata/GeneralBFactRest/Imports.lean:1–78` | `exists_assoc_step` (`Bl.general_b_fact_rest.goal1`), `length_le_of_isRegular_of_mem_associatedPrimes`, `ModDepthGE.le_ringKrullDim_quotient_of_mem_associatedPrimes` | `[Lean, read]` |
| Theorem 5 | `CA/CohenMacaulay/Unmixed.lean:1–327`, `CA/CohenMacaulay/RingKrullDimQuotientOfMemAssociatedPrimes.lean:1–68` | `IsCMMod.ringKrullDim_quotient_eq_supportDim`, `IsCMMod.associatedPrimes_eq_minimalPrimes`, `IsCMMod.quotSMulTop`, `IsCMMod.of_quotSMulTop`, `IsCMMod.quotient_ofList`, `IsCMMod.isRegular_of_supportDim_quotient_le_zero`, `IsCM.isRegular_of_isArtinianRing_quotient` | `[Lean, read]` |
| Lemma 6 & Theorem 7 | `CA/CohenMacaulay/ExistsIsRegularOfLeHeight.lean:1–84`, `CA/CohenMacaulay/LocDim.lean:1–103` | `grade_step_exists`, `IsCM.exists_isRegular_of_le_height`, `depthGE_localization_of_isWeaklyRegular`, `length_le_height_of_isWeaklyRegular`, `IsCM.localization_atPrime`, `IsCM.height_add_ringKrullDim_quotient` | `[Lean, read]` |
| Lemma 8 & Theorem 9 | `CA/CohenMacaulay/RegGensA.lean:1–388`, `CA/CohenMacaulay/RegGens.lean:1–87`, `CA/CohenMacaulay/IsCMOfIsRegularLocalRing.lean:1–17` | `RegA.IsRegularLocalRing.quotient_span_singleton`, `RegA.IsRegularLocalRing.isDomain`, `RegGens.exists_regular_generators_maxIdeal`, `isCM_of_isRegularLocalRing` | `[Lean, read]` |
| Corollary 10 | `CA/SaturatedChains/RingKrullDimLocalizationQuotientEqHeight.lean:147–313`, `CA/PolynomialHeights/PolyCM.lean:39–52`, `AG/ArakelovGeometry/KleimanNefness/AlgDimA.lean:45–129`, `AG/BirationalGeometry/InterDivSuppAB.lean:194–345` | `IsCM.height_eq_height_add_height_map_quotient`, `KH.KrullDimensionPrincipalIdeal.dimPIT'`, `DimF.height_eq_height_add_of_isRegularRing`, `DimF.specialFibre_dim_ge`, `DimF.height_eq_of_isMaximal_int` | `[Lean, read]` |
