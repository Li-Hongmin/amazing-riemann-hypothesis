# The Kronecker–Weber theorem and ramification-controlled cyclotomic embeddings

**[Lean, read] for the Ferrero–Washington cyclotomic embedding chain (`GaloisLibrary/FerreroWashingtonIndex/EmbedDeg.lean` and `EmbCyc.lean`), the twenty-one files of the Kronecker–Weber, Minkowski inertia-generation, and cyclotomic conductor-descent chain in `GaloisLibrary/ClassFieldRamification/` (`Kw.lean`, `KwHom.lean`, `KwAbs.lean`, `ExistsPrimeMemOfMem.lean`, `BauerFixIff.lean`, `Cheb.lean`, `RayPrime.lean`, `SplitCyc.lean`, `KwRamSplit.lean`, `KwRamSub.lean`, `KwAbsRam.lean`, `CycDescend.lean`, `UnitsGen.lean`, `CycIne.lean`, `IneCard.lean`, `UnramIff.lean`, `IneFixQ.lean`, `IneMap.lean`, `IneAbs.lean`, `MinkRam.lean`, `MinkGen.lean`, `MinkAbs.lean`, `IsClassFieldHilbert.lean`, together with `CycInertia.lean` and `RayPrimeSpan.lean`), and the $p$-adic Lubin–Tate section of `GroundTheory/LocalFields/KroneckerWeber.lean` (`:80–266`), over the global ray-class-field and Chebotarev interfaces (`exists_le_rayClassField`, `splitsCompletely_rayClassField_iff`, `hasDirichletDensity_setOf_exists_arithFrobAt_mem`) and local Lubin–Tate norm-group interface (`exists_le_lubinTateField_sup_unramifiedTower`) cited at `[Lean]`. [Expository] for the complete hand-checkable Shafarevich–Washington local-to-global proof of the Kronecker–Weber theorem (without class field theory), the Minkowski covolume calculation from Chapter 9, and the worked examples and counter-controls.**

This companion to [§11.4.3](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound), [§11.4.3.4](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect), and [§2.5.2](02-functional-equations-and-primitive-characters.md#dirichlet-grh-and-dedekind-zeta) upgrades `UpperTheory.V.FW.embed` (`FerreroWashingtonIndex/EmbedDeg.lean:16–78`), `UpperTheory.V.FW.embCyc` (`EmbCyc.lean:6–94`), `UpperTheory.V.CF.ineCard` (`ClassFieldRamification/IneCard.lean:8–14`), and `UpperTheory.V.CF.cycIne` (`CycIne.lean:8–40`) from statement level (`[Lean]`) to full formal-source readings (`[Lean, read]`), while supplying a complete graduate-level proof of the classical **Kronecker–Weber theorem** and its ramification-controlled refinements.

---

## Motivation

The general norm-subgroup construction and the proof of the two ray-field interfaces used below are developed in the Chapter 11 companion. [Ray class fields from norm subgroups](11-ray-class-fields-from-norm-subgroups.md)

Two major arguments in this book rest on the **Kronecker–Weber theorem**—the theorem that every finite abelian Galois extension $K / \mathbb Q$ is contained in a cyclotomic field $\mathbb Q(\zeta_N)$:

1. **Analytic endgame in Chapter 2 ([§2.5.2](02-functional-equations-and-primitive-characters.md#2523-the-abelian-theorem)).** Once $K \subseteq \mathbb Q(\zeta_N)$, Galois duality identifies $\mathrm{Gal}(K / \mathbb Q)$ with a quotient $(\mathbb Z / N\mathbb Z)^\times / H$, decomposing the Dedekind zeta function $\zeta_K(s)$ up to finitely many Euler factors into Dirichlet $L$-functions $L(s, \chi)$ modulo $N$ ([Theorem 2.5.2c](02-functional-equations-and-primitive-characters.md#2523-the-abelian-theorem)). Thus Generalized Riemann Hypothesis control on Dirichlet characters over $\mathbb Q$ (`EveryCharacter`) automatically transfers to $\zeta_K(s)$ for every finite abelian extension $K / \mathbb Q$ ([Corollary 2.5.2d](02-functional-equations-and-primitive-characters.md#2523-the-abelian-theorem)).
2. **Ferrero–Washington tower descent in Chapter 11 ([§11.4.3](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound)).** Sinnott's Stickelberger and unit-sign argument (`FW.cyc`) bounds the $\ell$-torsion rank of $\mathrm{Cl}(\mathcal O_{L_m})$ uniformly along full cyclotomic towers $L_m = \mathbb Q(\zeta_{f\ell^m})$ with $\gcd(f, \ell) = 1$ and $f > 1$. However, `LemmaK` and `ExistsIwasawaRankBoundOfFerreroWashington` require that uniform $\ell$-rank bound along $K_n = K(\zeta_{\ell^n})$ for an *arbitrary* finite abelian base field $K / \mathbb Q$. In `FerreroWashington.lean:107`, `UpperTheory.V.FW.embed` bridges the gap: using Kronecker–Weber (`CF.kwHom K`), it embeds $K \hookrightarrow \mathbb Q(\zeta_N)$ ($N = \ell^e f_0$, $\ell \nmid f_0$), inflates the tame factor to $f = f_0(\ell + 1)$ so that $\gcd(f, \ell) = 1$ and $f > 1$ hold uniformly even when $f_0 = 1$, and embeds every layer $K_n$ into $L_m = \mathbb Q(\zeta_{f\ell^m})$ ($m = n + e + n_0 \ge n_0$) with layer-independent relative degree bound $[L_m : K_n] \le D \ell^{n_0}$ ($D = f_0(\ell + 1)\ell^e$). Elsewhere in `AutomorphicVarieties/`, the ramification-controlled form `CF.kwAbsRam` embeds any open abelian quotient of $\mathrm{Gal}(\overline{\mathbb Q} / \mathbb Q)$ unramified outside primes dividing $M$ into $\mathbb Q(\zeta_{M^n})$.

Historically, Leopold Kronecker announced the theorem in 1853, Heinrich Weber published the first global proof in 1886–1887 (leaving a gap at powers of $2$), David Hilbert gave a ramification-group proof in 1896, and Igor Shafarevich observed in 1951 that the global theorem follows cleanly from its $p$-adic local counterpart together with Hermann Minkowski's 1891 theorem that $\mathbb Q$ admits no nontrivial everywhere-unramified extension. [Kronecker 1853; Weber 1886; Weber 1887; Minkowski 1891; Hilbert 1896; Shafarevich 1951; Washington 1997, Ch. 14, pp. 321–331](../sources/SOURCES.md#ch11-kronecker-weber-sources)

This chapter presents **both** proof architectures side by side:

- **Classical hand-checkable local-to-global proof (`[Expository]`, §§4–6.1).** Building directly on Chapter 9's geometry of numbers ([Minkowski's second theorem](09-minkowski-second-theorem.md#definitions-and-theorem) and [§17.4.18](17-behrends-sphere-lemma-and-host-geometry.md#17418-minkowski-volume-and-small-ordinary-class-representatives)) and Chapter 11's four local ramification companions ([§11.4.3.5.1](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius), [§11.4.3.5.3](11-tame-local-extension-models.md#normalizing-a-uniformizer-and-identifying-the-integer-ring), [§11.4.3.5.4](11-lower-ramification-groups-and-the-different.md#hilberts-different-formula), [§11.4.3.5.5](11-upper-ramification-and-herbrand.md#from-the-best-lift-to-herbrands-theorem)), we prove Minkowski's discriminant bound $|D_K| > 2$ ($[K : \mathbb Q] \ge 2$), deduce that $\mathrm{Gal}(L / \mathbb Q)$ is generated by inertia subgroups, establish the local Kronecker–Weber theorem over $\mathbb Q_p$ for all primes—tame cyclic extensions ($\ell \ne p$), wild odd-$p$ cyclic extensions via equivariant Kummer theory over $\mathbb Q_p(\zeta_p)$, and wild $2$-adic cyclic extensions via $\mathbb Q_2^\times / (\mathbb Q_2^\times)^2 \cong (\mathbb Z / 2\mathbb Z)^3$ and the $-1 \notin N_{\mathbb Q_2(i)/\mathbb Q_2}(\mathbb Q_2(i)^\times)$ obstruction to $\mathbb Q_2(i) \hookrightarrow C_4$—and glue the local cyclotomic embeddings globally with exact prime-ramification control $K \subseteq \mathbb Q(\zeta_N)$, $N = \prod_{p \mid D_K} p^{n_p}$. Neither global nor local class field theory is used.
- **The Lean archive's formal routes (`[Lean, read]`, §§6.2–6.3 and §8).** In `GaloisLibrary/ClassFieldRamification/`, the archive instead derives global `CF.kw` in 9 lines from the global ray-class-field existence theorem `exists_le_rayClassField` (`[Lean]`) together with `CF.kwRay`, which uses Chebotarev density (`CF.cheb`) and Bauer's splitting theorem (`CF.bauer`) to place every ray class field $\mathfrak m.\mathrm{rayClassField}$ inside $\mathbb Q(\zeta_N)$ for $N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal})$. It then proves coprime conductor descent `CF.cycDescend` from `CF.cycIne` and `CF.unitsGen` to obtain the ramification-controlled theorems `CF.kwRam`, `CF.kwRamSub`, and `CF.kwAbsRam`, and builds `FW.embCyc` and `FW.embed` for Ferrero–Washington. Separately, in `GroundTheory/LocalFields/KroneckerWeber.lean:80–266`, the archive also formalizes the local Kronecker–Weber theorem over $\mathbb Q_p$ via Lubin–Tate torsion of the multiplicative formal group $f(X) = (1 + X)^p - 1$. [Declaration map and literature](../sources/SOURCES.md#ch11-kronecker-weber-sources)

---

## Worked examples and counter-controls [Expository]

Before proving the general theorems, we work out three explicit cyclotomic embeddings by hand—quadratic subfields at odd and even conductors, a real cubic subfield illustrating coprime conductor descent `cycDescend`, and the exact parameters $(f, D, m)$ produced by `FW.embed`—followed by two boundary counter-controls showing what breaks when the base field $\mathbb Q$ is replaced by $\mathbb Q(i)$ or when the abelian hypothesis is dropped.

### Example 1: Quadratic fields $\mathbb Q(\sqrt{-3})$, $\mathbb Q(\sqrt{5})$, and $\mathbb Q(\sqrt{\pm 2}) \subset \mathbb Q(\zeta_8)$

Every quadratic field $K = \mathbb Q(\sqrt{d})$ ($d \ne 0, 1$ squarefree) has $\mathrm{Gal}(K / \mathbb Q) \cong \mathbb Z / 2\mathbb Z$, hence is abelian. Its minimal cyclotomic conductor tracks the exact prime-power factors of its discriminant $D_K$:

1. **Conductor $3$: $\mathbb Q(\sqrt{-3}) = \mathbb Q(\zeta_3)$.** Since $\Phi_3(X) = X^2 + X + 1 = 0$ at $\zeta_3$, completing the square gives

$$
(2\zeta_3 + 1)^2 = 4\zeta_3^2 + 4\zeta_3 + 1 = 4(\zeta_3^2 + \zeta_3 + 1) - 3 = -3 .
$$

   Thus $\sqrt{-3} = 2\zeta_3 + 1 \in \mathbb Q(\zeta_3)$. Because $[\mathbb Q(\zeta_3) : \mathbb Q] = \varphi(3) = 2$, the two fields coincide, matching $D_K = -3$ (ramified solely at $p = 3$, tamely of index $e = 2 = 3 - 1$).
2. **Conductor $5$: $\mathbb Q(\sqrt{5}) \subset \mathbb Q(\zeta_5)$.** Here $D_K = 5 \equiv 1 \pmod 4$, ramified solely at $p = 5$. In $\mathbb Q(\zeta_5)$, $\mathrm{Gal}(\mathbb Q(\zeta_5) / \mathbb Q) = (\mathbb Z / 5\mathbb Z)^\times = \{1, 2, 3, 4\}$ is cyclic of order $4$ generated by $\sigma_2$, and its unique index-$2$ subgroup is $H = \{1, 4\} = \{\pm 1 \bmod 5\}$ (complex conjugation). Weighting $\zeta_5^a$ by the Legendre symbol $\bigl(\frac{a}{5}\bigr) = (+1, -1, -1, +1)$ for $a = (1, 2, 3, 4)$ produces the quadratic Gauss sum

$$
g_5 = \zeta_5 - \zeta_5^2 - \zeta_5^3 + \zeta_5^4 .
$$

   Clearly $\sigma_4(g_5) = g_5$ and $\sigma_2(g_5) = -g_5$. Expanding $g_5^2$ with $\zeta_5^5 = 1$ and $1 + \zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4 = 0$ gives

$$
g_5^2 = 4 - 2(\zeta_5 + \zeta_5^4) - 2(\zeta_5^2 + \zeta_5^3) + (\zeta_5^2 + \zeta_5^3 + \zeta_5 + \zeta_5^4) = 4 - (\zeta_5 + \zeta_5^2 + \zeta_5^3 + \zeta_5^4) = 5 ,
$$

   so $\mathbb Q(\sqrt{5}) = \mathbb Q(\zeta_5)^H = \mathbb Q(\zeta_5 + \zeta_5^{-1}) \subset \mathbb Q(\zeta_5)$. More generally, for every odd prime $p$, the quadratic Gauss sum $g_p = \sum_{a=1}^{p-1} \bigl(\frac{a}{p}\bigr)\zeta_p^a \in \mathbb Z[\zeta_p]$ satisfies $g_p^2 = (-1)^{(p-1)/2} p = p^\ast$ ([Gauss sums, Jacobi sums and points on diagonal curves](05-gauss-jacobi-fermat.md); formalized in `ExistsQuadraticGaussSum.lean:68–76`, `CF.gauss`), placing $\mathbb Q(\sqrt{p^\ast})$ inside $\mathbb Q(\zeta_p)$.
3. **Conductor $8 = 2^3$: $\mathbb Q(\sqrt{2})$ and $\mathbb Q(\sqrt{-2})$ inside $\mathbb Q(\zeta_8)$, and why $\mathbb Q(\zeta_4)$ is too small.** At $p = 2$, $\mathbb Q(\zeta_2) = \mathbb Q$ and $\mathbb Q(\zeta_4) = \mathbb Q(i)$ ($D_{\mathbb Q(i)} = -4$), which contains neither $\sqrt{2}$ nor $\sqrt{-2}$. Passing to level $8$, $\Phi_8(X) = X^4 + 1$, so $\zeta_8^4 = -1$ and $\zeta_8^{-1} = -\zeta_8^3$. Squaring $\zeta_8 \pm \zeta_8^{-1}$ gives

$$
(\zeta_8 + \zeta_8^{-1})^2 = \zeta_8^2 + 2 + \zeta_8^{-2} = i + 2 - i = 2, \qquad (\zeta_8 - \zeta_8^{-1})^2 = \zeta_8^2 - 2 + \zeta_8^{-2} = -2 .
$$

   Under $\mathrm{Gal}(\mathbb Q(\zeta_8) / \mathbb Q) = (\mathbb Z / 8\mathbb Z)^\times = \{1, 3, 5, 7\} \cong (\mathbb Z / 2\mathbb Z)^2$, the three index-$2$ subgroups correspond to the three quadratic subfields of $\mathbb Q(\zeta_8)$:

| Subgroup $H \le (\mathbb Z / 8\mathbb Z)^\times$ | Fixed generator | Quadratic field $K = \mathbb Q(\zeta_8)^H$ | Discriminant $D_K$ | Minimal cyclotomic conductor |
| --- | --- | --- | ---: | ---: |
| $\{1, 5\}$ | $\zeta_8^2 = i$ | $\mathbb Q(i)$ | $-4$ | $4$ |
| $\{1, 7\}$ | $\zeta_8 + \zeta_8^{-1} = \zeta_8 - \zeta_8^3$ | $\mathbb Q(\sqrt{2})$ | $8$ | $8$ |
| $\{1, 3\}$ | $\zeta_8 - \zeta_8^{-1} = \zeta_8 + \zeta_8^3$ | $\mathbb Q(\sqrt{-2})$ | $-8$ | $8$ |

   Chapter 11's higher-ramification companions explain *why* $\mathbb Q(\sqrt{\pm 2})$ requires $2^3 = 8$ rather than $2^2 = 4$. Over $\mathbb Q_2$, the uniformizer $\pi_8 = \zeta_8 - 1$ of $\mathbb Q_2(\zeta_8)$ has norm $2$ and valuation displacements $v_{\pi_8}(\sigma_3(\pi_8) - \pi_8) = v_{\pi_8}(\sigma_7(\pi_8) - \pi_8) = 2$ while $v_{\pi_8}(\sigma_5(\pi_8) - \pi_8) = v_{\pi_8}(-2\zeta_8) = 4$. Thus the lower ramification groups ([§11.4.3.5.4](11-lower-ramification-groups-and-the-different.md#hilberts-different-formula)) are $G_0 = G_1 = G$, $G_2 = G_3 = \{1, \sigma_5\}$, $G_4 = \{1\}$. The Herbrand function ([§11.4.3.5.5, Lemma 1](11-upper-ramification-and-herbrand.md#real-lower-indices-and-the-upper-parameter)) satisfies $\varphi_G(1) = 1$ and $\varphi_G(3) = 1 + \frac{2}{4}(3 - 1) = 2$, so the upper ramification filtration jumps at $v = 1$ and $v = 2$, with $G^2 = \{1, \sigma_5\} = \mathrm{Gal}(\mathbb Q_2(\zeta_8) / \mathbb Q_2(i))$. By [Herbrand's theorem (§11.4.3.5.5, Theorem 7)](11-upper-ramification-and-herbrand.md#from-the-best-lift-to-herbrands-theorem), $(G / H)^2 = G^2 H / H$ vanishes for $H = \{1, \sigma_5\}$ ($\mathbb Q_2(i)$, jump at $v = 1$, matching [§11.4.3.5.4's wild example](11-lower-ramification-groups-and-the-different.md#the-wild-quadratic-extension-q2iq2)), whereas for $H = \{1, \sigma_7\}$ or $\{1, \sigma_3\}$ one has $(G / H)^2 = G / H \ne \{1\}$, forcing an upper jump at $v = 2$, different exponent $2 + 1 = 3$ ($D_K = \pm 8$), and cyclotomic level $2^{2+1} = 8$.

Combining $(1)$, $(2)$, and $(3)$ embeds **every** quadratic field $\mathbb Q(\sqrt{d})$ ($d \ne 0, 1$ squarefree) into $\mathbb Q(\zeta_{|D_K|})$: writing $d = \varepsilon p_1 \cdots p_k$ or $2\varepsilon p_1 \cdots p_k$ ($\varepsilon \in \{\pm 1\}$, $p_j$ odd primes), the product of $g_{p_j}$ with $1$, $i \in \mathbb Q(\zeta_4)$, or $\sqrt{\pm 2} \in \mathbb Q(\zeta_8)$ constructs $\sqrt{d}$ inside $\mathbb Q(\zeta_{|D_K|})$.

---

### Example 2: Cubic conductor descent (`cycDescend`) and tracing `FW.embed`

1. **Descending a real cubic field from $\mathbb Q(\zeta_{21})$ to $\mathbb Q(\zeta_7)$.** Consider $\eta = \zeta_7 + \zeta_7^{-1} \in \mathbb Q(\zeta_7)^+$. Using $1 + \zeta_7 + \dots + \zeta_7^6 = 0$, one computes $\eta^2 = \zeta_7^2 + 2 + \zeta_7^{-2}$ and $\eta^3 = \zeta_7^3 + 3\zeta_7 + 3\zeta_7^{-1} + \zeta_7^{-3}$, whence

$$
\eta^3 + \eta^2 - 2\eta - 1 = (\zeta_7^3 + \zeta_7^2 + \zeta_7 + 1 + \zeta_7^{-1} + \zeta_7^{-2} + \zeta_7^{-3}) = 0 .
$$

   Thus $F = \mathbb Q(\eta)$ is cyclic cubic over $\mathbb Q$ with minimal polynomial $X^3 + X^2 - 2X - 1$ of discriminant $D_F = 1^2(-2)^2 - 4(-2)^3 - 4(1)^3(-1) - 27(-1)^2 + 18(1)(-2)(-1) = 49 = 7^2$; in particular, $F$ is **unramified at $p = 3$**. Now view $F$ as a subfield of $\mathbb Q(\zeta_{21})$ ($a = 7, b = 3, \gcd(7, 3) = 1$) via $\zeta_7 = \zeta_{21}^3$. Under $\mathrm{Gal}(\mathbb Q(\zeta_{21}) / \mathbb Q) \cong (\mathbb Z / 21\mathbb Z)^\times$ (order $\varphi(21) = 12$), `CF.cycIne` (Proposition 9) identifies the inertia subgroup at any prime above $3$ with

$$
I_3 = \{u \in (\mathbb Z / 21\mathbb Z)^\times : u \equiv 1 \pmod 7\} = \{1, 8\} ,
$$

   which coincides here with $\ker\bigl((\mathbb Z / 21\mathbb Z)^\times \to (\mathbb Z / 7\mathbb Z)^\times\bigr)$ (`CF.unitsGen`, Lemma 10). Because $F$ is unramified at $3$, `CF.ineFixQ` places $I_3 = \{1, 8\}$ inside the fixing subgroup $H_F = \{u \in (\mathbb Z / 21\mathbb Z)^\times : u \equiv \pm 1 \pmod 7\} = \{1, 8, 13, 20\}$ of $F$. Since $\mathrm{Gal}(\mathbb Q(\zeta_{21}) / \mathbb Q(\zeta_7)) = \{1, 8\} \subseteq H_F$, Galois correspondence forces $F \subseteq \mathbb Q(\zeta_{21})^{\{1, 8\}} = \mathbb Q(\zeta_7)$ (`CF.cycDescend`, Proposition 11).
2. **Why `FW.embed` multiplies $f_0$ by $\ell + 1$.** Take $K = \mathbb Q(\sqrt{-3}) = \mathbb Q(\zeta_3)$, so `CF.kwHom K` can return $N = 3$:
   - At $\ell = 3$, factoring $N = 3^e f_0$ with $3 \nmid f_0$ gives $e = 1$ and **$f_0 = 1$**. Because `FW.cyc` requires a prime-to-$\ell$ conductor $f$ satisfying **$f > 1$** (`FerreroWashington.lean:18`), one *cannot* take $f = f_0 = 1$. Instead, `EmbedDeg.lean:29` sets

$$
f = f_0(\ell + 1) = 1 \cdot 4 = 4, \qquad D = f_0(\ell + 1)\ell^e = 1 \cdot 4 \cdot 3^1 = 12 .
$$

     Clearly $\gcd(4, 3) = 1$ and $4 > 1$. For any layer $K_n = K(\zeta_{3^n}) = \mathbb Q(\zeta_{3^{\max(1, n)}})$ and offset $n_0 \ge 0$, `FW.embed` sets $m = n + 1 + n_0$ and $L_m = \mathbb Q(\zeta_{4 \cdot 3^m})$. When $n \ge 1$, $[K_n : \mathbb Q] = 2 \cdot 3^{n-1}$ and $[L_m : \mathbb Q] = \varphi(4)\varphi(3^{n+1+n_0}) = 2 \cdot 2 \cdot 3^{n+n_0}$, so $[L_m : K_n] = 6 \cdot 3^{n_0} \le 12 \cdot 3^{n_0} = D \cdot 3^{n_0}$ (and at $n = 0$, $[K_0 : \mathbb Q] = 2$ and $[L_{1+n_0} : K_0] = 2 \cdot 3^{n_0} \le 12 \cdot 3^{n_0}$).
   - At $\ell = 2$ with $K = \mathbb Q(\zeta_8)$ ($N = 8 = 2^3 \cdot 1$, $e = 3, f_0 = 1$), `FW.embed` sets $f = 1 \cdot (2 + 1) = 3 > 1$ (an **odd** integer $> 1$, which is exactly what Lemma G of [§11.4.3.4](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect) needs so that $M = 3 \cdot 2^m$ is composite, $1 - \zeta_M$ is a unit, and $L_m / L_m^+$ is unramified at all finite primes!) and $D = 3 \cdot 2^3 = 24$.

---

### Counter-control 1: Replacing the base field $\mathbb Q$ by $\mathbb Q(i)$ (roots of unity fail; complex multiplication enters)

Does Kronecker–Weber hold if $\mathbb Q$ is replaced by another number field $F$—that is, is every finite abelian extension of $F$ contained in $F(\zeta_m)$ for some $m \ge 1$? **No, already for $F = \mathbb Q(i)$.**

1. **Explicit abelian extension of $\mathbb Q(i)$ outside all $F(\zeta_m)$.** In $\mathbb Z[i]$, the element $\pi = 1 + 2i$ has norm $N_{\mathbb Q(i)/\mathbb Q}(1 + 2i) = 1^2 + 2^2 = 5$, so $1 + 2i$ is a Gaussian prime and not a square in $\mathbb Q(i)$. Therefore

$$
L = \mathbb Q\bigl(i, \sqrt{1 + 2i}\bigr)
$$

   is a quadratic—hence **abelian** ($\mathrm{Gal}(L / \mathbb Q(i)) \cong \mathbb Z / 2\mathbb Z$)—extension of $F = \mathbb Q(i)$, of degree $[L : \mathbb Q] = 4$. Any cyclotomic extension of $\mathbb Q(i)$ has the form

$$
\mathbb Q(i, \zeta_m) = \mathbb Q(\zeta_4, \zeta_m) = \mathbb Q(\zeta_{\operatorname{lcm}(4, m)}) ,
$$

   which is Galois and **abelian over $\mathbb Q$**. Every subfield $E \subseteq \mathbb Q(\zeta_{\operatorname{lcm}(4, m)})$ corresponds to a subgroup of the abelian group $\mathrm{Gal}(\mathbb Q(\zeta_{\operatorname{lcm}(4, m)}) / \mathbb Q)$—automatically normal—so **$E$ must itself be Galois and abelian over $\mathbb Q$**.

   Yet $L / \mathbb Q$ is **not even normal over $\mathbb Q$**: $\alpha = \sqrt{1 + 2i}$ satisfies $(\alpha^2 - 1)^2 = (2i)^2 = -4$, i.e. $f(X) = X^4 - 2X^2 + 5 = 0$ (irreducible already over $\mathbb F_3$, since $X^4 + X^2 + 2$ has no roots in $\mathbb F_3$ and $(X^2 + aX + b)(X^2 - aX + c) \equiv X^4 + X^2 + 2 \pmod 3$ would require $\{b, c\} = \{1, 2\}$, $b + c \equiv 0$, and $1 \equiv b + c - a^2 \equiv -a^2 \pmod 3$, impossible). The complex-conjugate roots of $f(X)$ are $\pm\sqrt{1 - 2i}$. If $\sqrt{1 - 2i}$ belonged to $L = \mathbb Q(i)(\sqrt{1 + 2i})$, the product $\beta = \sqrt{1 + 2i}\sqrt{1 - 2i}$ would satisfy $\beta^2 = 5$ inside $L$, which by quadratic Kummer theory over $\mathbb Q(i)$ would force either $5 \in (\mathbb Q(i)^\times)^2$ or $5(1 + 2i) \in (\mathbb Q(i)^\times)^2$; both fail because $(a + bi)^2 = 5$ has no rational solution ($ab = 0 \implies a^2 = 5$ or $-b^2 = 5$) and $N_{\mathbb Q(i)/\mathbb Q}(5(1 + 2i)) = 125$ is not a square in $\mathbb Q$. Hence the normal closure of $L$ over $\mathbb Q$ is $M = \mathbb Q(i, \sqrt{1 + 2i}, \sqrt{1 - 2i}) = L(\sqrt{5})$ of degree $[M : \mathbb Q] = 8$ with **non-abelian** dihedral Galois group $\mathrm{Gal}(M / \mathbb Q) \cong D_4$. Consequently, **$L \not\subseteq \mathbb Q(i, \zeta_m)$ for every $m \ge 1$**.
2. **Where the missing generator comes from: complex multiplication (`[Expository]` / `[Paper]`).** Over $\mathbb Q$, roots of unity $\zeta_N = e^{2\pi i / N}$ are the $N$-torsion points of the multiplicative group $\mathbb G_m$, whose endomorphism ring is $\mathbb Z$. Over the imaginary quadratic field $F = \mathbb Q(i)$, the object with endomorphism ring $\mathbb Z[i]$ is the **CM elliptic curve**

$$
E : y^2 = x^3 - x, \qquad [i](x, y) = (-x, iy) .
$$

   Because $E$ and $[i]$ are defined over $\mathbb Q(i)$, the Galois action of $\mathrm{Gal}(\overline{\mathbb Q} / \mathbb Q(i))$ on the $\mathfrak a$-torsion module $E[\mathfrak a]$ commutes with $\mathbb Z[i]$, giving an injective representation $\mathrm{Gal}(\mathbb Q(i)(E[\mathfrak a]) / \mathbb Q(i)) \hookrightarrow \mathrm{Aut}_{\mathbb Z[i]}(E[\mathfrak a]) \cong (\mathbb Z[i] / \mathfrak a)^\times$, which is **abelian** for every nonzero ideal $\mathfrak a \subseteq \mathbb Z[i]$. Take $\mathfrak a = (1 + 2i)$: a nonzero point $P = (x, y) \in E[1 + 2i]$ satisfies $[2i]P = -P$, so $x([2]P) = -x([2i]P) = -x(P)$. Using the duplication formula $x([2]P) = (x^2 + 1)^2 / \bigl(4(x^3 - x)\bigr)$ on $y^2 = x^3 - x$, the condition $[1 + 2i]P = O$ becomes

$$
\frac{(x^2 + 1)^2}{4(x^3 - x)} = -x \iff 5x^4 - 2x^2 + 1 = 0 \iff \Bigl(\frac{1}{x}\Bigr)^4 - 2\Bigl(\frac{1}{x}\Bigr)^2 + 5 = 0 ,
$$

   whose roots are $x(P) = \pm(1 \pm 2i)^{-1/2}$ (with $x(P) = \pm(1 + 2i)^{-1/2}$ giving $y([2i]P) = -y(P)$, i.e. $P \in E[1 + 2i]$). Adjoining the $x$-coordinate of a nonzero $[1 + 2i]$-torsion point of $E$ over $\mathbb Q(i)$ produces **precisely** our non-cyclotomic abelian extension $L = \mathbb Q(i, \sqrt{1 + 2i})$! For an arbitrary imaginary quadratic field $F$, Kronecker's *Jugendtraum*—proved by Weber, Fueter, and Takagi—generates $F^{\mathrm{ab}}$ over $F$ by adjoining $j(\mathcal O_F)$ together with values of the Weber function (for $j = 1728$, $h(x, y) = x^2$ modulo $\mathrm{Aut}(E) = \mu_4$) at torsion points of an elliptic curve with complex multiplication by $\mathcal O_F$; finding explicit analytic generators for $F^{\mathrm{ab}}$ over general number fields $F$ is **Hilbert's twelfth problem**. [Cox 2013, §11B, Theorem 11.39; Silverman 1994, Ch. II, §5, Theorem 5.6](../sources/SOURCES.md#ch11-kronecker-weber-sources)

---

### Counter-control 2: Dropping global abelianness (even when all completions are abelian), or dropping $F = \mathbb Q$ in Minkowski's theorem

1. **Locally abelian everywhere, globally non-abelian: $f(X) = X^3 - X - 1$.** Let $E'$ be the splitting field over $\mathbb Q$ of $f(X) = X^3 - X - 1$. Its discriminant is $-4(-1)^3 - 27(-1)^2 = -23$, which is not a rational square, so $\mathrm{Gal}(E' / \mathbb Q) \cong S_3$ has order $6$ and $p = 23$ is the **unique** rational prime ramified in $E'$. Modulo $23$, one checks directly that

$$
(X - 3)(X - 10)^2 = X^3 - 23X^2 + 160X - 300 \equiv X^3 - X - 1 \pmod{23} .
$$

   Because all irreducible factors modulo $23$ are linear, every prime ideal $\mathfrak P$ of $\mathcal O_{E'}$ above $23$ has residue degree $f(\mathfrak P / 23) = 1$ and ramification index $e(\mathfrak P / 23) = 2$ ($g = 3$). Thus **every local completion $E'_{\mathfrak P} / \mathbb Q_p$ at every prime $p$ is abelian**—cyclic unramified for $p \ne 23$, and quadratic $E'_{\mathfrak P} = \mathbb Q_{23}(\sqrt{-23}) \subset \mathbb Q_{23}(\zeta_{23})$ of degree $2$ at $p = 23$! Yet $E'$ lies in no cyclotomic field. In the local-to-global proof of Theorem 7 below, this pinpoints the **exact step** where global commutativity of $\mathrm{Gal}(L / \mathbb Q)$ is indispensable: above $p = 23$, the three primes $\mathfrak P_1, \mathfrak P_2, \mathfrak P_3$ of $E'$ have **distinct** conjugate inertia subgroups $\langle(12)\rangle, \langle(13)\rangle, \langle(23)\rangle \subset S_3$, each of order $2$, whose join is the whole order-$6$ group $S_3$ rather than a subgroup of order $\le 2$.
2. **Everywhere-unramified abelian extensions over base fields with $|D_F| > 1$.** Take $F = \mathbb Q(\sqrt{-5})$ ($D_F = -20$, class number $h_F = 2$) and $L = F(i) = \mathbb Q(\sqrt{-5}, i) = \mathbb Q(i, \sqrt{5})$. Because $\mathbb Q(i)$ ($D = -4$) and $\mathbb Q(\sqrt{5})$ ($D = 5$) have coprime discriminants, $L / \mathbb Q$ has absolute discriminant $D_L = (-4)^2 \cdot 5^2 = 400 = (-20)^2 = D_F^{[L:F]}$. By the discriminant tower formula $D_L = N_{F/\mathbb Q}(\mathfrak d_{L/F}) \cdot D_F^{[L:F]}$, the relative discriminant ideal satisfies $N_{F/\mathbb Q}(\mathfrak d_{L/F}) = 1$, i.e. $\mathfrak d_{L/F} = \mathcal O_F$ (and $F$ is totally complex, so no archimedean place can ramify either): **$L / F$ is unramified at all places** (it is the Hilbert class field of $F$). Over $\mathbb Q$, by contrast, $|D_{\mathbb Q}| = 1$ leaves no room to factor $|D_L| > 2$ without nontrivial ramification in $L / \mathbb Q$ (Theorem 1).

---

## Definitions and local-global setup

Let $L / K$ be a finite Galois extension of number fields with Galois group $G = \mathrm{Gal}(L / K)$, and let $\mathfrak P$ be a nonzero prime ideal of $\mathcal O_L$ lying over $\mathfrak p = \mathfrak P \cap \mathcal O_K$ above the rational prime $p$.

**Definition 1 (Decomposition and inertia groups, unramified primes, and cyclotomic Galois indexing).**

1. The **decomposition group** and **inertia group** of $\mathfrak P$ in $L / K$ are

$$
D_{\mathfrak P}(L / K) = \{\sigma \in G : \sigma(\mathfrak P) = \mathfrak P\}, \qquad I_{\mathfrak P}(L / K) = \{\sigma \in D_{\mathfrak P}(L / K) : \forall x \in \mathcal O_L,\ \sigma(x) \equiv x \pmod{\mathfrak P}\} .
$$

   Passing to $\mathfrak P$-adic and $\mathfrak p$-adic completions identifies $\mathrm{Gal}(L_{\mathfrak P} / K_{\mathfrak p}) \xrightarrow{\sim} D_{\mathfrak P}(L / K)$, under which $I_{\mathfrak P}(L / K)$ is the inertia subgroup $G_0(L_{\mathfrak P} / K_{\mathfrak p})$ of [§11.4.3.5.4](11-lower-ramification-groups-and-the-different.md#definition-and-inputs), of cardinality $\lvert I_{\mathfrak P}(L / K) \rvert = e(\mathfrak P / \mathfrak p)$ (`CF.ineCard`, `IneCard.lean:8–14`). For any $\tau \in G$, one has $D_{\tau(\mathfrak P)}(L / K) = \tau D_{\mathfrak P}(L / K) \tau^{-1}$ and $I_{\tau(\mathfrak P)}(L / K) = \tau I_{\mathfrak P}(L / K) \tau^{-1}$; in particular, **when $G$ is abelian, $I_{\mathfrak P}(L / K)$ depends only on $\mathfrak p$**, and we write $I_{\mathfrak p}(L / K)$ (or $I_p(L / \mathbb Q)$ when $K = \mathbb Q$).
2. Following `IsClassFieldHilbert.lean:60–61`, a number field $L$ (not necessarily Galois over $\mathbb Q$) is **unramified at a rational prime $p$** (`CF.UnramAt L p`) if every prime ideal $\mathfrak P$ of $\mathcal O_L$ containing $p$ has ramification index $e(\mathfrak P / p) = 1$.
3. For an integer $N \ge 1$ and a primitive $N$-th root of unity $\zeta_N$ in an extension of $\mathbb Q$ (or $\mathbb Q_p$), let $\mathbb Q(\zeta_N)$ be the $N$-th cyclotomic field, of degree $[\mathbb Q(\zeta_N) : \mathbb Q] = \varphi(N)$ with canonical isomorphism

$$
\chi_N : \mathrm{Gal}\bigl(\mathbb Q(\zeta_N) / \mathbb Q\bigr) \xrightarrow{\sim} (\mathbb Z / N\mathbb Z)^\times, \qquad \sigma(\zeta_N) = \zeta_N^{\chi_N(\sigma)}
$$

   (`IsCyclotomicExtension.Rat.galEquivZMod`). For a prime $p$, write $N = p^{v_p(N)} N'_p$ with $\gcd(p, N'_p) = 1$; in Lean/Mathlib notation, $p^{v_p(N)} = \operatorname{ordProj}[p]\,N$ and $N'_p = \operatorname{ordCompl}[p]\,N$. In `LogRootDiscChar.lean:27–32`, the archive defines the unit subgroups

$$
\operatorname{inertiaUnits}(N, p) = \ker\bigl((\mathbb Z / N\mathbb Z)^\times \to (\mathbb Z / N'_p\mathbb Z)^\times\bigr),
$$

   and, for $p$ prime, $\operatorname{decompUnits}(N, p)$ as the preimage under $(\mathbb Z / N\mathbb Z)^\times \to (\mathbb Z / N'_p\mathbb Z)^\times$ of the cyclic subgroup $\langle p \bmod N'_p \rangle$. Over $\mathbb Q_p$, adjoining $\zeta_m$ with $p \nmid m$ yields an unramified cyclic extension $\mathbb Q_p(\zeta_m) / \mathbb Q_p$ of degree equal to the multiplicative order of $p \bmod m$ ([§11.4.3.5.1](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius)), whereas adjoining $\zeta_{p^r}$ ($r \ge 1$) yields a totally ramified abelian extension $\mathbb Q_p(\zeta_{p^r}) / \mathbb Q_p$ of degree $\varphi(p^r)$ with Galois group $(\mathbb Z / p^r\mathbb Z)^\times$ (since $\Phi_{p^r}(1 + X)$ is Eisenstein at $p$).

---

## Minkowski's discriminant bound and inertia generation over $\mathbb Q$

We begin by deducing from Chapter 9's geometry of numbers that every proper finite extension of $\mathbb Q$ ramifies at some finite prime, and reading the archive's `MinkRam` $\to$ `MinkGen` $\to$ `MinkAbs` chain alongside it.

**Theorem 1 (Minkowski's discriminant bound and ramification over $\mathbb Q$; `MinkRam.lean:7–32`, `CF.minkRam`, over Mathlib `NumberField.abs_discr_gt_two`).** [Expository for the explicit covolume proof from Chapter 9; Lean, read for the deduction of `CF.minkRam` from `abs_discr_gt_two` [Lean]] Let $K$ be a number field of degree $n = [K : \mathbb Q] \ge 2$ with $r_1$ real embeddings, $r_2$ conjugate pairs of complex embeddings ($r_1 + 2r_2 = n$), and absolute discriminant $D_K \in \mathbb Z$.

1. One has

$$
\lvert D_K \rvert \ge \Bigl(\frac{\pi}{4}\Bigr)^{2r_2} \frac{n^{2n}}{(n!)^2} \ge \frac{\pi^n}{4} > 2 .
$$

2. Consequently, there exists a rational prime $p$ dividing $D_K$, and $K$ is ramified at $p$ ($\neg\,\mathrm{UnramAt}\,K\,p$).

**Proof.** (1) Embed $K$ into $K_{\mathbb R} = \mathbb R^{r_1} \times \mathbb C^{r_2} \cong \mathbb R^n$ via the real embeddings $\sigma_1, \dots, \sigma_{r_1}$ and one representative $\tau_1, \dots, \tau_{r_2}$ from each complex conjugate pair, identifying each factor $\mathbb C \cong \mathbb R^2$ by $z \mapsto (\Re z, \Im z)$. As proved in [§17.4.18](17-behrends-sphere-lemma-and-host-geometry.md#17418-minkowski-volume-and-small-ordinary-class-representatives), the integer lattice $\Lambda = j(\mathcal O_K) \subset \mathbb R^n$ has covolume $\operatorname{covol}(\Lambda) = 2^{-r_2}\sqrt{\lvert D_K \rvert}$. For $B > 0$, consider the compact, centrally symmetric, convex body

$$
S_B = \Bigl\{(x_1, \dots, x_{r_1}, z_1, \dots, z_{r_2}) \in \mathbb R^{r_1} \times \mathbb C^{r_2} : \sum_{i=1}^{r_1} \lvert x_i \rvert + 2\sum_{k=1}^{r_2} \lvert z_k \rvert \le B\Bigr\} .
$$

In polar coordinates $z_k = \rho_k e^{i\theta_k}$ ($d\Re z_k\,d\Im z_k = \rho_k\,d\rho_k\,d\theta_k = \frac{1}{4}u_k\,du_k\,d\theta_k$ with $u_k = 2\rho_k \ge 0$), integrating over the signs of $x_i$ ($2^{r_1}$ orthants), the angles $\theta_k \in [0, 2\pi)$ ($(2\pi)^{r_2}$), and the simplex $\Delta_B = \{(t_1, \dots, t_{r_1}, u_1, \dots, u_{r_2}) \ge 0 : \sum t_i + \sum u_k \le B\}$ (where $\int_{\Delta_B} \prod_{k=1}^{r_2} u_k\,dt\,du = B^{r_1 + 2r_2} / (r_1 + 2r_2)! = B^n / n!$ by repeated integration) gives

$$
\operatorname{vol}(S_B) = 2^{r_1}\Bigl(\frac{\pi}{2}\Bigr)^{r_2} \frac{B^n}{n!} .
$$

By the $m = 1$ case of [Minkowski's second theorem (Chapter 9, Theorem)](09-minkowski-second-theorem.md#definitions-and-theorem) ($\lambda_1^n \operatorname{vol}(S_1) \le 2^n \operatorname{covol}(\Lambda)$, attained by compactness of $S_1$), there exists a nonzero algebraic integer $\alpha \in \mathcal O_K \setminus \{0\}$ lying in $S_{B_0}$ for

$$
B_0 = \bigl(2^n \operatorname{covol}(\Lambda) / \operatorname{vol}(S_1)\bigr)^{1/n} = \Bigl(n!\,\Bigl(\frac{4}{\pi}\Bigr)^{r_2}\sqrt{\lvert D_K \rvert}\Bigr)^{1/n} .
$$

Because $\alpha \in \mathcal O_K \setminus \{0\}$, its norm $N_{K/\mathbb Q}(\alpha) \in \mathbb Z \setminus \{0\}$ satisfies $\lvert N_{K/\mathbb Q}(\alpha) \rvert \ge 1$. Applying the arithmetic–geometric mean inequality to the $n$ positive reals $\lvert \sigma_1(\alpha) \rvert, \dots, \lvert \sigma_{r_1}(\alpha) \rvert$ and $\lvert \tau_1(\alpha) \rvert, \lvert \tau_1(\alpha) \rvert, \dots, \lvert \tau_{r_2}(\alpha) \rvert, \lvert \tau_{r_2}(\alpha) \rvert$ yields

$$
1 \le \lvert N_{K/\mathbb Q}(\alpha) \rvert^{1/n} = \Bigl(\prod_{i=1}^{r_1} \lvert \sigma_i(\alpha) \rvert \prod_{k=1}^{r_2} \lvert \tau_k(\alpha) \rvert^2\Bigr)^{1/n} \le \frac{1}{n}\Bigl(\sum_{i=1}^{r_1} \lvert \sigma_i(\alpha) \rvert + 2\sum_{k=1}^{r_2} \lvert \tau_k(\alpha) \rvert\Bigr) \le \frac{B_0}{n} .
$$

Raising $n \le B_0$ to the $2n$-th power and using $2r_2 \le n$ with $\pi / 4 < 1$ gives

$$
\lvert D_K \rvert \ge \Bigl(\frac{\pi}{4}\Bigr)^{2r_2} \frac{n^{2n}}{(n!)^2} \ge a_n := \Bigl(\frac{\pi}{4}\Bigr)^n \frac{n^{2n}}{(n!)^2} .
$$

At $n = 2$, $a_2 = (\pi / 4)^2 \cdot 16 / 4 = \pi^2 / 4$. For every $m \ge 2$, Bernoulli's inequality $(1 + 1/m)^m \ge 1 + m(1/m) = 2$ gives $(1 + 1/m)^{2m} \ge 4$, so $a_{m+1} / a_m = \frac{\pi}{4}(1 + 1/m)^{2m} \ge \pi$. Induction on $n \ge 2$ gives $a_n \ge a_2 \pi^{n-2} = \pi^n / 4 > 3^n / 4 \ge 9 / 4 > 2$.

(2) (`MinkRam.lean:9–32`) In the archive, `NumberField.abs_discr_gt_two` (`:13`) gives $\lvert D_K \rvert > 2$ whenever $[K : \mathbb Q] > 1$. Let $\mathfrak D = \mathfrak D_{\mathcal O_K / \mathbb Z}$ be the different ideal. Since $\mathrm{absNorm}(\mathfrak D) = \lvert D_K \rvert > 2 > 1$ (`:15–22`), $\mathfrak D \ne \mathcal O_K$, so $\mathfrak D \subseteq \mathfrak P$ for some maximal ideal $\mathfrak P \ne 0$ of $\mathcal O_K$ (`:23–28`). Let $p = \mathrm{absNorm}(\mathfrak P \cap \mathbb Z)$, a rational prime with $p \in \mathfrak P$ (`:29`). Because $\mathfrak P \mid \mathfrak D$, Dedekind's different criterion (`dvd_differentIdeal_iff`, proved in [§11.4.3.5.4](11-lower-ramification-groups-and-the-different.md#hilberts-different-formula) and [§17.4.18.2](17-behrends-sphere-lemma-and-host-geometry.md#174182-integral-trace-duals-and-the-different)) gives $e(\mathfrak P / p) \ne 1$ (`:30–32`), so $K$ is ramified at $p$ (and $p \mid \mathrm{absNorm}(\mathfrak D) = \lvert D_K \rvert$). $\square$

Next we record the archive's four-file ramification interface (`IneCard.lean`, `UnramIff.lean`, `IneMap.lean`, `IneFixQ.lean`) and deduce inertia generation for Galois groups over $\mathbb Q$ (`MinkGen.lean`, `MinkAbs.lean`).

**Lemma 2 (Inertia cardinality, discriminant test, and quotient surjectivity; `IneCard.lean:8–14`, `UnramIff.lean:8–41`, `IneMap.lean:8–92`, `IneFixQ.lean:10–40`).** [Lean, read]

1. (`CF.ineCard`) For any Galois extension $L / k$ of number fields and prime $w$ of $\mathcal O_L$ over $\mathfrak p = w \cap \mathcal O_k$, $\lvert I_w(L / k) \rvert = e(w / \mathfrak p)$ (and $\lvert I_w(L / \mathbb Q) \rvert = e(w / (w \cap \mathbb Z))$ when $k = \mathbb Q$).
2. (`CF.unramIff`) Let $p$ be a rational prime. (i) If $L / \mathbb Q$ is Galois, $\mathrm{UnramAt}\,L\,p \iff \forall w \mid p,\ I_w(L / \mathbb Q) = \{1\}$. (ii) For any number field $L$, $\mathrm{UnramAt}\,L\,p \iff p \nmid D_L$. (iii) For any tower $K \subseteq L$ of number fields, $\mathrm{UnramAt}\,L\,p \implies \mathrm{UnramAt}\,K\,p$.
3. (`CF.ineMap` and `CF.ineFixQ`) Let $k \subseteq K \subseteq H$ be number fields with $K / k$ and $H / k$ Galois, and let $\mathrm{res} : \mathrm{Gal}(H / k) \twoheadrightarrow \mathrm{Gal}(K / k)$ be restriction (`resTo`). For every prime $w$ of $\mathcal O_H$ lying over $v = w \cap \mathcal O_K$,

$$
\mathrm{res}\bigl(I_w(H / k)\bigr) = I_v(K / k) .
$$

   In particular (`CF.ineFixQ`, for $k = \mathbb Q$), $\mathrm{UnramAt}\,K\,p \iff \forall w \mid p,\ I_w(H / \mathbb Q) \le \ker(\mathrm{res}) = \mathrm{Gal}(H / K)$.

**Proof.** (1) (`IneCard.lean:10–14`) Rewrites Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` and `ramificationIdxIn_eq_ramificationIdx`.

(2) (`UnramIff.lean:10–41`) Clause (ii) rewrites `not_dvd_discr_iff_forall_mem` and `ramificationIdx_eq_one_iff` (`:10–18`). Clause (i) translates $e(w / p) = 1 \iff \lvert I_w(L / \mathbb Q) \rvert = 1 \iff I_w(L / \mathbb Q) = \{1\}$ via (1) (`:20–39`). Clause (iii) combines (ii) with $D_K \mid D_L$ (`NumberField.discr_dvd_discr K L`, `:40–41`).

(3) (`IneMap.lean:10–92`) For $\sigma \in I_w(H / k)$ and $x \in \mathcal O_K$, $\mathrm{res}(\sigma)(x) - x = \sigma(x) - x \in w \cap \mathcal O_K = v$, so $\mathrm{res}(I_w(H / k)) \subseteq I_v(K / k)$ (`:35–41`). To prove equality, compare finite cardinalities (`:42–92`): restricting $\mathrm{res}$ to $f : I_w(H / k) \to \mathrm{Gal}(K / k)$ has kernel $I_w(H / k) \cap \mathrm{Gal}(H / K) = I_w(H / K)$ of order $e(w / v)$ (`:51–81`), while $\lvert I_w(H / k) \rvert = e(w / \mathfrak p) = e(v / \mathfrak p)\, e(w / v) = \lvert I_v(K / k) \rvert \cdot e(w / v)$ by tower multiplicativity ([§11.4.3.25](11-ramification-residue-tower.md#114325-ramification-indices-and-residue-degrees-in-towers), `:43–50`). Since $\lvert \mathrm{im}(f) \rvert \cdot \lvert \ker(f) \rvert = e(v / \mathfrak p)\, e(w / v)$ and $\lvert \ker(f) \rvert \le e(w / v)$, we obtain $\lvert \mathrm{im}(f) \rvert \ge \lvert I_v(K / k) \rvert$, forcing equality. Specializing $k = \mathbb Q$ and lifting primes $v \mid p$ of $\mathcal O_K$ to $w \mid v$ of $\mathcal O_H$ via integral extensions (`exists_ideal_over_prime_of_isIntegral`) immediately yields `CF.ineFixQ` (`IneFixQ.lean:12–40`). $\square$

**Theorem 3 (Inertia subgroups generate the Galois group over $\mathbb Q$; `MinkGen.lean:8–57`, `CF.minkGen`, and `MinkAbs.lean:35–38`, `CF.minkAbs`).** [Lean, read, over `res_mem_inertia` and `exists_lift_ine` [Lean] in (2)]

1. (`CF.minkGen`) For every finite Galois extension $L / \mathbb Q$, the inertia subgroups of the nonzero prime ideals of $\mathcal O_L$ generate $\mathrm{Gal}(L / \mathbb Q)$:

$$
\Big\langle \bigcup_{w \in \operatorname{Spec}(\mathcal O_L) \setminus \{0\}} I_w(L / \mathbb Q) \Big\rangle = \mathrm{Gal}(L / \mathbb Q) .
$$

2. (`CF.minkAbs`) Let $\Omega$ be an algebraic closure of $\mathbb Q$, and let $V \le \mathrm{Gal}(\Omega / \mathbb Q)$ be an open subgroup containing the absolute inertia subgroup $\mathrm{Ine}_{\mathbb Q}(A)$ of every valuation subring $A \subseteq \Omega$. Then $V = \mathrm{Gal}(\Omega / \mathbb Q)$.

**Proof.** (1) (`MinkGen.lean:10–57`) Let $I \le \mathrm{Gal}(L / \mathbb Q)$ be the subgroup generated by all $I_w(L / \mathbb Q)$. For $\tau \in \mathrm{Gal}(L / \mathbb Q)$ and $\sigma \in I_w(L / \mathbb Q)$, $\tau \sigma \tau^{-1} \in I_{\tau(w)}(L / \mathbb Q)$, so $I$ is a **normal** subgroup of $\mathrm{Gal}(L / \mathbb Q)$ (`:12–35`). Its fixed field $F = L^I$ is therefore Galois over $\mathbb Q$ (`:36–40`) with $\ker(\mathrm{Gal}(L / \mathbb Q) \to \mathrm{Gal}(F / \mathbb Q)) = I$. For every prime $p$ and $w \mid p$ in $\mathcal O_L$, $I_w(L / \mathbb Q) \subseteq I$, so Lemma 2(3) (`ineFixQ`) implies $\mathrm{UnramAt}\,F\,p$ for **all** primes $p$ (`:41–50`). By Theorem 1(2) (`minkRam`), $[F : \mathbb Q]$ cannot exceed $1$ (`:51–54`), so $F = \mathbb Q$ and $I = \mathrm{Gal}(L / F) = \mathrm{Gal}(L / \mathbb Q)$ (`:55–57`).

(2) (`MinkAbs.lean:13–38`) Because $V$ is open in the Krull topology, it contains $\mathrm{Gal}(\Omega / L) = \ker(\mathrm{res}_L : \mathrm{Gal}(\Omega / \mathbb Q) \to \mathrm{Gal}(L / \mathbb Q))$ for some finite Galois extension $L / \mathbb Q$ inside $\Omega$ (`:18–24`). For each finite prime $w$ of $\mathcal O_L$, pick a valuation subring $A \subseteq \Omega$ lying over $w$ (`exists_isPlaceOver`, `:28`); by `CF.ineAbs` (`IneAbs.lean:7–18`, wrapping `res_mem_inertia` and `exists_lift_ine` from `PlaceSeparation/ArtinA.lean`), $\mathrm{res}_L(\mathrm{Ine}_{\mathbb Q}(A)) = I_w(L / \mathbb Q)$ (`:29`). Since $\mathrm{Ine}_{\mathbb Q}(A) \le V$, $\mathrm{res}_L(V)$ contains $I_w(L / \mathbb Q)$ for all $w$, hence equals $\mathrm{Gal}(L / \mathbb Q)$ by (1) (`:25–30`). Since $\ker(\mathrm{res}_L) \le V$ and $\mathrm{res}_L(V) = \top$, $V = \mathrm{res}_L^{-1}(\mathrm{res}_L(V)) = \top$ (`:31–33`). $\square$

---

## The local Kronecker–Weber theorem over $\mathbb Q_p$ [Expository]

To give a 100% self-contained, class-field-free proof of Kronecker–Weber, we now prove the **local Kronecker–Weber theorem**: every finite abelian extension of $\mathbb Q_p$ lies in $\mathbb Q_p(\zeta_{p^r m})$ for some $r \ge 0$ and $p \nmid m$. By the fundamental theorem of finitely generated abelian groups, if $E / \mathbb Q_p$ is finite abelian with $G = \mathrm{Gal}(E / \mathbb Q_p) \cong \prod_{j=1}^s \mathbb Z / \ell_j^{r_j}\mathbb Z$, setting $H_j = \ker(G \twoheadrightarrow \mathbb Z / \ell_j^{r_j}\mathbb Z)$ expresses $E$ as the compositum of the cyclic prime-power extensions $E^{H_j} / \mathbb Q_p$ (since $\bigcap_j H_j = \{1\}$). Thus it suffices to embed every **cyclic extension $K / \mathbb Q_p$ of prime-power degree $\ell^r$** ($r \ge 1$) into a cyclotomic extension of $\mathbb Q_p$, splitting into three cases: $\ell \ne p$ (Proposition 5), $\ell = p > 2$ (Theorem 6), and $\ell = p = 2$ (Theorem 8). [Sutherland 2019, Lecture 20, pp. 2–8; Serre 1979, Ch. XIV, §§4, 7; Washington 1997, Ch. 14, pp. 321–331](../sources/SOURCES.md#ch11-kronecker-weber-sources)

### Step 1: Abelian Kummer equivariance and tame cyclic extensions ($\ell \ne p$)

**Lemma 4 (Kummer equivariance in an abelian tower) [Expository].** Let $F$ be a field of characteristic $0$, $n \ge 1$ an integer, and $F' = F(\zeta_n)$ where $\zeta_n$ is a primitive $n$-th root of unity, with cyclotomic character $\omega : \mathrm{Gal}(F' / F) \hookrightarrow (\mathbb Z / n\mathbb Z)^\times$ defined by $\tau(\zeta_n) = \zeta_n^{\omega(\tau)}$. Suppose $L / F'$ is a finite abelian extension of exponent dividing $n$, so that $L = F'(A^{1/n})$ for the Kummer subgroup $A = \{a \in F'^\times : a^{1/n} \subseteq L\}$ containing $(F'^\times)^n$, with canonical isomorphism $A / (F'^\times)^n \cong \mathrm{Hom}(\mathrm{Gal}(L / F'), \mu_n)$. If **$L$ is Galois and abelian over $F$**, then for every $a \in A$, every $\tau \in \mathrm{Gal}(F' / F)$, and any integer lift $\hat\omega(\tau) \equiv \omega(\tau) \pmod n$, one has $\tau(a) \in A$ and

$$
\tau(a)\, a^{-\hat\omega(\tau)} \in (F'^\times)^n .
$$

**Proof.** Choose $\alpha \in L^\times$ with $\alpha^n = a$, and lift $\tau \in \mathrm{Gal}(F' / F)$ to $\tau_L \in \mathrm{Gal}(L / F)$. Then $\tau_L(\alpha) \in L^\times$ satisfies $\tau_L(\alpha)^n = \tau(a)$, so $\tau(a) \in A$. Set $\beta = \tau_L(\alpha)\,\alpha^{-\hat\omega(\tau)} \in L^\times$. For every $\rho \in \mathrm{Gal}(L / F')$, write $\rho(\alpha) = \zeta_n^{c(\rho)}\alpha$ with $c(\rho) \in \mathbb Z$. Because **$\mathrm{Gal}(L / F)$ is abelian**, $\rho \tau_L = \tau_L \rho$, whence

$$
\rho\bigl(\tau_L(\alpha)\bigr) = \tau_L\bigl(\rho(\alpha)\bigr) = \tau_L(\zeta_n^{c(\rho)}\alpha) = \tau(\zeta_n)^{c(\rho)}\tau_L(\alpha) = \zeta_n^{\hat\omega(\tau)c(\rho)}\tau_L(\alpha) = \frac{\rho(\alpha^{\hat\omega(\tau)})}{\alpha^{\hat\omega(\tau)}}\,\tau_L(\alpha) .
$$

Rearranging gives $\rho(\beta) = \beta$ for all $\rho \in \mathrm{Gal}(L / F')$. By Galois theory of $L / F'$, $\beta \in F'^\times$, and raising to the $n$-th power gives $\tau(a)\,a^{-\hat\omega(\tau)} = \beta^n \in (F'^\times)^n$. $\square$

**Proposition 5 (Tame cyclic extensions of $\mathbb Q_p$, $\ell \ne p$) [Expository].** Let $p$ and $\ell \ne p$ be primes, and let $K / \mathbb Q_p$ be a cyclic extension of degree $\ell^r$ ($r \ge 1$). Then $e(K / \mathbb Q_p) \mid p - 1$ (in particular $K / \mathbb Q_2$ is unramified when $p = 2$), and $K \subseteq \mathbb Q_p(\zeta_{p m})$ for some positive integer $m$ coprime to $p$ (and $K \subseteq \mathbb Q_2(\zeta_m)$ with $2 \nmid m$ when $p = 2$).

**Proof.** Let $F \subseteq K$ be the maximal unramified subextension of $K / \mathbb Q_p$, of degree $f = [F : \mathbb Q_p]$ and ramification index $e = [K : F]$, so $ef = \ell^r$ and $p \nmid e$. By [§11.4.3.5.1 (Corollary)](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius), $F = \mathbb Q_p(\zeta_{p^f - 1})$. Since $-p$ is a uniformizer of $\mathbb Q_p$ (hence of the unramified extension $F$) and $p \nmid e$, [Theorem 2 of §11.4.3.5.3](11-tame-local-extension-models.md#normalizing-a-uniformizer-and-identifying-the-integer-ring) supplies a uniformizer $\varpi \in K$ and a unit $u \in \mathcal O_F^\times$ such that $\varpi^e = -p u$.

Because $u \in \mathcal O_F^\times$ and $p \nmid e$, the polynomial $X^e - u \in \mathcal O_F[X]$ has separable reduction over $\mathcal O_F / p\mathcal O_F = \mathbb F_{p^f}$, so its splitting field $F' = F(\mu_e, u^{1/e})$ over $F$ is unramified over $F$, hence unramified over $\mathbb Q_p$. By [§11.4.3.5.1](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius) again, $F' = \mathbb Q_p(\zeta_m)$ with $m = p^{f'} - 1$ ($p \nmid m$) is cyclic and abelian over $\mathbb Q_p$. Fix a root $u^{1/e} \in F'^\times$. Inside the compositum $E = K \cdot F'$, both $K / \mathbb Q_p$ and $F' / \mathbb Q_p$ are abelian Galois, so $E / \mathbb Q_p$ is abelian Galois; consequently **every intermediate field of $E / \mathbb Q_p$ is normal over $\mathbb Q_p$**. Put $\beta = \varpi / u^{1/e} \in E^\times$, so $\beta^e = -p$ and $M_0 := \mathbb Q_p(\beta) \subseteq E$ is normal over $\mathbb Q_p$. Since $X^e + p \in \mathbb Q_p[X]$ is Eisenstein at $p$, $[M_0 : \mathbb Q_p] = e$ and $M_0 / \mathbb Q_p$ is totally ramified; since $M_0 / \mathbb Q_p$ is normal, $X^e + p$ splits completely in $M_0$, so the root ratios $\mu_e$ all lie in $M_0$. Yet $\mathbb Q_p(\mu_e) / \mathbb Q_p$ is unramified ($p \nmid e$) while $M_0 / \mathbb Q_p$ is totally ramified, forcing $\mathbb Q_p(\mu_e) = \mathbb Q_p$—that is, $\mu_e \subseteq \mathbb Q_p^\times$. Reducing modulo $p$ injects $\mu_e(\mathbb Q_p) \hookrightarrow \mathbb F_p^\times$, proving **$e \mid p - 1$**.

If $p = 2$, $e \mid 1$ gives $e = 1$, so $K = F = \mathbb Q_2(\zeta_{2^f - 1})$. If $p > 2$, write $p - 1 = e d$ and set $\pi = \zeta_p - 1 \in \mathbb Q_p(\zeta_p)$. Evaluating $\Phi_p(X) = \prod_{j=1}^{p-1}(X - \zeta_p^j)$ at $X = 1$ with $(1 - \zeta_p^j)/(1 - \zeta_p) = 1 + \zeta_p + \dots + \zeta_p^{j-1} \equiv j \pmod\pi$ and $(-1)^{p-1} = 1$ gives

$$
p = \prod_{j=1}^{p-1}(1 - \zeta_p^j) = \pi^{p-1} \prod_{j=1}^{p-1}\frac{1 - \zeta_p^j}{1 - \zeta_p} = \pi^{p-1} w, \qquad w \equiv (p - 1)! \equiv -1 \pmod\pi
$$

by Wilson's theorem. Hence $-p / \pi^{p-1} = -w \equiv 1 \pmod\pi$ in $\mathbb Z_p[\zeta_p]$. Modulo $\pi$, the polynomial $Y^{p-1} - (-p / \pi^{p-1})$ reduces to $Y^{p-1} - 1$, which has the simple root $1 \in \mathbb F_p$ since $(p - 1)\cdot 1^{p-2} \equiv -1 \not\equiv 0 \pmod p$. By Hensel's lemma, there exists $v \in \mathbb Z_p[\zeta_p]^\times$ with $v^{p-1} = -p / \pi^{p-1}$, so $(\pi v)^{p-1} = -p$ and $(\pi v)^d \in \mathbb Q_p(\zeta_p)$ is a root of $X^e + p = 0$. Since all $e$ roots of $X^e + p$ differ by $\mu_e \subseteq \mathbb Q_p^\times$, $\beta \in \mathbb Q_p(\zeta_p)$, whence $\varpi = u^{1/e}\beta \in F'(\zeta_p) = \mathbb Q_p(\zeta_{p m})$ and $K = F(\varpi) \subseteq \mathbb Q_p(\zeta_{p m})$. $\square$

---

### Step 2: Wild cyclic extensions at odd primes ($\ell = p > 2$)

**Theorem 6 (Wild cyclic $p^r$-extensions of $\mathbb Q_p$ for odd $p$) [Expository].** Let $p > 2$ be an odd prime and $K / \mathbb Q_p$ a cyclic extension of degree $p^r$ ($r \ge 1$).

1. The field $\mathbb Q_p$ admits **no** Galois extension with Galois group $(\mathbb Z / p\mathbb Z)^3$.
2. One has $K \subseteq \mathbb Q_p\bigl(\zeta_{p^{r+1}(p^{p^r} - 1)}\bigr)$.

**Proof.** *Proof of (1) implies (2).* Let $U = \mathbb Q_p(\zeta_{p^{p^r} - 1})$ be the unique unramified cyclic extension of $\mathbb Q_p$ of degree $p^r$ ([§11.4.3.5.1](UNRAMIFIED_EXTENSIONS_AND_FROBENIUS_TEXTBOOK_EN.md#the-layer-and-its-frobenius)). In $\mathbb Q_p(\zeta_{p^{r+1}})$, $\mathrm{Gal}(\mathbb Q_p(\zeta_{p^{r+1}}) / \mathbb Q_p) \cong (\mathbb Z / p^{r+1}\mathbb Z)^\times \cong \mathbb Z / (p - 1)\mathbb Z \times \mathbb Z / p^r\mathbb Z$ (since $(1 + p)^{p^{r-1}} \equiv 1 + p^r \not\equiv 1 \pmod{p^{r+1}}$ by binomial induction for $p > 2$, giving an element of order $p^r$); let $C \subset \mathbb Q_p(\zeta_{p^{r+1}})$ be the fixed field of the unique subgroup of order $p - 1$, so $C / \mathbb Q_p$ is totally ramified and cyclic of degree $p^r$. Since $U / \mathbb Q_p$ is unramified and $C / \mathbb Q_p$ is totally ramified, $U \cap C = \mathbb Q_p$, and $M'_p := U \cdot C \subseteq \mathbb Q_p(\zeta_{p^{r+1}(p^{p^r} - 1)})$ has Galois group $H = \mathrm{Gal}(M'_p / \mathbb Q_p) \cong \mathbb Z / p^r\mathbb Z \times \mathbb Z / p^r\mathbb Z$ of order $p^{2r}$. Put $E = K \cdot M'_p$. Since $K$, $U$, and $C$ are abelian over $\mathbb Q_p$ of exponent dividing $p^r$, $G = \mathrm{Gal}(E / \mathbb Q_p)$ is a finite abelian $p$-group of exponent dividing $p^r$ admitting a surjective restriction homomorphism $G \twoheadrightarrow H$. If $G$ required $d \ge 3$ cyclic direct summands, $G / G^p \cong (\mathbb Z / p\mathbb Z)^d$ would have a quotient $(\mathbb Z / p\mathbb Z)^3$, contradicting (1). Hence $G$ has at most $2$ cyclic summands, each of order $\le p^r$, giving $\lvert G \rvert \le p^{2r} = \lvert H \rvert$; surjectivity of $G \twoheadrightarrow H$ forces $\lvert G \rvert = \lvert H \rvert$, $E = M'_p$, and $K \subseteq M'_p \subseteq \mathbb Q_p(\zeta_{p^{r+1}(p^{p^r} - 1)})$.

*Proof of (1).* Suppose toward a contradiction that $L_0 / \mathbb Q_p$ is Galois with $\mathrm{Gal}(L_0 / \mathbb Q_p) \cong (\mathbb Z / p\mathbb Z)^3$. Put $F' = \mathbb Q_p(\zeta_p)$ ($[F' : \mathbb Q_p] = p - 1$, uniformizer $\pi = \zeta_p - 1$, integer ring $\mathcal O = \mathbb Z_p[\zeta_p]$ with residue field $\mathcal O / \pi\mathcal O = \mathbb F_p$) and $L = L_0(\zeta_p)$. Since $\gcd(p - 1, p^3) = 1$, $L_0 \cap F' = \mathbb Q_p$, so $\mathrm{Gal}(L / \mathbb Q_p) \cong \mathrm{Gal}(L_0 / \mathbb Q_p) \times \mathrm{Gal}(F' / \mathbb Q_p)$ is **abelian** and $\mathrm{Gal}(L / F') \cong (\mathbb Z / p\mathbb Z)^3$. By Kummer theory and Lemma 4, $L = F'(A^{1/p})$ for a subgroup $(F'^\times)^p \subseteq A \subseteq F'^\times$ with $A / (F'^\times)^p \cong (\mathbb Z / p\mathbb Z)^3$ such that $\tau(a)\,a^{-\hat\omega(\tau)} \in (F'^\times)^p$ for all $a \in A$ and all $\tau \in \mathrm{Gal}(F' / \mathbb Q_p)$ ($\omega : \mathrm{Gal}(F' / \mathbb Q_p) \xrightarrow{\sim} \mathbb F_p^\times$).

First, normalize valuations and leading digits. Every $\tau \in \mathrm{Gal}(F' / \mathbb Q_p)$ preserves the normalized $\pi$-adic valuation $v_\pi$, so $v_\pi(\tau(a)\,a^{-\hat\omega(\tau)}) = (1 - \hat\omega(\tau))v_\pi(a) \equiv 0 \pmod p$. Because **$p > 2$**, choosing $\tau$ with $\omega(\tau) \equiv -1 \not\equiv 1 \pmod p$ gives $2v_\pi(a) \equiv 0 \pmod p$, hence $p \mid v_\pi(a)$. Multiplying $a$ by $\pi^{-v_\pi(a)} \in (F'^\times)^p$ reduces to $v_\pi(a) = 0$ ($a \in \mathcal O^\times$). Choosing $c \in \{1, \dots, p - 1\}$ with $a \equiv c \pmod\pi$ and noting $c^p \equiv c \pmod p$ (hence $\pmod\pi$), replacing $a$ by $a c^{-p}$ moves the representative into the principal unit group $U_1 = 1 + \pi\mathcal O$ without changing its class in $A / (F'^\times)^p$. Moreover $U_1 \cap (F'^\times)^p = U_1^p$ (if $x \in F'^\times$ has $x^p \in U_1$, then $p v_\pi(x) = 0 \implies x \in \mathcal O^\times$, and $1 \equiv x^p \equiv x \pmod\pi \implies x \in U_1$). Thus $A / (F'^\times)^p$ embeds as a subgroup of $U_1 / U_1^p$.

Second, we verify by hand that **$U_1^p = U_{p+1} := 1 + \pi^{p+1}\mathcal O$**. From $\Phi_p(1 + \pi) = p + \sum_{k=2}^{p-1}\binom{p}{k}\pi^{k-1} + \pi^{p-1} = 0$ and $v_\pi\bigl(\binom{p}{k}\pi^{k-1}\bigr) = (p - 1) + k - 1 \ge p$ ($2 \le k \le p - 1$), we have $p = \pi^{p-1} w_0$ with $w_0 \equiv -1 \pmod\pi$ (in particular $p \equiv -\pi^{p-1} \pmod{\pi^p}$). For any $u = 1 + x\pi \in U_1$ ($x \in \mathcal O$),

$$
u^p = 1 + p x\pi + \sum_{k=2}^{p-1}\binom{p}{k}x^k\pi^k + x^p\pi^p \equiv 1 - x\pi^p + x^p\pi^p = 1 + (x^p - x)\pi^p \equiv 1 \pmod{\pi^{p+1}}
$$

because $v_\pi\bigl(\binom{p}{k}\pi^k\bigr) = p - 1 + k \ge p + 1$ for $k \ge 2$ and $x^p \equiv x \pmod\pi$ in $\mathcal O / \pi\mathcal O = \mathbb F_p$; thus $U_1^p \subseteq U_{p+1}$. Conversely, given $1 + \pi^{p+1} z \in U_{p+1}$ ($z \in \mathcal O$), search for $1 + \pi^2 X \in U_2 \subseteq U_1$ ($X \in \mathcal O$) satisfying $(1 + \pi^2 X)^p = 1 + \pi^{p+1} z$. Dividing by $\pi^{p+1}$ (using $p\pi^2 / \pi^{p+1} = w_0$, $v_\pi(\binom{p}{k}\pi^{2k}) = p - 1 + 2k \ge p + 3$ for $2 \le k \le p - 1$, and $2p \ge p + 3$ for $p \ge 3$) gives the polynomial equation

$$
F(X) := w_0 X + \sum_{k=2}^{p-1} \frac{\binom{p}{k}\pi^{2k}}{\pi^{p+1}} X^k + \pi^{p-1} X^p - z = 0 \qquad \text{in } \mathcal O[X] ,
$$

which reduces modulo $\pi$ to $-X - \bar z = 0$ with $F'(X) \equiv w_0 \equiv -1 \not\equiv 0 \pmod\pi$. By Hensel's lemma, $F(X) = 0$ has a root $X \in \mathcal O$, proving $U_{p+1} \subseteq U_1^p$ and hence $U_1 / U_1^p = U_1 / U_{p+1}$.

Third, bound the $\omega$-eigenspace inside $U_1 / U_{p+1}$. Let $a \in U_1$ satisfy $\tau(a) \equiv a^{\hat\omega(\tau)} \pmod{\pi^{p+1}}$ for all $\tau$. Write $a \equiv 1 + b\pi \pmod{\pi^2}$ with $0 \le b < p$; since $\zeta_p = 1 + \pi$ satisfies $\tau(\zeta_p) = \zeta_p^{\hat\omega(\tau)}$, the quotient $a' = a\zeta_p^{-b}$ lies in $U_2 = 1 + \pi^2\mathcal O$ and still satisfies $\tau(a') \equiv (a')^{\hat\omega(\tau)} \pmod{\pi^{p+1}}$. Suppose $a' \notin U_{p+1}$, and let $t \in \{2, \dots, p\}$ be minimal such that $a' \equiv 1 + c\pi^t \pmod{\pi^{t+1}}$ with $c \in \{1, \dots, p - 1\}$. Because $\tau(\pi) = (1 + \pi)^{\hat\omega(\tau)} - 1 \equiv \hat\omega(\tau)\pi \pmod{\pi^2}$, we have $\tau(\pi^t) \equiv \hat\omega(\tau)^t \pi^t \pmod{\pi^{t+1}}$ while $(1 + c\pi^t)^{\hat\omega(\tau)} \equiv 1 + c\hat\omega(\tau)\pi^t \pmod{\pi^{t+1}}$ ($2t \ge 4 > t$). Reducing $\tau(a') \equiv (a')^{\hat\omega(\tau)} \pmod{\pi^{p+1}}$ modulo $\pi^{t+1}$ ($t + 1 \le p + 1$) and cancelling $c \not\equiv 0 \pmod p$ yields

$$
x^t \equiv x \pmod p \qquad \text{for every } x \in \mathbb F_p^\times .
$$

Thus the polynomial $X^t - X \in \mathbb F_p[X]$ of degree $t$ vanishes at all $p$ elements of $\mathbb F_p$, forcing **$t = p$**! Therefore $a' \in U_p = 1 + \pi^p\mathcal O$, so $a \in \langle \zeta_p, 1 + \pi^p \rangle U_{p+1}$. Consequently $A / (F'^\times)^p$ embeds into $\langle \zeta_p, 1 + \pi^p \rangle U_{p+1} / U_{p+1}$, which has order at most $p^2 < p^3$, a contradiction. $\square$

---

### Step 3: Wild cyclic extensions at the even prime ($\ell = p = 2$)

At $p = 2$, the proof of Theorem 6 cannot be copied verbatim because $\mathbb F_2^\times = \{1\}$ has no nontrivial cyclotomic character $\omega \ne 1$ to separate filtration layers. Instead, two elementary $2$-adic facts—the structure of $\mathbb Q_2^\times / (\mathbb Q_2^\times)^2$ and the norm obstruction $-1 \notin N_{\mathbb Q_2(i)/\mathbb Q_2}(\mathbb Q_2(i)^\times)$ preventing $\mathbb Q_2(i)$ from embedding into any cyclic quartic extension—finish the proof in a dozen lines without any computer enumeration of quartic fields. [Sutherland 2019, Lecture 20, Theorem 20.17, p. 8; Serre 1979, Ch. XIV, §4, Lemma 3, p. 214](../sources/SOURCES.md#ch11-kronecker-weber-sources)

**Theorem 7 (Wild cyclic $2^r$-extensions of $\mathbb Q_2$ and the local Kronecker–Weber theorem) [Expository].**

1. *(Squares in $\mathbb Q_2^\times$.)* One has $(\mathbb Z_2^\times)^2 = 1 + 8\mathbb Z_2$ and $\mathbb Q_2^\times / (\mathbb Q_2^\times)^2 = \langle -1, 5, 2 \rangle \cong (\mathbb Z / 2\mathbb Z)^3$. In particular, every finite abelian $2$-extension of $\mathbb Q_2$ has Galois group generated by at most $3$ cyclic summands, and all $7$ quadratic extensions of $\mathbb Q_2$ lie inside $\mathbb Q_2(\zeta_{24}) = \mathbb Q_2(\zeta_3, \zeta_8)$.
2. *(Cyclic quartic norm obstruction.)* If $F$ is a field of characteristic $\ne 2$ and a quadratic extension $E / F$ embeds into a cyclic quartic extension $M / F$ ($\mathrm{Gal}(M / F) \cong \mathbb Z / 4\mathbb Z$), then $-1 \in N_{E/F}(E^\times)$. In particular, $\mathbb Q_2(i)$ embeds into **no** cyclic quartic extension of $\mathbb Q_2$.
3. *(Cyclic $2^r$-extensions of $\mathbb Q_2$.)* Every cyclic extension $K / \mathbb Q_2$ of degree $2^r$ ($r \ge 1$) satisfies

$$
K \subseteq \mathbb Q_2\bigl(\zeta_{2^{r+2}(2^{2^r} - 1)}\bigr) .
$$

4. *(Local Kronecker–Weber theorem for all primes $p$.)* For every prime $p$ and every finite abelian extension $L / \mathbb Q_p$, there exist integers $r \ge 0$ and $m \ge 1$ with $p \nmid m$ such that $L \subseteq \mathbb Q_p(\zeta_{p^r m})$.

**Proof.** (1) Every odd integer satisfies $(2k + 1)^2 = 4k(k + 1) + 1 \equiv 1 \pmod 8$, so $(\mathbb Z_2^\times)^2 \subseteq 1 + 8\mathbb Z_2$. Conversely, for $1 + 8c \in 1 + 8\mathbb Z_2$ ($c \in \mathbb Z_2$), $(1 + 2X)^2 = 1 + 8c$ simplifies to $P(X) := X^2 + X - 2c = 0$; since $P(0) \equiv 0 \pmod 2$ and $P'(0) = 1 \not\equiv 0 \pmod 2$, Hensel's lemma gives a root $X \in \mathbb Z_2$, proving $(\mathbb Z_2^\times)^2 = 1 + 8\mathbb Z_2$. Since $\mathbb Z_2^\times / (1 + 8\mathbb Z_2) \cong (\mathbb Z / 8\mathbb Z)^\times = \{\pm 1, \pm 5\} \cong (\mathbb Z / 2\mathbb Z)^2$ and $\mathbb Q_2^\times = 2^{\mathbb Z} \times \mathbb Z_2^\times$, it follows that $\mathbb Q_2^\times / (\mathbb Q_2^\times)^2 = \langle -1, 5, 2 \rangle \cong (\mathbb Z / 2\mathbb Z)^3$. By quadratic Kummer theory, $\mathbb Q_2$ has no $(\mathbb Z / 2\mathbb Z)^4$ extension, so if $G$ is the Galois group of any finite abelian $2$-extension of $\mathbb Q_2$, $G / G^2 \cong (\mathbb Z / 2\mathbb Z)^d$ forces $d \le 3$. Since $i = \zeta_8^2$, $\sqrt{2} = \zeta_8 + \zeta_8^{-1}$, and $(2\zeta_3 + 1)^2 = -3 \equiv 5 \pmod 8$ (so $-3 / 5 \in 1 + 8\mathbb Z_2 = (\mathbb Z_2^\times)^2$ and $\mathbb Q_2(\sqrt{5}) = \mathbb Q_2(\zeta_3)$), all $7$ quadratic extensions lie in $\mathbb Q_2(\zeta_3, \zeta_8) = \mathbb Q_2(\zeta_{24})$.

(2) Let $\mathrm{Gal}(M / F) = \langle \sigma \rangle \cong \mathbb Z / 4\mathbb Z$, so $E = M^{\langle \sigma^2 \rangle}$. Pick $x \in M \setminus E$; then $\sigma^2(x) \ne x$, so $\alpha := x - \sigma^2(x) \in M^\times$ satisfies $\sigma^2(\alpha) = \sigma^2(x) - \sigma^4(x) = -\alpha$. Put $u = \sigma(\alpha) / \alpha \in M^\times$. Since $\sigma^2(u) = \sigma^3(\alpha) / \sigma^2(\alpha) = (-\sigma(\alpha)) / (-\alpha) = u$, we have $u \in M^{\langle \sigma^2 \rangle} = E^\times$, and

$$
N_{E/F}(u) = u\,\sigma(u) = \frac{\sigma(\alpha)}{\alpha}\cdot\frac{\sigma^2(\alpha)}{\sigma(\alpha)} = \frac{\sigma^2(\alpha)}{\alpha} = -1 .
$$

For $F = \mathbb Q_2$ and $E = \mathbb Q_2(i)$, if $a^2 + b^2 = -1$ had a solution $(a, b) \in \mathbb Q_2^2$, clearing the largest power of $2$ in the denominators would produce $(X, Y, Z) \in \mathbb Z_2^3$, not all in $2\mathbb Z_2$, with $X^2 + Y^2 + Z^2 = 0$; modulo $4$, squares lie in $\{0, 1\}$, and no triple in $\{0, 1\}^3 \setminus \{(0, 0, 0)\}$ sums to $0 \bmod 4$. Thus $-1 \notin N_{\mathbb Q_2(i)/\mathbb Q_2}(\mathbb Q_2(i)^\times)$.

(3) Let $U = \mathbb Q_2(\zeta_{2^{2^r} - 1})$ (unramified cyclic of degree $2^r$) and $C_{r+2} = \mathbb Q_2(\zeta_{2^{r+2}})$ (totally ramified of degree $\varphi(2^{r+2}) = 2^{r+1}$, with Galois group $(\mathbb Z / 2^{r+2}\mathbb Z)^\times = \langle -1 \rangle \times \langle 5 \rangle \cong \mathbb Z / 2\mathbb Z \times \mathbb Z / 2^r\mathbb Z$; notice $\mathbb Q_2(i) = \mathbb Q_2(\zeta_4) \subseteq C_{r+2}$ since $r + 2 \ge 3$). Because $U \cap C_{r+2} = \mathbb Q_2$, the compositum $M_2 := U \cdot C_{r+2} \subseteq \mathbb Q_2(\zeta_{2^{r+2}(2^{2^r} - 1)})$ has Galois group

$$
H = \mathrm{Gal}(M_2 / \mathbb Q_2) \cong \mathbb Z / 2\mathbb Z \times \mathbb Z / 2^r\mathbb Z \times \mathbb Z / 2^r\mathbb Z \qquad \bigl(\lvert H \rvert = 2^{2r+1}\bigr) .
$$

Form $E = K \cdot M_2$. Its Galois group $G = \mathrm{Gal}(E / \mathbb Q_2)$ is a finite abelian $2$-group of exponent dividing $2^r$, generated by at most $3$ cyclic factors by (1), with a surjective restriction homomorphism $\pi : G \twoheadrightarrow H$. Write

$$
G \cong \mathbb Z / 2^{a_1}\mathbb Z \times \mathbb Z / 2^{a_2}\mathbb Z \times \mathbb Z / 2^{a_3}\mathbb Z \qquad (0 \le a_1 \le a_2 \le a_3 \le r) .
$$

Because $\pi$ induces a surjection $G / G^2 \twoheadrightarrow H / H^2 \cong (\mathbb Z / 2\mathbb Z)^3$, all three exponents satisfy $a_j \ge 1$. Suppose $a_1 \ge 2$, so $4 \mid 2^{a_j}$ for $j = 1, 2, 3$. Writing $G$ additively with generators $e_1, e_2, e_3$ of orders $2^{a_j} \ge 4$, let $\chi : G \twoheadrightarrow \mathbb Z / 2\mathbb Z$ be the surjective homomorphism with fixed field $E^{\ker\chi} = \mathbb Q_2(i) \subseteq M_2 \subseteq E$. Defining $\psi : G \to \mathbb Z / 4\mathbb Z$ on generators by $\psi(e_j) = 1 \bmod 4$ if $\chi(e_j) = 1 \bmod 2$ and $0 \bmod 4$ otherwise gives a well-defined **surjective** homomorphism (since $4 \mid 2^{a_j}$ and at least one $\chi(e_j)$ is odd) satisfying $(\psi \bmod 2) = \chi$. Then $E^{\ker\psi} / \mathbb Q_2$ is a cyclic quartic extension containing $E^{\ker\chi} = \mathbb Q_2(i)$, contradicting (2)! Hence **$a_1 = 1$**, giving $\lvert G \rvert = 2^{1 + a_2 + a_3} \le 2^{2r+1} = \lvert H \rvert$. Surjectivity of $\pi : G \twoheadrightarrow H$ forces $\lvert G \rvert = \lvert H \rvert$, $E = M_2$, and $K \subseteq M_2 \subseteq \mathbb Q_2(\zeta_{2^{r+2}(2^{2^r} - 1)})$.

(4) Decomposing any finite abelian $L / \mathbb Q_p$ as a compositum of cyclic $\ell_j^{r_j}$-extensions $K_j / \mathbb Q_p$ and applying Proposition 5 ($\ell_j \ne p$), Theorem 6 ($\ell_j = p > 2$), or (3) ($\ell_j = p = 2$) places each $K_j$ inside $\mathbb Q_p(\zeta_{p^{s_j} m_j})$ ($p \nmid m_j$), hence $L$ inside $\mathbb Q_p(\zeta_{p^r m})$ with $r = \max_j s_j$ and $m = \operatorname{lcm}_j m_j$ ($p \nmid m$). $\square$

---

## Global Kronecker–Weber, conductor descent, and the archive's `FW.embed` chain

We now glue the local theorem globally by elementary inertia counting (`[Expository]`, Theorem 8), and then read the archive's complete formal route (`[Lean, read]`, Proposition 9 through Theorem 13) from `exists_le_rayClassField` (`[Lean]`) through `CF.kw`, `CF.cycDescend`, `CF.kwRam` / `CF.kwAbsRam`, and `FW.embCyc` / `FW.embed`.

### Step 1: Classical local-to-global cyclotomic gluing [Expository]

**Theorem 8 (Global Kronecker–Weber theorem with ramification-prime control; [Sutherland 2019, Lecture 20, Theorems 20.1–20.2 & Proposition 20.3, pp. 1–2; Washington 1997, Ch. 14, pp. 321–331](../sources/SOURCES.md#ch11-kronecker-weber-sources)) [Expository].** Let $K / \mathbb Q$ be a finite abelian extension, and let $S = \{p \text{ prime} : p \mid D_K\}$ be the finite set of rational primes that ramify in $K$. Then there exist positive integers $(n_p)_{p \in S}$ such that, setting $N = \prod_{p \in S} p^{n_p}$, one has

$$
K \subseteq \mathbb Q(\zeta_N) .
$$

In particular, if $M \ge 1$ and $K / \mathbb Q$ is unramified at every prime $p \nmid M$, then $K \subseteq \mathbb Q(\zeta_{M^n})$ for $n = \max(\{0\} \cup \{n_p : p \in S\})$.

**Proof.** If $S = \emptyset$, Theorem 1(2) gives $[K : \mathbb Q] = 1$, so $K = \mathbb Q = \mathbb Q(\zeta_1)$ ($N = 1$, $n = 0$). Assume $S \ne \emptyset$. For each $p \in S$, choose a prime ideal $\mathfrak p \mid p$ of $\mathcal O_K$. The completion $K_{\mathfrak p} / \mathbb Q_p$ is finite abelian ($\mathrm{Gal}(K_{\mathfrak p} / \mathbb Q_p) \cong D_{\mathfrak p}(K / \mathbb Q) \le \mathrm{Gal}(K / \mathbb Q)$), so Theorem 7(4) supplies integers $n_p \ge 1$ (replacing $n_p = 0$ by $1$ if needed) and $m_p \ge 1$ with $p \nmid m_p$ such that $K_{\mathfrak p} \subseteq \mathbb Q_p(\zeta_{p^{n_p} m_p})$. Put $N = \prod_{p \in S} p^{n_p}$ and form the compositum $L = K \cdot \mathbb Q(\zeta_N)$, which is finite Galois and **abelian** over $\mathbb Q$. We bound the unique inertia group $I_q(L / \mathbb Q) \le \mathrm{Gal}(L / \mathbb Q)$ at every rational prime $q$:

- *Primes $q \notin S$ ($q \nmid N$).* Both $K / \mathbb Q$ (since $q \nmid D_K$, Lemma 2(2)) and $\mathbb Q(\zeta_N) / \mathbb Q$ (since $q \nmid N$, so $X^N - 1$ is separable mod $q$) are unramified at $q$. For any prime $\mathfrak Q \mid q$ of $\mathcal O_L$ and $\sigma \in I_{\mathfrak Q}(L / \mathbb Q)$, Lemma 2(3) (`ineMap`) maps $\sigma|_K \in I_{\mathfrak Q \cap \mathcal O_K}(K / \mathbb Q) = \{1\}$ and $\sigma|_{\mathbb Q(\zeta_N)} \in I_{\mathfrak Q \cap \mathbb Z[\zeta_N]}(\mathbb Q(\zeta_N) / \mathbb Q) = \{1\}$; fixing both $K$ and $\mathbb Q(\zeta_N)$, $\sigma$ is the identity on $L = K \cdot \mathbb Q(\zeta_N)$. Hence $I_q(L / \mathbb Q) = \{1\}$.
- *Primes $p \in S$ ($N = p^{n_p} N'_p$, $p \nmid N'_p$).* Choose a prime $\mathfrak P$ of $\mathcal O_L$ over $\mathfrak p$. Inside an algebraic closure $\overline{\mathbb Q_p}$, the completion $L_{\mathfrak P} = K_{\mathfrak p} \cdot \mathbb Q_p(\zeta_N)$ lies in $\mathbb Q_p(\zeta_{p^{n_p} m'_p})$ where $m'_p := \operatorname{lcm}(m_p, N'_p)$ is coprime to $p$. Set $U_p = \mathbb Q_p(\zeta_{m'_p})$. Since $p \nmid m'_p$, $U_p / \mathbb Q_p$ is unramified ($e(U_p / \mathbb Q_p) = 1$), while $[U_p(\zeta_{p^{n_p}}) : U_p] \le [\mathbb Q_p(\zeta_{p^{n_p}}) : \mathbb Q_p] = \varphi(p^{n_p})$. By Lemma 2(1) and tower multiplicativity ([§11.4.3.25](11-ramification-residue-tower.md#114325-ramification-indices-and-residue-degrees-in-towers)),

$$
\lvert I_p(L / \mathbb Q) \rvert = e(L_{\mathfrak P} / \mathbb Q_p) \le e\bigl(U_p(\zeta_{p^{n_p}}) / \mathbb Q_p\bigr) = e\bigl(U_p(\zeta_{p^{n_p}}) / U_p\bigr) \le [U_p(\zeta_{p^{n_p}}) : U_p] \le \varphi(p^{n_p}) .
$$

Because **$\mathrm{Gal}(L / \mathbb Q)$ is abelian**, every prime of $\mathcal O_L$ above $p$ has the same inertia group $I_p(L / \mathbb Q)$, and Theorem 3(1) (`minkGen`) expresses $\mathrm{Gal}(L / \mathbb Q)$ as the subgroup generated by $\{I_p(L / \mathbb Q) : p \in S\}$. In a commutative group, the order of the subgroup generated by finitely many subgroups is at most the product of their orders:

$$
[L : \mathbb Q] = \bigl\lvert \mathrm{Gal}(L / \mathbb Q) \bigr\rvert = \Bigl\lvert \Big\langle \bigcup_{p \in S} I_p(L / \mathbb Q) \Big\rangle \Bigr\rvert \le \prod_{p \in S} \lvert I_p(L / \mathbb Q) \rvert \le \prod_{p \in S} \varphi(p^{n_p}) = \varphi(N) = [\mathbb Q(\zeta_N) : \mathbb Q] .
$$

Since $\mathbb Q(\zeta_N) \subseteq L$, equality holds throughout, forcing $L = \mathbb Q(\zeta_N)$ and $K \subseteq \mathbb Q(\zeta_N)$. Finally, if $S \subseteq \{p : p \mid M\}$, then $N = \prod_{p \in S} p^{n_p}$ divides $\prod_{p \mid M} p^n \mid M^n$ for $n = \max_{p \in S} n_p$, so $\zeta_N = \zeta_{M^n}^{M^n / N} \in \mathbb Q(\zeta_{M^n})$ and $K \subseteq \mathbb Q(\zeta_{M^n})$. $\square$

---

### Step 2: The archive's global ray-class-field and Bauer-splitting route (`CF.kw`, `CF.kwHom`, `CF.kwAbs`) [Lean, read]

Instead of proving local Kronecker–Weber first and gluing locally to globally, `GaloisLibrary/ClassFieldRamification/` already sits downstream of `GroundTheory/GlobalFields/` (global class field theory and Tate's thesis). It derives `CF.kw` by comparing prime splitting in ray class fields over $\mathbb Q$ against prime splitting in $\mathbb Q(\zeta_N)$ via Chebotarev's density theorem.

**Proposition 9 (Cyclotomic inertia and decomposition groups; `CycInertia.lean:11–114` and `CycIne.lean:8–40`, `CF.cycIne`).** [Lean, read] Let $N \ge 1$, let $C$ be a number field with `IsCyclotomicExtension {N} ℚ C` and primitive $N$-th root $\zeta \in C$, let $p$ be a rational prime with $N = p^v N'_p$ ($p \nmid N'_p$, $N'_p = \operatorname{ordCompl}[p]\,N$), and let $w$ be a prime ideal of $\mathcal O_C$ containing $p$. Under $\chi_N = \mathrm{galEquivZMod}\,N\,C : \mathrm{Gal}(C / \mathbb Q) \xrightarrow{\sim} (\mathbb Z / N\mathbb Z)^\times$:

1. (`KStar.Ram.map_inertia_eq` and `CF.cycIne.1`) $\chi_N\bigl(I_w(C / \mathbb Q)\bigr) = \operatorname{inertiaUnits}(N, p)$; equivalently, for $\sigma(\zeta) = \zeta^a$,

$$
\sigma \in I_w(C / \mathbb Q) \iff a \equiv 1 \pmod{N'_p} .
$$

2. (`KStar.Ram.map_stabilizer_eq` and `CF.cycIne.2`) $\chi_N\bigl(D_w(C / \mathbb Q)\bigr) = \operatorname{decompUnits}(N, p)$; equivalently,

$$
\sigma \in D_w(C / \mathbb Q) \iff \exists i \in \mathbb N,\ a \equiv p^i \pmod{N'_p} .
$$

**Proof.** (`CycInertia.lean:11–114`) Set $\eta = \zeta^{p^v} \in \mathcal O_C$, a primitive $N'_p$-th root of unity (`:50–52`). Because $\gcd(p^{f(w/p)}, N'_p) = 1$, the reduction $\bar\eta \in \mathcal O_C / w$ remains a primitive $N'_p$-th root of unity (`idealQuotient_mk`, `:53–57`). If $\sigma \in \mathrm{Gal}(C / \mathbb Q)$ acts on $\mathcal O_C / w$ as $x \mapsto x^{p^i}$ (`cycInertia_key`, `:44–65`), evaluating on $\eta$ gives $\bar\eta^{\chi_N(\sigma)} = \bar\eta^{p^i}$, whence $\chi_N(\sigma) \equiv p^i \pmod{N'_p}$!

- For (1) (`map_inertia_eq`, `:71–85`), every $\sigma \in I_w(C / \mathbb Q)$ acts trivially on $\mathcal O_C / w$ ($i = 0$), so $\chi_N(I_w(C / \mathbb Q)) \subseteq \operatorname{inertiaUnits}(N, p) = \ker\bigl((\mathbb Z / N\mathbb Z)^\times \to (\mathbb Z / N'_p\mathbb Z)^\times\bigr)$ (`:76–81`). By `cycInertia_ef` (`:28–42`, wrapping Mathlib's `IsCyclotomicExtension.Rat.ramificationIdxIn_eq`), $\lvert I_w(C / \mathbb Q) \rvert = e(w / p) = \varphi(p^v)$, while `cycInertia_card_comap` (`:11–26`) computes $\lvert \operatorname{inertiaUnits}(N, p) \rvert = \varphi(N) / \varphi(N'_p) = \varphi(p^v)$, forcing equality (`:82–84`).
- For (2) (`map_stabilizer_eq`, `:88–114`), every $\sigma \in D_w(C / \mathbb Q)$ induces an $\mathbb F_p$-automorphism of the finite field $\mathcal O_C / w$, which is $x \mapsto x^{p^i}$ for some $i \in \mathbb N$ (`FiniteField.exists_forall_apply_eq_pow`, `:97–102`), so `cycInertia_key` places $\chi_N(\sigma)$ in $\operatorname{decompUnits}(N, p)$ (`:103–109`). Comparing $\lvert D_w(C / \mathbb Q) \rvert = e(w / p) f(w / p) = \varphi(p^v) \cdot \operatorname{ord}_{N'_p}(p) = \lvert \operatorname{decompUnits}(N, p) \rvert$ (`:110–113`) gives equality. `CF.cycIne` (`CycIne.lean:8–40`) translates both subgroup identities into modular congruences on $a \in \mathbb N$ with $\sigma(\zeta) = \zeta^a$. $\square$

**Lemma 10 (Bauer's splitting inclusion and ray-class-field containment; `Cheb.lean:8–43`, `BauerFixIff.lean:11–108`, `SplitCyc.lean:8–44`, `RayPrime.lean:9–41`, `ExistsPrimeMemOfMem.lean:11–86`).** [Lean, read, over Chebotarev density `hasDirichletDensity_setOf_exists_arithFrobAt_mem` and ray-class-field reciprocity `isAbelianGalois_rayClassField`, `splitsCompletely_rayClassField_iff` [Lean]]

1. (`CF.cheb` and `CF.bauer`) Let $K$ be a number field, $\Omega$ a $K$-field, $A, C \subseteq \Omega$ finite Galois number-field extensions of $K$, and $T$ a finite set of nonzero prime ideals of $\mathcal O_K$. If every prime $v \notin T$ that splits completely in $C$ also splits completely in $A$, then $A \le C$.
2. (`CF.splitCyc` and `CF.rayPrime`) Let $\mathfrak m$ be a global modulus of $\mathbb Q$ (`GroundTheory.Global.Modulus ℚ`) and $N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal}) > 0$. If a prime $v \in \operatorname{Spec}(\mathcal O_{\mathbb Q}) \setminus \{0\}$ lying over the rational prime $p \nmid N$ splits completely in $\mathbb Q(\zeta_N)$, then $p \equiv 1 \pmod N$, $v \nmid \mathfrak m.\mathrm{ideal}$, and $v$ represents the trivial class $\mathfrak m.\mathrm{primeClass}(v) = 1$ in $\mathfrak m.\mathrm{IdealRayClassGroup}$.
3. (`CF.kwRay`) Consequently, for every modulus $\mathfrak m$ of $\mathbb Q$, algebraically closed characteristic-$0$ field $\Omega$, and primitive $N$-th root $\zeta \in \Omega$ ($N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal})$), one has $\mathfrak m.\mathrm{rayClassField}\,\Omega \le \mathbb Q(\zeta)$.

**Proof.** (1) (`Cheb.lean:8–43` and `BauerFixIff.lean:11–108`) Set $E = A \sqcup C \subseteq \Omega$, which is finite Galois over $K$ (`:93–100`). To prove $A \le C$, Galois theory of $E / C$ reduces to showing that every $\tau \in \mathrm{Gal}(E / C)$ restricts trivially to $A$ (`:101–108`). View $\sigma = \tau \in \mathrm{Gal}(E / K)$. In `Cheb.lean:12–43`, the conjugacy class $\mathcal C_\sigma \subseteq \mathrm{Gal}(E / K)$ has positive Dirichlet density $\lvert \mathcal C_\sigma \rvert / \lvert \mathrm{Gal}(E / K) \rvert > 0$ (`hasDirichletDensity_setOf_exists_arithFrobAt_mem`, `:16–21`); since finite sets have density $0$, there exists an unramified prime $v \notin T$ and $w' \mid v$ in $\mathcal O_E$ whose arithmetic Frobenius is $\sigma$ (`:22–43`, conjugating $w$ to $w' = c^{-1} \cdot w$). In `bauer_fix_iff` (`:11–50`), for any intermediate field $K \subseteq M \subseteq E$, comparing stabilizer cardinalities $\lvert D_{w'}(E / K) \rvert = e(w' \cap \mathcal O_M / v)\, f(w' \cap \mathcal O_M / v) \cdot \lvert D_{w'}(E / M) \rvert$ proves that $D_{w'}(E / K)$ fixes $M$ pointwise if and only if $e(w' \cap \mathcal O_M / v)\, f(w' \cap \mathcal O_M / v) = 1$. Since $w' / v$ is unramified, $D_{w'}(E / K) = \langle \sigma \rangle$ (`stabilizer_eq_zpowers_arithFrobAt`, `:62–73`). Because $\sigma$ fixes $C$, `bauer_fix_iff` gives $e \cdot f = 1$ in $C$ at $v$, hence $v$ splits completely in $C$ since $C / K$ is Galois (`:74–85`). By hypothesis, $v$ splits completely in $A$, so `bauer_fix_iff` in reverse shows $\sigma \in D_{w'}(E / K)$ fixes $A$ pointwise (`:86–88`).

(2) (`SplitCyc.lean:8–44` and `RayPrime.lean:9–41`) If $v$ (over $p \nmid N$) splits completely in $C = \mathbb Q(\zeta_N)$, any prime $P \mid v$ in $\mathcal O_C$ satisfies $f(P / v) = 1$, and $f(v / (p)) = 1$ since $\mathbb Z \twoheadrightarrow \mathcal O_{\mathbb Q}$, so $1 = f(P / (p)) = \operatorname{ord}_N(p)$ (`IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd`, `SplitCyc.lean:41–44`), giving $p \equiv 1 \pmod N$. Writing $p - 1 = N c$ and noting $N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal}) \in \mathfrak m.\mathrm{ideal}$ (`Ideal.absNorm_mem`, `RayPrime.lean:16–21`), we get $p - 1 \in \mathfrak m.\mathrm{ideal}$, which implies $v \nmid \mathfrak m.\mathrm{ideal}$ (else $p \in v$ and $p - 1 \in v$ would force $1 \in v$, `:22–27`). Crucially, the rational unit $u = p \in \mathbb Q^\times$ satisfies **both** local congruence conditions of $\mathfrak m.\mathrm{rayUnits}$ (`:29–36`): at every finite place $w \mid \mathfrak m.\mathrm{ideal}$, $u - 1 = p - 1 \in \mathfrak m.\mathrm{ideal} \subseteq w^{\mathfrak m(w)}$ (`:33–35`), and at every infinite place of $\mathbb Q$, **$p > 0$ is automatically positive** (`hp.pos`, `:36`)! Since $v = (p)\mathcal O_{\mathbb Q}$ (`RayPrimeSpan.lean:3–20`), $v$ lies in the principal ray, giving $\mathfrak m.\mathrm{primeClass}(v) = 1$ (`:37–41`).

(3) (`ExistsPrimeMemOfMem.lean:43–86`) Apply (1) (`CF.bauer`) with $K = \mathbb Q$, $A = \mathfrak m.\mathrm{rayClassField}\,\Omega$ (Galois over $\mathbb Q$ by `isAbelianGalois_rayClassField`, `:54`), $C = \mathbb Q(\zeta)$ (Galois over $\mathbb Q$ via `cyc_adjoin`, `:34–41, 51–53`), and the finite exceptional set $T = \{v : v \mid \mathfrak m.\mathrm{ideal}\} \cup \{v : v \mid (N)\}$ (`:55–61`). For $v \notin T$ splitting completely in $\mathbb Q(\zeta)$, `exists_prime_mem_of_mem` (`:11–32`) extracts the rational prime $p \in v$ with $p \nmid N$ (`:66–73`); (2) gives $p \equiv 1 \pmod N$ and $\mathfrak m.\mathrm{primeClass}(v) = 1$ (`:74–85`); and `splitsCompletely_rayClassField_iff` (`RayClassField.lean:147–152`) concludes that $v$ splits completely in $\mathfrak m.\mathrm{rayClassField}\,\Omega$ (`:86`). $\square$

**Theorem 11 (Archive global Kronecker–Weber theorems; `Kw.lean:9–18`, `KwHom.lean:9–24`, `KwAbs.lean:7–50`).** [Lean, read, over `exists_le_rayClassField` [Lean] and Lemma 10]

1. (`CF.kw`) For every algebraically closed characteristic-$0$ field $\Omega$ and finite abelian extension $L / \mathbb Q$ inside $\Omega$, there exist $N > 0$ and a primitive $N$-th root $\zeta \in \Omega$ with $L \le \mathbb Q(\zeta)$.
2. (`CF.kwHom`) For every number field $L$ with `IsAbelianGalois ℚ L`, there exists $N > 0$ and a $\mathbb Q$-algebra embedding $L \to_{\mathrm{Alg}[\mathbb Q]} \mathrm{CyclotomicField}\,N\,\mathbb Q$.
3. (`CF.kwAbs`) For every algebraic closure $\Omega$ of $\mathbb Q$ and open subgroup $V \le G_{\mathbb Q} := \mathrm{Gal}(\Omega / \mathbb Q)$ containing the commutator subgroup $[G_{\mathbb Q}, G_{\mathbb Q}]$, there exists $N > 0$ such that every $g \in G_{\mathbb Q}$ fixing all $N$-th roots of unity in $\Omega$ lies in $V$.

**Proof.** (1) (`Kw.lean:11–18`) By `GroundTheory.Global.exists_le_rayClassField` (`RayClassField.lean:155–163`), $L \le \mathfrak m.\mathrm{rayClassField}\,\Omega$ for some modulus $\mathfrak m$ of $\mathbb Q$ (`:12`). Put $N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal}) > 0$ (`:13–15`), pick a primitive $N$-th root $\zeta \in \Omega$ (`HasEnoughRootsOfUnity.exists_primitiveRoot`, `:17`), and chain $L \le \mathfrak m.\mathrm{rayClassField}\,\Omega \le \mathbb Q(\zeta)$ via Lemma 10(3) (`kwRay`, `:18`).

(2) (`KwHom.lean:11–24`) Embed $L \hookrightarrow \overline{\mathbb Q}$ via `IsAlgClosed.lift`, transport `IsAbelianGalois` to the image, apply (1) inside $\overline{\mathbb Q}$, and compose the inclusion $f(L) \hookrightarrow \mathbb Q(\zeta)$ with the canonical isomorphism $\mathbb Q(\zeta) \simeq_{\mathrm{Alg}[\mathbb Q]} \mathrm{CyclotomicField}\,N\,\mathbb Q$ (`IsCyclotomicExtension.algEquiv`).

(3) (`KwAbs.lean:9–50`) Since $V$ is open in $G_{\mathbb Q}$, it is closed (`:15`), and $[G_{\mathbb Q}, G_{\mathbb Q}] \le V$ implies $V \trianglelefteq G_{\mathbb Q}$ (`:18–22`). By infinite Galois correspondence (`InfiniteGalois`), $L = \Omega^V$ has fixing subgroup $V$, $[L : \mathbb Q] < \infty$, and $L / \mathbb Q$ is Galois (`:16–24`), with $\mathrm{Gal}(L / \mathbb Q) \cong G_{\mathbb Q} / V$ abelian because commutators land in $V = \ker(\mathrm{restrictNormalHom})$ (`:25–37`). Applying (1) gives $L \le \mathbb Q(\zeta)$ for a primitive $N$-th root $\zeta \in \Omega$ (`:38`); any $g \in G_{\mathbb Q}$ fixing all $N$-th roots of unity fixes $\zeta$, hence fixes $\mathbb Q(\zeta) \supseteq L$, hence lies in $L.\mathrm{fixingSubgroup} = V$ (`:39–50`). $\square$

---

### Step 3: Coprime conductor descent (`CF.cycDescend`), ramification-controlled embeddings (`CF.kwRam`, `CF.kwAbsRam`), and `FW.embed` [Lean, read]

Theorem 11(1) places $L$ inside *some* $\mathbb Q(\zeta_N)$, without controlling the prime factors of $N$. The archive strips away all unramified primes from $N$ by a clean group-theoretic CRT descent inside $(\mathbb Z / ab\mathbb Z)^\times$:

**Proposition 12 (Unit-kernel generation, coprime cyclotomic descent, and ramification-controlled Kronecker–Weber; `UnitsGen.lean:8–119`, `CycDescend.lean:10–79`, `KwRamSplit.lean:11–73`, `KwRamSub.lean:9–38`, `KwAbsRam.lean:9–109`).** [Lean, read, over Theorem 11 and `IneAbs.lean` (`res_mem_inertia` / `exists_lift_ine` [Lean])]

1. (`CF.unitsGen`) For coprime positive integers $a, b$ ($N = ab$), the kernel of reduction $(\mathbb Z / ab\mathbb Z)^\times \to (\mathbb Z / a\mathbb Z)^\times$ is generated by the inertia unit subgroups at the prime divisors of $b$:

$$
\ker\bigl((\mathbb Z / ab\mathbb Z)^\times \to (\mathbb Z / a\mathbb Z)^\times\bigr) \le \bigsqcup_{p \mid b,\, p\text{ prime}} \operatorname{inertiaUnits}(ab, p) .
$$

2. (`CF.cycDescend`) Let $\gcd(a, b) = 1$ ($ab > 0$), let $C$ satisfy `IsCyclotomicExtension {a * b} ℚ C` with primitive $ab$-th root $\zeta \in C$, and let $F \subseteq C$ be an intermediate field over $\mathbb Q$. If $\mathrm{UnramAt}\,F\,p$ holds for every prime $p \mid b$, then $F \le \mathbb Q(\zeta^b)$ (note $\zeta^b$ is a primitive $a$-th root of unity).
3. (`CF.kwRam`, `CF.kwRamSub`, `CF.kwAbsRam`) Let $M > 0$.
   - If $L$ is a finite abelian number field over $\mathbb Q$ satisfying $\mathrm{UnramAt}\,L\,p$ for every prime $p \nmid M$, there exists $n \in \mathbb N$ and an embedding $L \to_{\mathrm{Alg}[\mathbb Q]} \mathrm{CyclotomicField}\,(M^n)\,\mathbb Q$ (`CF.kwRam`), and inside an algebraically closed $\Omega$ one has $L \le \mathbb Q(\zeta_{M^n})$ (`CF.kwRamSub`).
   - If $\Omega$ is an algebraic closure of $\mathbb Q$ and $V \le G_{\mathbb Q}$ is an open subgroup with $[G_{\mathbb Q}, G_{\mathbb Q}] \le V$ such that $\mathrm{Ine}_{\mathbb Q}(A) \le V$ for every valuation subring $A \subseteq \Omega$ with $v_A(M) \ge 1$ ($\neg\, A.\mathrm{valuation}(M) < 1$), there exists $n \in \mathbb N$ such that every $g \in G_{\mathbb Q}$ fixing all $M^n$-th roots of unity in $\Omega$ lies in $V$ (`CF.kwAbsRam`).

**Proof.** (1) (`UnitsGen.lean:14–119`) First (`ker_le_sup`, `:14–47`), if $g, d, e \mid N$ satisfy $\gcd(d, e) \mid g$ and $N \mid d e$, any $u \in (\mathbb Z / N\mathbb Z)^\times$ with $u \equiv 1 \pmod g$ satisfies $u \equiv 1 \pmod{\gcd(d, e)}$; Chinese Remainder lifting (`Nat.chineseRemainder'`, `:20`) finds $k \in \mathbb Z$ with $k \equiv 1 \pmod d$ and $k \equiv u \pmod e$, automatically coprime to $d$, to $e$ (since $\gcd(u, N) = 1$ and $e \mid N$), hence to $N \mid d e$ (`:22–30`). Setting $v = (k \bmod N) \in \ker(\bmod d)$ and $w = v^{-1} u \in \ker(\bmod e)$ factors $u = v w \in \ker(\bmod d) \sqcup \ker(\bmod e)$ (`:33–47`). Now induct strongly on $b$ (`aux`, `:49–114`): for $b = 1$, $\ker\bigl((\mathbb Z / a\mathbb Z)^\times \to (\mathbb Z / a\mathbb Z)^\times\bigr) = \{1\}$ (`:61–73`); for $b > 1$, pick a prime $p \mid b$ ($p \nmid a$, write $b = p^k b'$ with $p \nmid b'$ and $N = a p^k b'$, so $N'_p = a b'$), apply `ker_le_sup` with $(g, d, e) = (a, a p^k, a b')$ ($\gcd(a p^k, a b') = a$ and $N \mid a^2 p^k b'$), bounding $\ker(\bmod\,a p^k)$ by the induction hypothesis on $b' < b$ and recognizing $\ker(\bmod\,a b') = \operatorname{inertiaUnits}(N, p)$ (`:74–114`).

(2) (`CycDescend.lean:12–79`) Because $\mathrm{Gal}(C / \mathbb Q) \cong (\mathbb Z / ab\mathbb Z)^\times$ is abelian, $F / \mathbb Q$ is Galois with $C^{H_F} = F$ for $H_F = F.\mathrm{fixingSubgroup}$ (`:15–26`). For every prime $p \mid b$, picking a maximal ideal $P \mid p$ of $\mathcal O_C$, Lemma 2(3) (`ineFixQ`) and $\mathrm{UnramAt}\,F\,p$ give $I_P(C / \mathbb Q) \le H_F$, so Proposition 9(1) (`map_inertia_eq`) gives $\operatorname{inertiaUnits}(ab, p) \le \chi_{ab}(H_F)$ (`:27–58`). By Galois correspondence (`:59`), $F \le \mathbb Q(\zeta^b) \iff \mathrm{Gal}(C / \mathbb Q(\zeta^b)) \le H_F$. If $\sigma \in \mathrm{Gal}(C / \mathbb Q)$ fixes $\zeta^b$, then $\zeta^{\chi_{ab}(\sigma) b} = \zeta^b$ implies $\chi_{ab}(\sigma) b \equiv b \pmod{ab}$; cancelling $b \ne 0$ gives $\chi_{ab}(\sigma) \equiv 1 \pmod a$, i.e. $\chi_{ab}(\sigma) \in \ker\bigl((\mathbb Z / ab\mathbb Z)^\times \to (\mathbb Z / a\mathbb Z)^\times\bigr)$ (`:60–74`). By (1) (`unitsGen`), $\chi_{ab}(\sigma)$ lies in the join of $\operatorname{inertiaUnits}(ab, p)$ over $p \mid b$, hence in $\chi_{ab}(H_F)$, so $\sigma \in H_F$ (`:75–79`).

(3) (`KwRamSplit.lean:11–73`, `KwRamSub.lean:9–38`, `KwAbsRam.lean:9–109`) First (`kwRam_split`, `KwRamSplit.lean:11–24`), strong induction on $N > 0$ peels off prime factors shared with $M$ to factor $N = a b$ with $a \mid M^n$ and $\gcd(b, M) = 1$ ( hence $\gcd(a, b) = 1$). In `CF.kwRam` (`:26–73`), `kwHom L` embeds $f : L \hookrightarrow \mathrm{CyclotomicField}\,(ab)\,\mathbb Q$; for any prime $p \mid b$, $\gcd(b, M) = 1$ gives $p \nmid M$, so $\mathrm{UnramAt}\,L\,p$ transports to $F = f(L)$ (`:44–48`); (2) (`cycDescend`) gives $F \le \mathbb Q(\zeta^b)$ where $\zeta^b$ is a primitive $a$-th root (`:49–53`); and since $a \mid M^n$, mapping $\zeta^b \mapsto \omega^{M^n / a}$ inside $\mathrm{CyclotomicField}\,(M^n)\,\mathbb Q$ (roots of $\Phi_a$, `:61–72`) embeds $L \hookrightarrow \mathrm{CyclotomicField}\,(M^n)\,\mathbb Q$ (`:73`). Lifting to $\Omega$ via normality of $L / \mathbb Q$ (`AlgHom.fieldRange_of_normal`) proves `CF.kwRamSub` (`KwRamSub.lean:11–38`). Finally, in `KwAbsRam.lean:9–109`, $L = \Omega^V$ is finite abelian over $\mathbb Q$ (`:16–63`); for every prime $p \nmid M$ and prime $w \mid p$ of $\mathcal O_L$, choosing a valuation subring $A \subseteq \Omega$ over $w$, Bézout's identity $\gcd(p, M) = 1$ prevents $M \in w$ (else $1 \in w$), so $\neg\,A.\mathrm{valuation}(M) < 1$, whence $\mathrm{Ine}_{\mathbb Q}(A) \le V$ and `ineAbs` forces $I_w(L / \mathbb Q) = \mathrm{res}_L(\mathrm{Ine}_{\mathbb Q}(A)) = \{1\}$ (`:64–90`); applying `kwRamSub` to $L$ finishes `CF.kwAbsRam` (`:91–102`). $\square$

We close the formal source chain by reading `FW.embCyc` and `FW.embed`—the exact consumer passed to `FerreroWashington.lean:107` in [§11.4.3](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound).

**Theorem 13 (Relative cyclotomic flattening `FW.embCyc` and the Ferrero–Washington tower embedding `FW.embed`; `EmbCyc.lean:6–94` and `EmbedDeg.lean:8–78`).** [Lean, read, over Theorem 11(2)]

1. (`UpperTheory.V.FW.embCyc`) Let $N, m, M$ be integers with $M \ne 0$, $N \mid M$, and $m \mid M$. Let $K$ be an abelian Galois number field over $\mathbb Q$ admitting an embedding $\varphi : K \to_{\mathrm{Alg}[\mathbb Q]} \mathrm{CyclotomicField}\,N\,\mathbb Q$, let $K'$ be a `{m}`-cyclotomic extension of $K$, and let $L$ be an `{M}`-cyclotomic extension of $K'$. Then $L$ is an `{M}`-cyclotomic extension of **$\mathbb Q$** (`IsCyclotomicExtension {M} ℚ L`).
2. (`UpperTheory.V.FW.embed`) For every prime $\ell$ and every finite abelian Galois number field $K / \mathbb Q$, there exist integers $f, D \in \mathbb N$ with $\gcd(f, \ell) = 1$ and $f > 1$ such that: for all $n, n_0 \in \mathbb N$ and every `{ℓ^n}`-cyclotomic extension $K'$ of $K$, there exist $m \ge n_0$ and a number field $L$ extending $K'$ with `IsCyclotomicExtension {f * ℓ^m} ℚ L` and

$$
[L : K'] \le D \ell^{n_0} .
$$

**Proof.** (1) (`EmbCyc.lean:8–94`) Choose a primitive $M$-th root of unity $\zeta \in L$ (`exists_isPrimitiveRoot`, `:15`) and set $F = \mathbb Q[\zeta] \subseteq L$ (`Algebra.adjoin ℚ {ζ}`, `:16`). Whenever $k \mid M$ and $x \in L$ satisfies $x^k = 1$, one has $x^M = 1$, so $x = \zeta^i \in F$ (`hroot`, `:17–24`). In particular $\zeta^{M/N}$ is a primitive $N$-th root of unity in $L$, so $X^N - 1$ splits in $L$ (`:25–30`), inducing a $\mathbb Q$-algebra lift $\psi : \mathrm{CyclotomicField}\,N\,\mathbb Q \to_{\mathrm{Alg}[\mathbb Q]} L$ whose image lies in $F$ because $\mathrm{CyclotomicField}\,N\,\mathbb Q$ is generated over $\mathbb Q$ by $N$-th roots of unity (`h1`, `:36–48`). Now compare the two $\mathbb Q$-embeddings $e_1, e_2 : K \to_{\mathrm{Alg}[\mathbb Q]} L$, where $e_1$ is the tower inclusion $K \to K' \to L$ and $e_2 = \psi \circ \varphi$ (`:51–52`). Because $K / \mathbb Q$ is **normal**, $e_2(K)$ is normal over $\mathbb Q$, so `AlgHom.fieldRange_of_normal` forces $e_1(K) = e_2(K) \subseteq \mathrm{im}(\psi) \subseteq F$ (`h2`, `:49–62`)! Since $K'$ is generated over $K$ by $m$-th roots of unity ($m \mid M$), structural induction (`Algebra.adjoin_induction`) places $K' \subseteq F$ (`h3`, `:63–78`), and since $L$ is generated over $K'$ by $M$-th roots of unity, a second induction gives $L = F = \mathbb Q[\zeta]$ (`h4`, `:79–94`), proving `IsCyclotomicExtension {M} ℚ L`.

(2) (`EmbedDeg.lean:8–78`) First (`totient_prime_pow_add_le_pow_mul_totient`, `:8–14`), for any prime $\ell$ and $n, k \in \mathbb N$, one has $\varphi(\ell^{n+k}) \le \ell^k \varphi(\ell^n)$: at $n = 0$ this is $\varphi(\ell^k) \le \ell^k$, while for $n \ge 1$ it is exact equality $\ell^{n+k-1}(\ell - 1) = \ell^k \cdot \ell^{n-1}(\ell - 1)$. Now invoke `CF.kwHom K` (`:20`) to embed $\varphi : K \hookrightarrow \mathrm{CyclotomicField}\,N\,\mathbb Q$ ($N > 0$), and factor $N = \ell^e f_0$ with $\ell \nmid f_0$ and $f_0 \ge 1$ (`:21–26`). Define (`:29`)

$$
f := f_0(\ell + 1), \qquad D := f_0(\ell + 1)\ell^e .
$$

Because $\gcd(\ell + 1, \ell) = 1$ and $\ell + 1 > 2 > 1$, multiplying $f_0 \ge 1$ by $\ell + 1$ simultaneously preserves $\gcd(f, \ell) = 1$ (`:27–29`) and guarantees **$f \ge \ell + 1 > 1$** (`:30–32`) even when $K \subseteq \mathbb Q(\zeta_{\ell^e})$ has $f_0 = 1$. Given $n, n_0 \in \mathbb N$ and $K' / K$ `{ℓ^n}`-cyclotomic, set $m := n + (e + n_0) \ge n_0$, $M := f \ell^m = f_0(\ell + 1)\ell^{n+e+n_0} > 0$, and $L := \mathrm{CyclotomicField}\,M\,K'$ (`:34–42`). Since $N = \ell^e f_0 \mid M$ and $\ell^n \mid M$ (`:43–50`), (1) (`embCyc`) proves `IsCyclotomicExtension {M} ℚ L` (`:51–52`), so $[L : \mathbb Q] = \varphi(M)$ (`IsCyclotomicExtension.Rat.finrank`, `:54`). Meanwhile $K'$ contains a primitive $\ell^n$-th root of unity whose minimal polynomial over $\mathbb Q$ is $\Phi_{\ell^n}$ (`cyclotomic_eq_minpoly_rat`), giving the lower bound $\varphi(\ell^n) \le [K' : \mathbb Q]$ (`:56–61`). Multiplicativity of $\varphi$ across the coprime factors $f_0(\ell + 1)$ and $\ell^m$ together with $\varphi(f_0(\ell + 1)) \le f_0(\ell + 1)$ yields (`:63–72`)

$$
[L : K']\,[K' : \mathbb Q] = [L : \mathbb Q] = \varphi\bigl(f_0(\ell + 1)\bigr)\varphi(\ell^{n+e+n_0}) \le f_0(\ell + 1)\ell^{e+n_0}\varphi(\ell^n) = D \ell^{n_0}\varphi(\ell^n) .
$$

Since $[K' : \mathbb Q] \ge \varphi(\ell^n) > 0$, cancelling $\varphi(\ell^n)$ (`Nat.le_of_mul_le_mul_right`, `:73–78`) gives $[L : K'] \le D \ell^{n_0}$. $\square$

---

## Remarks [Expository]

**1. Comparing three proof architectures: Shafarevich–Washington, global ray-class Bauer splitting, and local Lubin–Tate formal groups.** Besides the elementary Shafarevich–Washington local-to-global proof of §§4–6.1 (`[Expository]`) and the global ray-class Bauer-splitting proof of `ClassFieldRamification/` (`[Lean, read]` over `exists_le_rayClassField` `[Lean]`), the archive also contains a **third** proof in `GroundTheory/LocalFields/KroneckerWeber.lean:80–266` (`[Lean, read]` over `exists_le_lubinTateField_sup_unramifiedTower` `[Lean]`):

- In `KroneckerWeber.lean:98–125`, `Padic.multiplicativeLTPoly p` defines the polynomial $f(X) = (1 + X)^p - 1 \in \mathcal O_{\mathbb Q_p}[X]$ and verifies the three Lubin–Tate axioms (`isLubinTateSeries_multiplicativeLTPoly`): constant term $0$, linear coefficient $p$, and $f(X) \equiv X^p \pmod p$ via $p \mid \binom{p}{n}$ for $0 < n < p$.
- By induction on $n$ (`Padic.val_pow_smul`, `:131–143`), the formal-group $[p^n]$-endomorphism acts on the maximal ideal of $\Omega$ as $[p^n](x) = (1 + x)^{p^n} - 1$. Hence every $p^n$-torsion point satisfies $(1 + x)^{p^n} = 1$, placing $x = (1 + x) - 1$ inside $\mathbb Q_p(\mu_{p^n})$ (`lubinTateField_le_adjoin_rootsOfUnity`, `:144–153`), while the $m$-th unramified tower layer lies in $\mathbb Q_p(\mu_{p^{(m+1)!} - 1})$ (`:161–167`).
- Combining both with the local Lubin–Tate existence theorem `exists_le_lubinTateField_sup_unramifiedTower` (`:49–64`) embeds every finite abelian $L / \mathbb Q_p$ into $\mathbb Q_p(\mu_N)$ for $N = p^{n+1}(p^{(m+1)!} - 1)$ (`Padic.exists_le_adjoin_rootsOfUnity`, `:169–190`) and identifies $\mathbb Q_p^{\mathrm{ab}} = \mathbb Q_p(\mu_\infty)$ (`Padic.maximalAbelianExtension_eq_adjoin_rootsOfUnity`, `:242–261`; compare [Lubin & Tate 1965, pp. 380–387; Serre 1979, Ch. XIV, §7, Theorem 2, p. 220](../sources/SOURCES.md#ch11-kronecker-weber-sources)).

Notice how cleanly the three routes trade prerequisites against explicitness: the Shafarevich–Washington route needs **neither** global nor local class field theory (only Minkowski's lattice theorem, Hensel's lemma, and cyclic Kummer theory); the Lubin–Tate route makes the wild $p$-ramified tower completely transparent via $(1 + X)^p - 1$ at the price of the local reciprocity/norm-index machine; and `ClassFieldRamification/` reuses the global ray class fields already built for Artin reciprocity in `GroundTheory/GlobalFields/` so that `CF.kw` itself takes only nine lines.

**2. Higher ramification and Artin–Schreier meaning of the $t = p$ cutoff in Theorem 6.** In Theorem 6, why did the $\omega$-equivariant Kummer classes inside $U_1 / U_{p+1}$ collapse to $\langle \zeta_p, 1 + \pi^p \rangle$? In the language of [§11.4.3.5.4](11-lower-ramification-groups-and-the-different.md#the-positive-quotients) and [§11.4.3.5.5](11-upper-ramification-and-herbrand.md#from-the-best-lift-to-herbrands-theorem), $F' = \mathbb Q_p(\zeta_p)$ has ramification index $e = p - 1$ over $\mathbb Q_p$, and the graded pieces $U_t / U_{t+1} \cong \mathbb F_p$ ($1 \le t \le p$) carry the Galois action $\tau(1 + c\pi^t) \equiv 1 + c\omega(\tau)^t \pi^t \pmod{\pi^{t+1}}$. Lemma 4 isolates the $\omega^1$-isotypic subspace, which occurs only when $t \equiv 1 \pmod{p - 1}$, i.e. at $t = 1$ and $t = p$. At $t = 1$, adjoining $\zeta_p^{1/p} = \zeta_{p^2}$ produces the **totally wildly ramified** cyclotomic layer $\mathbb Q_p(\zeta_{p^2}) / F'$. At $t = p$, adjoining $\beta = (1 + c\pi^p)^{1/p}$ ($p \nmid c$) and substituting $\beta = 1 + \pi Y$ divides $(1 + \pi Y)^p - (1 + c\pi^p) = 0$ by $\pi^p$ (using $p = \pi^{p-1}w_0$ with $w_0 \equiv -1 \pmod\pi$) to give an integral equation reducing modulo $\pi$ to the separable Artin–Schreier polynomial $Y^p - Y - c \equiv 0 \pmod\pi$—producing the **unramified** degree-$p$ extension of $F'$! Thus the two generators $\zeta_p$ ($t = 1$) and $1 + \pi^p$ ($t = p$) in $U_1 / U_{p+1}$ match one-for-one the cyclotomic wild layer inside $\mathbb Q_p(\zeta_{p^2})$ and the unramified layer $\mathbb Q_p(\zeta_{p^p - 1})$. [Serre 1979, Ch. XIV, §4, Proposition 9, pp. 212–214](../sources/SOURCES.md#ch11-kronecker-weber-sources)

---

## Reading the formal sources [Lean, read]

**Declaration-by-declaration map.** Paths below use `GL/` for `src/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/` inside the pinned archive (`lean.tar.gz` SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). Every listed `[Lean, read]` file was read in full without copying archive code into this repository.

| Archive file and lines | Declaration(s) | Role in the proof | Status |
| --- | --- | --- | --- |
| `GL/ClassFieldRamification/IsClassFieldHilbert.lean:29–61` | `relIncl`, `resTo`, `resTo_commutes`, `resTo_surjective`, `range_relIncl`, `UnramAt` | Tower restriction/inclusion and prime unramifiedness predicate (Def. 1) | [Lean, read] |
| `GL/ClassFieldRamification/MinkRam.lean:7–32` | `CF.minkRam` | $[K : \mathbb Q] \ne 1 \implies \exists p,\ \neg\,\mathrm{UnramAt}\,K\,p$ via $\mathfrak D$ (Thm. 1(2)) | [Lean, read] over `abs_discr_gt_two` [Lean] |
| `GL/ClassFieldRamification/IneCard.lean:8–14` | `CF.ineCard` | $\lvert I_w(L / k) \rvert = e(w / \mathfrak p)$ over $k$ and $\mathbb Q$ (Lemma 2(1)) | [Lean, read] |
| `GL/ClassFieldRamification/UnramIff.lean:8–41` | `CF.unramIff` | Inertia triviality $\leftrightarrow \mathrm{UnramAt} \leftrightarrow p \nmid D_L$ and subfield descent (Lemma 2(2)) | [Lean, read] |
| `GL/ClassFieldRamification/IneMap.lean:8–92` | `CF.ineMap` | Surjectivity $\mathrm{res}(I_w(H / k)) = I_v(K / k)$ by index counting (Lemma 2(3)) | [Lean, read] |
| `GL/ClassFieldRamification/IneFixQ.lean:10–40` | `CF.ineFixQ` | $\mathrm{UnramAt}\,K\,p \iff \forall w \text{ over } p,\ I_w(H / \mathbb Q) \le \ker(\mathrm{res})$ (Lemma 2(3)) | [Lean, read] |
| `GL/ClassFieldRamification/MinkGen.lean:8–57` | `CF.minkGen` | Inertia subgroups generate $\mathrm{Gal}(L / \mathbb Q)$ (Thm. 3(1)) | [Lean, read] |
| `GL/ClassFieldRamification/IneAbs.lean:7–18` | `CF.ineAbs` | $\mathrm{res}_L(\mathrm{Ine}_{\mathbb Q}(A)) = I_w(L / \mathbb Q)$ (Thm. 3(2)) | [Lean, read] over `res_mem_inertia`, `exists_lift_ine` [Lean] |
| `GL/ClassFieldRamification/MinkAbs.lean:8–38` | `minkGen'`, `top_of_gen`, `CF.minkAbs` | No proper open subgroup of $G_{\mathbb Q}$ contains all absolute inertia (Thm. 3(2)) | [Lean, read] |
| `src/.../InertiaRamification/CycInertia.lean:11–114` | `KStar.Ram.map_inertia_eq`, `map_stabilizer_eq` | Cyclotomic inertia and decomposition images in $(\mathbb Z / N\mathbb Z)^\times$ (Prop. 9) | [Lean, read] |
| `GL/ClassFieldRamification/CycIne.lean:8–40` | `CF.cycIne` | Congruence criteria $a \equiv 1$ and $a \equiv p^i \pmod{N'_p}$ (Prop. 9) | [Lean, read] |
| `GL/ClassFieldRamification/Cheb.lean:8–43` | `CF.cheb` | Unramified prime outside $T$ with prescribed Frobenius (Lemma 10(1)) | [Lean, read] over `hasDirichletDensity_...` [Lean] |
| `GL/ClassFieldRamification/BauerFixIff.lean:11–108` | `bauer_fix_iff`, `bauer_fix`, `CF.bauer` | Bauer splitting inclusion $A \le C$ for Galois extensions (Lemma 10(1)) | [Lean, read] |
| `GL/ClassFieldRamification/SplitCyc.lean:8–44` | `CF.splitCyc` | Complete splitting in $\mathbb Q(\zeta_N)$ ($p \nmid N$) $\implies p \equiv 1 \pmod N$ (Lemma 10(2)) | [Lean, read] |
| `GL/ClassFieldRamification/RayPrime.lean:9–41` | `rayPrime_span`, `CF.rayPrime` | $p \equiv 1 \pmod N$ and $p > 0 \implies \mathfrak m.\mathrm{primeClass}(v) = 1$ (Lemma 10(2)) | [Lean, read] (with `RayPrimeSpan.lean:3–20`) |
| `GL/ClassFieldRamification/ExistsPrimeMemOfMem.lean:11–86` | `exists_prime_mem_of_mem`, `cyc_adjoin`, `CF.kwRay` | $\mathfrak m.\mathrm{rayClassField}\,\Omega \le \mathbb Q(\zeta_N)$ for $N = \mathrm{absNorm}(\mathfrak m.\mathrm{ideal})$ (Lemma 10(3)) | [Lean, read] over `splitsCompletely_rayClassField_iff` [Lean] |
| `GL/ClassFieldRamification/Kw.lean:9–18` | `CF.kw` | Intermediate-field global Kronecker–Weber $L \le \mathbb Q(\zeta_N)$ (Thm. 11(1)) | [Lean, read] over `exists_le_rayClassField` [Lean] |
| `GL/ClassFieldRamification/KwHom.lean:9–24` | `CF.kwHom` | Algebra-embedding Kronecker–Weber $L \to_{\mathrm{Alg}[\mathbb Q]} \mathrm{CyclotomicField}\,N\,\mathbb Q$ (Thm. 11(2)) | [Lean, read] |
| `GL/ClassFieldRamification/KwAbs.lean:7–50` | `CF.kwAbs` | Open abelian subgroup $V \le G_{\mathbb Q}$ contains $\mu_N$-stabilizer (Thm. 11(3)) | [Lean, read] |
| `GL/ClassFieldRamification/UnitsGen.lean:8–119` | `mem_ker_iff`, `ker_le_sup`, `aux`, `CF.unitsGen` | CRT generation of $\ker\bigl((\mathbb Z / ab\mathbb Z)^\times \to (\mathbb Z / a\mathbb Z)^\times\bigr)$ by inertia units (Prop. 12(1)) | [Lean, read] |
| `GL/ClassFieldRamification/CycDescend.lean:10–79` | `CF.cycDescend` | Unramifiedness at $p \mathrel{\vert} b$ ($\gcd(a, b) = 1$) descends $F \le \mathbb Q(\zeta^b)$ (Prop. 12(2)) | [Lean, read] |
| `GL/ClassFieldRamification/KwRamSplit.lean:11–73` | `kwRam_split`, `CF.kwRam` | Unramified outside $M \implies L \hookrightarrow \mathrm{CyclotomicField}\,(M^n)\,\mathbb Q$ (Prop. 12(3)) | [Lean, read] |
| `GL/ClassFieldRamification/KwRamSub.lean:9–38` | `CF.kwRamSub` | Subfield form $L \le \mathbb Q(\zeta_{M^n})$ inside $\Omega$ (Prop. 12(3)) | [Lean, read] |
| `GL/ClassFieldRamification/KwAbsRam.lean:9–109` | `abelian_ramification_cyclotomic_bound`, `CF.kwAbsRam` | Profinite $G_{\mathbb Q}$ ramification-controlled cyclotomic bound (Prop. 12(3)) | [Lean, read] |
| `GL/FerreroWashingtonIndex/EmbCyc.lean:6–94` | `FW.embCyc` | Flattens $K \to K' \to L$ into `IsCyclotomicExtension {M} ℚ L` (Thm. 13(1)) | [Lean, read] |
| `GL/FerreroWashingtonIndex/EmbedDeg.lean:8–78` | `totient_prime_pow_add_le_pow_mul_totient`, `FW.embed` | Produces $f = f_0(\ell + 1) > 1$, $D = f_0(\ell + 1)\ell^e$, and $[L : K'] \le D\ell^{n_0}$ (Thm. 13(2)) | [Lean, read] |
| `src/GroundTheory/LocalFields/KroneckerWeber.lean:80–266` | `Padic.multiplicativeLTPoly`, `val_pow_smul`, `exists_le_adjoin_rootsOfUnity`, `maximalAbelianExtension_eq_adjoin_rootsOfUnity` | Local Kronecker–Weber over $\mathbb Q_p$ via Lubin–Tate series $(1 + X)^p - 1$ (Remark 1) | [Lean, read] over `:49–64` [Lean] |

**Archive-wide consumer census and export-closure check (`[Lean, read]` / `[Community]`).**

- *Callers across all $175{,}187$ `.lean` files in `src/`.*
  1. `UpperTheory.V.FW.embed` has a single caller: `FerreroWashington.lean:107` (`FW.ferreroWashington`), which feeds `ExistsIwasawaRankBoundOfFerreroWashington`, `LemmaK`, `HVCore.thmBab_of_lemmaK`, `VWin`, and `riemannHypothesis`. `FW.embCyc` has a single caller (`EmbedDeg.lean:52`).
  2. `UpperTheory.V.CF.kwHom` has two callers: `EmbedDeg.lean:20` and `KwRamSplit.lean:29`.
  3. `UpperTheory.V.CF.kwAbs` has **eleven** callers across `AutomorphicVarieties/` (`SymplecticGSp4/LMemMax.lean:40`, `BuildingsResidueChars/ExistsSplitPrimeCmDatum.lean:11`, `UnitaryThreeGroups/ReducibleThreeDim.lean:304`, `LiteratureResults/KatoEulerSystems/ReducibleThreeDim.lean:306`, and seven files in `ModularityArgument/`: `KatoQuadraticCharacters/ReducibleThreeDim.lean:304`, `AdmissibleTwistByDet.lean:488`, `NewformTwistNorms/PowEqOneOfKills.lean:316`, `SphericalDecomposition/TwistNewform.lean:18`, `SphAtTw.lean:30`, and `ThresholdArguments/DenseThresholdCases/TwistNewform.lean:21` and `KatoTwoWOfPublishedH.lean:45`).
  4. `UpperTheory.V.CF.kwAbsRam` has two callers (`LevelCohomology/KwlOnto.lean:89` and `WeakShimuraTheory/CompactIntegralFields/DiesEx.lean:87`), and `UpperTheory.V.CF.minkAbs` has two external callers (`WeakShimuraTheory/CompactIntegralFields/DiagConst.lean:128` and `AbelianVarietyTheory/Proofs/FoundationProofs/LocalCochainsGlueGlobal.lean:174`).
  5. `UpperTheory.V.CF.cycIne` has a single caller (`FerreroWashingtonIndex/UnrJPrime.lean:59`, discharging the `[Lean]` input of Lemma G(ii) in [§11.4.3.4](11-the-window-bound-vwin.md#11434-signs-of-real-generators-and-the-binary-minus-defect)), while `UpperTheory.V.CF.ineCard` has six callers (`UnrJPrime.lean:48`, `IrrOfComp.lean:42`, `IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR.lean:34`, `PUnrOfIne.lean:34`, `ExistsType.lean:131`, `DecompC.lean:88`) and `CF.unramIff` has three external callers (`ValIntLe.lean:86`, `ScDisc.lean:14`, `ExistsDat.lean:47`) besides its three internal callers in `ClassFieldRamification/`.
- *Disambiguation of homonyms.* Two other archive modules define theorems named `cycIne` in distinct namespaces: `UpperTheory.V.B1.cycIne` (`CyclotomicInertiaSpan/CycIne.lean:39`, profinite prime-power cyclotomic inertia over $\Omega$) and `UpperTheory.V.Ws.Pt.cycIne` (`WeakShimuraTheory/ResidueFlagPoints/CycIne.lean:7`, producing an inertial element $g \in \mathrm{Ine}_F(A)$ with $\chi_{\mathrm{cyc}}(g)^m \ne 1$ in $\mathbb F_\ell$). Neither is `UpperTheory.V.CF.cycIne`. Likewise, the remaining six files of `ClassFieldRamification/` (`AugKer.lean`, `BurnsideHom.lean`, `ExistsQuadraticGaussSum.lean`, `GrLocal.lean`, `GrMaxOf.lean`, `PhiLe.lean`) serve Burnside $p$-group rank and quadratic Gauss-sum helpers elsewhere in `AutomorphicVarieties/` rather than the `CF.kw` / `CF.kwRam` / `FW.embed` chain.
- *Export closure (`[Community]`).* Checked against James Shore's `v0.2.1` union export `cone-decls.txt.gz` (`b0c968a99cd89ab1aa8db9d4af2f69722810903181d6f6094553e3420b02f297`, $804{,}912$ declarations): **every** theorem and private helper read above—`FW.embCyc`, `FW.embed`, `totient_prime_pow_add_le_pow_mul_totient`, all $21$ theorems of the `CF.kw` / `CF.kwRam` / `CF.minkGen` / `CF.cycIne` chain and all $10$ of their private helpers, `KStar.Ram.map_inertia_eq`, `KStar.Ram.map_stabilizer_eq`, the upstream `[Lean]` suppliers `exists_le_rayClassField`, `splitsCompletely_rayClassField_iff`, `isAbelianGalois_rayClassField`, `hasDirichletDensity_setOf_exists_arithFrobAt_mem`, and the local Lubin–Tate theorems `Padic.exists_le_adjoin_rootsOfUnity` and `Padic.maximalAbelianExtension_eq_adjoin_rootsOfUnity`—is **present** (`True`) in `cone-decls.txt.gz` (the general-local wrapper `maximalAbelianExtension_eq_lubinTateMaxUnramified` at `KroneckerWeber.lean:66` and the unused definitions `CF.IsArt` and `CF.commutator_le_phi` in `IsClassFieldHilbert.lean` are `False`). [Full declaration and hash ledger](../sources/SOURCES.md#ch11-kronecker-weber-sources)
