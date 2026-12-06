# Stickelberger's theorem: Gauss–Jacobi factorizations, digit carries, and ideal annihilation

**[Lean, read] for the sixteen files of `GaloisLibrary/StickelbergerTheorem/` (`Stick.coef` and its fifteen supporting lemmas and definitions, modulo the Hilbert-class-field Chebotarev input `chebotarevDegreeOne'` read in the [cyclotomic crossing companion](18-chebotarev-cyclotomic-crossing.md) and the local `artFrob` proof read in the [prime selection companion](18-prime-interfaces.md#prime-norm-ideal-classes)) and for both downstream class-group consumers `FW.stickH` and `Odd.clKill`. [Expository] for the telescoping Gauss-sum $M$-th power corollary, the characterization $I(M)=I'(M)\theta(M)$, the worked cyclotomic tables and counter-controls, and the literature comparisons.**

This companion to [§11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound) upgrades `UpperTheory.V.Stick.coef` (`GaloisLibrary/StickelbergerTheorem/ImportsAlt.lean:9–16`) from statement level (`[Lean]`) to a complete formal-source reading (`[Lean, read]`), consuming the finite-field character-sum identities of [Gauss sums, Jacobi sums and points on diagonal curves](05-gauss-jacobi-fermat.md).

## Motivation

In [§11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound), the uniform $\ell$-rank bound along the cyclotomic tower $L_n = \mathbb Q(\zeta_{f\ell^n})$ rests on a nilpotent group-ring length estimate ([Proposition 4](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound)): if a commutative group $G$ acts on a finite abelian group $C$, an involution $J \in G$ and an element $\gamma \in G$ are chosen, and an element $\theta \in \mathbb Z[G]$ satisfies both

$$
\theta(1 - [J]) \cdot C = 0 \qquad \text{and} \qquad ([\gamma] - 1)^N \in (\theta,\, 1 + [J],\, \ell) \subseteq \mathbb Z[G],
$$

then $\lvert (1 - J)C \cap C[\ell] \rvert \le [C : \ell C + (1 - \gamma)C]^N$. As Remark 4 of §11.4.3.2 explains, setting $\theta = 0$ forces $N \ge \ell^{n-e}$, producing an upper bound $B^{\ell^{n-e}}$ that blows up exponentially with the layer $n$. Sinnott's nonvanishing calculation ([§11.4.3.1](11-the-window-bound-vwin.md#11431-from-a-finite-difference-to-stickelberger-nonvanishing), `memZ`) lowers the exponent $N$ to a layer-independent power $\ell^{d+a}$ by inserting the half-system Stickelberger element $\theta_{\mathrm{half}}$ into the ideal. For that algebraic membership to bound the class group $C_n = \mathrm{Cl}(\mathcal O_{L_n})$, one arithmetic fact must hold at every level $M = f\ell^n$: the signed combination $\theta_{\mathrm{half}}(1 - [-1])$ must annihilate $\mathrm{Cl}(\mathcal O_{L_n})$.

At first sight it is surprising that an explicit rational linear combination of Galois automorphisms—built solely from least residues $\langle t \rangle \in \{0, 1, \dots, M - 1\}$ via the *Stickelberger element*

$$
\theta(M) = \frac{1}{M}\sum_{t \in (\mathbb Z/M\mathbb Z)^\times} \langle t \rangle\, \sigma_t^{-1} \in \mathbb Q[\mathrm{Gal}(\mathbb Q(\zeta_M)/\mathbb Q)]
$$

—can know how to turn *arbitrary* ideal classes of $\mathbb Q(\zeta_M)$ into principal ideals, without computing fundamental units, regulators, or Minkowski bounds. Ernst Kummer discovered this phenomenon for prime conductors in 1847 while factoring Jacobi resolvents into "ideal prime numbers", and Ludwig Stickelberger proved it for arbitrary abelian extensions of $\mathbb Q$ in 1890. [Kummer 1847; Stickelberger 1890](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)

The mechanism is a bridge between finite-field character sums and base-$p$ addition carries:

1. **Representing every ideal class by a split prime.** By Chebotarev's density theorem for the Hilbert class field of $K = \mathbb Q(\zeta_M)$, every class $c \in \mathrm{Cl}(\mathcal O_K)$ contains an unramified prime ideal $\mathfrak p \nmid M$ of residual degree $1$. Its norm $p = N(\mathfrak p)$ is a rational prime with $\mathcal O_K / \mathfrak p \cong \mathbb F_p$, forcing $p \equiv 1 \pmod M$ and splitting $(p) = \prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \mathfrak p_t$ into $\varphi(M)$ distinct conjugate primes $\mathfrak p_t = \sigma_t^{-1}(\mathfrak p)$.
2. **Staying inside $K$ via Jacobi sums.** Classical expositions ([Washington 1997, §§6.2, 15.1; Lang 1990, Ch. 1, §2](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)) adjoin a $p$-th root of unity $\zeta_p$, compute the prime factorization of a Gauss sum $g(\chi) \in \mathbb Z[\zeta_{Mp}]$ by inertia congruences, and descend from $K(\zeta_p)$ back to $K$. The Lean archive takes a cleaner algebraic route that never leaves $K$: lifting $x \mapsto x^{(p-1)/M} \bmod p$ to the $M$-th roots of unity in $\mathcal O_K$ gives a Teichmüller character $\chi : \mathbb F_p \to \mathcal O_K$ of exact order $M$, and for $a, b, a+b \not\equiv 0 \pmod M$ the Jacobi sum $J(\chi^{\langle a\rangle}, \chi^{\langle b\rangle})$ lies directly in $\mathcal O_K$ and divides $p$ by [Theorem 2 of the Gauss–Jacobi companion](05-gauss-jacobi-fermat.md#theorem-2-jacobi-sums-expository).
3. **From binomial residues to carries, floors, and Stickelberger weights.** Reducing $\sigma_t\bigl(J(\chi^{\langle a\rangle}, \chi^{\langle b\rangle})\bigr)$ modulo $\mathfrak p$ produces the polynomial sum $\sum_{x \in \mathbb F_p} x^{d\langle at\rangle}(1 - x)^{d\langle bt\rangle}$ with $d = (p - 1)/M$. Expanding $(1 - x)^{d\langle bt\rangle}$ by the binomial theorem kills every power sum except $x^{p-1}$, which survives if and only if $\langle at \rangle + \langle bt \rangle \ge M$—that is, when adding $\langle at \rangle$ and $\langle bt \rangle$ modulo $M$ produces a **carry**. Because $(p) = \prod_t \mathfrak p_t$ is squarefree, this single congruence determines the entire prime-ideal factorization of $J(\chi^{\langle a\rangle}, \chi^{\langle b\rangle})$: it is the product of the no-carry primes, so the complementary product of **carry-one** primes is also principal in $\mathrm{Cl}(\mathcal O_K)$. Summing the carry identity

$$
\left\lfloor \frac{(k + 1)\langle t \rangle}{M} \right\rfloor = \left\lfloor \frac{k\langle t \rangle}{M} \right\rfloor + \operatorname{carry}_M(kt, t)
$$

over $k$ shows that every floor-quotient vector $t \mapsto \lfloor k\langle t \rangle / M \rfloor$ annihilates $\mathrm{Cl}(\mathcal O_K)$, and Euclidean division rewrites every integral multiple of $\theta(M)$ as an integer linear combination of these floor vectors.

**Status and scope.** Every definition, lemma, and proof in `GaloisLibrary/StickelbergerTheorem/` (`StickelbergerAt.lean` through `ImportsAlt.lean`, 16 files, 795 lines) and both downstream consumers `UpperTheory.V.FW.stickH` (`FerreroWashingtonIndex/StickH.lean:8–44`) and `UpperTheory.V.Odd.clKill` (`OddResidueBounds/ClKill.lean:17–55`) have been read line by line and are presented at `[Lean, read]`. Within that chain, Lemma 2 (`Stick.degOne`) calls `GlobalTheory.Published.chebotarevDegreeOne'` and `UpperTheory.V.Kum.artFrob`, with the former read in the [cyclotomic crossing companion](18-chebotarev-cyclotomic-crossing.md) and the latter read in the [prime selection companion](18-prime-interfaces.md#prime-norm-ideal-classes). Lemma 3(1) (`Stick.jacDvd`) calls Mathlib's `jacobiSum_mul_jacobiSum_inv` (read in [the Gauss–Jacobi companion](05-gauss-jacobi-fermat.md#reading-the-formal-sources-lean-read)). Corollary 4 (the telescoping Gauss-sum $M$-th power factorization inside $\mathcal O_K$), Lemma 8 ($I(M) = I'(M)\theta(M)$), and the worked examples and counter-controls are `[Expository]`, verified by exact cyclotomic polynomial and Hermite normal form arithmetic in the run's `verify.py`. [Declaration map and literature](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)

---

## Worked examples and counter-controls [Expository]

Before stating the general lemmas, we trace every step of the mechanism by hand on $\mathbb Q(\zeta_5)$ and $\mathbb Q(\zeta_7)$, record a genuine non-principal class-group principalization in $\mathbb Q(\zeta_{23})$ ($h_{23} = 3$), and test four boundary cases where individual hypotheses are varied or dropped.

### Example 1: Complete hand calculation in $\mathbb Q(\zeta_5)$ at $p = 11$

Let $M = 5$ and $K = \mathbb Q(\zeta_5)$, with ring of integers $\mathcal O_K = \mathbb Z[\zeta_5] \cong \mathbb Z[X]/(1 + X + X^2 + X^3 + X^4)$ and Galois group $G = (\mathbb Z/5\mathbb Z)^\times = \{1, 2, 3, 4\}$, where $\sigma_t(\zeta_5) = \zeta_5^t$. Using $\zeta_5^4 = -1 - \zeta_5 - \zeta_5^2 - \zeta_5^3$, every element of $\mathcal O_K$ has a unique $\mathbb Z$-basis representation $c_0 + c_1\zeta_5 + c_2\zeta_5^2 + c_3\zeta_5^3$.

**Step 1 (Degree-one prime and conjugate splitting).** The smallest prime $p \equiv 1 \pmod 5$ is $p = 11$, with $d = (p - 1)/M = 2$. In $\mathbb F_{11}^\times$, the fifth powers of units are $\pm 1$ and the elements of order $5$ are $4, 5, 9, 3$. Fix $r_0 = 4$ ($4^2 \equiv 5$, $4^3 \equiv 9$, $4^4 \equiv 3$, $4^5 \equiv 1 \pmod{11}$) and let $\pi : \mathbb Z[\zeta_5] \to \mathbb F_{11}$ be the surjective ring homomorphism sending $\zeta_5 \mapsto 4$, with kernel $\mathfrak p = (11, \zeta_5 - 4)$ of norm $N(\mathfrak p) = 11$. For each $t \in G$, the conjugate ideal $\mathfrak p_t = \sigma_t^{-1}(\mathfrak p) = \{x \in \mathcal O_K : \pi(\sigma_t(x)) = 0\}$ is the kernel of $\zeta_5 \mapsto 4^t \bmod 11$:

$$
\mathfrak p_1 = (11, \zeta_5 - 4), \quad \mathfrak p_2 = (11, \zeta_5 - 5), \quad \mathfrak p_3 = (11, \zeta_5 - 9), \quad \mathfrak p_4 = (11, \zeta_5 - 3),
$$

and $(11) = \mathfrak p_1 \mathfrak p_2 \mathfrak p_3 \mathfrak p_4$ in $\mathbb Z[\zeta_5]$ because $\Phi_5(X) \equiv (X - 4)(X - 5)(X - 9)(X - 3) \pmod{11}$.

**Step 2 (Teichmüller character).** For $x \in \mathbb F_{11}^\times$, $x^d = x^2 \pmod{11}$ is a fifth root of unity in $\mathbb F_{11}^\times$, so $x^2 \equiv 4^{e(x)} \pmod{11}$ for a unique $e(x) \in \{0, 1, 2, 3, 4\}$. Setting $\chi(x) = \zeta_5^{e(x)}$ and $\chi(0) = 0$ defines the Teichmüller character $\chi : \mathbb F_{11} \to \mathbb Z[\zeta_5]$ satisfying $\pi(\chi(x)) \equiv x^2 \pmod{11}$:

| $x \bmod 11$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $x^2 \bmod 11$ | $1$ | $4$ | $9$ | $5$ | $3$ | $3$ | $5$ | $9$ | $4$ | $1$ |
| $\chi(x) = \zeta_5^{e(x)}$ | $1$ | $\zeta_5$ | $\zeta_5^3$ | $\zeta_5^2$ | $\zeta_5^4$ | $\zeta_5^4$ | $\zeta_5^2$ | $\zeta_5^3$ | $\zeta_5$ | $1$ |

Notice that $\chi(-1) = \chi(10) = 1$ because $d = 2$ is even.

**Step 3 (Jacobi sums, binomial residues, and prime factorizations).** Evaluate $J(\chi, \chi) = \sum_{x=2}^{10} \chi(x)\chi(1 - x) = \sum_{x=2}^{10} \chi(x)\chi(12 - x)$ directly from the table by pairing $x$ with $12 - x \equiv 1 - x \pmod{11}$ across the nine nonzero terms $x = 2, \dots, 10$:

- $x = 2, 10$: $\chi(2)\chi(10) = \zeta_5 \cdot 1 = \zeta_5$ (contributes $2\zeta_5$);
- $x = 3, 9$: $\chi(3)\chi(9) = \zeta_5^3 \cdot \zeta_5 = \zeta_5^4$ (contributes $2\zeta_5^4$);
- $x = 4, 8$: $\chi(4)\chi(8) = \zeta_5^2 \cdot \zeta_5^3 = 1$ (contributes $2$);
- $x = 5, 7$: $\chi(5)\chi(7) = \zeta_5^4 \cdot \zeta_5^2 = \zeta_5$ (contributes $2\zeta_5$);
- $x = 6$ (the midpoint $2x \equiv 1 \pmod{11}$): $\chi(6)\chi(6) = \zeta_5^4 \cdot \zeta_5^4 = \zeta_5^3$ (contributes $\zeta_5^3$).

Summing all nine terms gives $2 + 4\zeta_5 + \zeta_5^3 + 2\zeta_5^4$. Substituting $2\zeta_5^4 = -2 - 2\zeta_5 - 2\zeta_5^2 - 2\zeta_5^3$ cancels the constant term and gives the exact cyclotomic integer

$$
J(\chi, \chi) = 2\zeta_5 - 2\zeta_5^2 - \zeta_5^3 .
$$

Applying $\sigma_4$ ($\zeta_5 \mapsto \zeta_5^4$) gives the conjugate sum $J(\chi^4, \chi^4) = -2 - 2\zeta_5 - 3\zeta_5^2 - 4\zeta_5^3$, and multiplying them in $\mathbb Z[\zeta_5]$ confirms $J(\chi, \chi)\, J(\chi^4, \chi^4) = 11$. Now test membership $J(\chi, \chi) \in \mathfrak p_t$ by evaluating $\pi(\sigma_t(J(\chi, \chi))) \equiv 2\cdot 4^t - 2\cdot 4^{2t} - 4^{3t} \pmod{11}$ against the carry condition $5 \le \langle t \rangle + \langle t \rangle = 2t$ and the binomial residue $-\binom{2t}{10 - 2t}(-1)^{10 - 2t} \bmod 11$ of Lemma 3(3):

- $t = 1$ ($2t = 2 < 5$, carry $0$): $2(4) - 2(5) - 9 = -11 \equiv 0 \pmod{11}$, so $J(\chi, \chi) \in \mathfrak p_1$;
- $t = 2$ ($2t = 4 < 5$, carry $0$): $2(5) - 2(3) - 4 = 0 \equiv 0 \pmod{11}$, so $J(\chi, \chi) \in \mathfrak p_2$;
- $t = 3$ ($2t = 6 \ge 5$, carry $1$): $2(9) - 2(4) - 3 = 7 \not\equiv 0 \pmod{11}$, matching $-\binom{6}{4}(-1)^4 = -15 \equiv 7 \pmod{11}$;
- $t = 4$ ($2t = 8 \ge 5$, carry $1$): $2(3) - 2(9) - 5 = -17 \equiv 5 \not\equiv 0 \pmod{11}$, matching $-\binom{8}{2}(-1)^2 = -28 \equiv 5 \pmod{11}$.

Since $J(\chi, \chi) \mid 11$ and $(11) = \mathfrak p_1 \mathfrak p_2 \mathfrak p_3 \mathfrak p_4$ is squarefree, $(J(\chi, \chi)) = \mathfrak p_1 \mathfrak p_2$ and $(J(\chi^4, \chi^4)) = \mathfrak p_3 \mathfrak p_4$. Performing the same calculation for $k = 1, 2, 3$ gives all three factors of the telescoping Gauss-sum fifth power:

| Pair $(k, 1)$ | $J(\chi^k, \chi) \in \mathbb Z[\zeta_5]$ | $\operatorname{carry}_5(kt, t)$ for $t = (1,2,3,4)$ | Principal ideal $(J(\chi^k, \chi))$ |
| --- | --- | --- | --- |
| $(1, 1)$ | $2\zeta_5 - 2\zeta_5^2 - \zeta_5^3$ | $(0, 0, 1, 1)$ | $\mathfrak p_1 \mathfrak p_2$ |
| $(2, 1)$ | $2 + \zeta_5 + 4\zeta_5^2 + 2\zeta_5^3$ | $(0, 1, 0, 1)$ | $\mathfrak p_1 \mathfrak p_3$ |
| $(3, 1)$ | $2\zeta_5 - 2\zeta_5^2 - \zeta_5^3$ | $(0, 0, 1, 1)$ | $\mathfrak p_1 \mathfrak p_2$ |

 Note why $J(\chi^3, \chi) = J(\chi, \chi)$: for $x \ne 0, 1$, substituting $x \mapsto (1 - x)^{-1}$ permutes $\mathbb F_{11} \setminus \{0, 1\}$ and identifies $J(\chi^a, \chi^b) = \chi(-1)^a J(\chi^a, \chi^{-a-b})$, which for $(a, b) = (1, 1)$ and $\chi(-1) = 1$ gives $J(\chi, \chi) = J(\chi, \chi^3) = J(\chi^3, \chi)$. Multiplying by $\chi(-1)\cdot 11 = 11$ gives the fifth power of the Gauss sum inside $\mathbb Z[\zeta_5]$ (Corollary 4):

$$
g(\chi)^5 = 11\, J(\chi, \chi)\, J(\chi^2, \chi)\, J(\chi^3, \chi) = -286 - 220\zeta_5 + 165\zeta_5^2 - 110\zeta_5^3,
$$

with ideal factorization $(g(\chi)^5) = (\mathfrak p_1\mathfrak p_2\mathfrak p_3\mathfrak p_4)(\mathfrak p_1\mathfrak p_2)(\mathfrak p_1\mathfrak p_3)(\mathfrak p_1\mathfrak p_2) = \mathfrak p_1^4 \mathfrak p_2^3 \mathfrak p_3^2 \mathfrak p_4^1$, and applying $\sigma_4$ gives

$$
g(\chi^{-1})^5 = -66 + 220\zeta_5 + 110\zeta_5^2 + 385\zeta_5^3, \qquad \bigl(g(\chi^{-1})^5\bigr) = \mathfrak p_1^1 \mathfrak p_2^2 \mathfrak p_3^3 \mathfrak p_4^4 = \mathfrak p^{5\theta(5)} .
$$

**Step 4 (Chapter 11's smoothed annihilator at $c = 3$).** Take $c = 3$ ($k = (c - 1)/2 = 1$, $c^{-1} \equiv 2 \pmod 5$). The nonnegative Stickelberger quotient $q_3(t) = \lfloor 3\langle 2t \rangle / 5 \rfloor$ takes the values $(1, 2, 0, 1)$ at $t = (1, 2, 3, 4)$. Because $q_3(t) = \operatorname{carry}_5(2t, 2t) + \operatorname{carry}_5(4t, 2t)$ and $\operatorname{carry}_5(at, bt) = 1 \iff \operatorname{carry}_5(-at, -bt) = 0$ whenever $a, b, a+b \not\equiv 0 \pmod 5$, the integral ideal $\prod_t \mathfrak p_t^{q_3(t)} = \mathfrak p_1 \mathfrak p_2^2 \mathfrak p_4$ is generated directly by a product of two Jacobi sums:

$$
\eta_3 = J(\chi^3, \chi^3)\, J(\chi, \chi^3) = (1 - \zeta_5 + \zeta_5^2 + 3\zeta_5^3)(2\zeta_5 - 2\zeta_5^2 - \zeta_5^3) = -12 - 6\zeta_5 - 9\zeta_5^2 - 2\zeta_5^3 .
$$

Subtracting $k = 1$ from each exponent divides by $(11) = \mathfrak p_1 \mathfrak p_2 \mathfrak p_3 \mathfrak p_4$ and gives [Lemma 5 of §11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound): the signed half-element $\theta_{\mathrm{half}}(1 - [-1])$ has coefficients $g_3(t) = q_3(t) - 1 = (0, 1, -1, 0)$, and its fractional ideal $\mathfrak p_2 \mathfrak p_3^{-1} = (\eta_3 / 11)$ is principal. In the archive's `Stick.comb` decomposition (Lemma 7) with three-point weight $\beta = -2\mathbf 1_{\{1\}} + 3\mathbf 1_{\{2\}} - \mathbf 1_{\{4\}}$, one has $B = -2(1) + 3(2) - 1(4) = 0$, $b = 0$, and $g_3(t) = \lfloor 4t/5 \rfloor - 3\lfloor 2t/5 \rfloor = (0, 1, 2, 3) - 3(0, 0, 1, 1) = (0, 1, -1, 0)$.

---

### Example 2: Floor recurrences in $\mathbb Q(\zeta_7)$ at $p = 29$, and a non-principal witness at $M = 23$

Let $M = 7$, $K = \mathbb Q(\zeta_7)$, and $G = (\mathbb Z/7\mathbb Z)^\times = \{1, 2, 3, 4, 5, 6\}$. Take $p = 29 = 1 + 4\cdot 7$ ($d = 4$) and $r_0 = 16 \in \mathbb F_{29}^\times$ of exact order $7$, so the six conjugate degree-one primes $\mathfrak p_t = (29, \zeta_7 - u_t)$ have roots $(u_1, \dots, u_6) = (16, 24, 7, 25, 23, 20)$. The Jacobi sums $J(\chi^k, \chi)$ for $k = 1, \dots, 5$ are

- $J(\chi, \chi) = J(\chi^5, \chi) = -2 - 2\zeta_7 - 6\zeta_7^2 - 2\zeta_7^3 - 3\zeta_7^5$, generating $\mathfrak p_1 \mathfrak p_2 \mathfrak p_3$ (no carry at $t = 1, 2, 3$);
- $J(\chi^2, \chi) = J(\chi^4, \chi) = 1 + 4\zeta_7 + 4\zeta_7^2 + 4\zeta_7^4$, generating $\mathfrak p_1 \mathfrak p_2 \mathfrak p_4$ (no carry at $t = 1, 2, 4$);
- $J(\chi^3, \chi) = 4 + 3\zeta_7 + 4\zeta_7^2 + 4\zeta_7^3 + 6\zeta_7^4 + 6\zeta_7^5$, generating $\mathfrak p_1 \mathfrak p_3 \mathfrak p_5$ (no carry at $t = 1, 3, 5$).

Telescoping gives $g(\chi^{-1})^7 = -8352 + 95410\zeta_7 + 10962\zeta_7^2 + 70441\zeta_7^3 + 100282\zeta_7^4 - 9338\zeta_7^5$, with ideal $\mathfrak p_1^1 \mathfrak p_2^2 \mathfrak p_3^3 \mathfrak p_4^4 \mathfrak p_5^5 \mathfrak p_6^6 = \mathfrak p^{7\theta(7)}$.

The step-by-step accumulation of carries into floor quotients $\lfloor kt / 7 \rfloor$ (`CombFloor.lean`, Lemma 6) across $t = (1, 2, 3, 4, 5, 6)$ is completely visible in one table:

| $k$ | $\lfloor kt/7 \rfloor$ for $t = (1,2,3,4,5,6)$ | Added step $\operatorname{carry}_7(kt, t)$ | Carry-one generator in $\mathbb Z[\zeta_7]$ |
| --- | --- | --- | --- |
| $0$ | $(0, 0, 0, 0, 0, 0)$ | $(0, 0, 0, 0, 0, 0)$ | $1$ |
| $1$ | $(0, 0, 0, 0, 0, 0)$ | $(0, 0, 0, 1, 1, 1)$ | $J(\chi^6, \chi^6) = 2\zeta_7 - \zeta_7^2 + 2\zeta_7^3 - 4\zeta_7^5$ |
| $2$ | $(0, 0, 0, 1, 1, 1)$ | $(0, 0, 1, 0, 1, 1)$ | $J(\chi^5, \chi^6) = -3 - 4\zeta_7 - 4\zeta_7^2 - 4\zeta_7^4$ |
| $3$ | $(0, 0, 1, 1, 2, 2)$ | $(0, 1, 0, 1, 0, 1)$ | $J(\chi^4, \chi^6) = 4 + 3\zeta_7 + 4\zeta_7^2 + 4\zeta_7^3 + 6\zeta_7^4 + 6\zeta_7^5$ |
| $4$ | $(0, 1, 1, 2, 2, 3)$ | $(0, 0, 1, 0, 1, 1)$ | $J(\chi^3, \chi^6) = -3 - 4\zeta_7 - 4\zeta_7^2 - 4\zeta_7^4$ |
| $5$ | $(0, 1, 2, 2, 3, 4)$ | $(0, 0, 0, 1, 1, 1)$ | $J(\chi^2, \chi^6) = 2\zeta_7 - \zeta_7^2 + 2\zeta_7^3 - 4\zeta_7^5$ |
| $6$ | $(0, 1, 2, 3, 4, 5)$ | $(1, 1, 1, 1, 1, 1)$ | $29$ |
| $7$ | $(1, 2, 3, 4, 5, 6)$ | — | — |

Now take $c = 3$ ($c^{-1} \equiv 5 \pmod 7$, $k = 1$). Unlike $M = 5$, here the three-point weight $\beta = -2\mathbf 1_{\{1\}} + 3\mathbf 1_{\{5\}} - \mathbf 1_{\{6\}}$ in `Stick.comb` has a **nonzero** linear sum $B = -2(1) + 3(5) - 1(6) = 7$, so $b = B/7 = 1$. Lemma 7 therefore decomposes $g_3(t) = (1, 0, -1, 1, 0, -1)$ using both the $k = 7$ row and the $k = 5, 6$ rows:

$$
g_3(t) = 1\cdot t - \bigl(3\lfloor 5t/7 \rfloor - \lfloor 6t/7 \rfloor\bigr) = (1,2,3,4,5,6) - (0,2,4,3,5,7) = (1,0,-1,1,0,-1) .
$$

Equivalently, $\eta_3 = J(\chi^2, \chi^2)\, J(\chi^4, \chi^2) = 12 - 6\zeta_7 + 24\zeta_7^2 + 15\zeta_7^3 - 2\zeta_7^5$ generates $\mathfrak p_1^2 \mathfrak p_2 \mathfrak p_4^2 \mathfrak p_5$, and dividing by $29$ gives $(\eta_3 / 29) = \mathfrak p_1 \mathfrak p_3^{-1} \mathfrak p_4 \mathfrak p_6^{-1}$.

**Why this is non-vacuous when $h_M > 1$: an explicit check at $M = 23$, $p = 47$.** Both $\mathbb Q(\zeta_5)$ and $\mathbb Q(\zeta_7)$ have class number $1$, so a reader may rightly ask to see `Stick.jacobi` principalize genuinely non-principal primes. The first prime cyclotomic field with $h_M > 1$ is $K = \mathbb Q(\zeta_{23})$ ($h_{23} = 3$), which contains $E = \mathbb Q(\sqrt{-23})$ of class number $3$ with $[K : E] = 11$. Take $p = 47 = 1 + 2\cdot 23$ and $r_0 = 2$ ($2^{23} \equiv 1 \pmod{47}$). In $\mathcal O_E$, $(47) = \mathfrak P \overline{\mathfrak P}$ splits, and $\mathfrak P$ is **non-principal** of order $3$ in $\mathrm{Cl}(\mathcal O_E)$ because $4\cdot 47 = 188$ has no integer representation $u^2 + 23v^2 = 188$ (instead $47 = 2(-4)^2 + (-4)(3) + 3(3)^2$ lies in the non-principal binary form class). None of the twenty-two degree-one primes $\mathfrak p_t \mid 47$ in $\mathcal O_K$ can be principal: if one were, Galois equivariance over $\mathrm{Gal}(K/E)$ would make all eleven conjugates above $\mathfrak P$ principal, so $\mathfrak P\mathcal O_K$ and hence $N_{K/E}(\mathfrak P\mathcal O_K) = \mathfrak P^{11}$ would be principal in $\mathcal O_E$, contradicting $\gcd(11, 3) = 1$. Yet the carry-zero half-product $\prod_{t=1}^{11} \mathfrak p_t$ **is** principal in $\mathcal O_K$, generated explicitly by

$$
J(\chi, \chi) = -2 - 2\zeta_{23} - 2\zeta_{23}^3 + 2\zeta_{23}^4 - 2\zeta_{23}^5 + 2\zeta_{23}^7 - 2\zeta_{23}^9 + 2\zeta_{23}^{13} - 2\zeta_{23}^{16} + 2\zeta_{23}^{17} + 2\zeta_{23}^{18} + \zeta_{23}^{19}
$$

of exact norm $N_{K/\mathbb Q}(J(\chi, \chi)) = 47^{11} = 2\,472\,159\,215\,084\,012\,303$.

---

### Example 3: Four boundary cases and failure modes

1. **Composite conductor with non-cyclic Galois group ($M = 12$, $p = 13$).** `Stick.coef` requires no primality of $M$ and no cyclicity of $G$. For $M = 12$, $K = \mathbb Q(\zeta_{12})$ has $\Phi_{12}(X) = X^4 - X^2 + 1$ and Klein four-group $G = (\mathbb Z/12\mathbb Z)^\times = \{1, 5, 7, 11\} \cong C_2 \times C_2$. At $p = 13$ ($d = 1$, $r_0 = 2$), $(13) = \mathfrak p_1 \mathfrak p_5 \mathfrak p_7 \mathfrak p_{11}$ with roots $(2, 6, 11, 7) \bmod 13$. Here $J(\chi, \chi) = 3 - 2\zeta_{12} - 3\zeta_{12}^2$ vanishes modulo $\mathfrak p_t$ at $t = 1, 5$ ($2t < 12$) and leaves residues $8, 11 \bmod 13$ at $t = 7, 11$ ($2t \ge 12$), so $(J(\chi, \chi)) = \mathfrak p_1 \mathfrak p_5$. At $c = 5$ ($k = 2$, $5^{-1} \equiv 5 \pmod{12}$), $\eta_5 = -40 - 180\zeta_{12} + 75\zeta_{12}^2 + 84\zeta_{12}^3$ satisfies $(\eta_5 / 13^2) = \mathfrak p_5^{-2} \mathfrak p_7^2$.
2. **Proper subfield failure of the $(c - \sigma_c)$ generator characterization ([Washington 1997, §6.2, p. 94](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)).** Pass from $K = \mathbb Q(\zeta_{12})$ to its real quadratic subfield $F = \mathbb Q(\sqrt{12}) = \mathbb Q(\sqrt{3}) = \mathbb Q(\zeta_{12} + \zeta_{12}^{-1})$, with quotient Galois group $\overline G = \mathrm{Gal}(F/\mathbb Q) = \{1, \bar\sigma\}$, where $\sigma_1|_F = \sigma_{11}|_F = 1$ and $\sigma_5|_F = \sigma_7|_F = \bar\sigma$. Projecting $\theta(12)$ to $\mathbb Q[\overline G]$ sums the colliding fibers:

$$
\theta(F) = \left(\frac{1}{12} + \frac{11}{12}\right)\cdot 1 + \left(\frac{5}{12} + \frac{7}{12}\right)\bar\sigma = 1 + \bar\sigma \in \mathbb Z[\overline G] .
$$

 Thus $\beta = 1 \in \mathbb Z[\overline G]$ already satisfies $\beta\,\theta(F) \in \mathbb Z[\overline G]$ (and $\theta(F) = N_{F/\mathbb Q}$ still annihilates $\mathrm{Cl}(\mathcal O_F)$, as Stickelberger's theorem holds for all abelian fields). Yet the ideal $I'(F) \subseteq \mathbb Z[\overline G]$ generated by $\{c - \sigma_c|_F : \gcd(c, 12) = 1\}$ is generated by $5 - \bar\sigma$, $7 - \bar\sigma$, and $11 - 1 = 10$, which reduces to $(2, 1 + \bar\sigma)$ of index $2$ in $\mathbb Z[\overline G]$ (every generator has even coefficient sum, whereas $1$ has odd coefficient sum). Hence $1 \notin I'(F)$ and $I(F) \supsetneq I'(F)\theta(F)$. In Lemma 7 (`ZpowSumEqProd.lean:28–32`), the divisibility $M \mid B$ is extracted by evaluating $M(\gamma(t) + F(t)) = B\langle t \rangle$ at the single unit $t = 1$; on a proper subfield, $t = 1$ and $t = 11$ merge into the same group element, replacing $\langle 1 \rangle = 1$ by $\langle 1 \rangle + \langle 11 \rangle = 12$ and destroying the divisibility inference.
3. **Bad (ramified) prime ($M = 5$, $p = 5$).** In $\mathbb Q(\zeta_5)$, $(5) = (1 - \zeta_5)^4 = \mathfrak p^4$ has residual degree $1$ ($N(\mathfrak p) = 5$ is prime), so a surjective homomorphism $\pi : \mathbb Z[\zeta_5] \to \mathbb F_5$ with $\ker\pi = \mathfrak p$ still exists (`Stick.red` holds). Because $\gcd(p, M) = 5 \ne 1$, however, three downstream lemmas fail at once: `Stick.redRoot` fails because $\pi(\zeta_5) = 1$ has order $1 \ne 5$ in $\mathbb F_5^\times$ and $5 \nmid 5 - 1$; `Stick.splitInj` fails because all four conjugates $\sigma_t^{-1}(\mathfrak p)$ collapse to $(1 - \zeta_5)$; and `Stick.sqfree` fails because $(5) = \mathfrak p^4$ has ramification multiplicity $4$. That is why `CarryAll.lean:13–28` excludes the finite set $S = \{v : v \mid (M)\}$ when calling `degOne`.
4. **Unramified prime of residual degree $f > 1$ ($M = 5$, $p = 19$).** Here $\gcd(19, 5) = 1$, but $19 \equiv 4 \pmod 5$ has order $f = 2$ modulo $5$. Over $\mathbb F_{19}$, $\Phi_5(X) \equiv (X^2 + 5X + 1)(X^2 + 15X + 1)$, so $(19) = \mathfrak P_1 \mathfrak P_2$ splits into two primes of non-prime norm $N(\mathfrak P_i) = 19^2 = 361$. Over $\mathbb F_{361}$ ($d = 360/5 = 72$), exact evaluation gives $J_{\mathbb F_{361}}(\chi, \chi) = 19 \in \mathbb Z[\zeta_5]$. Here $J(\chi, \chi) J(\chi^{-1}, \chi^{-1}) = 361$, so $(J(\chi, \chi))$ divides $(361) = \mathfrak P_1^2 \mathfrak P_2^2$, which is **not squarefree**: membership $J \in \mathfrak P_i$ holds for both $i = 1, 2$, yet $(J) = \mathfrak P_1^1 \mathfrak P_2^1 \ne \mathfrak P_1^2 \mathfrak P_2^2$. In base $19$, $72 = 14 + 3\cdot 19$, and adding $72 + 72 = 144 = 11 + 7\cdot 19$ produces **one** carry out of $f = 2$ digits ($14 + 14 \ge 19$, $3 + 3 + 1 < 19$), giving valuation $1$ rather than $0$ or $2$. Restricting to degree-one primes via `degOne` collapses the $f$-digit Kummer carry count to a single $\{0, 1\}$ bit.

---

## Definitions and group-ring conventions [Lean, read]

Let $M \ge 1$ be an integer (`[NeZero M]`), and let $K$ be a number field that is an $M$-th cyclotomic extension of $\mathbb Q$ (`[IsCyclotomicExtension {M} ℚ K]`), with ring of integers $\mathcal O_K$ and ideal class group $\mathrm{Cl}(\mathcal O_K)$. Write $G = (\mathbb Z/M\mathbb Z)^\times$ (`(ZMod M)ˣ`), and for any $a \in \mathbb Z/M\mathbb Z$ write $\langle a \rangle \in \{0, 1, \dots, M - 1\}$ for its least nonnegative residue (`a.val`).

**Definition 1 (Galois indexing, conjugate ideals, class-group module, and carry; `StickelbergerAt.lean:14–71`).**

1. *Cyclotomic Galois isomorphism (`sg`, `sgO`, lines 43–52).* Because $\Phi_M$ is irreducible over $\mathbb Q$, Mathlib's `IsCyclotomicExtension.Rat.galEquivZMod M K` identifies $\mathrm{Gal}(K/\mathbb Q) \xrightarrow{\sim} (\mathbb Z/M\mathbb Z)^\times$. Its inverse

$$
\sigma = \operatorname{sg}_{M, K} : (\mathbb Z/M\mathbb Z)^\times \xrightarrow{\;\sim\;} \mathrm{Gal}(K/\mathbb Q)
$$

 sends $b \in G$ to the unique automorphism $\sigma_b$ satisfying $\sigma_b(\zeta) = \zeta^{\langle b \rangle}$ for every $M$-th root of unity $\zeta \in K$ (`sg_apply`). Write $\sigma_b$ also for its restriction $\operatorname{sgO}_{M, K}(b) : \mathcal O_K \xrightarrow{\sim} \mathcal O_K$ (`sgO`, `sgO_apply`).
2. *Action on ideals and ideal classes (`clMap`, `clRep`, `conjI`, lines 14–35, 57–64).* In `KummerTheory/Mk0IdMapCongr.lean:16–52`, a ring equivalence $\tau : K \xrightarrow{\sim} K'$ induces `idMap τ` ($I \mapsto \tau(I)$, `Ideal.map`) on nonzero ideals and a group isomorphism $\operatorname{clMap}(\tau) : \mathrm{Cl}(\mathcal O_K) \xrightarrow{\sim} \mathrm{Cl}(\mathcal O_{K'})$ satisfying $\operatorname{clMap}(\tau)([I]) = [\tau(I)]$ (`class_map_mk0`). Composing with `Additive` makes `Additive (ClassGroup (𝓞 K))` a left $\mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$-module `clRep K` (`clMap_refl`, `clMap_trans`, `clRep_apply`; note that `Ideal.map_map` reverses composition order until rewritten on commutative rings, so `StickelbergerAt.lean:31` checks `(τ.trans σ)` carefully). For an ideal $P \subseteq \mathcal O_K$ and $b \in G$, define the *preimage conjugate ideal*

$$
\operatorname{conjI}(P, b) = \sigma_b^{-1}(P) = \{x \in \mathcal O_K : \sigma_b(x) \in P\} \quad (P.\text{comap}(\operatorname{sgO}_b)) .
$$

 Because $\sigma_b$ is a ring automorphism, pushing forward along $\sigma_b^{-1}$ coincides with pulling back along $\sigma_b$: `(idMap (sg M K b)⁻¹.toRingEquiv I).1 = conjI M K I.1 b` (`idMap_inv`, proved by `Ideal.map_symm`). Thus in $\mathrm{Cl}(\mathcal O_K)$, $[\operatorname{conjI}(P, b)] = \operatorname{clMap}(\sigma_b^{-1})([P])$.
3. *Modular addition carry (`carry`, line 67).* For $a, b \in \mathbb Z/M\mathbb Z$, define

$$
\operatorname{carry}_M(a, b) = \begin{cases} 1, & \text{if } M \le \langle a \rangle + \langle b \rangle, \\ 0, & \text{if } \langle a \rangle + \langle b \rangle < M . \end{cases}
$$

4. *Stickelberger element and ideal (`toQ`, `theta`, `StickelbergerAt`, lines 36–37, 54–55, 69–70).* Inside the rational group algebra $\mathbb Q[\mathrm{Gal}(K/\mathbb Q)]$, the Stickelberger element is

$$
\theta(M) = \sum_{b \in (\mathbb Z/M\mathbb Z)^\times} \frac{\langle b \rangle}{M}\, \sigma_b^{-1},
$$

 and `StickelbergerAt` is the proposition that for all $\beta, \gamma \in \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$ with $\gamma = \beta\,\theta(M)$ in $\mathbb Q[\mathrm{Gal}(K/\mathbb Q)]$, $\gamma$ acts as $0$ on `Additive (ClassGroup (𝓞 K))`.

**Convention check with [§11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound).** In `FerreroWashingtonIndex/CycRepApply.lean:16–24`, the unit-group representation `cycRep M L` sends the basis element $[b] \in \mathbb Z[(\mathbb Z/M\mathbb Z)^\times]$ to `clA M L b = clMap (sg M L b)⁻¹.toRingEquiv`, i.e., $[b]$ acts as $\sigma_b^{-1}$. Under this identification $[b] \leftrightarrow \sigma_b^{-1}$, $\theta(M)$ has coefficient $\langle b \rangle / M$ at $[b]$, and multiplying $\gamma = \sum_{t \in G} \gamma(t)\sigma_t^{-1}$ by $M$ matches coefficients in $\gamma = \beta\,\theta(M)$ (writing $\beta = \sum_{s \in G} \beta(s)\sigma_s^{-1}$) as

$$
M\,\gamma(t) = \sum_{s \in G} \beta(s)\, \langle s^{-1}t \rangle \qquad \text{or, re-indexing } s \mapsto s^{-1},\qquad M\,\gamma(t) = \sum_{s \in G} \tilde\beta(s)\, \langle st \rangle .
$$

The archive states `Stick.coef` (`ImportsAlt.lean:9–16`) directly in this denominator-free integer form $M\gamma(t) = \sum_{s \in G} \beta(s)\langle st \rangle$, avoiding any coercion through $\mathbb Q[G]$.

---

## Lemmas and proofs

### Step 1: Residue fields, root reduction, complete splitting, and Teichmüller characters

**Lemma 1 (Arithmetic at a degree-one unramified prime).** [Lean, read] Let $M \ge 1$, $K = \mathbb Q(\zeta_M)$, and let $p$ be a rational prime.

1. *Residue homomorphisms (`ImportsBis.lean:6–35`, `Stick.red`).* For an ideal $P \subseteq \mathcal O_K$, $N(P) = p$ if and only if there exists a ring homomorphism $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ with $\ker\pi = P$. Whenever $\ker\pi = P$, $\pi$ is surjective, $N(P) = p$, $P$ is maximal and prime, and $p \in P$.
2. *Primitive roots modulo $p$ (`RedRoot.lean:6–25`, `Stick.redRoot`).* Let $R$ be an integral domain, $\pi : R \to \mathbb Z/p\mathbb Z$ a ring homomorphism, and $\zeta \in R$ a primitive $M$-th root of unity. If $\gcd(p, M) = 1$, then $\pi(\zeta)$ is a primitive $M$-th root of unity in $\mathbb Z/p\mathbb Z$ and $M \mid p - 1$.
3. *Distinctness and complete splitting (`SplitInj.lean:7–25`, `Stick.splitInj`; `SplitProd.lean:8–48`, `Stick.splitProd`).* If $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ is a ring homomorphism and $\gcd(p, M) = 1$, then the map $t \mapsto \mathfrak p_t = \operatorname{conjI}(\ker\pi, t)$ on $G = (\mathbb Z/M\mathbb Z)^\times$ is injective, every $\mathfrak p_t$ is a prime ideal of norm $p$, and

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \mathfrak p_t = p\mathcal O_K .
$$

4. *Teichmüller lift of exact order $M$ (`ImportsTer.lean:6–91`, `Stick.teich`).* Let $R$ be an integral domain, $\pi : R \to \mathbb Z/p\mathbb Z$ a ring homomorphism, $\zeta \in R$ a primitive $M$-th root of unity such that $\pi(\zeta)$ is also a primitive $M$-th root of unity, and $Md = p - 1$. Then there exists a multiplicative character $\chi : \mathbb Z/p\mathbb Z \to R$ (`MulChar (ZMod p) R`, with $\chi(0) = 0$) of exact multiplicative order $M$ such that for every $x \in (\mathbb Z/p\mathbb Z)^\times$,

$$
\chi(x)^M = 1 \qquad \text{and} \qquad \pi(\chi(x)) = x^d .
$$

**Proof.** (1) Every ring homomorphism $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ is automatically surjective because $\pi(\langle x \rangle_{\mathbb Z}) = x$ for all $x \in \mathbb Z/p\mathbb Z$. If $N(P) = \lvert \mathcal O_K / P \rvert = p$, the finite ring $\mathcal O_K / P$ of prime cardinality $p$ is canonically isomorphic to $\mathbb Z/p\mathbb Z$ (`ZMod.ringEquivOfPrime`), and composing the quotient map $\mathcal O_K \to \mathcal O_K / P$ with this isomorphism gives $\pi$ with $\ker\pi = P$. Conversely, if $\ker\pi = P$, surjectivity gives $\mathcal O_K / P \cong \mathbb Z/p\mathbb Z$, which is a field of order $p$, so $N(P) = p$, $P$ is maximal and nonzero (since $N((0)) = 0 \ne p$), hence prime in the Dedekind domain $\mathcal O_K$, and $\pi(p) = 0$ gives $p \in P$.

(2) Note first that $M > 0$ (if $M = 0$, $\gcd(p, 0) = p = 1$, impossible). Since $\gcd(p, M) = 1$ and $p > 1$, $p \nmid M$, so $M \ne 0$ in $\mathbb Z/p\mathbb Z$ (`NeZero (M : ZMod p)`). Because $R$ is a domain of characteristic dividing $0$ or a prime not dividing $M$, a primitive $M$-th root of unity $\zeta \in R$ is a root of the $M$-th cyclotomic polynomial $\Phi_M(X)$ (`IsPrimitiveRoot.isRoot_cyclotomic`). Since $\Phi_M$ has integer coefficients (`Polynomial.map_cyclotomic`), $\pi(\zeta)$ is a root of $\Phi_M(X)$ in $\mathbb Z/p\mathbb Z$. Over a ring in which $M$ is invertible (here $M \ne 0$ in the field $\mathbb F_p$), the roots of $\Phi_M$ are precisely the primitive $M$-th roots of unity (`Polynomial.isRoot_cyclotomic_iff`). Thus $\pi(\zeta)$ has multiplicative order $M$ in $\mathbb F_p^\times$. Since $\pi(\zeta)^{p-1} = 1$ by Fermat's little theorem, $M \mid p - 1$.

(3) Let $\zeta \in \mathcal O_K$ be the canonical primitive $M$-th root of unity (`zeta_spec`). By (2), $\pi(\zeta)$ has order $M$ in $\mathbb F_p^\times$. Suppose $\mathfrak p_a = \mathfrak p_b$ for $a, b \in G$. For every $x \in \mathcal O_K$, lift $\pi(\sigma_a(x)) \in \mathbb Z/p\mathbb Z$ to the integer $n = \langle \pi(\sigma_a(x)) \rangle \in \mathbb Z \subseteq \mathcal O_K$. Because $\sigma_a$ fixes $\mathbb Z$, $\pi(\sigma_a(x - n)) = \pi(\sigma_a(x)) - n = 0$, so $x - n \in \mathfrak p_a = \mathfrak p_b$. Applying $\pi \circ \sigma_b$ gives $\pi(\sigma_b(x)) = n = \pi(\sigma_a(x))$. Evaluating this identity at $x = \zeta$ yields $\pi(\zeta)^{\langle a \rangle} = \pi(\zeta)^{\langle b \rangle}$; since $\pi(\zeta)$ has order $M$ and $\langle a \rangle, \langle b \rangle < M$, we obtain $\langle a \rangle = \langle b \rangle$, hence $a = b$.

Next, for each $t \in G$, $\mathfrak p_t = \ker(\pi \circ \sigma_t)$, so (1) applied to $\pi \circ \sigma_t$ shows that $\mathfrak p_t$ is maximal and prime of norm $p$ and contains $p\mathcal O_K$ (so $\mathfrak p_t \mid p\mathcal O_K$). Distinct maximal ideals are pairwise coprime; by injectivity, the $\varphi(M)$ ideals $\mathfrak p_t$ are pairwise coprime, so their product divides $p\mathcal O_K$: write $p\mathcal O_K = \bigl(\prod_{t \in G} \mathfrak p_t\bigr) Q$ for an ideal $Q \subseteq \mathcal O_K$. Taking absolute norms and using $[K : \mathbb Q] = \varphi(M)$ (irreducibility of $\Phi_M$ over $\mathbb Q$) gives

$$
p^{\varphi(M)} = N(p\mathcal O_K) = \Bigl(\prod_{t \in G} N(\mathfrak p_t)\Bigr) N(Q) = p^{\varphi(M)} N(Q) .
$$

Cancelling $p^{\varphi(M)} > 0$ gives $N(Q) = 1$, hence $Q = \mathcal O_K$.

(4) Notice $M \ne 0$ and $d \ne 0$ since $Md = p - 1 \ge 1$. First, $\pi$ restricts to a bijection between $\{r \in R : r^M = 1\}$ and $\{y \in \mathbb F_p : y^M = 1\}$: every $r$ with $r^M = 1$ in the domain $R$ is a power $\zeta^i$ ($0 \le i < M$), and $\pi(\zeta^i) = \pi(\zeta)^i$ determines $i$ uniquely because $\pi(\zeta)$ has order $M$ (`U`); conversely, every $y \in \mathbb F_p$ with $y^M = 1$ equals $\pi(\zeta)^i = \pi(\zeta^i)$ (`E`). For $x \in \mathbb F_p^\times$, $(x^d)^M = x^{Md} = x^{p-1} = 1$ (`P`), so there is a unique $L(x) \in R$ with $L(x)^M = 1$ and $\pi(L(x)) = x^d$; put $L(0) = 0$. Uniqueness (`U`) immediately forces $L(1) = 1$ and $L(xy) = L(x)L(y)$ for $x, y \ne 0$ (since both $L(xy)$ and $L(x)L(y)$ have $M$-th power $1$ and reduce under $\pi$ to $(xy)^d = x^d y^d$), while if $x = 0$ or $y = 0$ both sides vanish. Thus $\chi = L$ is a multiplicative character with $\chi^M = 1$, so $k = \operatorname{ord}(\chi)$ divides $M$. Conversely, let $g$ generate the cyclic group $\mathbb F_p^\times$ of order $p - 1$. From $\chi^k = 1$ we get $1 = \pi(\chi(g)^k) = (g^d)^k = g^{dk}$, so $Md = p - 1 = \operatorname{ord}(g) \mid dk$. Cancelling $d > 0$ gives $M \mid k$, hence $\operatorname{ord}(\chi) = M$. $\square$

---

<a id="step-2-choosing-a-degree-one-unramified-prime-in-every-ideal-class"></a>

### Step 2: Choosing a prime of rational prime norm in every ideal class

**Lemma 2 (Existence of degree-one primes outside a finite set; `DegOne.lean:8–21`, `Stick.degOne`).** [Lean, read] Let $K$ be a number field and let $S$ be a finite set of nonzero prime ideals of $\mathcal O_K$. For every ideal class $c \in \mathrm{Cl}(\mathcal O_K)$, there exists a nonzero prime ideal $v \notin S$ of $\mathcal O_K$ such that $N(v)$ is a rational prime and $[v] = c$.

**Proof.** Fix an algebraic closure $\Omega$ of $K$ and let $H$ be the Hilbert class field of $K$ in $\Omega$. Write $\operatorname{Art}_{H/K}$ for the arithmetic Artin isomorphism from $\mathrm{Cl}(\mathcal O_K)$ to $\mathrm{Gal}(H/K)$. Apply `chebotarevDegreeOne'` to $H/K$ with target $\operatorname{Art}_{H/K}(c)$ and the given finite set $S$. It gives $v\notin S$ of absolute residue degree one and a lift $\sigma$ of arithmetic Frobenius at a prolongation $B$ of $v$, with $\sigma|_H=\operatorname{Art}_{H/K}(c)$. If $v\cap\mathbb Z=(p)$ then $N(v)=p^{f(v/p)}=p$. The first conjunct of `absNorm_prime_iff_inertiaDeg_eq_one_and_finite_ramified` gives this implication in Lean. The prime of $H$ contracted from $B$ is unramified over $v$ by the Hilbert class field theorem. At that prime the restriction agrees with $\operatorname{Art}_{H/K}([v])$, since both induce the $N(v)$-power map and inertia is trivial. Thus `artFrob` (`KummerTheory/ArtFrob.lean:81–97`) gives $[v]=\operatorname{Art}_{H/K}^{-1}(\sigma|_H)=c$. Absolute unramifiedness would require a separate exclusion before selection. [Chapter 18, prime selection and the ideal-class consumer](18-prime-interfaces.md#prime-norm-ideal-classes) $\square$

---

### Step 3: Jacobi-sum divisibility, binomial carries, and prime factorizations

We now prove the core arithmetic theorem of the module (`Stick.jacobi`). All calculations take place inside $\mathcal O_K$ and $\mathbb F_p = \mathbb Z/p\mathbb Z$.

**Lemma 3 (Jacobi-sum prime factorization by modular carries).** [Lean, read]

1. *Divisibility in integral domains (`JacDvd.lean:6–25`, `Stick.jacDvd`).* Let $R$ be an integral domain of characteristic $0$, $p$ a prime, and $\chi, \varphi : \mathbb Z/p\mathbb Z \to R$ multiplicative characters with $\chi \ne \mathbf 1$, $\varphi \ne \mathbf 1$, and $\chi\varphi \ne \mathbf 1$. Then the Jacobi sum $J(\chi, \varphi) = \sum_{x \in \mathbb Z/p\mathbb Z} \chi(x)\varphi(1 - x)$ divides $p$ in $R$.
2. *Divisors of squarefree prime products (`Sqfree.lean:6–50`, `Stick.sqfree`).* Let $R$ be a Dedekind domain and $\{P_i\}_{i \in \iota}$ a finite injective family of nonzero prime ideals of $R$. If $x \in R$ satisfies $(x) \mid \prod_{i \in \iota} P_i$ and $s = \{i \in \iota : x \in P_i\}$, then $(x) = \prod_{i \in s} P_i$.
3. *Mod-$p$ binomial vanishing criterion (`FfsumPow.lean:7–91`, `Stick.ffsum`).* Let $p$ be prime and let $i, j$ be integers with $0 < i < p - 1$ and $0 < j < p - 1$. In $\mathbb F_p$,

$$
\sum_{x \in \mathbb F_p} x^i(1 - x)^j = 0 \quad \Longleftrightarrow \quad i + j < p - 1 .
$$

 Moreover, when $i + j \ge p - 1$, the sum equals $-(-1)^{p-1-i}\binom{j}{p-1-i} \ne 0$ in $\mathbb F_p$.
4. *Carry cut-out of Jacobi sums (`Jacobi.lean:10–77`, `Stick.jacobi`, combined with (2)).* Let $M \ge 1$, $K = \mathbb Q(\zeta_M)$, $p$ a prime with $\gcd(p, M) = 1$, and $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ a ring homomorphism with $\mathfrak p_t = \operatorname{conjI}(\ker\pi, t)$. For any $a, b \in \mathbb Z/M\mathbb Z$ with $a \ne 0$, $b \ne 0$, and $a + b \ne 0$, let $\chi : \mathbb Z/p\mathbb Z \to \mathcal O_K$ be the Teichmüller character of Lemma 1(4) and set $J = J(\chi^{\langle a \rangle}, \chi^{\langle b \rangle}) \in \mathcal O_K$. Then $J \mid p$ in $\mathcal O_K$,

$$
J \in \mathfrak p_t \quad \Longleftrightarrow \quad \operatorname{carry}_M(at, bt) = 0 \qquad \bigl(\forall t \in (\mathbb Z/M\mathbb Z)^\times\bigr),
$$

 and consequently $(J) = \prod_{t \in G,\, \operatorname{carry}_M(at, bt) = 0} \mathfrak p_t$.

**Proof.** (1) Embed $R$ into its fraction field $F = \mathrm{Frac}(R)$ via the injective homomorphism $f : R \hookrightarrow F$. Injectivity preserves characteristic $0$ (so $\operatorname{char}(F) = 0 \ne p = \operatorname{char}(\mathbb Z/p\mathbb Z)$) and preserves nontriviality of $f \circ \chi$, $f \circ \varphi$, and $(f \circ \chi)(f \circ \varphi) = f \circ (\chi\varphi)$. Over the field $F$, [Theorem 2 of the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#theorem-2-jacobi-sums-expository) (formalized in Mathlib as `jacobiSum_mul_jacobiSum_inv` in `Mathlib/NumberTheory/JacobiSum/Basic.lean:203`) gives

$$
J(f \circ \chi, f \circ \varphi)\, J(f \circ \chi^{-1}, f \circ \varphi^{-1}) = \lvert \mathbb Z/p\mathbb Z \rvert = p \quad \text{in } F .
$$

Because $f$ commutes with `jacobiSum` and character inversion (`MulChar.ringHomComp_inv`—recall $\chi^{-1}(0) = 0$ in Mathlib's `MulChar`), this rewrites as $f\bigl(J(\chi, \varphi)\, J(\chi^{-1}, \varphi^{-1})\bigr) = f(p)$. Injectivity of $f$ gives $J(\chi, \varphi)\, J(\chi^{-1}, \varphi^{-1}) = p$ in $R$, so $J(\chi, \varphi) \mid p$.

(2) First prove by induction on a finite set $t \subseteq \iota$ (`sub_prod`) that any ideal $I \mid \prod_{i \in t} P_i$ has the form $I = \prod_{i \in u} P_i$ for some subset $u \subseteq t$: for $t = \emptyset$, $I \mid (1)$ forces $I = (1)$; for $t = \{a\} \cup t'$ ($a \notin t'$), write $\prod_{i \in t} P_i = I \cdot K$. If $P_a \mid I$, write $I = P_a J$, cancel the nonzero prime ideal $P_a$ in the Dedekind domain $R$ to get $J \mid \prod_{i \in t'} P_i$, and apply the induction hypothesis to $J$; if $P_a \nmid I$, primality of $P_a$ forces $P_a \mid K$, say $K = P_a L$, and cancelling $P_a$ gives $I \mid \prod_{i \in t'} P_i$. Applying this to $I = (x)$ and $t = \iota$ gives $(x) = \prod_{j \in u} P_j$ for some $u \subseteq \iota$. Now for any $i \in \iota$, $x \in P_i \iff P_i \mid (x) = \prod_{j \in u} P_j \iff \exists j \in u,\, P_i \mid P_j$. Since maximal/prime ideals in a Dedekind domain satisfy $P_i \mid P_j \iff P_i = P_j$, and $j \mapsto P_j$ is injective, $x \in P_i \iff i \in u$. Thus $u = s$.

(3) First evaluate the power sum $S_n = \sum_{x \in \mathbb F_p} x^n$ for $0 \le n < 2(p - 1)$ (`ffsum_pow`). If $n < p - 1$, Mathlib's `FiniteField.sum_pow_lt_card_sub_one` gives $S_n = 0$ (for $n = 0$ this is $p \cdot 1 = 0$ in $\mathbb F_p$; for $1 \le n < p - 1$ it is Lemma 1(1) of [the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#lemma-1-orthogonality-and-nth-powers-expository)). If $p - 1 \le n < 2(p - 1)$, then $n > 0$ so $0^n = 0$ and $S_n = \sum_{x \in \mathbb F_p^\times} x^n$. Over the cyclic group $\mathbb F_p^\times$ of order $p - 1$, this sum is $p - 1 = -1$ if $(p - 1) \mid n$ and $0$ otherwise (`FiniteField.sum_pow_units`). Since $p - 1 \le n < 2(p - 1)$, the only multiple of $p - 1$ in range is $n = p - 1$. Thus for all $0 \le n < 2(p - 1)$,

$$
\sum_{x \in \mathbb F_p} x^n = \begin{cases} -1, & n = p - 1, \\ 0, & n \ne p - 1 . \end{cases}
$$

Now expand $(1 - x)^j = \sum_{m=0}^j (-1)^m \binom{j}{m} x^m$ and exchange the two finite sums:

$$
\sum_{x \in \mathbb F_p} x^i(1 - x)^j = \sum_{m=0}^j (-1)^m \binom{j}{m} \sum_{x \in \mathbb F_p} x^{i+m} .
$$

For $0 \le m \le j$, the hypotheses $i < p - 1$ and $j < p - 1$ give $i + m \le i + j < 2(p - 1)$, so `ffsum_pow` applies to every inner sum! Since $i > 0$, $m_0 = (p - 1) - i$ is a positive integer.

- If $i + j < p - 1$, then $m_0 > j$, so no index $m \in \{0, \dots, j\}$ satisfies $i + m = p - 1$, and every term vanishes.
- If $i + j \ge p - 1$, then $0 < m_0 \le j$, so the unique index $m = m_0$ survives and contributes $-(-1)^{m_0}\binom{j}{m_0} \in \mathbb F_p$. Could $p$ divide $\binom{j}{m_0}$? From $\binom{j}{m_0} m_0!(j - m_0)! = j!$, divisibility $p \mid \binom{j}{m_0}$ would force $p \mid j!$; since $p$ is prime, that requires $p \le j$, contradicting $j < p - 1 < p$. As $(-1)^{m_0} \ne 0$, the surviving term $-(-1)^{m_0}\binom{j}{m_0}$ is nonzero in $\mathbb F_p$.

(4) Write $Md = p - 1$ ($d > 0$ since $p \ge 2$ and $\gcd(p, M) = 1$; note $M = 1$ makes $a = 0$ in $\mathbb Z/1\mathbb Z$, vacuously excluded by $a \ne 0$). Because $\operatorname{ord}(\chi) = M$ and $a, b, a+b \ne 0$ in $\mathbb Z/M\mathbb Z$, we have $0 < \langle a \rangle, \langle b \rangle < M$ and $M \nmid (\langle a \rangle + \langle b \rangle)$, so $\chi^{\langle a \rangle} \ne \mathbf 1$, $\chi^{\langle b \rangle} \ne \mathbf 1$, and $\chi^{\langle a \rangle}\chi^{\langle b \rangle} = \chi^{\langle a \rangle + \langle b \rangle} \ne \mathbf 1$. Part (1) gives $J \mid p$ in $\mathcal O_K$.

Now fix $t \in G$. Since $t$ is a unit, $at \ne 0$ and $bt \ne 0$ in $\mathbb Z/M\mathbb Z$, so $i = d\langle at \rangle$ and $j = d\langle bt \rangle$ satisfy $0 < i, j < Md = p - 1$. For any $c \ne 0$ in $\mathbb Z/M\mathbb Z$ and $y \in \mathbb F_p$, we check (`hfac`, `zmod_pow_mul_eq_pow_mul_mod`) that

$$
\pi\bigl(\sigma_t(\chi^{\langle c \rangle}(y))\bigr) = y^{d\langle ct \rangle} \quad \text{in } \mathbb F_p .
$$

Indeed, for $y = 0$ both sides are $0$ (since $d\langle ct \rangle > 0$); for $y \ne 0$, $\chi(y)^M = 1$ implies $\sigma_t(\chi(y)^{\langle c \rangle}) = \chi(y)^{\langle c \rangle \langle t \rangle}$, and applying $\pi$ gives $(y^d)^{\langle c \rangle \langle t \rangle} = y^{d(\langle c \rangle \langle t \rangle \bmod M)} = y^{d\langle ct \rangle}$ because $(y^d)^M = y^{p-1} = 1$. Therefore, using $J \in \mathfrak p_t \iff \pi(\sigma_t(J)) = 0$ and part (3),

$$
J \in \mathfrak p_t \iff \sum_{y \in \mathbb F_p} y^{d\langle at \rangle}(1 - y)^{d\langle bt \rangle} = 0 \iff d\langle at \rangle + d\langle bt \rangle < Md \iff \langle at \rangle + \langle bt \rangle < M,
$$

which is $\operatorname{carry}_M(at, bt) = 0$. Finally, $J \mid p$ gives $(J) \mid p\mathcal O_K = \prod_{t \in G} \mathfrak p_t$ by Lemma 1(3), and part (2) gives $(J) = \prod_{\operatorname{carry}_M(at, bt) = 0} \mathfrak p_t$. $\square$

---

### Interlude: Recovering the classical Gauss-sum $M$-th power factorization inside $\mathcal O_K$

Although the archive routes straight from Lemma 3 to class-group annihilation (Lemma 5), consuming [Theorems 1 and 2 of the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#theorem-1-gauss-sums-have-modulus-q-expository) yields Stickelberger's classical Gauss-sum $M$-th power factorization in six lines, without computing inertia groups in $K(\zeta_p)$.

**Corollary 4 (Gauss-sum $M$-th power factorization) [Expository].** Keep the hypotheses and notation of Lemma 1 and Lemma 3(4), with $M \ge 2$. Embed $\mathcal O_K \hookrightarrow \mathbb C$, fix a nontrivial additive character $\psi : (\mathbb F_p, +) \to \mathbb C^\times$, and form the Gauss sum $g(\chi) = \sum_{x \in \mathbb F_p} \chi(x)\psi(x)$. Then $g(\chi)^M$ and $g(\chi^{-1})^M$ lie in $\mathcal O_K$,

$$
g(\chi)^M = \chi(-1)\, p \prod_{k=1}^{M-2} J(\chi^k, \chi),
$$

and as ideals of $\mathcal O_K$,

$$
\bigl(g(\chi)^M\bigr) = \prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \mathfrak p_t^{M - \langle t \rangle}, \qquad \bigl(g(\chi^{-1})^M\bigr) = \prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \mathfrak p_t^{\langle t \rangle} = \mathfrak p^{M\theta(M)} .
$$

**Proof.** For $M = 2$, the empty product is $1$ and Theorem 1(2) of [the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#theorem-1-gauss-sums-have-modulus-q-expository) gives $g(\chi)^2 = g(\chi)g(\bar\chi) = \chi(-1)p \in \mathcal O_K$, with $(p) = \mathfrak p_1^1$. Assume $M \ge 3$. For each $1 \le k \le M - 2$, $\chi^k$, $\chi$, and $\chi^{k+1}$ are all nontrivial since $\operatorname{ord}(\chi) = M$, so Theorem 2(1) of [the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#theorem-2-jacobi-sums-expository) gives $g(\chi^k)g(\chi) = J(\chi^k, \chi)\, g(\chi^{k+1})$. Multiplying over $k = 1, \dots, M - 2$ and cancelling the nonzero factors $g(\chi^2), \dots, g(\chi^{M-2})$ yields

$$
g(\chi)^{M-1} = g(\chi^{M-1}) \prod_{k=1}^{M-2} J(\chi^k, \chi) = g(\bar\chi) \prod_{k=1}^{M-2} J(\chi^k, \chi) .
$$

Multiply both sides by $g(\chi)$ and apply Theorem 1(2), $g(\chi)g(\bar\chi) = \chi(-1)p$: this proves the telescoping formula, and every factor on the right lies in $\mathcal O_K$ ($\chi(-1) = \pm 1$ is a unit). Now take ideals using $(p) = \prod_{t \in G} \mathfrak p_t$ and Lemma 3(4). For each $t \in G$, the exponent of $\mathfrak p_t$ in $(g(\chi)^M)$ is

$$
1 + \sum_{k=1}^{M-2} \bigl(1 - \operatorname{carry}_M(kt, t)\bigr) = (M - 1) - \sum_{k=1}^{M-2} \operatorname{carry}_M(kt, t) .
$$

Since $\operatorname{carry}_M(0, t) = 0$ and $\operatorname{carry}_M((M - 1)t, t) = 1$ (because $\langle -t \rangle + \langle t \rangle = (M - \langle t \rangle) + \langle t \rangle = M$ for every unit $t$), summing the floor-step identity $\lfloor (k+1)\langle t \rangle / M \rfloor - \lfloor k\langle t \rangle / M \rfloor = \operatorname{carry}_M(kt, t)$ (proved unconditionally below in Lemma 6) from $k = 0$ to $M - 1$ gives

$$
1 + \sum_{k=1}^{M-2} \operatorname{carry}_M(kt, t) = \sum_{k=0}^{M-1} \operatorname{carry}_M(kt, t) = \left\lfloor \frac{M\langle t \rangle}{M} \right\rfloor - 0 = \langle t \rangle .
$$

Thus the exponent of $\mathfrak p_t$ in $(g(\chi)^M)$ is $(M - 1) - (\langle t \rangle - 1) = M - \langle t \rangle$. Replacing $\chi$ by $\chi^{-1} = \chi^{M-1}$ replaces $t$ by $-t$, hence $M - \langle -t \rangle = \langle t \rangle$. $\square$

---

### Step 4: From Jacobi-sum carries to class-group annihilation

**Lemma 5 (Carry products vanish in the class group; `CarryPrime.lean:10–78`, `Stick.carryPrime`; `CarryAll.lean:9–30`, `Stick.carryAll`).** Let $M \ge 1$ and $K = \mathbb Q(\zeta_M)$.

1. *At a degree-one unramified prime (`carryPrime`, [Lean, read]).* Let $p$ be a prime with $\gcd(p, M) = 1$, $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ a ring homomorphism, and $v$ a prime of $\mathcal O_K$ with $\ker\pi = v$. For all $a, b \in \mathbb Z/M\mathbb Z$,

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \bigl(\operatorname{clMap}(\sigma_t^{-1})([v])\bigr)^{\operatorname{carry}_M(at, bt)} = 1 \quad \text{in } \mathrm{Cl}(\mathcal O_K) .
$$

2. *On every ideal class (`carryAll`, [Lean, read, using Lemma 2]).* For every ideal class $c \in \mathrm{Cl}(\mathcal O_K)$ and all $a, b \in \mathbb Z/M\mathbb Z$,

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \bigl(\operatorname{clMap}(\sigma_t^{-1})(c)\bigr)^{\operatorname{carry}_M(at, bt)} = 1 \quad \text{in } \mathrm{Cl}(\mathcal O_K) .
$$

**Proof.** (1) For any subset $s \subseteq G$, `idMap_inv` identifies the class $\prod_{t \in s} \operatorname{clMap}(\sigma_t^{-1})([v])$ with $\bigl[\prod_{t \in s} \mathfrak p_t\bigr]$, where $\mathfrak p_t = \operatorname{conjI}(\ker\pi, t)$, so this class is $1$ whenever $\prod_{t \in s} \mathfrak p_t$ is principal (`hprod`). In particular, for $s = G$, Lemma 1(3) gives $\prod_{t \in G} \mathfrak p_t = (p)$, which is principal, so $\prod_{t \in G} \operatorname{clMap}(\sigma_t^{-1})([v]) = 1$ (`hall`). Next rewrite the exponent $\operatorname{carry}_M(at, bt) \in \{0, 1\}$ as the filter product over $S_1 = \{t \in G : M \le \langle at \rangle + \langle bt \rangle\}$, and separate four cases:

- *Case $a = 0$:* $\langle 0 \cdot t \rangle + \langle bt \rangle = \langle bt \rangle < M$ for all $t$, so $S_1 = \emptyset$ and the empty product is $1$.
- *Case $b = 0$:* $\langle at \rangle + \langle 0 \cdot t \rangle = \langle at \rangle < M$ for all $t$, so $S_1 = \emptyset$ and the product is $1$.
- *Case $a \ne 0$, $b \ne 0$, and $a + b = 0$:* here $b = -a$, and since $t \in G$ is a unit and $a \ne 0$, $at \ne 0$ in $\mathbb Z/M\mathbb Z$. Hence $\langle bt \rangle = \langle -at \rangle = M - \langle at \rangle$, so $\langle at \rangle + \langle bt \rangle = M \ge M$ for **every** $t \in G$. Thus $S_1 = G$, and the product equals `hall` $= 1$.
- *Generic case $a \ne 0$, $b \ne 0$, $a + b \ne 0$:* let $S_0 = G \setminus S_1 = \{t \in G : \langle at \rangle + \langle bt \rangle < M\}$. By Lemma 3(4), $\prod_{t \in S_0} \mathfrak p_t = (J)$ is principal, so $\prod_{t \in S_0} \operatorname{clMap}(\sigma_t^{-1})([v]) = 1$ (`hnot`). Partitioning $G = S_1 \sqcup S_0$ gives

$$
\Bigl(\prod_{t \in S_1} \operatorname{clMap}(\sigma_t^{-1})([v])\Bigr) \cdot \Bigl(\prod_{t \in S_0} \operatorname{clMap}(\sigma_t^{-1})([v])\Bigr) = \prod_{t \in G} \operatorname{clMap}(\sigma_t^{-1})([v]) = 1,
$$

 and substituting $1$ for the $S_0$-product leaves $\prod_{t \in S_1} \operatorname{clMap}(\sigma_t^{-1})([v]) = 1$.

(2) Since $M \ge 1$, the principal ideal $M\mathcal O_K$ is nonzero and therefore has only finitely many prime-ideal factors (`Ideal.finite_factors`). Let $S = \{v : v \mid M\mathcal O_K\}$. By Lemma 2 (`degOne`), there is a prime ideal $v \notin S$ of $\mathcal O_K$ such that $p = N(v)$ is prime and $[v] = c$. By Lemma 1(1), there is a ring homomorphism $\pi : \mathcal O_K \to \mathbb Z/p\mathbb Z$ with $\ker\pi = v$ and $p \in v$. Could $p$ fail to be coprime to $M$? Since $p$ is prime, $\gcd(p, M) \ne 1$ means $p \mid M$, say $M = pk$; then $M \in p\mathcal O_K \subseteq v$, so $v \mid M\mathcal O_K$, contradicting $v \notin S$. Hence $\gcd(p, M) = 1$, and part (1) with $[v] = c$ concludes. $\square$

---

### Step 5: The carry-floor recurrence and integer Stickelberger extraction

The remaining three files (`CombFloor.lean`, `ZpowSumEqProd.lean`, `ImportsAlt.lean`) are pure combinatorics on any commutative group $A$ indexed by $G = (\mathbb Z/M\mathbb Z)^\times$.

**Lemma 6 (The floor-carry step and floor-power annihilation; `CombFloor.lean:6–31`, `Stick.combFloor`).** [Lean, read] Let $M \ge 1$.

1. *Floor-carry identity (`combFloor_step`).* For every integer $k \ge 0$ and every $t \in \mathbb Z/M\mathbb Z$,

$$
\left\lfloor \frac{(k + 1)\langle t \rangle}{M} \right\rfloor = \left\lfloor \frac{k\langle t \rangle}{M} \right\rfloor + \operatorname{carry}_M(kt, t) .
$$

2. *Group-product induction (`combFloor`).* Let $A$ be a commutative group and $x : (\mathbb Z/M\mathbb Z)^\times \to A$ a map such that $\prod_{t \in G} x(t)^{\operatorname{carry}_M(at, bt)} = 1$ for all $a, b \in \mathbb Z/M\mathbb Z$. Then for every integer $k \ge 0$,

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} x(t)^{\lfloor k\langle t \rangle / M \rfloor} = 1 .
$$

**Proof.** (1) Let $a = k\langle t \rangle \ge 0$ and $v = \langle t \rangle$, so $0 \le v < M$ and $a \bmod M = \langle kt \rangle$. Write Euclidean division $a = Mq + r$ with $q = \lfloor a / M \rfloor$ and $r = a \bmod M \in \{0, \dots, M - 1\}$. Adding $v$ gives

$$
\left\lfloor \frac{a + v}{M} \right\rfloor = \left\lfloor \frac{Mq + (r + v)}{M} \right\rfloor = q + \left\lfloor \frac{r + v}{M} \right\rfloor .
$$

Since $0 \le r < M$ and $0 \le v < M$, we have $0 \le r + v < 2M$. Therefore $\lfloor (r + v)/M \rfloor$ equals $1$ if $M \le r + v$ and $0$ if $r + v < M$, which is $\operatorname{carry}_M(kt, t)$.

(2) Induct on $k \ge 0$. At $k = 0$, every exponent $\lfloor 0 / M \rfloor = 0$, so the product is $1$. Assuming the claim for $k$, part (1) gives

$$
\prod_{t \in G} x(t)^{\lfloor (k+1)\langle t \rangle / M \rfloor} = \Bigl(\prod_{t \in G} x(t)^{\lfloor k\langle t \rangle / M \rfloor}\Bigr) \cdot \Bigl(\prod_{t \in G} x(t)^{\operatorname{carry}_M(kt, 1 \cdot t)}\Bigr) = 1 \cdot 1 = 1 . \quad \square
$$

**Lemma 7 (Integral Stickelberger decomposition into floor vectors; `ZpowSumEqProd.lean:6–78`, `Stick.comb`).** [Lean, read] Let $M \ge 1$, let $A$ be a commutative group, and let $x : (\mathbb Z/M\mathbb Z)^\times \to A$ satisfy $\prod_{t \in G} x(t)^{\lfloor k\langle t \rangle / M \rfloor} = 1$ for every $k \in \mathbb N$. Suppose $\beta, \gamma : (\mathbb Z/M\mathbb Z)^\times \to \mathbb Z$ satisfy

$$
M\,\gamma(t) = \sum_{s \in (\mathbb Z/M\mathbb Z)^\times} \beta(s)\,\langle st \rangle \qquad \bigl(\forall t \in (\mathbb Z/M\mathbb Z)^\times\bigr) .
$$

Then there is an integer $b \in \mathbb Z$ with $\sum_{s \in G} \beta(s)\langle s \rangle = Mb$, such that

$$
\gamma(t) = b\langle t \rangle - \sum_{s \in (\mathbb Z/M\mathbb Z)^\times} \beta(s) \left\lfloor \frac{\langle s \rangle \langle t \rangle}{M} \right\rfloor \qquad \bigl(\forall t \in (\mathbb Z/M\mathbb Z)^\times\bigr),
$$

and consequently $\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} x(t)^{\gamma(t)} = 1$ in $A$.

**Proof.** Set $F(t) = \sum_{s \in G} \beta(s)\lfloor \langle s \rangle \langle t \rangle / M \rfloor \in \mathbb Z$ and $B = \sum_{s \in G} \beta(s)\langle s \rangle \in \mathbb Z$. For every $s, t \in G$, Euclidean division of $\langle s \rangle \langle t \rangle$ by $M$ reads

$$
\langle st \rangle + M \left\lfloor \frac{\langle s \rangle \langle t \rangle}{M} \right\rfloor = \langle s \rangle \langle t \rangle .
$$

Multiplying by $\beta(s)$ and summing over $s \in G$ gives the key identity (`key`, lines 16–26):

$$
M\bigl(\gamma(t) + F(t)\bigr) = \sum_{s \in G} \beta(s)\langle st \rangle + \sum_{s \in G} \beta(s) M \left\lfloor \frac{\langle s \rangle \langle t \rangle}{M} \right\rfloor = \sum_{s \in G} \beta(s)\langle s \rangle \langle t \rangle = B\langle t \rangle .
$$

We deduce $M \mid B$ (`hdiv`, lines 27–40):

- If $M > 1$, the identity unit $1 \in (\mathbb Z/M\mathbb Z)^\times$ has least residue $\langle 1 \rangle = 1$, so evaluating `key` at $t = 1$ gives $M(\gamma(1) + F(1)) = B \cdot 1 = B$, hence $M \mid B$.
- If $M = 1$, every element of $\mathbb Z/1\mathbb Z$ has $\langle s \rangle = 0$, so $B = 0 = 1 \cdot 0$ (and $\gamma(t) = -F(t) = 0$).

Write $B = Mb$ with $b \in \mathbb Z$. Substituting $B = Mb$ into $M(\gamma(t) + F(t)) = Mb\langle t \rangle$ and cancelling $M \ne 0$ in $\mathbb Z$ gives $\gamma(t) = b\langle t \rangle - F(t)$ for all $t \in G$.

Now evaluate the group product in $A$. Specializing the floor-annihilation hypothesis at $k = M$ gives $\lfloor M\langle t \rangle / M \rfloor = \langle t \rangle$, so $\prod_{t \in G} x(t)^{\langle t \rangle} = 1$ (`h1`). Specializing at $k = \langle s \rangle$ for each $s \in G$ gives $\prod_{t \in G} x(t)^{\lfloor \langle s \rangle \langle t \rangle / M \rfloor} = 1$ (`h2`). Interchanging the finite products over $t$ and $s$ in $\prod_{t \in G} x(t)^{F(t)}$ gives

$$
\prod_{t \in G} x(t)^{F(t)} = \prod_{s \in G} \Bigl(\prod_{t \in G} x(t)^{\lfloor \langle s \rangle \langle t \rangle / M \rfloor}\Bigr)^{\beta(s)} = \prod_{s \in G} 1^{\beta(s)} = 1 .
$$

Therefore $\prod_{t \in G} x(t)^{\gamma(t)} = \bigl(\prod_{t \in G} x(t)^{\langle t \rangle}\bigr)^b \cdot \bigl(\prod_{t \in G} x(t)^{F(t)}\bigr)^{-1} = 1^b \cdot 1^{-1} = 1$. $\square$

For comparison with classical textbooks, the same $t = 1$ extraction also characterizes the full Stickelberger ideal $I(M) = \mathbb Z[\mathrm{Gal}(K/\mathbb Q)] \cap \theta(M)\mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$:

**Lemma 8 (Generators of the Stickelberger ideal; [Washington 1997, Lemma 6.9, pp. 93–94](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)) [Expository].** For $K = \mathbb Q(\zeta_M)$, let $I'(M) \subseteq \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$ be the ideal generated by $\{c - \sigma_c : c \in \mathbb Z,\, \gcd(c, M) = 1\}$. For $\beta \in \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$, one has $\beta\,\theta(M) \in \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$ if and only if $\beta \in I'(M)$. Consequently $I(M) = I'(M)\theta(M)$.

**Proof.** For $\gcd(c, M) = 1$, $(c - \sigma_c)\theta(M) = \sum_{t \in G} \frac{c\langle t \rangle - \langle ct \rangle}{M}\sigma_t^{-1} \in \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$ because $c\langle t \rangle \equiv \langle ct \rangle \pmod M$, giving $I'(M)\theta(M) \subseteq I(M)$. Conversely, notice first that $M = (1 + M) - \sigma_{1+M} \in I'(M)$ since $\gcd(1 + M, M) = 1$ and $\sigma_{1+M} = 1$. If $\beta = \sum_{a \in G} x_a \sigma_a$ satisfies $\beta\,\theta(M) \in \mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$, the coefficient of $\sigma_1^{-1} = 1$ in $\beta\,\theta(M)$ is $\frac{1}{M}\sum_{a \in G} x_a \langle a \rangle \in \mathbb Z$ (if $M = 1$, $\theta(1) = 0$ and $I'(1) = \mathbb Z$ since $2 - \sigma_2 = 1$). Hence $M \mid \sum_{a \in G} x_a \langle a \rangle$, so $\sum_{a \in G} x_a \langle a \rangle \in M\mathbb Z \subseteq I'(M)$, and therefore

$$
\beta = \sum_{a \in G} x_a(\sigma_a - \langle a \rangle) + \sum_{a \in G} x_a \langle a \rangle \in I'(M) . \quad \square
$$

---

### Step 6: Stickelberger's theorem (`Stick.coef`) and its two Chapter 11 consumers

**Theorem 9 (Stickelberger's theorem for cyclotomic fields; `ImportsAlt.lean:9–16`, `Stick.coef`).** [Lean, read, using the inputs of Lemma 2] Let $M \ge 1$, $K = \mathbb Q(\zeta_M)$, and $c \in \mathrm{Cl}(\mathcal O_K)$.

1. For every integer $k \ge 0$,

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \bigl(\operatorname{clMap}(\sigma_t^{-1})(c)\bigr)^{\lfloor k\langle t \rangle / M \rfloor} = 1 .
$$

2. For all integer-valued functions $\beta, \gamma : (\mathbb Z/M\mathbb Z)^\times \to \mathbb Z$ satisfying

$$
M\,\gamma(t) = \sum_{s \in (\mathbb Z/M\mathbb Z)^\times} \beta(s)\,\langle st \rangle \qquad \bigl(\forall t \in (\mathbb Z/M\mathbb Z)^\times\bigr),
$$

 one has

$$
\prod_{t \in (\mathbb Z/M\mathbb Z)^\times} \bigl(\operatorname{clMap}(\sigma_t^{-1})(c)\bigr)^{\gamma(t)} = 1 \quad \text{in } \mathrm{Cl}(\mathcal O_K) .
$$

**Proof (`ImportsAlt.lean:14–16`).** Apply Lemma 6(2) (`combFloor`) to the commutative group $A = \mathrm{Cl}(\mathcal O_K)$, the map $x(t) = \operatorname{clMap}(\sigma_t^{-1})(c)$, and the universal carry relation of Lemma 5(2) (`carryAll M K c`): this proves (1). Passing (1) directly into Lemma 7 (`comb`) proves (2). $\square$

We close the proof chain by reading both archive consumers of `Stick.coef`, which discharge the assumption left open in [Lemma 5(ii) of §11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound) and in the odd-residue layer of Chapter 11.

**Corollary 10 (The two smoothed Stickelberger annihilators in Chapter 11).** [Lean, read, from Theorem 9]

1. *Half-system Ferrero–Washington annihilator (`FerreroWashingtonIndex/StickH.lean:8–44`, `UpperTheory.V.FW.stickH`).* Let $M > 2$, $L = \mathbb Q(\zeta_M)$, and let $c$ be an odd positive integer coprime to $M$, with $k = (c - 1)/2$ and

$$
g_c(s) = \left\lfloor \frac{c\,\langle c^{-1}s \rangle}{M} \right\rfloor - k, \qquad \theta_{\mathrm{half}} = \sum_{\substack{s \in (\mathbb Z/M\mathbb Z)^\times \\ \langle s \rangle < M/2}} g_c(s)\,[s] \in \mathbb Z[(\mathbb Z/M\mathbb Z)^\times] .
$$

 Then $\theta_{\mathrm{half}}(1 - [-1])$ acts as $0$ on `Additive (ClassGroup (𝓞 L))` via `cycRep M L`.
2. *Weight-one odd-residue annihilator (`OddResidueBounds/ClKill.lean:17–55`, `UpperTheory.V.Odd.clKill`).* Let $M \ge 1$, $K = \mathbb Q(\zeta_M)$, and let $a$ be an odd positive integer coprime to $M$. Set

$$
\operatorname{jv}_M(a, b) = \frac{a\,\langle a^{-1}b \rangle - \langle b \rangle}{M} = \left\lfloor \frac{a\,\langle a^{-1}b \rangle}{M} \right\rfloor, \qquad E_1(M, a, b) = \frac{a - 1}{2} - \operatorname{jv}_M(a, b) .
$$

 Then $\sum_{b \in (\mathbb Z/M\mathbb Z)^\times} E_1(M, a, b)\,\sigma_b^{-1}$ acts as $0$ on `Additive (ClassGroup (𝓞 K))`.

**Proof.** (1) By `thetaFull` ([Lemma 5(i) of §11.4.3.2](11-the-window-bound-vwin.md#11432-from-the-stickelberger-membership-to-a-uniform-class-group-rank-bound), using $M > 2$ and $g_c(-s) = -g_c(s)$), $\theta_{\mathrm{half}}(1 - [-1]) = \sum_{s \in G} g_c(s)[s]$. Under `cycRep_apply`, $[s]$ acts on $y \in \mathrm{Cl}(\mathcal O_L)$ as $\operatorname{clMap}(\sigma_s^{-1})(y)$, so it suffices to check Theorem 9(2) with $\gamma(t) = g_c(t)$ and the three-point weight

$$
\beta(s) = c\,\mathbf 1_{\{u^{-1}\}}(s) - (k + 1)\,\mathbf 1_{\{1\}}(s) - k\,\mathbf 1_{\{-1\}}(s),
$$

where $u \in G$ is the unit modulo $M$ represented by $c$. For every $t \in G$, $\langle t \rangle \ne 0$, so $\langle -t \rangle = M - \langle t \rangle$. Moreover $c\langle c^{-1}t \rangle \equiv \langle t \rangle \pmod M$ with $0 \le \langle t \rangle < M$, so Euclidean division gives $c\langle c^{-1}t \rangle = Mq + \langle t \rangle$ with $q = \lfloor c\langle c^{-1}t \rangle / M \rfloor$. Expanding the three-term sum gives

$$
\sum_{s \in G} \beta(s)\langle st \rangle = c\langle c^{-1}t \rangle - (k + 1)\langle t \rangle - k(M - \langle t \rangle) = (Mq + \langle t \rangle) - \langle t \rangle - kM = M(q - k) = M\,g_c(t),
$$

so `(Stick.coef M L y).2` (`StickH.lean:21`) gives $\prod_{t \in G} \operatorname{clMap}(\sigma_t^{-1})(y)^{g_c(t)} = 1$.

(2) Let $u \in G$ represent $a \bmod M$, and apply Theorem 9(2) with the two-point weight $\beta(s) = a\,\mathbf 1_{\{u^{-1}\}}(s) - \mathbf 1_{\{1\}}(s)$ and $\gamma(t) = \operatorname{jv}_M(a, t)$. Since $M\,\operatorname{jv}_M(a, t) = a\langle a^{-1}t \rangle - \langle t \rangle = \sum_{s \in G} \beta(s)\langle st \rangle$ (`jv_eq`), Theorem 9(2) (`ClKill.lean:44`) gives $\prod_{b \in G} \operatorname{clMap}(\sigma_b^{-1})(c)^{\operatorname{jv}_M(a, b)} = 1$ for every $c \in \mathrm{Cl}(\mathcal O_K)$ (even at $M = 1$ or $M = 2$, without needing $M > 2$). Separately, the Galois norm $\prod_{\sigma \in \mathrm{Gal}(K/\mathbb Q)} \operatorname{clMap}(\sigma)(c) = 1$ vanishes in $\mathrm{Cl}(\mathcal O_K)$ because the norm $N_{K/\mathbb Q}(I)$ of any ideal is generated by a rational integer (`Stk.prod_galois_classGroup_map_eq_one` in `StickelbergerElements/Normkill.lean`). Raising the norm identity to $(a - 1)/2$ and dividing by the $\operatorname{jv}_M$-product gives $\prod_{b \in G} \operatorname{clMap}(\sigma_b^{-1})(c)^{E_1(M, a, b)} = 1$. $\square$

---

## Remarks [Expository]

**1. Comparing three proof routes.** It is instructive to place the archive's proof alongside the two standard proofs in Washington's monograph:

- *General prime-ideal factorization via $K(\zeta_p)$ ([Washington 1997, §6.2, pp. 94–99; Lang 1990, Ch. 1, §2](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)).* Washington proves Theorem 6.10 for **every** prime ideal $\mathfrak P$ of $K = \mathbb Q(\zeta_M)$ not dividing $M$, of arbitrary inertia degree $f$ ($q = N(\mathfrak P) = p^f$). Because $(q) = (\mathfrak P_1 \cdots \mathfrak P_g)^f$ is not squarefree when $f > 1$, he passes to $K(\zeta_p)$, computes the exact $\mathfrak p$-adic valuation $s(a)$ of $g(\chi^{-a})$ as $(p - 1)^{-1}$ times the sum of the base-$p$ digits of $a$ (`Proposition 6.13`, pp. 96–97), sums over the decomposition group $\langle p \bmod M \rangle$ (`Lemma 6.14`, p. 98), and descends an $M$-th root of $g(\chi)^{M\beta}$ from $K(\zeta_p)$ back to $K$ by testing unramifiedness outside $p$ against total ramification at $p$ (`Lemma 6.15`, p. 99).
- *Short degree-one Gauss-sum proof ([Washington 1997, §15.1, Theorem 15.1, pp. 332–334](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)).* When one only wants **class-group annihilation** (rather than the factorization of every higher-degree prime), Chebotarev's theorem reduces to a degree-one prime $\mathfrak p$ above $p \equiv 1 \pmod M$. Washington §15.1 still passes to $K(\zeta_p)$, reads the exponent of $g(\chi)$ modulo $\sigma_a^{-1}\mathfrak P$ from the inertia action of $\mathrm{Gal}(K(\zeta_p)/K)$, and descends $(p - 1)$-st roots from $K(\zeta_p)$ to $K$.
- *The archive's unramified Jacobi-sum route (`StickelbergerTheorem/`).* Like §15.1, the archive uses `degOne` to work at a single degree-one prime $v \mid p$ in each class $c \in \mathrm{Cl}(\mathcal O_K)$. Unlike both §6.2 and §15.1, however, it never adjoins $\zeta_p$, never computes a ramified valuation of $1 - \zeta_p$, and never takes radical extensions to descend generators. Because $J(\chi^{\langle a \rangle}, \chi^{\langle b \rangle})$ already belongs to $\mathcal O_K$ and $(p) = \prod_{t \in G} \mathfrak p_t$ is squarefree, Lemma 3(3)–(4) extracts the carry relation directly in $\mathbb F_p$, and Lemmas 6–7 reconstruct all integral Stickelberger combinations from carry steps by elementary integer division. The cost of using `degOne` is the class-field input (`hilbertClassField` + `chebotarevDegreeOne'`), which the archive already builds for Kummer reflection and ambiguous class bounds elsewhere in Chapter 11.

**2. Plus versus minus parts, and Sinnott's index theorem.** On the real subfield $K^+ = \mathbb Q(\zeta_M + \zeta_M^{-1})$ ($M > 2$), complex conjugation $J = \sigma_{-1}$ acts trivially while $\langle t \rangle + \langle -t \rangle = M$, so $(1 + J)\theta(M) = \sum_{t \in G} \sigma_t^{-1} = N_{K/\mathbb Q}$ acts purely via the rational norm and yields **no** nontrivial relation on $\mathrm{Cl}(\mathcal O_{K^+})$ ([Washington 1997, §6.2, Example (a), p. 94](../sources/SOURCES.md#ch11-stickelberger-theorem-sources); controlling $\mathrm{Cl}(\mathcal O_{K^+})$ requires cyclotomic units and Thaine/Kolyvagin/Rubin or Kato's Euler system, as in §11.4.9). On the minus part, however, Stickelberger's ideal is as large as the analytic class number formula predicts: Iwasawa (1962, for prime powers) and Sinnott (1978, 1980, for general conductors) proved that the index $[\mathbb Z[G]^- : I(M)^-]$ equals $2^a h^-(K)$ for an explicit cohomology factor $2^a$ depending on the number of prime divisors of $M$. [Sinnott 1980; Washington 1997, Theorem 6.19](../sources/SOURCES.md#ch11-stickelberger-theorem-sources) Chapter 11 does not need Sinnott's index formula; it needs only the nonvanishing of odd character projections of $\theta_{\mathrm{half}}$ modulo $\ell^n$ (`sinnott`, `nonvan`, `memZ` in [§11.4.3.1](11-the-window-bound-vwin.md#11431-from-a-finite-difference-to-stickelberger-nonvanishing)) together with the annihilation proved above in Theorem 9 and Corollary 10(1).

---

## Reading the formal sources [Lean, read]

**The sixteen files of `GaloisLibrary/StickelbergerTheorem/` and their direct interfaces.** Paths below use the prefix `GL/` for `src/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/` inside the pinned archive (`lean.tar.gz` SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc`). Every file in `GL/StickelbergerTheorem/` was read in full.

| Archive file and lines | Declaration(s) | Role in the proof | Status |
| --- | --- | --- | --- |
| `GL/StickelbergerTheorem/StickelbergerAt.lean:14–38` | `clMap_refl`, `clMap_trans`, `clRep`, `clRep_apply`, `toQ` | $\mathbb Z[\mathrm{Gal}(K/\mathbb Q)]$-module structure on $\mathrm{Cl}(\mathcal O_K)$ (Def. 1) | [Lean, read] |
| `GL/StickelbergerTheorem/StickelbergerAt.lean:43–71` | `sg`, `sg_apply`, `sgO`, `sgO_apply`, `theta`, `conjI`, `mem_conjI`, `idMap_inv`, `carry`, `StickelbergerAt` | Cyclotomic Galois indexing, preimage conjugates, carry, rational packaging (Def. 1) | [Lean, read] |
| `GL/StickelbergerTheorem/ImportsBis.lean:6–35` | `Stick.red` | Norm-$p$ ideals $\leftrightarrow$ homomorphisms $\mathcal O_K \to \mathbb Z/p\mathbb Z$ (Lemma 1(1)) | [Lean, read] |
| `GL/StickelbergerTheorem/RedRoot.lean:6–25` | `Stick.redRoot` | $\gcd(p, M) = 1 \implies \pi(\zeta_M)$ has order $M$ and $M \mid p - 1$ (Lemma 1(2)) | [Lean, read] |
| `GL/StickelbergerTheorem/SplitInj.lean:7–25` | `Stick.splitInj` | Distinctness of the $\varphi(M)$ conjugate primes $\mathfrak p_t$ (Lemma 1(3)) | [Lean, read] |
| `GL/StickelbergerTheorem/SplitProd.lean:8–48` | `Stick.splitProd` | Coprime divisibility and norm comparison $\prod_t \mathfrak p_t = (p)$ (Lemma 1(3)) | [Lean, read] |
| `GL/StickelbergerTheorem/ImportsTer.lean:6–91` | `Stick.teich` | Teichmüller lift $\chi : \mathbb Z/p\mathbb Z \to R$ of exact order $M$ (Lemma 1(4)) | [Lean, read] |
| `GL/StickelbergerTheorem/DegOne.lean:8–21` | `Stick.degOne` | Degree-one prime outside $S$ in every class $c \in \mathrm{Cl}(\mathcal O_K)$ (Lemma 2) | [Lean, read]; Chebotarev in the [cyclotomic crossing companion](18-chebotarev-cyclotomic-crossing.md); `artFrob` in the [prime selection companion](18-prime-interfaces.md#prime-norm-ideal-classes) |
| `GL/StickelbergerTheorem/JacDvd.lean:6–25` | `Stick.jacDvd` | $J(\chi, \varphi) \mid p$ via fraction field and `jacobiSum_mul_jacobiSum_inv` (Lemma 3(1)) | [Lean, read] |
| `GL/StickelbergerTheorem/Sqfree.lean:6–50` | `sub_prod`, `Stick.sqfree` | Unique subset factorization for divisors of squarefree prime products (Lemma 3(2)) | [Lean, read] |
| `GL/StickelbergerTheorem/FfsumPow.lean:7–91` | `ffsum_pow`, `Stick.ffsum` | Power sums on $\mathbb F_p$ and binomial carry criterion $i + j < p - 1$ (Lemma 3(3)) | [Lean, read] |
| `GL/StickelbergerTheorem/Jacobi.lean:10–77` | `zmod_pow_mul_eq_pow_mul_mod`, `Stick.jacobi` | $J(\chi^{\langle a \rangle}, \chi^{\langle b \rangle}) \in \mathfrak p_t \iff \operatorname{carry}_M(at, bt) = 0$ (Lemma 3(4)) | [Lean, read] |
| `GL/StickelbergerTheorem/CarryPrime.lean:10–78` | `Stick.carryPrime` | Degenerate cases $a=0, b=0, a+b=0$ and $(p)/(J)$ complementation (Lemma 5(1)) | [Lean, read] |
| `GL/StickelbergerTheorem/CarryAll.lean:9–30` | `Stick.carryAll` | Carry annihilation on all $c \in \mathrm{Cl}(\mathcal O_K)$ avoiding $v \mid (M)$ (Lemma 5(2)) | [Lean, read] |
| `GL/StickelbergerTheorem/CombFloor.lean:6–31` | `combFloor_step`, `Stick.combFloor` | Carry-to-floor step and floor-power induction (Lemma 6) | [Lean, read] |
| `GL/StickelbergerTheorem/ZpowSumEqProd.lean:6–78` | `Stick.comb` | Euclidean division, $t = 1$ extraction $M \mid B$, and floor expansion (Lemma 7) | [Lean, read] |
| `GL/StickelbergerTheorem/ImportsAlt.lean:9–16` | `Stick.coef` | Main cyclotomic Stickelberger theorem assembling `carryAll`, `combFloor`, `comb` (Thm. 9) | [Lean, read] |
| `GL/FerreroWashingtonIndex/StickH.lean:8–44` | `FW.stickH` | Three-point weight specialization killing $\theta_{\mathrm{half}}(1 - [-1])$ on $\mathrm{Cl}(\mathcal O_L)$ (Cor. 10(1)) | [Lean, read] |
| `src/.../OddResidueBounds/ClKill.lean:7–55` | `jv_eq`, `Odd.clKill` | Two-point weight + norm specialization killing $E_1(M, a, \cdot)$ on $\mathrm{Cl}(\mathcal O_K)$ (Cor. 10(2)) | [Lean, read] |

**Downstream path to `riemannHypothesis` and archive-wide consumers [Lean, read] / [Community].**

- *Path into Chapter 11 and `riemannHypothesis`.* `Stick.coef` has exactly two direct callers across all $175{,}187$ `.lean` files in `src/`:
  1. `UpperTheory.V.FW.stickH` (`GL/FerreroWashingtonIndex/StickH.lean:21`), which is passed directly into `core` inside both the $\ell = 2$ branch (`FerreroWashington.lean:50`) and the odd-$\ell$ branch (`:86`) of `UpperTheory.V.FW.cyc`, feeding `UpperTheory.V.FW.ferreroWashington` (`:104`), `ExistsIwasawaRankBoundOfFerreroWashington`, `LemmaK`, `HVCore.thmBab_of_lemmaK`, `VWin`, and `riemannHypothesis`.
  2. `UpperTheory.V.Odd.clKill` (`OddResidueBounds/ClKill.lean:44`), which feeds `OddResidueBounds/HomKill.lean` in the odd-residue Galois cohomology bounds of `AutomorphicVarieties/`.
- *Other consumers of the intermediate files.* Several mid-level lemmas of `StickelbergerTheorem/` are reused directly outside `ImportsAlt.lean`: `PrimitiveFrobeniusFixed/` imports `DegOne`, `ImportsBis`, `RedRoot`, `SplitInj`, `SplitProd`, `ImportsTer`, `FfsumPow`, `JacDvd`, and `Sqfree` (in `ValuationKummerElementAtConjugatePrime.lean`, `XEx.lean`, `AlgStep.lean`, `XCongJac.lean`, and `XJacPowNe.lean`); `StickelbergerAt.lean` (`clMap_refl`, `clMap_trans`, `clRep`, `sg`) is also imported by `PlacesOfRationals/GenLeOfFintype.lean`, `CyclotomicInertiaSpan/OnePrimeOfTop.lean`, `StickelbergerElements/Normkill.lean`, and `OddResidueBounds/FixField.lean` and `ActEx.lean`.
- *Export-closure check (`[Community]`) and answer to the open question of [the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#reading-the-formal-sources-lean-read).* Checked against James Shore's `v0.2.1` union export `cone-decls.txt.gz` (`b0c968a99cd89ab1aa8db9d4af2f69722810903181d6f6094553e3420b02f297`, $804{,}912$ declarations): out of the $34$ declarations in `GL/StickelbergerTheorem/`, **$31$ are present** (`True`)—all $15$ exported theorems, all $4$ `private` helpers (`combFloor_step`, `ffsum_pow`, `zmod_pow_mul_eq_pow_mul_mod`, `sub_prod`), and all $12$ active definitions and lemmas in `StickelbergerAt.lean` (`clMap_refl`, `clMap_trans`, `clRep`, `clRep_apply`, `sg`, `sg_apply`, `sgO`, `sgO_apply`, `conjI`, `mem_conjI`, `idMap_inv`, `carry`). Only the $3$ rational-group-ring definitions `toQ`, `theta`, and `StickelbergerAt` are absent (`False`), because both `FW.stickH` (`True`) and `Odd.clKill` (`True`) consume the integer-coefficient theorem `Stick.coef` directly. As for the remaining `jacobiSum` files noted at the end of [the Gauss–Jacobi page](05-gauss-jacobi-fermat.md#reading-the-formal-sources-lean-read), `UpperTheory.V.ML.xCongJac` (`XCongJac.lean`) and the private Jacobi-power lemmas of `XJacPowNe.lean` are present in `cone-decls.txt.gz` (`True`), whereas `DiscreteGroups/GlobalIrreducibility/DzStickValSub.lean` (`DiscreteGroups.sglob.Stick.GSDatum.*`) is absent (`False`).
- *Disambiguation of similarly named archive modules.* Three other families in `src/` carry `Stickelberger` or `Stick` in their names: (i) `AutomorphicVarieties/StickelbergerElements/` and `StickelbergerCharacterEval/` (`UpperTheory.V.Stk.*`, `UpperTheory.V.B5.*`), which evaluate higher twisted Stickelberger elements at Dirichlet characters in terms of generalized Bernoulli numbers (`groupRingCharEval_stickelbergerTheta_eq_neg_genBernoulli`, `True` in `cone-decls.txt.gz`); (ii) `DiscreteGroups/GlobalIrreducibility/DzPinA.lean`, `DzPinB.lean`, `DzDigShift.lean`, and `DzStickValSub.lean` (`DiscreteGroups.sglob.Stick`), which formalize finite-field $\mathbb F_{p^n}$ Gauss-sum valuations via base-$p$ digit sums `Stick.dsum` (absent from `cone-decls.txt.gz`); and (iii) `GlobalTheory.FrobStick` / `frobeniusStickelbergerDetMulSigmaCube` in `AbelianVarietyTheory/` and `Formalism/LocalToGlobal/`, which is the classical **Frobenius–Stickelberger elliptic determinant identity** for Weierstrass $\sigma$- and $\wp$-functions (a homonym from elliptic function theory, unrelated to cyclotomic class-group annihilation). [Full declaration and hash ledger](../sources/SOURCES.md#ch11-stickelberger-theorem-sources)
