# 10.4.12.9 Recovering compatible ideals by intersection {#adic-compatible-ideals-intersection}

## Motivation

An ideal on an infinitesimal neighborhood is given by its image in a quotient ring. In the affine-open argument, these images come at every precision on the same completed ring. To recover them from a single ideal, we lift an element successively while preserving its original residue. The limit must belong to every ideal in the sequence. The [preceding section](10-adic-complete-ring-noetherian-lift.md#adic-complete-ring-noetherian-lift) supplies the completed ring used in this application.

## Examples at finite precision [Expository]

In the ring of $p$-adic dual numbers, the tower $(p\epsilon,p^{e+1})$ permits a scalar tail at depth $e+1$ and requires the coefficient of $\epsilon$ to be divisible by $p$ at every level. Their intersection keeps precisely the multiples of $p\epsilon$.

In $k[[t,y]]$ with $J=(t,y)$, the truncated equations $y=t+\cdots+t^e$ define ideals after adjoining $J^{e+1}$. The next term has degree $e+1$, so both equations give the same ideal at the earlier precision. The limiting equation is $y=t/(1-t)$. The calculations below lift arbitrary elements at every starting level.

## Definitions and the finite-level lemma

Let $C$ be a commutative ring with identity, $J$ an ideal, and $J^0=C$. Write $q_n:C\to C/J^n$ for reduction. The ring is **$J$-adically precomplete** if every sequence $(a_n)$ with $a_m-a_n\in J^m$ for $m\le n$ admits $L\in C$ such that $a_n-L\in J^n$ for every $n$. Equivalently, every compatible family in the quotients $C/J^n$ has a representative in $C$. Take a representative at each level, including an arbitrary one at level zero. The congruences say exactly that the family is compatible and that $L$ represents it.

The ring is **$J$-adically separated** if $\bigcap_{n\ge0}J^n=0$. Then two representatives of the same family agree. Mathlib's `IsAdicComplete J C` combines precompleteness and separation. Its module formulation uses $J^n\cdot C=J^n$ for the ring as a module over itself. [Fixed definitions and comparison map](../sources/SOURCES.md#chapter-10-adic-compatible-ideals-intersection)

**Lemma.** Suppose ideals $u_e\subseteq C$, indexed by $e\ge0$, satisfy $u_e=u_{e+1}+J^{e+1}$. Then $u_{e+1}\subseteq u_e$, $J^{e+1}\subseteq u_e$, and reduction sends $u_{e+1}/J^{e+2}$ onto $u_e/J^{e+1}$.

*Proof.* Both containments follow from the sum. For $a\in u_e$, write $a=b+c$ with $b\in u_{e+1}$ and $c\in J^{e+1}$. Thus $b$ represents the class of $a$ at level $e$. The reduction is defined because $J^{e+2}\subseteq J^{e+1}$. This gives the one-step lift with error $a-b\in J^{e+1}$. [Fixed finite step](../sources/SOURCES.md#chapter-10-adic-compatible-ideals-intersection)

## Theorem. The actual intersection recovers every layer [Lean, read]

Suppose $C$ is $J$-adically complete and $u_e=u_{e+1}+J^{e+1}$ for all $e\ge0$. Set $U=\bigcap_{l\ge0}u_l$. For every $e\ge0$,
$
U+J^{e+1}=u_e.
$
The equality also holds under precompleteness alone.

*Proof.* Since $U\subseteq u_e$ and $J^{e+1}\subseteq u_e$, the sum on the left is contained in $u_e$. For the other inclusion fix an arbitrary $x\in u_e$. Start with $s_0=x$. Recursively choose $s_{r+1}\in u_{e+r+1}$ using the lemma at index $e+r$, so that
$
s_r\in u_{e+r},\qquad s_r-s_{r+1}\in J^{e+r+1}.
$
Keep this one sequence for all precision tests. For $r\le q$, telescoping gives
$
s_r-s_q=\sum_{i=r}^{q-1}(s_i-s_{i+1})\in J^{e+r+1},
$
because each summand lies in $J^{e+i+1}\subseteq J^{e+r+1}$. The empty sum handles $q=r$. In particular $s_r-s_q\in J^r$. By precompleteness there is $L\in C$ with $s_q-L\in J^q$ for every $q\ge0$.

For any $l\ge0$, take $q=l+1$. Descendingness puts $s_q\in u_{e+q}\subseteq u_l$, and $s_q-L\in J^{l+1}\subseteq u_l$. Subtracting inside the original ideal gives $L\in u_l$, hence $L\in U$. For every $r\ge0$, take $q=e+r+1$. Then
$
s_r-L=(s_r-s_q)+(s_q-L)\in J^{e+r+1}.
$
The first difference lies in $J^{e+r+1}$ by telescoping and the second by the choice of $q$. In particular $x-L\in J^{e+1}$, so $x=L+(x-L)$ lies in $U+J^{e+1}$ with the original residue. A2 uses this last bridge with $r=0$. [Fixed recursion, limit and recovery](../sources/SOURCES.md#chapter-10-adic-compatible-ideals-intersection)

### Recovered classes and their representatives

At level $e$, reduction sends $U/(U\cap J^{e+1})$ to $u_e/J^{e+1}$. Its inverse sends the class of $x$ to the class of any $L$ produced above. Different lifts of the same quotient class differ by an element of $U\cap J^{e+1}$. The congruence $x-L\in J^{e+1}$ verifies the inverse on the given class. Starting with a representative from $U$ recovers its class modulo $U\cap J^{e+1}$.

For the whole tower, let $K=\bigcap_{n\ge0}J^n\subseteq U$. A coherent family in the ideals $u_l/J^{l+1}$ gives a compatible family in $C/J^{l+1}$. Its representative $L\in C$ satisfies $a_l-L\in J^{l+1}\subseteq u_l$ for each representative $a_l\in u_l$ at level $l$. Hence $L\in U$. Conversely each $L\in U$ gives a coherent family by reduction, and the entire fiber of any family is $L+K$. Thus $U/K\simeq\varprojlim_l u_l/J^{l+1}$. Separation gives $K=0$ and in particular gives uniqueness of the limit of a fixed correction sequence. A single prescribed residue has fiber $L+(U\cap J^{e+1})$ even when $C$ is separated.

## Two full calculations [Expository]

### $p$-adic dual numbers

Let $p$ be prime and $C=\mathbb Z_p[\epsilon]/(\epsilon^2)$, $J=(p)$ and $u_l=(p\epsilon)+J^{l+1}$. A $p$-adic integer is a compatible family modulo the powers of $p$. Its digits $0\le a_i<p$ are recovered successively from reduction modulo $p^{i+1}$. Each element of $C$ has unique coordinates $a+b\epsilon$, and reduction modulo $J^n$ reduces each coordinate modulo $p^n$. Compatible reductions determine both coordinates, proving completeness directly.

At every level, membership in $u_l$ says exactly $a\in p^{l+1}\mathbb Z_p$ and $b\in p\mathbb Z_p$. The generator $p\epsilon$ contributes every multiple of $p$ in the second coordinate. The ideal $J^{l+1}$ contributes scalar multiples of $p^{l+1}$ and second coordinates already divisible by $p$. The inclusions of successive powers give $u_{l+1}+J^{l+1}=u_l$. Intersecting forces every digit of $a$ to vanish, with precisely $p\mathbb Z_p$ left in the second coordinate. Thus the intersection is $(p\epsilon)$.

Fix $e$, write $N=e+1$, and take $x=a+b\epsilon\in u_e$. Write $a=\sum_{i\ge N}a_ip^i$ and set
$
s_r=x-\sum_{N\le i<N+r}a_ip^i,\qquad L=b\epsilon .
$
The scalar coordinate of $s_r$ lies in $p^{N+r}\mathbb Z_p$, so $s_r\in u_{e+r}$. The adjacent error is $a_{N+r}p^{N+r}$, and the full error $s_r-L$ is the scalar tail in $p^{N+r}\mathbb Z_p$. In particular $x-L=a\in J^N$. Across an entire coherent family the second-coordinate classes $b\bmod p^{l+1}$ recover $b$ digit by digit, beginning with the forced zero digit at position zero. This recovers all the classes, including the zero image of $p\epsilon$ modulo $p$.

### A moving equation in two-variable power series

Let $k$ be a field, $C=k[[t,y]]$, and $J=(t,y)$. Set $f(t)=\sum_{i\ge1}t^i=t/(1-t)$, $f_{<N}(t)=\sum_{1\le i<N}t^i$ for $N\ge1$, and
$
u_l=(y-f_{<l+1}(t))+J^{l+1}.
$
A series belongs to $J^n$ exactly when its monomials have total degree at least $n$. Indeed, multiplication by a degree-$n$ monomial has this property, and every such series is a sum of multiples of degree-$n$ monomials. To obtain that sum, assign each term to one of the finitely many degree-$n$ monomials dividing it and collect the multiples. Thus compatible residues determine each coefficient of a unique series. Adjacent equations differ by $t^{l+1}$, which gives $u_{l+1}+J^{l+1}=u_l$.

Use the new variable $z=y-f(t)$. The substitutions $y=z+f(t)$ and $z=y-f(t)$ are defined coefficient by coefficient, since the substituted series have zero constant term. They are inverse and preserve the ideals of terms of degree at least $n$. In these coordinates $u_l=(z)+J^{l+1}$ since $f-f_{<l+1}\in J^{l+1}$. Write $x=b(t,z)z+c(t)$ by splitting off its $z^0$ coefficient. Membership in $u_l$ is equivalent to $c(t)\in t^{l+1}k[[t]]$. Thus the intersection is $(z)=(y-f(t))$ in the original $C$.

Take any $x\in u_e$, put $N=e+1$, and write $c(t)=\sum_{i\ge N}c_it^i$. The corrections
$
s_r=x-\sum_{N\le i<N+r}c_it^i,\qquad L=x-c(t)
$
start at the original $x$. Their evaluated tails give $s_r\in u_{e+r}$, with $s_r-s_{r+1}=c_{N+r}t^{N+r}$ and $s_r-L\in J^{N+r}$. Thus $x-L\in J^N$ and $L\in(y-f(t))$. For an entire coherent family, read the coefficients of monomials in $(t,z)$ with positive $z$ exponent once the cutoff passes their total degree. The pure $t$ coefficients vanish at every level. Substituting $z=y-f(t)$ in the recovered series gives an element of the original intersection and reproduces each input class.

## Remarks on the hypotheses [Expository]

**Without adjacent compatibility.** In the complete separated ring $C=k[[t]]$ with $J=(t)$, set $u_0=C$ and $u_l=(t)$ for $l\ge1$. The family is descending and contains $J^{l+1}$ at each level. The intersection is $(t)$, and its sum with $J$ is $(t)\ne u_0$. The missing adjacent lift is at level zero. In any ring, recovery at every level implies adjacent compatibility: if $u_i=U+J^{i+1}$ for all $i$, then $u_{e+1}+J^{e+1}=U+J^{e+1}=u_e$ by $J^{e+2}\subseteq J^{e+1}$.

**Without precompleteness.** Take the separated ring $C=\mathbb Q[t,y]$ with $J=(t)$. For $F(t)=\sum_{j\ge1}t^{j!}$ let $F_{<N}$ be its truncation in degrees below $N$. Put $u_l=(y-F_{<l+1}(t),t^{l+1})$. Adjacent compatibility holds since the truncations differ by a multiple of $t^{l+1}$. Polynomial division by the monic linear equation shows that $P(t,y)\in u_l$ exactly when $P(t,F(t))\equiv0\bmod t^{l+1}$. Thus the intersection is the kernel of evaluation at $F$.

This kernel is zero. For nonzero $P(t,y)$ let $D=\deg_t P$ and $d=\deg_y P$. Write $B_m=\sum_{1\le j\le m}t^{j!}$. If $P(t,F)=0$, then $P(t,B_m)$ is divisible by $t^{(m+1)!}$ since $F-B_m$ is. Its degree is at most $D+d\,m!<(m+1)!$ for all large $m$, so $P(t,B_m)=0$ for all such $m$. The distinct $B_m$ would give infinitely many roots of the nonzero polynomial $P(t,y)$ over $\mathbb Q(t)$. Hence $U+J=(t)$ while $u_0=(y,t)$. For the original $x=y\in u_0$, the corrections $s_r=y-F_{<r+1}$ have the required errors at every step. They cannot converge in $C$: a simultaneous representative would have the infinitely many nonzero coefficients of $y-F$ in the formal $t$-expansion over $\mathbb Q[y]$. The ring is Noetherian, $J$ is principal, and $\bigcap_n(t^n)=0$ by the polynomial degree test.

**Separation and finiteness.** Dropping separation alone preserves the equality. For example, let $C=k[[t]]\times k$ and $J=(t)\times k$. The classes in $C/J^n$ for $n\ge1$ recover the first coordinate and leave the second arbitrary. This ring is precomplete with $K=0\times k$. With $u_l=J^{l+1}$, the constant zero correction sequence has all of $K$ as its limits. The theorem uses no Noetherianity and no finite generation of $J$, of the $u_l$, or of $U$. The lifting uses the precomplete field directly.

## The ideal used on the affine open [Lean, read]

At `IdealSheafEqOfReductionAgreeOnAffineOpen.lean:66–68`, the existing completion package takes $B=\Gamma(W,V)$ and $I_B=I.\mathrm{map}(\mathrm{cst}(f,V))$. It supplies the same $C$, the map $\varphi:B\to C$, and the completeness field `hC` for $J=I_B.\mathrm{map}(\varphi)$. The Noetherian and flatness fields enter the surrounding argument. For each $l$ set $u_l=((t_l).\mathrm{ideal}(V)).\mathrm{map}(\varphi)$. Lines 81–92 use `ht`, the base-ideal calculation `F2`, and preservation of sums and powers under ideal map to obtain `F5`, the adjacent equality for exactly this $u_l$ and $J$.

Line 93 applies `GlobalTheory.T.iInf_sup_pow_eq_of_adic_compatible_ideals` to these data. Its `F6 e` is the recovery equality for $U=\bigcap_l ((t_l).\mathrm{ideal}(V)).\mathrm{map}(\varphi)$ inside $C$. Lines 94–98 use `F1` and the spectrum base-ideal sum interface to express the pullback of $t_e$ as the sum of the base ideals of this same $U$ and $J^{e+1}$ on $\operatorname{Spec}C$. The base-ideal calculus, proper-map reduction comparison and subsequent descent enter through their named interfaces. [Original call and remaining inputs](../sources/SOURCES.md#chapter-10-adic-compatible-ideals-intersection)

**Literature and reading status.** The Stacks Project, *Commutative Algebra*, version ed88ff78, printed p. 203, Example 86.2 and Lemma 86.3, gives the countable surjective inverse-system lifting precedent. Lemma 86.4 on the same page gives inverse-limit exactness under the Mittag–Leffler condition. The proof here uses the explicit A2 corrections and precompleteness in the original ring. The body and two wrappers were read at author-level local R3. The affine reading covers the specified consumer lines. Independent review, pinned Lean kernel replay and compiled reachability from Main remain [Open]. [Printed source](https://stacks.math.columbia.edu/download/algebra.pdf) · [Declarations and scope](../sources/SOURCES.md#chapter-10-adic-compatible-ideals-intersection)

[§10.4.12.10](10-proper-adic-reduction-detection.md#proper-adic-reduction-detection) supplies the geometric detection used by the affine comparison after this intersection has recovered the layers.
