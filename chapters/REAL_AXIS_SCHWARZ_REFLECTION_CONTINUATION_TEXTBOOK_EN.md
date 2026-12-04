# Schwarz reflection across the real axis

## Motivation

Suppose a complex function is holomorphic above an interval of the real axis, has a continuous trace there, and takes real values on the interval. The trace specifies how to fill in a neighborhood below the interval. The problem is to show that the filled-in function has a complex derivative **on** the interval, where the open upper and lower pieces do not overlap. We will use the triangle criterion from Chapter 1 to prove this step. [Morera’s theorem, local primitives, and countable exceptions](MORERA_LOCAL_PRIMITIVES_AND_COUNTABLE_EXCEPTION_SUPPLY_TEXTBOOK_EN.md#segment-integrals-and-the-triangle-criterion)

Chapter 2 uses the word *reflection* when carrying zeros from $s$ to $1-s$ using a functional equation. That calculation begins with an identity for functions already defined at the two arguments. Schwarz reflection begins with one-sided data and produces a function on a larger open set. The last section traces the two uses and a third one, the global conjugation identity for a real Dirichlet character. [Chapter 2, §2.4.2](02-functional-equations-and-primitive-characters.md#242-functional-equation-reflection-in-the-critical-strip)

## Two calculations

### A polynomial across a diameter

On the upper half of $|z|<2$, take $f(z)=z^2+2z$ with trace $f(x)=x^2+2x$. At any lower-half point in the disk, the proposed extension is
$$
F(z)=\overline{f(\bar z)}
=\overline{(\bar z)^2+2\bar z}
=z^2+2z.
$$
The same polynomial gives the upper values and the trace. For example, $f(i)=-1+2i$ gives $F(-i)=-1-2i$. The difference quotient through the diameter is valid for every sufficiently small nonzero complex $h$:
$$
\frac{F(x+h)-F(x)}{h}
=\frac{(x+h)^2+2(x+h)-x^2-2x}{h}
=2x+2+h.
$$
Thus $F'(x)=2x+2$. Away from the diameter the same quotient at $z$ gives $F'(z)=2z+2$. On the lower half it also equals $\overline{f'(\bar z)}$. The coefficients at a real center $x$ are $x^2+2x$, $2x+2$, $1$, and then zero.

### A local rational function

Use the upper half of $|z|<\tfrac12$ and the formula
$$
f(z)=\frac{1+z}{1-z}.
$$
The denominator stays nonzero since $|1-z|\ge 1-|z|>\tfrac12$. On the diameter its numerator and denominator are real. On the lower side,
$$
\overline{f(\bar z)}
=\frac{\overline{1+\bar z}}{\overline{1-\bar z}}
=\frac{1+z}{1-z}.
$$
In particular, multiplying numerator and denominator by $1+i/4$ gives $f(i/4)=(15+8i)/17$, so $F(-i/4)=(15-8i)/17$. At any $z$ of the full disk and for small nonzero $h$ with $z+h$ in the disk, the numerator of the difference of fractions is
$$
(1+z+h)(1-z)-(1+z)(1-z-h)=2h.
$$
Hence
$$
\frac{F(z+h)-F(z)}{h}
=\frac{2}{(1-z-h)(1-z)}
\longrightarrow \frac{2}{(1-z)^2}.
$$
In particular $F'(0)=2$, with the same limit even if the increments cross the real axis. At a real center $x$ in the disk, put $w=z-x$. The geometric series for $F(x+w)=-1+2/(1-x-w)$ gives
$$
F(x+w)=\frac{1+x}{1-x}+
\sum_{n=1}^{\infty}\frac{2}{(1-x)^{n+1}}w^n
$$
for $|w|<\min(\tfrac12-|x|,1-x)$. The local hypothesis at the diameter avoids the pole at $1$.

## Definitions and theorem

Let $U\subset\mathbb C$ be open and invariant under complex conjugation. Write $U^+=\{z\in U:\Im z>0\}$, $U^-=\{z\in U:\Im z<0\}$ and $I=U\cap\mathbb R$. The upper closed side means $U^+\cup I$ with its relative topology. At each $x\in I$ a disk centered at $x$ lies in $U$ and meets both open sides. A disk centered on $\mathbb R$ is the basic case. For a local statement near an interval, these disks can be chosen individually, within the neighborhood on which the one-sided hypotheses hold.

**Theorem (real-axis Schwarz reflection).** Suppose $f$ is holomorphic on $U^+$ and extends continuously to $U^+\cup I$, with $f(x)\in\mathbb R$ for $x\in I$. Use $f$ also for the extended trace. Then
$$
F(z)=
\begin{cases}
f(z), & z\in U^+\cup I,\\
\overline{f(\bar z)}, & z\in U^-
\end{cases}
$$
is holomorphic on $U$. It satisfies $F(\bar z)=\overline{F(z)}$. Every holomorphic extension of $f|_{U^+}$ to $U$ agrees with $F$ on each component of $U$ that meets $U^+$. In particular the extension is unique on any symmetric domain or disk meeting the real axis. At each $x\in I$, all Taylor coefficients of $F$ about $x$ are real. [Paper] [Alexander Kupers, *Lectures on complex analysis*, 30 April 2020, §6.3, Lemma 6.3.1 and Theorem 6.3.2, pp. 46–48](https://www.utsc.utoronto.ca/people/kupers/wp-content/uploads/sites/50/2020/12/complex-analysis-2019.pdf#page=52)

## Lemma on integrals up to the diameter

Let $D$ be an open disk centered on $\mathbb R$ and let $G$ be continuous on $D$ and holomorphic on its open upper half. For every closed triangle $T\subset D\cap\{\Im z\ge 0\}$, the oriented boundary integral of $G$ vanishes. The lower-half version holds as well.

*Proof.* A degenerate triangle has zero boundary integral by signed segment additivity. For a nondegenerate $T$, let $p$ be its barycenter, so $\Im p>0$. For $0<\epsilon<1$ set $T_\epsilon=(1-\epsilon)T+\epsilon p$. By convexity $T_\epsilon\subset T$ and all of $T_\epsilon$ has imaginary part at least $\epsilon\Im p>0$. Cauchy–Goursat in the open half-disk gives $\int_{\partial T_\epsilon}G(z)\,dz=0$.

For an oriented edge $a\to b$ of $T$, put $\gamma(t)=a+t(b-a)$ and $\gamma_\epsilon(t)=(1-\epsilon)\gamma(t)+\epsilon p$ for $0\le t\le 1$. Then $\gamma_\epsilon'=(1-\epsilon)(b-a)$, and $\sup_t|\gamma_\epsilon(t)-\gamma(t)|\le\epsilon\operatorname{diam}(T)$. The functions $G\circ \gamma_\epsilon$ converge uniformly to $G\circ \gamma$ by uniform continuity on the compact $T$. If $J_\epsilon$ and $J$ are the directed edge integrals, then
$$
|J_\epsilon-J|
\le |b-a|\left((1-\epsilon)\sup_t|G(\gamma_\epsilon(t))-G(\gamma(t))|
+\epsilon\sup_{z\in T}|G(z)|\right)
\longrightarrow 0.
$$
Sum the three limits to obtain the asserted zero integral on $\partial T$. For the lower half the barycenter has $\Im p<0$, and the same truncation gives $\Im z\le\epsilon\Im p<0$ throughout $T_\epsilon$. The edge estimate is independent of the sign. $\square$

## Proof of the theorem

**Continuity and the two open halves.** The lower formula is continuous on $U^-\cup I$ as a composition of continuous maps. At a real point $x$ its value is $\overline{f(x)}=f(x)$. More explicitly, for $z$ approaching $x$ from below,
$$
|F(z)-f(x)|=|f(\bar z)-f(x)|\longrightarrow 0,
$$
because $\bar z$ approaches $x$ in the upper closed side. For points on or above the line the limit follows directly from continuity of $f$. Thus $F$ is continuous on $U$, including at each $x\in I$.

For $z\in U^-$, choose $h\ne 0$ small enough that $z+h\in U^-$. Then
$$
\frac{F(z+h)-F(z)}{h}
=\overline{\frac{f(\bar z+\bar h)-f(\bar z)}{\bar h}}
\longrightarrow \overline{f'(\bar z)}.
$$
This gives holomorphy below the axis. On $U^+$ it follows from the hypothesis.

**Holomorphy on the diameter.** Fix $x\in I$ and an open disk $D$ centered at $x$ and contained in $U$. Take a closed nondegenerate triangle $T\subset D$ with positive orientation. If it lies on one closed side, apply the lemma. This includes a triangle touching the real line only at a vertex or along an edge. If it has points strictly on both sides, intersect it with each closed half-plane. The resulting two convex polygons meet along the same closed segment of the real axis. Subdivide each polygon into triangles by diagonals from a vertex. Each triangle lies on its corresponding closed side and has zero boundary integral by the lemma. Adding the integrals cancels internal diagonals in opposite orientations. The common real segment also occurs twice in opposite orientations with the same continuous integrand $F$, so its contributions cancel. What remains is precisely $\int_{\partial T}F(z)\,dz$ by additivity along subdivided original edges. Degenerate triangles give zero by signed segment additivity. Continuity and the vanishing on every closed triangle in $D$ are the hypotheses of the triangle form of Morera, which now yields holomorphy throughout $D$. [Chapter 1, triangle criterion](MORERA_LOCAL_PRIMITIVES_AND_COUNTABLE_EXCEPTION_SUPPLY_TEXTBOOK_EN.md#segment-integrals-and-the-triangle-criterion)

**Uniqueness.** On any component $V$ of $U$ meeting $U^+$, two holomorphic extensions agree on the nonempty open set $V\cap U^+$. The identity theorem gives agreement on $V$. Every component containing a point of $I$ contains a disk around it and therefore meets $U^+$. If the open set is disconnected and has a component entirely below the axis, the prescribed reflection formula still defines $F$ there. Agreement with the given upper function alone imposes no uniqueness on that component. Requiring the conjugation identity also determines its value.

**Taylor coefficients.** The conjugation identity follows by applying the defining formula at the conjugate pair on the two sides, and from reality on $I$. Fix $x\in I$ and expand $F(x+w)=\sum_{n\ge 0}a_n w^n$ on a disk about $x$ contained in $U$. As $x=\bar x$, for $w$ in that disk in the increment variable we have
$$
\sum_{n\ge 0}a_n w^n
=F(x+w)
=\overline{F(x+\bar w)}
=\sum_{n\ge 0}\bar a_n w^n.
$$
The last equality follows by conjugating the partial sums and passing to the limit. Uniqueness of power series gives $a_n=\bar a_n$ for every $n$, including $a_0$. Equivalently, every derivative $F^{(n)}(x)=n!a_n$ is real. $\square$

## Remarks

**Where the hypotheses enter.** For the constant upper function $f(z)=i$, the continuous boundary trace is $i$, and the prescribed lower formula is the constant $-i$. Their limits disagree at every real point, so the reflected function is discontinuous there. The original constant does have the holomorphic extension $F\equiv i$. The counterexample concerns the conjugate prescription. In the theorem continuity to the boundary supplies the common value and the uniform edge limit. Holomorphy on the open sides supplies Cauchy–Goursat. Symmetry ensures $\bar z$ lies in the domain of the original data at each lower point.

**Another straight line.** For the oriented line $a+e^{i\theta}\mathbb R$, the affine coordinate $w=e^{-i\theta}(z-a)$ sends the chosen side to $\Im w>0$. Apply the theorem in $w$ for a real-valued trace and substitute back. The reflected argument is $a+e^{2i\theta}\overline{z-a}$. Reality of Taylor coefficients refers to the $w$ coordinate.

## Three uses of reflection in the reading

| Operation | Given data | What the operation supplies |
| --- | --- | --- |
| Schwarz boundary continuation | An upper-side holomorphic function and a continuous real trace on a symmetric neighborhood | A holomorphic extension across the real axis, unique on the component of continuation, with real Taylor coefficients at its real centers. The geometric reflection is $z\mapsto\bar z$, with a conjugation of the value as well. |
| Functional equation at $1-s$ | Zeta or a completed primitive $L$-function and its already established functional equation | Transport between the two arguments. $s\mapsto 1-s$ is a holomorphic half-turn about $1/2$ and swaps the two sides of $\Re s=1/2$. In the primitive case it also exchanges the character and its inverse. Gamma factors and exceptional arguments matter when passing to uncompleted zero statements. |
| Global conjugation for real Dirichlet characters | The already entire $L(s,\chi)$ for a nonprincipal character with $\chi^2=1$, with conjugation agreement on $\Re s>1$ | The identity $L(\bar s,\chi)=\overline{L(s,\chi)}$ everywhere, by the identity theorem. Evaluating at $\sigma\in\mathbb R$ gives $\Im L(\sigma,\chi)=0$. |

**Chapter 2’s calls. [Lean, read]** In A2, `Formalism.VW.rh_of_right` evaluates `riemannZeta_one_sub` at $1-s$ and checks the excluded arguments and the nonzero factors in the left-zero case. `Formalism.VW.critLine` and `Claim.prim_reflect` use `IsPrimitive.completedLFunction_one_sub` for the inverse character. An initial zero makes the corresponding completed value vanish, and the functional equation gives the completed zero at $1-s$. `Claim.strip` first passes to the inducing primitive character and then uses `Claim.prim_reflect`. The chapter applies these statements under its right-half-plane nonvanishing hypotheses. [Chapter 2, §§2.4.2–2.4.3](02-functional-equations-and-primitive-characters.md#242-functional-equation-reflection-in-the-critical-strip)

**Chapter 4’s call. [Lean, read]** A2’s `realCharConj` compares the entire functions $L(s,\chi)$ and $\overline{L(\bar s,\chi)}$, using their agreement near $2$ supplied by the convergent Dirichlet series. Its direct consumer `real_character_lfunction_im_eq_zero` substitutes a real argument. Then `real_lfunction_real_on_reals` uses that vanishing imaginary part in the intermediate-value argument with the limit $1$ at $+\infty$ and the assumed absence of real zeros on the ray. The arithmetic inputs and positivity argument are treated in the earlier Chapter 4 presentation. [Chapter 4, §4.10.25](04-auxiliary-prime-pairs-and-host-fields.md#41025-the-siegel-lower-bound-from-biquadratic-product-series)

**Evidence.** The proof above is a classical textbook proof supplied by the book [Expository]. At the pinned Mathlib revision, `HasDerivAt.conj_conj` handles the derivative on the reflected open half and `Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn` supplies a rectangle form of the Morera criterion [Lean, read]. The search for a pinned declaration of the full boundary continuation theorem remains open [Open]. The A2 calls documented here concern functional equations and global conjugation. [Declaration and source ledger](../sources/SOURCES.md#chapter-2-real-axis-schwarz-reflection)

Straightening two analytic arcs lets this theorem continue both directions of a conformal correspondence. Their reflected inverse identities supply the nonzero boundary derivatives. [Analytic boundary arcs and arclength density](ANALYTIC_BOUNDARY_ARCS_AND_HARMONIC_MEASURE_DENSITY_TEXTBOOK_EN.md)
