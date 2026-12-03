# Differentiating the principal complex power

## Motivation

The difference of smoothed zero terms uses $u^{\rho-1}$ for real $u$ near $1$. The Dirichlet partial-sum argument instead integrates a derivative of $t^{-s}$, and the zeta growth argument uses both $t^{-s}$ and $t^{1-s}$. In each case the variable is the base. A single complex derivative supplies all three once the real interval is embedded in the domain of the same principal power. [Chapter 4, zero-density input](04-auxiliary-prime-pairs-and-host-fields.md#474-lemmas-and-proofs-the-zero-density-box) · [De-smoothing](04-auxiliary-prime-pairs-and-host-fields.md#4106-the-differenced-explicit-formula-differenced_explicit_formula) · [Polynomial growth](04-auxiliary-prime-pairs-and-host-fields.md#4109-uniform-polynomial-growth-in-the-half-plane-lfunction_polynomial_growth-and-exlf_growth)

## Worked examples

**A positive interval with a nonreal exponent. [Expository]** Put $\lambda=\pi/\log 2$ and $s=1/2+i\lambda$. The Dirichlet integral on $[1,2]$ has integrand $t^{-s-1}$. Since $t>0$, this is $t^{-3/2}\exp(-i\lambda\log t)$. With $t=e^u$ and $dt=e^u\,du$, the entire integral is
$$
\int_1^2 t^{-s-1}\,dt
=\int_0^{\log 2} e^{-su}\,du
=\frac{1-e^{-s\log 2}}{s}
=\left(1+\frac{1}{\sqrt 2}\right)\frac{1/2-i\lambda}{1/4+\lambda^2}.
$$
Here $\exp(-i\lambda\log 2)=-1$ and $\exp(-(\log 2)/2)=1/\sqrt 2$. Thus multiplying the integral by $s$ gives $1+1/\sqrt 2$, exactly the difference $1^{-s}-2^{-s}$ in the original unit-interval call.

**The two sides of the negative axis. [Expository]** For $\varepsilon>0$, put $z_\pm=-4\pm i\varepsilon$. Their moduli are $\sqrt{16+\varepsilon^2}$ and their principal arguments are $\pm(\pi-\arctan(\varepsilon/4))$. For $a=1/2$,
$$
z_\pm^{1/2}
=(16+\varepsilon^2)^{1/4}
\left(\cos\frac{\pi-\arctan(\varepsilon/4)}2
\ \pm i\sin\frac{\pi-\arctan(\varepsilon/4)}2\right)
\longrightarrow \pm 2i .
$$
The value at $-4$ itself is $2i$. Along the lower approach the numerator $z_-^{1/2}-(-4)^{1/2}$ tends to $-4i$, and $|z_-+4|=\varepsilon$. The modulus of the ordinary difference quotient therefore diverges. This gives a failure of the derivative statement with the slit-plane hypothesis deleted, even at a nonzero base.

## Definitions

Let
$$
\Omega=\mathbb C\setminus(-\infty,0]
=\{z:\operatorname{Re}z>0\text{ or }\operatorname{Im}z\ne0\},\qquad
S=\{w:-\pi<\operatorname{Im}w<\pi\}.
$$
The slit plane $\Omega$ is open. A disk about $z\in\Omega$ of radius less than its distance to the cut lies in $\Omega$. For $z\ne0$ the principal value is $\operatorname{Log}z=\log|z|+i\operatorname{Arg}z$, with $-\pi<\operatorname{Arg}z\le\pi$. Its restriction to $\Omega$ has values in $S$. We write $z^a=\exp((\operatorname{Log}z)a)$ for the Mathlib power at $z\ne0$. The total definitions have $\operatorname{Log}0=0$, $0^0=1$ and $0^a=0$ for $a\ne0$. The last two values come from the zero-base branch of `Complex.cpow`. [Pinned declarations and attribution](../sources/SOURCES.md#ch04-principal-complex-power-sources)

A strict derivative $L$ at $q$ means $F(u)-F(v)=L(u-v)+o(\|u-v\|)$ as both $u$ and $v$ tend to $q$, with $u\ne v$. For a complex scalar derivative $d$, $L(h)=dh$. In two variables we take the maximum norm and use a linear map on the pair of increments. Setting $v=q$ recovers the ordinary derivative. [The strict derivative of a series on a ball](14-masullos-trace-formula-route.md#differentiating-the-banach-exponential)

## Lemma and supply theorem

**Lemma (the inverse on the open strip). [Lean, read]** The exponential maps $S$ bijectively to $\Omega$ with inverse $\operatorname{Log}|_\Omega$. At $z_0\in\Omega$ this very logarithm has strict derivative $1/z_0$.

**Proof.** For $w=u+iv\in S$, the polar formula $e^w=e^u(\cos v+i\sin v)$ gives back $u=\log|e^w|$ and $v=\operatorname{Arg}(e^w)$. The same formula applied to $\operatorname{Log}z$ gives $e^{\operatorname{Log}z}=z$ for $z\ne0$. These are the inverse identities in the pin's `Complex.expOpenPartialHomeomorph`.

To identify the local function, use the existing normalized disk logarithm with $g(z)=z$ on a disk about $z_0$ in $\Omega$. It gives a holomorphic $H$ with $H(z_0)=0$ and $e^{H(z)}=z/z_0$. On a smaller disk, continuity and $\operatorname{Log}z_0\in S$ put $\operatorname{Log}z_0+H(z)$ in $S$. Exponentiating gives $z$, so strip injectivity identifies this function with $\operatorname{Log}z$. In particular the inverse tends to $\operatorname{Log}z_0$ as $z\to z_0$. Mathlib obtains the same continuity from the principal argument on $\Omega$. [The local branches of the principal argument](04-principal-argument-slit-plane.md#lemma-and-proof) [The normalized disk logarithm](03-landau-window-criterion.md#a-normalized-holomorphic-logarithm-on-a-zero-free-disk)

The existing exponential series and strict derivative of a series on a ball give $D\exp_w(h)=e^w h$: on the scalar line the first coefficient at $w$ is $e^w$ by $\exp(w+h)=\exp(w)\exp(h)$. Let $p=\operatorname{Log}u$ and $q=\operatorname{Log}v$ for distinct $u,v$ near $z_0$. Then $p,q\to\operatorname{Log}z_0$, and strict differentiability of $\exp$ gives
$$
\frac{u-v}{p-q}
=\frac{e^p-e^q}{p-q}\longrightarrow e^{\operatorname{Log}z_0}=z_0.
$$
Since $z_0\ne0$, reciprocation proves the strict derivative of the same inverse. This is the scalar two-point argument behind the pin's inverse-derivative call. [The exponential series and its strict derivative](14-masullos-trace-formula-route.md#differentiating-the-banach-exponential) · [Pinned inverse call](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/LogDeriv.lean#L32-L35)

**Supply theorem (fixed exponent). [Lean, read]** For every $a\in\mathbb C$ and $z_0\in\Omega$, the total principal power $z\mapsto z^a$ has strict complex derivative $a\,z_0^{a-1}$ at $z_0$.

**Proof.** The pinned proof first differentiates the function $(z,b)\mapsto z^b$. Near $(z_0,a)$ it agrees with $\exp((\operatorname{Log}z)b)$ because every nearby base is nonzero. For increments $(h,k)$ at $(z_0,a)$, the strict product rule and the lemma give the linear part of $(\operatorname{Log}z)b$ as $(a/z_0)h+(\operatorname{Log}z_0)k$. In two-point form the exact product difference is $b_1(\operatorname{Log}z_1-\operatorname{Log}z_2)+(\operatorname{Log}z_2)(b_1-b_2)$. Replacing $b_1$ by $a$ and $\operatorname{Log}z_2$ by $\operatorname{Log}z_0$ gives errors of smaller order than the pair increment, since the strict log derivative bounds the log difference by a constant times $|z_1-z_2|$ near $z_0$. Composing with the strict exponential derivative gives
$$
(h,k)\longmapsto z_0^a\,\frac{a}{z_0}h
              +z_0^a\,(\operatorname{Log}z_0)k.
$$
Indeed the inner difference is bounded by a constant times the pair increment, so the exponential's two-point remainder is still little-$o$ of that increment. The identity $z_0^a/z_0=z_0^{a-1}$ uses only the same logarithm at the same base:
$$
\frac{\exp((\operatorname{Log}z_0)a)}{\exp(\operatorname{Log}z_0)}
=\exp((\operatorname{Log}z_0)(a-1)).
$$
Now insert $(h,k)=(h,0)$ by composing with $z\mapsto(z,a)$. This is `Complex.hasStrictDerivAt_cpow_const`. The zero-base value never enters the neighbourhood argument, and the exponent $a=0$ is allowed. [Joint producer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L33-L44) · [Fixed-exponent wrapper](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L175-L193)

## Consumer corollary

**Positive real restriction and integral.** For any $a\in\mathbb C$ and $t>0$, $t\mapsto(t:\mathbb C)^a$ has real derivative $a(t:\mathbb C)^{a-1}$, valued in $\mathbb C$. For $0<x\le y$ and $r\ne-1$,
$$
\int_x^y (t:\mathbb C)^r\,dt
=\frac{(y:\mathbb C)^{r+1}-(x:\mathbb C)^{r+1}}{r+1}.
$$
In particular, for $s\ne0$,
$$
(x:\mathbb C)^{-s}-(y:\mathbb C)^{-s}
=s\int_x^y(t:\mathbb C)^{-s-1}\,dt .
$$

**Proof.** The inclusion $t\mapsto t+0i$ sends every positive real to $\Omega$ and has real derivative $1$. Composing the ordinary derivative supplied by the theorem with this inclusion preserves its scalar coefficient. The derivative on a closed positive interval is obtained by restriction, including its endpoints. Apply this calculation to $a=r+1$ and divide the primitive by $r+1$ to get derivative $(t:\mathbb C)^r$. The latter function is continuous on $[x,y]$ by the theorem and therefore interval integrable. The existing interval FTC gives the displayed endpoint difference, including the degenerate interval $x=y$. Set $r=-s-1$ and multiply by $s$ to obtain the second formula with its stated sign. At the omitted exponent $r=-1$ the same positive interval has the separate primitive $\log t$. [Interval FTC](03-landau-window-criterion.md#differentiating-an-oriented-interval-integral-at-its-right-endpoint) · [Mathlib's integral declaration and actual derivative call](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean#L116-L129)

**Return to the original functions. [Lean, read]**

| Original call | Same function, hypothesis and output |
|---|---|
| `sharp_cpow_sub_one`, `PNTSharpA.lean:9–24` | Use $a=\rho$ and a real base $x\in[1,t]$, hence $x>0$. The derivative within that interval is $\rho x^{\rho-1}$. The inherited positive-base modulus identity and $\operatorname{Re}\rho\le1$ bound its modulus by $|\rho|$. This supplies the first segment estimate of §4.10.6. |
| `differenced_kernel_bound`, `PNTSharpA.lean:26–60` | Use $a=\rho-1$ at $x\in[1,1+\delta]$. With $\rho\ne1$, the derivative of $(x^{\rho-1}-1)/(\rho-1)$ is $x^{\rho-2}$. The real reciprocal term contributes $-x^{-2}$. At the same nonzero base the sum is $(x^\rho-1)/x^2$. The existing segment bound then spends this derivative in `sharp_kernel`, `sharp_zero_term` and `differenced_explicit_formula`. |
| `LFunctionPartialSum.cpow_sub_eq_integral`, `LFunctionEqGOfOneLt.lean:11–32` | On $[x,x+1]$ with $x>0$, use $a=-s$ to give derivative $-s\,t^{-s-1}$. The second direct call, with $a=-s-1$, gives continuity of the integrand via differentiability. The FTC returns the unit-interval difference above. The original norm bounds use it with $\operatorname{Re}s>0$ in the same Abel summands. |
| `LFunctionPartialSum.norm_tail_le`, `LPartialSum.lean:21–98` | The local `K1` estimate on $[x,x+1]$ with $x\ge1$ uses the real-base power rule for $-s$, continuity of the power with exponent $-s-1$ and the interval FTC. Its endpoint majorant is multiplied by the partial character sum at $x=i+(N+1)$. [Tail call and source lines](../sources/SOURCES.md#ch04-inverse-trigonometric-sources) |
| `ComplexPowerDifferenceIntegral.cpow_sub_eq_integral'`, `NormCpowSubLePoint.lean:11–43` | The file calls `integral_cpow` at $r=-s-1$, using $s\ne0$ and $0\notin[x,y]$. In the pinned positive-real branch of the zero-avoiding integral, `hasDerivAt_ofReal_cpow_const'` differentiates $t^{-s}/(-s)$ via the same fixed-exponent theorem. For $y=A+1$ and $0<A\le x\le A+1$, the inherited modulus identity bounds the integrand by $A^{-\operatorname{Re}s-1}$ when $\operatorname{Re}s>0$. The interval has length at most $1$, giving `norm_cpow_sub_le_point` with bound $|s|A^{-\operatorname{Re}s-1}$. |
| `eint` and `d_eq`, `NormCpowSubLePoint.lean:45–79` | The pointwise bound feeds the integral of $t^{-s}-(A+1)^{-s}$ over $[A,A+1]$. For the evaluation in `d_eq`, the exponent of the integrand in `integral_cpow` is $-s$ and the primitive is $t^{1-s}/(1-s)$. At $s=1$ the archive uses the separate algebraic branch with both sides zero. With $A=n+1$, `norm_dz_le` uses this exact $eint$ and the factor $s-1$. |

The growth calculation in §4.10.9 and the de-smoothing estimates in §4.10.6 use these outputs with their original hypotheses. [Positive-base modulus identity](02-functional-equations-and-primitive-characters.md#2323-eulers-integral-for-gamma-convergence-at-both-ends-and-what-gamma_eq_integral-actually-proves) · [Declaration register](../sources/SOURCES.md#ch04-principal-complex-power-sources)

## Remarks

**Which input varies?** For a fixed nonzero base $b$, the entire function $a\mapsto b^a$ has strict derivative $b^a\operatorname{Log}b$, by composing the exponential with the complex linear map $a\mapsto(\operatorname{Log}b)a$. This works even for a fixed negative real $b$ because its principal value $\operatorname{Log}b$ is a constant. For $b=0$ Mathlib's function of the exponent is locally zero at every $a\ne0$ and discontinuous at $a=0$. This is the separate theorem `Complex.hasStrictDerivAt_const_cpow` with hypothesis $b\ne0$ or $a\ne0$. In `Dz_differentiableOn` the endpoint bases $n+1$ and $n+2$ are fixed and nonzero, so the calls use this direction for exponents $1-s$ and $-s$. The fixed-exponent theorem has no zero-base branch. For example, $z^{-1}$ takes value $0$ at $z=0$ in the total convention, while at $z=1/n$ its values are $n$. [Fixed-base source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L52-L60)

**The inverse identity and multiplication.** For nonzero bases, $\exp(\operatorname{Log}z)=z$ is a pointwise identity. When multiplying bases, the sum of arguments can leave the principal range. For example $z=w=e^{3\pi i/4}$ and $zw=-i$ all lie in $\Omega$, but $\operatorname{Log}z+\operatorname{Log}w=3\pi i/2$ and $\operatorname{Log}(zw)=-\pi i/2$. Thus $(zw)^{1/2}=e^{-\pi i/4}$ while $z^{1/2}w^{1/2}=e^{3\pi i/4}=-e^{-\pi i/4}$. The derivative proof shifts the exponent at one fixed base. The real derivative along a negative real interval in Mathlib follows a separate sign-reduction proof in `Pow/Deriv.lean:260–285`. It gives a one-dimensional real statement and makes no claim of a complex derivative across the cut. [Principal-log identity with the argument condition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L94-L100)

**Classical references and reading scope.** Jeremy Orloff's MIT notes *Complex Algebra and the Complex Plane*, §§1.12.3, 1.14 and 1.14.2, pp. 20–21 and 23–24, give the principal argument, logarithm and power. R. Roy and F. W. J. Olver's DLMF Chapter 4 gives the principal power and the ordinary log, exponential and power derivative formulas. The pin's strict statements and consumer bodies are recorded by local source reading. Kernel replay of the pinned archive, declaration-level reachability from `Main`, and independent review of this section remain open. [Orloff's lecture notes](https://ocw.mit.edu/courses/18-04-complex-variables-with-applications-spring-2018/resources/mit18_04s18_topic1/) · [DLMF §4.2](https://dlmf.nist.gov/4.2.E28) · [DLMF §4.7](https://dlmf.nist.gov/4.7.E10) · [Pinned source register](../sources/SOURCES.md#ch04-principal-complex-power-sources)
