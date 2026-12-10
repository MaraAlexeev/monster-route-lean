# Private initial review of the thermal equality argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

I found no fatal gap in [the proposal](HairBeyondCurrents.md). In particular, the inverse estimates survive moving the frequency, and the division by $`\sqrt t`$ in §4 appears justified. This is a first mathematical review. I used [Zhu's modularity and recursion](https://doi.org/10.1090/S0894-0347-96-00182-8) as inputs and checked the subsequent argument. I would make the following details explicit before relying on it.

## Where the limits matter

From §3 onward take **every** inner limsup along one fixed sequence attaining equality. An unrestricted limsup there would lose the two-sided inverse of $`Q_k`$. Keep each label fixed, including the auxiliary labels. For a shift $`d=b\lfloor\delta/t\rfloor`$, the weight change is exactly $`q^d`$, tending first to $`\exp(-2\pi b\delta)`$ and then to one. Only finite products occur. Neither uniformity in the labels nor comparison of individual grade dimensions is necessary.

Write $`\rho(T)=M_T(0)`$ and $`s(E)=\chi_E/\chi_V`$, with the ambient denominator also for restrictions. Extend all negative grades by zero. For $`Z:E\to F`$ of shift $`d`$ and $`L`$ of shift $`-d`$ put $`r=\rho(I_E-LZ)`$. The following are pointwise estimates.

```math
\rho(Z)\ge s(E)-r,\qquad
\rho(I_F-ZL)\le s(F)-q^d\rho(Z)+q^d r.
```

The first inequality follows by restricting to the kernel of $`Z`$. In the second, charge the entire cokernel and then bound the rank on the image using $`(I-ZL)Z=Z(I-LZ)`$. In particular the apparent cost of the moving frequency in a right inverse can be of order $`\delta`$ even as $`t\to0`$. It disappears in the outer limit. Multiplying such an error by $`t^{-1/2}`$ leaves its rank unchanged.

The product inequality in §3 has the correct factor $`q^{-d_B}`$. With one negligible and one bounded factor, hold the bounded factor's cutoff finite while sending the other to zero, then let the finite cutoff grow. This order also proves that multiplying a bounded family by a scalar tending to zero at each fixed $`\delta`$ gives a negligible family. A bounded family in the draft's sense can still have an exceptional tail at fixed $`\delta`$. In §6 one can directly use the fixed-$`\delta`$ second moments of the original odd blocks when replacing $`f`$ by its limit.

For $`H\simeq cI`$ the low singular subspace of $`H`$ below $`|c|/2`$ has dimension at most the count above $`|c|/3`$ for $`H-cI`$, by intersecting the two good subspaces. This gives **actual rank** control of both errors of the truncated inverse. There is no need to replace a small operator by one of small rank in general. Taking the cutoff limit before $`\delta`$ also detects any nonzero scalar on the whole space, however fast it decays with $`\delta`$.

## The division and the cyclic cancellation

The dangerous division can be displayed without dividing a limiting equality. Let $`L`$ be the approximate inverse of $`Z`$ obtained from $`P_k Z\simeq cI`$ and the preceding rank inequalities. Write the exact second identity of §4 with an actual rank error $`E`$,

```math
R_kZ=H+e C+E,\qquad H=R_jQ_{-j}-R_{-j}Q_j .
```

Then

```math
R_k/e=(H/e+C)L+(E/e)L+(R_k/e)(I-ZL).
```

The first summand is bounded because $`H`$ is the off-diagonal compression of the **full** opposite commutator, with the scalar identically absent. The other two have negligible actual rank irrespective of the size of $`R_k/e`$. The same argument with $`Q_k`$ propagates to each field. Merely knowing $`H\simeq0`$ would fail here.

In §5 the inverse of the odd part exists modulo $`\simeq`$ since the full creation operator has a bounded inverse modulo rank and its diagonal correction is now negligible. Conjugating by the grading sign shows this inverse is odd modulo $`\simeq`$, so its upper-right block is indeed the inverse of $`Q_k`$ there. The cyclic equation then cancels each bounded $`D_i`$ against the commutation of the two remaining factors across that inverse. Multiplying by $`O_k`$ on the left is legitimate even though it switches summands. The resulting equation is even. Hence its restriction to $`U`$ can be commuted with the even probe. The listed exclusions isolate exactly $`[O_l,O_{-l}]`$ even when $`i=j`$. One obtains $`F_{ij}`$ on $`W`$ using the right inverse of $`Q_m`$, then on $`U`$ by commuting and using the full inverse. I found no need to commute a $`D_i`$ through another field.

## Other checks and wording

* In §1 the square-weight bound, the single Eisenstein anomaly and adjoint expansion give the claimed variance once the scalar modular law and recursion are granted. The opposite moving commutator only uses finitely many fixed states. For a creation operator of shift $`d>0`$ its adjoint-first positive trace multiplied by $`1-q^d`$ equals the commutator trace. This coefficient identity justifies convergence before evaluating at the moving frequency.
* In §2 choose a PCT-fixed unit vector in the lowest nonempty grade of $`W`$ first, then multiply it by $`\mathrm i`$ for odd weight. An arbitrary complex vector need not admit the stated phase adjustment. This is an available choice by PCT stability.
* In §6 even $`i=1`$ and all positive $`j`$ suffice for infinitely many slopes. Each line has its own interval in $`\delta`$, which suffices for polynomial vanishing. I checked the factorials in vacuum extraction and the lower bound $`2h-s-2-r\ge h-1`$ for the adjoint indices. The identity term makes the resulting operator strictly positive.

The most useful revision would be to include the two pointwise rank inequalities and the displayed decomposition of $`R_k/e`$. These isolate the two places where a weaker notion of approximation could invalidate the conclusion. This review gives no independent result for a bare grade limsup or for theories without the stated ambient assumptions.
