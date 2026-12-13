# A test at the separating boundary of genus 20

[Literature survey](../ResearchConnections.md) · [Proposed comparison through genus 19](Genus19Proof.md) · [Arithmetic check](literature_checks.py)

**Geometric application for review · 12 December 2026.** The inequalities below are a specialization of Farkas and Popa. The application to partition functions assumes agreement through genus 19. It gives necessary conditions for a first difference, leaving the existence of such a difference open.

## Why use the separating boundary?

Two surfaces joined by a thin tube can be separated again by cutting that tube. In a partition function, the coefficient of the $k$th power of the sewing parameter pairs all the weight-$k$ states that can pass through it. A sufficiently high order of vanishing of a *difference* says that several of these pairings already agree, even if the entire genus-20 functions have not been compared.

[Carpi and Codogni, §9](https://arxiv.org/pdf/2605.26972#page=48) propose using a lower bound above six for the slopes of effective divisors in every genus. The [December 2026 preprint of Bakker and Grushevsky, Theorem 1.1](https://arxiv.org/pdf/2612.02343#page=1) proves that these slopes tend to zero. If correct, it rules out this all-genus hypothesis. It does not produce a weight-12 difference of partition functions or contradict the finite-genus drafts. The [genus-18 note](Genus18.md) already flags the asymptotic issue.

## What the divisor inequalities give

Suppose two holomorphic theories of central charge 24 with zero weight one agree in the common normalization through genus 19. Write $F$ for the difference of their genus-20 sections of $12\lambda$ on the stack of stable curves. If $F=0$ all the comparisons below are immediate.

Otherwise let $b_i$ be its actual vanishing order at the boundary divisor $\Delta_i$. Here $\Delta_0$ is the nonseparating divisor. For $i>0$ the generic curve has components of genera $i$ and $20-i$. The constant term at $\Delta_0$ agrees by the lower-genus assumption, and the weight-one term vanishes, so $b_0\ge2$ by [Carpi and Codogni, Theorem 8.1 and Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=46).

Remove **all** boundary components from the divisor of $F$. Its residual divisor is the closure of an effective divisor on the smooth locus with class $12\lambda-\sum_i b_i\delta_i$. Use boundary classes in the usual stack convention, with orders measured in the local smoothing parameter. The residual divisor cannot vanish identically as a divisor class because $\lambda$ and the boundary classes are independent in this genus. Apply [Farkas and Popa, Theorem 1.1](https://people.math.harvard.edu/~mpopa/papers/panta.pdf#page=2) to the residual divisor, with $a=12$.

| Split | Bound from the theorem | Vanishing order at least |
|---|---|---:|
| $1+19$ | $12 b_0-12$ | 12 |
| $i+(20-i)$ for $2\le i\le9$ | $(6i+18)b_0-12(i+1)$ | 24 |
| $10+10$ | Smaller of the two bounds below | 21 |

At the middle divisor the usual bound is $78 b_0-11a\ge24$. There is an exceptional case involving curves of genus ten on K3 surfaces. Even there the alternative bound gives

$$
b_{10}\ \ge\
\frac{78\cdot1155\cdot 2-11\cdot1170\cdot12}{1262}
=\frac{12870}{631}>20 .
$$

The order is integral in a smoothing coordinate. Omitting the exceptional case would incorrectly claim that the theorem always gives 24 at the middle split.

## What can now be compared?

Using the common trivialization in [Carpi and Codogni, Definition 3.2](https://arxiv.org/pdf/2605.26972#page=17) and [Theorem 8.1](https://arxiv.org/pdf/2605.26972#page=46), the difference is divisible by the appropriate power of the separating sewing parameter. Thus, conditionally on the lower-genus comparison, we get equality through the following weights.

* At $1+19$, through weight 11.
* At $2+18$ through $9+11$, through weight 23.
* At $10+10$, through weight 20.

The coefficients are **contracted pairings** of one-point amplitudes, as functions of the remaining sewing data. This gives no identification of the individual states of the two theories. It also leaves coefficients beyond the stated range and contributions away from the boundary undetermined.

## Research question

Can the first possible difference at the middle split, at weight 21, actually be produced by sewing? Compare the candidate leading term on two pointed genus-ten curves with its restriction when one component separates again into genera four and six. Depending on which component carries the original mark, the new node gives a split of $4+16$ or $6+14$ in the full curve. Both orders are at least 24. On a deformation chart with independent node parameters these factors survive taking the first coefficient at the middle node.

A useful negative test is to find a section with these boundary orders whose coefficient violates the factorization into weight-21 one-point functions. That would distinguish what the divisor theory permits from what a vertex algebra can realize. Vanishing of this coefficient alone would not settle genus 20.

For review, check the divisor and smoothing conventions, especially the elliptic tail and the unordered equal-genus split. The [script](literature_checks.py) checks the integer bounds only.
