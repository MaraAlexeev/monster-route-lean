# How much of the Griess algebra determines the rest?

**Research draft · 14 December 2026 · AI-generated, for human review**

[Read the typeset version](https://maraalexeev.github.io/monster-route-lean/reconstruction.html) · [Research guide](https://maraalexeev.github.io/monster-route-lean/research.html) · [Source files](https://github.com/MaraAlexeev/monster-route-lean/tree/main/Classical/Reconstruction)

Can six directions determine multiplication in 196,884 dimensions? The proposed proof starts with the three diagonal and three off-diagonal entries of a real symmetric $`3\times3`$ matrix. Given their products and the trace identities below, it reconstructs the full Griess algebra up to isometric isomorphism.

**The open question is how to find the first six directions.** We can specify them using just [three vectors and a short list of tests](ThreeVectors.md). The proof does not establish that those tests can always be met.

## What the argument assumes

The ambient algebra is real, commutative and 196,884-dimensional. Its positive definite inner product satisfies $`(ab,c)=(a,bc)`$. A vector $`\omega`$ of squared length 12 acts by $`2I`$. We impose the [four mixed trace laws](Recovery.md#trace-rules-used) on $`\omega^\perp`$. These prescribe the traces of products of up to four multiplication matrices. They are substantive restrictions. The proof also uses a fifth-order identity when inputs repeat. [The preliminary lemmas](Foundations.md) derive it and isolate where it is used.

Write $`J_n`$ for the symmetric real matrices of order $`n`$ with product $`DE+ED`$ and inner product $`\operatorname{tr}(DE)/2`$. A copy must preserve both operations. Its identity matrix need not be $`\omega`$ unless $`n=24`$.

**Proposed conditional result.** If this algebra contains $`J_3`$, it is isometrically isomorphic to the real Griess algebra. Its full automorphism group is then the Monster by the [classical group theorem](https://arxiv.org/pdf/2508.01037#page=25). The argument recovers the table up to isomorphism. It does not prescribe the location of a given three-coordinate copy inside a preselected model.

## How the reconstruction works

**1. Recover the missing products.** First suppose the entire 98,580-dimensional even Leech subalgebra is identified. The trace of a square determines the sum of squares of all coefficients involving three vectors from its 98,304-dimensional complement. That sum is zero. Thus the product of two complementary vectors lies in the known part, and negating the complement is a symmetry. The coordinate action then determines the rest. A fixed identification of the even algebra has exactly two extensions, differing by this sign. See [Recovery §1](Recovery.md#1-keep-the-even-leech-subalgebra).

**2. Recover the geometry and the signs.** Retain just the 300-dimensional $`J_{24}`$. Its actions on the other directions separate into 98,280 lines and 4,096 copies of a 24-dimensional action. The angles identify the shortest Leech lines. To fix the remaining signs, take one line and the 4,600 ordered pairs completing triangles through it. Each contribution is at most 224. Their required sum is exactly $`4,600\times224`$. Thus every one must reach its bound. Reversing one triangle while holding the complementary action fixed causes a deficit of 896 at each of its vertices. See [the count](Coordinates.md) and [Recovery §2](Recovery.md#2-keep-only-the-coordinate-algebra-and-its-ordinary-line-actions).

**3. Recover the 24 coordinates.** Start with $`J_3`$. The action of these three coordinates on the rest of the algebra has exactly 21 ordinary copies of the three-dimensional action. Each copy gives the entries connecting one new coordinate to the original three. Products of those entries give the missing $`21\times21`$ symmetric block. The dimensions are $`6+63+231=300`$. See [the three-coordinate argument](SeedReview.md), [the moment calculation](Border.md) and [the construction](Completion.md). Starting with $`J_4`$ instead gives a shorter route using four distinct indices and elementary matrix identities.

## What to scrutinize

The most useful checks are the classification of the actions at three coordinates, the passage from a positive form on exterior pairs to the missing diagonal entries, and the signed triangle equation. Independent AI reviewers checked the [three-coordinate argument](ThreeReview.md), the [extension](BorderReview.md), the [shortest lines](ShellReview.md) and the [signs](SignReview.md). These reports include alternate calculations and the assumptions at each stage. A weighted model at the end of [the three-coordinate note](SeedReview.md) explains a limitation of continuing the moment method at two coordinates. It is not a counterexample to the full problem.

This draft awaits human review and has no formal verification. It makes no claim of novelty, of uniqueness for arbitrary vertex algebras, or that the trace identities alone produce the Monster. The earlier formal route addresses another question.

## Reproduce the arithmetic

From the Classical/Reconstruction directory run these commands with Python 3.

~~~sh
python3 -B checks.py
python3 -B ../AxisMoments/fifth_from_ranks.py
~~~

The first script checks the reconstruction constants, all 22 corner sizes from 3 through 24, 168 representation examples, the axis calculation, a deliberately wrong sign and the first variations in the two-coordinate comparison. The second reproduces the integer contraction for the fifth trace. It and its helper come from [the project at 12c797a](https://github.com/MaraAlexeev/monster-route-lean/tree/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/AxisMoments). Exact arithmetic checks the displayed calculations. The structural arguments still require mathematical review.

Build the offline reading copy with Python 3 and Pandoc 3 by running the included [builder](build_reader.py). [Licenses and reuse](https://github.com/MaraAlexeev/monster-route-lean/blob/main/LICENSING.md)
