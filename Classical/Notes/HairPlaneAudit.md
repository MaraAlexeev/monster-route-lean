# Private review of the four-position argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Pass, with a local strengthening.** In [HairForcedMeetings](HairForcedMeetings.md), rank 21 at every consecutive pair is equivalent to closure of every transported four-position diagram on a Fano plane, under the stated Euclidean and intersection rules and the nonnegativity tests two meetings apart. Closure implies the rank bound even without those tests. Finiteness is unnecessary for the equivalence. The rank is measured after centering each four-space at $`h/4`$.

## Checks on the proof

* At $`p`$ the centered space is the orthogonal sum of the nine-dimensional space of $`A`$ and the two six-dimensional off-diagonals of $`B,C`$. For $`q`$ through $`A`$, the $`q`$ diagonal projects uniformly onto $`B,C`$. Rank equality therefore accounts for the **entire** squared off-diagonal norm $`1/2`$ of either midpoint in $`D`$. Each output contributes at most $`4/16`$. Equality forces involutions on both sides. Without rank equality an unobserved orthogonal component can absorb the deficit.
* Differentiating on the two kernels gives respectively $`V+W`$ on the negative space and $`V-W`$ on the positive space, both zero after compression. This gives (1) with the displayed sign. Permutations supply trace orthogonality. In quaternion coordinates the cross-product term has positive sign because composition multiplies the two right parameters in the same order before conjugation. If one cross tensor vanishes, all three pairs anticommute by (1). A common factor up to sign would force three orthogonal opposite factors to avoid its support, impossible. In the nonzero case the two perpendicularity equations force orthogonal bases. Disjoint supports then give precisely the two unsigned derangements.
* The face products yield four distinct sign lines. Distinctness also follows from equality to four distinct joint eigenprojectors. Faithfulness puts all four in the unique $`BD`$ meeting, with sum $`h`$. The other family $`C`$ must use the other parity on $`D`$. Applying this to both turns through $`A`$ gives four distinct new families, since a family cannot meet $`A`$ twice. Each meets both $`B`$ and $`C`$ in their two available slots apiece. This fills all seven meetings. Conversely the seven perpendicular centered diagonals span every chart in a closed plane.

## A shorter test for the matchings

Start at one meeting $`p`$ with **arbitrary** consistent bijections of its 24 positions between $`A,B,C`$. Under the same local rules, just **three specified rank comparisons** there suffice for all three bijections to preserve octads. This conclusion alone needs no plane closure.

**One crossing transports an entire sextet.** Take a sextet turn $`q`$ through $`A`$ and another family $`D`$ at $`q`$. Suppose $`D`$ meets $`B`$ at $`r`$. It differs from $`p`$ since $`D`$ already meets $`A`$ at $`q`$. For *each* of the six blocks the rank-four projector $`h`$ belongs to $`B`$ via $`p`$ and $`D`$ via $`q`$. Indeed it is the same sum in either basis in $`A`$. The two chart spans intersect exactly in the diagonal of $`r`$ by pinching. In $`B`$, therefore, $`h`$ is a diagonal rank-four projector in that basis. Four lines of $`r`$ are supported on the matched block in $`p`$ coordinates. They are signed tetrads since $`r`$ differs from $`p`$. Taking half the difference of representatives on any two blocks gives a lattice vector, so their union is an octad. This argument uses only the crossing and the local rules.

**Force the crossings on one block.** For a chosen tetrad of this sextet require rank 21 at $`p,q`$, with the nonnegativity tests between $`D`$ and each of $`B,C`$ on its four-space. The midpoint argument forces $`D`$ to meet both $`B`$ and $`C`$. Hence all six blocks transport to both charts. The other five blocks require no rank test.

**Three choices suffice.** Use the binary Golay coordinates $`0,\ldots,22`$ for the powers of $`x`$ and coordinate 23 for parity. Generate by the twelve shifts $`x^j(1+x+x^5+x^6+x^7+x^9+x^{11})`$, $`0\le j<12`$, extended by parity. Use the sextets of

```math
\{0,1,2,3\},\quad \{0,1,4,5\},\quad \{0,2,3,4\}.
```

I enumerated the 4096 sums and obtained 759 weight-eight words. Filtering those containing each indicated tetrad gives five words per tetrad. Binary elimination on the cumulative lists gives ranks **5, 9, 12**. Thus the transported octads span the frame code. Both target codes have dimension twelve, so the matchings carry the entire code onto each, preserving every octad. Consistency of the triple gives the remaining matching by composition. This is a sufficient test. I have no minimality claim.

This identifies permutations of lines in frame coordinates. It supplies no consistent global choice of signs, transport, or projection to the known geometry. Exhaustion supplies the required turns. Complete cross distances give pinching, and the rule excluding extra intersections converts coincident projectors into genuine meetings. The finite cubic graph argument alone gives cycles with no plane conclusion. I see no deduction here of local rank saturation from finiteness and an ambient dimension cap.

The proposed reduction in the number of tests is a further argument in this report. It needs its own independent check.
