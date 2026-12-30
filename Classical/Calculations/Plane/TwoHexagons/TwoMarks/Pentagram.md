# Five drawings tell the two rules apart

This is a small experiment for the marked directions. It assumes the action is consistent. It does not certify all the signs of arbitrary moves. With that qualification, five drawings suffice to choose between the [two possible sign rules](ThreeMoves.md), and four cannot do it using even their full triangle data. The initial drawing counts as one.

Draw five straight lines with no parallels or triple crossings, extending them as needed. A five-point star works. Each line has four crossings. Label the crossings by ten rays so that each pair of lines shares exactly one ray. Here is a labeling with explicit paths to the five drawings.

| Line | Its four rays | From the initial drawing |
|---|---|---|
| 0 | a₁, a₂, a₃, c₀ | Stay |
| 1 | b₃, b₂, a₁, c₁ | AD |
| 2 | b₃, b₁, a₂, c₂ | BD |
| 3 | b₂, b₁, a₃, c₃ | CD |
| 4 | c₁, c₂, c₃, c₀ | EA |

For each line use a single transported sign list in that drawing. Multiply its four indicated signs, then multiply the five answers. **A plus means rule zero. A minus means rule one.** Choosing a different switch image on any line leaves that line's answer unchanged. Changing the reference order on a ray changes the answer twice, so also leaves the final result unchanged.

The move names in this note are local. These are their distinguished blocks in the [replay numbering](prior/appd.py), applied from left to right.

| A | B | C | D | E |
|---|---|---|---|---|
| 12,15,18,20 | 10,20,22,24 | 10,15,18,20 | 2,4,6,7 | 10,12,15,18 |

## The coordinates and the calculation

For i=1,2,3 put aᵢ=4(eᵢ+eᵢ₊₁). The bᵢ have entry 2 on their listed positions and zero elsewhere.

| b₁ | b₂ | b₃ |
|---|---|---|
| 1,6,7,8,9,13,17,21 | 3,4,6,8,9,11,13,16 | 1,2,3,6,11,13,19,21 |

Define

    c₀ = a₁ − a₂ + a₃
    c₁ = a₁ + b₂ − b₃
    c₂ = a₂ + b₁ − b₃
    c₃ = a₃ + b₁ − b₂.

For each line subtract its second ray from its first in these orientations. This gives another minimal ray, also the difference of the last two up to sign. Thus there are two root triangles in this drawing whose four outer rays give the marked line. The middle ray occurs twice, so it disappears from the product. This proves switch independence.

The [finite check](Pentagram.py) reverses all five paths, checks the four rays and their middle ray in the initial octad, and applies the paths forward again. It uses only integer arithmetic and the standard Python library. The [output](pentagram-checks.txt) also gives starting rays explicitly.

To check the answer, write signs as bits and use the bilinear form β in [ThreeMoves](ThreeMoves.md). Every contribution from an ordering of a ray appears twice. It remains to compute the P-values from rule one. A triangle containing an edge contributes zero. On lines 0 to 4 the remaining terms are

    0,  β(b₃,b₂),  β(b₃,b₁),  β(b₂,b₁),  β(c₁,c₂).

In the last term expand c₁=a₁+b₂+b₃ and c₂=a₂+b₁+b₃ modulo twice the lattice. All terms with a right-hand edge vanish. The bᵢ pair symmetrically under β since their ordinary dot products are 16, and β(b₃,b₃)=0. After cancellation the answer is

    β(a₁,b₁) + β(a₁,b₃) = (8 + 16)/8 = 1 modulo two.

So the pentagram distinguishes the two rules.

## Why four drawings cannot suffice

Count only readings of transported triangle products, or equivalently full orbits of lists on a chart. Do not assume a preferred representative of an orbit, a prescribed sheet order, or advance information about the lift signs. This is a lower bound on distinguishing the two rules from this data, even when consistency is promised.

On any chosen charts the possible readings for rule zero form the binary subspace of sums of three ray bits. Rule one gives its translate by the P-values. If the two sets are disjoint some binary linear functional distinguishes them. This selects triangles such that every ray occurs evenly in total and the selected P-values sum to one. We show this is impossible on at most four charts.

Work modulo twice the lattice. Every chart spans a totally singular space for q. Indeed in a coordinate octad all rays are singular and every normalized pairing is even, and the moves preserve the form. On such a space β is alternating and symmetric. Choose a quadratic primitive Q there, so the value on a triangle is the sum of Q on its three rays.

On each chart retain only the rays occurring oddly in its selected triangles. Their vector sum is zero. Pair up occurrences of each ray between charts, possible since their total multiplicity is even. On the edge ij between charts i and j record the sum vᵢⱼ of all rays paired there, or zero if none. At each vertex the adjacent labels sum to zero. All incident labels are in the same totally singular space.

Add empty charts if necessary to have four. The three labels on the triangle of vertices 1,2,3 are pairwise orthogonal, since every pair shares a vertex. Hence they span a totally singular space. The three remaining labels lie in that space by the vertex sums. Fix a single quadratic primitive Q* on their common span.

For chart i the sum of the P-values selected there is the sum of its chart primitive Qᵢ on the retained rays. Group those rays by their destination j. On each edge ij this replaces their separate Qᵢ-values by Qᵢ(vᵢⱼ) plus the sum of β on unordered pairs within that group. The latter correction is identical at the two ends and cancels. At vertex i replace Qᵢ on the incident labels by Q*. The difference is linear on their span, and the labels sum to zero. Finally every edge value Q*(vᵢⱼ) occurs twice. The total is zero, as required.

The five-line construction attains this bound. Counting individual triangle readings is a different question. The [three-by-three square](MagicSquare.md) needs only six individual readings across six drawings.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
