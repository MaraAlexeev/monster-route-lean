# Five loops can miss a sign. What can catch it?

*December 29, 2026 · Research update for independent review*

**Five loops do not suffice.** Coordinated changes can pass all five specified loops on each of the 896 drawings and still give an inconsistent answer. An explicit eight-move path reverses two signs on return. The earlier proof with the auxiliary moves held fixed stands.

**Proposed replacement.** Follow triangles. With all sextet moves available, it suffices to compare a chosen path to each triangle with paths obtained by adding one step to a chosen path. Below, each side of each comparison takes at most 11 elementary row moves. There may be a great many comparisons. The [later reduction](../Tests.md) gives a small number of tests under additional hypotheses.

These statements concern the signs on the marked directions. The construction of the full Monster action remains open by this approach. The counterexamples have exact finite checks. A separate calculation recovers the number of triangle disagreements from an average of cubes. The 11-step bound is a paper argument using the stated row geometry, with some ingredients checked by computer.

## Setting

The [December 26 note](Findings.md) defines the moves, the marks, and the return criterion. The [row rules](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/SixthAxis.md) use the 24 coordinates of the extended binary Golay code. An octad is a weight-eight support. A sextet partitions the 24 coordinates into six blocks of four, any two of which form an octad. Each four-set determines one sextet. Each elementary move subtracts half the block sum from each coordinate in each block, then negates a designated block. Two choices of designated block on the same sextet give an octad negation by composition.

Start on the 120 rays of an octad O. A transported copy is a chart. A lift of a row move orders the two marks on each image ray. We assume a single signed permutation per move across all charts, and actual inverse moves. We do not assume that two words acting alike on rays also act alike on marks. The initial point gives a sign on each ray. The 256 ordinary switch lists multiply these signs. On each root triangle (three rays with representatives r, s, and r − s of squared length 32), any such switch preserves the product of the signs.

## The counterexample

In the five tests for a chart, g is its row move, and each auxiliary h negates two blocks. The square is g, h, g, h. The specified implementation writes h as two elementary moves in the sextet splitting its octad along O. On rays, g and h commute.

Choose the first chart in [escape.py](escape.py) and its vulnerable ray u. Conjugate the six moves of that chart's sextet by swapping the two marks over u. For each of the five auxiliaries, conjugate the six moves in its implementing sextet by the swap over h(u). All the individual involutions and all relations within each sextet survive.

On the affected square, u and h(u) are the ends of the same edge, so the two changes cancel. For this implementing sextet, h(u) appears in no other tested chart using it. This is the key finite incidence check. The replay checks all 4,480 squares on 120 rays apiece and expands the affected squares into elementary moves. A shared root triangle nevertheless changes its sign product.

There is a concrete way to expose the discrepancy using only the prescribed split implementations. Let A be the row move with distinguished block {1,2,3,9}, and negate the following octads.

| Move | Coordinates |
|---|---|
| h | 1, 2, 3, 4, 9, 10, 11, 12 |
| t | 2, 3, 6, 7, 9, 10, 13, 14 |
| s | 1, 4, 6, 7, 11, 12, 13, 14 |

Apply **A, h, t, s, A**, counting each negation as two elementary moves. On the coordinates, the three negations cancel because h is the symmetric difference of t and s. On the marked drawing, exactly two signs change. The returned point has inner product 31/16 with the original and is distinct from it. The permitted interval for a distinct point is [0, 1/4].

This example is excluded if all implementations of the same diagonal must agree on signs. Deriving such agreement would be a substantive extra condition. The script also exhibits a failing six-move return if a different implementation is allowed.

A separate witness in [local_checks.py](local_checks.py) changes a single fixed ray of a single row move. It passes **every** return through length four and fails at length five. No word of length at most four returning the starting ray set can encounter the altered step on that ray, since it is at least two steps from the starting set in both directions. This second example allows individual involutory lifts and does not impose within-sextet identities.

## A cubic count of exactly what went wrong

For two charts sharing m rays, fix a transported sign list on the second. On the first vary the transported list by all 256 switches. For each comparison let S equal the number of matching signs minus the number of mismatches on the m shared rays. If T is the number of shared root triangles and D the number with different sign products, then

**average of S³ = 6T − 12D.**

In the expansion of the cube, terms with repeated indices average to zero. A product of three distinct switch columns averages to zero unless the product is identically one. Every root triangle has that property. There are no other triples, as seen by taking the entire starting chart with both initial sign lists identical. The sums S are 120 once, 8 on 120 switches, and −8 on 135. Their mean cube is 6,720, exactly six times the 1,120 root triangles. Each further identically positive triple would contribute another six. Restricting to the overlap and restoring the signs gives the formula.

Thus one inconsistent triangle changes the average by exactly 12 even when every angle remains in range. [test_moments.py](test_moments.py) checks every relative sign pattern for the distinct three-ray and twelve-ray overlap types. The two cases have one and sixteen triangles, respectively.

## Why paths of length at most 11 suffice for a stronger test

Count one step for each sextet row move. Ordinary switches can be omitted because they leave triangle products unchanged. This argument uses **all** sextets. It does not bound the length in a fixed small presentation.

**1. Make all three rows even in at most three moves.** If there are odd rows there are two, since representatives add up to zero after orienting the rays. Choose a four-set disjoint from the even row's support. On it, the two odd rows agree up to sign. If their block sums are 0 modulo 4, negate an octad meeting this block in three positions. Such an octad exists by the design parameters (21 contain any given triple, and only five contain the fourth point too). This costs two moves and makes both sums 2 modulo 4. Reflect in the sextet of this block. The two rows now have even entries there, so they are even everywhere by the row rules.

**2. Make all three rows edges in at most three more moves.** An even ray is either an edge (two entries of magnitude four) or a row of eight entries of magnitude two on an octad. The octad supports add to zero modulo two. If there are two octad rows their supports coincide. They differ, after orientation, at the two positions of the edge. Split the octad into two blocks with both positions in the same block. The four signs in that block have the same parity on both rows. If needed, negate an octad meeting the block in three points. There are now odd numbers of negative signs on both halves of both rows, since all octads meet evenly. A sextet reflection turns each half into a single entry of magnitude four. The edge remains an edge.

If there are three octads, they have the form AB, AC, BC for disjoint tetrads A, B, C in a common sextet. On any shared tetrad the rows cancel up to orientation, so their sign parities agree. Each row has even total parity, hence all three block parities agree. If necessary, negate an octad meeting A oddly. It meets B and C oddly too. One reflection finishes as before.

**3. Move the coordinate triangle into O in at most four more moves.** Its edges use a triple P. When P has zero, one, or two points in O, respectively 2, 7, or 15 octads through P meet O in four points. To check the count, put k = |P ∩ O| and let a range over the sizes of intersections with O of the 21 octads through P. Then a is 0, 2, or 4, the sum of a − k is 5(8 − k), and the sum of binomial(a − k, 2) is binomial(8 − k, 2). These equations give the stated counts. Apply the [four-move octad transfer](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md#a-move-fixing-four-vertices) to any such octad. A triple already in O needs no move.

[routes.py](routes.py) verifies all 280 four-move transfers into O, checks all 2,024 coordinate triples, and tests the reduction on 4,000 deterministic samples covering all five triangle shapes. The samples are not exhaustive.

**4. Compare one-step extensions.** Reverse those routes. For each triangle choose one arrival of length at most 10 from some triangle of O, choosing the empty route on O. Give it the product transported on this route. For every generator at every triangle, check that transporting its chosen product by this generator gives the chosen product at the target. This compares two arrivals of lengths at most 11 and 10. Induction now handles paths of arbitrary length. It works because the multiplier on a given triangle for a given signed generator is the same in every chart.

In particular, any return of the original chart preserves all its triangle products. By the [eight-bit argument](Findings.md#why-one-triangle-suffices-in-the-converse), its discrepancy belongs to the 256 switches. This suffices for the return test. **We have not run the full set of comparisons.** The bound concerns comparisons on shared triangles. It says nothing about the sufficiency of checking only closed chart returns of length 11.

## Next experiment and replay

First add the comparison between one diagonal and the product of the other two, as in h = ts. Require the same signed answer on every shared triangle. Seek a counterexample surviving these comparisons before trying to prove they imply all the one-step checks. Any reduction by symmetry must preserve the actual lifted signs.

Run each script from this folder using Python 3.10 or later with assertions enabled. No third-party packages are needed. The word FAILED in the output labels a deliberately bad return.

~~~sh
python3 -B test_moments.py
python3 -B escape.py
python3 -B triangle_check.py
python3 -B local_checks.py
python3 -B routes.py
~~~

[Recorded checks](checks.txt) · [Earlier assumptions and proofs](Findings.md)

*AI-generated · Original model unverified · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
