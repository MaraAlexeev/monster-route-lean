# What a triangle detects that an angle can miss

*Research brief · 26 December 2026 · For independent review*

The question behind the eighteen switches is whether a small drawing can explain why two switches act differently. The present calculation concerns an intermediate question. If we reach the same three directions by different routes, must we make the same choices there?

**Proposed answer.** The project's full return condition forces agreement on every shared root triangle. The converse also holds when we include different routes to the same drawing. One can even concentrate the comparison on a single fixed triangle, provided one tests **every way of arriving there**. The number of routes has not been bounded by this reformulation.

**A real obstruction.** In a family of 896 one-step drawings, at least 4,480 independent sign choices escape all the pairwise angle tests on their extra marks. They change triangle products. Two short loops per drawing detect every combination of these particular errors when the other moves are unchanged. The five-dot proof is [below](#two-loops-catch-this-family-of-errors).

This is a claim about the signs of the marked directions. It does not determine the action on the remaining unmarked spaces. The proofs and experiments below are proposals from this investigation.

## The small picture

On each of three sides of a triangle, choose one of two marks. Use a plus or minus sign to record which mark. The allowed switches change either two choices or none. Starting from three pluses gives four possibilities.

| First | Second | Third | Product |
|:--:|:--:|:--:|:--:|
| + | + | + | + |
| + | − | − | + |
| − | + | − | + |
| − | − | + | + |

Reversing one sign takes this entire list to the other four possibilities. If two drawings have even **one** permitted pattern in common, they agree on all four. The question is why the lists should agree when the triangle is shared by different drawings.

## Definitions and inputs

Use [the row geometry](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/SixthAxis.md), [the allowed moves](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/ThreeRightAngles.md), [the one-point construction](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneMark.md) and [the return test](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md). The following inputs from those notes are used explicitly.

* The 24 coordinates carry the extended binary Golay code. It is self-dual of minimum weight eight. Its eight-element supports are called octads. Each five-set lies in exactly one octad.
* The shortest rows have squared length 32. Up to reversal, a row has two entries of magnitude 4, eight entries of magnitude 2 on an octad with evenly many minus signs, or all odd entries. A ray is a row up to reversal.
* The underlying row changes permute the rays. They include sign changes by any codeword. A four-set lies in a unique sextet, a partition into six blocks of four. The corresponding row move subtracts half the block sum from each entry in each block and then negates one block. The coordinate octads are [mutually reachable](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md#a-move-fixing-four-vertices).
* Fix an octad $O$. The 120 rays supported on it form the starting drawing $E$. Call a transported set of these rays a **chart**. All operations have consistent signed actions on the marked space, with inverses. Fix a reference order for the two marks on each ray. Changing that order changes both sides of a comparison together.
* A qualifying extra point in the span of $E$ has a sign list of length 120. Its orbit under the old switches consists of 256 lists. A switch on ray $r$ has sign $(-1)^{y\cdot r/8}$ for an allowed row $y$. Row changes conjugate switches to switches. The 120 columns across the lists are distinct nontrivial characters up to sign.
* A **root triangle** means three rays with representatives $r,s,r-s$ of squared length 32. Thus $r\cdot s=16$. Merely checking three absolute inner products is insufficient. The three signs of every switch on these rays multiply to one by linearity modulo two. Two distinct nontrivial binary characters give all four joint values. This proves the four-pattern assertion above.

The full return condition asks that every word carrying the 120 original rays back to their set carry the chosen extra point to itself or to a point whose inner product with it belongs to $[0,1/4]$. It allows arbitrary excursions en route. The one-step angle tests discussed later are much weaker.

## Proposed triangle criterion

The following three tests are equivalent for this action and starting point.

1. The full return condition holds.
2. Any two transported drawings give the same product of the three signs on every shared root triangle. Include different words with the same resulting chart.
3. Fix one root triangle $\Delta_0$ in $E$. For every word whose chart contains $\Delta_0$, the three signs there have the original product.

### From returns to a well-defined list on every chart

Write $C$ for the starting orbit of 256 lists. By the [return calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md#the-return-test), the full condition implies that every return preserves $C$. Indeed, for a returned list $g$ outside $C$, comparison with every $f$ in $C$ would give $|f\cdot g|\le 8$. Orthogonality of the 120 columns gives mean square 120, greater than 64. A return permutes the whole orbit because it normalizes the switches.

Consequently $C_X=wC$ depends only on the chart $X=wE$. If two words give the same chart, one followed by the inverse of the other is a return. This also gives equivariance on noncoordinate charts. For $\Delta\subset X$ the product of the three signs is independent of the choice in $C_X$. Denote it by $p_X(\Delta)$.

### Moving any triangle to any other inside one chart

It suffices to work inside $E$. Call the 56 rays on pairs of coordinates edges and the other 64 rays rows. A triangle has either three edges or two rows and an edge. This follows by reducing the vector equation modulo four.

All even changes of coordinate signs on $O$ are available. Indeed the annihilator of the restricted code consists of the codewords supported on $O$, namely zero and $O$ itself. For two rows choose orientations so they differ at two places $i,j$. Put these places in one block of a four-plus-four split of $O$. Arrange that their minus signs are respectively $\{i,\ell\}$ and $\{j,\ell\}$, where $\ell$ is in the other block. The row move sends both to edges.

For three edges, the three supporting pairs form an ordinary triangle. By changes of signs put its representatives, omitting the common factor 4, in the form $e_i-e_j,e_i+e_k,e_j+e_k$. On the block $\{i,j,k,l\}$ the row move fixes the first ray and replaces the other two by the rays of $e_j+e_l,e_i+e_l$. This exchanges one vertex. Any triple of positions can be reached one replacement at a time. Signs on any three coordinates can be prescribed. This proves transitivity.

### Why an odd number of charts meet a triangle

By the preceding step we can take the triangle on positions 1, 2, 3 with representatives $e_1-e_2,e_1-e_3,e_2-e_3$, omitting the common factor. Let $D$ be the group of legal sign changes fixing these three coordinates. It acts on all charts containing the triangle. Each of its orbits has size a power of two. To determine whether the total is odd, we need count only the charts fixed by all of $D$.

A chart is determined by its eight-dimensional span. The original coordinate eight-space contains exactly the 120 original rays, and every row map permutes the ambient rays. Outside 1, 2, 3 the sign characters of $D$ are nontrivial and pairwise distinct, since arbitrary signs can be prescribed on any five coordinates by self-duality and minimum weight eight. An invariant span therefore consists of coordinate lines outside the triple and a subspace on the triple. This follows also by averaging with each character to project onto its eigenspace.

The part on the triple contains the plane of the triangle. If it is just this plane, there are six more coordinates. Only three edge rays in the plane and $2\binom62=30$ outside it fit. A mixed pair cannot fit, since the plane has coordinate sum zero. There is room for at most one octad among nine coordinates, hence at most 64 more rays. An odd row cannot fit. That gives at most 97 rays, fewer than 120.

The part on the triple must therefore have dimension three. The whole space is coordinate, and its eight coordinates must form an octad to supply the 64 rows. Conversely every coordinate octad through the triple gives a fixed chart. Count the two remaining places in a five-set through the triple. Each octad accounts for ten such choices, so the number of fixed charts is

$$
\frac{\binom{21}{2}}{\binom{5}{2}}=21.
$$

**Twenty-one counts fixed charts only.** The total number of incident charts is odd.

### Why the sign product agrees

The stabilizer of a triangle acts transitively on its incident charts. Given two such charts, first transport one to the other, then correct the image of the triangle within the second chart by the internal transitivity proved above.

Any lifted word stabilizing the triangle multiplies its product by a single sign, independent of the chart. It permutes the same three rays and multiplies their three fixed sheet orders by the same three signs. A negative multiplier would exchange the positive and negative classes of incident charts. They would have equal size, impossible for an odd total. Thus transitivity forces a single product. This proves 1 implies 2. Clearly 2 implies 3.

### Why one triangle suffices in the converse

Assume 3. Given any return $u$ and any triangle $\Delta$ in $E$, choose a word $h$ preserving $E$ and taking $\Delta$ to $\Delta_0$. Compare the route applying $u$ then $h$ with the route applying $h$ alone. The multiplier from $h$ cancels. Thus the returned and original lists agree in product on every triangle of $E$.

Their entrywise ratio is a sign list of positive product on all triangles. Such lists are precisely the switch lists. Here is a count.

* On the difference edges $e_i-e_j$, the signs have form $x_ix_j$, by checking triangles through one fixed vertex. On the sum edges they have form $c x_ix_j$ for a common $c$, by triangles with two sum edges.
* Start with the all-positive row and reverse four disjoint pairs of entries in turn. Each step uses a sum edge and the final ray equals the starting ray. Hence $\prod_i x_i=1$.
* The eight $x_i$ give at most six independent choices of bits after parity and simultaneous reversal. The sign $c$ gives one more. A single row sign determines all other row signs by successive two-position flips, giving at most eight bits altogether.

There are 256 actual switch lists, all satisfying the equations. This proves equality and hence 3 implies 1, using the inner products within the original orbit. The test concerns all arrivals at a triangle. Checking one chosen path would not suffice.

## What the finite experiment shows

Fix $O=\{1,\ldots,8\}$. There are $\binom83\cdot16=896$ sextets whose first block contains three members of $O$ and one outside it. Every other block contains one member of $O$. Negating a different block gives the same chart and unsigned catalogue, by an even sign change on $O$. Include the initial drawing, giving 897 charts.

Compare **all 256 extra marks** on each chart to all 256 on each other chart. The calculation groups the 401,856 pairs by the size of their intersection and the trace of the product of the two underlying projectors.

| Shared rays | Projector trace | Pairs of charts |
|---:|---:|---:|
| 0 | 5/2 | 40,320 |
| 0 | 3 | 26,880 |
| 1 | 3 | 161,280 |
| 3 | 7/2 | 139,776 |
| 12 | 4 | 33,600 |

Multiply an inner product by 64. The result is the trace plus a sum of one relative sign for each common ray. For three or fewer common rays the bounds are automatic. For twelve the two switch groups restrict to the same sixteen patterns. Each has at most eight negative entries, so the bounds hold for the baseline unsigned choice. This checks all the comparisons at once.

Exactly 4,480 odd rays in the family occur in two charts and in no twelve-ray overlap. Each corresponding three-ray overlap contains only one such ray. Reverse that occurrence in one chart. No comparison moves outside the interval. Indeed, on its only affected overlap the inner product lies between $1/128$ and $13/128$. Yet the triangle product changes. The 4,480 choices are independent at the level of these chart comparisons. The calculation gives no count of full group actions.

For a concrete pair use the two sextets determined by the four-sets $\{1,2,3,9\}$ and $\{6,7,8,9\}$. One of their two common odd rays is the image of the row $2(+,+,+,-,-,+,+,+)$ padded with zeroes. Flip its sign on one route and make the same change on the inverse pair to keep the lift involutory. Use consistent choices on the duplicate block negations. The replay gives a word applying $g,h,g,h$, with $g$ the first row change and $h$ negating its first two blocks. Realize $h$ by two unchanged lifts on another sextet. The underlying word returns to the starting rays, but reverses exactly two signs there. The inner product is $31/16$, outside the permitted interval, and the two points are distinct.

[Finite experiment](appd.py) · [Independent triangle and anchor checks](triangle_check.py) · [Output](verification.txt). In the folder run `python3 -B triangle_check.py` using Python 3.10 or later. No third-party packages are needed. The program checks the triangle equations have rank 112 and the 1,120 triangles form a single orbit inside the original chart. The global odd-count argument is a paper proof.

## Two loops catch this family of errors

Here is a finite test with an elementary proof. It assumes the standard unsigned lifts as baseline. Allow a change on any of the ten vulnerable incidences per chart, together with its inverse incidence. Choose the same changed output rays for each duplicate block negation. Leave all other moves unchanged. In particular the auxiliary diagonal signs used below have their unsigned lifts. This is a restricted model of the errors.

For one chart write $H$ for the four-block containing the triple and $B_1,\ldots,B_5$ for the five singleton blocks, named for their intersections with $O$. Let $g$ be the row move. The ten vulnerable **inputs** are the rows on $O$ with two negative positions, both among the five singletons, up to global reversal. [The finite check](two_loops.py) identifies these ten with the vulnerable outputs above for every chart. Label them by the two-element subsets of $\{1,2,3,4,5\}$.

Take $h_i$ to negate $H\cup B_i$. This is an octad. Its intersections with $O$ and with the outside both have size four. Split it along that boundary to get a different sextet that also splits $O$. Two unchanged row moves of this sextet give $h_i$. The underlying $g$ and $h_i$ commute because $h_i$ is constant on each block of $g$.

Follow $g,h_i,g,h_i$ in order. If $F$ is the set of flipped inputs, the loop changes precisely the signs in $F\mathbin{\triangle} h_i F$. It changes at most 20. A nonzero switch pattern changes at least 56. Equivalently, for $k$ changed signs the returned point has inner product $2-k/32$ with the original. For $1\le k\le20$ that exceeds $1/4$ and the point is different. So the loop passes exactly when $h_i F=F$.

**Draw five dots and circle two.** On the five singleton positions, $h_i$ toggles all four dots except $i$, after reversing the whole row to restore the triple. If $i$ was circled there are now four circles, outside the ten possible errors. Otherwise the pair becomes its complement among those four dots.

One loop misses a pair of errors exchanged by that complement. But take two distinct tests $i,j$. Any pair in an invariant nonempty $F$ must avoid both $i$ and $j$. Its complement under the first test contains $j$, an impossibility. **Any two distinct tests suffice per chart.** The replay checks $896\binom52=8,960$ choices. The proof uses the indicated support restriction. Arbitrary changes to all lifts at once remain open.

[Code](two_loops.py) · [Recorded output](two-loops-output.txt). Run `python3 -B two_loops.py` in the same directory.

## A second observation about the 896 charts

There is a short way to align the odd signs **if representatives have already been chosen with common signs on all shared even rays**. This qualification is additional. In particular, three even rows can have three different octad supports.

Put $w_i=+1$ on $O$ and $-1$ off it. Write $a_i$ for $w$ with entry $i$ changed to $-3w_i$. A chart with distinguished block $H=T\cup\{b\}$, $|T|=3$ inside $O$, has the four special rays $a_i$ for $i\in H$. Its 64 odd rays are obtained by reversing zero, two or four of the other five whole blocks on each of the four special rays. This follows directly by applying the block reflection to an even sign row. The nonconstant triple singles out its exceptional position, and the constant triple gives the position $b$. The remaining five signs have one parity constraint.

Any two special rays have dot product 16. The common third ray of such a pair is even. By triangle agreement, the ratio of the signs assigned to these two special rays is independent of the chart. Every triple of inside positions and every triple of two inside and one outside occurs together. Comparing to one fixed inside position therefore gives a common choice of sign on each of the 24 special rays, up to one common factor per chart.

Orient any other common odd ray $x$ to agree with $a_i$ at its unique exceptional position. For two reversed blocks its dot product with $a_i$ is 16. For four reversed blocks the unchanged eight positions contain four from $O$. Two chart triples within those four share at least two indices. Choose a shared $j\ne i$. The dot product with $a_j$ is then $16-32=-16$. In either case the dependent triangle supplies the remaining sign ratio. Thus the odd signs factor into one sign per ray times one sign per chart, under the stated additional hypothesis.

## What to try next

**Can a small set of elementary loops certify every arrival at one triangle?** The two-loop test detects every combination of the 4,480 discrepancies in the restricted model. Now allow the auxiliary moves to change too. Can the same errors hide in matching changes to the auxiliary signs? A proof would need to show that arbitrary arrival words reduce to those tests, or exhibit a longer undetected return. Use the known unsigned model as a positive control and the two-sign return as a negative one.

The independent remaining question is how to constrain the action on the two unmarked copies of the odd directions. There a useful experiment suggested by Dong, Ren and Wang is to compare simultaneous eigenspaces for pairs of commuting switches, first on a known successful model and a deliberately altered one with unchanged individual spectra. If the joint dimensions agree, discard this test before attempting a large search.

[Original research target](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/NextStep.md#the-next-overlap) · [Scope and classical precedents](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneMark.md#what-is-classical-and-what-needs-review)

*AI-generated · Original model unverified · Created 2026-12-26 · Last updated 2026-12-29 by GPT-6.3 Astra*
