# When four positions force seven families

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private argument for review. The [independent check](HairPlaneAudit.md) also reduces the number of local tests needed for octad preservation. Use the local Euclidean rules of [the controls](HairGluingControl.md), including the distances across each meeting, exhaustion of frames, exactly three families at each marked point, and no unintended intersections. No projection to any known geometry, algebra or symmetry group occurs in the argument.

There are two different conclusions.

* **Finiteness forces a cycle through every specified tetrad turn.** There is a cubic bipartite subgeometry attached to those four positions. Its cycles need not be short by the graph argument alone.
* **A sharp local rank test forces the whole plane.** Add diameter at most one and require the minimum possible rank, 21, on the four-dimensional part of each pair of consecutive meetings of tetrad type. Then every tetrad change closes to a seven-family plane. Moreover every matching of 24 positions preserves Golay octads. Finiteness is unnecessary here.

The second statement gives an exact test under the diameter assumption. Closure of the individual four-position diagrams to seven-family planes also implies that rank condition. I cannot deduce it from the global dimension 196883 and finiteness. I explain the obstruction below.

## The four-position diagram

Use the common barycenter to adjoin a trace direction as in the [Euclidean model](HairGluingControl.md). Double the inner product for convenience. Unit projectors have squared norm one and cross pairings are $`1-d^2`$ in the original distance. Each chart then embeds the entire symmetric matrix space isometrically for the trace form. Across a meeting the diagonal is shared and each off-diagonal complement is perpendicular to the other two chart spaces.

Choose four positions in a meeting and write $`h`$ for the sum of their projectors. In each incident chart this is the projector onto a four-space. Keep the whole projective three-space there and center its projectors at $`h/4`$.

Exactly three meeting frames in that chart contain four positions summing to $`h`$. Besides the original four unit lines there are the eight sign lines $`(\pm1,\pm1,\pm1,\pm1)/2`$ on the four positions. This follows immediately in the usual Leech coordinates. With support at most four, uniform parity and Golay minimum eight force entries divisible by four in the suppressed coordinates. Norm eight then leaves just the indicated possibilities. Changing two signs of a tetrad preserves its frame class since half the difference is a lattice vector of two-coordinate type. Changing one adds the original frame class. Thus the two sign parities give two more frames. Within the four-space the three bases are pairwise unbiased, with all squared cross overlaps $`1/4`$. Their centered diagonals split the nine-dimensional traceless symmetric space orthogonally into three spaces of dimension three.

Cross any of these meetings and retain the four matched positions in both other families. They still sum to the same $`h`$. Continue indefinitely or until closure. Returning to an old family determines the very same four-space because the linear chart embedding is injective. Returning to an old meeting determines exactly the same four positions by linear independence. This works for completely arbitrary matchings.

The resulting connected incidence graph has degree three on **both** sides. There are no four-edge cycles because two different families meet at most once. In a finite graph of this kind every pair of incident edges belongs to a cycle. Indeed a finite regular bipartite graph splits into perfect matchings by Hall's theorem. Take the union of the two colors at the chosen turn. This proves the first conclusion, even for a prescribed turn. With $`m`$ families in this component the resulting cycle has at most $`2m`$ edges. Somewhere in it there is a cycle of length at most $`2\lfloor\log_2(m+1)\rfloor`$, by growing disjoint binary trees from the two ends of an edge up to radius $`g/2-1`$ for girth $`g`$. The logarithmic bound need not hold at the prescribed turn.

One can also see why a bound on the **total number** of families would help elsewhere. If that number is $`N`$ and $`r=8292375`$, incidence girth greater than $`4k`$ requires


```math
N\ \ge\ 1+2r\sum_{j=0}^{k-1}(2(r-1))^j
```


by tree growth from any family. This uses neither metric nor tetrads and does not identify the short turns.

### Bounding the size of one four-position component

There is also a projection-free improvement for the logarithmic girth bound above. With $`r`$ as above,


```math
N\ \ge\ m\left(1+\frac{2(r-3)}{135}\right).
```


Here is a count using all the other frames. Each family in the component has $`2(r-3)`$ neighbors outside it. Indeed two chart spans across a meeting intersect exactly in the diagonal. If both families contain $`h`$, their meeting therefore carries $`h`$ and is in the component whenever either family is. This also shows that any outside family can touch at most one member at each meeting.

In an outside neighbor the orthogonal projection of $`h`$ to its chart is diagonal in every such meeting frame. Its entries are sums of four squared overlaps in the member chart, hence multiples of $`1/64`$. It has trace four, so it cannot be scalar with all entries $`1/6`$. It remains to bound how many Leech frames diagonalize a given nonscalar symmetric matrix.

Choose one diagonalizing frame and a smallest eigenspace. In these coordinates it is supported on some set $`T`$ of size at most twelve. Every other diagonalizing frame splits between $`T`$ and its complement. In the usual suppressed Leech coordinates all its representatives are even since they have proper support. Their sets of entries equal to two modulo four are Golay words and are equal or complementary within one frame, by congruence modulo twice the lattice.

If a representative on $`T`$ has a nonempty such word, comparison with a representative on the complement forces that word to be exactly $`T`$. Thus $`T`$ is an octad or dodecad. Twelve entries congruent to two modulo four cannot give square sum 64. On an octad there must be one entry of absolute value six and seven of absolute value two. At most $`8\cdot64`$ lines are possible, since the sum condition modulo eight fixes sign parity. Each frame uses eight of them and lines do not repeat, giving at most 64 frames.

Otherwise the representatives on $`T`$ have entries divisible by four. Apart from the starting frame they are signed tetrads. Such a frame comes from the sextet of any of its tetrads, with two possible parity choices, by the standard sextet fact used below. Hence $`T`$ is a union of blocks. A four-set determines one sextet. For an eight-set there are at most 35 partitions into two blocks. For a twelve-set there is at most one partition into three such blocks. Indeed the three pair unions are octads and there is no fourth contained octad. It would have to meet each pair union in at most four places, hence contain all three omitted blocks. Thus the octads recover the blocks uniquely. The uniform bound including the starting frame is $`1+2\cdot35+64=135`$. Counting incidences to the outside now proves the estimate. This still depends on the total population.

## The rank test

In the four-position diagram one meeting $`p`$ already has centered span of dimension


```math
3+3\cdot6=21.
```


It consists of the shared diagonal and the three perpendicular off-diagonal complements. The additional rank hypothesis says that for any meeting $`q`$ reached in the next step through a family, the union of the two centered spans still has dimension 21. Equivalently the span does not grow anywhere in that four-position component.

Another description of 21 is useful. At $`p`$ let the incident families be $`A,B,C`$. The seven meetings consisting of $`p`$ and the other two on each of these families have mutually orthogonal centered diagonal spaces of dimension three. They fill that very span. If the diagram closes on seven meetings, these diagonals already supply every chart in the diagram. This proves necessity.

Assume equality and diameter at most one. I will prove sufficiency. Only nonnegativity of pairings inside this four-position diagram is needed from the diameter bound.

Take $`q`$ through $`A`$, distinct from $`p`$, and let $`D`$ be either of the other families at $`q`$. Use the four $`q`$ positions as coordinates in $`D`$. A unit projector $`yy^t`$ in $`D`$ projects to its $`q`$ diagonal in $`A`$. That diagonal projects in $`B`$ and $`C`$ to the uniform $`p`$ diagonal by unbiasedness. In particular it contributes nothing to either off-diagonal space. All of the off-diagonal part in $`D`$, being perpendicular to $`A`$, must split between the $`p`$ off-diagonal spaces in $`B,C`$ by the rank hypothesis.

Write the projection of $`yy^t`$ into the full four-by-four symmetric space of $`B`$ as


```math
M_B(y)=\tfrac14\left(I+2\sum_{i<j} y_i y_j U_{ij}\right).
```


The symmetric matrices $`U_{ij}=U_{ji}`$ have zero diagonal in $`p`$ coordinates. There is a separate such formula in $`C`$. Both outputs are positive semidefinite since testing against every unit projector gives a nonnegative pairing.

### Saturation at a midpoint

Set $`y=(e_i\pm e_j)/\sqrt2`$. Both $`I\pm U_{ij}`$ are positive semidefinite, so $`\operatorname{tr}U_{ij}^2\le4`$. Thus in either chart the squared norm of the centered output is at most $`1/4`$. But the input off-diagonal part has squared norm $`1/2`$ and splits orthogonally between these very outputs. Equality holds in both. Every $`U_{ij}`$ is a symmetric orthogonal involution.

Fix three different indices and put $`U=U_{ij}, V=U_{ik}, W=U_{jk}`$, working in $`B`$. Perturb either midpoint in direction $`e_k`$ and normalize. The derivative of the output must vanish upon compression to the kernel there. This follows by differentiating each nonnegative scalar quadratic test at its zero and polarizing. Consequently


```math
P_-(V+W)P_-=0,\qquad P_+(V-W)P_+=0,
 \qquad P_\pm=(I\pm U)/2.
```


Equivalently the part of $`W`$ commuting with $`U`$ is the half anticommutator of $`U,V`$,


```math
\frac{W+UWU}{2}=\frac{UV+VU}{2}.                   \tag{1}
```


The same identity holds after any permutation of the three edge labels. In particular the three involutions are pairwise trace-orthogonal, by taking traces.

### A four-by-four lemma

For symmetric orthogonal zero-diagonal $`U,V,W`$ satisfying all of (1), I claim they commute and $`UV=W`$. More precisely, ignoring signs they are one of two fixed triples, and these two triples have no member in common.

Identify the coordinate four-space with the quaternions in the basis $`1,i,j,k`$. Write


```math
T(a,b)x=a x\bar b
```


for imaginary unit vectors $`a,b\in\mathbb R^3`$. This is a symmetric traceless involution. Every symmetric traceless involution occurs in this form. Indeed all are conjugate under oriented orthogonal coordinate changes to $`T(i,i)`$, and every oriented change is left and right unit quaternion multiplication. For the latter fact, first arrange to fix 1 by left multiplication and then use conjugation by a unit quaternion to realize any rotation of the imaginary three-space.

The nine $`T(e_s,e_t)`$ for imaginary coordinate units form an orthogonal basis of the traceless symmetric matrices. This follows by multiplying quaternion units, with squared trace norm four. Hence $`T(a,b)`$ is identified linearly with the rank-one tensor $`a\otimes b`$. Its diagonal vanishes exactly when $`a_s b_s=0`$ for all $`s`$, since the three equal-index basis matrices form the traceless diagonal.

Write $`U=T(a,b), V=T(c,d), W=T(f,g)`$. Trace orthogonality gives $`(a\cdot c)(b\cdot d)=0`$ and its analogues. The two sides of (1) in tensor coordinates are


```math
f_{\perp a}\otimes g_{\perp b}
       =(a\times c)\otimes(b\times d).               \tag{2}
```


Indeed conjugation by $`U`$ rotates each factor by a half turn about its axis, and the parallel-parallel term vanishes by trace orthogonality. The anticommutator formula follows from quaternion multiplication.

No right side in (2) can vanish. Otherwise $`U,V`$ anticommute, (1) says $`U,W`$ anticommute, and permuting the roles gives the third anticommutation. Every pair would then have parallel first factors or parallel second factors. Two of those three coincidences occur on the same side, so that side is common up to sign. The opposite factors must be an orthogonal basis by trace orthogonality. They cannot all avoid the nonempty coordinate support of the common factor.

It follows from (2) that $`f_{\perp a}`$ is perpendicular to $`c`$. Interchanging $`a,c`$ likewise gives $`f_{\perp c}\perp a`$. Thus


```math
f\cdot c=(f\cdot a)(a\cdot c),\qquad
 f\cdot a=(f\cdot c)(a\cdot c).
```


Since $`|a\cdot c|<1`$, both products vanish. Cyclically, the first factors are an orthonormal basis and so are the second factors. Quaternion multiplication now gives commutation. Equation (1) gives $`UV=W`$.

In fact both bases are signed coordinate bases. Each corresponding pair has disjoint supports, so at least one vector in the pair is a coordinate vector. At least two such vectors lie on the same side, making that entire basis coordinate. The other basis is then an orthogonal three-by-three matrix with zero diagonal after reindexing. Orthogonality of any two rows makes their supports disjoint since they could overlap in at most one coordinate. Hence it too is signed coordinate. The three tensors therefore follow one of the two derangements on three letters. This proves the lemma.

### An actual meeting is forced

Every triangular face on the four indices gives one of those two triples. Since two faces share an edge, they all use the same triple up to signs. Meeting edges have different unsigned labels, so opposite edges have the same unsigned label.

Simultaneously diagonalize the commuting matrices. There are four joint eigenlines. Indeed two independent face operators and their product all have trace zero, so each joint sign pair occurs once. For a unit joint eigenvector $`z`$ write $`\mu_{ij}`$ for its eigenvalues. The face products imply $`\mu_{ij}=\epsilon_i\epsilon_j`$ for four signs unique up to simultaneous reversal. Take $`y=(\epsilon_i/2)_i`$ in $`D`$. Then


```math
z^t M_B(y)z=\tfrac14(1+2\cdot6/4)=1.
```


The two projectors have unit norm. They are the **same point**. This is where faithfulness and the rule against extra intersections enter. Hence $`D`$ meets $`B`$ at another meeting. All four sign lines so obtained belong to the same parity frame since $`\mu_{12}\mu_{34}`$ is constant by the opposite-edge rule. Their common meeting carries $`h`$.

Repeat with $`C`$. It must use the other parity frame of $`D`$, since $`B,C`$ already meet at $`p`$. The two other families at $`q`$ must use different meetings on $`B`$ and likewise on $`C`$, since they already meet at $`q`$. Repeat at the other meeting through $`A`$. All slots at the seven meetings are now filled. There are seven families, each on three meetings, and each pair occurs at most once. Counting pairs shows every pair occurs once. This is the Fano plane.

## The six four-spaces agree on their plane

Back in dimension 24 take a sextet change from $`p`$ to $`q`$ in family $`A`$. In each of the six tetrads this is one of the two parity changes. Each argument just given yields a Fano plane through $`p,q`$. There is at most one such plane. The two meetings already determine five families. Taking one family on $`p`$ off $`A`$ and joining it to each of the two on $`q`$ off $`A`$ determines the remaining two families. A meeting is unique on any pair.

Consequently the very same two further meetings on $`B`$ work on all six matched blocks. In particular the matched partition on $`B`$ is again a sextet. One direct check uses the usual Leech frame congruence. The new frame contains a signed tetrad representative on each block. The half-difference of representatives on any two blocks is a lattice vector with numerators $`\pm2`$ on their union. The union is a Golay octad. As all sextets on $`A`$ have been used, this matching carries every octad to an octad. Here I use the standard Leech facts in [the gluing calculation, §§3–4](HairGluing.md). Every tetrad determines a sextet, and splitting any octad into two tetrads gives two of its blocks.

This conclusion is local. It does not identify the global incidence diagram or provide a projection onto the actual geometry. In particular it does not by itself invoke [the closed-cover result](HairClosedPlanes.md).

## Controls and the first missing implication

The rank assertion cannot be read off from finiteness of the four-position diagram, even together with diameter one. Here is an exact control, also available on six simultaneous blocks.

Take any finite connected cubic bipartite graph with no four-edge cycles. Call the sides families and meetings. Give each meeting an independent orthogonal three-space bearing a centered regular simplex of four projectors. At each family identify the three centered diagonals of the four-space model with its three incident spaces, matching simplex vertices. This embeds the whole chart since those three diagonals split its traceless symmetric space. Restore the shared trace. Across a meeting the pairing is exactly diagonal pinching. Nonmeeting charts have constant pairing $`1/4`$, hence no intersection and no negative pairing. The rank is three times the number of meetings.

For example take the 15 pairs on six letters and the 15 partitions into pairs, with containment incidence. This is connected and cubic. Two pairs occur together at most once. Three pairwise disjoint pairs already give the same partition, so there is no six-edge cycle either. The rank is 45.

For a partial 24-dimensional arrangement use a fixed sextet and its original frame and two parity frames at each family. Assign them to the three incident meetings. Use six copies of the preceding construction with the orthogonal block traces restored. Map the remaining 240 symmetric cross-block directions into a fresh orthogonal space for each family. Mark all the Leech frames internally. At an assigned meeting identify the four positions per block in the corresponding simplex. Across that meeting the full pairing is again diagonal pinching. Between nonmeeting families the pairing is one quarter of the dot product of their six block masses. Thus all required pairings are nonnegative and the only intersections are the assigned ones. For 15 families the centered rank is just $`5+18\cdot15+240\cdot15=3875`$.

**This finite control leaves the other frames unattached.** Conversely the orthogonal incidence tree in [the controls](HairGluingControl.md) exhausts them with diameter one, but loses finiteness and bounded rank. Neither example settles the simultaneous problem.

There is a converse control on the four-space diagram. **Rank 21 alone allows long cycles if remote pairings may be negative.** Take a finite connected cover of the Fano incidence graph with no six-edge cycles. For example keep a binary counter for each base edge and toggle it on crossing that edge. Take a connected component. Any lifted six-cycle would project to a simple six-cycle by local bijectivity and base girth, but would change its counters. Arbitrarily large girth is also possible. Starting with any such graph, repeat the counter construction. The current shortest cycles never close upstairs, and a cyclically reduced walk of that shortest length downstairs must already be simple.

Keep one orthogonal three-space per **base** meeting, giving 21 dimensions. Use it at every lift of the meeting, with the simplex rotated independently by a uniform rotation for each lift. As before, embed each chart using its three incident simplices. Meeting charts still share just the intended diagonal, with the required pairings. Charts over different base families have just one common diagonal space and can intersect only at its simplex points. Distinct rotations at different lifts almost surely avoid all such coincidences.

Two charts over the same family use disjoint sets of lifted meetings, hence three independent uniform relative rotations. They almost surely have no coincident points either. Indeed, a centered projector missing any of its three components is one of finitely many points, since its four squared coordinates in that basis must all be $`1/4`$. Equality requires both points to miss the same component, and at least one other component is nonzero. For pairs with all components present, matching requires equality of first-component lengths. This nontrivial real analytic equation on two three-spheres cuts the candidate pairs to dimension at most five. To see the bound, at any zero some derivative of finite order is nonzero by analyticity and connectedness. Taking a derivative of one order less that vanishes there with nonzero gradient gives a smooth hypersurface containing that stratum of zeros. Countably many such patches suffice. At each candidate pair there is at most one circle of possible rotations per component, parametrized smoothly in local coordinates by using unit directions. Thus the forbidden rotations lie in countably many smooth images of dimension at most eight in the nine-dimensional product of rotation groups. These have measure zero. This control again concerns only the indicated diagram.

In fact the extra positivity test in the proof can be confined to very short distances in the **incidence graph**. It only compares points in four-spaces on two families reached across two meetings through a third. Neither positivity on arbitrary distant charts nor a common group action is used.

The first missing implication is a bound of 21 on the particular four-space span from the full hypotheses of interest. In the midpoint proof any leakage outside the first 21 dimensions makes the saturation argument unavailable. An ambient cap alone gives no such estimate in the partial control. A successful use of the cap would have to exploit other frames as well. If the only prescribed distances are local, global nonnegativity is a further missing input. Arbitrary Euclidean subsets on the prescribed centered sphere need not have diameter one.
