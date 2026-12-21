# Six pairs and five rounds

[The sixteen corners](TwoCopies.md) · [Table facts](BinaryTables.md#the-tables) · [Small independent calculation](six_pairs.py) · [Output](sixteen-checks.txt)

Draw six dots. In one round, join them in three disjoint pairs. In five rounds, use every possible edge once. For example,

![Six numbered dots in five rounds. Each dot meets each of the five others exactly once.](FiveRounds.svg)

This little schedule answers a question about a much larger drawing. When can we use **one vertex** in six different places without changing any of the prescribed neighborhoods?

## What goes wrong across a square

A link $L(a,U)$ is the induced graph on the common neighbors of $a,U$. In the [original construction](EdgePatch.md#the-two-sides) the anchor $a$ is joined to every table $U$, and each link $L(a,U)$ is a copy of the table graph $\Gamma$. The same construction occurs in the [second copy](TwoCopies.md), with $S$ or $E$ as anchor and the sixteen corners as the chosen tables.

Take two tables $U,K$ sharing eighteen marks. They are nonadjacent. On our four-dimensional cube they can be opposite corners of a square or opposite corners of the whole cube. Examine the common part of the two links at $aU,aK$.

**Why degrees matter.** For any vertex $y$ in this intersection, its degree there counts the common neighbors of $U,K$ inside $L(a,y)$. In a full solution this last link must be $\Gamma$. The [two-step rule](AroundAnEdge.md#what-two-triangles-share) allows only 0, 3 or 18. Yet the two completed charts have 74 vertices in common, with **54 of degree twelve**. Every possible new neighbor would have to occur in both already full charts. Keeping all their present names distinct therefore fails.

Here is the repair. At an anchor use the same vertex at records $(U,T)$ and $(K,T)$ whenever

$$
U\cap T=K\cap T=M,\qquad |M|=6.
$$

**Keep both $T$ and $M$ in the name.** The same label $T$ can occur with several different sets of six marks. Use separate names at the two anchors. The rule only joins records that previously occurred in a single chart each.

## Why one vertex has six places

Take coordinates with $U=O$, the ordinary table of pairs. By the [table distribution](BinaryTables.md#the-tables), the six marks of $M$ form a perfect matching. Call these six tiles $1,\ldots,6$. They are also a perfect matching when viewed in the letters of $T$, since they are pairwise perpendicular.

**Read a round from a pair.** Fix tiles $i,j$. In $T$ there are four edges between their two pairs of letters. Viewed in $O$, each edge is a cut that splits exactly tiles $i,j$. The cut takes one letter from each of those tiles and two whole tiles from the other four. Taking its complement exchanges those two whole tiles with the remaining two. This specifies a pairing of the other four tiles. All four edges give the same pairing, since interchanging the letters within $i$ or $j$ preserves both tables.

**Why the choices agree.** Take two disjoint pairs of tiles $ij,kl$. Choose a cut from each of the two lists of four. In $T$ these are disjoint edges, so their intersection has even size modulo complements. Count the overlap in $O$. Whole tiles contribute evenly. The split tiles contribute one modulo two just when the other cut separates them. Hence the round read from $ij$ pairs $k$ with $l$ exactly when the round read from $kl$ pairs $i$ with $j$.

Consequently each of the three pairs in a proposed round gives the same round. The fifteen pairs fall into **five rounds of three**. The schedule recovers $T$ completely. It gives the six tiles themselves and the four cuts for each of the fifteen pairs, accounting for $6+4\cdot15=66$ marks.

**There are only six schedules.** The first round has fifteen choices. The second has eight by inclusion-exclusion. Their union is an alternating hexagon. Its unused edges are two triangles and the three diameters. Taking all the diameters at once would leave two odd triangles. Thus each remaining round uses one diameter, forcing its other two edges. Conversely these three rounds work. There are $15\cdot8/(5\cdot4)=6$ schedules. This same count appears in the [twelve-letter design](BinaryTables.md#why-none-are-missing).

**Where are the other five places?** Each round groups the six tiles into three blocks $A,B,C$ of four letters. Form the partition table $K=dO$ using the [block involution](FourSwaps.md#the-rule-in-formulas)

$$
d(z)=z+b(z,A)B+b(z,B)A.
$$

This fixes the six tiles. A cut of $T$ splitting two tiles in the same block stays put. If it splits one tile in $A$ and one in $B$, its round cannot pair the two tiles of $C$ together. Their edge was already used in the round defining $A,B,C$. So it contains exactly one whole tile of $C$. Adding $C$ trades that tile for the other one, leaving a cut. The same holds for the other choices of blocks. Thus $dT\cap O=M$, or equivalently $T\cap K=M$.

We have $O$ and five distinct partners, each sharing eighteen marks with $O$. Using $T$ as the ordinary table instead gives an upper bound of six by the same schedule argument. We have all six. Starting at any of them now shows that **every two of the six share eighteen marks**. In particular none is adjacent to another. This also proves that composing the prescribed identifications cannot produce an unforeseen seventh place.

## Why the intersection has 128 places

Fix one partner $K=dO$. In each of its three blocks choose either a blank or one of the three ways to split four letters into pairs. Write the three choices as a word. Each word has two copies. Join two entries exactly when their words differ in one place, regardless of the copy. This is the Hamming graph $H(3,4)$ with each vertex replaced by two nonadjacent twins.

| Nonblank places | Words | Entries | In the original overlap | Coordinate at the far end |
| --- | ---: | ---: | --- | --- |
| 0 | 1 | 2 | Both | Exchange twins |
| 1 | 9 | 18 | All | Keep |
| 2 | 27 | 54 | All | Exchange twins |
| 3 | 27 | 54 | None | Keep by the new rule |

A vertex has $3\cdot3\cdot2=18$ neighbors. Its neighbors form three octahedra, one per coordinate. Removing the last row takes six neighbors from every vertex in the preceding row. This explains the degree twelve and why exactly 54 entries complete this picture.

### Drawing the words as tables

For a nonblank choice in $A$, choose one of its pairs $p$ and apply $t_{p+B}$. Use the cyclic versions in $B,C$. Start with $O$. The other copy is obtained by applying $d$. These are exactly the 128 tables in the [side support](EdgePatch.md#the-two-sides) starting at $(O,K)$.

The eighteen available switches correspond to splitting one block and taking another whole. Different blocks give commuting switches. They all commute with $d$. For the complementary pair $q=A+p$ one has

$$
t_{p+B}t_{q+B}=d\,t_p t_q.
$$

This is the [two-switch identity](FourSwaps.md#why-the-four-swaps-are-forced). Starting from $O$ the two choices of pair therefore give the two lifts of one split. For a single block the orbit consists of the two blanks $O,K$ and the six one-switch images. Indeed a switch exchanges the blank with its own split, matching the two lifts, and fixes both lifts of either other split. For the latter assertion two overlapping pairs differ by an ordinary pair, so each table is a common neighbor of the ends of the other switch. Thus the three block actions independently permute the four choices in their respective positions.

The words are distinguished by the surviving internal pairs. A blank keeps all six in its block. A split keeps exactly its two pairs. This follows by testing an internal pair against the three switches in reverse. Only the switch for its own block can change it, and $d$ fixes internal pairs. The two lifts are distinct because $d$ moves $O$ and commutes with all the moves. The orbit therefore has $2\cdot4^3=128$ entries. Exactly the eighteen one-switch images neighbor $O$ in this orbit, by the original side support rule. Transitivity and the coordinate actions above give the stated adjacency everywhere.

### Which entries were already shared?

In the chart at $aO$, its coordinate $O$ represents the other anchor $b$. This becomes $K$ at $aK$. The eighteen common neighbors of $O,K$ are old vertices. They keep their coordinates.

The other blank and all 54 weight-two entries are tables $H$ with eighteen ordinary pairs. For example, if the two splits are in $A,B$, their partition has $C$ intact and the two other blocks each join one pair of $A$ with one of $B$. To see it, use the same whole block $C$ in both switches, changing the lift if necessary. Apply the two-switch identity to the union of the chosen pairs and the whole block $C$. The other lift exchanges which two pairs are joined, by composing the two block involutions.

Write $H=d_H O$ for its partition involution. The partition blocks for $H$ and $K$ have even intersections, so $d_H$ commutes with $d$. The support for $(O,H)$ contains $K$. Indeed for weight two, reverse the regrouping of its two split blocks to get the partition for $K$. The old coordinate there is $d_H K=dH$, since all moves for that support commute with $d_H$.

These 55 side entries exhaust the old possibilities. Each of the 5,775 labels sharing eighteen marks with $O$ has exactly 55 tables of that type in its 128-point support. By symmetry each fixed $K$ occurs 55 times. A six-point support for a twelve-mark label contains no such $K$, as is checked on the single representative in the [script](six_pairs.py). A singleton support cannot be shared. The total so far is $1+18+55=74$.

A weight-three label has exactly six ordinary pairs, its three chosen splits. Indeed a crossing pair between two different blocks changes into a cut. The third block contributes two letters, the other two contribute odd numbers, and the total must be two modulo four. Its intersection with $K$ is the same six marks since the twin has the same internal pairs. Thus our rule supplies all 54 weight-three labels. There can be no more. Each of the 62,370 six-mark labels at $O$ gives five partners. By symmetry this supplies $62370\cdot5/5775=54$ labels for each $K$.

## What is preserved, and what is forced

A merged vertex meets just one anchor and six mutually nonadjacent tables among the core vertices. It cannot enter a chart at an edge between old tables. At each of the six spokes it occupies just its original place. To rule out a new edge or nonedge conflict, the only comparisons to check are in intersections of two such spoke charts. We have proved that these are the 128-entry drawings above and that the change of coordinates preserves adjacency there. This proves the repair simultaneously on a full side of the original construction. When using it in the second copy of [the 33-link construction](TwoCopies.md), first make the repair and then restrict to the required charts. The affected records never occur on an edge between two tables, so the lists of 888 shared places are unchanged.

**A check against overclaiming.** On the sixteen corners the rule applies to 48 diagonals of squares and 8 pairs of opposite corners. Per pole it joins 2,928 classes of size two and 16 of size four. The [script](six_pairs.py) tests closure on the actual corners. It also finds 1,464 twin pairs per pole that can be flipped independently in these restricted comparisons. Each such pair is used only at the two corners in question. Either match preserves the induced graph there. These are choices of labeled identifications. We do not count nonisomorphic graphs or claim that arbitrary choices extend.

**More geometry changes the answer.** Suppose the ordinary spoke rules hold at three intermediate vertices forming a triangular face of one common octahedron, and the further links used in transport are copies of the table graph or unions of such components. Then [one triangular face forces all 54 same-label matches](ThreeIntermediates.md). The sixteen corners alone do not supply that face.

Run `python3 -B six_pairs.py`. The script checks the 128-table model, the transfers, all fifteen pairings of six tiles, and all sixteen corners. [Recorded output](sixteen-checks.txt).

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
