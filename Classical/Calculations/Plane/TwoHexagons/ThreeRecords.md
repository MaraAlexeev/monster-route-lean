# A three-cycle and the missing nine

[Two routes force a merger](FiveCuts.md) · [Triple calculation](three_records.py) · [Twin calculation](twins.py) · [Output](spoke-checks.txt)

Two triangles require two different records to have one name. There is a symmetric way to group them with a third. It changes the original construction. We first check it on **all spokes at a single anchor and the central chart**. Then we give a second rule that works across those same spokes. These are separate assertions. Neither imports the [82,048-spoke extension](OutsideSpokes.md) into the changed construction.

## Two block exchanges

Start again at the pair table $O$ and the partition table $K$ of the three fours $A,B,C$. Normalize an 18-mark record to start at $(O,K)$. Choose one letter from $B$ and one from $C$, forming the pair $x$. Perform the two switches

$$
s_A=t_x t_{x+A}.
$$

On block vectors this fixes $A$ and exchanges $B,C$. Indeed both switches see the same parity on $B$ and on $C$, so their combined effect there is to add $A$ modulo complements. A single such exchange is unsuitable for identifying records. Its image of $O$ neighbors $O$, yet misses $K$. Giving the image record the same name would force a new neighbor of the entry $K$ in the spoke at $O$.

Instead take **two different block exchanges**. The product $c=s_A s_B$ cycles the three block vectors. Give one name to the original record and its images by $c,c^{-1}$.

The [calculation](three_records.py) checks that the three 128-place records have disjoint supports and that $c$ cycles the records. The union is fixed by block permutations, permutations within blocks and all eighteen switches moving the starting place within the original support. This proves independence of the normalization. Those switches reach all 128 choices of origin. Once the origin returns to $O$, a relabeling fixing $K$ preserves its three blocks as an unordered partition, since the ordinary pairs left in $K$ are exactly their internal pairs. These permutations are included in the test. Taking either partner as the starting record gives the same triple. The [two records forced by the triangles](FiveCuts.md#two-triangles-suffice) belong to one such triple.

## What changes at one anchor

No edge of the central table graph joins two of the supports in a triple. To see this, move the first center to $O$ in the original record. The other two supports together have 128 tables sharing twelve marks with $O$ and 128 sharing eighteen. Adjacency requires thirty. Thus each spoke still has one name per place and every entry keeps the correct incidence with its old center neighbors.

For each of the two possible intersection sizes take a representative pair $O,H$. Ordinary letter permutations are transitive in each case. For every one of the 5,775 partitions at $O$, test whether $H$ occurs on an added support. Include its label there if it does. On the enlarged list check injectivity and the number of common marks for every pair, using the old comparison on old entries.

| Marks of $O,H$ in common | Old positions | Added | Degrees after the merger |
|---|---:|---:|---|
| 12 | 6 | 24 | 30 of degree 3 |
| 18 | 128 | 128 | 128 of degree 18 and 128 of degree 9 |

These comparisons suffice for the central chart and the anchor spokes. Charts at edges between tables can contain additional kinds of vertices and need their own checks.

## Move a letter around the triangle

The 128 additions in the eighteen-mark row have a particularly simple description. Put the three fours for $H=dO$ at the corners of a triangle. **Choose one letter at each corner. Move all three chosen letters one step clockwise or all three counterclockwise.** There are $2\cdot4^3=128$ outcomes. Each new block has three letters of its original block and one from another, so the unordered blocks recover the choices. The [direct check](twins.py) compares this list with all 128 new labels.

![Moving the letters 4, 8 and 12 one step around a triangle.](Cycle.svg)

Use the three chosen letters as coordinates. For a fixed direction, two entries are adjacent precisely when one coordinate changes. There are no edges between directions. Here is a short verification including the proposed twins. Let $X,Y$ be the two altered partition tables. For each number $r$ of different choices, compare the number of common marks of $X,Y$ and of $X,dY$.

| $r$ | Same direction | Opposite directions |
|---:|---|---|
| 0 | 66, 18 | 12, 18 |
| 1 | 30, 30 | 18, 12 |
| 2 | 18, 18 | 12, 18 |
| 3 | 6, 6 | 18, 12 |

These [eight cases](cycle_letters.py) suffice by permuting the letters within the blocks and rotating the triangle. Only thirty common marks give adjacency. Applying $d$ to both entries leaves counts unchanged. Thus the 128 additions form two copies of the three-letter word graph on four symbols, one in each direction. They have no edges to the 128 positions present before the merger.

## Why the nine are forced

Each word has $3\cdot3=9$ neighbors. Make two copies of each word and allow either copy when changing one letter. Each word now has $3\cdot3\cdot2=18$ neighbors.

![Three triangles around a word become three octahedra when each choice has two copies.](WordTwins.svg)

In the overlap drawing, for each new comparison $X\leftrightarrow Y$ add $dX\leftrightarrow dY$. The [complete check](twins.py) verifies that the 384 labels on each side are distinct, all 73,536 pairwise intersection sizes agree and every degree is eighteen. We obtain three disjoint doubled word graphs.

Why these twins? **Assume the placements through the three-record rule are retained and every further link is a table graph.** At a new entry $X$ the degree in the overlap counts the common neighbors of $O,H$ in $L(a,X)$. For nonadjacent $O,H$ the [allowed counts](EdgePatch.md#the-local-rule) are 0, 3 and 18. Nine neighbors are already present in three disjoint triangles. Thus the final count must be eighteen and the eighteen must induce three disjoint octahedra. Each of the nine present neighbors has degree two in this local graph and needs four. In total they need eighteen additional incidences.

The original 128 positions already have degree eighteen. Omit from the neighbors of $X$ those already present or touching this saturated part. Of the remaining 117 candidates, 108 touch none of the nine neighbors and **exactly nine touch two apiece**. All nine are necessary. They are the $d$-images of those same nine neighbors. The [small check](cycle_letters.py) does this at one root, sufficient by symmetry of the three blocks. Every word occurs as a neighbor. Each required twin has a distinct neighbor list among the deficient 128, so its match in the opposite spoke is forced too.

## One rule across all the spokes

The new positions share twelve marks with their respective centers. The ordinary pairs left in a twelve-mark label $T$ at $O$ are the edges of four triples.

**Break up one triple. Give one of its letters to each of the other three.** There are $4\cdot6=24$ ways. They produce three fours and hence a partition table $W$ each time. Add these 24 places to the six places in the old record of $T$.

![Start with four triples. Distribute the three orange letters among the three remaining triples.](Gifts.svg)

Here is the label to use at $W$. Write $d_W$ for its block involution and set $X=d_W T$. This is an eighteen-mark partition table. Give the new entry at $W$ the label $d_W d_X W$. Indeed in the three-record construction the record starting at $(O,X)$ uses $d_X W$ at $W$. On the original support this is the word rule. It also holds on the two added supports because cycling the block vectors leaves their block involution unchanged. Applying $d_W$ to both labels produces the required twin comparison.

The [check of the thirty positions](five_records.py) starts with a representative $T$. Move each of its thirty places back to $O$ by table switches and regenerate the rule. In all thirty cases the entire record agrees. Any other choice of switches differs at $O$ by a permutation of the twelve letters. The rule commutes with those permutations. Since the twelve-mark labels form one orbit, this verifies reanchoring for them all. Thus five old six-place records form one class, with no central edge between the five supports.

For one pair $O,K$ with eighteen common marks the calculation verifies all 128 new twin comparisons against the thirty-place rule. The block permutations and the count

$$
30{,}800\cdot24=5{,}775\cdot128
$$

exhaust every such addition at $O$. Equivalently, in three given fours, select one letter per four to reconstruct the broken triple. The remaining letters form three triples. Each such arrangement has two labels, giving $4^3\cdot2=128$. Reanchoring proves that newly shared places have only eighteen-mark separations. The other intersection types stay unchanged. Each individual spoke keeps its old graph, and all comparisons on shared entries agree.

**Scope.** This gives consistent names throughout the central chart and the spokes at one anchor. The new names change the support of the original vertex $Z$. The [two-copy result](OutsideSpokes.md) uses the earlier supports. To combine these results one must recheck the charts at edges between tables, then do the second-copy comparison again. The [next test](NextStep.md#what-to-try-next) starts with entries that occur in those charts and touch neither anchor.

Run `python3 -B three_records.py`, `python3 -B twins.py`, `python3 -B cycle_letters.py` and `python3 -B five_records.py` with the [other scripts](Spokes.md#replay) in this directory.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
