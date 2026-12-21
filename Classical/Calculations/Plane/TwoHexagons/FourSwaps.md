# Four stars from four swaps

[The cube](EdgePatch.md#four-commuting-switches) · [All sixteen corners](TwoCopies.md) · [The diagonal repair](SixPairs.md) · [Check the formulas](four_swaps.py)

Split twelve letters into three blocks of four. In each block, draw two pairs. Take one pair per block. This makes a half of six. Since complements give the same cut, there are four choices. Call them directions.

> To compare two directions, turn one of them over if necessary so they differ in just one block. In the other two blocks exchange the letters within each pair.

This rule uses four ordinary swaps. It identifies the four stars on the end side. The start side uses the same rule after exchanging the two ends of the corresponding table edge. A star consists of a center and its neighbors. Fix the labels on one star. The earlier records then force the matching on the other three. [The separate check](TwoCopies.md) compares edges **between** stars and completes the links around this cube.

## The rule in formulas

In the [table graph](EdgePatch.md#the-local-rule) use even sets modulo complements, binary addition, overlap parity $b$ and the switches $t_x z=z+b(z,x)x$. Write $O$ for the ordinary table, $D_x=t_xO$ and $P$ for the table of a partition $A,B,C$. Define

$$
d(z)=z+b(z,A)B+b(z,B)A.
$$

This map preserves the quadratic form. Indeed $A,B$ are perpendicular and singular, and the two cross terms cancel. It is an involution. It replaces each pair crossing two blocks by that pair plus the third block, fixes the pairs inside blocks and fixes all four directions. Hence $dO=P$. The identity below with $H=B$ writes $d$ as a product of allowed switches.

Write $k_A$ for the two swaps inside the two pairs in block $A$. For directions $x,y$ with $x+y=A$ put $h_{xy}=k_B k_C$. Use the analogous rule for differences $B,C$ and put $h_{xx}=1$. The $h$ fix each direction and commute with $d$. They compose exactly, $h_{yz}h_{xy}=h_{xz}$.

On the old edge $O,D_x$, the two new vertices $S,E$ have coordinates $P,t_xP$. To draw the star of $D_x$ in the prospective link of $O,E$, take the star centered at $t_xP$ in that chart. For $O,S$ instead take the star centered at $P$. Fix any reference direction $r$. The following maps put all four centers at $D_x$ and the opposite new vertex at $O$. Products act from right to left.

| Link | Apply to the entries of star $x$ | Change from chart $x$ to chart $y$ |
| --- | --- | --- |
| $O,E$ | $d h_{rx}$ | $h_{xy}$ |
| $O,S$ | $d h_{rx} t_x$ | $h_{xy} t_y t_x$ |

**Why both drawings agree around the opposite vertex.** A common neighbor of the centers $P,t_xP$ is fixed by $t_x$, which exchanges that edge and fixes its 36 common neighbors. Thus both formulas agree there point by point. In either drawing these 36 cuts are the neighbors of $x$ in the cut graph. Fix a direction and its six-by-six grid pointwise. Each cell specifies a pair of exchanged letters, one from each half. The intersections of those pairs recover every letter. Thus the relative letter permutation is determined.

The four centers are mutually nonadjacent. Each pair of grids overlaps in four places. Indeed the directions differ by two exchanges, so a common neighbor makes one of these two replacements, with two choices of departing and two of arriving letter. There is no triple overlap. Relative to a fixed direction, an exchange approaching another direction must remove and insert within their differing block. The other three directions require three different blocks. This gives $4+4\cdot36-6\cdot4=124$ different labels.

## Why the four swaps are forced

It suffices to check the start side on one pair $x,y$ of directions differing in $A$. Write $A=A_0+A_1$ for its two pairs and use similar subscripts on $B,C$. Choose representatives

$$
x=A_0+H,\quad y=A_1+H,\qquad H=B_0+C_0,\quad J=B_1+C_1.
$$

For a partition $I,K,L$ let $d_{I,K}$ be the involution above using $I,K$. The elementary identity

$$
t_x t_y=d_{A,H} k_A
$$

follows by expanding both sides on any mark, since $k_A=t_{A_0}t_{A_1}$. Consequently $t_x t_y O$ is the table of $A,H,J$, while $t_x t_y P$ is the table of $A,B_0+C_1,B_1+C_0$. For the latter, $k_A$ fixes $P$ and $d_{A,H}d_{A,B}=d_{A,H+B}$ by even overlap.

The candidate shared coordinates at chart $x$ are the common neighbors of $P$ and $t_x t_y P$. Applying $d$ reduces that pair to $O,t_x t_y O$. By the [three-octahedra rule](AroundAnEdge.md#what-two-triangles-share) the candidates are

$$
R=dD_z,\qquad z\text{ takes a whole part and two letters of another in } A,H,J.
$$

For each of these eighteen entries the actual change of label to chart $y$ is $h_{xy}t_y t_x$. Here is the direct check.

* **Two end-cube entries.** For $z=x,y$ the labels are $t_xP,t_yP$. For the first label the end-cube rule exchanges these. For the second use the partition with table $t_xt_yP$ instead. Its block $A$ is unchanged and it too splits $x$ evenly. The four ordinary swaps preserve both partitions.
* **Four squares.** Let $z=H+p$ with $p$ a pair taking one letter of each $A_i$. Then $R=t_zP$ and its six ordinary pairs are $p,A+p,B_0,B_1,C_0,C_1$. Indeed all six are preserved internal pairs, and switching at a cut meeting each block in two leaves just six ordinary pairs. Also $x,y\in R$, since $x+z,y+z$ are pairs in $A$ and the overlaps with $z$ are odd. The square rule uses $x,y$ because $x$ crosses exactly $p,A+p$ in this matching. The entry stays put under both switches and under $h_{xy}$.
* **Four side entries.** Take $z=A+B_0$, up to exchanging the blocks $B,C$ or the two subscripts throughout. Then $R=D_{A+B_1}$, since $t_{A+B_0}t_{A+B_1}O=P$ by the elementary identity. Also $t_yt_xR=D_{A+C_1}$ by that identity for $A,H,J$ and the even overlaps. Both are neighbors of $O$. The record $t_xR$ in the spoke at $O$ sees both $D_x,D_y$, since applying the corresponding switch gives one of these neighbors of $O$. It is therefore the same side vertex, with opposite-subscript coordinates $R,t_yt_xR$. The four ordinary swaps fix both.
* **Eight start-cube entries.** Take $z=A+u+v$ where $u\in B_i$, $v\in C_i$ for one subscript $i$. Now $d(z)=u+v$. Thus $R=t_{u+v}P$ exchanges $u,v$ in the partition. The block $A$ is unchanged and $x$ still splits every block evenly. The start-cube rule keeps $R$ fixed. To see the formula does too, $t_y t_x$ commutes with the swap of $u,v$ and takes $P$ to the partition exchanging the entire pairs $B_i,C_i$. The four ordinary swaps take the transposition of $u,v$ to the transposition of their two mates. Undoing the mate exchange from the whole-pair exchange gives precisely $R$.

These entries exhaust the shared positions by the eighteen-entry count for the repaired patch. A direct exclusion of extras follows below.

**The other side.** On every directed old edge $U,V$ exchange a coordinate with its image by the switch along the edge. Exchange the two anchor sides. This is consistent on all records. At a triangle transition the switch along one edge conjugates the other edge switch to the third. On a side the opposite subscript changes to the corresponding direct subscript. The square entries stay fixed, and every cube exchanges its start and end entries. This carries the start-star calculation to the end-star calculation, conjugating the change of labels to $t_y(h_{xy}t_yt_x)t_x=h_{xy}$.

**Uniqueness.** Normalize one star. Its eighteen shared cuts determine the other center uniquely. In ordinary coordinates the center must be a three-fours table, and the pattern of its common neighbors determines the partition. Two letters are separated by four of the eighteen cuts in the same block and by twelve in different blocks. Each block is the unique split block for six specific cuts, so fixing the cuts fixes each block as a set. Within a block, those six cuts distinguish each pair because the full and empty blocks are already fixed. A permutation fixing all the cuts therefore fixes every letter. By the [cut-grid rigidity rule](TenSquares.md#carrying-the-labels) any possible gluing of the second star has been determined. The formulas agree on every triple by composition. This uniqueness concerns the given labeled stars. It leaves a simultaneous relabeling free and says nothing about uniqueness beyond these stars.

## Optional check that no positions were missed

Write any neighbor of $P$ as $R=t_mP$, $m$ a mark outside $P$. The ordinary pairs left in $R$ can be counted without a search.

| Type of $m$ | Ordinary pairs left | Reason |
| --- | ---: | --- |
| Pair across blocks | 18 | A transposition of letters |
| Cut meeting the blocks in $4,2,0$ | 30 | $R$ is a neighbor of $O$ by the two-switch identity |
| Cut meeting the blocks in $3,2,1$ | 12 | Eight internal pairs survive, four cut marks become pairs |
| Cut meeting the blocks in $2,2,2$ | 6 | The six surviving internal pairs form the matching |

The cut marks of $P$ have parts $4,1,1$ or the complementary $0,3,3$. They can turn into ordinary pairs only when one exchange suffices to reach $m$. This gives the two last counts directly. Also $P$ shares six ordinary coordinates with $D_x$ after transporting $D_x$ to $O$, so $R$ cannot be a neighbor of $D_x$.

For 30 pairs, $R=D_w$ lies on the corresponding anchor side. To share the entry requires $t_yt_xR$ adjacent to $O$. Thus $w$ sees both three-fours partitions $A,B,C$ and $A,H,J$. The whole-part and split-part descriptions intersect exactly on $A+B_i,A+C_i$ for $i=0,1$. For example if $A$ is split, the remaining four letters of $w$ must be one whole block in each of two incompatible splits. If $A$ is full, the last two must be one of the four pairs in the intersections.

For 12 pairs, any support beyond a private edge would have to come from visible cells. There are at most three common neighbors with $O$, ruling out the six-cell support. A triangle cannot contain the nonadjacent $D_x,D_y$.

For 18 pairs write $R=t_{u+v}P$ for the ordinary swap. Its partition sees $x$ in counts $2,2,2$ or $3,2,1$. A 35-point support would need counts $4,1,1$ up to complementation, from the heading and the two board letters. The only remaining way to share nonadjacent cells is therefore the start-cube rule. This needs $x+y=A$ to remain a block, and both letters exchanged between $B,C$ must be on the same side of $x$. These are the eight choices above.

For six pairs, there is no visible cell. If the square rule applies, $x\in R$ forces $x+m$ to be an internal pair of $P$, since the block counts of $x+m$ are all even. In the matching determined by $m$, the two pairs crossed by $x$ must sum to $A$. Thus $m$ differs from $x$ in block $A$ only, giving the four squares.

For the end-cube rule $t_xR$ must have $A$ as a block. Consequently $t_m t_x$ must take every pair in $A$ to a mark of $P$. Taking the pair $A_0$ shows $m$ cannot split that pair, since adding it to $m$ would still leave counts $2,2,2$. Orient $m$ to contain $A_0$. Taking instead a pair $p$ crossing $A_0,A_1$ shows $p+x$ must change under $t_m$ because it still has counts $2,2,2$. Thus $p+x+m$ belongs to $P$. It takes two letters of $A$ and even numbers from the other two blocks, so must be an ordinary pair in $A$ or its complement. Hence $m=x$ or $m=y$ as required.


## Replay

Run `python3 -B four_swaps.py` for the formula check with standard Python. It constructs the four stars on each side directly, counts every shared position, checks the separation counts, and compares both assignments on the 124 positions. To compare the resulting coordinate changes with all of the records of the earlier construction, including checking there are no extra shared records, supply its file as `python3 -B four_swaps.py edge_patch.py`.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
