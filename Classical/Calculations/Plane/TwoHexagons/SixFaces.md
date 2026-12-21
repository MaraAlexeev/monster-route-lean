# Six beads from a dodecahedron

[The original game](SixBeads.md) · [Five cubes and their axes](SolidAxes.md) · [Tensor calculation](BoardRoutes.md) · [Code](six_faces.py) · [Output](six_faces.txt)

**The six places in the game are the six pairs of opposite faces.** The overlapping tic-tac-toe boards specify a change of colors at exactly the two ends of a chain. A middle swap therefore commutes with that change. The question for the larger group is whether one can keep these operations consistent when the chain itself changes.

**Next drawing.** [Four marked edges](CubicLift.md) turn those ten board numbers into one rule for every chain. The same note gives a short reason why it cannot extend to the next switch on those positions.

![Six pairs of opposite faces. Two matchings form a hexagon. Cutting BD leaves an interior swap AF disjoint from the two ends.](SixFaces.svg)

## Draw the chain

1. Put a bead on each pair of opposite faces.
2. Turn the dodecahedron halfway around an axis through an edge midpoint. Join the two beads whose faces go to their opposites. Using the faces touching the edge would give a different rule.
3. Of the five inscribed cubes choose three, say $0,1,2$. On each choose the half-turn that exchanges the other two cubes. Draw its link. These three links pair all six beads.
4. Repeat for $0,1,3$ in a second color. The two matchings make a hexagon. Erase the link contributed by cube 2.

In the labeling below the first matching is $AF,CE,BD$ and the second is $BE,AD,CF$. The chain is

$$
D - A - F - C - E - B.
$$

Use the adjacent interchanges, in order, for $a_0,B_0,G,B_1,a_1$ of the [bead game](SixBeads.md#the-game). Colors are numbers modulo three. A common shift of all colors has no effect. The operation derived below subtracts one at $D$ and $B$. It commutes with all three interior interchanges, including $B_0$ at $AF$. These are distinct, nontrivial permutations of 243 colorings.

### Why the links fit

For each opposite pair of faces, five rotations take the first face to the second. Each reverses a face normal and so is a half-turn. All fifteen edge axes are equivalent under rotations. Each therefore gets $6\cdot5/15=2$ beads. The two face normals determine their common perpendicular direction, so a link determines its axis.

Two of the preferred half-turns in one triple multiply to a rotation of order three. On the five cubes their permutations are $(jk)(lm)$ and $(ik)(lm)$. If they shared a bead, that rotation would preserve a pentagonal face, which is impossible. Thus the links form a matching. In the next triple the two retained cubes change their preferred axes and the new cube contributes a new axis. Two perfect matchings with no common edge on six vertices must alternate round a hexagon.

## How the board picks the ends

At each cube number its three axes cyclically using the [tetrahedron rule](SolidAxes.md#on-five-letters). In the triple $ijk$, the preferred axis at $i$ pairs $j$ with $k$. Denote its number by $p_i(jk)$. The triple gives a $3\times3\times3$ board. Mark the nine cells for which the three forward distances from their preferred axes sum to zero modulo three.

Choose one position $x_i$ at each of the five cubes. Look at all ten boards. Record the error in each equation, preferred sum minus chosen sum. Write it on the edge $ij$ **opposite** that board, using the fact that complementary pairs name the same axis. Thus

$$
h_{ij}(x)=\sum_{k\notin\{i,j\}}\big(p_k(ij)-x_k\big).
$$

At each of five dots the four incident entries sum to zero. Fix $i,k$ and let the other endpoint $j$ vary. The preferred positions at $k$ are $0,1,2$, and $x_k$ occurs three times. Call any such edge labeling balanced. The [overlap calculation](BoardRoutes.md) derives the same condition by summing products of three boards.

Here is the link to the solid. Each vertex lies on two cubes, say $i,j$. Its opposite gives the same label $ij$. Of the six face pairs, three touch that vertex pair. Given bead colors $y$, put

$$
H_{ij}(y)=\sum_{\text{three missing }ij}y_P-\sum_{\text{three touching }ij}y_P.
$$

Each face contains one diagonal of each cube. Thus it touches two of the four labels at each dot and misses two. This makes $H$ balanced as well.

**Every balanced labeling determines exactly one bead word.** The five balance equations are independent. A dependence would assign opposite coefficients to the ends of every edge, impossible on a triangle except with zero coefficients. That leaves five dimensions, just as for six colors modulo a common shift. For injectivity, read the table by vertex label. The ten labels give all ten divisions of the six beads into two triples once, up to exchange of sides. If all the differences vanish, exchange one bead on each side. Subtraction gives twice the difference of the exchanged colors, so the colors are equal.

| Bead | Vertex pairs touching its faces | Five positions missing every board, with $x_4=0$ |
|:---:|:---|:---:|
| A | 01 02 13 24 34 | 02220 |
| B | 01 03 14 23 24 | 22100 |
| C | 01 04 12 23 34 | 01010 |
| D | 02 03 12 14 34 | 11200 |
| E | 02 04 13 14 23 | 10110 |
| F | 03 04 12 13 24 | 20020 |

To make the table, draw the five diagonals on a pentagonal face and name each by its cube. At each corner write the names of the two diagonals meeting there. The [replay](six_faces.py) obtains the rows from the coordinates of the solid.

### Read off the move

Take the first axes in the [published order](FiveSolids.md#from-cubes-to-letters). That means the preferred axes of $012$ at the two retained cubes, and the axis pairing $01$ at each of the other three. These are $x=00000$. The ten board offsets $h(0)$ are zero except for

$$
h_{04}=h_{13}=1,\qquad h_{03}=h_{14}=-1.
$$

In the table, $B$ and $D$ both miss $04,13$, both touch $03,14$, and split every other label. Subtracting one at these two beads gives exactly those ten differences. By injectivity **it is the only color change with those differences**. The two faces in question are precisely the two ends of the chain. One can read the links directly from the table by applying the preferred double transposition of cube names to the five entries of each row and keeping the invariant rows.

The same calculation works in any order of the five cubes. Even permutations transport the cycles. They suffice because the two unused cubes can be exchanged without changing the indicated preferred axes. For a direct check, the [replay](six_faces.txt) runs all 120 orders using the original orientation and changing the reference axes with the triple.

### Recover the six beads without starting with the solid

The quantity

$$
h_{02}+h_{13}-h_{01}-h_{23}
$$

is the sum of the six bead colors, as one checks on each column of the map $H$. It is one for every $h(x)$ because the $x_i$ cancel. Conversely the 81 choices of $x$ up to common shift give distinct labelings. Subtracting two triple sums that differ in just one place recovers any difference of two positions. Thus these labelings give exactly the words of total one.

Of the 81, exactly **six miss every marked plane**. If no entry of a balanced labeling is zero, then each dot has two positive and two negative edges. The positive ones form a pentagon, and so do the negative ones. There are $4!/2=12$ pentagons on five labeled dots. Complementary choices give opposite totals. The six unit bead words all have total one and no zero entry in their edge labelings, so these exhaust the possibilities. The last column of the table gives their names, computed just from the boards.

There is a little more symmetry here. The affine permutations of the 81 positions preserving the ten tests as an unordered family form **exactly $S_6$**. They must permute the six exceptional positions, and those positions affinely span, since the unit bead words do. Conversely every permutation of the six beads permutes the ten equal-sum tests. This statement allows changes of coordinates that mix slots. Requiring separate axis relabelings gives the smaller [symmetry group of the boards](BoardRoutes.md).

## Where the construction stops

The board equations give a distinguished **increment**. Using addition of that increment for the change of third cube is a choice of local action. We still have to justify that choice on the larger geometry.

There is a quick way to break the most direct proposal. The actual rotation of cubes $(234)$ permutes the six face pairs by $(ABC)(DFE)$. No single transposition commutes with that permutation, since it preserves no two-element subset. Moreover, permuting faces fixes the all-zero coloring, whereas the end change raises the total. Even relabeling all 243 states cannot identify these two actions.

The [larger problem](SixBeads.md#one-remaining-commutation) requires the two full groups to act on a common space with consistent names for the shared switches. The [sign test](BeadSignTest.md) rules out a candidate that passed every pairwise comparison. The [replacement](BeadTensorTest.md) still needs a simultaneous comparison.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
