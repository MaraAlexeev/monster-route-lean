# The sixth tetrahedron

[Five cubes](FiveSolids.md) · [The ten boards](SixFaces.md) · [Why the count is sharp](ThreeRightAngles.md) · [Replay](sixth_axis.py) · [Output](sixth_axis.txt)

**A proposed geometric minimum, for review.** Five tetrahedra give ten ways to choose three. On each triple, turn the three edge pairs together. The same three positions recur on all ten boards. One more tetrahedron records which position we are in. With the drawing rules below, the smallest real space has **196,884 dimensions**. At equality even the inner products of the marked vectors are determined, up to a common scale.

The question separates into two parts. The sixth slot is forced if we want one additive check for even weight. The dimension is forced if we also ask for the row symmetries, one perpendicular triple and a full tetrahedral rotation on a color display. These are additional hypotheses. The calculation gives a particular configuration inside the classical Monster construction. It leaves the action of the other switches open.

## The drawing on five tetrahedra

Start with the [five cubes of the dodecahedron](SolidAxes.md), with one alternate tetrahedron in each so that every corner is used once. A tetrahedron has three pairs of opposite edges. Call them its axes. A half-turn about one of these axes pairs off the other four cube names. At each tetrahedron we can record a blank or one axis. Add identical axes to get a blank, different axes to get the third. The weight of a drawing is the number of occupied places.

For any pair of names $P$, leave those two places blank. At each other place draw the axis that pairs the two names in $P$. Call this drawing $T_P$. For example, on leaving 0 and 1 blank we get

~~~text
             0       1       2       3       4
             ·       ·     01|34   01|24   01|23
~~~

Advance the three axes together once, then again, using the [cyclic orders](FiveSolids.md#from-cubes-to-letters) of the tetrahedra. These are three of the 27 cells on this board. Do this for all ten boards. Allow sums of drawings.

![The three stages on the board omitting 0 and 1. The sixth tetrahedron records the common stage.](SixthAxis.svg)

Read each row as a projected tetrahedron. The four corners are named by the other four cubes, using the shared diagonals. Each bold pair shows the two edges of one axis. The crossing is not a fifth vertex. Reversing the initial choice of tetrahedra exchanges the last two columns.

**The rule.** Put one more tetrahedron beside the five. Label its three axes by the three stages of the turn, starting at zero. On any board, mark the axis corresponding to the stage. Add these marks by the same rule. This makes the total weight even, including after any additions. Up to renaming the axes it is the only additive way to do so with one extra slot.

### Why the rule works

Omit a name $i$ and match the other four in pairs. At each remaining place $j$ draw the axis pairing $i$ with the mate of $j$. There are 15 such drawings. Write $X$ for them together with zero.

* The sum of two different starting drawings $T_P,T_Q$ is one of the 15. For disjoint pairs omit the leftover name and match by $P,Q$. For intersecting pairs omit their common name and match the other two names they use with one another.
* Conversely, each of the 15 has three such expressions. One uses the two matched pairs. The other two use the omitted name with each end of one matched pair. These expressions use six different subscripts out of ten. So any two of the 15 admit expressions with a common term. Cancel it to see that $X$ is closed under addition.
* A simultaneous step permutes these 15. For omitted name 0 the drawings, using the axis names in increasing order of the partner of the least remaining name at each slot, are
  $(0,1,1,3,3)$, $(0,3,2,2,1)$, $(0,2,3,1,2)$.
  The step cycles them, advancing at even slots and going backward at odd slots in this numbering. Renaming the five tetrahedra transports this check to any omission. An odd renaming reverses all five cycles, which gives the same set.

Thus all ten starts differ by elements of $X$, and the same holds at either later stage. All members of $X$ have even weight. Adding one to a start preserves odd weight. Indeed the parity correction on adding two drawings is the number of shared places with distinct axes, modulo two. This is bilinear. It vanishes on two starts since each has odd weight and their sum has even weight. Hence it vanishes between any start and $X$, and likewise at the other stages by rotation.

The three stages on a single board add to zero, and each has odd weight. So the four classes modulo $X$ are distinct. They contain $4\cdot16=64$ drawings in all. Exactly $X$ must have a blank check, proving the rule.

Each of the three odd classes has exactly one drawing blank on any specified pair of places. Two such drawings would differ in at most three places, impossible in $X$. Hence there are precisely 30 drawings of weight three and 18 of weight five. **There are no hidden fourth choices on a board.** After the check is attached the nonzero weights are four and six. Any three of the six slots determine the whole drawing.

## From six tetrahedra to 24 vertices

Here is the classical hexacode construction of the binary Golay code in these labels. Choose a reference vertex in each tetrahedron.

1. For each occupied slot select the edge in the indicated pair that meets the reference vertex. Leave blanks empty.
2. Complement the selection on any even number of whole tetrahedra.
3. Optionally toggle the six reference vertices and then complement one fixed tetrahedron.

Call the resulting subsets **legal**. The first two steps give $64\cdot32$ different subsets. Adding two such selections by symmetric difference can require a complement in a slot with two distinct nonblank axes. The number of these slots is even by the even weights of the two drawings and their sum. Thus they are closed under addition. All sizes are divisible by four. A nonempty selection needs at least four edges or two whole tetrahedra, hence at least eight vertices.

The optional toggle has size eight and meets every earlier subset evenly. It puts odd counts in every tetrahedron. These new sizes are multiples of four and at least six, hence at least eight. We obtain $4,096$ legal sets including the empty set. Any two intersect evenly, by the formula for the size of their symmetric difference. Since $4,096=2^{24/2}$ the binary space is its own orthogonal complement.

| Shape of a legal eight-set | Count |
|---|---:|
| Two full tetrahedra | $15$ |
| Four edges | $45\cdot8=360$ |
| One face and five vertices, one in each other tetrahedron | $64\cdot6=384$ |
| Total | $759$ |

For the last row, each odd drawing allows any odd number of face columns by changing an even number of complements. Exactly six choices have one face.

**Now we can change the tetrahedra.** Two legal eight-sets cannot share five vertices by the minimum size of a difference. Since $759\binom85=\binom{24}5$, any five vertices lie in exactly one. Fix any four vertices. The five eight-sets containing them partition the other twenty vertices into five groups of four. By symmetric difference any two of the resulting six groups form a legal eight-set. Call such a partition a *sextet*. Every four-set belongs to exactly one sextet.

## The shortest rows

At the 24 vertices write integers with common parity $m\in\{0,1\}$. The vertices where the entry is $m+2$ modulo four must be legal. Require the row sum to equal $4m$ modulo eight. Use the shortest nonzero rows, identifying opposite rows. We call the resulting unoriented lines *rays*.

These are the standard Leech lattice rules in integer coordinates. To check the count, write $x=m\mathbf1+2d+4k$ with $d$ a legal indicator. The sum condition is $\sum k_i\equiv m\pmod2$. Expanding gives $\|x\|^2\equiv8m(1+\sum k_i)\equiv0\pmod{16}$. The rows are closed under addition since a low-bit carry toggles all vertices, a legal set. Squared length 16 is impossible. An odd row costs at least 24, a nonempty even second-bit pattern costs at least 32, and a lone 4 violates the sum condition.

| Shape at squared length 32, omitting signs and zeros | Rays |
|---|---:|
| Two 4s | $2\binom{24}{2}=552$ |
| Eight 2s | $759\cdot64=48,576$ |
| One 3 and twenty-three 1s | $24\cdot2^{11}=49,152$ |
| Total | $98,280$ |

The eight signs have even minus parity, up to simultaneous reversal. On an odd row choose any legal $d$ up to complementation. Use signs $(-1)^{d_i}$ except at the 3, where the convention reverses. Every choice meets the sum test.

## The two moves and one right-angle test

On a separate drawing of the sixth tetrahedron, distinguish the two opposite edges for the starting stage. Color them black or white. The colors agree for an even row and differ for an odd row. Each ray therefore has **two** drawings. Give each drawing a nonzero vector called its mark, with both marks over any ray distinct.

**Change the rows.** Use any sextet. In each block of four subtract half the sum in that block from each of its entries. Then negate one block of your choice. Require an orthogonal map taking the two marks over each ray to the two over its image. Either order is allowed.

**Rotate the display.** The three half-turns act on the two edge colors, keeping the ray label. Ask that they extend to an orthogonal action of all twelve rotations of the tetrahedron. A third-turn may take marks outside the original set. No other relations are assumed between these rotations and the row changes.

**One test.** On two coordinates use the rays $(4,-4)$ and $(4,4)$ with all other entries zero. Require the two marks of the first ray and one of the second to be mutually perpendicular.

Why does a third-turn matter? One half-turn leaves the two edges where they are. The other two swap the colors on an odd row. The three axes must become interchangeable under a third-turn. That costs two new directions for every odd ray.

The [proof of the minimum](ThreeRightAngles.md) shows that these rules force at least

$$
\boxed{98,280+2\cdot49,152+300=196,884}
$$

dimensions, and that equality is possible. A single right-angle test then determines every angle between the marks. The [two-mirror comparison](TwoMirrors.md) now determines the third-turn on the 49,428 common directions under additional overlap conditions. The simultaneous action of changes of tetrahedra remains open.

**A separate test using the original switches.** Without a display tetrahedron, [186 local comparisons](CubeDimension.md) force 196,879 moving dimensions in the indicated range. The [last four](CubeDimension.md#the-last-four-dimensions-from-six-edges) follow using earlier global counts. These are different problems. No inference from the local comparisons to the display rule has been established.

**Scope and sources.** Starting from the five-slot axes we chose synchronous turns, additive even completion, the binary lift and the row conditions. The last two are classical. See the [hexacode and its five-coordinate relative](https://errorcorrectionzoo.org/c/hexacode), [Leech lattice coordinates](https://mathworld.wolfram.com/LeechLattice.html) and [Seysen’s construction](https://arxiv.org/abs/2002.10921). We make no priority claim. The proof uses neither a Monster character table nor its existence. For a control, take the [2,184-position local game](CubicLift.md). Even its 728-dimensional complex action on one color frequency suffices for the local chains. If a move takes $(w,t)$ to $(gw,t+P(w))$, act by $e_w\mapsto\omega^{P(w)} e_{gw}$ with $\omega$ a primitive cube root of unity. Both the permutation and the shift are recovered from this matrix. This action cannot realize the entire switch presentation. Local bead comparisons alone have much smaller solutions.

Run `python3 -B sixth_axis.py` with NumPy to check the drawings and the two orbit calculations. The [transcript](sixth_axis.txt) records the finite checks.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
