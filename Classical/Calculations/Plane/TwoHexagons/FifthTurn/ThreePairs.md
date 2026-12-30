# Three pairs force a fifth turn

[Try all eight choices](https://maraalexeev.github.io/monster-route-lean/#three-pairs) · [Why the rows represent old switches](ShortTests.md) · [The cube](SquareFlip.md) · [Check](ThreePairs.py) · [Output](ThreePairs.txt)

**A proposed hand proof.** Move the beads along triangular faces and carry one of the two natural pairings of the sides to the other. There are only two possibilities. Either the hexagon rotates rigidly by one place, or five steps leave exactly one pair of beads reversed. Neither rule names the number five, a stationary side, or a returning corner. The argument fits on one hexagon. The question of why the original switch system should impose the rules is open.

## The drawing and the two rules

Draw a hexagon with corners numbered $0$ through $5$ clockwise. Number each side by its starting corner. Join alternate corners to make two triangles. These twelve edges form an octahedron. Six of its eight triangular faces run around the middle, each with three consecutive corners.

Put a bead at each end of each rim side. A turn permutes the six sides and takes both beads of a side to the new side, in either order. A corner has two beads belonging to different sides.

**Move along a face.** The two beads starting at a corner must move to one or both of the other corners of a single middle face containing it. The face can vary from corner to corner.

**Carry one pairing to the other.** Pair the sides at the three alternate corners, then at the other three. This gives two rows of pairs.

~~~text
M     01    23    45
N     12    34    50
~~~

Require the turn to take one row to the other. The pairs are unordered. To distinguish a new operation from a rigid rotation, ask whether applying the turn again gives a third pairing. Under the face rule we will see that every nonrigid solution does this.

![The three source pairs and their forward destinations. In the last pair, side 4 jumps to 0 and side 5 stays in place.](ThreePairs.svg)

## Why just one pair crosses

Renumber so $M$ goes to $N$. Call each pair in $M$ a block.

**1. All three blocks advance together.** Look at block $01$, whose sides meet at corner 1. It cannot go to $34$. Its beads from corner 1 would have to reach corners 3 and 5, since corner 4 is opposite 1. The three corners $1,3,5$ make one of the old triangles, outside the six middle faces. Thus $01$ goes forward to $12$ or backward to $50$. The same argument applies around the rim. Once one block goes forward, the next cannot go backward into the same place. So all three go the same way. Reflect the drawing if necessary to make it forward.

**2. Within a block there are just two choices.** For $01$ going to $12$ they are

| Choice | Side 0 goes to | Side 1 goes to | What the beads do |
|---|---:|---:|---|
| Straight | 1 | 2 | Both sides keep their order. Reversing either would leave a bead where it started. |
| Crossed | 2 | 1 | Side 0 keeps its order, since reversal would send corner 0 to its opposite 3. Side 1 stays in place and its beads exchange ends. |

**3. No crossing gives a rigid rotation.** All six sides advance by one place and the turn takes $N$ straight back to $M$. Any other solution has at least one crossing.

**4. There cannot be two.** Any two of the three blocks are neighbors. If $01$ and $23$ both cross, the two beads at their boundary, corner 2, travel to corners 1 and 4. These are opposite. No face contains both.

This leaves exactly one crossing for any nonrigid turn. For existence, cross just $45$. The destinations of sides $0,1,2,3,4,5$ are then $1,2,3,4,0,5$. The beads at corners $1,2,3$ move together one place. At $4,5,0$ their destinations are respectively $\{5,0\},\{4,0\},\{5,1\}$. Each meets the face rule. The next pairing after $N$ is $23,40,51$, which is new.

**Five sides cycle in order and keep their beads in order. The remaining side stays in place and exchanges its beads at every step.** At the first return of all the sides, precisely the two corners of that side have changed. The other four have their original beads. There are twelve nonrigid turns, one for each choice of stationary side and direction, alongside the two rotations.

## How four drawings agree

Here we use the [shared paths](Overlaps.md#how-to-compare-drawings) of the earlier problem. No enumeration of the 786 arrangements is needed. Use the face and row rules in each drawing. Allow the rotation anywhere. At every corner follow the beads once and again one step before the sides return. For a rotation these observations are the two neighboring corners, in either order. For a nonrigid turn follow the beads once and four times. These two swaps are disjoint. Away from the stationary side the two observations use disjoint sides. At its endpoints they use opposite beads on that side, and different moving sides.

![Four octahedra with the common rim side Cv marked S.](FourRings.svg)

For neighboring drawings ask for at least one common observation at each named corner. A common observation is a swap whose two positions lie on one shared path and coincide there. This is a purely geometric rule. Its interpretation as equality in the switch group uses the earlier ring calculation.

**One endpoint determines the oriented side.** In a single drawing name the fixed side $S=Cv$ temporarily, and read in the direction of motion. The corner and side letters in the twelve gaps alternate.

~~~text
corners       v   B   u   A   w   C
sides           G   F   T   J   L   S
~~~

Name any observed swap by the shortest interval of gaps between its bead positions, read either way. For example, $SvGB$ names the exchange of the two positions at the ends of that interval. Reading off the one crossing above gives

| Corner | Once | Four times |
|---|---|---|
| $v$ | $SvGB$ | $LCS$ |
| $B$ | $u$ | $CSv$ |
| $u$ | $A$ | $B$ |
| $A$ | $w$ | $u$ |
| $w$ | $CSv$ | $A$ |
| $C$ | $vG$ | $wLC$ |

Only $v$ has an observation containing two side letters, and both its observations do. A rotation has none, so it cannot be a neighbor of this drawing. A shared path has five gaps, so a shared swap determines the same short interval in both drawings. Agreement at $v$ therefore forces the neighbor to single out the same endpoint. It also determines the side. In $SvGB$ the only side at an end of the interval is S. In $LCS$ only S touches the input $v$. The endpoint and side together determine the direction.

Propagate along the four comparisons. The only rim side in all four drawings is the original $Cv$, so the temporary name S was forced. Both directions work. For the top row in the picture, in point order $v,B,u,A,w,C$, common intervals are

~~~text
forward       SvGB   CSv   A   u   A   vG
backward      vGB    CSv   A   u   A   SvG
~~~

Interchanging $A,B$ proves the bottom comparison. Reading from $C$ backwards and interchanging the roles of the two triples proves the vertical comparisons.

Consequently **one nonrigid turn anywhere forces all four**. Otherwise each ring rotates one place in either direction. All $2^4=16$ choices work because neighboring drawings share at least one neighbor at each point. Thus the two rules and agreement leave eighteen arrangements, sixteen rigid and two nonrigid.

## Which assumptions matter?

* A rigid rotation by one place meets the face rule and takes each row back to the other. It restores every corner.
* The side destinations $1,2,5,0,3,4$ with no bead reversals take $M$ to $N$ and then to a new pairing. The sides form a six-cycle. Side 2 goes to side 5, so both its beads travel to opposite corners. Every corner returns after six steps. The face rule is essential to this local argument.

There is a separate result if one keeps all the earlier overlap tests. It suffices then to require continuation to a third pairing in **two neighboring drawings**, with no face rule. That proof uses a [finite check and the original line switches](ShortTests.md#two-neighbors-suffice).

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
