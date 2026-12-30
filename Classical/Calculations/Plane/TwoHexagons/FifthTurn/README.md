# Why five turns can leave one swap

[Try the beads](https://maraalexeev.github.io/monster-route-lean/#fifth-turn) · [Two ways to test the fold](Alignment.md) · [A central edge](Edge.md) · [Counterexample](Counterexample.md) · [Earlier marking problem](../Spokes/README.md)

**[Four dots and the two orders](Cancellation.md)** replaces the final ten comparisons with geometric arguments and local checks. See the [four-color board](Crossed.md), [point and plane proof](Wedge.md), [boundary](Rectangles.md), and the [classification of sign choices](Joint.md).

**[A rook board and two tetrahedra](TwoDrawings.md)** recover every entry of the 24-card translation from two horizontal readings, conditional on commutation. The [forward proof](Forward.md) reduces the last comparison to ten short inputs with local checks. It includes a [reflection argument](EightCards.md), a [Fourier calculation](DoublyOdd.md), and a counterexample obtained by changing the signs at the blank card.

**[Three strings on one space](FromThreeStrings.md)** starts with the nine-point plane and constructs a nonabelian action. [One point](OnePoint.md) gives the local argument. [The small cube](Latin.md) fails at the next point. Run [the action](ThreeStringAction.py) with `--full` for the standalone verification.

**[Two turns recover all eighteen switches](TwoTurns.md)** by changing from line pairs to point pairs. [One split](OneSplit.md) explains the obstruction to staying with line pairs. The [17-press argument](Economy.md) distinguishes the crossing from a rigid rotation. [Three strings](ThreeStrings.md) records the original criterion.

**[Three pairs force a fifth turn](ThreePairs.md)** derives the partial return using a rule about faces and a rule about the two original pairings. [The switch calculation](ShortTests.md) connects the pairings to the old lines. [The cube](SquareFlip.md) describes the same change by reversing four arrows.

**[Four octahedra and one surviving swap](Overlaps.md)** lets each drawing choose any side permutation. Under two overlap tests, a single stationary side anywhere selects the face turn up to reversal. [Half the edges and one triangle](Cuboctahedron.md) gives a separate proof on one octahedron.

**[Follow-up · The octahedron](Octahedron.md)** gives a direct construction from a triangular face. [Seven point switches](Seven.md) recognize the same movement under a different assumption.

**The short answer.** Five turns restore the five pairs in the middle of a string. The two ends change places each time. After an odd number of turns they are still exchanged. Why should the ends move, and why should the pairs return right side up?

We found two rules that do this. The first fits on a sheet of paper. The second uses the tetrahedra and the existing Monster model. Both are proposed arguments for review. Neither rule has been derived from incidence alone.

## Draw twelve beads

Open the twelve-switch ring at S. Put each remaining letter between two beads. Pressing that switch exchanges those neighbors. The switches G, F, T, J, and L mark the five inside pairs.

~~~text
 1    2    3    4    5    6    7    8    9   10   11   12
   v    G    B    F    u    T    A    J    w    L    C
     (2    3)  (4    5)  (6    7)  (8    9) (10   11)
~~~

The [earlier calculation on fourteen switches](../OneComparison.md#what-the-calculation-proves) identifies S with the swap of beads 1 and 12. That identification uses the extra comparison in the project. The bead argument below uses just the open path until the very last identification.

**Cycle the five pairs, move every bead, and use as few adjacent swaps as possible.** Every shortest solution takes 37 swaps. Every one has fifth power S.

## Count crossings

The only beads outside the five pairs are 1 and 12. They have to trade places. Each crosses all ten inner beads, and they cross each other once. That costs at least 21 swaps.

A five-cycle of pairs needs at least four crossings of pairs. Indeed sorting a single cycle into five fixed positions needs at least four transpositions, since each changes the cycle count by one. A pair crossing another pair costs four bead crossings. The total is at least

$$
21+4\cdot4=37.
$$

Any reversal inside a pair costs an extra crossing. The following solution attains 37 without pressing S. Read the switches from left to right.

~~~text
vGBFuTAJwLC   GvBG FBuF TuAT JAwJ   LwJATuFBGv
~~~

Sweep bead 1 to the right end. Slide the first inside pair past the other four pairs. Bring bead 12 to the left end. The resulting order is

~~~text
12    4 5    6 7    8 9    10 11    2 3    1
~~~

Thus every shortest solution keeps the order within each pair. Five repetitions restore all ten inner beads and exchange the ends. The minimum is for this eleven-letter path and this bead action only.

## Replace the two choices by local tests

**How to involve the ends.** For the displayed rotation, transport the last edge C by one turn. It must meet the first edge v in exactly one bead. This is the three-step braid relation between the transported C and v. In fact bead 11 travels to the fourth pair, well away from beads 1 and 2. Thus the two edges meet exactly when bead 12 goes to position 1.

More generally, write $x^g=g^{-1}xg$ for a transported switch in right-action notation. If $L^g\ne G$, require $(C^g v)^3=1$. The same argument applies. If $L^g=G$, use the reflected test $(v^g C)^3=1$. A five-cycle cannot take G straight back to L.

**How to keep the pairs straight without minimizing length.** Join the ten inner beads into a decagon, keeping their order. Its edges alternate between five pairs and five gaps. In addition to cycling the pairs, require that the five gap edges go to gap edges. The movement now preserves the decagon. A reflection cannot cycle five pairs. The only possibilities are the four rotations by a nonzero even number of places. All four restore the ten beads after five turns. The extra gap between 11 and 2 is a choice of geometry.

## Try to break it

Drop the meeting at the ends. The following 16 switches give exactly the same movement on the ten inside beads, and five turns do nothing.

~~~text
BGFB uFTu ATJA wJLw
~~~

Keep the meeting, but allow an extra reversal of one inner pair per turn. After five turns **every** inner pair has reversed. The two ends are exchanged too. The result is six swaps instead of one.

There are $24\cdot 32\cdot 2=1{,}536$ ways to cycle the five pairs, allowing either order in each pair and either option at the ends. The [elementary replay](Beads.py) checks them all. There are eight shortest solutions with the closing condition, and all eight have the same fifth power.

## Does this explain the earlier turn?

The [alignment calculation](Alignment.md) exhibits a single change of coordinates carrying the 16-swap word to the earlier plain turn $R^6$, the 37-swap word to $R$, and the end swap to S. These are exact equalities after conjugation in the existing model. The chart change need not preserve the other individual letters.

There is a second route to the same answer. Fix the calibrated exchange and fold. Demand that the trial turn suffice to determine the fold **in every compatible alignment** of this path with the tetrahedra. Two explicit alignments already force the fifth power to be S. [An edge of the central tetrahedron](Edge.md) explains why they give different information.

[Changing the exchange](Counterexample.md) defeats a stronger claim. There is a pair that determines the fold even though the turn has fifth power one. The open problem is to justify the closing rule, or the need to work in every alignment, directly from the plane.

## Replay

~~~sh
python3 -B Beads.py
python3 -B Alignment.py
python3 -B Counterexample.py
~~~

The first script uses standard Python 3.10 or later. The other two use the existing [named model](../Spokes/Named.py) with Python 3.12, mmgroup 1.0.8, and NumPy 2.3.5. They check the group computations, not the universal statements about an unknown orthogonal fold. Those are arguments on paper.

[Bead transcript](Beads.txt) · [Alignment transcript](Alignment.txt) · [Exchange transcript](Counterexample.txt)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
