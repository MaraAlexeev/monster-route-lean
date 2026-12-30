# One edge, one face, and a fifth turn

[Try all eight faces](https://maraalexeev.github.io/monster-route-lean/#octahedron-turn) · [The seven-point proof](Seven.md) · [Checks](Octahedron.py) · [Transcript](Octahedron.txt)

**[Why this turn?](Overlaps.md)** Two tests on neighboring drawings and one partial return select the face construction. [A second test](Cuboctahedron.md) uses triangles of edge midpoints.

**The construction.** Draw a hexagon. Join alternate vertices to make two triangles. Mark a side S of the hexagon and choose either triangular face of the resulting octahedron containing S. Open a string of twelve beads at S. Cut at the three corners of the face, then **reverse the order of the four pieces, keeping each piece intact**.

Repeat the same turn at the same cut positions five times. Only the ends are exchanged. Choosing the other face gives the inverse turn. Neither the number five nor a minimum number of swaps enters the instructions.

![A hexagon with two inscribed triangles. The face vBC cuts the string into blocks of one, two, eight, and one bead. Reversing the block order carries the pair 2 and 3 to the last inside position.](Octahedron.svg)

This is a proposed geometric construction for review. The permutation argument is elementary. The identification of the end swap with the omitted switch S uses the [earlier ring relation](../OneComparison.md#what-the-calculation-proves). We have a way to **construct** the desired turn. We do not know why the abstract switch relations should require this recipe.

## Where the octahedron comes from

The six points, in cyclic order, are $v,B,u,A,w,C$. The six sides are $G,F,T,J,L,S$. In the [fourteen-switch drawing](../OneComparison.md) the old line $m$ contains $A,B,C$ and $n$ contains $u,v,w$. Join two points when one of these eight lines contains both. The only missing edges are $vA,Bw,uC$. That is the graph of an octahedron. Crossings inside the hexagon are not vertices. Each face chooses one vertex from each opposite pair.

Put a bead at **each end of each side**. Two beads at the same vertex belong to different sides. Opening at S leaves its two beads at the ends. The letters in the gaps name adjacent swaps.

~~~text
    1   2   3   4   5   6   7   8   9  10  11  12
      v   G   B   F   u   T   A   J   w   L   C
~~~

There are two faces on S. The third vertex is either $B$ or $w$. Choose $B$. Cut at the gaps $v,B,C$.

~~~text
 1 | 2 3 | 4 5 6 7 8 9 10 11 | 12
12 | 4 5 6 7 8 9 10 11 | 2 3 |  1
~~~

The pair $2,3$ goes to the last inside position. The other four advance one place. No pair reverses. Each singleton goes to the other end. After five turns the pairs are home and the singletons are still exchanged. Cutting at $v,w,C$ instead moves the last pair to the front.

Only the original switches are needed. Reverse each piece, then reverse the whole string. In each stage swap neighbors in the same piece whenever they are still in their initial order for that stage. Each swap adds one inversion, and the only terminal order is the reverse. The [earlier 37-swap expression](README.md#count-crossings) gives the same permutation for $v,B,C$. In the established Monster model a [checked change of coordinates](Alignment.md) takes that permutation to the earlier 31-letter turn and fixes S.

## Why these two faces?

**Theorem.** Choose any of the eight faces and perform the same operation. The following tests are equivalent.

1. The face contains S.
2. The two beads of S finish together on some side.
3. All six pairs finish as pairs.
4. Each bead travels one edge of the octahedron.

The last test compares the vertex at the start with the vertex at the finish. Staying at a vertex or landing on its opposite fails. It says nothing about how many adjacent swaps implement the turn.

**Proof.** Write the first and last cut positions as $a<c$, counting the beads to the left. These positions are odd. The two ends land at $13-a$ and $12-c$, at least three places apart. The only pair that far apart in the opened string is S itself. Thus the ends can land together only at $1,12$, forcing cuts at $v,C$. Conversely either incident face preserves all pairs as above.

For the travel test, reflect the string if necessary so the face contains $B$ rather than $w$. The four remaining possibilities are small enough to draw.

| Face | Piece lengths | Witness |
|---|---|---|
| $vBC$ | 1, 2, 8, 1 | All twelve travel one edge |
| $vBu$ | 1, 2, 2, 7 | Bead 7 goes to position 2, from $A$ to its opposite $v$ |
| $BAC$ | 3, 4, 4, 1 | Bead 8 goes to position 2, again from $A$ to $v$ |
| $BuA$ | 3, 2, 2, 5 | Bead 6 stays put |

In the first row, four pairs move to neighboring sides and the pair on G moves from $v,B$ to $w,C$ along the two inscribed triangles. The ends travel along S. This proves the equivalence.

## A second construction without cutting

Suppose only the motion of the sides is specified. Keep S in place and cycle the other five in their order around the rim, skipping S.

$$
G\to L\to J\to T\to F\to G .
$$

**Ask each bead to travel one edge.** There are two ways to put the beads on each destination side. Exactly one works.

* On S, both beads must move, so they exchange.
* For consecutive sides, one matching leaves the common vertex in place. The other moves both beads one edge and keeps their order.
* Across the gap, match $v,B$ to $w,C$. The reversed choice would send $B$ to its opposite $w$. Thus $v$ goes to $w$ and $B$ to $C$.

This gives the very same permutation without minimizing length. It moves the two beads at $v$ to different vertices, $C$ and $w$. It is a permutation of incidences, not a symmetry of the solid.

## A reason to ask for one edge

Hide one of the six sides. At a bead, inspect the pair of opposite vertices containing its vertex. Report which of the two belongs to the hidden side, or report neither. **Can you name the hidden side after two readings, one before the turn and one after, whichever bead you follow?**

In the plane the three opposite pairs lie on $Q,P,R$ through the [eighteenth point](../Switches.md#the-drawing-and-the-matrices) $e$. Label an answer by the row $m$ or $n$ of the reported point. A dash means neither.

| Hidden side | Q, $vA$ | P, $Bw$ | R, $uC$ |
|---|---|---|---|
| G | $n$ | $m$ | — |
| F | — | $m$ | $n$ |
| T | $m$ | — | $n$ |
| J | $m$ | $n$ | — |
| L | — | $n$ | $m$ |
| S | $n$ | — | $m$ |

The rows are the six permutations of three symbols. Any two different columns determine the row. One column twice leaves two possibilities. Thus the one-edge test is exactly the requirement that **every bead can identify the hidden side in the minimum two readings**. This gives the rule an independent purpose. It remains a choice of problem.

## Where it breaks

**Keep the five-cycle but allow a different order.** Label opposite vertices alike, so the colors round the hexagon read $0,1,2,0,1,2$. Each side carries consecutive colors. For any destination side, the unique way to change both colors keeps the order for different color sets and reverses it for equal sets. In particular S always reverses. A moving pair reverses exactly when sent to the antipodal side.

In the cycle $G\to F\to T\to L\to J\to G$ only $J\to G$ is antipodal. Each moving pair therefore reverses once in five steps. All six pairs exchange their beads. This is a counterexample to the one-edge test for an arbitrary order.

Among the 24 directed cycles on the five sides, eight use zero antipodal jumps, eight use one, and eight use two. Indeed the only possible antipodal adjacencies are $G,J$ and $F,L$. Each occurs in 12 cycles, and treating both as blocks gives $2!\cdot2^2=8$ cycles containing both.

**A local repair if no order is specified.** Require the edge traveled by each bead to lie in a triangular face containing its old side or its new side. For jumps of one or two positions this follows from the triangles on three consecutive vertices. For an antipodal jump, the new vertex is opposite the old partner, and the new partner is opposite the old vertex. Neither face is possible. Thus this version admits eight cycles and all eight give S after five turns.

**Drop the movement rule altogether.** The shorter [plain turn](README.md#try-to-break-it) gives the same side cycle with both ends fixed. Even in the full switch model this alternative exists. All 64 bead choices for the specified cycle are actual words. Their existence does not establish which one should be used.

## Scope and checks

Every induced twelve-cycle of the incidence graph of the projective plane of order three has the same octahedron. At each of the six vertices the two side lines contain only its neighbors among the other five selected vertices. The other three vertices occupy just two more lines through the vertex. Two of them must lie on one of those lines. That triple cannot contain consecutive vertices, so it alternates. The two alternating triples give $m,n$.

The three missing joins also recover $e$. Each of the six points outside $m\cup n$ gives a matching by projection between the two triples. Different centers give different matchings, since two corresponding joins determine the center. There are exactly $3!$ matchings. Hence all [468 rings](../../TwoLines/Proof.md#which-rings-have-we-covered) admit this construction. No claim of compatibility between different rings is needed for this count.

[Octahedron.py](Octahedron.py) checks the faces, the readings, all 1,536 movements, the four auxiliary rings used in [Seven.md](Seven.md), and the count in the projective plane. Run it with Python 3.10 or later and assertions enabled. [Expected output](Octahedron.txt).

[What this turn gives in the established Monster model](Alignment.md) · [Open question](../NextStep.md#the-next-experiment)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
