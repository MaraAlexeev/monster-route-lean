# Half the edges and one triangle

[Four overlapping octahedra](Overlaps.md) · [Calculation](Cuboctahedron.py) · [Transcript](Cuboctahedron.txt)

Here is a separate argument on a single octahedron. It assumes a five-cycle and tests how many links survive. The [last section](#three-independent-openings) gives a converse using three openings with no five-cycle assumption.

Draw a hexagon. Put a bead at each end of each side. Two beads meet at each point. Draw a small link between them. There are six links.

Choose a side S to stay in place. Cycle the other five sides in **any** order. Each pair of beads stays together, with either orientation. Carry the links along with the beads. Call the resulting permutation $t$. Use the same rule when the opening moves, by rotating the drawing.

**Two overlap tests determine the turn up to reversal.**

* Compare the original links, the links carried one turn forward, and the links carried one turn backward. Any two drawings must share at least half their links.
* Lay the original links alongside two forward drawings made at neighboring openings. Ask for **one triangle** containing an original link.

The five moving sides must cycle in rim order, skipping S. Their beads keep their order. The beads on S exchange. Consequently the fifth turn exchanges just those two beads. Neither test specifies the distance traveled by a bead.

These are proposed geometric tests. It remains open whether the earlier switch relations require them.

## Why the first test forces a pentagon

Call the original matching $M$. The three comparisons reduce to counting edges in $M$ shared with $tM$ and with $t^2M$, since applying $t$ preserves intersection sizes.

Shrink each side pair to a dot. The original links make a hexagon. Removing S leaves a four-edge path on five dots. The five-cycle on those dots divides the ten possible edges into two orbits, a pentagon and its star. Suppose $x$ path edges belong to one orbit and $4-x$ to the other.

A pair of edges in one orbit contributes exactly once to the common-edge counts for the first and second powers combined. In a five-cycle, exactly one direction between distinct entries takes one or two steps. The two edges at S contribute one more by the same argument. Restoring the beads can only lose coincidences. Thus

$$
6 \le \binom{x}{2}+\binom{4-x}{2}+1 .
$$

Only $x=0,4$ work. The path lies on a single pentagon, which it determines by joining its ends. The turn shifts that pentagon by one or two steps in either direction.

Of the first two powers, one shifts by two steps up to reversal. No link through S survives that shift. Three internal links remain possible, a path of length two and a separate edge. They cover all five dots. Each link needs the correct bead at both ends. Hence that power preserves the order of the beads on every moving side.

If the power is the square, successive reversals must cancel. The five reversal bits are then all equal. Reversing all five pairs would destroy every internal link on the first step. Thus the turn itself preserves the order on all five moving sides. Four shifts and two choices at S remain.

## Why one triangle decides the rest

Index points cyclically modulo six. Side $i$ has bead $a_i$ at point $i$ and $b_i$ at point $i+1$. The old links are $b_i a_{i+1}$. Choose the sense in which the shift is forward, by $q=1$ or $2$ steps on the pentagon. If necessary reflect the whole drawing and interchange the two neighboring openings.

If the beads on S stay fixed, every link joins an $a$ to a $b$. There is no triangle.

With the ends exchanged, opening at side $i$ gives three new links

$$
a_i a_{i+q+1},\qquad b_i b_{i+q},\qquad b_{i-1} a_{i+1}.
$$

A link from a $b$ to an $a$ advances the index by one or two. A triangle containing an original link must therefore have a same-letter edge whose indices differ by one. This forces $q=1$. Openings $i$ and $i+1$ now give the triangle $b_i,b_{i+1},a_{i+2}$.

Without the triangle there are eight choices. Without comparing forward with backward there are four choices even with the triangle. In particular, advancing by one, reversing only the pair that jumps the opening, and fixing both ends passes the weaker test.

## Where the cuboctahedron comes from

Use the selected forward shift $q=1$. Overlay the six forward redraws. Join alternate points of the original hexagon to form the octahedron. Mark every edge at its midpoint. Assign the twelve beads to twelve midpoints as follows.

* $b_i$ marks the rim edge from $i$ to $i+1$.
* $a_i$ marks the inscribed edge from $i$ back to $i-2$.

The bead labels index the midpoints. The two midpoint labels of a bead pair need not come from a single edge.

![The same 12 midpoint labels joined into eight triangles. Six original links are thick teal.](Midpoints.svg)

The six triangles $b_i,b_{i+1},a_{i+2}$ are exactly the midpoint triangles on the faces $i,i+1,i+2$. The two remaining faces give the even and odd triples of $a$ beads. These eight triangles account for all 24 edges of the overlay. It is the cuboctahedron of the original octahedron. Reflecting the turn reflects the midpoint assignment as well.

## A separate two-opening test

Fix the indicated midpoint assignment and let $U$ be its graph. Write $t_i$ for the same turn opened at $i$. In a [finite check](Cuboctahedron.py) over the original 1,536 choices, just two containments select the forward turn.

$$
t_0 M\subseteq U,\qquad t_0 t_2 M\subseteq U .
$$

Apply the turn opened at 2 first in the second test. The resulting links are precisely the new links made by opposite openings 0 and 3 together. Reflect both the assignment and the choice of second opening to obtain the inverse turn.

The first containment alone leaves eight choices. Even requiring all six forward redraws to cover the exact midpoint graph leaves four. Testing the inverse against the reflected assignment alongside the first containment leaves two. The successful two-turn test does not imply closure under all longer words. In $t_0t_2t_4 M$ two edges leave the graph.

## Three independent openings

Now start with the graph $U$ on the twelve labeled edge midpoints. On each triangular face of the octahedron connect its three midpoints. Two edges merely sharing a vertex do not suffice.

Mark sides $0,2,4$ in three separate copies. At each mark $i$, choose a turn $t_i$ independently. Require that it keep side $i$ in place and move each of the other five sides elsewhere. Allow any matching within every pair. In particular, a two-cycle and a three-cycle are allowed. Use the same initial six links $M$ as before.

**Rule.** At each mark require
$$
t_i M\subseteq U,\qquad t_i(t_{i+2} M)\subseteq U .
$$
The first drawing on the right has its opening two steps ahead. Order matters. This test uses a chosen cyclic orientation, unlike the triangle test.

**Result.** The three independent choices must all advance the five unmarked sides one place in cyclic order, preserve their bead order, and swap the marked ends.

Here is the small finite proof. Subtract the opening index from every label so each mark reads as zero. Encode the six destinations and, after the slash, the six reversal bits in source order. Of $44\cdot64=2{,}816$ choices, 20 satisfy the first containment. Of their 400 ordered pairs, just five satisfy the second. Each arrow lists the normalized choice at $i$ followed by the normalized choice at $i+2$.

~~~text
023154/001101 → 023451/100000
053124/011010 → 023451/100000
023451/100000 → 023451/100000
043512/101001 → 053421/110111
053421/110111 → 023451/100000
~~~

The three arrows have to close up. Only the self-loop can do that. The [enumeration](Cuboctahedron.py) computes the graph from the eight faces and tests the two containments directly. See the [five arrows in the transcript](Cuboctahedron.txt).

This selects the same motion using a different geometric assumption. It would be too strong to demand that every sequence preserve the midpoint graph. Already three successive openings in the displayed order fail.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
