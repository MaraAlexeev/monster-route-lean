# Four octahedra and one surviving swap

[Try the three returns](https://maraalexeev.github.io/monster-route-lean/#four-rings) · [Exact calculation](Overlaps.py) · [Output](Overlaps.txt) · [The face construction](Octahedron.md) · [A separate triangle proof](Cuboctahedron.md)

**Follow-up.** [Three pairs](ThreePairs.md) gives a hand proof under two first-step rules. [Two neighbors](ShortTests.md) gives a finite criterion involving the original line switches.

**Proposed finite theorem for review.** On a hexagon, put two beads on each side, one at each end. A turn permutes the six sides, taking each pair of beads with it. Any pair may reverse. Wait until all the sides are back in place. Which corners have their original two beads?

For the four drawings below, two local tests give a sharp alternative. If **even one drawing restores some corners but not all**, every drawing has the same answer. Five sides cycle in order. The sixth stays in place and its two beads trade ends. The only choice is to reverse all four turns together.

The two tests alone allow 786 arrangements. Exactly two give a partial return. Equivalently, one can ask that **some side in some drawing stay in place on the very first step**. The equivalence holds among arrangements passing the tests. Neither version names that side, a direction, a triangular face, or a period.

## The drawing

![Four hexagons, each with its two inscribed triangles. Exchange u and w across a row, and A and B down a column. The common rim side S joins C and v.](FourRings.svg)

Read clockwise from $v$. The faint triangles join the triples $A,B,C$ and $u,v,w$. They and the rim are the edges of an octahedron. Only the six dots count as points. In the [original array of joins](../Completion.md#1-the-rules), the four rims have the following names. A side joins the point above it to the next one, cyclically.

~~~text
        v B u A w C              v B w A u C
        G F T J L S              G P J T R S

        v A u B w C              v A w B u C
        Q T F P L S              Q J P F R S
~~~

The four drawings have exactly one rim side in common, $S=Cv$. We color it to show the conclusion. **The search allows it to move.** Each drawing has its own $6!\,2^6=46{,}080$ possible turns.

## Two tests

A point switch exchanges the two beads meeting there. Follow those two beads, keeping track of the swap of their current positions. Make two observations, each starting from the original arrangement.

* Turn once.
* Turn forward until the sides first perform the inverse of their one-step movement. For side period $d>1$ this takes $d-1$ steps. For period one use one step. Only the sides set the clock, so the beads need not perform the inverse movement.

**Disjointness.** At every point, the two recorded swaps must use four different positions. Equivalently the two switches are distinct and commute.

**Agreement.** Compare horizontal and vertical neighbors in the picture. For each named point, the two drawings must have at least one recorded swap in common. Either observation may match either observation. The choice may depend on the point.

The following rule makes “in common” precise with just two strings. In group language it compares the actual conjugates $p^t,p^{t^k}$, where $p^t=t^{-1}pt$ and $k$ is the second observation time.

## How to compare drawings

For the top two drawings, place the ten common switches in the gaps of two strings. Give the twelve positions common names.

~~~text
    0 — C — 1 — S — 2 — v — 3 — G — 4 — B — 5
    6 — u — 7 — T — 8 — A — 9 — J — 10 — w — 11
~~~

The first drawing closes the strings with $F=(5,6)$ and $L=(11,0)$. The second reverses the lower string and closes with $P=(5,11)$ and $R=(6,0)$.

**A match is the same pair of positions on a single string.** A swap across the two strings never matches. For the lower horizontal comparison interchange $A,B$. For a vertical comparison start at $C$ and read backwards, interchanging the roles of the two triples.

For a purely geometric calculation take this as the matching rule. Here is its justification for switches. Work in a nonabelian realization of the [seventeen starting switches](../Completion.md#1-the-rules) with the line comparison. The [earlier ring calculation](../OneComparison.md#what-the-calculation-proves) and relabeling give the twelve-position description in each ring. Each copy of the symmetric group on twelve letters acts faithfully. Otherwise its image would be abelian, collapsing an adjacent pair, hence the entire connected diagram by the braid and commutation relations. Indeed, when two neighbors coincide, a further neighbor braids with one and commutes with the other, forcing equality again.

The common paths generate the two independent symmetric groups on the strings. Their swaps agree literally. Suppose a cross-string swap of the first ring were also a cross-string swap of the second. Conjugating by the common paths, arrange that the first is $F$. In the second ring it would have to commute with **all six** side swaps, since $F$ is a line switch. A transposition commuting with a partition into six disjoint transpositions has to be one of those six. But $F$ differs from each of those lines, as the endpoints among the six old points distinguish them by braiding. This rules out a common cross-string swap. A within-string swap cannot equal a cross-string swap by faithfulness in the latter ring.

## What forces the fifth turn

Here is the complete two-drawing count. The rows refer to the first drawing, and the pairs are ordered.

| Corners with both beads restored | Compatible pairs |
|---|---:|
| None | 50 |
| Four | 24 |
| All six | 280 |

The middle row is also exactly the list with any stationary side. Each pair fixes the same single side in both drawings, one of $G,S,T,J$. In each drawing the remaining five sides cycle. When they come home, only the stationary pair is reversed. These facts are outputs of the finite check below.

**The stationary side propagates.** If one drawing gives a partial return, its neighbor must do so with the same stationary side. Repeat along the square. Only $S$ belongs to all four rims.

**Why the ends have to move.** At either endpoint of a stationary side both observations use one bead position on that side. They must use opposite positions. Hence its ends exchange at step one, and the second observation takes an even number of steps. This rules out every even period. Period one fails disjointness, leaving three or five on the other sides. The overlap count eliminates three.

**Why the inner reversals disappear.** Number the five moving slots $0,1,2,3,4$ in displayed order. For fixed $S$, the six possible pairs are short enough to list. Each entry gives the source slots whose pairs reverse. In all rows the stationary pair also reverses.

| Step on the five slots | First drawing | Neighbor across the row |
|---|---|---|
| $+1$ | none | none |
| $+1$ | 1, 2 | 2, 3 |
| $+1$ | 2, 3 | 1, 2 |
| $-1$ | none | none |
| $-1$ | 2, 3 | 3, 4 |
| $-1$ | 3, 4 | 2, 3 |

Two drawings already give the right fifth power, since the moving pairs pass through an even number of reversals. But four rows of the table still allow the wrong intermediate motions.

Read each drawing from the other end for a vertical comparison. Slot $i$ becomes $4-i$, the step changes sign, and each reversal remains a reversal. Every exceptional $+1$ row contains a drawing with reversals at $2,3$. These become $1,2$, forbidden for $-1$. Every exceptional $-1$ row contains $3,4$, which become $0,1$, forbidden for $+1$. Thus the extra rows cannot extend. The two remaining rows require the same direction from both neighbors. Either direction works throughout.

In particular the turns coincide with the [two face cuts](Octahedron.md). The fifth power is the original swap $S$ in every drawing. For example, with step $-1$, the two observations at $A$ are the original switches $u,w$ in the top left and $w,u$ in the top right. The common observation at $v$ is the fourth one, the swap $(2,5)$ on the upper string.

## Replaying the finite part

Run `python3 -B Overlaps.py` with Python 3.10 or later and assertions enabled. The [script](Overlaps.py) uses only the standard library. The [output](Overlaps.txt) includes the six rows above. The first six digits give the destinations of sides numbered from zero. After the slash, bit $i$ records whether the pair leaving side $i$ reverses.

1. Generate all side permutations and all sixty-four ways to match the bead pairs. For each turn compute the two observations. Disjointness leaves 5,880 turns per ring.
2. Drop observations crossing strings. Reject a turn if any point is now blank. There are 724 remaining in each drawing. Compare these lists, requiring a common entry at each point. This gives 354 ordered pairs.
3. At the first positive side return, mark every side whose two beads have exchanged. A corner is restored precisely when neither adjacent side is marked. Classify the 354 pairs by this count, and check the stationary sides and the six rows.
4. Independently of the stationary-side restriction, join the horizontal pairs to their possible vertical neighbors by reversing the reading order. Check the fourth edge of each square.

| Side cycles in each drawing | Labeled squares | Possible numbers of restored corners in a drawing |
|---|---:|---|
| Two triples | 512 | 0 or 6 |
| Six together | 256 | 6 |
| Two and four | 16 | 6 |
| One and five | 2 | 4 |

## A pencil test for the whole square

There is a way to make the comparison without numbering either shared path. For each observation, circle the corners and the shared rim sides that touch **exactly one** of its two bead positions. Two hits at a corner cancel. Replace equality of swaps in the agreement test by equality of these marks. Keep the same disjointness test.

Why can we trust this weaker comparison? A genuine match always gives the same marks, since each mark detects a swap that shares one position with the recorded swap. Across just one adjacency the converse fails. The mark test admits 494 pairs, compared with 354 for exact agreement.

Now enforce all four adjacencies. An [independent enumeration](Parity.py) builds all four comparisons directly from the point names. It gives [786 squares](Parity.txt). The exact list is contained in this list and has the same size. **Every extra possibility from the weaker comparison disappears on completing the square.** Thus even the elementary pencil test gives the same two solutions under partial return. This last argument concerns the complete square, not the intermediate two-drawing counts.

## What the result leaves open

**A counterexample to compatibility alone.** Rotate every rim one place with every pair in order. The first and last observations are the two neighboring point switches. Each pair of drawings has at least one common neighbor at each point. All six corners come back. There are also squares where no corner comes back in any drawing.

**A counterexample to a one-corner shortcut.** In the top left take step $-1$ and reverse $F$ as well as $S$. In the top right use the ordinary $-1$ solution. At $v$ the first and fourth observations in both drawings are unchanged, since the moving bead travels from $G$ through $L,J,T$ to $F$ and has yet to leave $F$. The fifth step now reverses every pair in the first drawing. This wrong turn passes disjointness throughout but has no compatible neighbor.

The proof selects a local turn under stated tests. It does not derive those tests from incidence, rule out total return or total disruption by the original relations, or construct a nonabelian realization of the full presentation. The [next question](../NextStep.md#the-next-experiment) is why the old line switches should require a turn that reaches a third pairing.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
