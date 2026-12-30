# A pentagon and one swap

[Try the drawing](https://maraalexeev.github.io/monster-route-lean/#pentagon-swap) · [Minimum and two arrangements](Minimum.md) · [Proof for the fold](Proof.md) · [Earlier pentagons](Pins.md) · [Replay](Check.py)

**[Follow-up · One shared marking or all 64](../Spokes/README.md).** Both arrangements occur among words in the same eighteen switches in the existing model. The mismatch generates every translation, and a five-move replacement gives a common marking.

**Proposed classical result for review.** Draw six tetrahedra, five at the corners of a pentagon and one in the middle. Turn the rim one step. Exchange the middle with one corner. On each of the four tetrahedra that stay in place during the exchange, two vertices trade places. **Give those two vertices opposite signs.**

These movements give two tests for a proposed fold in the [24-position construction](../SixthAxis.md). Once signed relabelings are calibrated, the two tests and the square of the fold determine its action on the extra 98,304 dimensions up to the stated sign and coordinate changes. We still have to establish the comparisons for the proposed generators.

## Why this picture?

Count a tetrahedron each time one of the two movements takes it to a different place. Break ties by counting vertices the same way, including those moving inside a stationary tetrahedron. Ignore signs in both counts.

* Every tetrahedron must be reachable from every other. Otherwise reversing all signs on one orbit is invisible. One six-cycle and a move that fixes every box miss an alternating pattern of signs.
* So both movements must move some boxes, and their supports must overlap. Covering six costs at least **seven** moves of boxes. Equality allows a swap and a pentagon, or a triangle and a square.
* The vertices decide. The first pair costs at least **36** moves of vertices, the second at least **38**. We attain 36.

The [proof](Minimum.md) also explains a limit. At the minimum there are two unsigned arrangements up to renaming. Both can work. Exactly one preserves a common marking of the six tetrahedra. That is the one drawn here.

## Why opposite signs?

On one stationary tetrahedron call the exchanged vertices $a,b$. Apply the signed exchange twice. Each traveling vertex passes through **both** signs. Equal signs cancel. Opposite signs reverse both vertices on returning.

In the second case the result reverses an edge in each of four tetrahedra. Look at the two blank places. One stays at the center as the pentagon turns. The other visits each corner. The [count in fives](Proof.md#the-second-blank) shows why this recovers every allowed pattern of cuts. In the first case a reflection goes undetected. The proof constructs it explicitly.

## The drawing rule

The coupling between tetrahedra matters. A **marking** selects one vertex in each. Allow 64 markings, with any three entries determining the other three. This is the maximum possible number. The [marking lemma](Pins.md#what-the-marking-rule-supplies) recovers the classical hexacode up to renaming. These are exactly the markings supplied by [the six-tetrahedron drawing](../SixthAxis.md).

1. Choose a marking as the six origins. Put box 5 in the middle. Turn the rim in the order $4,2,3,6,1$. Preserve the markings as a family, carry origins to origins, and fix the central tetrahedron pointwise. This determines the turn.
2. Exchange boxes 5 and 6, carry origins to origins, and preserve the family. The three unsigned possibilities differ by a common renaming. In each stationary box the exchange fixes two vertices and interchanges the other two.
3. Put the minus signs on an edge through the origin of each stationary box, choosing the four edges together as a legal eight-set. There are three choices. The edge to the other stationary vertex fails. Either edge to a moving vertex works. The two successful signed exchanges are inverses.
4. To label the first comparison, take the five rim origins and the face opposite the central origin. Put a 2 on those eight vertices, and zero elsewhere. The second comparison needs no extra label.

Allowing **all** legal minus sets confined to the four stationary boxes of the exchange gives 16 successes and 16 failures. The same local sign test decides every one. This count keeps the turn unsigned and uses the [specified lift convention](Proof.md#the-comparisons).

## What became of the original pair?

The [earlier proof](../Overlap/Four.md) used two movements of order 15. [Two pentagons](Pins.md) recovers their unsigned permutations by a local rule. First agree on a whole step. Then agree on just one marked vertex of the next step, with distinct return marks. Of 88 classes with the two prescribed cycles and orders, 84 pass both transitivity tests, but only one passes this rule.

The shorter construction here uses coordinate orders **five and four**. It gives a different choice for the two overlaps in [the calibration argument](../Overlap/Bridge.md). The count of comparisons there does not change. No claim about the shortest words in the original eighteen switches follows from minimizing movement of boxes and vertices.

## Reproduce the checks

Run in this directory with Python 3.10 or later, standard library only, and assertions enabled. Keep the adjacent Overlap directory for comparison with the existing coordinates.

~~~sh
python3 -B Pins.py
python3 -B Check.py
~~~

[Marking transcript](Pins.txt) · [Pentagon and swap transcript](Check.txt). The calculations check the finite ingredients. The implication for arbitrary orthogonal actions is an argument on paper. No priority claim is intended.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-30 by GPT-6.3 Astra*
