# One shared marking or all 64

[Try the drawing](https://maraalexeev.github.io/monster-route-lean/#shared-marking) · [Proof of the count](Freedom.md) · [The original words](Words.md) · [Full-space test](CubeTest.md) · [An obstruction](Braid.md)

**[Follow-up · The fifth turn](../FifthTurn/README.md).** A rule on twelve beads yields the earlier turn up to a change of coordinates. It explains why one swap can remain after five turns.

**Proposed classical argument for review.** Arrange five tetrahedra around a sixth. Turn the rim one step. Separately, exchange the middle tetrahedron with a corner. Each of the four tetrahedra that stay in place has two stationary vertices and two that trade places.

Can we mark one vertex on each tetrahedron so that both movements preserve the six marks as a set? We use the [64 allowed markings](../Selection/Minimum.md#why-there-are-two-arrangements). Any three choices determine the other three.

**Both answers occur for words in the same eighteen switches.** We kept the turn, the fold, and the coordinate minus edges fixed and changed only the word for the exchange. Here is the surprise. If the two movements have no common marking, together they can take any marking to any other. In fact they give every translation of the 64 markings.

## What fits on one sheet

Number the rim in cyclic order $4,2,3,6,1$. Put 5 in the middle. The exchange $d$ swaps 5 with 6.

1. **Look at the arrow from 4 to 2.** Draw a dot on each of the two stationary vertices at 4. Carry those dots one step around the rim. They land either on both stationary vertices at 2 or on neither. Landing on both means the turn and the exchange preserve exactly one common marking.
2. **Draw the neighboring exchange $h$.** Rotate the drawing of $d$ one step. It now swaps 5 with 1. On the boxes alone, the routes $hdh$ and $dhd$ both exchange 1 with 6. On the vertices the routes agree exactly when the two movements have a common marking.
3. **Use the same five moves in either case.** On vertices alone the exchanges undo themselves. Replace the exchange by $h\,d\,h\,d\,h$. It still swaps the same two boxes. It always shares a marking with the turn.

When retaining signs, use $h d h d^{-1}h^{-1}$, with the rightmost movement applied first. This is a count of five spoke operations. Each spoke is itself a word in the original switches.

## Why five moves work

Write $P$ for the turn, so $h=P d P^{-1}$. Ignore signs for now. The new exchange differs from the old by $(hd)^3$. In box 2, $d$ and $h$ either interchange the same two vertices or interchange disjoint pairs. In the second case their product exchanges both pairs. Cubing preserves that difference.

Boxes 3 and 4 behave differently. In each the two swaps use different edge directions. They move just one vertex in common. Their product has order three, so its cube fixes all four vertices. These three boxes determine the translation everywhere. In the mismatch case the cube changes box 2 and leaves box 4 alone. At 2 the cube interchanges both pairs of vertices. Composing it with the old swap cancels the transposition on one pair and introduces it on the other. The new stationary pair now matches the one at 4.

Equivalently, in [four-letter coordinates](Freedom.md#the-rules), let $k=t_2+t_4$. The new exchange has shift

$$
t'=t+k(1,1,0,0,w^2,w).
$$

Thus $t'_2=t'_4$. The signed rule also preserves the cut of the minus edges. Whole tetrahedra can change sign. See the [proof](Freedom.md#the-short-replacement).

## The two examples

We use capital letters here as names of **words**, with the strings specified in [the calculation](Named.txt). Both use the same turn $R$, whose fifth power is the original letter S. In both examples the minus edge is $\{0,w\}$ in each stationary box.

| Exchange | Stationary at 4 | Stationary at 2 | Common markings | Full product order with $R$ |
|---|---|---|---:|---:|
| $G$ | $0,1$ | $0,1$ | 1 | 12 |
| $H$ | $w,w^2$ | $0,1$ | 0 | 24 |
| Five-move replacement of $H$ | $w,w^2$ | $w,w^2$ | 1 | 12 |

The five moves produce **a** common marking. In the last row it differs from the origin marking used for S. The stronger [generation argument](Freedom.md) proves that $R,H$ can also produce the original $G$ in the model. The reverse is impossible. Every word in $R,G$ preserves their marking on the drawing.

## What is still open

The [two minimum configurations](../Selection/README.md) occur in the specified representation. Thus permitting arbitrary words from the original switches leaves a choice. A separate geometric rule specifying the words could settle it. No such rule is assumed here.

At the level of actual switches there is an additional constraint. The turn $R$ carries a nontrivial fifth power. [One octad](Braid.md) proves that the exchange cannot obey the three-step equality with both neighbors around this turn, even up to central sign. Taking $R^6$ gives the same drawing and removes the fifth power. [A corrected lift](Words.md#two-lifts-of-the-turn) then gives all ten three-step equalities in the model.

The larger problem is to derive the operations and their calibration directly from incidence. The present work relies on the marking rules for the geometric theorem and uses an existing model for the named examples. It does not supply a new construction of the Monster from the drawing.

## Reproduce the checks

Run in this directory with assertions enabled. The first two scripts use standard Python 3.10 or later.

~~~sh
python3 -B Orbit.py
python3 -B Braid.py
~~~

* [Orbit.py](Orbit.py) · [Output](Orbit.txt). All 128 successful signed pairs, the five-move rule, the commutator parity on all 384 one-face octads, and the orbit and span counts.
* [Braid.py](Braid.py) · [Output](Braid.txt). Signed integer arithmetic for the obstruction.
* [Named.py](Named.py) · [Output](Named.txt). Run with Python 3.12, NumPy 2.3.5, and mmgroup 1.0.8. This is the separate test in an existing group model. [Independent word check](Words.md#independent-replay) uses the project's C++ matrices. [Results of the 14 checks](FiveWordCheck.txt).

The arguments and checks are public for scrutiny. No priority claim is intended.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
