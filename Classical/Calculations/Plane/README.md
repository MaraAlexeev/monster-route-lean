# Two moves from thirteen points

[Read the article and run the calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html) · [Print the one-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [Rule sheet source](RuleCard.md)

AI-generated research calculations for independent review, 15 December 2026. All files in this directory use right actions. The construction starts with the cyclic plane, a chosen incident point and line, and the rules derived from Norton, Conway and Seysen. The source of these rules is explained in [FromFlag.md](FromFlag.md). We do not claim a priority result or uniqueness from incidence.

## Rebuild the matrices without Monster data

From this directory use Python 3.10 or later with NumPy. Leave assertions enabled. No network, group package, precomputed Golay code, group element or order table is needed.

~~~sh
python3 -B fromflag.py
python3 -B witnesses.py
python3 -B witnesses.py --all
~~~

The first returns on the marked vector for X, U, UX and UXUUXUUUXX are 3, 13, 70 and 59. The last command computes the whole 13 by 13 table in [witness-log.txt](witness-log.txt). It takes longer than the eleven witnesses. The expected values are used only for regression checks. The [JavaScript implementation](moves.js) can also be tested from this directory with Node using `node test-moves.cjs`. The [calculator template](calculator.html) is populated by [the site build](../../Papers/build.py).

## Which deductions use only the matrices?

| Argument | Command |
|---|---|
| [Restricted choice of the bit table](FromFlag.md) | `python3 -B shears.py` |
| [Why the Fourier matrix occurs](Forced.md) | `python3 -B forced.py` |
| [Three possible sign conventions](Signs.md) | `python3 -B test_sign.py` |
| [Recovery of the full Pauli group](PointWord.md) | `python3 -B point_word.py` |
| [Twelve coordinate sign changes](SignLift.md) | `python3 -B sign_lift.py` |
| [Frame bound](Frames.md) and [matching lower count](Comparison.md) | `python3 -B frames.py` |
| [A sign normally generates the whole group](Normal.md) | `python3 -B normal.py` |
| [Local moment and label checks](Centralizer.md) | `python3 -B centralizer.py` |

A different approach begins with the Coxeter generators and the extra twelve-cycle relations. [Singer.md](Singer.md) derives an explicit rotation word and generation of the even subgroup. [OddLift.md](OddLift.md) derives a polarity. Use the standard library alone for these checks.

~~~sh
python3 -B certificate.py
python3 -B odd_lift.py
~~~

These diagram arguments do not prove that the quotient is large. [plane.py](plane.py) records the search for the rotation.

## Which checks use existing software and local group results?

Keep the adjacent [Finite directory](../Finite/README.md) in place. The following checks additionally require mmgroup 1.0.8. The exhaustive comparison is slower than the quick test.

~~~sh
python3 -B certificate.py --model
python3 -B ../Finite/crayon.py --plane
python3 -B bridge.py --all
python3 -B local_bridge.py
python3 -B centralizer3.py ../Finite
python3 -B centralizer.py --stored ../Finite/transports.json
~~~

* [Comparison.md](Comparison.md) explains the simultaneous basis check in [bridge.py](bridge.py) and the transfer of the *local* generators and axes in [local_bridge.py](local_bridge.py).
* [Centralizer3.md](Centralizer3.md) proposes a ternary centralizer proof using the [first orbit certificate](../Finite/Action.md) and [centralizer3.py](centralizer3.py). [Centralizer.md](Centralizer.md) gives the rational and characteristic-127 background. The last command tests representatives in the latter field only.
* **Review priorities.** Audit the local monomial and coset hypotheses, lifting the two fixed orbits for the moment calculation, and the final tensor argument in characteristic three. The earlier [two counts](../Finite/Action.md) use a different field. We have not transferred the partner count to this model.
