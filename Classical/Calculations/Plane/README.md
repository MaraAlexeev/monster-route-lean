# Two moves from thirteen points

[Read the article and run the calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html) · [Print the one-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html) · [Rule sheet source](RuleCard.md) · [Other arguments and counterexamples](FurtherReading.md)

*Guide · Original AI model unverified · Created 2026-12-15 · Last updated 2026-12-17 by GPT-6.3 Astra*

AI-generated research calculations for independent review, 16 December 2026. All files in this directory use right actions. The construction starts with the cyclic plane, a chosen incident point and line, and the rules derived from Norton, Conway and Seysen. The source of these rules is explained in [FromFlag.md](FromFlag.md). We do not claim a priority result or uniqueness from incidence.

## Does the SET diagram force 196,884 dimensions?

[Four steps from the switches to a dimension bound](SETDimension/README.md) · [Exact theorem](SETDimension/Sharp.md) · [Research plan and controls](SETDimension/Research.md)

Under the incidence rules and equality of the four returns at each point, we propose a sharp minimum over the three-element field. The even words need **196,882** dimensions for a nontrivial action. The full switches need **393,764** unless all coincide. A fixed nonzero isotropic vector and a nondegenerate invariant symmetric form force the familiar 196,884 for even words. The proof uses finite orbit enumeration and needs human review.

## One SET and all 468 loops

[The seven-dot drawing](SetLoop/README.md) · [Full matrix proof](SetLoop/Proof.md) · [The Monster factor](SetLoop/Clock.md) · [Reproducible checks](SetLoop/verification.txt)

In the specified ternary model, deleting cards 1, 5 and 9 from a SET square selects a twelve-switch loop. Six commuting signs let 4,692 sums test all 196,884 basis vectors on one copy. The fill direction exchanges copies, and three verified changes of coordinates give every chordless twelve-cycle. This supplies a computer-assisted deflation proof for independent review. The identification with the Bimonster uses the Conway–Simons theorem. The question of which geometric hypotheses force the matrix rules remains open.

## Why every pair passes the comparison

[Illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-edge) · [Exact hypotheses, proof and checks](PairTheorem.md) · [Count on 24 positions](ThreeCubes.md) · [Full-coordinate count](OneEdge.md)

The proposed proof derives the pair comparison. Keep the fixed ternary coordinates, the rotation, the point powers, three local star commutations and the twelve line equations. The [two-line calculation](Commute.md) and [opposite vertices](OppositeCube.md) reduce the tensor problem to zero or eight fixed directions. In the eight case one edge joins coordinate lines on which a commuting star must give opposite signs. [Three tables](corner_counts.py) rule this out. The [cross-check](compare_corners.py) compares the readings on all 1,288 regular blocks with the full calculation. The [common negative spaces](SharedEven.md) and [last leaf](LastLeaf.md) complete the argument on the even summand. Thus all 52 stars are recovered and every pair passes.

An [explicit example](Obstruction.md) in another representation shows why the incidence relations by themselves cannot suffice. The scripts verify the finite counts, and the written arguments still need independent human review.

## Earlier route assuming one comparison

[Read the illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#calculated-sign). We propose that one comparison on a pair of points recovers all 52 calculated stars in the specified ternary construction. This implies invariance under all nine row sign operations, including the [three combined tests](ThreeTests.md). No assumption on the fixed diagonal enters this sign argument.

**Inputs.** Keep the given rotation and signed bit operators. Require the point powers, three commutations with the given infinity stars and the twelve line comparisons. Put $d_1=(x p_3p_9)^3$ and $d_i=d_1^{U^{1-i}}$. For any one pair of distinct points $a,b$ require $d_a p d_a=d_b p d_b$ where $p=p_a p_b$. The proposed proof shows this last comparison is equivalent, with the other hypotheses, to $(d_1U)^{13}=1$. That product selects a factor in [the known construction](Signs.md). We have not derived either version from incidence. The three initial commutations differ from the three row tests that follow.

| Step | Argument | Finite check |
|---|---|---|
| 1 | [One pair gives one common commutator](CalculatedSign.md). Twelve labels and cube 122 identify it with $z$. | [calculated_sign.py](calculated_sign.py) |
| 2 | [Intersecting lines](Lines.md) transfer the rule to every flag. | [lines_check.py](lines_check.py) |
| 3 | [Three cubes, a square and block 91](TensorStars.md) recover all stars on $T$. | [tensor_stars.py](tensor_stars.py) |
| 4 | [Missing partners](EvenStars.md) leave three possible exceptions at each point on $E$. Their lists are disjoint, forcing $3r\le r$ for the dimension of an error. | [even_stars.py](even_stars.py) |

The scripts check the finite inputs. Reading the deductions for an arbitrary matrix requires the written proofs. The most useful independent checks are the transfer across two lines in step 2 and the exclusion rules in step 4. [MixedProbe](MixedProbe.md) gives an alternative for changes of basis of the reference solution. All these checks share the same underlying flag coordinates.

## Three results to check

* [The missing point](TwoLeaves.md) gives a model with all six lines of a quadrangle and just three points. Adding the fourth point is an open test in an arbitrary group.
* [The one-sign test](FrameTest.md), [common basis](CycleFreedom.md), [rotation](Gauge.md) and [remaining blocks](LineRigidity.md) give a proposed reconstruction **without supplying any of the 49,152 singleton cycles**. They assume the bit action, rotation, point powers, three star commutations, line relations, fixed diagonal and membership of one conjugated sign in the bit group. [Four star words](StarRecovery.md) give another sufficient hypothesis.
* [The order audit](OrderAudit.md) matches the two reductions on one orbit and recovers the involutions at a pair of axes from inner products. It lists the required local inputs and the false match modulo three.

Run these checks here with Python and assertions enabled. The matrix checks need NumPy. The final check also needs mmgroup 1.0.8.

~~~sh
python3 -B calculated_sign.py
python3 -B lines_check.py
python3 -B tensor_stars.py
python3 -B even_stars.py
python3 -B mixed_probe.py
python3 -B two_leaves.py
python3 -B frame_test.py
python3 -B row_signs.py
python3 -B three_tests.py
python3 -B short_mixing.py
python3 -B cycle_freedom.py
python3 -B cycle_independent.py
python3 -B gauge.py
python3 -B order_audit.py --all
~~~

## Six directions

**[The common antipode](Antipode.md)** gives a reason for the cube shortcut. Form a graph with one list of cosets for each cut of a triangle. Keep the local distinction between going straight and turning a corner, then minimize the number of vertices. The unique minimum has all twelve straight paths of length three from a vertex meeting at the same opposite point. This forces the fourth power to be trivial in the triangle group, a stronger conclusion than fixing a single outside switch. [Illustration](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#antipode) · [An independent symmetry of square diagonals](Redraw.md)

Run `python3 -B antipode.py` here with standard Python 3. The [script](antipode.py) checks the 234 outside matchings, five small drawings, the seven-switch example of order-six transfers and the interchange of steps and diagonals. The ball column counts vertices within two steps. The endpoints column counts distinct results of three repetitions of a signed unit step. In the binary case the drawing itself cannot tell that route from a turn.

| Transfers | Vertices per cut | Ball | Endpoints | Each axis closes after six steps | Fourth power trivial |
| --- | ---: | ---: | ---: | --- | --- |
| Full binary | 32 | 60 | 12 | No | No |
| Full ternary | 243 | 85 | 2 | No | No |
| Modulo three up to constants | 81 | 85 | 1 | Yes | Yes |
| Full modulo five | 3,125 | 85 | 12 | No | No |
| Modulo six up to constants | 1,296 | 85 | 6 | Yes | No |

The numbers above count cosets in the triangle group. The following calculations count images of an outside switch. Those counts agree in these examples. In general a central element can act trivially on the images.

## Five switches

[Can five switches detect a moved point? (PDF)](https://maraalexeev.github.io/monster-route-lean/five-switches.pdf) · [Illustrated context](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#five-switches) · [Python verification](five_switches.py)

Run `python3 -B five_switches.py` in this directory with standard Python 3 to reproduce the four rows of the proposal’s table. The starting position counts as undetected. Only the six-coordinate model has exactly one undetected position.

With mmgroup 1.0.8 installed, `python3 -B five_switches.py --bimonster` also checks 126 switches, 882 transitions and 405 product orders in one labelled seven-node diagram. This optional comparison uses the existing Bimonster. The proposed two-move argument on page two still needs independent review.

**[Start with the cube.](Cube.md)** The triangle determines three commuting moves. One two-step route between their opposite corners forces detection. [See the drawing](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#cube). The script checks all 375 choices of three distinct commuting images across the four models, including the specified cube in each. In the six-coordinate model all 120 choices have twelve shortcuts each. The other 255 have none. A cube formed without the commutation condition gives a false positive.

**Two more equivalent geometric tests.** The [triple proof](CloseTriples.md) asks that the third switch already belong to the list made by the triangle. The [one-pair proof](OnePair.md) asks only for one pair of nonadjacent positions with at least seven common neighbors. Both imply the full detection rule for the chosen outside switch. [From the triangle to the whole plane](AcrossTriangles.md) distinguishes fixing one position from killing the fourth power in the ambient group. [Illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-pair).

Run `python3 -B point_lines.py` from this directory. The script uses the reflections above to build the lines as orbits, independently of the proof with six counters. It checks the counts in this table. “New thirds” counts distinct switches missing from the list on triples through the starting position. The last two columns give maxima over nonadjacent pairs. For a pair of points, count the lines through the first that contain a neighbor of the second.

| Model | Positions | Triangle switches | New thirds | Lines reached | Common neighbors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full plane modulo 2 | 32 | 30 | 1 | 4 | 6 |
| Full plane modulo 3 | 243 | 45 | 60 | 3 | 6 |
| Full plane modulo 5 | 3,125 | 75 | 1,220 | 2 | 4 |
| Seven switches in six coordinates modulo 3 | 81 | 45 | 0 | 6 | 12 |

In the binary example even six common neighbors fail. In the full ternary example, whenever a point off a line sees any of its members, it sees exactly two, yet some pairs of a point and a line have no such contact. In the example modulo five every changed position fails to commute with some path switch, but product order three can fail. The last row is a local realization. Extending such a realization to all 26 generators is a separate question.

## Can geometry explain the extra relations?

**[Can the sixth switch use the same four coordinates?](TriangleDimension.md)** A minimum affine dimension for a triangle forces the fourth power in Soicher’s presentation. The bound is an extra hypothesis. With five coordinates all 468 rings can fail. [Illustrated argument](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle) · [Three triangles suffice locally](TriangleCertificate.md) · [Shorter calculation with two trees](TreeMoves.md) · [Seven mirrors and a failed extension](SevenMirrors.md)

~~~sh
python3 -B triangle_check.py
python3 -B triangle_certificate.py
python3 -B tree_words.py
~~~

[Illustrated summary](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#two-frames) · [Two frames and the two-color proof](TwoFrames.md) · [Moving a mark](FrameTransport.md) · [Ring reflections](RingReflection.md) · [The spider and half-turns](SpiderTest.md) · [Six-node consequence](Hexagon.md)

The two-frame test characterizes deflation. The ring reflection argument then derives the half-turn rule, which gives the spider relation for noncollinear tips. The two-frame test is an extra condition on top of incidence. The four scripts below use standard Python with assertions enabled.

~~~sh
python3 -B two_frames.py
python3 -B bridge_check.py
python3 -B spider_test.py
python3 -B hexagon.py
~~~

The optional external check `python3 -B model_turns.py` requires mmgroup 1.0.8. It compares all eight recipes at each of 117 pairs in an existing Bimonster implementation. A match checks the proposed rule in that model. The conditional arguments do not depend on this comparison.

## The Coxeter group and the two moves

[The labelled Y](YDiagram.md) gives an induced copy of Conway’s 16-node diagram. [The calculation](ymap.py) recovers all 26 nodes in two rounds using the twelve-cycle relations. [When two lines commute](LineRigidity.md) replaces the signed compatibility input by relations on the plane, allowing a common change of basis. These arguments have different hypotheses.

The following checks require no group package. Run them from this directory. The last check takes several minutes.

~~~sh
python3 -B ymap.py
python3 -B line_edges.py
python3 -B cover.py
python3 -B corners.py
python3 -B align.py
python3 -B orbit_signs.py
python3 -B pair_gram.py
python3 -B line_check.py
~~~

* [Two-line conjugation](Partial.md) and [visible entries](Corners.md) recover a large part of each matrix. The coverage test uses equality with a reference solution. The coefficient check independently evaluates 1,848 entries.
* [Alignment](align.py) checks which entries remain, separates them by their signs and checks the intersections used to align them. [The six free signs](OrbitSigns.md) prove that equality in a fixed basis is impossible to infer from the word relations.
* [The Gram argument](PairGram.md) extends the change of basis and gives the counterexample when the diagonal hypothesis is removed. [The line verification](line-verification.txt) records the all-coordinate checks.
* To regenerate the static drawing use **python3 -B ymap.py --draw**. The separate option **--model** tests the spider word in the installed Bimonster implementation and requires mmgroup 1.0.8.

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
