# What physics suggests about the Monster

**[12 December · Proposed experiments and simulation results](TestingTheMonster.md)** · [Two ways to recover the energy operator](Notes/TwoCurrentTests.md) · [A geometric limit on two twisted spectra](Notes/TwoTwistedSpectra.md)

[The classical question](ResearchPlan.md) · [The earlier results](WhatForcesTheProducts.md) · [The proof about paths](../PaperProof.md)

**11 December 2026 · AI-generated research notes for human review**

Why should a theory with such simple starting conditions have the Monster as its symmetry group? The most useful result of this round is a way to see the difference between knowing the energies of states and knowing how they multiply.

## Start with a triangle

Inside Moonshine, pick a plane in the Leech lattice space spanned by a vector of squared length six and its rotation through 120 degrees. The plane defines a direction in the space of states. We measure how strongly a unit state multiplies back into itself. At this direction the first derivative vanishes, and every second derivative is zero or negative. It could be a maximum.

Now take three shortest lattice vectors that add to zero and project halfway into the plane by squared length. The calculation shows there are 66 rotation orbits of this kind. The states of the triangle have a nonzero three-way interaction. It gives a **third derivative** that detects an increase in one direction and a decrease in the other. The point is a saddle. The same three states and their opposites give a familiar piece of the [three-state Potts model](https://arxiv.org/pdf/1311.2829#page=12).

[Read the short calculation, including the counts](AxisMoments/PlaneSaddle.md)

**Follow-up.** A [proposed converse](AxisMoments/TriangleToMoonshine.md) starts with the three-dimensional multiplication table, with no lattice assumed. Under the stated charge-24 hypotheses, the triangle would force Moonshine. We still have to show that a candidate must contain one.

This is a test inside the known example. It explains why an energy calculation can miss a decisive feature of the multiplication. Our aim is to find a similarly direct argument that works before a lattice or any symmetry is given.

## What survived the other tests?

For the first two questions below we are testing one hypothetical set of energy levels at central charge two inside the full theory at charge 24. The numbers differ from the ones in the lattice example.

| Question | What the calculation gives | What remains open |
|---|---|---|
| [Can the next energy level rule it out?](AxisMoments/ThermalTest.md) | All tested modular residues admit an integer solution. They require at least five new primary states above plane energy two. If energies remain in ninths, exactly five are at three. | Spacing in ninths is an additional hypothesis. Matching these counts does not determine the small theory. |
| [Can its products be consistent?](AxisMoments/MatrixTest.md) | Two old tables and one replacement fail. Any realization has a nonzero direction specified by sums of squares, fixed by every symmetry preserving the chosen energy. | The tests exclude specific tables. We have neither constructed nor excluded all realizations of those energies. |
| [How little symmetry would suffice?](Notes/DefectTest.md) | We propose that either one anomaly-free order-four symmetry or three independent commuting order-three symmetries would force Moonshine. The order-three argument allows anomalies. | The existence of either starting symmetry pattern is unproved. A finite example shows why just counting labels cannot reduce the second condition to two generators. |

The last proposal uses the full theory, including states with twisted boundary conditions. One part is particularly short. The square of an anomaly-free order-four symmetry pairs the possible half-energy states into two spaces of equal dimension. The earlier involution calculation allows either zero or one such state. Pairing rules out one, and the zero case leads back to the Leech lattice.

## What to challenge next

1. **Try to disprove the symmetry argument.** Check the change of extension in the [order-three proof](Notes/DefectTest.md#why-the-two-thirds-marks-are-orthogonal-in-pairs-up-to-sign). Then check why a state at weight $11/12$ requires another state at the opposite charge.
2. **Use the new direction.** In the hypothetical spectrum, the sums of squares in the [matrix test](AxisMoments/MatrixTest.md) provide an explicit vector to insert back into the product identities. Can this give a contradiction that applies to every table?
3. **Separate the two cases at a possible maximum.** If a second derivative vanishes, look for three states in its kernel with nonzero product pairing. If all second derivatives are negative, the triangle test has no input. The candidate in the table falls in the second case.

Independent AI reviewers checked the main deductions and suggested shorter arguments. The computations below cover finite arithmetic only. Human review, novelty and a general explanation forcing the Monster all remain open. These results are separate from the Lean proof about specified orbifold paths.

## Reproduce the calculations

From the repository root, with Python 3.9 or later and assertions enabled, run

```sh
python3 -B Classical/AxisMoments/plane_test.py
python3 -B Classical/AxisMoments/thermal_test.py
python3 -B Classical/AxisMoments/matrix_test.py
python3 -B Classical/Notes/check_defect.py
```

All four scripts use the standard library. The notes give the sources, assumptions and scope of each check.

[Download the source](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) · [Licenses and reuse](../LICENSING.md)
