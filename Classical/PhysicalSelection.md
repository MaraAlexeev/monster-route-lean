# Why would physics select the Monster?

**[12 December · Two ways to reach Moonshine](CircleAndMonster.md)** A [lower bound on the energy of wrapped strings](Notes/WindingGap.md) determines both endpoints in a class of free string models. [An explicit rotation](Notes/TwoDescriptions.md) explains how a symmetry can mix states inherited from the lattice with states added in the construction.

**12 December 2026 · Research report for human review.** AI-generated classical arguments and numerical checks. [Earlier optimization](Notes/FirstTwist.md) · [Physical assumptions](Notes/PhysicalControls.md) · [Thermal proof](Notes/ThermalSign.md) · [One-current test](Notes/OneCurrentProbe.md)

**The shortest explanation uses a familiar limit from string theory.** In a two-dimensional heterotic string model, quantum consistency fixes the central charge of the internal bosonic theory at 24. Suppose the original system has continuous symmetries and a single reversal removes them all. Every current must change sign. The bracket of two currents would keep its sign and survive, so all those brackets must vanish.

At central charge 24, [a theorem of Dong and Mason](https://arxiv.org/pdf/math/0203005#page=3) identifies a holomorphic theory with nonzero commuting currents. This is the theory of the Leech lattice. Reversing the currents then gives lattice inversion, and completing the projection gives Moonshine. Its symmetry group is the Monster.

This route **bypasses the earlier optimization**. It explains the three numbers in that setting. It still leaves a question about why a physical system would undergo the reversal.

## What makes 24 special here?

The worldsheet of a critical heterotic string needs 26 units of central charge on its bosonic side to cancel a quantum anomaly. Two flat spacetime dimensions use two units. That leaves 24. We assume a factorized internal theory of the kind studied by [Paquette, Persson and Volpato](https://arxiv.org/pdf/1601.05412#page=9). Central charge measures the number of degrees of freedom in the theory.

There is a second check in a specific model. With a chiral Conway theory on the other side, the condition that the original background need no extra space-filling strings selects exactly 24 currents. But the **same requirement after the reversal would exclude Moonshine**. It needs 24 compensating strings in that model. [The calculation and its scope](Notes/PhysicalControls.md#the-extra-check-that-changes-the-interpretation) are important constraints on this explanation.

## Can one measurement replace the three optimization rules?

The original problem asked how cheaply a change of boundary condition could remove every current. The first possible twisted energy was $3/2$. At that energy we could remove up to 24 currents. At both limits up to 4,096 states could share the lowest energy.

We asked a different question. **Which theory makes a discrete symmetry easiest to detect in a hot system, relative to the entropy of the whole system being prepared?**

Imagine measuring a sign, plus or minus. At high temperature the two results become almost equally likely. Every nonzero charge comes paired with its opposite and contributes exactly equal odds. We can discard these noisy readings while still counting the preparation. The informative readings come from states with zero charge.

The [thermal calculation](Notes/ThermalSign.md) gives three successive effects in a single formula. The twisted energy controls how rapidly the bias disappears. The number of currents controls how much noise we can discard. The ground-state multiplicity and the way charged fields interact with other fields determine the remaining signal. Dividing by the entropy of the **whole** thermal state accounts for extra sectors we had previously excluded by assumption.

At matched temperature in the high-temperature limit, the unique winner in our class is Leech inversion. Its orbifold is Moonshine. The comparison holds against each fixed competitor. It gives no universal laboratory temperature at which the ranking is guaranteed.

## We tried to make the answer fail

These three examples all remove 24 currents at twisted energy $3/2$. The last two columns show their limiting sign information relative to Leech at high temperature.

| Source | Lowest twisted states | Per preparation | Per unit of entropy |
|---|---:|---:|---:|
| Leech | 4,096 | 1 | 1 |
| Leech plus an independent Moonshine theory | 4,096 | 1 | 1/2 |
| [Coupled example that cannot be separated](Notes/TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) | 2,048 | 1/2 | 1/4 |

Give the experimenter free access to states already selected for zero charge and all three become indistinguishable by the conditional sign test. Compare at a fixed high mean energy instead of a fixed temperature and the coupled example can beat Leech. Even at a common temperature the per-preparation winner changes as the sample cools.

![Calculated sign information for the coupled example relative to the Leech construction](Notes/thermal_sign.svg)

This is a calculation from partition functions. No physical sample was tested. [The script](Notes/thermal_sign.py) reproduces the crossing and the graph. The direct high-temperature signal is extremely small.

## A simpler experimental question

Could we distinguish these theories by changing the speed of **one** current? In a related theory that includes fermions, a weak probe can be tuned to transfer an excitation. Change the speed of one channel while compensating in the others so the vacuum energy stays fixed.

Our [finite-size calculation](Notes/OneCurrentProbe.md) predicts that the resonance stays centered for Leech. In both competing examples it shifts by $1/32$ of the original level spacing per unit change of the specified control. The prediction requires the related spin theory, the chosen coupling and the specified compensation. It makes no claim that an ordinary magnet or an existing quantum processor realizes the Monster.

## What remains unexplained

The string calculation supplies a physical reason for the size of the system. The measurement calculation supplies a concrete reason someone might choose the optimization. Neither shows that nature must prefer it. The mathematical origin of the extra symmetries is a separate step, explained in [why a rotation can exchange inherited and added states](Notes/ThreePieces.md).

The most useful next question is whether the reversal itself can be required by an independent consistency condition in a specified string background. The first control is the winding source calculated above. A proposed mechanism must account for the additional strings or explain which assumption about the background changes. Simply imposing absence of the winding source at both ends fails.
