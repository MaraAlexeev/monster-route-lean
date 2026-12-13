# Why should the Monster arise?

**[Research status and counterexamples](../ResearchStatus.md)** · This plan retains earlier questions. Check the later arguments before starting one.

**[13 December · All diagram sizes](AllSizes.md)** Search for a [stress difference identity](Notes/Hyperelliptic.md#6-a-collision-criterion), starting by characterizing the full projection at [weight six](Notes/OddSix.md). In a positive table, seek an independent reason for [one deletion to prevent spanning](Notes/OneMissing.md). The scalar-action variant already implies the sharp bound is attained. Avoid treating it as a weaker assumption.

**[13 December · Can multiplication single out a vector?](FirstDirection.md)** Check the [collision bound](Notes/OneMark.md#5-the-collision-that-must-vanish-to-fourth-order) in the pointed genus-18 argument. For all genera, try to construct the [transition maps](Notes/FusionPaths.md) directly. The count there excludes spanning every invariant at the available cost. At 59 test the [commutator of two fixed multiplications](Notes/FixedPair.md) for cyclicity in the known example.

**[13 December · Finite symmetries](FiniteSymmetry.md)** The first four traces give [two generators](Notes/TwoVectors.md) under positivity. The [example at 19](Notes/Asymmetric19.md) rules out using only generation and three reduced traces. Next, test the [commutant of fixed multiplications at 59](Notes/FixedQuotient.md#5-two-linear-systems-for-the-known-example) using the first two layers of a known action. Separate that calculation from the missing construction without an assumed action.

**[13 December · Can arithmetic tensor geometry force a first symmetry?](TensorGeometry.md)** [Lifting a symmetry modulo 25](Notes/LiftTable.md) · [Many copies to one](Notes/PowerDescent.md) · [A failed vector test in Moonshine](Notes/FivePlanes.md)

**[12 December · Thirteen questions from mathematics and physics](ResearchConnections.md)** The literature survey includes a proposed [Potts reconstruction](Notes/OneRotation.md), a [genus-20 test](Notes/Genus20Test.md), [neutral strings](Notes/NeutralCount.md) and a link to [Mathieu moonshine](Notes/MathieuCount.md).

**[12 December · Two ways to reach Moonshine](CircleAndMonster.md)** A [lower bound on the energy of wrapped strings](Notes/WindingGap.md) determines both endpoints in a class of free string models. [An explicit rotation](Notes/TwoDescriptions.md) explains how a symmetry can mix states inherited from the lattice with states added in the construction.

**[12 December · Why would physics select the Monster?](PhysicalSelection.md)** A critical string calculation explains the size of the system. [A thermal measurement](Notes/ThermalSign.md) recovers the ranking, with an explicit reversal under a change of conditions. [A one-current test](Notes/OneCurrentProbe.md) distinguishes the coupled example. [What remains unexplained](PhysicalSelection.md#what-remains-unexplained)

**[12 December · The first current-free twist](ThreeIsingSigns.md)** The [short proof](Notes/FirstTwist.md) starts with a single involution. At the least twisted energy we find a maximum of 24 currents. At both limits, a count above 2,048 ground states forces the Leech construction up to an independent factor. A [coupled example](Notes/TwistedGroundCount.md) reaches 2,048. [Icosahedral tests](Notes/IcosahedronTest.md) · [Next research plan](ThreeIsingSigns.md#next-research-plan)

**[12 December · Testing two independent ways to recover the energy operator](TestingTheMonster.md)**. The [new argument](Notes/TwoCurrentTests.md) starts without specifying a lattice or central charge. Its first test is to challenge the ceiling of 32 on the smaller twisted count. The open question for a ceiling of 24 now concerns counts from 25 through 32. An independent reason to demand complete recovery twice remains open.

**[12 December · What changes at 24?](WhatCommutingReveals.md)** This round set aside uniqueness and asked which features of the construction disappear in higher ranks. The [comparison](Notes/InversionSigns.md) leads to a [test using only products through weight three](Notes/WeightThree.md) in two rank-48 examples. The next question is whether one can locate the noncommuting signs at 24 from the products, starting without a chosen lattice division.

**[Earlier on 12 December · Three questions about a first coordinate](AxisMoments/FirstCoordinateSearch.md)**. The exchange of coordinate systems now follows from the Ising actions conditional on a table. The open problem in this approach is to force a square-zero state attaining the sharp bound, or to recover Ising vectors from the obstruction at an isolated coordinate.

**Research plan · 11 December 2026 · Open classical questions**

**[Earlier review and experiments · 12 December](AxisMoments/FirstCoordinate.md)** start from one coordinate. The proposed derivation recovers 23 further directions, counts shared frames and reconstructs the Leech lattice. The first priority is to force the initial split.

**[Follow-up plan · 12 December](AxisMoments/TwoStates.md)** explores equal divisions of energy, the products of their variations and a test using vacuum correlations. The latest results are the [two-state test](AxisMoments/TwoVectorTest.md), [geometric proof](AxisMoments/EqualDivisions.md) and [examples at the boundary](AxisMoments/SplitTests.md).

**[Results of the first round](WhatForcesTheProducts.md)** give the findings, failed tests and questions for independent review. This page preserves the plan as proposed.

[One symmetry explained](Notes/ThreePieces.md) · [Ising axes](AxisMoments/README.md) · [A reproducible failure](AxisMoments/RankTest.md) · [Earlier work](README.md)

The Monster exists. We can construct it as the group of symmetries of a mathematical theory called Moonshine. What we want to understand is **why simple conditions on a theory should require so many symmetries**. In particular, why should there be a symmetry that takes a state inherited from a lattice to a state added in a different part of the construction?

Here is a reason to take that question seriously. In Moonshine, multiplying by one carefully chosen lattice state pairs up two entire families of states. Their energies make cancellation impossible. Yet a one-to-one pairing alone need not preserve any of the products. The step from a pairing to a symmetry is small enough to study explicitly. The harder step is to explain why the required states and product rules have to occur in the first place.

**The next priority is to test whether the multiplication forces real Ising axes.** An Ising axis is a direction that carries a particularly simple part of the energy. Its decomposition of the states supplies a rule for changing signs. Two perpendicular axes would already be enough here. We have found several ways of recognizing a sufficient collection of axes. We still lack a proof that even one must exist from these hypotheses.

## Starting point and limits

Take a strongly rational, holomorphic vertex operator algebra of CFT type at central charge 24 with no weight-one states and a compact real form. This choice gives us a positive inner product. Weight two is the first excited level. Its multiplication is $uv=u_{(1)}v$. Always say when an argument uses more than this product and the inner product.

* **Inside Moonshine**, the [classical rotation called triality](Notes/ThreePieces.md) explains a symmetry beyond those of one lattice description. It starts with a particular construction.
* **For the paths in the [route theorem](../Question.md)**, starting from three copies of the $E_8$ theory and making the specified cyclic moves, every successful path ends at Moonshine. The [Lean checks](../README.md#check-the-proof) concern that problem.
* **For an arbitrary theory satisfying the starting conditions**, we have no such path in hand. Neither the [proposed geometric comparisons](GeometryAndSymmetry.md) nor the new arguments about axes are Lean results. They are AI-generated research drafts open to correction. We make no claim of priority.

If a perpendicular pair exists, [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) identifies the theory as Moonshine. That gives a precise finish line for the existence argument. For an explanation of the symmetries, we also want to follow a state through the resulting transformation.

## 1. Find the first place the axis calculation can fail

**Follow-up.** See the [test on one quartic summand](AxisMoments/CancellationAudit.md) and [the obstruction through nine vertices](AxisMoments/Ninth.md) before attempting the moment calculations below.

**Question.** Can the squared length of every vector perpendicular to the energy direction be recovered from its projections onto actual axes? Allow both positive and negative coefficients. With $x_a=a-\omega/48$, we want one list of real numbers $c_a$ such that

```math
(u,u)=\sum_a c_a(x_a,u)^2\qquad\text{for every }u\perp\omega.
```

The [quadratic argument](AxisMoments/Quadratic.md) would give a perpendicular pair. Equivalently, every homogeneous quadratic form vanishing on the centered axes must have trace zero. Even the empty set must be considered. If there are no axes, every quadratic vanishes on them, including one of trace one.

**First calculation.** Fix the [norm, square and cubic fusion equations](AxisMoments/Certificates.md). Under the proposed comparison of closed multiplication diagrams through 32 vertices, the [fourth-order calculation](AxisMoments/Fourth.md) gives formal averages through degree eight. It rules out a trace-one relation obtained with products through degree eight. It also gives a large rank for quartics when relations are derived using products through degree four.

1. Allow products through degree five. Cancel their degree-five terms. Can any resulting quartic have nonzero pairing with a quartic in the known moment matrix? Exhibit the first such cancellation or give a symbolic proof that all pairings vanish. The [rank note](AxisMoments/RankTest.md) specifies the linear maps.
2. In parallel, try to extend the averages by one degree. Test whether the ninth moment in the reference can be expressed by diagrams with at most 11 multiplication vertices. If so, each equation costs at most four more vertices. The squared norm of each required identity then costs at most 30, within the same 32-vertex assumption. Publish the coefficients and the exact residual, including any nonzero remainder. Failure of a particular diagram list rules out only that list.
3. Before computing another moment, identify a repeatable reduction. Can one show that multiplying by a coordinate respects every reduction, or that every new quadratic relation has trace zero? A single successful extension gives a finite check. Advancing one degree at a time without a way to finish has low priority.

**What would settle it.** Prove the trace statement for all relations. Alternatively, prove that more than $7\,199\,743\,533\,955\,426$ independent functions survive on the actual axes. The [counting argument](AxisMoments/Count.md) would then force a perpendicular pair, regardless of distribution. The formal quartic rank is over 6,600 times that threshold. The unknown is how much survives.

**Control.** [Two small polynomial systems](AxisMoments/RankTest.md) agree on both quadratic and cubic ranks for five successive bounds. One has 29 solutions, the other just one. Any proposed rule for converting stable ranks to a count must distinguish them. The stronger stopping test does. Its application to the actual axis equations is open.

## 2. Try to force one axis without counting any

A different argument could make the rank calculations unnecessary. For a unit vector $u$ in the full weight-two space, consider the single real number $(u^2,u)$. The [critical-value calculation](AxisMoments/Count.md#4-an-alternative-that-counts-real-roots-directly) leaves a gap. If **any** vector has value above $\sqrt{80/7}$, the global maximum is four and a maximizing vector is twice an Ising axis.

* **Try first** to bound the maximum from below using the products of two different directions. At a proposed maximum, decompose transverse vectors by multiplication eigenvalue. Test joint trace and positivity constraints on their mixed products. Identify an explicit inequality incompatible with a lower maximum, or supply feasible data and list exactly which relations they satisfy.
* **Try to break it** with the [charge-two spectrum](AxisMoments/RealDegree.md). It passes the listed single-direction trace and local maximum checks. These numbers do not yet define an algebra. A proof using only those checks should explain where this example fails.
* **If one axis is forced**, work in its zero eigenspace and ask whether the same argument forces an orthogonal partner. Recompute the hypotheses there. It would be circular to assume the full Moonshine stabilizer of the first axis.

A proof of one axis would be a substantial result even if the second step failed. Keep a separate record of what the first axis forces.

## 3. Explain one extra symmetry with as few assumptions as possible

**Follow-up.** The [third-trace argument](Notes/ThirdTrace.md) addresses the product question below once the grading and common actions are given. [Two descriptions of Moonshine](Notes/TwoDescriptions.md) give a different construction of a mixing symmetry. Deriving the starting structure remains open.

In the known construction the first excited level splits into a common part of dimension 49,428 and three parts of dimension 49,152 each. A rotation cycles the three parts. For each allowed pair of parts the product is unique up to a scalar. Associativity of the **vertex operators** relates these scalars and allows simultaneous normalization. The weight-two product on its own is generally nonassociative.

**Deliverable.** Starting with [one lattice state](Notes/FollowTheTurn.md), write the shortest calculation that determines its twisted image and preserves the values of products. Mark the first use of lattice coordinates, the first use of higher weights and the first use of the one-dimensional spaces of products. Then ask which inputs can be recovered from the weight-two multiplication itself.

**A first result.** In a [seven-dimensional algebra](Notes/PairingControl.md), changing one coefficient leaves every product with one chosen state unchanged. Every nonzero vector in each of three planes still pairs up the other two. Yet no symmetry can cycle the planes. The sum of squared product lengths detects the difference. In the weight-two problem, [the second trace already forces this measurement to agree](Notes/PairingControl.md#what-to-ask-of-moonshine) once the common actions match. The third trace gives an explicit equation for the individual mixed products. Can that equation and the three length identities determine them up to compatible changes of basis? An inequivalent solution would give a specific test for the fourth trace.

A second control comes from the [two equal return times](Notes/HairFirstReturn.md) at squared lengths four and eight. Only one halfway map preserves multiplication. A successful explanation should say why.

## 4. Give the geometry a specific job

The [genus-18](Notes/Genus18.md) and [genus-19](Notes/Genus19Proof.md) drafts propose that possible competitors agree with Moonshine on many numerical tests. The fourth-order calculation needs the comparison only through genus 17, together with the passage to multiplication diagrams.

* An algebraic geometer could check the repeated boundary restrictions and generality of the marks in [the first argument](Notes/Genus18.md). Separately, check the simultaneous choices and collision multiplicities in the [six-mark pencil](Notes/MarkedPencil.md). The tight upper bound is $-448/4761$. The [review](AxisMoments/Genus19Review.md) isolates where generality matters.
* Before raising the genus again, name a specific missing algebraic identity and calculate what comparison would transfer it. The proposed genus-19 result gives 36 multiplication vertices in a closed diagram. It does not give arbitrary tensors with ten free indices. Even the [conditional estimates for three remaining scalars](AxisMoments/TenSlots.md) reach 38.

If a geometric step fails, state the last range still justified. The real maximum problem and the explanation of triality can proceed independently.

## What to leave for the next researcher

| If you have time for | A useful contribution |
|---|---|
| One computation | Reproduce the [rank example](AxisMoments/rank_test.py) and test a proposed improvement on both systems. |
| One proof check | Start from the statement of the [quadratic test](AxisMoments/Quadratic.md). Reconstruct the common-neighbor count and the use of signed weights independently. |
| A counterexample | List the exact identities it satisfies and the first it violates. The [positive averages without an axis](AxisMoments/Counterexample.md) and the [failure of tests on four slots](AxisMoments/LocalSupport.md) show why this matters. |
| A new idea | Name a consequence that can be checked in Moonshine and in a weaker example before assuming the answer. |

For each attempt, record the question, assumptions, first unsupported step, smallest example tried, and what survives. Include the code, input versions and exact output when a calculation matters. Distinguish an obstruction to a method from a counterexample to the conjecture. Have an independent reader attack the most exposed implication, then ask a fresh reader to derive it from the statement. If repeated checks give no new evidence, send that specific question to a human specialist.

**The most useful negative result would identify exactly what extra information a proof must use.** If two systems obey all the identities used so far and only one has the required axes, publish both and identify the first operation that distinguishes them.

[Current source archive](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) · [Earlier research handoff](README.md) · [Licenses and attribution](../LICENSING.md)
