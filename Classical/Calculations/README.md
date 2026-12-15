# Supporting calculations and checks

[Read the research papers](../Papers/README.md) · [Rendered edition](https://maraalexeev.github.io/monster-route-lean/papers.html)

Start with the papers for the current statements. The supporting notes include weaker interim bounds, adversarial tests, corrections and open questions. A pass in an audit refers to an independent AI calculation under its stated inputs. None of these drafts has a recorded human referee verdict. The Lean verification concerns a different theorem.

**[From the projective plane to two matrices](Plane/README.md)** · [Construction](Plane/FromFlag.md) · [Sign test](Plane/Signs.md) · [Group comparison](Plane/Comparison.md) · [Proposed centralizer proof](Plane/Centralizer3.md)

**[Finite group computations](Finite/README.md)** · [Two orbit counts](Finite/Action.md) · [The elliptic calculation](Finite/Primes.md) · [Which prime tests recover the marking?](Finite/Incidence.md)

**[Dimension before symmetry](Extremal/README.md)** · [Sharp bound](../Papers/Capacity.md) · [Character and design](Extremal/Equality.md) · [Finite version](Extremal/Cubic.md) · [Changing signs](Extremal/OddProducts.md) · [Relations among commutators](Extremal/Relations.md) · [Physical constraints](Extremal/Commuting.md)

## Reading paths

| Subject | Argument | What to check |
|---|---|---|
| Two interior energies | [Dimension bounds](TwoEnergies.md), [496 axes](EightAxes.md) | [Integer counts](EndpointReview.md), [mixed products](EightTraceReview.md), [binary geometry](EightGraphReview.md), [signs on the whole table](SignAudit.md) |
| Three interior energies | [Classification](../Papers/ThreeEnergies.md), [axes and rotations](../Papers/PottsFromTraces.md) | [Arithmetic](Three/README.md), [independent checks](Three/Review.md), [limits of scalar tests](Three/Control.md) |
| Genus twenty | [The K3 system](Middle.md), [moving net](NodalNet.md), [recursion](FlagRecursion.md), [marked node](TwelveFlags.md), [ten-branch calculations](ElevenFlags.md) | [Flag audit](ElevenFlagsAudit.md), [quartic test](QuarticVerification.md), [two residues](FinalCheck.md), [cycle-free alternative for further review](AlternateBalance.md) |
| Action on higher grades | [Weight three](PhysicalAction.md), [weight four](FourthAction.md) | [Trace and normalization audit](PhysicalAudit.md). The additional descendant blocks have a different review status. |
| Global maximum | [Two mixed sixth identities](GlobalSeven.md), [first bound](MaximumGap.md) | [Independent calculation and refinement](SixthAudit.md) |
| Paths | [Odd polynomial](Antipodal.md), [Hessian](Half.md), [coupled moments](SpectrumPI.md) | [Rational bound](MixedJointReview.md). The [complex extension](EighthPI.md) is exploratory. |
| Geometry of signs | [Twenty-four directions](Frame.md), [cycle](CycleReview.md), [balanced frames](CompatibleFrames.md) | [Parity](ParityReview.md), [motion](FlowAudit.md), [local obstruction](MatrixAudit.md) |
| Commutators | [Transport](SelectionPI.md), [closure](MeanClosure.md) | [Equality and the subalgebra](MeanAudit.md) |
| Conditional recognition | [Tricritical vector](Tricritical.md), [two vanishing traces](ZeroRows.md), [a forbidden label](FirstHigh.md) | [Fusion and signs](TriAudit.md), [moment tests](ZeroReview.md), [small supports](SupportAndKernelAudit.md) |

## Controls worth retaining

- A [cycle in the reference algebra](Frame.md) passes the tree sign tests through 23 inputs. It still fails commutation.
- A [theta quotient on a fixed elliptic curve](FourRaised.md) satisfies the directional degree bounds but violates a simultaneous collision test.
- The [two empty ends](MixedSplit.md) occur in the reference theory. Their absence cannot be used as a general hypothesis.
- A [charge-two spectrum](../AxisMoments/MixedMaximum.md) passes many averaged constraints. The [fourth-trace test](../AxisMoments/ChargeTwo.md) excludes it.

## Reproduction

Use Python 3 with assertions enabled. Work in this directory, keeping the rest of the repository in place. Some checks import the sibling AxisMoments directory. Scripts using SymPy or NumPy require those packages.

```sh
python3 -B endpoint_moments.py
python3 -B eight_checks.py
python3 -B quartic_closure.py
python3 -B forest_short.py
python3 -B four_raised.py
python3 -B global_sixth.py
python3 -B maximum_gap.py
python3 -B maximum_refinement.py
python3 -B mean_closure.py
python3 -B mean_audit.py
python3 -B fourth_action.py
```

For the independent joint moment test use `python3 -B mixed_joint_verify.py` with SymPy. Each script tests specified formulas. In particular the forest enumeration checks pencil degrees, leaving the geometry of the pencils to the reader. The analytic residue argument in the paper supersedes the numerical profile search.

To rebuild the article pages, run `python3 -B Classical/Papers/build.py` from the repository root with Pandoc 3 on the path or set the PANDOC environment variable. The generated pages use MathML and include their diagrams.

[Reuse and attribution](../../LICENSING.md)
