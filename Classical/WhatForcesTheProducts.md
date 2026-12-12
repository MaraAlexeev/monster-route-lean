# What forces the extra symmetry?

**Classical results for human review · 11 December 2026**

[Physics tests and the lattice saddle](PhysicsTests.md) · [The short proof](Notes/MixedRigidity.md) · [The sharp result](Notes/ThirdTrace.md) · [The research plan](ResearchPlan.md) · [How to reproduce the checks](#how-to-reproduce-the-checks)

A construction of Moonshine starts with two kinds of states. Some come from a lattice. Others are added in a step called twisting. The Monster contains symmetries that take one kind to the other. **Why does multiplication allow that exchange?**

At the first excited level, the two kinds of states can be divided more finely. In suitable coordinates there is a common space $U$ and three pieces $A,B,C$.

| Common space | Lattice piece | First twisted piece | Second twisted piece |
|---:|---:|---:|---:|
| 49,428 | 49,152 | 49,152 | 49,152 |

Equal dimensions make it possible to exchange three vector spaces. A symmetry has to preserve every entry of their multiplication table. Here is a way to see how restrictive that is.

## Erase part of the table

Keep the inner product, the four spaces, their product destinations, the multiplication on $U$ and the action of $U$ on each piece, all as in the Leech construction. Erase the values of products between different pieces. For instance, we know that a vector in $A$ times one in $B$ lands in $C$. We want to know **which vector in $C$**.

Multiplication by a state $a$ is a linear transformation $L_a$. Applying two such transformations and taking the trace gives a numerical test. For $a$ used twice, this number is the sum of the squared lengths of its products with the members of an orthonormal basis.

There is an exact way to fool every test of this kind. Pick a single lattice line and reverse its contribution to the erased products. Even the two-input traces using *different* states remain unchanged. We get a different multiplication table that passes all these tests.

**A third multiplication detects the change.** Choose two neighboring lattice lines and a state of the common algebra relating them. A trace of the form $\operatorname{tr}(L_a L_u L_{a'})$ compares the two lines. A sign change at just one end reverses a nonzero contribution. The harder question is whether more complicated changes could escape *all* these comparisons.

Under the stated assumptions our proposed answer is no. The [proof with third traces](Notes/ThirdTrace.md) combines the comparisons into an inequality. The known table attains equality. The equality case forces every missing product to agree with that table up to a single common sign. Reversing one entire piece removes that sign. [The shorter proof](Notes/MixedRigidity.md) reaches the same conclusion using traces of up to four multiplications.

Now suppose we can cycle the three pieces in a way that preserves the common action and returns every state after three turns. The rotated table must meet the same trace identities. So the only possible discrepancy is the common sign. Three reversals would still give a reversal, whereas three turns give the original table. **The sign must be positive. The turn preserves the entire multiplication.**

The rotation itself is classical. The [construction of the common action](Notes/ThreePieces.md) explains its origin. The argument above separates what is needed to specify the rotation from what forces the remaining products to agree. The trace laws are extra information about multiplication, supplied here by [Norton's formulas as given by Matsuo](https://arxiv.org/pdf/math/0007169#page=16). The modified table used to test the second traces is a small change to an algebra. We do not claim it defines a vertex operator algebra.

## Where the deeper question begins

Why should the required pieces be present at all? Start with a strongly rational holomorphic vertex operator algebra of CFT type, central charge 24, no states at weight one and a compact positive real form. We have not shown that it must admit the Leech decomposition. A possible way forward is to force two perpendicular Ising vectors, special directions carrying a simple part of the energy. [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) would then identify the theory. The work on the other three questions tests different ways to reach that point.

### Can multiplication force a large enough maximum?

The function $q(u)=(u^2,u)$ on unit vectors measures how much of the square points back along the original direction. A value above $\sqrt{80/7}$ would force an Ising vector at the global maximum. We obtain a [lower bound of $\sqrt{20/13}$, strictly exceeded](AxisMoments/MixedMaximum.md), from modularity of two commuting energies. This uses the whole theory.

The new seventh-order identity rules out [the old example at charge two](AxisMoments/RealDegree.md#3-a-control-for-an-attempted-lower-bound). A replacement list of integer multiplicities passes it and 54 additional equations on sums of squared products. The list survives the [next energy level](AxisMoments/ThermalTest.md). Three specific tables of squared products fail [stronger matrix tests](AxisMoments/MatrixTest.md). Any realization of the list would have to contain a further direction determined by its multiplication.

### How much do finite averages tell us about actual axes?

In Moonshine we tried to recover the ninth average of the axis coordinates by combining multiplication diagrams. [Every expression through nine cubic vertices fails](AxisMoments/Ninth.md). The exact projection misses about 30.7% of the squared norm. The next possible cost is eleven. There are just three invariant directions outside the tested span.

We can also ask for only the part of the average needed to protect one large space of quartic polynomials. The [reduction to five maps](AxisMoments/CancellationAudit.md) gives a sufficient test, conditional on the earlier diagram comparison. [Two of the five maps are independent](AxisMoments/FirstTwo.md). Even a successful five-map test would protect only the first step where higher-degree cancellations could destroy the rank bound. The [two small counterexamples](AxisMoments/RankTest.md) explain the remaining danger.

### How much geometry is needed?

The [shorter proof for genera 17 and 18](Notes/BoundaryAudit.md) keeps the vanishing that occurs when a genus-one component attaches. This permits ordinary hyperplane sections in place of the more complicated moving curves. The same choice deals with three of four coefficients in the [six-mark step for genus 19](Notes/MarkedPencil.md). The remaining coefficient involves variation in both directions at once.

A tempting way to settle it gives a negative degree but leaves too few parameters to test a general pair of points. Even passing to larger pure multiples of the hyperplane fails under the same estimates. This explains the role of the different linear system in the existing genus-19 draft.

## What would be most useful to check?

* **For an algebraist**, try to break the [equality argument](Notes/ThirdTrace.md#3-the-equality-case-of-an-inequality-for-vector-fields) or weaken the assumption that the entire common action is known. The trace threshold concerns a fixed grading and fixed common products.
* **For a conformal field theorist**, test whether the surviving charge-two spectrum can satisfy the unsummed identities on individual vectors. Check the use of two-variable modularity in the [seventh-order identity](AxisMoments/MixedMaximum.md#a-degree-seven-test).
* **For a computational mathematician**, determine whether the five maps in the [spectral test](AxisMoments/CancellationAudit.md#a-candidate-list-of-five-maps) are independent. A failed determinant would rule out this choice of five maps.
* **For an algebraic geometer**, check the pullback of the elliptic-tail divisor and the coverage by [moving pairs](Notes/BoundaryAudit.md#test-partners-together). Then focus on weights $(3,3)$ in the [more difficult family](Notes/MarkedPencil.md#3-coverage-and-collisions).

## How to reproduce the checks

Run from the repository root with Python 3.9 or later and assertions enabled.

```sh
python3 -B Classical/Notes/check_triality.py
python3 -B Classical/Notes/check_mixed_rigidity.py
python3 -B Classical/Notes/check_third_trace.py
python3 -B Classical/Notes/check_boundary.py
python3 -B Classical/AxisMoments/mixed_maximum.py
python3 -B Classical/AxisMoments/ninth.py
```

The last command verifies the exact residual from the saved Gram matrix. [Full graph and character calculations](AxisMoments/README.md#reproducing-the-calculations) require the external GAP table. The [first two maps](AxisMoments/FirstTwo.md#arithmetic-check) include a separate arithmetic check.

**Review status.** These are AI-generated classical arguments. Independent AI reviewers tried to falsify the trace and geometric arguments, the modular calculation and the finite rank reduction. The scripts check specific calculations. They do not establish all the mathematical premises. Human review and any priority assessment remain outstanding. These proposals are separate from the [Lean theorem about specified paths](../README.md#check-the-proof).

[Earlier results](README.md) · [Source archive](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) · [Licenses and reuse](../LICENSING.md)
