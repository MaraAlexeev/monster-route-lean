# Can multiplication force an Ising axis?

[Short argument](Pair.md) · [Fourth-order comparison](Fourth.md) · [Last commutator](AxisConstruction.md) · [Source of the extra symmetries](../GeometryAndSymmetry.md)

**Classical research draft · 11 December 2026.** AI-generated proofs and computations for human review. The existence question is open. These notes are separate from the Lean theorem in this repository.

## The idea in a minute

In Moonshine there are special directions called Ising axes. Each gives a symmetry that changes the signs of some states and fixes the others. Some of these symmetries carry an axis to one perpendicular to it. The two perpendicular axes give commuting copies of the Ising model. An [earlier argument](../Notes/Two-Ising-vectors.md) explains how such a pair can recover the Leech lattice. Different choices of the pair give different lattice descriptions of the same algebra. [A rotation relating the descriptions](../Notes/ThreePieces.md) accounts for symmetries beyond those of a single lattice description.

Can we start with the multiplication rules alone and deduce that such directions must occur? For the statements about Ising vectors, consider a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24 with no states of weight one and with a compact real form.

Remove the energy direction from the first nontrivial space. Multiplication and the inner product give a cubic form $f$ on the remaining 196,883 dimensions. The proposed [short argument](Pair.md) asks whether it can be written as

```math
 f(u,u,u)=\sum_a c_a\,(x_a,u)^3 ,
```

where $x_a$ is the component of a real Ising axis perpendicular to the energy direction. Even signed coefficients would suffice. If such a formula exists, the averages force one of the sign changes to send an axis to a perpendicular one. **Proving that the formula exists is the missing step.** Its validity in Moonshine supplies a test case.

## What we can prove under explicit hypotheses

| Starting point | Conclusion proposed for review |
|---|---|
| The cubic is a real linear combination of cubes of centered axes. | [A polynomial of degree three](Pair.md) forces a perpendicular pair. The computation needs no orbit sizes. |
| The closed multiplication diagrams through 32 vertices agree with Moonshine, and the real metric is positive. | [Three cuts of a single diagram](Fourth.md) give all 146 equivariant operators on the fourth symmetric power. One can assign consistent averages through degree eight, positive on squares through degree four, with the same rank as Moonshine. |
| The reference invariant tensors and their joins can be copied through eleven free indices. | [Two quadratic identities](AxisConstruction.md) force the coordinate operators to commute. Joint eigenvalues give actual points with the needed third moment. [An independent calculation](CommutatorAudit.md) checks the last step. |

**The second row does not give the third.** The number of vertices counts multiplications in a formula. The number of free indices counts inputs and outputs. A bound on one gives no automatic control of the other. The [proposed genus comparison](../Notes/Genus18.md) through genus 17 would give the closed-diagram hypothesis. An [independent review of genus 19](Genus19Review.md) found a point about the simultaneous choice of marked points worth clarifying. The fourth-order proof needs no genus-19 vanishing theorem.

### What failed and what to try next

* [Positive averages can exist with no axis](Counterexample.md). A real commutative algebra, even in the target dimension, passes the two quadratic axis equations in moment tests through degree twelve. A genuine solution would require a nonintegral number of coordinates to take a specified value. This example fails the stronger Moonshine trace conditions.
* [Looking at fewer than five tensor positions at a time](LocalSupport.md) cannot distinguish the required last component from three other components of the fifth tensor power. The calculation reduces the first possible connected tests to seven cycle patterns. The next direct experiment is to compute their actions on all four components.
* A different approach is to prove the [cubic span criterion](Pair.md#4-the-open-input) directly. It would suffice to understand homogeneous cubics vanishing on the real zero set of two quadratic equations. Any proof must use information absent from the counterexample.

## Reproducing the calculations

Use Python 3.9 or later with assertions enabled. The arithmetic uses the standard library. Run in this directory. These checks need no external data.

```sh
python3 -B pair_test.py
python3 -B check_axes.py --cross-check
python3 -B independent_hexagon.py
python3 -B counterexample.py
```

For the remaining tests use the [GAP Character Table Library](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html), [release 1.3.11](https://files.gap-system.org/pkg/ctbllib-1.3.11.tar.gz). Extract `ctbllib-1.3.11/data/ctomonst.tbl` and place the file as `ctomonst.tbl` in this directory. The parser in `molien.py` checks its SHA-256 digest. The table is external data and is not included here.

```sh
python3 -B molien.py
python3 -B local_support.py
python3 -B schur_check.py
python3 -B top_scalar.py
python3 -B seventh.py
python3 -B next_moments.py 7 8
python3 -B two_blocks.py
python3 -B fourth.py
python3 -B eighth.py
python3 -B local_words.py
```

The longer programs can take several minutes. [The early moments](AQuestionAboutAxes.md) and [their separate check](HexagonReview.md) explain the normalization. [The fourth-order proof](Fourth.md) gives the rank certificate and the arithmetic for the eighth moment. [The Schur complement calculation](SchurCheck.md) provides an alternative positivity check and exact spectral data.

In the polynomial outputs, `x` is one leaf, `(uv)` is the projected product of two branches, `E` pairs two branches, `T` applies the cubic to three, and `R` takes the trace of a cycle of multiplication operators. A space separates factors. The short list in `next_moments.py` deliberately ends with a **positive** residual in degree eight. The last diagram tested is linearly dependent. Its dependence has zero residual, which is a different calculation. The program `eighth.py` adds the missing diagram. The final determinant in `fourth.py` should be $37907$ modulo $1000003$.

These programs check arithmetic conditional on the inputs and the mathematical reductions. They cannot verify the proposed geometric vanishing, the existence of a competing algebra, or the missing span condition.

[Return to the project](../../README.md) · [Licenses for reuse](../../LICENSING.md)
