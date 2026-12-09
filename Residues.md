# What Lean checks in the prime argument

The [paper proof](PaperProof.md#6-prime-moves-between-quiet-theories) pairs each twisted trace with a value of the Weierstrass function. If we use just one average over all generators, we lose the ability to bound one specified twisted row. Lean keeps one equation for every unit.

## The result on ordinary modules

[PrimeCurrent](VOAProof/PrimeCurrent.lean) gives the precise weight required for the reflection. The degree $1-1/p$ part of $W_{1,-1}$ is nonzero. [ReflectingWeight](VOAProof/ReflectingWeight.lean) gives its dimension, one. These are the weight spaces of the given family of LeanVOA ordinary lowest-weight modules over the fixed algebra.

The algebra must be $C_2$-cofinite of central charge 24. The modules must have the split weight residues, positivity off the vacuum, vacuum dimension one and no currents on either axis. The sole modular assumption is the normalized inversion law on their ordinary characters. [ModuleCharacters](VOAProof/ModuleCharacters.lean) proves convergence from LeanVOA’s growth theorem by specializing to the vacuum insertion. It reindexes from each module’s own lowest weight to the common denominator and identifies the sums with LeanVOA’s `qEvalAt`.

The [main paper](PaperProof.md) uses published theorems to obtain these inputs. In Lean we still have to supply them on a suitable family for each actual prime move.

## From modular transformations to an equation

[SplitFourier](VOAProof/SplitFourier.lean) converts the split character matrices to permutations of the two trace labels. [TorsionPairing](VOAProof/TorsionPairing.lean) shows that pairing two arrays with these transformation laws gives a holomorphic function of weight two on the upper half-plane.

The key analytic step is particularly short. [UpperPrimitive](VOAProof/UpperPrimitive.lean) pulls a primitive back from the disk. [WeightTwoPeriod](VOAProof/WeightTwoPeriod.lean) proves that the primitive changes by constants under inversion and translation. Inversion fixes $i$, so its constant is zero. The product of inversion and translation has order three, so the translation constant also vanishes. This proves the zero integral even when there is a pole at the cusp.

[HorizontalMeans](VOAProof/HorizontalMeans.lean) reads a coefficient by integrating on $\tau=i+px$ for $0\le x\le1$. Integrating is a continuous linear operation on continuous functions with locally uniform convergence. This lets the proof treat infinite tails directly, without a formal multiplication of two Laurent series.

## Where the auxiliary functions come from

[TorsionLattice](VOAProof/TorsionLattice.lean) identifies the lattice sum with Mathlib’s Weierstrass function. [TorsionSections](VOAProof/TorsionSections.lean) proves both substitutions, keeping track of integer lifts. The zero label gives zero by the convention for division in Lean. This is exactly the omitted term in the paper.

[HorizontalLattice](VOAProof/HorizontalLattice.lean) groups the absolutely summable **differences** along horizontal lines. Splitting the two infinite lattice sums before taking differences could invalidate the calculation. [StripLift](VOAProof/StripLift.lean) evaluates each noncentral line by a geometric series. [LatticeModel](VOAProof/LatticeModel.lean) identifies the result with a holomorphic function on the disk in the variable $t=\exp(2\pi i\tau/p)$.

For a moving point the two progressions begin at $u$ and $p-u$. The constant can be left unevaluated. On the horizontal row the vacuum makes degree $p$ matter. There the coefficient is $s+s^{-1}-2$ with $s=e(rb/p)$. [LambertModel](VOAProof/LambertModel.lean) proves both bounds on the omitted powers, using [LambertLines](VOAProof/LambertLines.lean) and [LambertCut](VOAProof/LambertCut.lean). [DiskTail](VOAProof/DiskTail.lean) turns the holomorphic remainders into convergent series of continuous functions.

## What the equation forces

[PrimeResidueIdentity](VOAProof/PrimeResidueIdentity.lean) combines the period and Fourier arguments. Its inputs are stated separately for the two functions. In particular, there is no assumption about the constant term of their product. [PrimePhasesSum](VOAProof/PrimePhasesSum.lean) cancels the phases and counts the two geometric series separately, including at two. [PrimeRays](VOAProof/PrimeRays.lean) chooses the inverse of each row label and proves the unique simple pole.

[PrimeCharacterDepth](VOAProof/PrimeCharacterDepth.lean) proves equality of opposite multiplicities by applying inversion twice. [ScalarCharacters](VOAProof/ScalarCharacters.lean) derives holomorphy and horizontal convergence from scalar convergence and obtains translation directly from the weight residues. [ModuleGrades](VOAProof/ModuleGrades.lean) reads the coefficients as dimensions of ordinary weight spaces. A conformal embedding into a quiet endpoint forces the corresponding axis to be quiet.

[QuietPrime](VOAProof/QuietPrime.lean) assembles the analytic argument. Its theorem `quiet_prime` has no auxiliary torsion hypothesis. It takes the character data and modular laws as explicit inputs. There are several ways to obtain the normalized inversion law.

## Recovering inversion

The shortest [paper alternative](FusionMatrix.md) uses the two holomorphic endpoints together with Huang’s fusion eigenvector theorem. [SourceTrace](VOAProof/SourceTrace.lean) checks the passage from a conformal inclusion with a graded splitting to the sum of the actual one-point traces. [FusionShift](VOAProof/FusionShift.lean) proves that the integer fusion coefficients on the split support are one given simultaneous diagonalization, the unit and the vacuum pairing. The upstream genus-one import and the application to a common family need separate verification.

The [mixed cube](OneCube.md) avoids the genus-one fusion theorem at the cost of one more extension of central charge 72. [CubeGrades](VOAProof/CubeGrades.lean) checks the support and integrality. [CubeKernel](VOAProof/CubeKernel.lean), [CubePermutation](VOAProof/CubePermutation.lean) and [CubeLabel](VOAProof/CubeLabel.lean) recover the common additive permutation. [ActualTests](VOAProof/ActualTests.lean) supplies pointwise spanning and translation. [CubeInversion](VOAProof/CubeInversion.lean) proves normalized inversion of the actual characters and the exact dimension one under the stated spectrum and simplicity conditions, quiet axes and realization of the source and cube traces. The latter two conditions allow the holomorphic witness to depend on the test. [LayerDecomposition](VOAProof/LayerDecomposition.lean) reads a trace realization from finite diagonal blocks. It permits mixing between distinct joint grades with the same total weight.

The earlier [three-extension argument](ThreeExtensions.md) remains available through [CurrentFromExtensions](VOAProof/CurrentFromExtensions.lean).

[HolomorphicInversion](VOAProof/HolomorphicInversion.lean) verifies the holomorphic one-point transformation at any central charge and square weight. [ThreeForms](VOAProof/ThreeForms.lean) and [ThreeSpan](VOAProof/ThreeSpan.lean) recover an additive permutation from the three invariant forms and separating tests. [ThreeLabels](VOAProof/ThreeLabels.lean) determines its matrix once two entries are known. [ThreeNormalize](VOAProof/ThreeNormalize.lean) shows how a vacuum limit and horizontal comparison determine those entries. [RecoverSplit](VOAProof/RecoverSplit.lean) converts the label law back to normalized inversion.

These are individually checked modules. Their printed axiom lists are in the [verification record](VOAProof/verification.txt). Axioms and theorem hypotheses answer different questions. The check does not by itself construct an orbifold, its modular representation, or its extension fields.

The separate [joint check](QuietChecks/README.md) applies this result to the very ordinary modules of the rank-one mirror proof. With its extension and comparison hypotheses, the two quiet endpoints are isomorphic.
