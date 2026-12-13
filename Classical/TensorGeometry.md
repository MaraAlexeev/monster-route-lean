# Can arithmetic tensor geometry force a first symmetry?

[Research handoff](../ResearchStatus.md) · [Literature survey](ResearchConnections.md) · [Checks](Notes/check_tensor_arithmetic.py)

**13 December 2026 · Classical research proposals for human review**

A symmetry of a multiplication table is a change of coordinates that leaves every product unchanged. In Moonshine there are extraordinarily many such changes. Suppose we knew only the general rules of the theory. **Could we prove that even one nontrivial change of coordinates must work?**

We do not yet have that existence proof. We found two ways to turn partial information into an exact symmetry, and a counterexample to a simpler idea.

| What we start with | What the argument gives | What we still need |
|---|---|---|
| A symmetry of the full table modulo 25 that moves something modulo five | [An exact symmetry in characteristic zero](Notes/LiftTable.md) | A suitable integral table and a reason such a map exists |
| Comparisons of many copies with controlled errors and detectable motion of a copy | [An exact symmetry on one copy](Notes/PowerDescent.md) | Actual linear maps that do more than permute copies |
| A proposed special vector passing two equations modulo five | [56 candidates in a small part of Moonshine](Notes/FivePlanes.md) | 48 fail an energy test. The other eight lift to real energy vectors, but none has the required order-three spectrum |

Here a candidate is a strongly rational holomorphic vertex operator algebra at central charge 24 with no weight-one states. The first nontrivial space, at weight two, has dimension 196,884. Removing the energy direction leaves a symmetric three-index array $f(x,y,z)=(xy,z)$ on 196,883 dimensions. Its entries, the metric and the energy direction determine multiplication. The arguments about lengths assume a positive real form.

An orthogonal symmetry of this array preserves the weight-two table. Passing to a symmetry of the full theory uses the separate [reconstruction argument](Notes/Orbifold-next.md). Finding one symmetry would still leave the question of how the full group arises.

## What the new tensor geometry says

[Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L58) assigns costs to sharing an index between points. Put three points at the corners of a unit equilateral triangle. An index with $d$ possible values shared by two points costs $\log_2 d$. Sharing it among all three costs $\tfrac32\log_2 d$.

[Arithmetic tensor geometry, first theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L267) considers how well **products of shared indices** can be approximated if one allows both a small ordinary error and a divisible error. A general multiplication table has no given decomposition of this kind. The [adelic comparison paper](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/README.md) also has additional arithmetic hypotheses. We found no theorem there furnishing the required change of coordinates.

The three questions below use the distinction between size, divisibility and actual linear maps. Our proposed proofs use the project's trace equations. They do not depend on the correctness of the new preprints.

### A direct obstruction to the cheapest construction

Suppose a single product of shared indices on those three points produces $f^{\otimes m}$ by separate linear maps, without auxiliary points. Write $D=d^m$ with $d=196883$. Let $D_i$ be the dimensions at the three points, dropping any local factors supported at only one point. The cost is $\tfrac12\log_2(D_1D_2D_3)$, by counting each index once for every point sharing it.

Each $D_i\ge D$ since each flattening of the target has full rank by the second trace. Equality at all three points would make all three maps invertible. A shared pair of size greater than one admits a nonscalar diagonal rescaling on one end and its inverse on the other, leaving the third point unchanged. An index shared among all three admits the same operation on any two ends. Conjugation by the proposed maps would transport this symmetry to the target.

But the [exact comparison result](Notes/PowerDescent.md#5-exact-comparisons-at-any-finite-power) shows that fixing an entire factor pointwise leaves only scalar freedoms on the other two. Thus at least one $D_i>D$. This strictly excludes the cheapest exact construction at every positive finite power. The bound alone allows a vanishing extra cost per copy and gives no asymptotic separation.

## 1. Why modulo 25 is worth trying

Taking remainders lets us replace exact equations with a finite problem. For the full multiplication table the change from five to twenty-five has a practical advantage. Once a candidate symmetry modulo five is chosen, the equations for its next digit are **linear**. Under the trace identities and integrality hypotheses, solving that one system suffices for every later digit.

The [correction proof](Notes/LiftTable.md) uses an earlier calculation that eliminates all infinitesimal changes except rotations. It keeps track of the factors lost when dividing by the constants in that calculation. At a good prime of residue characteristic at least 17, even the first digit suffices. In fact, [the orthogonal symmetry groups agree](Notes/LiftTable.md#at-a-good-prime-the-symmetry-groups-agree) over the respective algebraic closures. Passing to a finite field can simplify the search. It cannot create the missing symmetry at such a prime.

[Carnahan's integral construction](https://arxiv.org/abs/1710.00737) lets us study known Moonshine arithmetically. We cannot assume the same integral structure at five for a hypothetical different theory. The [finiteness argument](Notes/Local-algebra-next.md#from-rigidity-to-finiteness) would give algebraic models, hence integral tables with perfect metric away from finitely many primes.

## 2. What many copies can tell us

Imagine a transformation of a million copies. A permutation of the copies always preserves multiplication and tells us nothing about symmetry within one copy. There is a second trap. On one whole factor of dimension $D$, reflect one unit vector and fix its orthogonal complement. Apply the identity on the other two factors. All tensor costs invariant under invertible local maps agree exactly. Yet the relative change in the tensor is $2/\sqrt D$ by the second trace, and the transformation fails to preserve it at every finite $D$.

The [many-copy argument](Notes/PowerDescent.md) isolates the original copies using a spectral gap independent of their number. A maximal value of the cubic then forces the image of one direction to concentrate in one copy. The noncommutation of multiplication operators forces all other directions to follow. The argument works with a small relative error and, under an explicit spacing condition, a second divisible error.

The test asks whether the change moves the multiplication operators of a particular copy a detectable distance from **every** simple relabeling. A rank-one reflection can have a large effect on a single vector while failing this test.

## 3. A false positive in the actual Monster construction

The [earlier formula](Notes/OneRotation.md) for the three-state Potts energy operator suggests looking for a vector whose square is zero modulo five and whose pairing with the energy direction is two. The [finite experiment](Notes/FivePlanes.md) uses two disjoint triangles of Leech lattice vectors. Their multiplication spans just twelve dimensions.

Of the 56 solutions over the five-element field, eight give genuine real Virasoro energy vectors of central charge $4/5$. The multiplicity of one eigenvalue modulo five distinguishes all eight from the target. It is **140,964 instead of 137,839**. The difference is 3,125, so a trace modulo five misses it. The characteristic polynomial retains it.

The experiment concerns these twelve dimensions. It does not exclude a solution elsewhere or settle the stronger question about a closed 66,150-dimensional subalgebra. A [separate artificial example](Notes/FivePlanes.md#a-separate-obstruction-even-for-closed-subalgebras) shows why closure, a positive invariant form and the first trace alone do not settle that question.

## The next question

**Follow-up, 13 December.** [Two generators and the first symmetry](FiniteSymmetry.md) reduces the finite search to finding a second pair with the same record. The [counterexample at 19](Notes/Asymmetric19.md) passes that generation test and the first three mixed traces. The fourth trace rules it out. A [separate sign test](Notes/PairCount.md#4-a-second-test-for-a-sign-change) works at a proposed fixed vector with simple spectrum.

**At a good prime, what forces a nonidentity symmetry of the reduced multiplication table?** A useful first experiment would test an order-two sign change. A decomposition into two orthogonal parts gives such a symmetry exactly when all cubic entries with an odd number of negative inputs vanish. The [earlier real estimate](Notes/FirstOrbit.md) measures how small those entries must be. The arithmetic test asks for simultaneous vanishing in a finite field, with the extra linear check at five. A successful argument must produce the decomposition.

## Review and reproduction

Separate AI reviewers checked the lifting constants, the tensor comparison and the lattice examples. Independent counts agreed. Review changed the interpretation of the eight lifts and prompted a check using the whole characteristic polynomial. These are research drafts. Human review and formal verification of the new claims remain open.

Run from the repository root with Python 3.9 or later and assertions enabled.

~~~sh
python3 -B Classical/Notes/check_local_rigidity.py
python3 -B Classical/Notes/check_tensor_arithmetic.py
~~~

The first script checks the six contractions used in lifting. The second checks arithmetic bounds, enumerates all $5^6$ vectors on one plane and combines the solutions on two planes, then reconstructs the spectral counts by exact fractions. Neither script constructs a symmetry of an unknown table.
