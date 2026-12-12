# Where could the first symmetry come from?

**12 December 2026 · Classical arguments for human review**

[Read on GitHub Pages](https://maraalexeev.github.io/monster-route-lean/symmetry.html) · [Technical index](AxisMoments/README.md) · [Earlier investigations](Notes/README.md)

The Monster is the full symmetry group of a mathematical structure called Moonshine. Its first nontrivial multiplication table lives in 196,884 dimensions. A symmetry can mix the coordinates, but it must preserve every product. **Why should even one nontrivial transformation work? Why should so many work?**

Start with the same basic energy constraints as Moonshine. How much symmetry follows from the multiplication laws?

* **Without assuming any symmetry.** The next two energy levels have exactly enough space for two families of products. This forces [rigidity](#why-dimension-matters). Up to orthogonal changes of coordinates, only finitely many multiplication tables remain possible. A rigid table could still have only the identity as a symmetry.
* **Starting with one special direction.** A single stationary point of the right kind, even a saddle, would [identify Moonshine](#one-stationary-point). In the most informative case, multiplication on a smaller space determines 306,936 complex lines. Each supplies three sign changes in the original theory. We can then exhibit three independent commuting rotations of order three.
* **What is missing.** Do the restrictions in the first argument force a direction of the kind used in the second? We have no proof. A [counterexample to a weaker claim](#what-the-failed-tests-tell-us) shows why dimension and positivity alone leave too much freedom.

**If you read one argument**, try [the reconstruction in 783 dimensions](#why-there-are-306936-lines). It stands on its own as a question about a complex cubic. The most important point to check is how simultaneous eigenvectors become actual squares.

The arguments below are AI-generated research proposals. Separate AI reviews and exact calculations support particular steps. Human review is outstanding. The [Lean theorem](../README.md#check-the-proof) concerns paths built from lattice theories by specified operations. It does not establish these proposals or general uniqueness of Moonshine.

## The question in precise terms

Let $`V`$ be a strongly rational holomorphic vertex operator algebra of CFT type with central charge 24, $`V_1=0`$, and a compact real form with a positive invariant inner product. Give the vacuum norm one. On the real weight-two space $`B`$ set

```math
xy=x_{(1)}y,\qquad Q(x)=(x^2,x).
```

The grading counts energy. There is only the vacuum at weight zero and nothing at weight one. The character fixes the dimension at weight two. The total energy vector $`\omega`$ accounts for one direction, leaving 196,883 perpendicular to it. Invariance makes $`(xy,z)`$ symmetric in all three variables, so the cubic $`Q`$ determines multiplication by polarization.

A vector $`p`$ with $`p^2=2p`$ gives a part of the energy with central charge $`2(p,p)`$. At charge $`1/2`$ we call it an **Ising vector**. Its associated sign change acts according to which representations of that part occur. The sign changes used below are symmetries of the whole vertex algebra.

There is a useful stopping point. [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) show that under these hypotheses two perpendicular Ising vectors identify $`V`$ with Moonshine. The [identification of its automorphism group](https://arxiv.org/pdf/2508.01037#page=25) then gives the Monster. This explains why a calculation producing just two vectors can answer a question about the full group.

## Why dimension matters

Take pairs of vectors perpendicular to $`\omega`$. The vertex algebra provides two ways to combine them into new primary states, meaning states independent of descendants from lower weights.

* Antisymmetric pairs give states at weight three. There are at most **21,296,876** independent outputs.
* Symmetric combinations of pairs whose ordinary products sum to zero give states at weight four. There are at most **842,609,326** independent outputs.

At first these are only upper bounds. The key is that the errors in the two counts depend on the *same* unknown trace. They enter with opposite signs.

Here is the calculation in outline. Let $`R,G`$ be the Gram matrices of the two families, and $`r_3,r_4`$ the two upper bounds. Set $`a=45/169`$. Write $`P_H`$ for orthogonal projection onto the image of $`H`$. The first two [Norton–Matsuo trace identities](https://arxiv.org/pdf/math/0007169#page=16) give

```math
\begin{aligned}
 &a\|R-282P_R\|^2+\|G-54P_G\|^2\\
 &\qquad+\|E\|^2+2\|D\|^2\\
 &=a\cdot282^2(\operatorname{rank}R-r_3)\\
 &\qquad+54^2(\operatorname{rank}G-r_4).
\end{aligned}
```

Here $`E`$ measures the error in the predicted block of the third trace and $`D`$ its mixing with the remaining symmetric tensors. The [derivation](AxisMoments/RankIdentity.md#a-sum-of-squares) defines both blocks before assuming any higher traces. The factor $`a`$ cancels the unknown term. The left side is nonnegative and the right side is nonpositive.

Every square vanishes. Both maps fill their targets, and each Gram matrix is a scalar multiple of a projection. This recovers the third and fourth mixed traces. In the [infinitesimal calculation](AxisMoments/RankIdentity.md#finitely-many-tables-still-no-guaranteed-symmetry), after removing coordinate changes, a nonzero variation would require a Rayleigh quotient of 899 where the upper bound is 155. Thus each table is isolated up to coordinates. Compactness gives finiteness.

**Why rigidity leaves a question.** Fix the three side lengths of a triangle. They determine its shape up to isometry. Yet if all three lengths differ, the triangle has no symmetry except the identity. Likewise, a finite list of possible multiplication tables tells us very little about the symmetries of any one table. What further consequence of the projection identities could force the first symmetry?

[Full rank argument](AxisMoments/RankIdentity.md) · [Coefficient check](AxisMoments/rank_identity.py) · [What fails without the ranks](AxisMoments/StrictNorton.md)

## One stationary point

On the unit sphere $`Q(x)`$ measures the component of $`x^2`$ along $`x`$. A stationary point satisfies $`x^2=Q(x)x`$. For positive $`Q(x)`$ put $`p=2x/Q(x)`$. Its charge is $`8/Q(x)^2`$. Thus the proposed test is particularly short.

```math
 p^2=2p,\qquad 2(p,p)\in\{4/5,6/7\}.
```

Equivalently, by the [unitary list](AxisMoments/TriangleAlgebra.md#1-from-critical-values-to-small-central-charges), find a stationary value strictly between $`\sqrt{224/25}`$ and $`\sqrt{80/7}`$. Merely passing through the interval does nothing. Even a proof that the global maximum is 4 would leave the existence of this stationary point open.

**Why a saddle helps.** The argument first deals with the parity of the representations of $`p`$. In one branch an involution leads directly to the Leech lattice. In another, a sign on the fixed algebra replaces $`p`$ by a vector of the same charge with only even labels. This [replacement step](AxisMoments/TwoCharges.md#removing-odd-labels) uses twisted modules and needs careful review.

For the resulting charge-$`6/7`$ case, there are two directions of energy $`4/3`$. They prevent a maximum. On their plane the traces force a harmonic cubic. After a rotation its restriction to the circle is

```math
 \frac{10\sqrt{2}}{9}\cos(3\theta).
```

It has three maxima separated by 120 degrees. At each peak the square has the same component $`c`$ in the zero-energy space of $`p`$. A sharp inequality forces $`c^2=10c/3`$ and $`\|c\|^2=10/9`$. So $`3c/5`$ has precisely charge $`4/5`$. The three peaks also give three Ising vectors, though they are not perpendicular.

At charge $`4/5`$ the even spectrum gives a strict local maximum of height $`\sqrt{10}`$. The [three-state Potts construction](AxisMoments/TriangleToMoonshine.md#two-useful-limits) supplies one order-three rotation $`g`$. Its action splits the space into smaller pieces. In the energy-$`2/3`$ part, take one eigenspace for a nonreal cube root of unity. Its complex dimension is **783**.

[Full two-charge argument](AxisMoments/TwoCharges.md) · [The mixed products in 783 dimensions](AxisMoments/PottsCubic.md) · [Earlier triangle criterion](AxisMoments/TriangleToMoonshine.md)

## Why there are 306,936 lines

We can now ask a finite-dimensional question without using vertex algebras. Let $`T`$ be a symmetric complex trilinear form on a Hermitian space $`S`$ of dimension 783. In orthonormal coordinates define

```math
\begin{aligned}
 (x\ast y)_i&=\overline{\sum_{j,k}T_{ijk}x_j y_k},\\
 K(X)_{ij}&=\sum_{a,k,l}\overline{T_{ail}}T_{ajk}X_{kl}.
\end{aligned}
```

The [Potts calculation](AxisMoments/PottsCubic.md#the-mixed-identity) gives two laws on matrices, with $`J(X)=\operatorname{tr}(X)I`$.

```math
 K(I)=98I,\qquad K^2=10K+11\,\mathrm{Id}+11J.
```

Do these laws alone force the existence of roots, vectors satisfying $`\|r\|=3`$ and $`r\ast r=10r`$? [Gerald Höhn's Conway–Parker algebra](https://arxiv.org/pdf/2609.33331#page=26) provides the comparison example. The proposed converse does not assume that the unknown cubic is isomorphic to his.

### Recover coordinates before finding the vectors

If the desired root squares formed a basis of $`W=\operatorname{Sym}^2 S`$, we could multiply each basis element by the scalar $`\bar r_i r_j`$. These operators would be diagonal and hence commute. Reverse the order of construction. Build candidate operators from $`T`$ alone, prove they commute, then read off the roots from their joint eigenvectors.

The first useful observation is elementary graph theory. To test a proposed tensor identity, square the norm of its error. Terms with at most six cubic factors on each side produce closed diagrams with at most twelve vertices. Every vertex has degree three, and each edge joins a copy of $`T`$ to a copy of its complex conjugate.

![A vertex with three neighbors and six possible second neighbors. Without a double edge or a square, all seven teal vertices must be distinct.](AxisMoments/seven-vertices.svg)

A double edge simplifies by the first law. In its absence, if there were no square, six distinct vertices would lie two steps from the starting vertex. Including the start, that makes seven of the same color. Both colors have the same size by counting edges, so the graph would need **at least fourteen vertices**. Thus every nonempty diagram under consideration has a double edge or a square. The second law simplifies a square. This proves that these small calculations agree with the comparison example.

### The step that gets past twelve vertices

Commutativity appears to need a longer calculation. Instead, write a product of three maps in two ways. In one grouping the middle index can trade places with either of two row indices. In the other it can trade with either of two column indices. Those exchanges generate all permutations of the five indices. In particular transposing the product leaves it unchanged, while transposing the factors reverses their order. The resulting [three-factor identity](AxisMoments/RootExtraction.md#five-symmetric-slots-give-commutativity) gives commuting coordinate operators.

The operators are closed under adjoints for a positive metric. For each joint eigenvector $`Z`$, the eigenvalues form a positive matrix of trace nine whose two-by-two minors vanish. It therefore has entries $`\bar r_i r_j`$. A sum of positive rank-one matrices then forces $`r\otimes Z`$ to be fully symmetric. This implies $`Z`$ is proportional to $`r\otimes r`$. A final trace equality gives the root equation after a phase adjustment.

Now the number has an explanation. Each basis vector gives a distinct line, and the [pair bound](AxisMoments/RootLaw.md#pairs-of-rays) excludes any others.

```math
 \dim W=\frac{783\cdot784}{2}=306{,}936.
```

Each complex line supports exactly three roots, differing by cube roots of unity. The total is **920,808 roots**. A separate application to the comparison example [addresses all solutions of the root equations](AxisMoments/RootLaw.md), a distinction drawn in [Höhn's Remark 2.24](https://arxiv.org/pdf/2609.33331#page=27).

[Complete reconstruction](AxisMoments/RootExtraction.md) · [Direct diagram check](AxisMoments/root_graphs.py) · [Moment and angle checks](AxisMoments/root_counts.py)

## From lines to symmetries

Return to the vertex algebra. The [Ising construction](AxisMoments/PottsRoots.md) assigns each root a real Ising vector and its sign change $`\tau_r`$. Each sign reverses $`g`$ by conjugation. A pair of signs therefore has a product commuting with $`g`$. The angle between the roots determines what else that product does.

Here is one place where the large number of lines does real work. For an orthogonal pair of roots $`r,s`$, the fourth moment gives exactly 3,240 lines meeting both nonorthogonally. Choose representatives so that their inner product with $`r`$ is one. The pairing with $`s`$ takes three possible values, so one class contains at least 1,080 vectors. A common antiunitary symmetry fixes these representatives, making their mutual inner products real.

If no two in the class were perpendicular, all off-diagonal entries of the Gram matrix would be one. Its diagonal entries are nine. This matrix has full rank, impossible for 1,080 vectors in 783 dimensions. Thus a second perpendicular pair $`u,v`$ exists. After a phase choice, every pairing between the two pairs is one.

The two products $`\tau_r\tau_s`$ and $`\tau_u\tau_v`$ each cycle three lines and fix the lines of the other pair. They commute on the whole theory by the action on the Ising vectors. The original $`g`$ fixes every line and acts nontrivially on its roots. This proves independence and gives a group of order 27.

**There is a separate route to Moonshine.** Orthogonal roots need not give orthogonal Ising vectors. Instead take three roots with pairings one. A second Ising sign on a fixed subalgebra produces a further axis. A trace calculation isolates a one-dimensional eigenspace, forcing the new axis to be perpendicular to the third Ising vector. The result of Abe, Lam and Yamada applies directly. The [full argument](AxisMoments/PottsRotations.md) distinguishes the construction of the three rotations from this identification.

## Other ways to find the first direction

### Eight flat directions force twenty-three

At a local maximum of $`Q`$ of height $`2\sqrt{2}`$, let $`d`$ count independent directions in the kernel of the spherical Hessian. Second derivatives alone cannot tell whether any curve of maxima passes through the point.

The maximum uses one unit of central charge. The complementary energy vector has squared norm $`23/2`$. Unless a particular primary state of weight four exists, an orthogonal projection calculation costs $`3/2`$ of that norm per independent direction. Thus $`3d/2\le 23/2`$. **Eight directions force the extra state.** Three further trace equations then give exactly 23 directions. The mixed products make every one tangent to a circle of maxima, and the family spans the algebra of real symmetric matrices of size 24 with product $`AB+BA`$. From it one obtains two perpendicular Ising vectors.

The starting maximum and eight directions are still assumptions. Dropping holomorphicity gives an [example with seven flat directions and an isolated maximum](AxisMoments/FlatDirections.md#a-counterexample-when-holomorphicity-is-dropped). In Moonshine itself, the [Leech lattice calculation](AxisMoments/LeechBoundary.md) exhibits whole families of local maxima and recovers the 276 equiangular lines in 23 dimensions from 552 nearest boundary points.

[Projection argument](AxisMoments/FlatDirections.md) · [Weight-four calculation](AxisMoments/FlatModes.md) · [From matrices to axes](AxisMoments/MatrixAxes.md)

### Look for a steep slope or a gap in the possible heights

One unit vector with $`\|x^2-Q(x)x\|\ge 2.81`$ would suffice. The absolute upper bound is $`2\sqrt{2}`$. A steep slope produces two nearly extremal directions. The discrete list of possible angles between Ising vectors then forces exact perpendicularity. [The slope calculation](AxisMoments/Slope.md) includes a test on the second eigenvalue of multiplication by one vector.

A different test counts the same states before and after modular inversion. Nine possible charges for a local maximum give contradictions, each requiring a positive count including the vacuum to vanish. [The signed spectra](AxisMoments/SignedSpectra.md) leave just two heights above $`\sqrt{320/39}`$, namely $`4`$ and $`\sqrt{10}`$. We cannot yet force a maximum above that threshold. Height 4 alone gives one Ising vector. The Potts value can only be a **local** maximum, since the proposed reconstruction would produce the larger value 4 elsewhere.

### Start with a single Ising vector

Suppose one such vector $`e`$ is given. On the 4,371-dimensional space where $`ex=x/2`$, put $`u(x)=\|x^2\|^2-1`$ for unit $`x`$. Its upper bound is $`45/7`$. Each line attaining the bound gives two more axes. [Four distinct peak lines would suffice](AxisMoments/FourPeaks.md). So would four orthogonal unit vectors with $`u(x)>26/5`$.

The [cubic equations for these lines](AxisMoments/PeakIdeal.md) have a useful property. Every complex projective solution is real and simple. The proof uses a symmetric four-variable form to show that a multiplication kernel is closed under complex conjugation. The relevant multiplication map has rank 1,939 at peaks and at least 2,354 elsewhere. Even one point of smaller rank remains to be found.

There are two approaches if many axes can be found but their configuration is unknown. [Counting](AxisMoments/Count.md) would suffice with more than 7,199,743,533,955,426 distinct axes. The [quadratic test](AxisMoments/Quadratic.md) instead asks whether squared length is a signed sum of squared projections onto the centered axes.

## What the failed tests tell us

**Can positivity and the first two traces force some symmetry?** No, even in the correct dimension. [A perturbation of two Hermitian matrix algebras](AxisMoments/StrictNorton.md) gives a positive real table with the prescribed unit and the first two mixed traces. Norton's inequality holds strictly on independent primary components. Its only automorphism is the identity. Its alternating pairs require too many weight-three states. That failure prevents the table from defining a competing vertex algebra in our class.

**Can consistent low moments guarantee a single point?** A [25-dimensional example](AxisMoments/Counterexample.md) passes the axis tests through degree twelve with positivity, yet the equations have no solution even over the complex numbers. In the 4,371-dimensional problem the [sixth moment](AxisMoments/BabyMoments.md) has rank 13,571,955,000. That is an upper bound on the number of peak lines. Interpreting it as an actual count requires another step.

**Can another moment supply that step?** A [positive eighth moment of the same rank](AxisMoments/BabyLift.md) with the right contraction would do so. But [all symmetric formulas using up to six copies of the quartic](AxisMoments/BabySquare.md) reduce to the same six-dimensional span, already excluded even in Moonshine. The obstruction concerns the formula for the extension. A different construction could still work.

**Why not repeat the small graph proof in all 196,883 dimensions?** The full cubic is real. Its contractions need not give bipartite graphs, so the fourteen-vertex argument breaks down. [A ninth-moment computation](AxisMoments/Ninth.md) misses about 30.7% of the squared norm using up to nine cubic vertices. A [different reduction](AxisMoments/SixIndices.md) needs transfer through ten free indices and one additional scalar. The proposed linear tests miss that scalar by one rank. Neither starting condition is proved.

**What went wrong with the original triangle search?** Starting at a Potts maximum, an [8,671-dimensional calculation](AxisMoments/PottsSquare.md) requires a squared length of at least $`64/15`$ and a second defect to vanish. The mean squared length is only $`112/295`$, and maximizing it does not by itself remove the defect. The 783-dimensional approach bypasses the search for this particular triangle. It still needs the initial direction.

**Could energy counts replace the products?** A [hypothetical spectrum](AxisMoments/MixedMaximum.md) survives 54 tests on sums of squared products and [checks at the next energy level](AxisMoments/ThermalTest.md). Three proposed tables fail [stronger matrix tests](AxisMoments/MatrixTest.md). In the actual lattice example a [nonzero third derivative](AxisMoments/PlaneSaddle.md) detects a saddle that the second derivatives alone miss. An admissible list of energies is a long way from a multiplication law.

## Other perspectives on the same question

**Inside the known theory.** The Leech construction divides weight two into a common space of dimension 49,428 and three spaces of dimension 49,152. Erase the products between distinct pieces but retain the common algebra, its actions and the product destinations. Reversing one line evades every trace of two multiplications. [Three multiplications](WhatForcesTheProducts.md) appear to determine all the missing products up to a common sign. A cyclic turn of the pieces cannot reverse that sign because three turns restore the table. This explains why a [specific extra rotation](Notes/ThreePieces.md) preserves multiplication once the decomposition is given. The [first return experiment](Notes/HairFirstReturn.md) recovers candidate generators and relations from the halfway point of a periodic motion.

**Geometry of curves.** If a competing theory first differed from Moonshine at some genus, the difference of partition functions would have a double zero when a handle pinches. The vacuum terms agree one genus lower and there are no weight-one states. The proposed comparisons [through genus 18](Notes/Genus18.md) and [at genus 19](Notes/Genus19Proof.md) would determine the values of connected closed multiplication diagrams through 36 vertices. The [six-mark calculation](Notes/MarkedPencil.md) must control collisions and cover general marked curves. Negative degree on too special a family proves too little. The [Carpi–Codogni proposal](../CarpiCodogni/README.md) asks which invariant states can be recovered from partition functions, a separate reconstruction question.

**Physics and symmetry.** Three independent commuting order-three symmetries would themselves give a [proposed recognition argument](Notes/DefectTest.md). The [physics tests](PhysicsTests.md) ask what observations could detect such structure. [Gravity measurements](Notes/HairRealGravity.md) may distinguish theories under a sewing hypothesis, but no independent prediction from pure gravity selects the required values. [Total energy measurements](Notes/HairPhysicalMechanism.md) also admit ambiguities that change the candidate directions.

## Questions for reviewers

1. **Finite geometry and linear algebra.** In [the five-index argument](AxisMoments/RootExtraction.md#five-symmetric-slots-give-commutativity), check the positions of the conjugates and adjoints. In [the positivity argument](AxisMoments/RootExtraction.md#turning-eigenvectors-into-roots), is the symmetry of each $`r\otimes Z`$ forced individually? A failure here would change the root count.
2. **Vertex algebras.** In [the parity reduction](AxisMoments/TwoCharges.md#how-the-half-weight-line-exchanges-the-two-modules), does the exchange really give a real stress with even labels in the original theory? In [the rotation argument](AxisMoments/PottsRotations.md#from-four-signs-to-three-rotations), check the passage from a calculation on 783 coordinates to automorphisms of the entire algebra.
3. **Rigidity.** Can the [equality cases of the two rank bounds](AxisMoments/RankIdentity.md) force even one nonidentity automorphism? Alternatively, can one construct a real table satisfying *both* bounds, the trace assumptions and the normalization, yet having trivial symmetry? Either answer would clarify what the vertex algebra must contribute.

## Reproduce the checks

From the repository root, use Python 3.9 or later with assertions enabled. These checks use the standard library. They test coefficients, finite diagrams and counts. They cannot verify the representation theory or prove that the first direction exists.

```sh
cd Classical/AxisMoments
python3 -B rank_identity.py
python3 -B strict_norton.py
python3 -B two_charges.py
python3 -B potts_cubic.py
python3 -B root_graphs.py
python3 -B root_counts.py
python3 -B flat_directions.py
```

The diagram script should report seven vanishing squared norms. Reversing one sign in each test should give seven positive errors. For the negative results, see the [example without solutions](AxisMoments/counterexample.py), [failed extension](AxisMoments/baby_lift.py) and [six-copy calculation](AxisMoments/baby_square.py).

[Download the repository](https://github.com/MaraAlexeev/monster-route-lean/archive/refs/heads/main.zip) · [Research notes](README.md) · [Illustrated route theorem](../Illustrated/Paper.md) · [Licenses and reuse](../LICENSING.md)
