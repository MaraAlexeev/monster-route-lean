# How sparse can an infinite spectrum be?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The strict endpoint matters. See [what changes when the endpoint is included or thermal weights are used](HairWarmLines.md) and [how these particular minimizing lines give signs at time 24](HairReturns.md).

Divide the energy into two commuting parts. Keep the second part below one unit. Count the independent ways that a **new** excitation of the first part can occur, ignoring repetitions obtained by applying its Virasoro lowering operators. Require infinitely many new excitations. How few can there be?

**Proposed answer.** In a smallest complete unitary chiral theory with finite symmetry, the sparsest choice gives Moonshine. Inside its Leech construction it selects a line of squared lattice length **six**. The exact count through integer energy $`N`$ on such a line is


```math
1+\lfloor\sqrt N/2\rfloor+\lfloor\sqrt{N/3}\rfloor .
```


The first term counts the vacuum. The two sequences of positive energies are $`4j^2`$ and $`3k^2`$. The first comes from oscillations and the second from lattice momentum.

See the [independent review](HairTubeReview.md) for a shorter high-charge estimate and a proposed uniform gap. The gap calculation needs a separate check. This is a private argument for review. Its geometric core can be checked independently in the known Leech construction. Applying it to other theories also needs the preliminary arguments below. There is no claim that gravity minimizes this count.

## Statement and reduction

Take a strongly rational, holomorphic, unitary vertex operator algebra of CFT type with central charge 24 and no weight-one states. This specifies the class in the question (see [the minimum argument](HairMoving.md)). For a proper split into commuting nonzero real stresses let $`P(N)`$ count, with multiplicity, highest vectors of the first Virasoro algebra at total grades at most $`N`$ with second energy $`b<1`$. Require $`P(N)\to\infty`$. Minimize


```math
\liminf_{N\to\infty} P(N)/\sqrt N .
```


The claimed minimum is $`1/2+1/\sqrt3`$. The equality cases are precisely the indicated lines, allowing any Leech presentation.

1. If the first charge is less than one, the unitary discrete series permits only finitely many highest weights. Each fits at most one total grade in the band. If the charge exceeds one, the [two-temperature estimate](HairEnergyReason.md) gives exponential growth in $`\sqrt N`$.
2. At charge one the [square recurrence, §§1–3](ForceMotion.md) supplies a positive square primary with $`b=0`$. Briefly, after removing the oscillator factor, modular inversion becomes Fourier transformation of pure point signed measures. The missing current leaves a negative atom from the vacuum. Filtering the second energy removes all unwanted negative atoms. Almost periodicity after smoothing forces further negative atoms, which require earlier positive square primaries.
3. Generate with a real such primary and the first stress. The square fusion rules and the discrete extension result of [Carpi, Gaudio and Giorgetti, Theorem 5.6](https://arxiv.org/pdf/2609.00347#page=35) identify this unitary extension with the invariants of a closed rotation subgroup in the level-one root theory. See the application in [the single-stress proof](HairSingleFlex.md). The subgroup is proper because there is a positive-spin invariant. A finite subgroup of order $`m`$ already contributes $`(2j+1)/m+O(1)`$ states at each square $`j^2`$, by averaging spin characters. These alone give order $`N`$ states. A proper infinite closed subgroup preserves a line, so the extension contains the even oscillator algebra of that line.
4. The [torus proof](HairOneAxis.md) and the [calculation with a further insertion, §§1–3](HairAxisGeometry.md) now give Moonshine and identify this very stress with the oscillator stress of a real Leech direction. Identifying the stress is essential to counting its states. The argument only uses the even oscillator hypothesis in those sections.

## What contributes along a line?

Fix a unit direction $`u`$ in the real span of the Leech lattice $`\Lambda`$. In the twisted half, the 23 transverse oscillators already cost $`23/16>1`$. In the ordinary half even one transverse oscillator excitation costs at least one. Thus the allowed lattice momenta are exactly the points in the open tube


```math
\|\lambda-(\lambda,u)u\|^2<2 .
```


At momentum zero the even oscillator contributes one primary at each $`(2j)^2`$, including zero. For each nonzero pair $`\pm\lambda`$ in the tube, inversion identifies the two Fock spaces, leaving one copy with a primary at total energy $`\|\lambda\|^2/2`$. There can be additional primaries if the longitudinal energy is a quarter-square, by the charge-one character formula. Different pairs count independently.

## The short geometric proof

The [Conway–Parker–Sloane covering theorem](https://home.hiroshima-u.ac.jp/ichiro-shimada/preprints/LeechNiemeier/LeechNiemeier.pdf#page=5) says that closed balls of radius $`\sqrt2`$ around the Leech points cover space. Intersect them with the chosen line. Discard intervals consisting of one point. The rest still cover by local finiteness, since no neighborhood can be covered by finitely many singletons. Their centers in the lattice are exactly the open-tube points.

The intersection graph of these intervals is connected. Two touching or overlapping intervals have lattice centers at squared distance 4, 6 or 8, by evenness and the minimum. We can remove the last possibility unless the line itself is parallel to a vector of squared length eight.

Indeed, at distance squared eight, the balls meet only at the midpoint $`m`$, on the line. Every other lattice point is at distance at least $`\sqrt2`$ from $`m`$, by averaging the squared distances to the two centers. Equality means both squared distances to the centers are four. The nearest vectors measured from $`m`$ span the space. Otherwise moving slightly in a common perpendicular direction would increase all nearest distances, violating the covering theorem by local finiteness. All nearest vectors other than the first opposite pair are perpendicular to that pair. Unless the line is parallel to the pair, one of these other vectors has nonzero projection on the line. Its ball gives a genuine interval through $`m`$. It replaces the long step by two short steps.

Consequently, outside the exceptional directions, **the lattice points in the open tube are connected by steps of length at most $`\sqrt6`$**. Starting from zero, identify opposite points. The resulting graph is still infinite, connected and locally finite. A shortest path out to graph distance $`k`$ therefore visits $`k`$ different nonzero pairs with lengths at most $`\sqrt6 k`$. Taking $`k=\lfloor\sqrt{N/3}\rfloor`$ and adding the zero-momentum primaries gives


```math
P(N)\ge 1+\lfloor\sqrt N/2\rfloor+\lfloor\sqrt{N/3}\rfloor.
```

Equality in the leading constant requires a parallel vector of squared length six. Indeed otherwise the largest absolute longitudinal projection $`L`$ of the finitely many available steps is strictly less than $`\sqrt6`$. The same $`k`$ pairs have squared lengths at most $`k^2L^2+2`$. This gives a strictly larger leading lower bound, $`1/2+\sqrt2/L`$.

In the exceptional direction, multiples of a vector of squared length eight give Fock modules with bottoms $`4k^2`$, $`k\ge1`$. Each contains a primary at every $`j^2`$ with $`j\ge2k`$, by telescoping the irreducible characters. These give order $`N`$ states, so none of those directions minimize the asymptotic count. The finite bound above was asserted for the nonexceptional directions.

## Attainment

Take a Leech vector of squared length six. Any off-line lattice vector can be reduced by its multiples until the longitudinal squared length is at most $`6/4`$. Since the reduced vector has squared length at least four, the transverse squared length is at least $`5/2`$. This leaves only the multiples on the line. Their positive energies $`3k^2`$ are never quarter-squares. Each contributes exactly one primary. This proves the formula and the equality characterization.

The physical choice remains visible. We have counted multiplicities, fixed the strict cutoff at one (the cost of a descendant), and singled out the slowest infinite growth. The selected line has infinitely many odd levels and therefore **fails** the identical-probe condition in [the other argument](HairEnergyReason.md). Two different questions can select the same theory and different directions in it.
