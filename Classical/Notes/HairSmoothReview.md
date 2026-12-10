# Independent check of the two-circle preparation

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**The genus formula passes.** Prepare a smooth genus $`g`$ surface with two parametrized outgoing circles and positive collars. Discard one circle. Measure a whole-circle swap between the other and the unknown. Use arbitrary preparations of this geometric kind, one at a time. There is no shell filter on the prepared state, no vacuum reference, and no coherence required between different preparations.

The first useful preparation genus is $`\lceil m/2\rceil`$, where $`m`$ is the first genus with a two-marked **open chiral matrix** outside the stress algebra at the tested weight. Infinity is allowed. Here “open” means two labels left free. It does not refer to an open string. In particular $`m`$ need not equal the first size of a successful discrete semicircle network.

Even better, at a successful genus the two prepared ends may both be arbitrarily close in mean energy to the vacuum. The difference may be arbitrarily small. This answers my objection about exciting the sharp cut (additional notebook, HairBulkChallenge.md) for the new readout. The preparation resource still needs physical justification.

## What I assume

Use the unitary holomorphic theory and its conjugate, full independent chiral factors, the whole external shell $`(h,h)`$, and comparison across charge labels as in [the original question](HairQuestion.md). Assume ordinary unitary sewing on smooth surfaces, including reflection, positive finite norms with sufficiently long collars, the common chiral conformal block line, and convergent holomorphic plumbing in a common frame. No insertions or extra holonomy choices are made. Some open family of general complex structures and outgoing charts must be available, including variation of the discarded collar. Reflection symmetry of the preparation itself could restrict this too far.

For the mathematical sewing inputs compare [Gui and Zhang II](https://arxiv.org/abs/2411.07707), [Damiolini, Gibney and Tarasca](https://arxiv.org/abs/1909.04683) and [Carpi and Codogni](https://arxiv.org/abs/2605.26972). A formal or analytic chiral sewing theorem alone does not construct a gravity apparatus. I grant the additional Hilbert-space interpretation and independent normalized preparations.

## The actual readout

Write $`\mathcal A_h`$ for the chiral compressed stress algebra. It contains all descendant matrices independently in each tower type, acting identically on multiplicities. It is closed under adjoint and transpose in an adapted frame. The unknown is confined to the doubled shell. Swapping with a prepared density $`\rho`$ measures its expectation there, including the weight of that shell in $`\rho`$. Equality on all stress-indistinguishable inputs means precisely that the Hermitian compression belongs to $`\mathcal A_h\otimes\overline{\mathcal A_h}`$. For necessity perturb the uniform input in opposite directions by a small Hermitian part orthogonal to this algebra.

Let $`T_{hk}`$ be the chiral preparation coefficients with weights $`h,k`$ on the two circles. Use dual frames for incoming labels. Up to common scalars, the retained chiral matrix and the physical compression are


```math
A(q)=\sum_{k\ge0}q^k T_{hk}T_{hk}^*,\qquad A(q)\otimes\overline{A(q)} .
```


Here a collar of extra length $`L`$ at the discarded end gives $`q=e^{-2L}`$. Subtracting the vacuum energy changes only common scalars. A collar on the retained end gives another common factor at fixed $`h`$. In the double the two discarded chiral weights run independently. Setting them equal would impose an unwarranted extra filter.

For $`A\ne0`$, tracing out the conjugate factor gives a positive multiple of $`A`$. Thus blindness is equivalent to $`A\in\mathcal A_h`$, including the zero case. Normalization of the preparation involves all weights. Remove that positive scalar before any power series argument. One never has to divide by the vacuum coefficient at the chosen surface.

## Why the exact doubling works

Glue to the reflected preparation at the discarded circle only. There is one seam and the open surface has genus $`2g`$. Its two remaining labels have weight $`h`$. In adjoint frames its chiral matrix is $`A(q)`$ up to the common sewing factor. Consequently blindness at open genus $`2g`$ implies blindness for the preparations.

For the reverse take $`g\ge1`$. Start at a generic stable separating node with a genus $`g`$ component on each side, each carrying a free mark and a seam mark. Take local versal variables $`x`$ on the first component. Choose the second chart family by reflection with **exchange of the two free marks**. Treat its variables $`y`$ as independent complex coordinates, so the actual reflected member has $`y=\bar x`$. Use holomorphic lifts of the block lines and include the needed free coordinate jets. In a plumbing frame the genus $`2g`$ matrix is the convergent holomorphic sum


```math
F(x,y,z)=\sum_k z^k T_{hk}(x)\,T_{hk}(\bar y)^* .
```


This notation uses the unitary identification of a reflected leg with the dual. In a bilinear sewing convention insert the contragredient dual basis, including any fixed rotation in the plumbing coordinate. Choose it so positive real plumbing means untwisted reflected propagation. Changing such a sign means using the corresponding ray instead. Arbitrarily transposing the unknown or identifying the two outgoing kets without reflection would be incorrect.

Apply a complex linear functional killing $`\mathcal A_h`$. The resulting holomorphic function vanishes for $`y=\bar x`$ and small real $`z>0`$ if all the preparations are blind. The one-variable identity theorem frees $`z`$. Uniqueness in $`(x,\bar x)`$ frees $`y`$, as seen by expanding in independent real and imaginary parts of $`x`$. This uses an open complex patch of preparations. It needs no cross term between two physically prepared states.

These parameters really cover a complex open set. Each component contributes $`3g-1`$ moduli, including its two marks. One node smoothing gives $`6g-1`$, precisely the dimension at genus $`2g`$ with two marks. More than dimension counting is involved. Deformations preserving the node are the independent deformations of its pointed normalizations, and ordinary plumbing supplies the transverse smoothing coordinate. Use a local cover at a finite stabilizer. Free external jets vary independently after polarization. At fixed weight only finitely many are needed since positive modes lower weight. For descendants one must retain these jets or justify equivalent Ward variations.

Continue on the connected smooth marked space with jets. The vanishing tests are holomorphic in fixed insertion frames there. Line transitions are common nonzero scalars. This proves the reverse implication. Equivalently the reflected doubles give a maximal totally real uniqueness locus, as in the geometric argument (additional notebook, HairGeometry.md). A lower-dimensional real slice would need its own proof.

At genus zero use sphere two-point covariance directly. The invariant pairing matches towers and all chart actions are Virasoro operations. The resulting annular preparation is blind. Do not use a stable separating-node chart for two unstable spheres.

A failure at any open genus persists one genus higher. Add an unused handle. The vacuum term on that neck is the old nonzero test by propagation, so some smooth nearby result is nonzero. Iteration and the doubling equivalence give the claimed ceiling, also for odd $`m`$.

## Which numerical conclusions follow

* Taking [the private pointed bounds](HairGravitySums.md) as input, no genus below nine helps at weights two through five. At two a finite $`m`$ is at least eighteen. Nine need not suffice.
* At six $`m=1`$. The [same-energy difference](HairSameEnergy.md) is a nonzero coefficient of a one-seam torus amplitude outside the chiral stress algebra. An identically blind smooth torus family could not have that coefficient. Thus genus one suffices for the new readout with the **full** unknown shell. That sewing coefficient is a primary test, so the same conclusion also holds on the primary block.
* At two a discrete failure gives a nonblind open coefficient after taking the connected piece. In the other direction, if the table group is realized by actual symmetries and acts irreducibly on primaries, equivariance forces every smooth answer into stress. The [invariant span](HairQuestion.md) then gives equivalence of the unlimited blindness conditions at two under the appropriate lifting input. This does not identify their first finite costs. It gives no general equivalence at other weights.

## How cold the auxiliary can be

Pick a nonblind preparation with nonzero vacuum-vacuum coefficient. This is possible because failure is open and the vacuum amplitude is generically nonzero, by repeated vacuum degenerations to the sphere and holomorphic continuation. Keep some stress-annihilating functional with nonzero value on $`A`$. Lengthen the discarded collar. After stripping the common factors that value has a convergent power series, nonzero somewhere, so its first nonzero term keeps it nonzero for **all sufficiently long collars**. Lengthen the retained collar as well. Its only effect on the tested block before normalization is scalar.

The nonzero vacuum-vacuum component now dominates. Positive collars and convergence even at slightly shorter lengths control both first energy moments. Consequently both prepared mean energies above vacuum tend to zero, and both marginal states tend to the vacuum. Every sufficiently long finite choice still distinguishes some stress-indistinguishable inputs. The whole swap preserves summed energy and merely exchanges systems. This is no uniform signal bound, no strict spectral cutoff, and no estimate of the cost of producing the state. In particular it grants precise control of a rare component.

## Gauge, clock and operational limitations

* An ordinary connected unmarked preparation is invariant up to phase under common actual internal symmetries, by equivariance and the block line. Its reduced density is invariant. Arbitrary unitary frame changes on the discarded circle disappear exactly. Even independently twirling the prepared ends by these symmetries leaves the readout unchanged. The same holds on the unknown for those twirls. A discarded clock is harmless, and a rigid relative clock or rotation at the retained circle acts by a scalar within the tested shell.
* The swap itself need not be an allowed operation under independent superselection rules. Averaging its **effect** over independent groups gives an invariant Hermitian contraction with the same expectation here. For clocks one may simply dephase in energy. This observation identifies the desired invariant measurement. It does not manufacture a coupling or prove access to that measurement. Projecting each boundary to singlets, fixing both charges on the unknown, or summing gauge bundles on internal seams changes the problem. The charge objection (additional notebook, HairBulkChallenge.md) still applies.
* This protocol trades the sharp partial swap for a supply of normalized smooth two-ended Euclidean states followed by a whole swap. An exact dictionary for partition functions need not provide those preparations to an isolated observer. In particular a sum over bulk fillings or an ensemble average must reproduce the specified **single-theory state and its normalization** for the proof to apply. Even granting them, there is no derivation here of a physical demand to maximize the delay.
