# One circle prepared by geometry

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

We can now ask the gravity question without cutting an interval, joining many copies during the measurement, or taking a short-distance limit.

Prepare a pair of circles by a smooth Euclidean path integral. The surface can have handles, but carries **no field insertions**. Discard one circle. Use the other as a reference. Compare it with the unknown state by exchanging the **whole** circles. The interference signal is the overlap of their density matrices.

> If ordinary stress measurements cannot distinguish two states at the first excited level, can any reference prepared solely by geometry distinguish them?

In Moonshine the answer is no through level five. At six the answer is yes in every candidate. At two, a no answer for all smooth preparations would select Moonshine under the private mathematical recognition arguments. As before, selection is conditional. **The open physical question is why a theory of gravity should require a no answer at two.**

There is also a question about entropy with no unknown state. At the first excited level select only the primary states in both chiral halves of the retained circle. Whenever this outcome occurs, does *every* smooth preparation give exactly the uniform mixture there? The same selection would follow. Uniformity would maximize entropy at that energy. The maximization still needs physical justification. One can measure the purity using two independent preparations of this reference. The primary projection at two needs only energy, spin and the stress projections described in [the original question](HairQuestion.md).

This is a different experiment. Previously all auxiliaries were independently uniform, so the difficulty lay in joining many circles during measurement. Here it lies in preparing the reference. The [old lower bound on the number of uniform auxiliaries](HairGravitySums.md) remains valid in that experiment.

Under the same assumptions the chiral matrices span every symmetry-preserving operator (additional notebook, HairAllGeometry.md). We also tested whether a gravitational area law (additional notebook, HairArea.md) explains the desired uniformity.

## Which geometries matter?

Count handles on the connected surface that prepares the pair. Allow all smooth shapes, parametrizations of the two boundaries and positive cylindrical collars. We obtain the following bounds under the assumptions below.

| Level of the unknown | Handles on the preparation surface | Result |
|---|---:|---|
| Two through five | 0 to 8 | No extra distinction in any candidate |
| Two through five | Arbitrarily many | No extra distinction in Moonshine |
| Six | 1 suffices | An extra distinction in every candidate |

A hypothetical alternative could thus require a complicated preparation even though the final measurement is simple. Nine handles is a lower bound at two. There is no known competing example here. We do not mean nine black holes.

We work in the [same class at central charge 24](HairThreshold.md), with its conjugate. Assume the usual unitary path integral and sewing, convergence with sufficiently long collars, and one-dimensional chiral vacuum blocks varying holomorphically up to a scalar choice of frame. Level $`h`$ denotes the complete $`(h,h)`$ band unless we expressly project onto primaries. The smooth Euclidean preparations are an additional operational assumption. For background see [Balasubramanian, Hayden, Maloney, Marolf and Ross](https://arxiv.org/abs/1406.2663). No dominant classical saddle or Lorentzian preparation algorithm is asserted. See also [the separate check](HairSmoothReview.md).

## Why a positive measurement recovers a linear amplitude

Let $`S_h`$ be the finite chiral algebra of stress measurements at weight $`h`$. It acts freely on descendants within a tower and identically on copies of the same tower. A Hermitian observable adds no distinction exactly when it belongs to the corresponding stress algebra. Indeed a Hermitian component perpendicular to the algebra has trace zero. Small opposite perturbations of the uniform density by that component are states which agree on the algebra and differ on the observable.

Define $`m`$ as the first genus where some two-marked chiral amplitude, with both external weights $`h`$, is outside $`S_h`$. Use the invariant pairing to interpret it as a matrix, with one leg outgoing. Set $`m=\infty`$ if this never occurs.

**The first useful preparation genus is exactly** $`\lceil m/2\rceil`$, **including infinity**. The statement also works with a fixed primary projection at the retained mark, and its adjoint at the reflected mark, replacing the stress algebra on that primary space by scalars.

To see this, write $`T_{hk}(x)`$ for the matrix from weight $`k`$ on the discarded circle to $`h`$ on the retained one, in a local holomorphic sewing frame. Here $`x`$ includes the surface and its local coordinates. The chiral factor of the reduced density at $`h`$ is proportional to


```math
D_h(x,q)=\sum_{k\ge0} q^k T_{hk}(x)T_{hk}(x)^\dagger .
```


The real parameter $`0<q<1`$ accounts for the neck produced by joining the discarded boundary to its reflection. Universal vacuum powers and a scalar at fixed external weight are omitted. No selection of the discarded energy is necessary.

The full answer at $`(h,h)`$ is a positive scalar times $`D_h\otimes\overline{D_h}`$. It lies in the doubled stress algebra exactly when $`D_h\in S_h`$. For the reverse implication take a partial trace, handling zero separately. This is a mathematical test of membership. The actual measurement is just the doubled overlap. The general formulation allows mixed inputs. In the primary tests used at two and six a nonscalar Hermitian compression already separates pure inputs.

The joined surface is the double of the preparation along **one** boundary. If the preparation genus is $`g`$, the joined genus is $`2g`$. The two external marks are still free. Thus membership on all genus-$`2g`$ surfaces implies membership for all such preparations.

The converse is the important step. If every preparation gives membership, apply any linear functional annihilating $`S_h`$. Every coefficient in the displayed power series must vanish under that functional. Now allow the two halves to vary independently. Holomorphic uniqueness in the real and imaginary parts of the local parameters gives the same zero with


```math
T_{hk}(x)T_{hk}(y)^\dagger
```


for independent nearby $`x,y`$. One can see this by taking separate complex and conjugate derivatives on the diagonal. This is a proof about an identity for all preparations. It requires no superposition of two geometries in the experiment.

By reflection and sewing these are precisely the coefficients for joining the two independent halves. For $`g\ge1`$, deforming each twice-marked component and smoothing the separating node covers an open set of genus-$`2g`$ twice-marked curves. The dimensions add up to $`2(3g-1)+1=6g-1`$. External coordinate jets can also vary independently. Vanishing continues over connected moduli. A change of the common scalar frame preserves the linear zero relations. At genus zero the two-point pairing and all changes of local coordinates already act within the stress algebra.

Finally a failure persists at larger genus. Sew an extra handle away from the marks. Its vacuum coefficient is the old nonzero test. This proves the formula for $`m`$. Polarization requires the freedom to vary both lengths and twists in an open set. A restricted family of real symmetric preparations may give less information.

## Why the first band and the sixth differ

The [pointed curve argument](HairGravitySums.md) gives $`m>16`$ through level five, and $`m>17`$ at two. In Moonshine the distinct irreducible primary spaces through five imply membership at every genus by symmetry. At six [the one-pair calculation](HairSameEnergy.md) has a component outside the stress algebra even on primaries. The partial trace there is a sewing coefficient on a sphere with one self-joining, hence $`m=1`$. This gives the table.

For selection at two, each connected matrix in the [uniform-circle argument](HairQuestion.md) is a coefficient of a smooth two-marked block. The same is true of its primary compression. If all the compressed blocks are scalar, all those coefficients are scalar. Their span contains each invariant primary projector by the compact orbit argument. Thus the real table symmetry group acts irreducibly on the complex primary space. The uniform-density test is enough because $`D`$ is positive, so $`D\otimes\bar D`$ is uniform on its full primary band only for scalar $`D`$, or there is zero probability of entering that band. The remaining implication to Moonshine uses [lifting](Finiteness.md) and [the order-59 argument](Fifty-nine.md). Neither enters the genus formula.

## What this does and does not resolve

A reference can have arbitrarily small mean excitation energy. Choose a distinguishing surface with nonzero vacuum coefficient, possible by analyticity and vacuum degeneration. Lengthening the discarded collar cannot make an offending analytic power series vanish identically. Its leading nonzero term persists for sufficiently long collars. Lengthening the other collar merely scales the retained fixed-energy block before normalization. Both mean excitation energies then tend to zero. The measured difference can become extremely small. This statement bounds neither the preparation cost nor the number of trials.

Time averaging the prepared circle does not affect its fixed-energy block. The reduced state already commutes with internal symmetries, so independently averaging the two exposed circles over those symmetries before discarding one does not change the answer either. Projecting each boundary onto a gauge singlet, or forbidding the comparison operation, would change the problem. The objections to a sharp interval swap (additional notebook, HairBulkChallenge.md) motivated the smooth experiment.

Thus we can avoid a potentially singular measuring device. A physical theory must still justify which surfaces can prepare states and why all those preparations should leave the first primary band exactly uniform. A thermal cylinder alone gives uniformity in every candidate. Extending it to surfaces with handles is precisely the missing step.
