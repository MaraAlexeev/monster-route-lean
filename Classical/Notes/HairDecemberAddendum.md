# Evening results and further questions

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Research notes from 9 December 2026. The [current handoff](../README.md) incorporates these results. Independent checks here are AI reviews of private classical drafts.

## Start here

[The Monster from the first return](HairFirstReturn.md) is now the shortest answer I would offer to someone who knows the construction and asks why these particular symmetries fit together. Consider the charge-one choices that achieve the earliest possible return on the first excited level. Halfway through that period, some transformations preserve multiplication and give generators. Each of the others determines a relation among three generators. The presentation theorem is classical. Separate AI readers checked the [finite error bound](HairReturnAccuracy.md) and [modular calculation](HairRotationTest.md) for the other charge-one cases under the stated prior inputs. Try to disprove the latter by checking which twisted labels restrict simply and how the three residues force a fractional energy. The short argument in a known Leech presentation can be read independently.

A separate advance concerns **comparison without positivity**. [Counting polynomials](HairGenusAdvance.md) gives a proposed sufficient genus of $`10^{96}`$ for the Moonshine comparison, down from a bound with over half a million digits. A rival may be complex and need not be unitary. [Independent AI scrutiny](HairGenusAdvanceCheck.md) supports the calculation and suggests $`10^{92}`$ after tightening the constants. Neither bound is practical. The equalities through those genera are hypotheses.

[A control inside Moonshine](HairThresholdOrigin.md) suggests that refining positive energy channels as far as possible can still miss every slowly growing channel. Its finite-copy obstruction concerns exact compatibility with a specified preparation. It awaits separate review.

## A second argument for human scrutiny

[Why the full symmetry group is finite and simple](HairNoThree.md) gives a possible answer to [Scott Carnahan’s question 1 in §6](https://arxiv.org/pdf/2206.15391#page=22). He asks for a vertex-algebraic argument avoiding triality. Our proof uses just one conjugacy outside the group of binary lattice characters. Two orthogonal Ising factors give it by modular inversion. No cyclic exchange of three descriptions enters the proof. Check whether the local inputs are genuinely independent of triality and whether this addresses his intended question. Earlier proofs, notably Griess–Lam, already establish the conjugacy by other means. Do not claim priority.

## What comes closest to explaining the extra symmetries

[Halfway through a period](HairReturns.md). In the sparse-spectrum problem the minimizing parts have period 48. Run one such part for time 24. The result preserves every product. Taking all choices gives generators for the Monster. Two of these evolutions suffice to exchange the three Leech presentations cyclically. The shortest proof that such an exchange must exist is [the argument from 24 restored currents](HairExchange.md). It avoids assuming a preexisting rotation. The [period](HairReturnsReview.md) and [reciprocity](HairReciprocalReview.md) reviews give details. One attempted modular shortcut failed because two series overlap above their bottom grades.

There is a visible path from squared length six to eight. The first off-line lattice momenta give 276 equiangular lines. Three representatives with suitable angles give a frame direction of squared length eight. The exchange takes exactly 276 of the 552 states in that initial layer into the twisted part. See [what one can measure](HairObservable.md) and [the two possible lattice completions](HairThresholdLatticeReview.md). A further [metric reconstruction](HairClosest.md) proposes that the distances among minimizers alone recover the families. The last two reconstructions deserve separate tests.

## The direction depends on how energy is measured

[The thermal calculation](HairWarmLines.md) is the most useful new control. Just including the endpoint in the original count displaces every norm-six winner. With Boltzmann weights, every spectator temperature instead selects the same dense set of directions. In the closure of that set, the strongest linear signal after cooling occurs precisely at the triple intersections. Two agents obtained the same formula in the known construction. Applying it across theories depends on the earlier charge-one arguments.

Two further proposals need independent checks. [Geometric operations alone](HairPhysicalMechanism.md) admit an ambiguity that moves a charge-one stress out of the set of stresses. The note proposes a beta distribution for energy sharing at high frequency. [Critical levels of the cubic](HairCriticalForcing.md) have a detectable topological change at charge one in Moonshine even though the Euler change is even. The two counterexamples there preserve different subsets of the known identities. Neither is a competing chiral theory.

## The question to pursue

The argument explains a symmetry in the known construction. It does not say why one must minimize the growth of primary states. Can a physical or algebraic requirement force any part with an infinite but sublinear count, without assuming the sign or a Leech presentation? A second concrete challenge is to force the first transverse layer from low-energy constraints alone. Its second energy is $`5/4`$, outside the strict window below one. Inferring it directly from that window would require a new argument.

The local calculation of time 24 is elementary in the FLM model. The interpretation in terms of an optimum still depends on the full proposed sparse-spectrum theorem.


**A harder test for the next model.** Can one obtain the thermal distinction with finite energy resolution? In the notation of the thermal note the ordinary two-temperature trace times the oscillator denominator is continuous at every finite temperature. Its asymptotic alone detects charge one, but removing all descendants that way undercounts exact primaries at resonances. Try to recover the extra term by a positive, local measurement. Specify the order of the high-temperature, low-temperature and resolution limits. A useful negative answer would exhibit different limiting geometries for two equally natural resolutions. Even success would leave the physical requirement of a slow split to justify.


**Where to press harder.** The [new correction argument](HairReturnRepair.md) gives a linear error bound even at a triple intersection. Jointly testing the stress equation and the return detects every infinitesimal change. The threshold for arbitrary approximate inputs is still unspecified. The central challenge is to force the minimum error to be small even once. A concrete algebraic idea is to use the isolated zeros of the degree-eight spectral polynomial together with the two stress equations. Can a nonzero count of such zeros be certified using only the trace identities shared by all candidates? Check for complex zeros and contributions at infinity before relying on a count. The equations are overdetermined, so an argument based only on isolated real solutions in Moonshine would be insufficient.

For finite genus, try removing the group-order factor from the polynomial counting argument. A single failed identity costs roughly the order of the reference symmetry group in the present proof. Its many translates under changes of marker variables might give independent failures already in low degree. The risk is dependence over the field of lifted invariants. Test this first on a binary form with finite stabilizer.
