# Earlier construction and comparison results

> Start with the [current proof](../README.md), [the unique optimal destination](InversionUnique.lean) and [the finite reduction](FiniteSources.lean). The fixed graph has an unconditional shortest-walk theorem. The configurable family and its hypotheses below describe the earlier framework.

This directory extends the two standard-library files one level up. It uses the actual lattice and Moonshine vertex operator algebras (VOAs) of [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1).

## What is proved

At each arrow, the fixed algebra embeds in the next VOA, preserving the vacuum, all products and the conformal vector. Lean also constructs a symmetry of the same order on the target and proves that its entire fixed space equals the embedded algebra.

```
lattice VOA of E8 ⊕ E8 ⊕ E8  ── order 30 ──▶  Leech lattice VOA  ── order 2 ──▶  Moonshine VOA
```

[Endpoint.lean](Endpoint.lean) gives the precise unconditional theorem `constructed_chain`. All three central charges are 24. The first two automorphism groups are infinite. The last is finite and the Moonshine weight-one space vanishes. The Moonshine construction and finiteness theorem are due to the upstream library.

**Why 30?** [Characters.lean](Characters.lean) proves `exact_character_minimum`. Consider all finite-order lattice characters acting on the three-copy VOA, and require their fixed algebra to embed conformally in the Leech VOA. The set of possible orders has least element 30. This theorem has no classification hypothesis. A character multiplies each lattice charge space by a scalar. The theorem allows every such character. Arbitrary VOA automorphisms can also move those spaces.

The lower bound comes from the brackets. A root with phase one would give two opposite fixed root vectors with a nonzero bracket. Their images would have to commute in the Leech algebra. Thus the character avoids every root hyperplane. In [Alcove.lean](Alcove.lean) an integral minimization puts a regular witness between the simple and highest-root walls. The eight positive simple pairings contribute at least 29 to the highest pairing. Staying strictly below the denominator costs one more. The proof establishes the minimum and makes no claim that all minimizing maps are conjugate.

## How short can a path to Moonshine be?

[Distance](Distance.lean) proves a lower bound for **any** choice of allowed steps in the original embedding framework. If a path goes from a positive number of E8 copies to Moonshine itself, it starts with exactly three copies and takes at least two steps. Central charge forces the copy count. The new Lie algebra argument rules out a single step to **any** target without weight-one states. Every two-step path to such a target has a middle algebra with nonzero, nonsemisimple currents.

For the explicitly defined comparison class `sharedSteps`, the path of orders 30 and 2 attains that length. This class requires the reverse symmetry and the map restriction in `SharedFixed`. Equivalence with the intended cyclic orbifold rule has not been proved. The universal lower bound applies regardless of this choice. The original problem asks for more, including the identification of **every** reachable finite-symmetry endpoint at three copies.

## How the construction is checked

* [Powers](Powers.lean), [Start](Start.lean), [ShiftAut](ShiftAut.lean) and [Regular](Regular.lean) construct the orthogonal powers and the diagonal Weyl shift. Lean checks its exact order, the absence of fixed roots in an E8 block, the norm 1860 and the divisibility by 60. The start is represented by the lattice VOA of the orthogonal sum. A comparison with a separately implemented tensor product would require an additional isomorphism.
* [Neighbour](Neighbour.lean) translates the original [finite search](../Lattice.lean) into the Cartan coordinates used by LeanVOA. For the diagonal Weyl vector R, the new lattice consists of x + kR/30 with (R,x) + 31k divisible by 30. [ShiftLattice](ShiftLattice.lean), [Dual](Dual.lean) and [SelfDual](SelfDual.lean) prove that it is positive definite, even, self-dual, rank 24 and rootless. [Sectors](Sectors.lean) proves the quotient has all 30 sector numbers, identifies the kernel and proves uniqueness of the even gluing under the precise lattice hypotheses of `unique_gluing`.
* [Certificate](Certificate.lean) gives 26 generator images, including one redundant zero row. Lean checks Golay membership and every entry of the Gram matrix. [Gram](Gram.lean), [Identify](Identify.lean) and [Isometry](Isometry.lean) extend this certificate, prove surjectivity and obtain a bijective conformal VOA map. This proof needs no uniqueness theorem for the Leech lattice. The optional `python3 discover.py` reproduces how the coordinates were found. The kernel checks the rows independently.
* [Factor](Factor.lean) and [ShiftStep](ShiftStep.lean) factor the fixed algebra through the common charge kernel. Composition with the verified Leech map gives `Neighbour.shiftEmbedding`. [MoonshineStep](MoonshineStep.lean) embeds the inversion-fixed Leech algebra as the untwisted summand of LeanVOA's actual Moonshine module.
* [Extension](Extension.lean) proves charge preservation for the embeddings when the target vacuum is nonzero. [LatticeAut](LatticeAut.lean) constructs infinitely many automorphisms for every positive-rank even positive-definite lattice VOA. [Currents](Currents.lean) proves that a finite VOA automorphism group forces the weight-one Lie algebra to be nilpotent. In particular, a semisimple weight-one algebra must then vanish.
* [Fixed](Fixed.lean) proves that a periodic automorphism of a nonzero finite-dimensional complex semisimple Lie algebra fixes a nonzero vector. That vector survives any conformal extension of the fixed algebra. [Distinguish](Distinguish.lean) proves directly that two starting root currents fail to commute and all Leech currents commute. [Cycles](Cycles.lean) handles averaging around a permutation cycle and derives the return labels from toral data.

## What the new proofs establish

The main unconditional statement is [`explicit_extensions`](Recognition.lean). Its proof uses the original embeddings. It also proves that the final weight-two space has dimension 196884. LeanVOA supplies this dimension and the finiteness theorem.

* [StartSemisimple](StartSemisimple.lean) proves semisimplicity of the starting current algebra directly. In a lattice generated by roots, each nonzero ideal contains a root vector and its coroot. They have nonzero bracket, ruling out abelian ideals. The proof adapts the ideal extraction in Leonardo Rastelli’s LeanVOA `RootSpaceSimple.lean` under the [Apache 2.0 license](LeanVOA-LICENSE.txt). It works for the disconnected three-copy root system.
* [SimpleRoots](SimpleRoots.lean) proves that checking the return action on the 16 signed simple root lines suffices in the cycle argument. The opposite scalars must be reciprocal by the double bracket. Induction on the sum of absolute coefficients extends the eigenvalue formula to every root. The transport and conjugacy hypotheses of `cycle_from_lines` are still required.
* [Transport](Transport.lean) and [Reverse](Reverse.lean) transport the sector symmetry to the actual Leech VOA. Its order is exactly 30. Its fixed space is precisely the image of the original fixed algebra.
* [Separation](Separation.lean) proves that every linear map from the starting VOA to the Leech VOA commuting with all modes of the shared algebra lands in that image. The shared Heisenberg zero modes force matching momenta. The lattice kernel theorem then forces sector zero.
* [TwistedLowering](TwistedLowering.lean) and [TwistedSimple](TwistedSimple.lean) prove irreducibility of LeanVOA's full inversion-twisted module. An invariant nonzero subspace contains a ground vector by oscillator lowering. The finite group action generates the ground space, and creation operators recover the whole module.
* [TwistedWeights](TwistedWeights.lean) identifies the ground weight 3/2, ground dimension 4096 and the sum of all integral weight spaces. [Inversion](Inversion.lean) identifies that sum with the added Moonshine states, verifies the fixed-mode action, proves simplicity using LeanVOA and constructs the sign involution. The theorem `inversion_construction` checks each clause of the explicit predicate `InvolutionConstruction`. The predicate describes this order-two extension on the intended domain. Membership in the domain and the general orbifold identification still require proofs.
* [InvolutionMaps](InvolutionMaps.lean) proves a general rigidity theorem. When a simple source has currents and the target has none, any intertwiner for the fixed algebra of an involution kills the odd part and acts by a scalar times the embedding on the even part. Applying this to inversion gives the same map restriction proved for the order-30 step.
* [CyclicSectors](CyclicSectors.lean) proves the finite group calculation used in recognition. Under the displayed sector laws, if the extension shares only the vacuum label with the untwisted sector, its support projects bijectively to the cyclic group. The anomaly phase is one and the unique integral lift of twist one generates the support. Constructing this sector description for the VOAs is a separate problem.

## What is still missing

The original problem optimizes over **all admissible cyclic orbifold extensions** of strongly rational holomorphic VOAs. LeanVOA has definitions of [strong rationality](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modules/StronglyRational.lean) and [holomorphicity](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modules/Rationality.lean). Proving membership and matching the precise module conventions of the classification theorems are part of the remaining work. An inclusion of the fixed algebra is necessary. By itself it says nothing about whether the added states are precisely the permitted twisted sectors. In particular, LeanVOA's `orbifoldVOA` constructs the fixed algebra. Confusing it with the extension would change the problem.

[Reduction](Reduction.lean) defines a family of concrete representatives, an admissibility parameter and the interpretation of [Route.Inputs](../Route.lean). To instantiate the intended problem, one still needs a faithful family up to isomorphism, the genuine admissibility definition and its coverage of the intended steps. The formal interface permits arbitrary families and predicates. Picking a small convenient family could exclude shorter competitors.

[Boundary](Boundary.lean) proves two obstructions to discharging the original [Frontier](Frontier.lean) for arbitrary families. The interface permits an empty step predicate. It also permits two distinct labels for the same Moonshine VOA, which defeats the literal equality in `fromLeech` even when inversion is admitted. These counterexamples concern the interface. They leave the intended mathematical conjecture open.

[Recognition](Recognition.lean) retains the original predicate. Its conditional theorem `route_of_sectors` uses five classification and Lie inputs, a sector theory hypothesis and a group equivalence. The sector hypothesis explicitly requires the existence of the finite data, detection of a shared nonvacuum constituent by an intertwiner, and the implication from canonical support to admissibility. These are substantial unproved VOA inputs. The file also gives `route_of_recognition` for use with a direct proof of the general recognition implication. Neither theorem counts this repackaging as a proof of either admissibility field.

The original seven fields have the following status. None is declared as an axiom.

| Field | Missing mathematical result |
| --- | --- |
| `low` | At charges 8 and 16, obtain the positive-rank lattice automorphism group conclusion from the [low-charge classification](https://arxiv.org/abs/math/0203005). |
| `split` | At charge 24, prove the alternative of nonzero semisimple currents, the Leech theory, or zero currents. Starting semisimplicity now has an independent proof. The alternative is still used to identify the middle object and exclude nonzero currents at other finite endpoints. |
| `fromLeech` | Identify any admissible cyclic extension from Leech with zero currents as Moonshine. |
| `fromMoon` | [Distance](Distance.lean) reduces this to the zero-current successors if the charge-24 split and reverse embeddings are available. Identifying those successors remains open in the code. See [Möller and Rayhaun, Remark 5.18](https://arxiv.org/abs/2410.18166) and [Carnahan](https://arxiv.org/abs/1707.02954). |
| `shiftAdmissible` | The exact fixed spaces and the restriction on all module maps are proved. Identify the explicit lattice extension with the anomaly-free cyclic orbifold, including the fractional twisted sectors or an applicable recognition theorem. See [cyclic orbifold theory](https://arxiv.org/abs/1507.08142) and [the lattice construction](https://arxiv.org/abs/2005.12248). |
| `inversionAdmissible` | The concrete irreducible twisted extension is checked. Relate this construction to the intended admissibility rule on the full domain. |
| `normalForm` | Supply the Lie-theoretic reduction for general finite-order automorphisms on three E8 factors. [Normal.lean](Normal.lean) proves the reduction once the root vectors move around one cycle in suitable Lie coordinates. An arbitrary finite-order action admitting the Leech embedding still needs this normal form or a proof that it is a lattice character. |

With these hypotheses, Lean derives the original successive minima (3 copies, 2 steps, orders 30 and 2). The [checked conditional theorem](Endpoint.lean) takes a family, the seven fields and a group equivalence. The conclusion concerns this route problem. It does not settle unrestricted Moonshine uniqueness.

## Monster identification

The standard build takes the named group equivalence as an explicit argument to `route_with_group`. The separate [upstream CFSG bridge](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/MoonshineCFSG) supplies `monsterEquivAutVnat'` for the rational Griess model of the Monster. [WithCFSG](WithCFSG.lean) is an optional adapter to that result. The [mirror build](Bridge/verification.txt) checks the sharp route with the rational group under its generation hypothesis. The full CFSG dependency and final adapter have yet to pass local verification. That build alone would leave the remaining recognition questions open. The bare existence of the Monster is a different theorem from this optimization problem.

## Reproduce

With Git and elan installed, run these commands from this directory. The two parent files are required. Keep the directory structure from the archive.

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
./verify.sh ./Lean_VOA endpoint
```

The optional Python search needs Python 3.8 or later. The script uses the upstream Lean 4.35.0-rc3 compiler, including for the parent files. It compiles local modules into a fresh temporary directory and prints its location. Use `core` for the development through the lattice and abstract reduction without the large Moonshine endpoint imports. Use `mirror` for the checked comparison with the rational model and `cfsg` for the optional full group bridge. See the parent README for filesystem requirements. The latter pulls in the separate upstream CFSG dependency, which the upstream README estimates at roughly 20,000 modules. Allow substantial disk, memory and build time. The archive contains sources and verification output and excludes external dependencies.

See [verification.txt](verification.txt) for local checks. The standard foundations reported are propositional extensionality, classical choice and quotient soundness. Explicit hypotheses appear in theorem types and do not appear in the axiom list. In particular, inspect `Frontier` alongside `route_with_group`, and `SectorTheory` and `ClassificationInputs` alongside `route_of_sectors`.

The optional CFSG target adds `chain_with_monster`, which combines the two fixed-algebra inclusions with the named group and the dimension 196884 of the Moonshine weight-two space. The further theorem `route_with_monster` still takes `Frontier` as an argument.

For the fixed graph the corresponding optional theorems are `sharp_with_monster` and `canonical_route_with_monster`. Only the latter requires `FurtherNeighbors`.
