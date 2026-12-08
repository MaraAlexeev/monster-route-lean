# The route to the Monster

*In memory of John Horton Conway.*

Start with copies of the E₈ lattice theory. At each move, choose a cyclic symmetry, keep the states it fixes and extend the theory using twisted states. How soon can all the continuous symmetries disappear, leaving a finite group?

The proposed first encounter is

```
three copies of E₈  ── order 30 ──▶  Leech  ── order 2 ──▶  Moonshine
```

**Lean proves two lower bounds.** One or two copies can never reach a finite automorphism group, however many moves are allowed. With three copies, one move cannot suffice. These statements quantify over every path in the graph defined here.

**The full theorem is unfinished.** The bounds alone would also hold if no path existed. Proving that this particular path belongs to the graph, identifying every finite endpoint, and ruling out smaller first orders for arbitrary automorphisms still require work.

## Read the theorem

[CanonicalRoute.lean](VOAProof/CanonicalRoute.lean) is the main file. Its final commands print the hypotheses and the conclusion. The older configurable family is retained for the auxiliary results that use it.

| Lean result | What it says | Additional inputs |
|---|---|---|
| `lower_bounds` | At least three copies, and at least two steps at three copies | None |
| `constructed_chain` in [Endpoint](VOAProof/Endpoint.lean) | Both fixed algebras embed, with the specified orders and dual fixed spaces. Moonshine has finite symmetry | None |
| `inversion_cyclic` in [InversionEdge](VOAProof/InversionEdge.lean) | The second construction satisfies the twisted-sector rule | None |
| `exact_character_minimum` in [Characters](VOAProof/Characters.lean) | Among lattice characters with the Leech fixed-algebra embedding, 30 is the minimum | None |
| `exact_minima` | The copy and length bounds are attained | Membership of the three theories and the order-30 twisted sectors |
| `endpoint_unique` | Every finite endpoint at three copies is Moonshine | Charge-24 structure and two local identifications |
| `optimal_orders` | Every two-step solution passes through Leech and has orders at least 30 and 2 | Charge-24 structure and Lie conjugacy |
| `route` | All conclusions with an independently specified group | The preceding outstanding inputs and a group isomorphism |

## Which theories and moves count?

[Classes](VOAProof/Classes.lean) takes **all** nonzero strongly rational holomorphic complex VOAs in LeanVOA's universe-zero conventions, up to bijective conformal VOA isomorphism. A theorist cannot omit a competing theory, duplicate a vertex under another name, or choose an arbitrary list of permitted moves. Even a path of length zero needs a qualifying representative.

[Orbifolds](VOAProof/Orbifolds.lean) specifies a positive, type-zero cyclic extension. Both endpoints must qualify. The symmetry and its dual have the stated exact order and share the full fixed algebra. Each nonidentity power requires a genuine irreducible twisted module with positive lowest weight. The corresponding target eigenspace is identified, compatibly with every fixed mode, with the selected summand. For generators this is the integral-weight space. For other powers the definition requires the full fixed space of a normalized lift. Products are those of the target VOA, graded by its dual symmetry.

This is our formal interpretation of the cyclic operation in [van Ekeren, Möller and Scheithauer](https://arxiv.org/abs/1507.08142). Equivalence with the usual fusion-theoretic construction, including compatibility of lift choices, has yet to be formalized. The lower bounds use only necessary fixed-algebra and membership properties.

## Two arguments behind the bounds

1. A weight-one state gives a derivation. [CurrentSpectrum](VOAProof/CurrentSpectrum.lean) uses generalized eigenspaces and exponentials to show that finite symmetry forces every such zero mode to vanish. If a current remained, [FiniteQuiet](VOAProof/FiniteQuiet.lean) would produce operators with commutator equal to the identity on a nonzero finite-dimensional quotient. Taking the trace gives a contradiction. This works at every central charge.
2. At central charge 8 or 16 the character cannot have a missing weight-one term. [LowCharge](VOAProof/LowCharge.lean) applies Zhu modularity to the single adjoint module. [CharacterBound](VOAProof/CharacterBound.lean) and [ThermalBound](VOAProof/ThermalBound.lean) compare the character at two temperatures and their reciprocals. If weight one vanished, the vacuum and higher terms would give a strictly positive sum where modular symmetry requires zero. At charge 24 a separate [Lie algebra argument](VOAProof/Membership.lean) rules out a direct step.

## What still needs proof

- **Membership.** [Membership](VOAProof/Membership.lean) proves simplicity, self-duality and C₂-cofiniteness for the two lattice objects, and simplicity and self-duality are available for Moonshine. Admissible rationality and holomorphicity remain for all three, as does C₂-cofiniteness for Moonshine.
- **Order 30.** [ShiftWeights](VOAProof/ShiftWeights.lean) proves positivity in all 29 shifted cosets, occurrence of every dual eigenvalue and the integral selection rule for generators. It gives an explicit counterexample to taking every integral state for composite order. [ShiftModels](VOAProof/ShiftModels.lean) explains how the actual twisted modules and intertwiners would finish this step. Their construction remains open here.
- **Charge 24.** The proof needs the alternative of nonzero semisimple currents, the Leech theory, or no currents. It also needs identification of current-free successors of Leech and Moonshine. Equality of graded dimensions alone cannot supply an isomorphism.
- **Order optimality.** The arithmetic and the argument from simple root lines are checked. Putting an arbitrary relevant automorphism into the required Lie coordinates remains open.
- **The group name.** The standard build proves finiteness for Moonshine. The separate upstream [CFSG bridge](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/MoonshineCFSG) identifies its automorphism group with the rational Monster model. The optional local adapter has not been checked in this build.

See the [earlier construction notes](VOAProof/README.md), [elementary calculations](Elementary.md) and [compiler transcript](VOAProof/verification.txt). An axiom report checks proof dependencies. Always read the theorem type too, since explicit hypotheses do not appear in that report.

## Reproduce

Install Git and [elan](https://github.com/leanprover/elan). From this repository run

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
./VOAProof/verify.sh ./Lean_VOA endpoint
```

The build uses the upstream toolchain and can take substantial time and disk space. The separate `cfsg` mode is much larger.

## Acknowledgments

This project builds on [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. LeanVOA supplies the Moonshine construction, Zhu modularity and the finite automorphism theorem used here. The adapted root-space proof carries its original notice and [license](VOAProof/LeanVOA-LICENSE.txt).
