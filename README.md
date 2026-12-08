# The route to the Monster

*In memory of John Horton Conway.*

Start with copies of the E₈ lattice theory. At each move, choose a cyclic symmetry, keep the states it fixes and extend the theory using twisted states. How soon can all the continuous symmetries disappear, leaving a finite group?

The proposed first encounter is

```
three copies of E₈  ── order 30 ──▶  Leech  ── order 2 ──▶  Moonshine
```

**Lean proves two lower bounds.** One or two copies can never reach a finite automorphism group, however many moves are allowed. With three copies, one move cannot suffice. These statements quantify over every path in the graph defined here.

**Lean also proves what every successful route must pass through.** Follow any such route from three copies and stop at the last theory with weight-one states (currents). Its dimensions in every grade agree with the Leech lattice theory. Every subsequent theory has the graded dimensions of Moonshine. This holds even for routes with detours.

The striking count is at weight two. Of the **196,884** dimensions there, 324 come from oscillations of 24 commuting currents. That leaves **196,560** dimensions, the number of shortest vectors of the Leech lattice. Lean proves that the simultaneous charges span all 24 directions. We still have to recover the lattice and the products of its vertex operators. The count by itself does not give 196,560 distinct charges.

**The full theorem is unfinished.** The bounds alone would also hold if no path existed. Proving that this particular path belongs to the graph, identifying every finite endpoint, and ruling out smaller first orders for arbitrary automorphisms still require work.

## Read the theorem

[CanonicalRoute.lean](VOAProof/CanonicalRoute.lean) is the main file. Its final commands print the hypotheses and the conclusion. The older configurable family is retained for the auxiliary results that use it.

| Lean result | What it says | Additional inputs |
|---|---|---|
| `lower_bounds` | At least three copies, and at least two steps at three copies | None |
| `forced_passage` | Locates the last theory with currents on every recorded route, with the graded dimensions described above | None |
| `middle_structure`, `two_step_profiles` | In two moves that theory must be the middle one | None |
| `endpoint_character` | Every finite endpoint at three copies has the full Moonshine character | None |
| `character_first_order` | For a lattice character followed by one more move to finite symmetry, the first order is at least 30 | None |
| `constructed_chain` in [Endpoint](VOAProof/Endpoint.lean) | Both fixed algebras embed, with the specified orders and dual fixed spaces. Moonshine has finite symmetry | None |
| `inversion_cyclic` in [InversionEdge](VOAProof/InversionEdge.lean) | The second construction satisfies the twisted-sector rule | None |
| `exact_character_minimum` in [Characters](VOAProof/Characters.lean) | Among lattice characters with the Leech fixed-algebra embedding, 30 is the minimum | None |
| `exact_minima` | The copy and length bounds are attained | Membership of the three theories and the order-30 twisted sectors |
| `least_character_orders` | Among two-move solutions beginning with a lattice character, (30, 2) is componentwise least | Same two construction inputs |
| `endpoint_unique` | Every finite endpoint at three copies is Moonshine | Leech recognition and two local Moonshine identifications |
| `optimal_orders` | Every two-step solution passes through Leech and has orders at least 30 and 2 | Leech recognition and Lie conjugacy |
| `route` | All conclusions with an independently specified group | The preceding outstanding inputs and a group isomorphism |

“None” means no additional classification or construction hypotheses. Statements about successful paths still require a path. [Path.record](VOAProof/CanonicalRoute.lean) records intermediate vertices, so the passage theorem can distinguish two walks with the same orders.

## Which theories and moves count?

[Classes](VOAProof/Classes.lean) takes **all** nonzero strongly rational holomorphic complex VOAs in LeanVOA's universe-zero conventions, up to bijective conformal VOA isomorphism. A theorist cannot omit a competing theory, duplicate a vertex under another name, or choose an arbitrary list of permitted moves. Even a path of length zero needs a qualifying representative.

[Orbifolds](VOAProof/Orbifolds.lean) specifies a positive, type-zero cyclic extension. Both endpoints must qualify. The symmetry and its dual have the stated exact order and share the full fixed algebra. Each nonidentity power requires a genuine irreducible twisted module with positive lowest weight. The corresponding target eigenspace is identified, compatibly with every fixed mode, with the selected summand. For generators this is the integral-weight space. For other powers the definition requires the full fixed space of a normalized lift. Products are those of the target VOA, graded by its dual symmetry.

This is our formal interpretation of the cyclic operation in [van Ekeren, Möller and Scheithauer](https://arxiv.org/abs/1507.08142). Equivalence with the usual fusion-theoretic construction, including compatibility of lift choices, has yet to be formalized. The lower bounds use only necessary fixed-algebra and membership properties.

## Two arguments behind the bounds

1. A weight-one state gives a derivation. [CurrentSpectrum](VOAProof/CurrentSpectrum.lean) uses generalized eigenspaces and exponentials to show that finite symmetry forces every such zero mode to vanish. If a current remained, [FiniteQuiet](VOAProof/FiniteQuiet.lean) would produce operators with commutator equal to the identity on a nonzero finite-dimensional quotient. Taking the trace gives a contradiction. This works at every central charge.
2. At central charge 8 or 16 the character cannot have a missing weight-one term. [LowCharge](VOAProof/LowCharge.lean) applies Zhu modularity to the single adjoint module. [CharacterBound](VOAProof/CharacterBound.lean) and [ThermalBound](VOAProof/ThermalBound.lean) compare the character at two temperatures and their reciprocals. If weight one vanished, the vacuum and higher terms would give a strictly positive sum where modular symmetry requires zero. At charge 24 a separate [Lie algebra argument](VOAProof/Membership.lean) rules out a direct step.

## Why the Leech and Moonshine numbers appear

At central charge 24, write *d* for the dimension at weight one. [Character24](VOAProof/Character24.lean) proves the character is *j* − 744 + *d*, both analytically and coefficient by coefficient. Thus even without knowing *d*, we know the dimension at weight two. [Rigidity24](VOAProof/Rigidity24.lean) shows that a conformal inclusion of the concrete Leech or Moonshine theory into a qualifying theory is automatically onto. Constructing such an inclusion remains the hard direction.

The next step follows the ideas of Dong and Mason on [small central charges](https://arxiv.org/abs/math/0203005) and [effective central charge](https://arxiv.org/abs/math/0201318).

1. [PrimaryTrace](VOAProof/PrimaryTrace.lean) proves trace vanishing for primary states of weight two. [QuadraticCurrent](VOAProof/QuadraticCurrent.lean) and [Killing24](VOAProof/Killing24.lean) deduce that the Killing form on currents equals the invariant pairing times (*d* − 24)/12.
2. At *d* = 24 the Killing form vanishes. A [second trace](VOAProof/SecondTrace.lean) on weight two instead gives **32,760** times the pairing. A [solvable Lie algebra argument](VOAProof/SolvableTrace.lean) then forces every commutator to vanish. [CurrentTrichotomy](VOAProof/CurrentTrichotomy.lean) proves the three alternatives of zero, nonzero semisimple, or 24-dimensional abelian currents.
3. Nonzero semisimple currents cannot all disappear in a single cyclic move. Consequently the last theory with currents has 24 commuting ones. [Heisenberg24](VOAProof/Heisenberg24.lean) builds dual bases and proves the oscillator relations. [GroundStates](VOAProof/GroundStates.lean) splits off 24 single and 300 symmetric double oscillators at weight two. [Charges24](VOAProof/Charges24.lean) proves the spanning result for actual simultaneous eigenvectors without assuming diagonalizability.

## What still needs proof

- **Membership.** [Membership](VOAProof/Membership.lean) proves simplicity, self-duality and C₂-cofiniteness for the two lattice objects, and simplicity and self-duality are available for Moonshine. Admissible rationality and holomorphicity remain for all three, as does C₂-cofiniteness for Moonshine.
- **Order 30.** [ShiftWeights](VOAProof/ShiftWeights.lean) proves positivity in all 29 shifted cosets, occurrence of every dual eigenvalue and the integral selection rule for generators. It gives an explicit counterexample to taking every integral state for composite order. [ShiftModels](VOAProof/ShiftModels.lean) explains how the actual twisted modules and intertwiners would finish this step. Their construction remains open here.
- **Leech recognition.** Construct a conformal inclusion of the Leech theory in the abelian case of the proved trichotomy.
- **Moonshine recognition.** Construct a conformal inclusion of Moonshine in each current-free successor of Leech or Moonshine. [Carnahan's work on orbifolds](https://arxiv.org/abs/1705.01281) is relevant background. A match in every graded dimension still leaves the products to be identified.
- **Order optimality.** The arithmetic and the argument from simple root lines are checked. Putting an arbitrary relevant automorphism into the required Lie coordinates remains open.
- **The group name.** The standard build proves finiteness for Moonshine. The separate upstream [CFSG bridge](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/MoonshineCFSG) identifies its automorphism group with the rational Monster model. The optional local adapter has not been checked in this build.

See the [earlier construction notes](VOAProof/README.md), [elementary calculations](Elementary.md) and [compiler transcript](VOAProof/verification.txt). An axiom report checks proof dependencies. Always read the theorem type too, since explicit hypotheses do not appear in that report.

## Reproduce

The [recorded run](VOAProof/verification.txt) compiled 67 local modules with Lean 4.35.0-rc3. It printed 163 axiom lists. The [audit](VOAProof/audit.py) found only standard Lean dependencies in those lists. The transcript includes some nonfatal style and deprecation warnings. The optional `WithCFSG` adapter is outside this count.

Install Git, Python 3 and [elan](https://github.com/leanprover/elan). From this repository run

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
./VOAProof/verify.sh ./Lean_VOA endpoint
```

The build uses the upstream toolchain and can take substantial time and disk space. The separate `cfsg` mode is much larger.

## Acknowledgments

This project builds on [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. LeanVOA supplies the Moonshine construction, Zhu modularity and the finite automorphism theorem used here. The adapted root-space proof carries its original notice and [license](VOAProof/LeanVOA-LICENSE.txt).
