# Why the Monster appears, checked in Lean 4

The full shortest-route theorem is **conditional**. See the [current theorem and proof status](README.md). The earlier construction is in [VOAProof](VOAProof/README.md). It uses LeanVOA v1.1 and contains a checked isometry from the shifted lattice to the Golay-code Leech lattice, an exact minimum for lattice characters, and the remaining mathematical obligations. The new [distance theorem](VOAProof/Distance.lean) rules out a one-step path from three E8 copies to Moonshine for any admissibility rule in the embedding framework. The [stronger construction](VOAProof/Recognition.lean) includes both reverse symmetries, the irreducible inversion-twisted extension and a reduction to explicit sector and classification hypotheses. [Counterexamples](VOAProof/Boundary.lean) show why the unconstrained family interface cannot imply all seven fields. See [the verification record](VOAProof/verification.txt).

The two original standard-library files below are also inputs to that development. The instructions in this section run just those two files.

## Reproduce the check

Use Lean 4.36.0. With Lean's standard version manager, the included `lean-toolchain` selects the version. From this directory run

```sh
lean Route.lean
lean -j1 Lattice.lean
```

Only the Lean standard library is needed. The second file uses one worker to keep peak memory down. Its 30 finite checks can take a minute or more. Both files print the axioms of their principal theorems. The expected output is in `verification.txt`. The only axioms reported are Lean's usual `propext`, `Classical.choice` and `Quot.sound`. No theorem uses an admitted proof, a custom axiom, or the native evaluation oracle. Explicit hypotheses of a theorem are part of its type and do not appear in this axiom list.

## What Lean proves directly

* `Route.regular_bound` proves the lower bound 30 and uniqueness at equality for the displayed nine positive affine E8 labels. The identification of those integer labels with regular automorphisms is an external Lie-theoretic result.
* `Route.obstruction` and `Route.first_matching` prove that the arithmetic level-matching condition 60 divides 620m holds precisely for multiples of three. The interpretation as an orbifold consistency condition still needs proof in Lean.
* `Route.cycle_bound` bounds the order of a permutation cycle once a regular return label and a divisibility relation are given.
* `Shift.no_roots` rules out squared length 2 for **every** vector of the explicit glued coordinate set in the note. Its only premises specify the coordinates, the coset and the glue congruence.

### How to read the lattice theorem

Take three E8 blocks. Each is represented by eight integers t equal to twice the original coordinates. They have common parity and their sum is divisible by four. For coset k from 0 to 29, the shifted coordinates multiplied by 60 are 30t + 2kρ, with ρ = (0,1,2,3,4,5,6,23). Doubling the glue condition gives Σ(t·ρ) + 62k = 0 modulo 60. A root would have scaled squared length 7200.

`covers` bounds each possible coordinate using that length. `complete` proves by induction that the enumeration includes every admissible input within the bound. `in_block` proves that discarding duplicates and retaining only the dot product modulo 60 is safe. The kernel evaluates one finite test per coset using `decide +kernel`. The proof then rules out an arbitrary putative root. This is independent of the earlier Python calculation.

The LeanVOA development builds on this calculation, proves self-duality, constructs the lattice VOA and checks an explicit Leech isometry. The separate count of 196,560 longer vectors is outside this proof.

## What Lean proves conditionally

Read `World` and especially `Inputs` in Route.lean before reading `shortest_route`. A world is an abstract collection of objects and labelled steps. Its intended objects are isomorphism classes of strongly rational holomorphic vertex operator algebras of CFT type. Its steps are nontrivial ordinary anomaly-free cyclic orbifolds satisfying the positivity conditions, labelled by group order. Copies mean tensor copies of the E8 lattice theory. Only positive copy counts enter the minimization.

For every world satisfying **all** the input fields, Lean proves the existence of a route with three copies, two steps and orders 30 and 2. These values are successive minima. At three copies every finite endpoint equals the designated Moonshine object and has the designated group property. The separate theorem `crossing` proves that a route from nonzero to zero currents at charge 24 must contain a Leech-to-Moonshine step.

In this abstract file, `hasMonster` is a predicate parameter. [Reduction.lean](VOAProof/Reduction.lean) interprets it as an isomorphism of actual automorphism groups and constructs the path inputs conditionally. [Frontier.lean](VOAProof/Frontier.lean) lists what is left. Neither a complete instance of the intended orbifold relation nor an unconditional proof of its successive minima is provided.
