# The route to the Monster

*In memory of John Horton Conway.*

Can we single out the Monster by asking how few cyclic orbifolds it takes to get from copies of the E₈ lattice theory to a theory with only finitely many symmetries?

The candidate route goes from three copies of E₈ to the Leech lattice theory by a symmetry of order 30, then to Moonshine by an involution. Moonshine has a 196884-dimensional weight-two space. Its symmetries give the Monster.

**The full minimization theorem is open in this repository.** The distinction between constructing the two examples and excluding every competing route matters here.

## Read the proofs

- [The construction and its limits](VOAProof/README.md) explains what Lean has checked and where the remaining mathematics enters.
- [Distance](VOAProof/Distance.lean) proves that reaching Moonshine itself takes at least two steps in a broad embedding framework.
- [Inversion](VOAProof/Inversion.lean) verifies the irreducible twisted extension used to construct Moonshine.
- [Elementary calculations](Elementary.md) explains the two files that need only Lean's standard library.
- [Compiler report](VOAProof/verification.txt) records the checks. Read theorem statements as well as axiom reports. Explicit hypotheses are visible only in the statements.

## Reproduce

Install Git and [elan](https://github.com/leanprover/elan). From this repository run

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
./VOAProof/verify.sh ./Lean_VOA endpoint
```

The build uses the upstream toolchain and can take substantial time and disk space. The optional CFSG adapter is outside the checked endpoint build.

## Acknowledgments

This project builds on [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), Mathlib and the work of many mathematicians. The separate [LeanVOA group bridge](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/MoonshineCFSG) connects Moonshine to the rational Monster model using AxiomMath's CFSG project. The adapted root-space proof carries its original notice and [license](VOAProof/LeanVOA-LICENSE.txt).
