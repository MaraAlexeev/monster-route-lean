# How much freedom is there in a perfect arrangement?

Stand at the centre of a ball. Mark the direction to the centre of every equally large ball touching it. Two marks must be at least 60 degrees apart, or those two neighbours would overlap.

In 24 dimensions there is room for 196,560 marks. Once you have that many, **the angles between all of them are forced, up to relabelling**. You can turn or reflect the entire picture. You cannot change its shape, even by rearranging every point at once.

## What Lean checks

[Uniqueness.lean](Uniqueness.lean) takes a set of 196,560 real unit vectors in dimension 24. The only further hypothesis is that distinct vectors have inner product at most one half.

* `unit_kissing_unique` gives a linear isometry onto the normalized Leech configuration.
* `orthogonal_match` takes two such sets. Match the first to the Leech configuration, then undo the match for the second.

The hard steps, including the equality case of the spherical bound and the Bannai–Sloane classification, are due here to the formalization in [Math, Inc.'s Sphere-Packing-Lean](https://github.com/math-inc/Sphere-Packing-Lean/blob/1e98fb493088948ca7bbf47d7faed49cc5b39fc4/SpherePacking/Dim24/Uniqueness/BS81/KissingUniqueness.lean). This file assembles those results in the unit-sphere formulation above. See also [Cohn and Kumar on uniqueness](https://arxiv.org/abs/math/0607446).

This check uses Lean 4.28. The [integral proof](../VOAProof/LeechUnique.lean) in the main development runs independently with LeanVOA and identifies its specific lattice model. Neither build imports the other. The spherical theorem by itself makes no assertion about vertex products or groups.

## Reproduce

With Git and elan installed, run from the repository root.

```sh
git clone https://github.com/math-inc/Sphere-Packing-Lean.git ../sphere
git -C ../sphere checkout --detach 1e98fb493088948ca7bbf47d7faed49cc5b39fc4
(cd ../sphere && lake exe cache get Mathlib)
./Spherical/verify.sh ../sphere
```

The script checks the revision, builds the dependency, checks both statements and inspects three axiom lists. The [recorded run](verification.txt) uses only propositional extensionality, choice and quotient soundness.
