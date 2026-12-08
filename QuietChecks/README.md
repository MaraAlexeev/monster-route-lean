# The prime comparison across the three checkouts

This is an optional integration check. It is separate from the main verification transcript. It uses the actual types and theorems from the subdivision and reflection work.

[QuietMirror](QuietMirror.lean) checks that the copies used by the mirror proof give the required source and target decompositions. If the endpoints are quiet, the same embeddings kill the weight-one spaces on both axes and on the base. With normalized inversion, the residue proof supplies exactly the vector consumed by the rank-one reflection. Cyclic comparison then gives equality of the two points. It uses no separate multiplicity-one assumption. The second version obtains inversion from the two holomorphic trace realizations in [OneCube](../OneCube.md).

[QuietEdge](QuietEdge.lean) obtains both trace realizations using the actual source copy and the graded tensor cube. This gives the same conclusion without assuming a modular matrix. The cube construction itself is an input.

[EdgeFromFusion](EdgeFromFusion.lean) uses only the two endpoints to normalize inversion, assuming the three upstream fusion statements collected in `HuangAt`. It then gives the same comparison. This is the preferred calculation. [UseVerlinde](Pending/UseVerlinde.lean) is the proposed specialization of LeanVOA to remove that premise. It is awaiting the large genus-one import, is excluded from the script and has no verification report.

The hypotheses still include a strongly rational base of charge 24, a positive split spectrum, the full simple fusion grid, actual conformal copies at the two good quiet endpoints, and the auxiliary lattice extension with its ordinary module. A conditional implication between these structures does not construct them on an arbitrary edge.

## Reproduction

Use the project toolchain, Lean 4.35.0-rc3. Put the compiled main proof, subdivision and reflection modules and their dependencies on `LEAN_PATH`. Run `bash QuietChecks/check.sh`. The default uses separate imports.

The recorded check used the combined reflection module. Build it with the reflection checkout's `MirrorChecks/check.sh` through `MirrorTheorem`, using its four grid files from subdivision revision `724bae4` and the reflection sources at `7b4e411`. Put its output directory first on the path. Run `MIRROR_COMBINED=1 bash QuietChecks/check.sh`. This replaces only the two external imports by their combined import in a temporary file. All local proofs are identical. Keep the individual grid imports off this combined dependency path to avoid duplicate declarations.

The checked combined source had SHA-256 `5537d4c3b55aefe20a2248ab47518aa9fa749f41cb41ac5446cec91197bbe38e`. Its compiled object had SHA-256 `0ffeeaa96fc193dbb9fed69dbac623d1d6921ac75290946976585208d6f951fa`. The [reports](verification.txt) are the downstream compiler output using that object. Separate cross-checkout imports have not yet been tested here.
