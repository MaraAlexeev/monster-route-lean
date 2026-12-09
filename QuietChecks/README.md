# The prime comparison across the three checkouts

This is an optional integration check. It is separate from the main verification transcript. It uses the actual types and theorems from the subdivision and reflection work.

## The modular input is proved

[UseEigen](UseEigen.lean) proves `goal_of_regular`. Its conclusion is the original `Goal G`, including paths of arbitrary length. The two arguments are now the isomorphism with the full Moonshine group and `RegularInputs`. The group is identified separately below. The remaining mathematical application is admissible rationality of the finite cyclic fixed algebra of each good source. A combined check must use the same Moonshine imports throughout.

[UseRows](UseRows.lean) applies the genus-one theorem on precisely the family used by the route. The right and left vacuum formulas were already proved on that family. [UseEigen](UseEigen.lean) also supplies the earlier formulation `HuangAt`. See the reports for the [upstream theorem](genus-verification.txt), the [row application](use-rows-verification.txt) and the [route application](use-eigen-verification.txt).

To reproduce the checks, put the ordinary check output and its dependencies on `LEAN_PATH`, set `LEAN_VOA_ROOT` to the pinned v1.1 tree and run `bash check-genus.sh`. The [assembler](assemble_genus.py) verifies [142 source hashes](genus-sources.txt) and groups these files into ten units. It keeps the transport proof and drops the subsequent central-charge-one application and its import. It qualifies one ambiguous antidiagonal name. All ten generated files were reproduced byte for byte. The upstream run printed 326 warnings, including deprecated names and unused simplifications. Neither local application printed a warning. The check used combined imports. The individual upstream import path has its own build.

## The optimal route with the rational Monster

[SharpFromAxes](SharpFromAxes.lean) proves `MonsterRoute.Canonical.sharp_from_axes : SharpMonster` without hypotheses. Read the [definition](../VOAProof/Bridge/WithGeneration.lean) for the exact quantifiers. It gives the witnessed path, finiteness, all three minima, and the two destinations and group for **every** successful pair with second order two. Arbitrary detours are a separate question.

The input is `MonsterRoute.AxisClass.exact_group` in the reflection checkout, `GroupChecks/ActualLift.lean` at `6299a79`. The liftable subgroup of the rational Griess group contains a whole nonidentity conjugacy class. The construction gives the sign on every conjugate axis using a common positive form. It does not presuppose that the conjugating element lifts. Simplicity gives the whole group. This avoids the stronger matrix generation theorem. The identification here is with the specified rational model. There is no new order calculation in this adapter.

The [two reports](axes-verification.txt) used the earlier route mirror through `InversionUnique` (the incremental tree for `9637443`), the unchanged `WithGeneration` adapter compiled afresh and the reflection team's combined `ExactGroupCheck` import. To repeat the check, include the compiled route mirror and the group output and its dependencies on `LEAN_PATH`, all using LeanVOA v1.1's MoonshineCFSG imports. See `GroupChecks/verify.sh` in that checkout. Run `GROUP_COMBINED=1 bash check-axes.sh`. The default separate group imports have not been tested here. Do not mix the ordinary Moonshine imports with their mirror copies.

## The two ordinary inputs are proved

[UseOrdinary](UseOrdinary.lean) proves `ordinary_and_native` and applies it to the full problem in `goal_of_regular_eigen`. The remaining arguments are the group isomorphism, fixed rationality and LeanVOA's fusion eigenvector statement. The [two reports](use-ordinary-verification.txt) are separate from the main transcript.

For each strongly rational algebra, choose the actual representing tensor products. Take the associator defined by their four-point evaluations and the braiding from upper exchange. The five-point sewing, triangle and hexagon theorems give the required coherence. Faithfulness of the iterate and continuation from a small interval give the correspondence on general ordinary modules. The same choices supply the pointed comparisons on the fixed algebra and the auxiliary lattice. No agreement between arbitrary choices of bases on overlapping lists is presumed.

To reproduce this step, keep the series output and its dependencies on `LEAN_PATH`. Set `LEAN_VOA_ROOT` as below and use subdivision revision `2f8fbeb` for `SUBDIVISION_SRC`. Run `bash check-ordinary.sh`. Supply the imports outside the batches on the path, including the original six chart files used by the reflection project in `MirrorChecks/ordinary-piece.sh`. The subdivision check uses [four sources](law-sources.txt) and gives [six reports](law-verification.txt).

The [upstream manifest](ordinary-sources.txt) contains the eight tensor files from the previous check and 75 more files from LeanVOA v1.1. The [assembler](assemble_ordinary.py) checks their hashes. All declarations are retained. Combining files changes name resolution. In the temporary input it qualifies references to Mathlib's monoidal tensor and unitors in two Tannakian files. It also relaxes transparency for matching a linear map in `TensorCatFaithful`. The five new upstream batches produced 145 warnings. Both downstream reports were clean. This is a combined source check. The separate imports have yet to be checked together.

## Reduction to ordinary data

[GoalFromNative](GoalFromNative.lean) proves `goal_of_native` for the original problem, including arbitrary detours. This is a conditional theorem. Its exact remaining arguments are

* an isomorphism of the proposed group with the full conformal group of Moonshine,
* `RegularInputs`, admissible rationality of the fixed algebra of every finite cyclic action on a good source,
* `OrdinaryTheory`, correspondence between ordinary tensor maps and fields for strongly rational algebras,
* `NativeInputs`, coherent ordinary tensor products whose associator evaluates the four-point functions and whose braiding is the upper exchange,
* the LeanVOA fusion eigenvector statement.

The two ordinary inputs can use the same tensor structure. The latter applies both over the fixed base and to the strongly rational rank-one lattice. Its ordinary arrows give the two scalar comparisons, hence the sign and coset constructions below. No assumption in this implication asks for a cyclic table, a twisted sample, or a multiplication on a proposed Moonshine extension.

The [20 native reports](native-core-verification.txt) and [two joint reports](native-verification.txt) use the same family throughout. Run the series check described below with `LEAN_VOA_ROOT` set to the LeanVOA v1.1 root and its imports through `TensorCatUnit` and `AssocConverseAnalytic` available. The script also checks the [eight upstream sources](tensor-sources.txt). They were combined intact, with their imports gathered and their sections closed. Lean emitted three tactic suggestions for that upstream batch. The two downstream transcripts were clean. This does not verify the full upstream hexagon, genus-one, logarithmic or group imports.

## Ordinary tensor maps and the vacuum calculation

[GoalFromOrdinary](GoalFromOrdinary.lean) proves `goal_of_eigen` with five inputs. These are the group isomorphism, rationality of the cyclic fixed algebra, ordinary tensor correspondence on strongly rational algebras, the localized comparisons, and the exact upstream fusion eigenvector statement. The [two reports](ordinary-verification.txt) extend the sign check. [OrdinaryInduction](../VOAProof/OrdinaryInduction.lean) supplies both uses of the action below. [VacuumRows](../VOAProof/VacuumRows.lean) applies both vacuum theorems to the same pinned family and identifies the weight of the dual partner. Only the eigenvector theorem remains to specialize for this fusion calculation.

## Constructing the second axis at the right time

[GoalFromSeries](GoalFromSeries.lean) proves `comparisons_of_series`. The remaining data at this step are ordinary skew and associativity comparisons on the base and their coherent pairing with the rank-one lattice. They replace the separate sign tests, projective exchange and single coset.

The order of the argument matters. The ordinary data first supply the skew tests and exchange on each divisor subgroup. Subdivision proves the diagonal identity using its earlier witness. Only **after** that identity is available do we construct the subgroup extension for divisor one. Its presentation becomes a copy over the original base by projection, using simplicity, distinctness and fusion support. The reflection argument now has both actual axes. The coset conclusion only asserts existence, so no equality between two independently chosen vertical realizations is needed. This uses the subdivision project's sign adapter and the reflection project's skew calculation.

The [120 reports](series-core-verification.txt) and [two applications](series-verification.txt) used the same combined imports. To reproduce them, first run the canonical script with `PRIME_COMBINED=1 WITH_SIGNS=1` as below and prepend its output directory to `LEAN_PATH`. Keep the compiled dependencies there, including the LeanVOA imports of the reflection files. Set `MIRROR_SRC` to the absolute reflection `VOAProof` directory at `5da0c12` and `SUBDIVISION_SRC` to subdivision's at `7e1a9d1`. Run `bash check-series.sh`. The [manifest](series-sources.txt) records the 100 source hashes for both stages, including the 13 shared files. The additional subdivision file is unchanged at `2f8fbeb`. The assembler strips internal imports, closes one open section and keeps the original declaration bodies. The checked first stage has SHA-256 `d1edd2b09ec40ea09c0afbdfc9ea8c1b6182079815ec23c72e1fdc5ac8bb643c`. Individual imports remain untested.

## Removing the twisted input

[GoalFromActions](GoalFromActions.lean) proves `goal_of_actions`. This is a conditional theorem with the full original conclusion. The [three reports](actions-verification.txt) are part of the sign check below. It takes

* the group identification and admissible rationality of the finite cyclic fixed algebras of good sources,
* the ordinary [action squares](../SimpleOrbit.md) on every simple over the indicated admissible fixed algebras, and the exclusion of other simple outputs for a horizontal generator times another source piece,
* the localized comparisons below, including the required single coset, and the upstream fusion input.

The prime test brings positivity with it. For admissible turns the same ordinary action data first give positivity and then, after the one-row computation, a generator sample. All the source summands, their separation, the completion of the ordinary list and the two applications to twisted modules are now proved. This removes both the independently supplied twisted sample and the hypothesis of a positive table on the admissible branch.

## Removing the divisor extensions

[GoalFromSigns](GoalFromSigns.lean) proves `goal_of_comparisons` with the localized diagonal argument from subdivision. It reaches the full goal, detours included. Use the same ordinary row computation as below. In the admissible branch the table is required only at actions selected by `Needed`. There is still a generator sample requirement on every admissible action. After type zero and the preliminary tests, supply normalized ordinary arrows, their scalar comparison cocycle, the skew tests, projective exchange on the proper divisor subgroups, and the indicated single coset when the diagonal is trivial. The proof obtains the diagonal from earlier witnesses, constructs the divisor extensions, and proves the overlap, reflection and current implications. The actual comparison data, the ordinary hypotheses, the samples, the upstream specialization and the group identification are still inputs.

The [additional report](sign-verification.txt) used the three combined subdivision modules at `7e1a9d1`. All 59 bodies and their combined imports were compared with that revision. In the reproduction instructions below use that revision throughout instead of the earlier subdivision revision. After the direct build, put its output on the path and run `python3 integration/prime-check.py BOX --boxes`. Add BOX to the path and run `python3 integration/prime-check.py SIGN --sign`. Add SIGN to the path as well. Set `WITH_SIGNS=1` when running the canonical script. The extra combined source SHA-256 values are

* `BoxCheck` — `8e668ef3d21ff03c41b82b84aabac6fde4578081dd2c91e7b3d7c183b0afef23`
* `SignCheck` — `06ce334c374d32eb9daf0b5ccbee3a009c6ceb40eb1672f60c2979a901328baa`

## Starting with one row

[GoalFromRows](GoalFromRows.lean) proves `ordinary_table` and `goal_of_rows`. On a good source, take an ordinary family with an actual source row, fixed rationality, positivity and the pinned fusion input `RowHuang`. Exclude other simple outputs when the row generator multiplies another source summand. Lean constructs the preliminary table, including type residues, and proves the support rule at type zero on the same labels. This calculation precedes the twisted generator test. The goal still needs a generator sample, divisor and coset constructions in the indicated cases, and the group identification. [UseRows](UseRows.lean) supplies the upstream specialization for `RowHuang`.

[GoalFromSource](GoalFromSource.lean) also removes the requirement to supply a complete family. Start with the irredundant source summands, their restriction maps and the exclusion on the generator. Strong rationality gives finiteness. The proof retains all the given summands when it adjoins representatives of the other classes.

The [five reports](rows-verification.txt) extend the combined check below. The script checks them against the saved output.

## The full conditional implication

[CanonicalGoal](CanonicalGoal.lean) proves `local_goal`, whose conclusion is the original four-part [Goal](../VOAProof/CanonicalRoute.lean). This includes every detour at the minimum number of copies. Lean still requires three inputs.

1. Identify the group in question with the conformal automorphisms of the concrete Moonshine algebra.
2. Supply `CanonicalTables LocalData` for the actual finite turns in the subdivision theorem. The preliminary branch needs a complete simple family, an embedded source generator with its phase, support for that generator and the type residues. For an admissible action one also needs a generator twisted sample, support after type zero, and the divisor presentations. On that same split family `LocalData` asks for rationality and, only on a quiet base with the specified weight occupied, the rank-one extension with one ordinary coset module. The [single row argument](../SingleRow.md) addresses the ordinary table on paper.
3. Supply `HuangAt`, the three specific upstream fusion statements, for the indicated finite index types. The proposed direct specialization is in [UseVerlinde](Pending/UseVerlinde.lean).

The general theorem `canonical_goal` allows other ways of organizing those local hypotheses. Its proof discharges the three applications of the table. [ReportCurrent](ReportCurrent.lean) obtains inversion from the two actual copies through [CopyTrace](CopyTrace.lean) and uses the residue theorem to produce the reflecting weight. The fusion dimensions give both the nonzero operators for reflection and uniqueness **over the common algebra** on every subgroup. In the separate composite reflection case the supplied weight determines its second coordinate modulo the order. The single coset theorem then supplies reflection. All these deductions refer to one and the same family whenever they are applied to a report.

### Reproducing this check

The [eight reports](canonical-verification.txt) use the combined imports. Use Lean 4.35.0-rc3 and the same LeanVOA and local dependencies as the main build. Use subdivision sources at `a4a229e` and reflection sources at `3134051`. Build subdivision's `PrimeCheck` with `python3 integration/prime-check.py OUT --direct` in its checkout. Put OUT and the compiled dependencies on `LEAN_PATH`, including the external modules imported by the reflection files. Keep other combined reflection objects off the import chain. Run from this checkout with absolute paths.

```sh
PRIME_COMBINED=1 MIRROR_SRC=/path/to/monster-order-three/VOAProof bash QuietChecks/check-canonical.sh
```

The script assembles 13 reflection files above the 42 subdivision files, with one definition of the shared grid. It then checks the three local files against those imports and audits the downstream reports. The observed combined files matched the indicated source revisions. Object hashes identify the particular local builds and may vary across environments.

| Input | SHA-256 |
|---|---|
| PrimeCheck source | `cd1100652a583990c14ff2c9b4d0cebb61236d6485e9a8996ead35f2a31c3002` |
| PrimeCheck object | `21d2223697f7581d9339de20548cbd010db7c56376f7a99195bf12b6032a0b37` |
| MirrorCore source | `3cb3de05a8fc3a9a80839ed8c7569eaa9e761b986b866f2791678375f8d935ad` |
| MirrorCore object | `559f57a8545bc1dfcfd3fc2615ea4ac1f0b87b783cb99ac078e431ac51654691` |

With all dependencies built separately, omit the two environment variables for the original individual imports. That mode remains untested.

## Earlier prime comparisons

[QuietMirror](QuietMirror.lean) checks that the copies used by the mirror proof give the required source and target decompositions. If the endpoints are quiet, the same embeddings kill the weight-one spaces on both axes and on the base. With normalized inversion, the residue proof supplies exactly the vector consumed by the rank-one reflection. Cyclic comparison then gives equality of the two points. It uses no separate multiplicity-one assumption. The second version obtains inversion from the two holomorphic trace realizations in [OneCube](../OneCube.md).

[QuietEdge](QuietEdge.lean) obtains both trace realizations using the actual source copy and the graded tensor cube. This gives the same conclusion without assuming a modular matrix. The cube construction itself is an input.

[EdgeFromFusion](EdgeFromFusion.lean) uses only the two endpoints to normalize inversion, assuming the three upstream fusion statements collected in `HuangAt`. It then gives the same comparison. This is the preferred calculation. [UseEigen](UseEigen.lean) supplies this premise in the separate genus-one check above.

The hypotheses still include a strongly rational base of charge 24, a positive split spectrum, the full simple fusion grid, actual conformal copies at the two good quiet endpoints, and the auxiliary lattice extension with its ordinary module. A conditional implication between these structures does not construct them on an arbitrary edge.

### Reproducing the earlier checks

Use the project toolchain, Lean 4.35.0-rc3. Put the compiled main proof, subdivision and reflection modules and their dependencies on `LEAN_PATH`. Run `bash QuietChecks/check.sh`. The default uses separate imports.

The recorded check used the combined reflection module. Build it with the reflection checkout's `MirrorChecks/check.sh` through `MirrorTheorem`, using its four grid files from subdivision revision `724bae4` and the reflection sources at `7b4e411`. Put its output directory first on the path. Run `MIRROR_COMBINED=1 bash QuietChecks/check.sh`. This replaces only the two external imports by their combined import in a temporary file. All local proofs are identical. Keep the individual grid imports off this combined dependency path to avoid duplicate declarations.

The checked combined source had SHA-256 `5537d4c3b55aefe20a2248ab47518aa9fa749f41cb41ac5446cec91197bbe38e`. Its compiled object had SHA-256 `0ffeeaa96fc193dbb9fed69dbac623d1d6921ac75290946976585208d6f951fa`. The [reports](verification.txt) are the downstream compiler output using that object. Separate cross-checkout imports have not yet been tested here.
