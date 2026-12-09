# Checking the full Monster route

The endpoint is [MonsterGoal.lean](MonsterGoal.lean). Read the [actual Lean output](monster-verification.txt) for the definitions and both final axiom lists. The central statement is

```lean
MonsterRoute.Canonical.monster_goal : Goal MonsterGriess.AutO
```

Here `Goal` is the [original route predicate](../VOAProof/CanonicalRoute.lean). It includes quantification over every finite list of orders. The second theorem joins this with `SharpMonster`, which packages the three minima and the result for second order two. Both theorems are closed. Their only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## What was checked

Lean 4.35.0-rc3 checked the final module on December 9, 2026. The check used compiled dependencies from successive runs. The group, route, genus-one and logarithmic proofs occur together in the same environment. Three Moonshine imports use LeanVOA's CFSG-compatible copies. The final group argument needs the simplicity of the specified rational Griess group and the lift of one conjugacy class. It does not import the much larger matrix generation bridge.

Some sources were checked together as a single Lean module. This matters for private names and imports. The [source manifest](full-sources.txt) fixes the exact 630 local compilation units in build order, including generated units. Source preparation reproduced all 630 hashes. Compiling the regenerated final module against the checked dependencies produced the same report byte for byte. A [Lean reader](ReadDirect.lean) inspected the imports of the actual compiled objects. The [comparison](compare_imports.py) matched all 630 sets of direct import names, ignoring implicit `Init`. There are [447 distinct direct external imports](external-imports.txt), which have further dependencies of their own. Those numbers describe the two route checks and their dependency closure. They exclude unrelated earlier work and the separate spherical theorem.

This is an incremental verification record. Comparing sources and imports does not independently check the bodies of cached proofs. The single clean replay below is provided for that purpose. It has not been run from scratch end to end. The individual source files with their uncombined imports have not all been compiled separately either.

## Inputs

Keep the three private projects together. The companion revisions are

| Directory | Revision |
|---|---|
| `monster-route-lean` | This revision, including the replay scripts. The endpoint first passed at `8a89585`. |
| `monster-multiplication` | `07239aed7d3c162974ef8f59e09d62be113051f3` |
| `monster-order-three` | `f7a2740944b2beb85a2b5e3ecc2c023c78b344e9` |

Use [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1), including its pinned MoonshineCFSG dependencies. Use a case-sensitive filesystem. The pinned CFSG tree distinguishes filenames by case. The [earlier build notes](../README.md#reproduce) describe the temporary filename workaround on the original Mac. That change concerned the separate certificate build. Following the source imports from the 447 external names through the VOA, MoonshineCFSG, CFSG and Certificates trees found neither of the two modified readers nor the large generation bridge. No certificate contents were changed. The local proof archive contains no external library checkout or compiled objects.

The VOA proof uses the toolchain of the upstream `MoonshineCFSG` directory. The top-level toolchain of the route checkout also serves other work. Run the supplied script so the intended compiler is selected.

## Rebuild from source

Start in the directory containing the three private projects. For a clean check use a new LeanVOA tree and the pinned Lean distribution. Do not fetch precompiled libraries. Lake can fetch Git sources at the revisions in the upstream manifest. The driver rejects preexisting Lean objects, isolates the artifact cache and disables package build downloads. It creates two links in the MoonshineCFSG working directory for relative certificate data paths. A case-sensitive volume is recommended.

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git Lean_VOA_clean
SOURCE_ONLY=1 LEAN_NUM_THREADS=2 bash monster-route-lean/QuietChecks/replay.sh \
  Lean_VOA_clean monster-multiplication monster-order-three clean-check
```

The [external audit](audit_external.py) checks package revisions, search paths, source provenance from Lake traces and transitive import names from compiled objects. It stops tracing at the supplied Lean toolchain. The output includes source hashes and an import graph. The clean starting condition and compilation logs matter independently of this audit.

The [passage proof](Passage.lean) was added after the 630-unit baseline. It uses the same staged module names. Both replay modes check it separately and compare the [four additional reports](passage-verification.txt). To check just this supplement in an already completed stage, run the following from the upstream MoonshineCFSG directory.

```sh
lake env bash /path/to/monster-route-lean/QuietChecks/check-passage.sh /path/to/clean-check
```

## Replay with existing dependencies

With Git, Python 3, Bash and elan available, run the following in the directory containing the three projects. Use a fresh output path. The build can take substantial time, memory and disk space.

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git
(cd Lean_VOA && lake exe cache get)
bash monster-route-lean/QuietChecks/replay.sh \
  Lean_VOA monster-multiplication monster-order-three route-check
```

Lake resolved the target list locally. Its check without building reported missing standalone targets, including the monolith and three VOA dependencies. The successful incremental run had these dependencies in separately prepared import directories. The replay asks Lake to build them in its own tree.

The [driver](replay.sh) stages the checked sources, asks Lake for the external modules and runs the [serial compiler](compile-stage.sh). The latter stops on a failed module, compares the final reports with the recorded output and audits the import names. It writes one log per module in the output directory. The final log is `MonsterGoal.log`. If the external objects are already available, the compiler can also be run under `lake env` in `Lean_VOA/MoonshineCFSG` with the absolute path of the prepared output directory.

For a source-only check, use this shorter command after obtaining LeanVOA. It does not invoke Lean or compile proofs.

```sh
python3 monster-route-lean/QuietChecks/prepare_route.py \
  Lean_VOA monster-multiplication monster-order-three route-sources
```

[Source preparation](prepare_route.py) verifies the two group generators, reconstructs the joint imports, checks each file hash and verifies the dependency order. The [prime selection](select_prime.py) omits two unnecessary finite enumerations. The [genus](assemble_genus.py) and [logarithmic](assemble_log.py) assemblers retain the general arguments from upstream files that also have unrelated classification applications. None of these steps inserts mathematical assumptions. The [development notes](README.md) give the intermediate theorem types, reports and earlier incremental commands.

## Scope for review

The formal result is about the specified cyclic moves, at three copies for the detour assertion, and the specified rational group. The [paper](../PaperProof.md) also discusses the relation to the usual classical orbifold convention. A useful independent review would check the convention for powers of smaller order and how one common multiplication constrains the choices of eigenspace. The Lean result does not require a converse identifying every classical convention with this definition. It also does not assert uniqueness of every holomorphic theory of charge 24 with no currents.
