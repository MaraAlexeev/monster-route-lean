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

## Start with the ZIP

Download the [proof ZIP](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip) or clone this repository. Unzip it and open a terminal **in the directory containing this project's README and QuietChecks**. Run all commands below from there. The [companion sources](../Companions/README.md) are included. You do not need access to any other private repository.

The ZIP contains the project sources, scripts and verification reports. External libraries and compiled objects are separate. Read the reports directly if you only want to see the theorem and its axioms.

### Check the sources without installing Lean

You need Git, Python 3 and internet access to obtain [LeanVOA v1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965). Use a fresh directory for each output. The first two lines give you the upstream checkout needed for either kind of check.

```sh
git clone --depth 1 --branch v1.1 https://github.com/Fedor-Popov/Lean_VOA.git ../Lean_VOA
git -C ../Lean_VOA rev-parse HEAD
python3 QuietChecks/prepare_route.py ../Lean_VOA Companions/monster-multiplication Companions/monster-order-three ../route-sources
```

The Git revision should be `faedf8eb9e3fe275d3ac09e645aac694e496e965`. The final line of output should report **630 matching local sources and 447 direct external imports**. This checks source hashes and ordering. Only a Lean run checks the proofs. The additional passage theorem is checked separately by the full driver.

### Rebuild in Lean

Use a case-sensitive filesystem, for example on Linux. The upstream CFSG project distinguishes filenames by case. Install Bash, Git, Python 3 and [elan](https://github.com/leanprover/elan), the Lean toolchain manager. Allow substantial time, memory, disk space and network access. The driver uses Lean 4.35.0-rc3 from the upstream MoonshineCFSG directory. The root toolchain here also serves older work.

With the fresh upstream checkout above, run

```sh
elan toolchain install leanprover/lean4:v4.35.0-rc3
SOURCE_ONLY=1 LEAN_NUM_THREADS=2 bash QuietChecks/replay.sh ../Lean_VOA Companions/monster-multiplication Companions/monster-order-three ../clean-check
```

Lake fetches the pinned package sources. The driver rejects a tree containing compiled Lean objects in this mode, isolates the artifact cache and disables package build downloads. It creates two links in the MoonshineCFSG checkout for relative certificate paths. The [external audit](audit_external.py) checks revisions, paths, Lake traces and transitive imports up to the Lean toolchain. Keep the build logs alongside that audit.

A successful run exits with status zero. Compare `../clean-check/MonsterGoal.log` with the [recorded theorem output](monster-verification.txt) and `../clean-check/Passage.log` with the [passage report](passage-verification.txt). The driver performs both comparisons. If a run stops, inspect the last module log and use a new output path for a new run. A clean run also needs a fresh upstream tree.

### Alternative with cached dependencies

If you want to reuse compiled dependencies, omit `SOURCE_ONLY=1`. The following commands assume the same directory layout and select a different output path.

```sh
(cd ../Lean_VOA && lake exe cache get)
bash QuietChecks/replay.sh ../Lean_VOA Companions/monster-multiplication Companions/monster-order-three ../route-check
```

### What the scripts do

The [driver](replay.sh) stages the checked sources, asks Lake for the external modules and runs the [serial compiler](compile-stage.sh). The latter stops on a failed module, compares the final reports with the recorded output and audits the import names. It writes one log per module in the output directory. The baseline ends with `MonsterGoal.log`. The driver then runs [the passage check](check-passage.sh). If the external objects are already available, the compiler can also be run under `lake env` in `Lean_VOA/MoonshineCFSG` with the absolute path of the prepared output directory.

[Source preparation](prepare_route.py) verifies the two group generators, reconstructs the joint imports, checks each file hash and verifies the dependency order. The [prime selection](select_prime.py) omits two unnecessary finite enumerations. The [genus](assemble_genus.py) and [logarithmic](assemble_log.py) assemblers retain the general arguments from upstream files that also have unrelated classification applications. None of these steps inserts mathematical assumptions. The [development notes](README.md) give the intermediate theorem types, reports and earlier incremental commands.

## Scope for review

The formal result is about the specified cyclic moves, at three copies for the detour assertion, and the specified rational group. The [paper](../PaperProof.md) also discusses the relation to the usual classical orbifold convention. A useful independent review would check the convention for powers of smaller order and how one common multiplication constrains the choices of eigenspace. The Lean result does not require a converse identifying every classical convention with this definition. It also does not assert uniqueness of every holomorphic theory of charge 24 with no currents.
