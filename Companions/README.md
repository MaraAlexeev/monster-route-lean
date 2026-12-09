# Companion sources

These are the 181 files read from the two companion projects when reconstructing the 630 compilation units in the [source manifest](../QuietChecks/full-sources.txt). Each file was compared byte for byte with its original revision. The [replay guide](../QuietChecks/Replay.md) uses the copies here. No access to the original companion repositories is required.

| Directory | Role | Original revision |
|---|---|---|
| [monster-multiplication](monster-multiplication) | Subdivision and group comparison | `07239aed7d3c162974ef8f59e09d62be113051f3` |
| [monster-order-three](monster-order-three) | Reflection and group comparison | `f7a2740944b2beb85a2b5e3ecc2c023c78b344e9` |

To check the individual file hashes, run `shasum -a 256 -c SHA256SUMS` from this directory. Follow the replay guide to build the combined modules. Some source files refer to earlier development notes or standalone module layouts outside this selection.
