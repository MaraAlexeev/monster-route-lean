# What the proof answers

Private review of the proof at `d6e8f86`, 9 December 2026. The [question](Review/Question.md) was recorded before the final proof. An independent AI agent read it, reconstructed the mathematical obligations and looked for counterexamples. Its [referee report](Review/Referee.md) accepts the mathematics within that scope. Human review remains desirable. The report describes the state **before** the revisions below.

### Why this answers the extremal question

The only success condition is finiteness of the full group. Even a trivial group would qualify. No group order, axis, special involution or intermediate lattice is prescribed. Empty paths, returns to earlier vertices and powers of composite order are allowed.

| Question | Where to check |
|---|---|
| Can one or two copies ever succeed? | The second clause of [Goal](VOAProof/CanonicalRoute.lean) covers every positive copy count and every order list. |
| Is the lower bound attained? | Its first clause gives a successful path from three copies with orders 30 and 2. |
| Is there a simultaneous optimum? | The third clause excludes shorter paths. The fourth forces Leech and both separate lower bounds on every successful pair. The witness attains both. [SharpMonster](QuietChecks/monster-verification.txt) states the three least-element results explicitly. |
| Can another endpoint win, even by a detour? | The third clause identifies the conformal isomorphism class and full group for **every** successful order list from three copies. |
| Is this identification circular? | The [rational group](Companions/monster-order-three/GroupChecks/AxisClass.lean) acts on an independently specified algebra with a form. The proof identifies the full conformal group with it. A faithful action alone would be insufficient. |

The broad question “Why does the Monster exist?” admits many interpretations. This result singles it out by an extremal property. The choice of E₈ and cyclic orbifolds was motivated by the classical construction. The proof uses established results and makes no claim that these choices are inevitable. It leaves open any uniqueness question about theories outside the reachable component.

### Revisions prompted by review

* **One generator determines the extension.** [Paper §1](PaperProof.md) now needs just the first target eigenspace. A simple target forces all of its other eigenspaces by multiplication. An actual order-six example explains why checking one lift in isolation can give a spurious choice. The comparison with classical orbifold conventions is a paper argument on reachable vertices. The formal theorem uses the explicit [edge definition](VOAProof/Orbifolds.lean).
* **Even the two minimizing symmetries are determined up to conjugacy on their own sources.** The paper gives a short second argument for the bound 30 and its equality case. This additional conjugacy conclusion is on paper.
* **The last exit is stronger than a character calculation.** The [alternative Lean proof](QuietChecks/Passage.lean) first proves subdivision and the two prime tests together. These recognize any quiet stop reached from a nonquiet charge-24 source or from Moonshine. Only the final step uses the group comparison. On each successful walk from three copies, the vertex immediately after the last Leech visit and every vertex thereafter are Moonshine. Lean checked the [four declarations](QuietChecks/passage-verification.txt) against the existing dependencies. The original proof remains available unchanged.

The group in the closed theorem is the specified rational Griess group. The numerical order of the Monster is not a separate conclusion of that theorem. See the [paper](PaperProof.md) for the classical identifications and the [replay record](QuietChecks/Replay.md) for the precise scope of verification.
