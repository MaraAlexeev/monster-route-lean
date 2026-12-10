# Which repetitions of the geometry can be ruled out?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

A possible objection to a local explanation of the Monster is that one could repeat its entire pattern several times and reconnect the copies. Can that give another Euclidean configuration which looks exactly the same nearby?

Here is a partial answer. **Keeping the seven-family configurations intact rules out every such repetition.** The proof uses only linear relations. No assumption about dimension or symmetry of the competing placement is necessary.

## Exact statement

Use the incidence graph with one vertex for each Moonshine family, one for each meeting triple, and edges for membership. Each triple carries its 24 distinct matched positions. Use a connected graph cover, finite or infinite. This means there is a specified projection onto this graph which is a bijection on the neighbors of each vertex. Copy each local Leech chart and each matching by this projection.

In [the gluing argument, §3](HairGluing.md), a tetrad change of frame gives seven families arranged in seven triples like the points and lines of the Fano plane. Use all those configurations and all their Monster translates. Require that starting at any lift of a family in such a configuration we can lift all seven families and seven triples together, respecting every incidence. This is a short loop condition. It holds, for example, if every six-edge cycle of this form closes, since any two distinct points of the plane are on one line. Starting at a point, lift its lines and thereby all other points. For a line away from the start, the three possible lifts from its three points then agree by those six-edge cycles.

Suppose the resulting marked points have a Euclidean placement preserving just the distances within each family, with distinct points still distinct. **The cover has only one copy.**

## Proof

As in the gluing argument, form the vector space $`R'`$ of a separate symmetric matrix space for every lifted family, identifying the projectors at matches. Use an algebraic direct sum even for an infinite cover. Projection gives $`p':R'\to V`$, where $`V`$ is the actual weight-two space.

The one subtlety is that the competing configuration need not have any group action. Do a separate calculation downstairs for each original family $`z`$. Form a vector space using just $`z`$ and its neighbors. Impose the identifications on the triples through $`z`$ and those among these neighbors on any of the specified planes through $`z`$. This little diagram is invariant under $`Q_z`$, since we included every translate of every plane.

Sections 2 through 4 of [the gluing proof](HairGluing.md) apply inside this diagram. The character projections use only $`Q_z`$. Every equality needed to match two character lines uses a shared position on one of the specified planes. The diagram space therefore maps isomorphically onto $`V^z`$, the fixed space of the sign $`z`$.

At any lift of $`z`$ we have a map from this diagram space to $`R'`$. The additional identifications are valid precisely where we used plane closure. Composing with $`p'`$ gives the preceding isomorphism, so we have a section on $`V^z`$ for each lift. At adjacent lifts the sections agree on their common fixed space. Indeed §5 uses only the common triple and the extra triples inside the same lifted planes to cover all the octad labels.

Now §6 applies. Each lifted triple supplies a section on all of $`V`$. All triples in one lifted plane give the same section by simultaneous sign eigenspaces **downstairs**. The frame changes connect all triples through each lifted family. Connectedness therefore gives just one section. Its image contains all chart spaces, so $`p'`$ is an isomorphism.

Finally center the proposed placement at the common frame centroid, as in [the metric proof](HairMetricRigidity.md). It gives a linear map out of $`R'`$. All lifts of any one position are equal in $`R'`$ because they have the same projection. Thus distinct copies would coincide in the placement. This proves the assertion.

## What this removes

An infinite tree can avoid the short cycles entirely. The [controls](HairGluingControl.md) show that it then admits many Euclidean placements. Once these particular cycles close, even an infinite covering cannot give a distinct faithful placement.

We assumed a projection to the actual incidence system, with its local matchings. A genuinely independent construction would have to derive the short cycles and the consistency of those local identifications. This private argument does not classify arrangements for which there is no such projection.
