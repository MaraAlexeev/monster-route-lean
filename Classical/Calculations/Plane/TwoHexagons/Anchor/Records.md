# Why the old names agree everywhere around the anchor

[The graph $C$](README.md) · [Opposite turns](../ReverseTurn.md) · [The original conflict](../FiveCuts.md) · [Script](records.py) · [Output](checks.txt)

The construction of $C$ is independent of our earlier drawing rules. Here we prove that the colored version realizes those rules. This comparison matters because a drawing can be correct near each vertex and still identify two names that have to stay distinct elsewhere.

## A name is now a coset

Use the [notation of the construction](README.md#one-count-and-one-braid). In the cone with apex $a$, call the common-neighbor chart at $a,p(U)$ the spoke at $U$. Left multiplication by $b_U$ gives the chart

$$
 T\longmapsto b_U p(T)=b_U b_T L .
$$

It puts $b$ at $U$ and fixes each neighbor of $U$ by the braid. For every remaining $T$, this gives a name to the old side entry $(U,T)$. Two names agree exactly when the cosets do. We will recover the entire list of occurrences of each name, including the table coordinate at each occurrence.

By moving the first table to $O$ we need only start with $Z=Bp(T)$. The remaining letter permutations have four orbits on the possible $T$, determined by $k=|O\cap T|$. The [orbit enumeration](Labels.md#the-unique-permutation) tests this directly. The following table gives the whole comparison.

| $k$ | Candidates for spokes containing $Z$ | Components of candidates | Spokes retained with color |
|---:|---:|---|---:|
| 18 | 384 | 3 of size 128 | 384 |
| 12 | 30 | 5 of size 6 | 30 |
| 6 | 6 | 6 singletons | 6 |
| 0 | 2 | 2 singletons | 1 |

## Why the test is exhaustive

A candidate spoke $H$ requires adjacency to $p(H)$. The uncolored label set of $Z$ must therefore meet $H\sqcup N_\Gamma(H)$ in 66 places. Count this for every table. The test is necessary, and the last row shows why it is insufficient on its own. The set at $Z$ also distinguishes it from $b$ and from every first neighbor by the number of marks.

For one root $H$ per component, apply $b_H$ to $Z$. If this is $p(U)$, the marks in its set of labels determine $U$. Check the whole set, then test the exact coset equality

$$
 b_U b_H B b_T\in L.
$$

To test membership, first return the image of $O$ to $O$ along the table search tree. Each letter is the intersection of the eleven pairs containing it. Their images recover the only possible letter permutation. Undo it using adjacent swaps. The resulting word must act trivially if the original belonged to $L$, since $L$ is faithful on marks. We check every one of the 306,936 labels and its shift. The residual word has even length, so its value at color zero determines every color.

**A whole component follows from one root.** Suppose $Z=b_Hp(U)$ and the next candidate is $W=sH$, with $s$ the switch on the table edge. The script verifies $W\sim U$ in $\Gamma$ at each such step. Hence $b_W p(U)=p(U)$. The braid gives $b_W s=b_H b_W$, so

$$
 b_W p(sU)=b_W s p(U)=b_H b_W p(U)=Z .
$$

Propagate on the entire component and check every return. Each spoke is injective. The necessary 66 test excludes every other occurrence. The independent search gives the component sizes above. With `--compare` the program finally compares all four resulting dictionaries, including every coordinate, with the previous [record generator](../reverse_turn.py).

## The one distinction color makes

Fifteen component roots give identity after cancellation. For $k=0$ the extra candidate is $H=T$ with coordinate $O$. Its residual is $(B b_T)^2$. It fixes every underlying label but adds 2 modulo three everywhere in the chosen orientation. Going the other way adds 1. No word in $L$ does that, since it preserves color zero on marks. Thus $(O,T)$ and $(T,O)$ coincide after erasing color and remain distinct here. The [kernel proof](Lift.md) gives the stronger three-to-one count.

## Opposite turns and the intermediate spokes

Take $K$ and the special vertex $Z=Bp(K)$ of [Opposite turns](../ReverseTurn.md#one-drawing-supplies-the-instructions-for-the-next). The record includes $(K,O)$, so $g=b_K B$ interchanges $b$ and $Z$. For each of the 384 shared centers $U$, read the paired coordinate $e(U)$ from the same record comparison at spokes $O,K$,

$$
 Bp(U)=b_Kp(e(U)).
$$

The earlier [six checks](../ReverseTurn.md#six-checks-for-the-names) verify the partial change of coordinates $e=P_K$. Here we make a direct check independent of that identity. The equality above is equivalent to $g p(U)=p(e(U))$, or to membership of $b_{e(U)} g b_U$ in $L$. The same cancellation test checks membership for all 384 words. Their actions on all 528 marks are exactly the old maps $F_U$, and these determine the coordinate changes by faithfulness.

Translate the whole original family of spokes by $g$. At the shared centers we have just recovered the original identifications. Each intermediate crossing now takes place in the single graph $C$. Its comparison of the 462 cuts is an isomorphism of the cut graphs. It therefore comes from a permutation of the letters, by [the cut graph argument](../Octahedron.md#why-one-step-of-a-symmetry-determines-the-next). It matches the inherited pairs. The [five determining cuts](../ReverseTurn.md#the-next-crossings) force it to be exactly the previously prescribed crossing.

Thus two predictions for the same source vertex have the same value, even from different starting spokes and even when no shared center sees that vertex. The inverse map gives the reverse implication. This supplies all 29,184 intermediate spokes at once. The assertion is about the prescribed names and the induced graphs in each chart. It places no requirement that unnamed positions in different copies remain distinct.

## Keeping the original core

Use a copy of $C$ for the neighbors of $a$ and a separate copy for those of $b$. Their central vertices are $b$ and $a$, respectively. Identify exactly their first-neighbor tables $p(U)$, with the same names. These form the same induced graph $\Gamma$ on both sides. Every second-neighbor name on each side has exactly the old support and coordinates by the comparisons above. More distant vertices have no table neighbors.

Retain the middle vertices and the comparisons between different sides prescribed in [Four ends](../FourEnds.md). These added edges do not lie within either anchor neighborhood. At a table edge every comparison involving two vertices on the same side already occurs inside a spoke. Those induced graphs are unchanged. A new vertex beyond the second neighbors cannot enter a table-edge chart. Thus every old core link survives together with all links through either of the two anchors.

This argument does not complete all the edges joining side vertices to tables or to each other. It gives no assertion about combining separate extensions outside the core.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
