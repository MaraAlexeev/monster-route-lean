# A dodecagon controls a hexagon

*AI-generated proof proposal for independent review · 15 December 2026. The only extra hypothesis is [deflation of all the induced twelve-cycles](TwoFrames.md). No identification of the resulting group is used.*

**Claim.** On every induced hexagon the affine $A_5$ translation lattice $Q$ has image of exponent dividing three. Equivalently every such hexagon is a quotient of $(Q/3Q)\rtimes S_6$.

Label $P_i=i$, $L_j=13+j$, with incidence given by $i+j\in\{0,1,3,9\}$ modulo 13. A hexagon is a triangle of noncollinear points together with its three sides. A projective change of coordinates takes any ordered triangle to any other. The argument uses the indicated twelve-cycle in each new labelling. It does not assume that the group itself admits these relabellings. Use the hexagon
$$
 (15,1,13,0,14,12).
$$
The first five nodes lie in the induced twelve-cycle
$$
 (15,1,13,0,14,\;8,18,4,23,6,20,7).
$$
Write the end swap of a path for its first generator conjugated successively by all the others. In the symmetric group of the deflated ring, the first five nodes and the last seven are the two paths between the same endpoints. Hence their end swaps coincide.

The omitted node $12$ meets the seven-node path at just $23$. It therefore braids with that path's end swap. One proof is to start the propagation at $23$ and conjugate successively by the other path nodes outwards on both sides. This again gives the end swap, and every conjugating generator commutes with $12$.

Thus the end swap along the five edges and the sixth edge have product with cube one. In the ordinary affine model take the first five reflections to be consecutive coordinate swaps and the last to be the affine reflection $x_1-x_6=1$ on the sum-zero hyperplane. Their end swap is the ordinary swap of $1,6$, so this product translates by $\pm(e_1-e_6)$. Coordinate permutations give the same cube relation for every root, proving the claim.

**Where this stops.** All translations in $3Q$ vanish. On the isolated hexagon the entire semidirect product $(Q/3Q)\rtimes S_6$ satisfies these cube relations. It still has a central subgroup of order three consisting of constant residue vectors. Number the hexagon switches from 0 to 5 in order. In the affine model the word
$$
 (s_0s_5s_2s_1s_4s_3)^4
$$
translates by $(1,-2,1,-2,1,1)$ with the convention in the checker. Every entry is one modulo three. Thus the cube relations alone on one hexagon do not kill this word. This is an obstruction for the isolated hexagon, not a counterexample on all 26 nodes.

 The stronger six-node relation in [Farooq, §1.4, equation (1.7)](https://www.academia.edu/171380475/Some_computations_in_the_Monster_group_and_related_topics) requires that further step. The twelve-cycle rule comes from [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494).

Run `python3 -B hexagon.py` for the incidence and end-swap checks.
