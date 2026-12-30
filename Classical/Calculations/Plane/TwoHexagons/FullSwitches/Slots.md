# A cycle, a swap, and the fraction 37/2

Use the [explicit turn and tensor lifts](ExactPaths.md). Here the only change to the turn is a sign chosen independently at each of the 24 tensor slots. Write Rᵤ for the map fixing the entire old span and multiplying **both** new halves in slot j by (−1)^uⱼ. Put τ′=Rᵤ τ Rᵤ. Assume the ordinary row lifts, switches, and display half-turns are available. In particular we need the two permutations of [HalfTurn](HalfTurn.py) and the two row moves A=1239 and S=1234. The tensor factor on slots is the actual 24-dimensional row action.

**If the generated group is finite, u must belong to the extended binary Golay code C.** If the two permutation comparisons below are required to hold up to switches, all 24 signs must be the same. These are necessary conclusions under different hypotheses. Neither says that a legal u makes the full group finite.

## Lifting a permutation so it commutes with the turn

Write B for the span of the edge labels in V. For any coordinate permutation g preserving C, the alternating form β+g*β descends to V/B. Indeed β(x,a)=0 and β(a,x)=b(a,x) for a in B. Use the quotient labels (h,d) of ExactPaths, representing hp+ν_d with d avoiding 1. Choose a quadratic primitive F on the quotient with F(1,0)=0. On the old differences use its sign and the usual permutation of rays. On the new basis use

    |j,h,d⟩ ↦ (−1)^F(h,d) |gj,h,d′⟩,

where d′ is gd or its complement, whichever avoids 1. Polarization verifies the Pauli intertwining identity. On the even space this lift commutes with the turn because it has zero sign on edges and constant sign on each octad, and the octad Fourier matrix respects permutation of positions.

On the other triples the turn phases are α(j,d)=β(p,ν_d)+dⱼ and γ(d)=|d|/4 modulo two. Complement preserves γ, and

    F(1,d)+F(0,d) = β(p,ν_d)+β(gp,gν_d)
                   = α(j,d)+α(gj,d′).

For the second equality gν_d differs from ν_d′ by an edge-space element. Replacing gp by p on the left of β adds the bit d′ at g1, exactly the bit recording complementation. Thus all three arrows commute with g. The [check](slot.py) constructs lifts of orders 23 and 2.

An arbitrary lift of that permutation in the same tensor model differs by a Pauli switch and possibly the central sign z. Both are available, so the commuting lift is in the group regardless of the initial choice. For direct comparison with an even correction, τ′ conjugates every even switch exactly as τ does. This follows because Rᵤ commutes with every switch and the turned even switch has diagonal slot action. For an odd correction first remove the mirror of p. It reverses τ′, so its conjugate is the mirror times τ′. It must not silently be treated as a row operation. These observations also permit stripping the known factors before testing a comparison.

## Reading the discrepancy

For the commuting lift G of g, write w=u+gu. In the order old odd, new positive, new negative, the commutator τ′Gτ′⁻¹G⁻¹ gives the slot masks

    w, w, 0.

This follows by cycling the three arrows. Conjugating this commutator by τ′ gives 0,w,w, exactly R_w. On the old odd differences alone, w changes the triangle product on pᵢ,pⱼ,pᵢ−pⱼ by wᵢ+wⱼ. Thus any discrepancy allowed to be just a switch forces w constant. The 23-cycle π fixes 10, and the second permutation d fixes 13, so the constants are zero. Together they are transitive since d sends 10 to 9. Hence u is constant.

## Why finiteness still forces a codeword

For either permutation w has even weight. If any w lies outside C, the slot masks obtained by multiplying and conjugating R_w include **all even masks**. Here is a short binary certificate. Apply the linear operator

    H=(1+π)(1+π+π⁵+π⁶+π⁷+π⁹+π¹¹).

On even masks H has rank 11 and kills C, so its kernel there is exactly C. Each nonzero vector of its image spans the image under π. The check runs through all 2,047 such vectors. Thus the available masks include H applied to the pair 1,2. Its translates under π and d span dimension 23 in five rounds. This proves the assertion.

Take the resulting pure masks on 1,2 and 1,5. Conjugate the first by the path AS. A row lift acts on the tensor product by a spin matrix and the ordinary row matrix. The spin matrix cancels against its inverse in this conjugation. On each 24-dimensional copy the two involutions are sign changes on two planes. The projections of the transported first two axes onto axes 1 and 5 have rows (3,0)/4 and (−1,0)/4. Thus their product has trace

    24 − 4 − 4 + 4(9+1)/16 = 37/2.

A rational trace of a finite-order matrix must be an integer, since it is a sum of roots of unity. So the group is infinite in this case.

It follows that u+πu and u+du are both legal. Modulo C the sum of all 23 translates of u by π equals u. This sum is constant away from position 10. Since the full set is legal, u is congruent to either zero or the singleton 10. The second case makes u+du congruent to the pair 9,10, impossible by minimum weight eight. This proves the claim.

[Replay output](slot.txt). Use Python 3.10 or later with slot.py beside exact_paths.py. No external packages are needed.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-29 · Last updated 2026-12-29*
