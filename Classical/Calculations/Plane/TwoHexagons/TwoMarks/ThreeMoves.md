# Three moves and two paths

**Classification proposal for review.** The two explicit examples and the triangle comparison in [the overview](README.md) do not need this classification. Use the replay's coordinate numbering, all 10,626 sextet moves, one signed permutation per move, and the given starting mark. Signs are bits, added modulo two. A triangle is three minimal rays represented by x, y, and x−y, of squared length 32. A chart is an image of the 120 rays on the starting octad.

**Finding.** Up to ordering the two marks on each ray, there are two permissible rules. In either rule every move can additionally use its own ordinary switch. Three named moves determine which rule to use and how to order all 98,280 pairs of marks. The other moves have to obey the rule. Their arbitrary signs cannot be certified from the three moves alone.

| Move | Distinguished block, one-based |
|---|---|
| A | 1, 2, 3, 4 |
| B | 12, 14, 16, 19 |
| C | 9, 18, 23, 24 |

Each distinguished block determines its sextet. After the fixed-ray correction below, start at the edge 4(e₇+e₈) and compare **BACBCA** with **CABCAB**, in application order. The two paths arrive on the same ray. Equal signs select rule zero. Unequal signs select rule one.

## Precise test

Use the integer Leech row lattice L of [SixthAxis](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/SixthAxis.md). On V=L/2L put

- b(x,y) = x·y/8 modulo two,
- q(x) = x·x/16 modulo two.

The parity, code, and sum tests give index 2^(23+12+1) in the integer coordinate lattice. The normalized Gram determinant is therefore one. Thus V has dimension 24, b is nonsingular, and q polarizes to b. A linear form on V is exactly a switch since the pairing is perfect. The rays span V. This also follows from the explicit basis in the replay below.

Choose a bilinear β with diagonal q and with β(x,e)=0 for every edge e. To do this take a basis beginning with a basis for the edge span. That span is totally singular by the row formulas. Use q on the diagonal, b above it, and zero below. For each generator g choose a quadratic function Q_g with zero constant and polarization

    β(x,y) + β(gx,gy).

The displayed form is alternating, so upper-triangular integration gives Q_g. For A, B, and C normalize Q_g to vanish on ker(1+g) by subtracting a linear extension of its restriction there. This restriction is linear because the displayed polarization vanishes there. The replay checks these three Q_g are g-invariant. For the other moves one can use any primitive. If an involutive lift is desired, Q_g+Q_g∘g is linear and vanishes on ker(1+g), so equals a linear form composed with 1+g. Adding that linear form makes Q_g invariant.

Let s_g(r) be the sign bit for the move at its input ray. Let f be the given initial list on the starting chart E. For a list a write δa for its three-bit sum on a triangle.

**The full return condition holds exactly when there exist a bit λ, a list t on all rays, and a linear form ℓ_g per move such that**

    s_g(r) = t(r) + t(gr) + λ Q_g(r) + ℓ_g(r)
    δt = δf on E.

The second condition can use the 112 independent triangle relations on E, or one eight-bit switch test. Nothing in the equivalence assumes the lifts of different words agree whenever the words agree on rows.

### Reading the rule

This procedure determines the unknowns on an input that passes. On a failing input, reject if any required equality fails.

1. For each of A, B, and C read its signs on 16 independent fixed rays. Extend those bits arbitrarily to a linear form L_g on V. Subtract L_g from the sign list to get a corrected list h_g. The replay checks the fixed rays span ker(1+g), of dimension 16.
2. Compare the h-signs on the two six-step walks above. Their difference is λ. The replay checks their common endpoint and the difference one for the corresponding Q-signs.
3. Fix the value of t at one root ray temporarily to zero. Throughout the graph of A, B, and C propagate by t(gr)=t(r)+h_g(r)+λ Q_g(r). Use a spanning tree and check every other edge. The replay reaches all 98,280 rays. Correct the common additive constant to satisfy δt=δf on one initial triangle, then check the other initial conditions.
4. On any other move g, read s_g(r)+t(r)+t(gr)+λ Q_g(r) on a basis of 24 rays. Extend linearly and check the remaining rays against that extension. These checks ask for the same simple switch law each time. All lifts must be checked. A free sign on an unexamined step can defeat the test.

Why step 1 suffices even when the chosen extensions differ from the true ℓ_g follows from a direct sum. The difference ℓ_g+L_g vanishes on ker(1+g) and therefore prescribes a linear form on im(1+g). The replay checks that the three images are a direct sum of dimension 24. A **single** linear form ℓ therefore satisfies ℓ((1+g)x)=ℓ_g(x)+L_g(x) for all three moves. Replace t by t+ℓ. This leaves its initial triangle sums unchanged and makes all three corrected lists exactly t(r)+t(gr)+λ Q_g(r). This also proves that the readout is independent of all extension choices. The propagation distances may exceed 11. The procedure classifies the lifts, in place of shortening individual walks between triangles.

## Proof of the classification

Use the [triangle criterion](prior/Findings.md) and the [coordinate-octad alignment](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md) already established in the project. Under the return condition the transported triangle bit p is single-valued, it is δf on E, and

    p(gΔ) + p(Δ) = δs_g(Δ).

The short reductions in the [replay](prior/README.md) reach every root triangle. By coordinate alignment one may subtract δ of a global list so that p vanishes on every coordinate octad, including all triangles of edges.

**Every regular tetrahedron of minimal differences lies in a chart.** Translate its vertices to 0,x,y,z. Carry its first face to x=4(e₁−e₂), y=4(e₁−e₃), using the triangle reduction and legal signs, and orient if needed. The orientation follows also by picking the vertex of the chosen face where its first two sides share the first coordinate. Then z₁−z₂=z₁−z₃=4. For an edge or octad row all vertices already fit in a coordinate octad. For an odd row the three entries must be 3,−1,−1. Make the fourth entry 1 by a legal sign change fixing the first three. Such changes realize prescribed signs on four places by self-duality and minimum weight. Reflect using those four places as one block. This preserves the first two rays and makes z even. The even case now applies. On the four faces the triangle bits add to zero because every edge occurs twice in one chart.

**The second rule.** The label P(x,y,x−y)=β(x,y) is well defined on unordered triangles, since the three classes are singular, pairwise b-orthogonal, and add to zero. It vanishes on triangles containing an edge, hence on every coordinate octad. Its four face bits sum to zero by bilinearity and orthogonality. The change under g is δQ_g.

An all-even triangle outside the coordinate octads consists of rows on U=H∪J, W=H∪K, and U+W=J∪K for disjoint four-sets H,J,K. After orientations write x=a+b, y=a+c, x−y=b−c with ±2 entries on the respective four-sets. The three minus parities agree. Reversing any two signs in one of a,b,c preserves p. For example changing a gives x′=x+e and y′=y+e with e an edge. The tetrahedron with vertices 0,x,y,−e has two other faces in coordinate octads. The same argument applies to the other blocks by reorienting. Thus p depends just on the three octads and this common parity ε. Denote its two possible values by p₀ and p₁ for those octads.

Flipping one sign in each block gives x′=x+e and y′=y+h with e,h edges. The corresponding difference for P is β(e,y)=b(e,y)=1, since e meets the support of y in one position and all terms with an edge on the right vanish. In particular P supplies one parity change on every such triple.

**The odd rays.** Write (d,i) for the odd row with entries given by the signs of the Golay word d, except that the entry at i is multiplied by −3. Here d is taken modulo the all-ones word. For each d the 24 rays form a clique with pairwise differences on edges. By the tetrahedron identity the p-bits on triangles from two of these rays and one edge are a cut on the clique. Indeed take a third member of the clique, whose three differences form a coordinate triangle. Thus one may adjust the odd ray bits to make all these p-values zero.

Across two cliques choose a representative difference of words of weight at most 12. Direct dot products show that adjacency at absolute inner product 16 requires an octad U as the difference. The two alternatives are equal labels i outside U, or distinct labels i,j inside U. In each case orient with d and d+U, giving positive inner product 16. The third ray is an octad row on U. Call the first type of p-value Aᵢ(d,U). The second has one common value B(d,U). To see this, keep j fixed and vary i among the seven other labels in U. Two choices and the common opposite odd vertex give a tetrahedron with zero bit on the clique face and on the remaining coordinate-octad face. Varying j in the same way connects all ordered pairs of distinct labels. Clearly B(d,U)=B(d+U,U).

**One parity bit for the entire geometry.** Let U=H∪J and W=H∪K meet in four, and set R=U+W. Use the three odd vertices (d,i), (d+U,j), (d+W,k) along with 0. Write ε for the parity of the entries of d on H.

- Take i in H, j in J, and k in K. All three mixed faces have type B. On the fourth face the parity is ε+1, since both differences with the first vertex reverse exactly position i on H.
- Take i and j distinct in H, and k=j. The first two contributions are the same B(d,U) and B(d,W). The last is now Aⱼ(d+U,R). The fourth face has parity ε because both i and j are reversed on H.

Adding the two relations gives

    Aⱼ(d+U,R) + B(d+U,R) = p₀ + p₁.

For fixed R, any two labels outside R can occur together in such a block H. Adjoin the two labels to any three members of R and use their unique octad. Its intersection with R is four. Thus the right side is independent of the decomposition of R and of the label. It has the same value for any of the three octads by symmetry, and the graph of octads meeting in four is connected. This gives one universal bit λ. Subtract λP. The subtraction preserves the preceding zero conditions and makes A=B on all incidences and p₀=p₁ on all triples.

**Clearing the remaining bits.** On pairs (d,s) of a word modulo complement and a bit set

    T_U(d,s) = (d+U, s+B(d,U)).

These are involutions. For octads U,W meeting in four, the first tetrahedron relation gives T_U T_W T_(U+W) equal to the uniform bit change p₀ for their triple. This works in either order, since the fourth-face parity no longer matters. Therefore these two maps commute.

For intersection two, split U into two fours J,K separating the common points. The other four blocks of that sextet meet W in odd counts 3,1,1,1. Use the block H meeting it in three. Both J∪H and K∪H meet W in four. For disjoint U,W take the 16-point code supported on U∪W. Its dimension is five since the restriction to the complementary octad has rank seven. Besides 0, the whole support, U, and W it has 28 octads each meeting U and W in four. Any one and its sum with U work. In both cases T_U is a product of two maps commuting with T_W, times a scalar. Thus all the maps commute.

Adjoin the uniform bit flip z to this elementary abelian group. Take a linear character to the bits sending z to 1. Add its value on T_U to every row sign supported on U. This adjusts each B(d,U) and hence each T_U by that constant, and kills every p₀. The adjusted maps now satisfy T_U T_W=T_(U+W) for every four-intersection pair. By the [octad linearity lemma](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md#why-the-octad-relations-suffice) applied coordinatewise they extend to an action of the code. The all-ones word acts by a constant bit because it preserves every clique index and commutes with all translations between them. Remove this bit if necessary by adding to the row signs a code-linear character evaluating to 1 on the all-ones word. This preserves the zero triple bits.

The action now factors through the words modulo complement. Transport a single bit from clique 0 to each clique d. The difference between these assigned bits at d and d+U equals B(d,U). Adjust each whole clique by its assigned bit. All remaining triangle bits vanish. Restoring the previous adjustments proves

    p = δt + λP.

**Triangle-flat lists are exactly switches.** A list a with δa=0 gives edge bits xᵢ+xⱼ on differences and xᵢ+xⱼ+c on sums by ordinary coordinate triangles. On each octad the cut has even parity by the four-pair loop of the triangle criterion. Thus x is a codeword by self-duality. The switches from 2x and c times (1−4e₁) remove the edge bits. The remaining bits on each octad row are constant b(U), since two-position changes of signs use an edge. The all-even triple equations give octad linearity as above, so b extends to a linear functional on the code. The odd bits are constant on each clique and have difference b(U) between adjacent cliques. Consequently b vanishes on the all-ones word. Write b(U)=h·U for an even-weight binary vector h. The switch of 4h clears all octad bits without affecting any edge. All odd bits now agree and the switch from 8e₁ clears these too. Thus every such list is a linear form on V.

Substitute the formula for p into its transformation under g. The difference s_g(r)+t(r)+t(gr)+λQ_g(r) is triangle-flat, so is ℓ_g. Conversely the displayed test furnishes p transported consistently by every generator, which implies the return test. This proves both directions.

### Why λ is intrinsic

A global list u with δu=P would have zero coordinate triangle bits. Its edge bits can be removed by a switch as just proved. Then u is constant on the rows of any single octad, so δu on a triple of different octads is independent of parity. This contradicts the parity change one for P. If two successful descriptions of the same lift data differed in λ, their transported triangle functions would agree on E and hence on all triangles, giving just such a u. With λ fixed the sole freedom in t is a global switch.

## How large is the unrestricted problem?

Assume here that each signed row change is itself involutive. An individual triangle comparison gives one affine linear equation. The following bound concerns counting those equations. One assertion quantified over many rays or one nonlinear test is a different unit of cost.

Each generator g has 2,280 fixed rays. In the distinguished block write a constant row as c and a zero-sum row as s. On the −1 eigenspace the block is s and all others are c. On the +1 eigenspace the block is c and all others are s. Counting the rays in those spaces gives the table.

| Row shape | −1 | +1 |
|---|---:|---:|
| Edge | 6 | 30 |
| Two full blocks | 50 | 210 |
| Four pairs | 0 | 960 |
| One triple and five singletons | 0 | 0 |
| Odd | 64 | 960 |
| Total | 120 | 2,160 |

For two full blocks use one constant pattern and three balanced patterns per block up to reversal, and allow the relative sign. For four pairs choose the second blank in five ways, an axis pattern in three ways, eight choices of occupied edge orientations, and eight signings up to reversal. For an odd row the exceptional entry belongs to a zero-sum block and its code signs there must be constant before inserting the −3. In the negative space there are 16 whole-block words modulo complement and four exceptional positions. In the positive space choose one of 20 positions, one of three patterns with those two blank blocks, and one of 16 words per pattern.

The rank of 1−g on V is eight. The real rank gives an upper bound. For the lower bound let M be the lattice in the real negative eigenspace. It is primitive of rank eight and its normalized pairings are even. To see the latter write lattice rows as m·1+2d+4k with d legal. On the five constant blocks d is constant. On the distinguished block it must also be constant, since the code contains the unions of any two blocks and has minimum weight eight. More explicitly, if d met that block in two, first complement an even number of full blocks, including the distinguished one if necessary, to obtain a weight-two word. Thus d is an even union of blocks. For any two rows in M their dot product on the distinguished block is −4 times the product of two representative entries modulo 16, by zero sum and constant residues modulo four. Each other block contributes +4 times the analogous product. The signed sum of those six products is zero modulo four by the common parities and even unions. This proves the pairing assertion. If (1−g)x is twice a lattice vector y then y belongs to M and b(x,M)=b(y,M)=0. Since M has dimension eight modulo two and b is nonsingular, the rank is at least eight.

The total number of independent input bits is therefore 10,626 × (98,280+2,280)/2 = 534,275,280. Choosing invariant Q_g leaves 16 free invariant linear bits per move. A passing family has exactly

    (98,280−112) + 1 + 16 × 10,626 − 24 = 268,161

bits for fixed f. The count uses the initial triangle rank 112 and the exact switch redundancy proved above. Both values of λ occur, by using the two specified rules. Thus **534,007,119 independent scalar comparisons are necessary** for a system of affine triangle equalities to suffice. In particular three moves can select the rule and recover a common ordering, but cannot check signs that other moves are free to change.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
