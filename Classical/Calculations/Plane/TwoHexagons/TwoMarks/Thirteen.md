# A certificate with three drawings

Assume only conditions 1–3 of [the main note](Tests.md). There is no condition about partial sign changes in a block. All tests use the same two routes $TU$ and $DSD$. A common opening is applied first to both sides. The openings are the identity, 1239, and 1279. Thus the comparison paths have lengths 2 and 5, or 3 and 6. The arithmetic below uses the [recorded calculation](thirteen.txt).

## The fifteen entries

For each move the sign difference from the reference, up to an ordinary switch, is a table of fifteen bits $c_0,\ldots,c_{14}$. Use the following table on the **input** ray and the partition of the move being applied. The same coefficients work for every move. The proof that the table suffices comes below.

| Index | Ray relative to the six blocks |
|---|---|
| 0, 1 | Two entries of magnitude 4 in the same block, with equal or opposite signs, respectively. |
| 2 | Two entries of magnitude 4 in different blocks, or two whole blocks of entries of magnitude 2 with odd minus count on each. |
| 3, 4, 5 | Two whole blocks with even minus counts. Respectively zero, one, or two of them have two minus signs. |
| 6, 7, 8 | Four pairs of entries of magnitude 2. Respectively zero, two, or four pairs have opposite signs. |
| 9, 10 | A triple and five singles of magnitude 2. The signs on the triple are uniform or mixed, respectively. Include an odd ray here if the move takes it to such a row, using the resulting triple. |
| 11, 12, 13, 14 | Odd entries with an even count of residues 3 modulo 4 in each block. Call a block balanced if exactly two entries have that residue. There are zero balanced blocks, four including the entry of magnitude 3, four excluding that entry, or six, respectively. |

The classification is unchanged by reversing the representative of a ray or changing the distinguished block. The reflection preserves the index. For example, in type 2 the two shapes exchange, and in types 9 and 10 the triple and five singles exchange with an odd row. In a block with an even count of residues 3, reflection either preserves or complements the entire residue pattern. The coordinate of magnitude 3 stays in the same block.

## The thirteen readings

Use $i\pm j$ for the ray of $4(e_i\pm e_j)$. A string of eight signs gives the entries of magnitude 2 in the first eight coordinates with zeros elsewhere. Each line of this table is one starting triangle. On each route, multiply the signs carried to the resulting three rays. Compare the products. The right column lists the coefficients whose sum modulo two must vanish.

| Opening | Three rays | Indices |
|---|---|---|
| None | `1-2 1-3 2-3` | 1 |
| None | `1-3 1-5 3-5` | 4 |
| None | `1+3 1-5 3+5` | 0, 1, 5 |
| 1239 | `1-4 1-5 4-5` | 5 |
| 1239 | `1-5 1-7 5-7` | 12 |
| 1239 | `1-5 +----+++ ++++----` | 7, 11, 12 |
| 1279 | `1-3 1-4 3-4` | 8 |
| 1279 | `1-7 1-8 7-8` | 3 |
| 1279 | `1-3 1-5 3-5` | 7, 8, 13 |
| 1279 | `3-5 3-7 5-7` | 6, 7, 13 |
| 1279 | `3-5 3-8 5-8` | 9, 10, 13 |
| 1279 | `1+2 1+3 2-3` | 7 |
| 1279 | `1-3 +--+-+-+ ++--+-+-` | 14 |

To compute the right column, apply the opening, then record the type of each ray entering each elementary move on both routes. Each occurrence counts once. Erase indices occurring an even number of times. The opening cancels. The two occurrences of $D$ each use two moves. The [direct check](thirteen.py) and [independent calculation](independent.py) derive the same 13 equations.

The one-index rows first give zero for 1, 3, 4, 5, 7, 8, 12, and 14. The other rows then give zero for 0, 11, 13, and 6, and equality of 9 and 10. Only two choices remain free, giving four assignments in all.

* Index 2 records a change between edge and nonedge. It contributes only an endpoint term, an ordinary switch on the starting drawing, as shown in [the main note](Tests.md).
* Equal bits on indices 9 and 10 record a change between even and odd. This too contributes only an endpoint term. Every ray of the starting drawing is even.

Thus these comparisons suffice on paths of arbitrary length. They are necessary because the two routes give the same coordinate map. Following one and undoing the other is a return fixing each ray. A discrepancy on one triangle cannot be a switch.

The 13-test count is sharp for fixed scalar triangle comparisons in this model. To see this, start with positive transport and take any 15-bit table as the actual flip rule. These rules satisfy conditions 1–3 by construction. Each comparison is one linear equation, and exactly a two-dimensional subspace passes all returns. Thus fewer than 13 such equations cannot suffice. One comparison of entire drawings can, of course, contain many scalar readings.

## Why fifteen entries suffice

Here is the finite part of the proof, to allow an audit without guessing how a search was done. The [calculation](thirteen.py) uses [binary elimination and lattice data](four_tests.py). It enumerates all 98,280 rays. It also checks that code permutations act transitively on the 10,626 possible distinguished four-sets. Hence one sextet suffices if we keep track of the signs under relabeling.

Choose the consecutive sextet beginning with 1234, with $g$ distinguished there. Use the two permutations given in `gens` in the binary calculation, with their sign masks set to zero. Both preserve that sextet and the code. Use $g$ as a third operation. For each of these three operations $p$, the unknown relative function $f$ satisfies

$$
f(pr)+f(r)=\ell_p(r),\qquad \ell_p\in V.
$$

For a permutation this follows by conditions 1 and 2, and for $g$ by condition 3. The functions $\ell_p$ have 24 coefficients each in a switch basis. The script builds 24 independent switches from lattice rows. There are at most 24 because the functions factor through the lattice modulo twice the lattice.

The graph on rays given by the three operations has 15 connected components. Each of the 15 intrinsic types occurs, and every edge preserves type. Choose one free value of $f$ in each component. Along a spanning tree, the equations express every other value in terms of that value and the 72 switch coefficients. The remaining edges give binary equations of rank 49 on those coefficients. Hence the space of admissible functions for these three operations has dimension

$$
15+72-49=38.
$$

The 15 type indicators already give the functions constant on components. Every ordinary switch is a solution, because the operations preserve the switch space. The map sending a switch to its three differences along the graph has rank 23. Thus the switches add 23 dimensions beyond the component constants. This accounts for all 38. Finally, the signed relabeling condition transports one choice of representative to every other sextet, and the table entries are intrinsic. This is where a symmetry of the underlying coordinates alone would leave a gap.

The proof uses a small binary rank calculation with a large set of input rows. Finding a direct geometric proof of this dimension count would improve the crayon version.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
