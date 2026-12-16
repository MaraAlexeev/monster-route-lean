# Can mixing the short symbols defeat the sign test?

*Classical proof proposal · 15 December 2026 · AI-generated for independent review*

[The question about row signs](RowSigns.md) · [Propagation check](short_mixing.py)

A natural way to search for a second solution is to change the 98,280 short coordinates while keeping the rest of the known construction. Any simultaneous conjugation that leaves the point pairs and rotation unchanged preserves every word relation in those matrices. In particular a product relation among calculated stars cannot detect that change. The three commutations with the **given** stars are more restrictive.

**Claim.** Use the explicit $X$ and rotation $U$ of [FromFlag](FromFlag.md). Let $G$ be a ternary isometry, the identity on the symmetric and tensor summands, commuting with $U$ and all the point pairs $p_i$. Allow arbitrary orthogonal mixing on the short summand. If $G^{-1}XG$ commutes with $s_1,s_3,s_9$, then $G$ commutes with every bit operation. Consequently $z^{G^{-1}XG}=w$. This search cannot disprove the sign test.

## Three rotated copies of the same calculation

For $j\in\{1,3,9\}$ put $X_j=U^{-j}XU^j$. Both $X_j$ and $G^{-1}X_jG$ commute with $s_0$ because $s_j^{U^j}=s_0$. Therefore

$$
h=(G s_0 G^{-1})s_0
$$

commutes with all three $X_j$. It fixes the symmetric and tensor summands pointwise. It also commutes with the point pairs. Indeed conjugating $s_0$ by a nontrivial $p_i$ multiplies it by $z$, and $G$ commutes with $z$, so the two factors of $z$ cancel.

In each rotated basis $h$ fixes every singleton symbol, since the $X_j$ cycles connect it to the tensor summand. It also fixes each pair symbol. The off-diagonal symmetric vector and its two images under the cycle span the symmetric vector and the two pair symbols, since the sum and difference are independent in characteristic three. Across the three bases these observations fix 84,954 different short symbols.

## Recover the remaining symbols by linear algebra

Work in one of the three bases and choose a block of 64 octad positions. For every fixed input symbol its image under $X_j$ is fixed. The matrix on the block is a Walsh matrix with rows and columns scaled by signs, as in [the construction](FromFlag.md). Subtract the terms in positions already fixed.

Because $h$ commutes with every $p_i$, it commutes with the projections onto their joint characters. These projections are products of $(1\pm p_i)/2$. Thus we may keep just the columns with one character. If the row span now contains a coordinate vector, that symbol is fixed. Row and column signs do not affect this test. No assumption that $h$ preserves an octad block is needed.

Carry out each pass in all three frames using just the symbols known before that pass. The [ternary elimination](short_mixing.py) gives the following counts.

| Pass | Symbols still unresolved |
|---:|---:|
| 0 | 13,326 |
| 1 | 1,104 |
| 2 | 6 |
| 3 | 0 |

It follows that $h=1$, so $G$ commutes with $s_0$. Rotation gives the other twelve stars. The stars and point pairs generate the bit group. All short symbols have distinct characters under this group, since the binary commutator form is nondegenerate and the unsigned labels are distinct. In particular $G$ acts on them by signs constant along rotation orbits. It commutes with $w$ as claimed.

Run `python3 -B short_mixing.py` with NumPy in this directory. The argument uses the specific octad formula of the known solution. It leaves open both changes involving other summands and solutions obtained without conjugating $X$.
