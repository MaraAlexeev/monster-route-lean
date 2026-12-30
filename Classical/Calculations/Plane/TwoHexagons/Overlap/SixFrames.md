# Six frames and 28 ways to continue

[Certificate](SixFrames.py) · [Counts](SixFrames.txt) · [Four folds](../OneDrawing/FrameRadius.md)

A frame is the set of 24 coordinate lines after some folds. Keep the original frame in view. Allow signed relabelings preserving that frame. Then the 8,292,375 frames have **six types**. Mark a neighbor of the original frame as well. There are **28 types of marked pairs**, including the single type with the original frame itself. This gives a small presentation of the coordinate group. Applying it to arbitrary lifts requires a separate argument.

## The count

Write $G$ for the coordinate group modulo overall sign, $H$ for the signed code permutations modulo that sign, $m=[8e_1]$ for the initial frame, and $t$ for the fold on $1234$. Then $H=G_m$ by the [frame argument](../OneDrawing/ThreeFolds.md#why-one-vector-suffices). The [triangle of pairs](../OneDrawing/Monomial.md) gives all of $H$ in $G$. Renaming the four places in $t$ gives every fold, so $H,t$ generate $G$.

Call $Htm$ the set of neighbors of $m$. A fold on the tetrad $A$ sends $m$ to $m+[4\mathbf1_A]$. All six blocks of its partition give the same label. A code sign change on $c$ adds $m$ to that label precisely when $|c\cap A|$ is odd. Both parities occur by the minimum weight of the dual code. The 1,771 labels and their translates by $m$ give 3,542 distinct neighbors, verified directly.

| Representative number | Permutation orbits combined | Frames | Stabilizer generators used | Orbits on neighbors |
|---:|---|---:|---:|---:|
| 1 | 1 | 1 | — | 1 |
| 2 | 2, 12 | 3,542 | 4 | 5 |
| 3 | 3, 5, 18 | 48,576 | 4 | 4 |
| 4 | 4, 6, 13, 15 | 1,457,280 | 3 | 8 |
| 7 | 7, 8, 9, 10, 11, 17, 19 | 4,145,152 | 2 | 6 |
| 14 | 14, 16 | 2,637,824 | 2 | 4 |

The [replay](SixFrames.py) checks the 19 representatives by actual folds and expands their orbits under $\pi,\sigma$. The first column uses the numbering of [the four-fold check](../OneDrawing/FrameRadius.txt). Since code sign changes form a normal subgroup of $H$, applying just the 2,048 masks to a representative and taking the resulting permutation orbits gives exactly its $H$-orbit.

For each nonbase representative the script specifies signed permutations fixing it. Their permutation group order has a lower bound from successive orbits of eight positions, as in the [code calculation](../Slots24/RayStabilizer.md#checking-the-permutation-bound). The sign subgroup contains the span of the translates of each supplied pure sign mask. Multiplying the two lower bounds gives precisely
$$
\frac{244{,}823{,}040\cdot 2^{11}}{\text{number of frames in the row}}.
$$
Thus these generators give the whole stabilizer. The last column comes from following these generators on the 3,542 neighbors. At the base the neighbors form one orbit by definition.

## What the 28 types buy

Products act on columns, rightmost first. Start with generators and defining relations of $H$. Use one additional generator $t$. Choose words $d_i$ such that $d_i^{-1}m$ is the displayed representative of row $i$. Use $d_1=1$ and $d_2=t$. The paths in the certificate give these words by replacing each fold with a permutation conjugate of $t$. Put
$$
K_i=H\cap d_i^{-1}H d_i.
$$
This is the stabilizer just computed. The double cosets $H d_i H$ exhaust $G$, since $H d_i^{-1}H$ do and inversion permutes double cosets. Use two kinds of relations, evaluated first in the known coordinate matrices.

1. For each of the 15 stabilizer generators $k$ in the table, write $d_i k d_i^{-1}$ as a word in $H$ and impose that equality.
2. For each orbit of $K_i$ on the neighbors pick one member $r t m$, with $r\in H$. Write $d_i r t=a d_j b$ with $a,b\in H$ and impose that equality. For the base row take $r=1$. This is simply $t=d_2$, leaving 27 relations.

These instructions require only finite choices. For the second, match $d_i r t m$ with $a d_j m$ by following the signed permutations. The remaining factor $b=d_j^{-1}a^{-1}d_i r t$ fixes $m$. Each such element of $H$ has a word in its generators. No free relabeling of a candidate lift enters.

**Why the list suffices.** Suppose a word has form $u d_i v$ with $u,v\in H$. Appending an element of $H$ keeps this form. To append $t$, write $v=k r l$, where $k\in K_i$ and $l\in K_2$. This is possible because $v t m=k r t m$ for the chosen neighbor and $K_2$ fixes $tm$. Move $k$ left past $d_i$ by the first relations. To move $l$ right past $t$, one needs $t^{-1} l t\in H$. In the **coordinate** group $t$ is an involution. In the presentation impose $t^2=1$ by using $r=1$ for the singleton neighbor $tm$ in row 2, whose second relation is exactly $tt=1$. The first relations for row 2 now move $l$ right. Apply the second relation to $d_i r t$. This proves the asserted form by induction, including inverse letters.

A word that is the identity in coordinates must end in row 1, since no other $d_i$ fixes $m$. The remaining equality is in $H$. This proves the presentation. It gives **normal** generation of relations. It does not prove that an unknown lift acts by a scalar on a chosen subspace.

## An elementary presentation for the relabelings

For a numerical bound one may use $\pi,\sigma$ for code permutations and one sign change $R$ on positions 5 through 12. At successive positions $1,2,3,4,5,6,7,9$ choose an orbit tree with the current permutation generators. Use the first paths in breadth-first order and the generator order in the [script](SixFrames.py). For each directed edge follow the path to its start, take the edge, and undo the path to its end. The resulting loop fixes this position. Retain the loops indexed in the [transcript](SixFrames.txt), as words in the preceding generators. The indices count distinct nonidentity loops from zero. The successive orbit lower bounds certify that the retained loops generate the whole next stabilizer.

For each nontree edge impose that its loop equals an expression in the retained loops, obtained by the same orbit trees at deeper levels. Tree loops cancel. A positive or negative path now reduces to its tree representative and a word in the next stabilizer, by cancellation of intermediate paths. The deepest stabilizer is trivial. This supplies at most 196 permutation relations, with no extra generator needed for the retained words.

The conjugates $R_i=\pi^i R\pi^{-i}$ for $0\le i\le10$ form a basis of the code modulo complement by binary elimination. Use $R^2=1$, commutation of $R$ with $R_i$ for $1\le i\le10$, the basis expression for $R_{11}$, and the 11 expressions for $\sigma R_i\sigma^{-1}$. Conjugating the first relations by powers of $\pi$ gives an elementary abelian subgroup of size at most $2^{11}$. Conjugation by $\pi,\sigma$ preserves that subgroup, using finiteness for the reverse inclusions. This adds 23 relations. The coordinate image reaches the full product order, proving sufficiency.

Thus **at most 261 relators** present the coordinate group on these four generators. This counts word identities. It does not bound their lengths by the earlier short-return bound or count the points needed to test one identity.

Run the script with standard Python 3.10 or later and assertions enabled, with the neighboring OneDrawing and Slots24 folders available.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
