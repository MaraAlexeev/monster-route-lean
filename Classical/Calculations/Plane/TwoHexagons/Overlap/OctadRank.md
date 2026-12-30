# A fixed list of drawings tests an old sign change

[Octad rank check](OctadRank.py) · [Output](OctadRank.txt) · [The frame presentation](SixFrames.md)

Suppose two words agree on the 24 coordinates modulo overall sign. On the old space their relative action is a list $f$ of sign bits on the shortest rays. We want to know whether $f$ is one ordinary switch. The following **1,631 drawings** suffice for every such test.

On each selected drawing $C$ take a point carried there from the original positive extra point by any ordinary lift. Compare the two arrivals using the [256-switch interval test](../Slots24/Descent.md#the-coordinate-test) on the target drawing. Equivalently, apply the relative word and compare with the switch orbit on the source. The old switch columns are carried into switch columns regardless of the unknown signs. The comparison says exactly that $f$ restricts to a switch on $C$. The chosen starting signs there cancel.

## Clear the edge bits on 759 drawings

Take all 759 coordinate octads. Since each restriction is a switch, every root triangle there has bit sum zero. By the [edge argument](../Slots24/Descent.md#one-switch-aligns-all-coordinate-octads), add a single ordinary switch to clear all edge bits. Each coordinate octad $O$ now has one common bit $b_O$ on its 64 octad rays. Adding a switch preserves every local switch test.

## Read 15 octads at a time

A [mixed drawing](../OneDrawing/Sixteen.md#one-mark-produces-a-rectangle) has 64 odd rays with indices
$$
i\in P_a,\qquad d\in d_0+L(P).
$$
Here $P$ is a partition into six legal tetrads, $P_a$ is one block, and $L(P)$ consists of the even unions of blocks modulo complement. Its 15 nonzero elements correspond to the 15 two-block octads. The ray has representative $r_i(d)=(-1)^d(\mathbf1-4e_i)$. We may freely choose the partition, block, and coset by signed relabeling.

For fixed $d$ all four bits agree, since $r_i(d)-r_j(d)$ is an edge. Write their common value as $A(d)$ on this rectangle. For every two-block octad $O$,
$$
A(d)+A(d+O)=b_O.
$$
Indeed, when $O$ avoids $P_a$, subtract the two rows at the same position $i$. When $O$ contains $P_a$, subtract $r_j(d+O)$ from $r_i(d)$ with $j\ne i$ in that block. At $i,j$ the differences have magnitude two, as at the other six positions of $O$. In either case the difference is an octad ray in the drawing. The rays of a drawing include every shortest ray in its span, as is seen first on the coordinate octad and then by transport. The local switch has zero sum on the three rays. Representatives of the labels can always be chosen so that the second has exactly the sign change $O$.

Translation by a sum is the composition of the two translations, so the 15 values $b_O$ are the values of one linear form on $L(P)$. This supplies 11 linear equations on the 759 bits.

Choose one mixed drawing for each of the 88 partitions in the [list](OctadRank.txt). Use the block containing 1 and take $d_0=0$. The calculation obtains rank 748 by binary elimination. The 759 octad labels span the 11-dimensional code modulo complement, and every linear form on that space solves the equations. Thus these are exactly all solutions. Express the form as $O\mapsto u\cdot O$ for an even indicator $u$, by extending a linear functional that vanishes on the all-one vector. The switch of $4u$ now clears every $b_O$ and leaves the edge bits zero.

## Connect the remaining bits on 784 drawings

Take the 768 tiles and the 16 bridging rectangles of the [grid](../OneDrawing/Sixteen.md#the-grid). Each rectangle now has one common bit on its 64 odd rays, by the preceding differences. These supports cover all odd rays and intersect in a connected pattern. Hence all odd rays have the same bit. The switch of $m$ clears it if necessary. This proves the claim. The 1,631 count is an upper bound allowing repetitions.

## From relators to all coordinate comparisons

Here normal generation really does suffice. For arbitrary old lifts, conjugating a diagonal sign change permutes its entries by the coordinate action. In particular the ordinary switches form a normal subgroup on the old space. Thus if each defining relator of [the coordinate presentation](SixFrames.md) passes the fixed list, every word with identity coordinate action is an ordinary switch on the old space. Choose actual lifted words for its three monomial generators and keep the original lift of $t$. For any other independently specified fold, test it against the corresponding permutation conjugate of $t$ in the same way. This last step is necessary when every fold has independently chosen signs.

There remains a separate positive-orbit condition, since an arbitrary reordering of pairs can preserve all ordinary relations. Choose one route from the initial octad $O=\{1,\ldots,8\}$ to each of the other 758 coordinate octads, and test the positive orbit at the destination. At $O$ test the four signed relabeling generators of its stabilizer given in [the calculation](SixFrames.py) and the fold $t$ itself. These are at most 763 further comparisons of switch orbits.

To see sufficiency, the code permutations preserving $O$ are transitive on its tetrads. Send four positions and a fifth inside $O$ to the desired positions by five-transitivity, and use uniqueness of the octad on five positions. Thus folds on every tetrad inside $O$ preserve the tested orbit up to the already controlled switches. Any coordinate operation preserving the drawing sends $8e_1$ to a norm-64 vector supported on $O$. Its only possible magnitudes are $8$, $4^4$, or $6,2^7$. The first two steps of the [shape reduction](../OneDrawing/ThreeFolds.md#the-whole-list) take it to a coordinate axis by sign changes and at most two folds distinguished inside $O$. Every move used preserves the drawing. The remaining operation preserves the frame, hence is a signed relabeling preserving $O$. This generates the whole drawing stabilizer and proves the coordinate comparisons for all words.

The [single reversed pair](../Slots24/Control.md) passes the closed-word tests but fails the positive transport to its changed octad. No test here constrains the unmarked space. Partner comparisons there remain essential.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
