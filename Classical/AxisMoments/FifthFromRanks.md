# The two pair ranks already force the fifth trace modulo alternation

**Classical note for human review · 12 December 2026.** AI-generated research. [Exact integer check](fifth_from_ranks.py)

Use the Euclidean primary cubic, unit and first two traces of [RankIdentity](RankIdentity.md), with both rank bounds there. The sum of squares in that note gives the third and fourth mixed traces. **Every such abstract real cubic also satisfies the nonalternating fifth mixed trace.** No vertex algebra, axis, Monster action or model comparison enters this implication.

The trace identities for the Moonshine algebra are classical. [Matsuo, Remark 4.3](https://arxiv.org/pdf/math/0007169#page=17) also explains their scope for holomorphic vertex algebras. The question here is how much follows from just the two ranks and the initial trace data in a real multiplication table.

## What the weight-five count says

The last section of [the weight-two reconstruction](../Notes/Orbifold-next.md#weight-five) pairs the states formed from alternating tensors in the kernel of the weight-three Gram matrix $R$. On that kernel the weight-five Gram matrix is four times the full tensor metric. One sees this directly by skewing the displayed four-point formula there. Its product terms factor through $R$, and the two input vectors at either end of the first product term occur symmetrically.

Consequently the weight-five pair rank bound, read as a constraint on the cubic, is exactly

$$
 \binom{196883}{2}-\operatorname{rank}R\le 19360062527
 \quad\Longleftrightarrow\quad \operatorname{rank}R\ge 21296876.
$$

With just the weight-three upper bound this forces equality. With both earlier bounds equality already follows. Conversely on the abstract kernel one can always realize this Gram by twice an isometric inclusion as soon as the dimension inequality holds. This concerns only that family of pairs. It does not produce the other vertex operations.

## A stronger consequence of positivity

Use $s=\sqrt 3 f$ for the cubic and $D_x=\sqrt 3 F_x$ for its matrices. Let $g_{ij}=(x_i,x_j)$, $s_{ijk}=s(x_i,x_j,x_k)$ and write $[ij|k|lm]$ for the contraction of three copies of $s$ in a chain with those external labels. Similarly $[ij|kl]$ uses two copies. Define

$$
 C=\operatorname{tr}(D_1D_2D_3D_4D_5),\quad
 B=\sum_{\rm cyc}\left(
 89[12|3|45]+12[14|3|25]-66[15|3|24]
 +185g_{12}s_{345}+30g_{13}s_{245}\right).
$$

This is the normalization of the proposed polynomial part in [Local-algebra-next](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space), from [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16). The claim is that $C-B$ is alternating. It makes no use of a coefficient relating this tensor to a vertex-algebra five-point function.

Let $U=C+C^{(12)}$ and $W=B+B^{(12)}$. The superscript swaps the first two arguments. Both $C$ and $B$ are cyclic, so $U=W$ forces $C-B$ to change sign under every adjacent swap.

**Why the short traces suffice.** Every scalar term in $\|U-W\|^2$ is a closed trivalent graph after suppressing metric vertices. A circle of metric alone contributes $196883$. All terms containing $W$ have at most eight cubic vertices. If there were no cycle of length at most four, a vertex, its three neighbors and their six other neighbors would all be distinct. Thus every nonempty term through eight vertices reduces by a loop, digon, triangle or square.

The only ten-vertex terms join two pentagons along their five labels. The two cyclic orders are either equal or differ by a single adjacent swap. Both retain the edge between labels 1 and 2. Those two edges and the two joining wires give a square. Its reduction drops the cost to at most eight. This avoids assuming *any* formula for a pentagon.

The replacements used at cycle lengths one to four are

$$
\begin{aligned}
 &0,\qquad 13858g_{12},\qquad 2697s_{123},\\
 &496([12|34]+[14|23])-348[13|24]
  +965(g_{12}g_{34}+g_{14}g_{23})+120g_{13}g_{24}.
\end{aligned}
$$

A direct integer contraction gives

$$
 \langle U,U\rangle=\langle U,W\rangle=\langle W,W\rangle
 =60\,315\,403\,447\,894\,794\,439\,968 .
$$

This proves the claim by positive definiteness. A second check gives

$$
 \|C-B\|^2=8\,725\,440\,032\,651\,864\,545\,920.
$$

Thus the alternating five-form really is nonzero. Every orthogonal symmetry of the cubic preserves it, but a preserved tensor by itself supplies no new symmetry.

**Reproduction.** Run `python3 -B fifth_from_ranks.py` beside this note. It uses the integer graph operations in [independent_hexagon.py](independent_hexagon.py). It removes the pentagon rule before taking the first inner product, supplies the candidate $B$ explicitly and checks that no pentagon reduction ran. After the calculation it compares all 25 terms with the rule used in [the sixth moment calculation](SixthFromRanks.md).

## What this buys

All closed diagrams through twelve cubic vertices are now determined directly by the two ranks and two initial traces. After the short reductions, a graph without a pentagon would have girth at least six, requiring at least fourteen vertices by growing two levels from both ends of an edge. For a pentagon, its five outside neighbors are distinct. Some two must be adjacent, since otherwise at most two remaining vertices would have to accept ten edges. Swap attachments to make the two neighbors belong to consecutive vertices of the pentagon. The new graph has a square. The proved alternating identity expresses the original as the signed new value plus shorter terms. This is the reduction of [AQuestionAboutAxes](AQuestionAboutAxes.md#2-what-is-already-computable-from-short-multiplication-diagrams), now applicable to the abstract rank problem.

In particular all tensor identities using at most six cubic vertices on each side transfer from any positive reference with those ranks, by taking the squared norm of the difference. This does not force a real special direction.

[Back to the investigation](README.md) · [Licenses and reuse](../../LICENSING.md)
