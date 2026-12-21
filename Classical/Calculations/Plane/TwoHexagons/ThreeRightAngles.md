# Three right angles determine the marks

[Drawing and rules](SixthAxis.md#the-two-moves-and-one-right-angle-test) · [Replay](sixth_axis.py) · [Output](sixth_axis.txt)

**Proposed theorem.** Under the stated rules the minimum dimension is 196,884. At the minimum the configuration of marks is unique up to an isometry and a common scale. The extension to all tetrahedral rotations can still vary. That distinction matters for the Monster.

| What varies | Independent dimensions |
|---|---:|
| The difference between the two colors on each ray | 98,280 |
| Two new directions for each odd difference | 98,304 |
| The midpoints of the pairs | 300 |

The key geometric fact is that by changing rows we can move any ordered pair of rays to any other with the same angle. The [proof below](#why-the-moves-are-available) uses only the rules for sets of eight vertices. First, here is what follows from that symmetry.

## Why every odd difference needs two partners

Each angle between distinct rays occurs between the even ray $4(e_1-e_2)$ and some odd ray. Carry a pair there, perform a half-turn interchanging the display edges, and undo the change of rows. This swaps the marks on just one of those two rays. It works regardless of how the row changes order the marks. Reversing the roles of the two rays gives the other swap.

Write the marks over $r$ as $v_r\pm d_r$. The swaps show that all $d_r$ are mutually perpendicular and perpendicular to every $v_s$, including $v_r$. Each $d_r$ is nonzero. The right-angle test gives $\|d_r\|^2=\|v_r\|^2=h>0$ for all $r$ by transitivity. It also gives $v_r\cdot v_s=0$ for perpendicular rays. Indeed all four cross products for a given pair agree.

The half-turn through the marked edges fixes every mark. The other two half-turns exchange the colors exactly on odd rays. So on the 49,152 odd differences the three signs are $(+,-,-)$. A third-turn cycles the half-turn axes. It carries this whole space into two others with signs $(-,+,-)$ and $(-,-,+)$. Distinct sign spaces are orthogonal. Both new spaces are perpendicular to the original marks, which were fixed by the first half-turn.

## Counting the midpoints with 24 dots

Write $v_{ij}^+$ and $v_{ij}^-$ for the midpoints belonging to the **two rays** $4(e_i+e_j)$ and $4(e_i-e_j)$. These superscripts distinguish rays. Take their half-sum $s_{ij}$ and half-difference $t_{ij}$.

The 276 differences $t_{ij}$ are nonzero, mutually perpendicular and perpendicular to all the sums. Indeed for two different pairs of coordinates, changing either sign leaves the absolute cosine unchanged. On the same pair the two midpoint norms agree and their inner product is zero.

To count the sums draw all edges of the complete graph on 24 dots. Each sum has squared length $h/2$. Sums on disjoint edges are perpendicular. Edges meeting in one dot have common inner product $c$, the midpoint value at absolute cosine $1/2$. If $B$ is the zero-one vertex by edge incidence matrix, their Gram matrix is

$$
(h/2-2c)I+cB^{\mathsf T}B.
$$

The rows of $B$ are independent because $BB^{\mathsf T}=22I+J$, where $J$ is all ones. If $h/2-2c$ is nonzero, the Gram matrix has rank at least $276-24=252$ on the kernel of $B$. Otherwise $c=h/4$ and the rank is exactly 24. Thus the midpoints need at least $276+24=300$ dimensions.

### Equality also fixes the angles

Equality requires $c=h/4$. Then the sums satisfy $s_{ij}+s_{kl}=s_{ik}+s_{jl}$ on four distinct vertices, by the matching identity between incidence columns. Take the inner product with a midpoint on an eight-set containing $i,j$ and missing $k,l$. Write $b$ for the value at absolute cosine $1/4$. On the left one of the two rays over $ij$ has absolute cosine $1/2$ and the other is perpendicular. The $kl$ term vanishes. Each mixed term on the right gives $b$. Hence $c/2=2b$.

We have derived every entry of the midpoint Gram matrix. For unit representatives $u_r$,

$$
v_r\cdot v_s=h(u_r\cdot u_s)^2.
$$

The differences are orthogonal with squared length $h$. This determines the marks up to scale and isometry. It even fixes the two nonzero inner products between unit marks on different rays, $1/32$ and $1/8$.

## Attainment and the extra one

Take $v_r=u_ru_r^{\mathsf T}$ in the real symmetric matrices with the trace inner product. Take one independent orthogonal unit vector $d_r$ for each ray, perpendicular to the matrices. The marks are $v_r\pm d_r$. A row change acts by conjugation on the matrices and permutes the difference vectors, matching the first edge color. For each odd difference supply two more perpendicular unit vectors and act on that triple by the ordinary rotations of a tetrahedron, with the difference along the distinguished half-turn axis. Fix all remaining directions under the display rotations. Extend the row changes by the identity on the extra directions. These choices satisfy every stated test and give

$$
98,280+2\cdot49,152+300=196,884.
$$

The perpendicular triple has two functions. Retain perpendicularity within each pair of marks but replace the comparison **between rays** by the requirement that the midpoints are not all equal. Then the minimum is **196,883**. Indeed, let $a$ be their common inner product on perpendicular rays. We have $a<h$, since all pair rays are connected by perpendicular steps and every ray is perpendicular to a pair ray. The 276 differences still survive. The sum Gram matrix becomes

$$
((h+3a)/2-2c)I+(c-a)B^{\mathsf T}B+aJ.
$$

On the kernel of $B$ only the identity term survives. If its coefficient vanishes then $c-a=(h-a)/4>0$, and the matrix has rank at least 23 on the subspace perpendicular to the constants. This is sharp. Replace each projector by $u_ru_r^{\mathsf T}-I/24$ and scale the difference vectors to the same length. The omitted line is exactly the scalar matrices.

## Why the moves are available

Write $C$ for the binary code of legal subsets in [the drawing](SixthAxis.md).

For a block $T$ put $s_T=\tfrac12\sum_{i\in T} x_i$. These integers have a common parity $p$ since a union of two blocks is legal. After subtracting $s_T$ in each block, the common low bit becomes $m'=m+p$ modulo two. Negating one block makes the final row sum congruent to $-4m+4p=4m'$ modulo eight. In the second bits we toggle the blocks on which $\lfloor s_T/2\rfloor$ is odd and also the negated block if $m'=1$, up to complementing everything. Altogether the number toggled is even because

$$
\sum_T\lfloor s_T/2\rfloor=\tfrac14\sum_i x_i-3p\equiv m'\pmod 2.
$$

Thus the second bits still form a legal subset. The block operations are orthogonal involutions, since subtracting the half-sum is reflection in the hyperplane perpendicular to the all-ones direction of that block. These are the familiar four-coordinate changes of the Leech model, obtained here directly from the parity rules.

Within one arrangement make this move twice, negating a different block the second time. This negates exactly the union of the two blocks. Every legal eight-set is such a union. The eight-sets span $C$. In any nonempty legal subset choose five vertices and add their unique legal eight-set. The resulting weight drops since the intersection contains at least five vertices. Thus the moves already supply every legal sign change.

## The small geometric orbit argument

The moves for the rows are transitive on rays, and fixing one ray they are transitive at each possible angle to it. Here are details using only the earlier subset properties.

Every set of four vertices is one of the blocks of a unique six-tetrahedron arrangement. A legal sign change can have any prescribed pattern on four vertices. Otherwise some nonzero vector supported on those four would be orthogonal to the whole code, impossible by self-duality and minimum weight eight.

First, all rays of pair shape are connected. Two equal 4s in one block go to the complementary pair. Any two disjoint pairs can be used, the signs can be prescribed, and the disjointness graph is connected. On an eight-set split it into two blocks and prescribe the signs so there are an odd number of minuses in the first. The second then also has an odd number. Each block goes to a single $\pm4$. Finally on an odd row prescribe the second bits to have odd weight on a chosen block. The common block parity is one and the result is even.

Fix the reference ray $4(e_1-e_2)$. We may use every arrangement putting 1 and 2 in one block and every code sign change treating them alike. The three absolute dot products after normalization are $0,1/4,1/2$ by inspecting the two entries.

* Every other pair ray can reach an eight-set. For a pair meeting $\{1,2\}$ once or disjoint from it, choose a block through 1 and 2 separating its two entries. Each lone 4 becomes four 2s with signs. The exceptional pair $4(e_1+e_2)$ first becomes a disjoint pair.
* Every eight-set can reach an odd ray. Choose a block through 1 and 2 meeting that eight-set oddly. This is possible whether the eight-set contains zero, one or two of the distinguished positions. The common half-sum parity is then odd.
* An odd ray is specified by the position $k$ of the 3 and a legal sign word $d$ up to complementation, with the exceptional sign reversed. At fixed $k$ the only distinction under the available sign changes is whether $d_1=d_2$. The angle and $k$ determine that distinction. For dot product zero, $k$ lies outside $\{1,2\}$ and the bits agree. For $1/2$, it lies inside and they agree. For $1/4$ the bits differ.
* To move the 3, take a block containing 1 and 2, the exceptional position and its intended destination. Arrange two bits of each kind there, the exceptional position and destination having the same bit. Then the 3 moves to that destination by subtracting the half-sum. For instance $(-3,1,-1,-1)$ becomes $(-1,3,1,1)$ up to the block sign. At zero this connects any two outside positions. At $1/2$ it connects 1 and 2. At $1/4$ each outside position connects to both inside positions. In each case the prescribed bits at 1 and 2 have the required equality or inequality, so the sign adjustment is available.

This proves the claim. The [finite replay](sixth_axis.txt) found orbit sizes $1$, $46,575$, $47,104$ and $4,600$ for the reference itself and absolute cosines $0$, $1/4$ and $1/2$ respectively.

## Where the Monster enters

With $\lambda=2u_r$, twice the two marks in our example are

$$
\tfrac12\lambda\lambda^{\mathsf T}\ \pm\ 2d_r.
$$

These are the familiar axes associated with the short pairs in the Griess algebra, up to sign convention. Compare [Höhn and Seysen, section 2, especially Lemma 2.4 and Theorem 2.7](https://arxiv.org/pdf/2508.01037#page=7). The three-way exchange of spaces of dimension 49,152 is present in [Seysen, section 8](https://arxiv.org/pdf/2002.10921#page=20). Those results provide a comparison after the derivation.

**The remaining freedom is substantial.** Our example fixes the midpoint space under the third-turn. The classical operation mixes off-diagonal matrices with differences. Even changing the example by an order-three rotation in a plane of the common fixed space of the half-turns gives another extension with a different trace. In particular the minimum determines the marked configuration, while leaving open the action that would generate the Monster.

[Two mirrors and a third-turn](TwoMirrors.md) gives an additional geometric test that excludes this example. The proof recovers all 276 pair cycles and all 759 signed Fourier blocks from shared switches, a reversal and a change of midpoint span. [The next question](NextStep.md#the-next-overlap) concerns the action of row changes on the two remaining copies of the odd directions.

*The row symmetry argument incorporates AI-generated work by GPT-6 (variant unverified), 2026-12-21.*

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
