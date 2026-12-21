# Three ways to carry a color

[Six faces and a hexagon](SixFaces.md) · [The original game](SixBeads.md) · [Axis numbering](FiveSolids.md#from-cubes-to-letters) · [Replay](board_routes.py) · [Output](board_routes.txt)

Each of five cubes has three face axes in cyclic order. For three cubes $i,j,k$, the preferred axis at $i$ is the one pairing $j$ with $k$. Lay out a 3 by 3 by 3 board. Color a cell gold if the three distances forward from the preferred axes add to zero modulo three. There are nine gold cells, one on each coordinate line. Give a gold cell weight 2 and any other cell weight $-1$.

## A drawing with no coordinates

To pass a color from cube 0 to cube 1, set aside one of the other three cubes, say $k$. Call the two left over $l,m$. Overlay the boards $0lm,1lm$ on the shared cubes $l,m$. At the starting color on 0, find the color on 1 giving the same three gold cells on the shared 3-by-3 square.

The rule simply matches the preferred axes on 0 and 1 and continues in cyclic order. Indeed, looking down the shared diagonal of $l,m$, their arrows advance in opposite senses. When the third cube changes, their two preferred axes advance by opposite amounts. Their sum stays fixed.

Now change the set-aside cube. The preferred axis on 0 pairing $l,m$ also pairs $1,k$. Likewise the one on 1 pairs $0,k$. Seen along the diagonal shared by 0 and 1, those two cycles again go opposite ways. So **the three routes give all three answers**. Going out by one route and coming back by either of the others gives one click, in opposite directions.

These clicks are exactly the bead totals. Write $p_i(jk)$ for the position of the preferred axis in the cycle on $i$. The route shift is

$$
\delta_k=p_1(0k)-p_0(1k).
$$

With reference third cube 2, the old end offsets in drawing $01k$ are $p_0(12)-p_0(1k)$ and $p_1(02)-p_1(0k)$. Their difference is $\delta_k-\delta_2$. This gives $0,1,2$ for $k=2,3,4$ in the five-cube numbering. Keeping one answer while forgetting the route loses exactly this label.

The same proof works for any ordered pair of cubes. Renaming the five cubes preserves every gold pattern, reversing all cycles for odd renamings. A symmetry of the patterns that fixes the five slots individually must preserve the one-click return permutation in each slot. It is therefore a cyclic shift on each slot. Matching across slots forces the same shift on all five. Conversely a common shift works, since three copies add to zero. Thus the full stabilizer among independent axis permutations and slot permutations is $C_3\rtimes S_5$ of order 360, with odd permutations inverting $C_3$.

## A tensor test suggested by OpenAI's preprints

The sites in [OpenAI’s Euclidean geometry, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md) are the **three places of a word**. The 27 cells are its entries. If the sites form a triangle, its half-perimeter $W$ gives the price $W\log_2 q$ of the diagonal tensor on $q$ symbols. Invertible linear maps on individual legs preserve this price. The separate [arithmetic preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) addresses asymptotic approximations with norm and divisibility errors. The finite board calculation uses no approximation theorem.

Take complex entries. If $L=[x+y+z=c]$ and $\omega$ is a primitive cube root of unity, then

$$
3L-1=\omega^{x+y+z-c}+\omega^{-x-y-z+c}.
$$

The two characters on each leg are independent. A local change of basis therefore gives a diagonal bit, of price $W$. Including the constant character gives $L$ itself the price $W\log_2 3$. The columns of the [27-point board operator](Forty.md#why-no-other-graph-fits) $P$ also have price $W$ since each is a sum of a constant term and a product of three nonconstant one-slot contrasts, scaled by $1/3$.

Individual prices miss a difference we can see by overlaying the boards. Put $C(t)=3[t=0]-1$. On two boards with common legs, multiply corresponding cells and sum over $x,y$. For signs $s,t=\pm1$,

$$
\sum_{x,y} C(x+sy+z)C(x+ty+w)=
\begin{cases}9C(z-w)&s=t,\\0&s\ne t.\end{cases}
$$

If signs disagree the arguments are independent. Otherwise each value of $x+sy$ occurs three times. Thus an aligned pair gives a rank-two matrix, with the largest entry indicating the matching color. For three boards the same shared-index sum of the three factors gives $9C(z+w+v)$ when all signs agree and zero otherwise. This is a direct three-factor sum with the same two indices in all three factors.

For the actual five cubes, each pair of slots has three possible routes. The three rank-two matrices sum to **zero** since their shifts exhaust all colors. If all shifts agreed the sum would still have rank two. The identities are integer sums. Reducing the contrast itself modulo three would make it constant, losing this test.

## One remaining choice of three values

The [twelve Latin planes](Forty.md#why-no-other-graph-fits) have equations $x_i\pm x_j\pm x_k=c$ modulo three. Try any of the 12 Latin planes on each triple. Require all two-board overlaps to be nonzero and all three-board sums around a common pair to equal nine times the chosen contrast on the complementary triple. The actual preferred-axis planes pass both tests. Here is the complete classification.

The first rule assigns a single relative sign to each shared pair. Their product is positive on every triangle, so they come from one sign per slot, unique up to global reversal. Fix these directions. Each plane now has equation $x_i+x_j+x_k=c_{ijk}$. Label the opposite edge by $h_{lm}=c_{ijk}$. The second rule reads

$$
h_{ij}=\sum_{ab\text{ disjoint from }ij} h_{ab}.
$$

For the preferred planes, the sum on the right is the sum of all preferred positions in the three triples through $i,j$. At each of $i,j$ the three positions cancel and at each remaining slot the preferred axis is exactly the one for the complementary triple.

Writing $D_i$ for the sum incident to $i$ and $S$ for the total gives $D_i+D_j=S$. Hence all $D_i$ are equal to $D$, and $5D=2S=4D$, so $D=0$. Conversely zero incident sums suffice. These five equations are independent because coefficients that sum to zero at both ends of every edge must vanish on a triangle and then everywhere. The space has dimension five.

Changing color origins independently contributes $c_{ijk}=b_i+b_j+b_k$, dimension four since the kernel consists of common shifts. Exactly one trit remains after these translations. It is measured by the difference of two route shifts, for example

$$
h_{01}+h_{23}-h_{02}-h_{13}.
$$

Indeed this vanishes on origin changes, and the physical drawing has $h_{03}=h_{14}=-1$ and $h_{04}=h_{13}=1$, all others zero. The two nonzero values are exchanged by reversing every color. For any two slots the three route shifts sum to zero, so they are either identical or all distinct. The physical example and the dimension count show that every nonzero class has the second behavior on every pair.

As a control, reverse the arrow on one cube only. The three-board sums still close, but the twist disappears. At a shared pair involving that cube the two preferred positions no longer change by opposite amounts. Of all 32 arrow choices only the two tetrahedral choices match preferred axes on every overlap.

## What changes modulo three

The [arithmetic preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) prompts a smaller question. If we work with the twelve planes as whole-number arrays, how much information can disappear on passing to remainders? Here the answer is exactly one direction.

Consider the integer arrays on the board with the same sum along all axis-parallel lines. The twelve plane indicators generate a subgroup of index **three**. The extra array is just the product $xyz$, writing the three colors as $-1,0,1$.

To see it, write $m(u)$ for the representative of $u$ modulo three in those three numbers. Each term $m(x+sy+tz)$ is the difference of two parallel plane indicators. Yet

$$
\sum_{s,t=\pm1}st\,m(x+sy+tz)=-3xyz.
$$

Both sides change sign when any coordinate is negated, so it is enough to evaluate at $(1,1,1)$. Division by three matters. Over the field of three elements every plane indicator is $1-(x+sy+tz-c)^2$. No linear combination has the cubic term $xyz$. Polynomials of degree at most two in each variable are unique as functions on this grid by one-variable interpolation.

For the exact index use the usual dot product on arrays. A basis for the plane span over the integers is the all-ones array $J$ and two planes in each direction. Indeed a third parallel plane is their complement. For the Gram determinant, subtract $J/3$ from each of the eight chosen planes. Distinct directions become orthogonal since their planes meet in three cells. Each pair within a direction gives the block with diagonal 6 and off-diagonal $-3$, of determinant 27. With $\|J\|^2=27$ the determinant is $3^{15}$.

The arrays with line sum zero are generated freely by the eight products of the two differences of unit vectors $e_1-e_0,e_2-e_0$ in the three directions. Their entries on the small cube $\{1,2\}^3$ determine all other entries by the zero sums. The Gram matrix is the tensor cube of the two-by-two matrix with diagonal 2 and off-diagonal 1, hence has determinant $3^{12}$. Adjoin any plane of line sum one. Its perpendicular component is $J/3$, of squared length 3. The index is therefore $\sqrt{3^{15}/3^{13}}=3$. This concerns integral linear combinations of arrays. The discrete matching rules above do not require division by three.

Run `python3 -B board_routes.py` to check the contractions and all $3^{10}$ offsets in fixed directions. This recovers the bead total and the ambiguity in matching colors. [The face construction](SixFaces.md) gives a geometric interpretation of the balanced labelings. The remaining commutation on the two larger groups is still open.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
