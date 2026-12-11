# Three cuts of one diagram give the full fourth-order comparison

[Overview](README.md) · [Rank certificate](fourth.py) · [Eighth moment](eighth.py) · [The last layer](AxisConstruction.md)

**Proposed classical proof with exact computations.** The reference is the compact real Moonshine algebra. The argument uses the Monster to do calculations in that example. It assumes no symmetry of the candidate.

## 1. The claim

Write $P$ for the real primary space of dimension $196883$, $f$ for its symmetric multiplication cubic, $S_i=\operatorname{Sym}^i P$ for the symmetric tensor powers and $D=P^{\otimes3}$ for three ordered tensor factors. All spaces carry their ordinary tensor product metrics. Put

```math
\mathcal B=S_0\oplus S_1\oplus S_2\oplus S_3\oplus S_4\oplus D.
```

A diagram uses one $f$ at each three-valent vertex. A wire pairs two indices by the metric. Its cost is the number of vertices. Sums have the largest cost of any summand. Symmetrizers and permutations cost zero.

**Proposition.** Suppose a real symmetric cubic on a positive definite space of the same dimension agrees with Moonshine on every closed diagram through **32 vertices**. Every Monster-equivariant block of operators on $\mathcal B$ then has a well-defined copy on the corresponding candidate spaces, obtained by evaluating the same short diagrams. This map preserves the block identities, multiplication, transpose and trace.

Applied to the Gram operator of polynomial evaluation on the centered reference axes, this gives a normalized functional on candidate polynomials through degree eight. It is nonnegative on squares of polynomials of degree at most four. Its Gram matrix through degree four has rank

```math
47\,629\,748\,230\,816\,372\,335.
```

The hypothesis would follow from the [proposed geometric argument through genus 17](../Notes/Genus18.md), together with the [extraction of the trivalent contractions](../Notes/Genus19Proof.md#what-this-says-about-multiplication). A connected closed trivalent graph with $v$ vertices has $1+v/2$ independent cycles. Disconnected values multiply. The proposition itself takes the diagram comparison as input.

## 2. Why the spanning calculation suffices

These are the two numerical statements about the reference that we use.

1. Between any two summands other than the pair $(S_4,S_4)$, the equivariant maps are spanned by diagrams with at most seven vertices. Between two copies of $D$ six suffice.
2. On $S_4$ the space has dimension 146. Diagrams with at most eight vertices supply at least 143 dimensions. Three more maps suffice. Each factors through $D$ as a product of two five-vertex trees.

For each space of maps choose a basis from the indicated lists. Evaluate the basis on the candidate. Any linear identity of cost at most 16 in the reference holds on the candidate. Indeed the squared norm of its difference is a sum of closed contractions through 32. This also handles maps between symmetric powers by inserting the symmetrizers. Thus all linear identities defining the chosen copies, their transposes and the block identities hold. Traces agree by closing the wires.

For products of basis elements there are just three cases.

* Two short expressions have total cost at most 16.
* If one factor is a ten-vertex map, multiply the adjacent five-vertex tree by the short factor first. Their cost is at most 13. One endpoint is $D$, so the product has an expression of cost at most seven. This replacement holds on the candidate by the squared-norm argument. The remaining product costs at most twelve.
* For two ten-vertex maps first join the middle two trees. This gives a map $D\to D$ of cost ten. Replace it by its expression of cost at most six. The remaining cost is $5+6+5=16$.

In each case the final expression agrees on the reference with the chosen basis expansion of the product. One last application of the squared-norm argument proves that equality on the candidate. This proves the proposition about operators. Trace and transpose also preserve squared norms, so the map is injective.

### Consequences for moments

For a uniformly chosen centered axis $x$ in Moonshine take $v=(1,x,\ldots,x^{\otimes4})$. The Gram matrix $G=\mathbb E[vv^*]$ is a block operator on the first five summands. Its square root and all its spectral projectors are equivariant. Their identities and traces therefore hold for the copied operators, giving positivity and the same ranks.

Two entries of $G$ using the same number of indices agree up to permutation on the reference. These equalities have cost at most ten and transfer too. Thus there is a single consistent functional on polynomials. The [degree-four layer calculation](SchurCheck.md#checking-the-reference-data) or the [character argument for the last layer](AxisConstruction.md#which-reference-representations-are-needed) gives the rank as the number of axes minus $49609712911192813665$.

Both $(x,x)-47/192$ and $x*x-(23/12)x$ vanish against every polynomial test through total degree eight. To check this, leave all the test indices open and contract the two slots of the relevant moment with the metric or the multiplication tensor. Each identity has cost at most eleven and transfers. This statement allows arbitrary test coefficients in the candidate.

Positivity on these squares does not guarantee a measure. The rank grows from $1146137035400435$ through degree three to the value above through degree four. There is no flatness at this step.

## 3. The three cuts

Start with two vertices and join them by three paths. Along the paths put **two, three and three** internal vertices. Attach one external leaf to each internal vertex. There are ten cubic vertices in all. On each path color an initial run of leaves red and the remaining leaves blue. Symmetrize the four red indices and the four blue indices separately. The three choices are

| Map | First path | Second path | Third path | Lengths on the two sides of the cut |
|---|---|---|---|---|
| 1 | RB | RBB | RRB | $(1,1,2)$ and $(1,2,1)$ |
| 2 | BB | RRB | RRB | $(0,2,2)$ and $(2,1,1)$ |
| 3 | RB | BBB | RRR | $(1,0,3)$ and $(1,3,0)$ |

Cut each path at the change of color, using the first or last edge if a color is absent. Each half is a tree with a central vertex, four leaves of one color, and three cut ends in path order. **The order of the three cut ends matters.** Keeping it is the reason for including $D$.

### The short lists

The lists used below only have to span. The argument requires no classification of all small graphs. Use the disconnected unions of unrooted trivalent trees with a metric edge allowed, and cycles of length at least six with binary trees attached at the vertices. Each leaf carries an input. Use all colorings of the given block sizes up to graph symmetry. For $D$ distinguish its three indices individually. On $D\to D$ use all labeled six-leaf forests, hexagons and pentagons with a single two-leaf fork.

For the reference dimensions, write $p$ for the character of $P$ and $s_i$ for the character of $S_i$. Obtain them by $s_0=1$ and

```math
 i s_i(g)=\sum_{r=1}^i p(g^r)s_{i-r}(g).
```

Average the product of the two real characters over the Monster using reciprocal centralizer orders. The character of $D$ is $p^3$. The lower bounds come from the ranks of the diagram Gram matrices modulo $1000003$. The table records the matching dimensions.

| Target and source | $S_0$ | $S_1$ | $S_2$ | $S_3$ | $S_4$ | $D$ |
|---|---:|---:|---:|---:|---:|---:|
| $S_0$ | 1 | 0 | 1 | 1 | 2 | 1 |
| $S_1$ | 0 | 1 | 1 | 2 | 4 | 6 |
| $S_2$ | 1 | 1 | 4 | 6 | 16 | 16 |
| $S_3$ | 1 | 2 | 6 | 16 | 40 | 47 |
| $S_4$ | 2 | 4 | 16 | 40 | 146 | 140 |
| $D$ | 1 | 6 | 16 | 47 | 140 | 196 |

### The last three dimensions

For integer Gram entries scale $f$ by $\sqrt 3$. For each colored diagram multiply its separately averaged tensor by the square root of the product of the block factorials, and by the size of its orbit of colorings under graph symmetry. For the three additional columns omit the orbit-size factor. At block sizes $(4,4)$ the common square-root factor is $24$.

For two short diagrams, sum over all bijections of their leaves. For each bijection, mark a subset of the leaves on the right and carry it to the left. Accumulate the closed value in the cell for that pair of coloring orbits. Each pair of individual colorings has exactly the product of the block factorials in matching bijections. This gives the stated normalization. Grouping bijections under both automorphism groups leaves the sums unchanged. For a long column against a short one divide out the long coloring orbit size.

For two long columns $(a,b)$ and $(c,d)$, the cost of a direct calculation would be twenty. Instead join the four external leaves of tree $a$ to those of tree $c$ in all $4!$ orders and sum. Do the same with $b,d$. The two resulting tensors each have six open ends. Determine their inner product by pairing each against the complete six-end basis, then inserting the inverse Gram matrix. This uses at most $10+6$ vertices in each evaluation. The two independent sums give the required factor $24^2$. A nonsingular modular minor of size 196 gives a basis in characteristic zero, so the inverse-Gram calculation is valid after reduction modulo the prime.

On subtracting the orthogonal projections onto 143 independent short columns, the new columns have residual Gram matrix

```math
 \begin{pmatrix}
 196345&461472&457746\\
 461472&569075&760732\\
 457746&760732&618112
 \end{pmatrix}
 \pmod {1000003}.
```

The determinant is $37907$ modulo that prime. This produces 146 independent operators, exactly the character bound. The proof only needs the modular lower bounds. No modular upper bound is being inferred.

## 4. Evaluating the closed graphs

The [independent hexagon calculation](HexagonReview.md) derives the short trace reductions from [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16). They eliminate a loop, digon, triangle or square. For a pentagon, add the trace with two ports interchanged. The alternating term cancels. This expresses the original value as a sum of smaller diagrams minus the value after the swap. Breadth-first search ends at a shorter cycle or at a repeated graph with opposite sign. In the latter case solve for twice the original value.

For longer cycles use the following identity. Join two vertices by an edge and by two other paths, each with three internal vertices. The two pentagons share the edge. At the six remaining ports attach an exterior diagram. Sum over the four choices obtained by independently swapping the first two ports on either path. Expand one pentagon by the trace rule, and then evaluate the same sum by expanding the other pentagon instead. Subtraction gives a linear equation. No value of the larger unexpanded graph is required.

For sizes fourteen and sixteen use as unknown the bipartite graph on two copies of the residues modulo seven or eight, with neighbors $i,i+1,i+3$ on the opposite side. Take as exterior its complement after removing the edges of a hexagon, keeping those six vertices as ports. At both sizes the solver obtains a coefficient of 54 on the unknown. The scaled answers are $157036919740266730200321584$ and $-170913791915360461996175833192$. At size eighteen the same method solves five simultaneous unknowns. The code generates the candidates, demands a nonsingular system and substitutes the answers back into its witnesses. An encountered graph outside the reductions and lookup table would stop the computation.

## 5. The symmetric eighth moment

There is also a direct formula for the moment as a polynomial. In the fully symmetric calculation the short list spans fifteen of sixteen dimensions. Its squared residual against the moment is

```math
 \frac{9486806466769325}{391872409178865788995226656232777449472}.
```

With all leaves set to $y$, the three cuts give one polynomial $\Theta(y)$. It contracts two copies of $f$ along three wires carrying $F_y^2,F_y^3,F_y^3$, where $F_y$ is primary multiplication without scaling. At a centered axis the value is $54727763902273/13759414272$.

Here is how to verify that last number. In the eigenbasis of $F_x$ use labels $0,1,2,3$ for the radial line and the three other eigenspaces in [the axis spectrum](../Notes/GlobalGeometry.md#5-the-orbit-moments-now-follow). Write $\lambda_i$ for their eigenvalues and $d_i$ for their dimensions. Let $w_{ijk}$ be the sum of squared cubic entries with indices in these three spaces in the specified order. It is symmetric in the labels. The radial entries are $w_{0jj}=d_j\lambda_j^2/n$ with $n=47/192$. The remaining allowed unordered triples from Ising fusion are $111,122,133,233$. The second and third traces give four independent equations, with $A=13858/3$,

```math
 \sum_{jk}w_{ijk}=A d_i\quad(i=1,2,3),\qquad
 \sum_{ijk}\lambda_i\lambda_j w_{ijk}=899 A n .
```

The last equation pairs $F_x$ with $\sum_i F_i F_x F_i=899F_x$. Now sum $\lambda_i^2\lambda_j^3\lambda_k^3 w_{ijk}$ over ordered triples. This is the stated value of $\Theta(x)$.

Write $R$ for the residual after orthogonal projection of $M_8$ onto the fifteen short polynomials. The [exact calculation](eighth.py) gives $\langle R,\Theta\rangle=12527078792534645625/16047787798888448$. The complement is one-dimensional. Hence the coefficient of $\Theta$ is

```math
 \frac{\|R\|^2}{\langle R,\Theta\rangle}
   =\frac{5921}{190921282507699321417865625600}.
```

The script prints the other fifteen coefficients too. The dimension count here refers to polynomials. The 146-dimensional calculation is needed for the operator proof, where inputs and outputs are symmetrized separately.

[Reproduction instructions](README.md#reproducing-the-calculations) · [Reuse terms](../../LICENSING.md)
