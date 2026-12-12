# How many ways can energy be divided equally?

[Research plan](TwoStates.md) · [The two examples](PairControls.md) · [Checks of the numbers](check_moving.py)

**Classical research draft · 12 December 2026.** AI-generated argument for human review. The existence question remains open.

In Moonshine one can split a 24-dimensional space into two perpendicular halves. Each of the twelve directions on one side can turn toward each of the twelve on the other. This gives $12\cdot12=144$ independent small changes in the division of energy.

**What if the starting data say nothing about 24 coordinate directions?** We show how to recover rows, columns and a bound of 144 from how a division varies. We count the variations on which changing the order of two multiplications has an effect. If there are more than **72**, the proposed argument produces a continuously adjustable stress of central charge one. That is enough for the [earlier route to Moonshine](../Notes/HairMoving.md).

A [second test](#8-a-test-on-one-direction) requires just one variation with sufficiently large normal acceleration.

Only the division of energy varies continuously. A symmetry of the full theory must preserve all the interactions as well. The proof starts without an automorphism, lattice or coordinate frame.

## What to measure

Use a unitary vertex operator algebra of CFT type with $V_1=0$, compact real form, vacuum norm one and central charge 24. For the final identification with Moonshine assume strong rationality and holomorphicity. On real weight two use $xy=x_{(1)}y$, $L_x y=xy$ and the invariant positive inner product. Write $\omega$ for the stress tensor.

Consider the real solutions

$$
e^2=2e,\qquad (e,e)=6,\qquad f=\omega-e .
$$

These are the [equal divisions](TwoStates.md#the-first-experiment) in the variable $e$ instead of $a=2e-\omega$. Both parts have charge 12. They give commuting Virasoro actions. Write $H=L_e$ and use the following three eigenspaces on weight two.

| Space | Eigenvalue of $H$ | Meaning |
|---|---:|---|
| $A$ | 2 | All the energy on the first side |
| $T$ | 1 | One unit on each side |
| $B$ | 0 | All the energy on the second side |

Other eigenvalues are allowed. **Regularity assumption.** Work on a smooth patch on which the actual tangent space equals $T$ and the dimensions of $A,B$ are locally constant. The equation $ex=x$ describes every linearized motion. We require that all of them occur along actual curves. The endpoint dimensions can be made locally constant on an open subpatch by successively maximizing the ranks of $H-2I$ and $H$. This argument does not establish existence of the patch.

For $y$ in either $A$ or $B$ define $\rho(y)=L_y|_T$. These are symmetric operators on $T$. Define

$$
D=\sum_{y,z\in A}\operatorname{im}[\rho(y),\rho(z)]
       +\sum_{y,z\in B}\operatorname{im}[\rho(y),\rho(z)] .
$$

This is a sum of subspaces, so each independent direction counts once. Equivalently take the orthogonal complement of the common kernel of the commutators in $T$. These commutators use two states from the **same side**. The earlier [test of a proposed sign](PairControls.md) uses a different commutator.

**Claim.** We have $\dim D\le144$. If $\dim D>72$, then the weight-two table contains a copy of the symmetric matrices of order seven, with multiplication $XY+YX$ and inner product $\operatorname{tr}(XY)/2$. At $\dim D=144$ it contains the full order-24 table with diagonal sum $\omega$. In the known oscillator example $D=T$ and equality holds. At an indecomposable tangent space in the sense of [the zero cross-product test](PairControls.md#how-multiplication-distinguishes-the-variations), any nonscalar action from either side gives $D=T$.

## 1. Motion forces the matrix rule

The two energy operators are nonnegative. At the lowest grade with a negative energy the corresponding partial translation would have negative squared norm on that eigenvector. Energy zero forces the corresponding translation to vanish. Thus a vector in $A$ commutes as a field with $f$, and one in $B$ with $e$. See the [mode and positivity conventions](MixedMaximum.md#a-degree-seven-test). In particular both spaces are subalgebras and their multiplications preserve each $H$-eigenspace at weight two. Across the two spaces all nonnegative products vanish. Such a product would have both energies two in total grade at most three. Thus the two actions on $T$ commute with one another.

Follow a curve with $e'=x\in T$. Extend $y\in A$ smoothly along it. Differentiating $ey=2y$ gives $y'=xy$ modulo $A$. Apply the same rule to the product of two sections $y,z$ of $A$ and take its tangent component. Since this holds for every $x$, we get

$$
\boxed{\rho(yz)=\rho(y)\rho(z)+\rho(z)\rho(y).}
$$

For $B$ use $f'=-x$ and the same argument. On each side the image contains the identity and is closed under anticommutators. The kernel is an ideal, and invariance makes its orthogonal complement an ideal too. The two ideals annihilate one another. Thus we can lift the image uniquely to the orthogonal complement of the kernel, preserving products. We call this the active part of that side.

## 2. Where the products of moving states can go

Let $C_h(x,u)$ denote the component of $xu$ at energy $h$ for $x,u\in T$. For a tangent section $u$ along the curve, differentiating $eu=u$ gives $C_1=0$ and $(u')_h=-C_h(x,u)/(h-1)$ for $h\ne1$. Apply the equation to $yu$ with $y$ a section of $A$. This gives

$$
y C_h(x,u)=C_h(x,yu)+(h-1)C_h(yx,u).
$$

For $0<h<2$ interchange $x,u$. Using symmetry gives

$$
C_h(yx,u)=C_h(x,yu),\qquad y C_h(x,u)=h C_h(yx,u).
$$

For $y\in B$ replace $h$ in the second identity by $2-h$. These formulas require no smooth choice of the other eigenspaces. Apply two operators from the same side in succession. Moving both to the first slot keeps their order. Moving both to the second and then back to the first reverses it. Hence $C_h(D,T)=0$ throughout the interior. **Every product of a counted variation with any tangent lies in $A+B$.**

## 3. Rows and columns

If $T=0$ the bound is immediate. Otherwise decompose the identity in $\rho(A)$ into orthogonal minimal projections $P_i$. They exist by successive spectral splitting. Positive powers belong to the image, so the projections are polynomials there. For $Y\in\rho(A)$ the corner $P_iYP_i$ also belongs to the image since it is half the difference of the double and single anticommutators with $P_i$. Thus it is scalar on that row by minimality. Use $Q_j$ for corresponding projections on the other side. All $P_i$ commute with all $Q_j$. We get orthogonal cells

$$
T_{ij}=P_iQ_j T .
$$

Lift the projections to stresses $p_i,q_j$ in the active parts. Distinct lifts on one side multiply to zero and are orthogonal. The sums on each side differ from $e,f$ by orthogonal stresses in the kernels, possibly zero. With $c_i=2\|p_i\|^2$, $d_j=2\|q_j\|^2$ we have $\sum c_i\le12$ and $\sum d_j\le12$.

Say that two rows are linked when the image has a nonzero block between them. We can isolate this symmetric pair of blocks by taking successive anticommutators with the two projections. Its matrix square has scalar corners, with equal positive scalars since the square commutes with the original matrix. Normalize it to swap the two rows isometrically. Its lift $Z$ satisfies

$$
Z^2=2(p_i+p_k),\qquad p_i Z=p_k Z=Z,\qquad
 \|Z\|^2=c_i=c_k .
$$

The norm follows by pairing the square with each stress. This swap preserves columns. Two successive links give a direct link by the anticommutator of their swaps. All these statements hold for columns too.

The commutator of a swap with its projection has range the entire two rows. On an isolated row every first-side action is scalar. It follows that **$D$ consists precisely of the cells in a linked row or a linked column**, counting each cell once. On all other cells every endpoint operator acts by a scalar. Both $D$ and its orthogonal complement in $T$ are invariant under both actions. Their cross products vanish by §2 and invariance of the inner product. If $D=0$, the same conclusion holds between different cells, by pairing against both sides and using the balancing formula in §2 with a projection separating the cells. This proves the assertion about indecomposable $T$.

## 4. A cell has a cost on both sides

For $x$ in a cell of $D$, scalar compression and §2 give

$$
x^2=\|x\|^2(2p_i/c_i+2q_j/d_j).
$$

Indeed $Y\mapsto P_i Y P_i$ lifts to the orthogonal projection onto the stress line, since the anticommutator formula for the corner is a polynomial in the self-adjoint multiplication by $p_i$. Pair with $x^2$ and use $p_i x=x$. The kernel ideal pairs to zero.

For any $x\in D$ use a curve with $e'=x$. Differentiating $e^2=2e$ twice and then three times gives

$$
(I-H)e''=x^2,\qquad (x^2,e'')=0 .
$$

The second equality follows by pairing the third derivative with $x$. Consequently the $A$ and $B$ components of $x^2$ have equal norms. On any nonempty counted cell this gives $c_i=d_j$, denoted by $c$.

If two nonempty counted cells occupy the same row and different columns $j,k$, take $x,y$ in them of squared norm $c$. By invariance $xy$ has only a second-side component, supported on the off-diagonal $j,k$ block. Indeed pairing with a multiplier tests only the block between the two cells, and distinct block types are orthogonal by their joint eigenvalues on the lifted stresses. The first-side component of $(x+y)^2$ is $4p_i$ with squared norm $8c$. The other is $2(q_j+q_k)+2xy$ with squared norm $4c+4\|xy\|^2$. Thus

$$
\|xy\|^2=c .
$$

In particular these columns are linked. The same holds with rows and columns reversed.

## 5. A bound from weight four

**A counted cell of charge $c$ has dimension $m\le c$.** At least one side has a link. Suppose after interchanging the sides if necessary that it is the column side. Use a normalized swap $Z$ between columns $j,k$ with common row $i$. Write $p=p_i$, $q=q_j$, $r=q_k$. Choose an orthogonal basis $X_\alpha$ of the first cell of squared norms $c$, and put $Y_\alpha=Z X_\alpha$. The $Y_\alpha$ form such a basis of the second cell. The previous calculation and invariance give

$$
X_\alpha Y_\alpha=Z,\qquad
 X_\alpha X_\beta=2\delta_{\alpha\beta}(p+q).
$$

Indeed the first product has squared norm $c$ and its pairing with $Z$ is $c$. Polarizing the first identity on the sphere gives $X_\alpha Y_\beta=-X_\beta Y_\alpha$ for distinct indices.

Write $a_n=a_{(n)}$ for modes and set $W_\alpha=(X_\alpha)_{-1}Y_\alpha$. The [weight-four Gram formula](RankIdentity.md#why-a-voa-gives-these-bounds) gives diagonal $c^2+4c$ and off-diagonal $2c$. The average $W$ has squared norm

$$
2c+(c^2+2c)/m.
$$

Two orthogonal projections already cost $2+3c$. Explicitly put $D_q=q_0$.

| Project onto the line of | Squared norm of its generator | Pairing with $W$ |
|---|---:|---:|
| $p_{-1} Z$ | $c^2/2$ | $c$ |
| $D_q^2 Z$ | $12c$ | $6c$ |

For the first pairing, abbreviate $X=X_\alpha,Y=Y_\alpha$. We have $D_qY=0$, so $(D_qX)_2Y=0$ by the derivation rule and $X_2Y=0$. Since $p_0X=\partial X-D_qX$ we get $p_3W_\alpha=-2Z+3Z=Z$. For the second, $q_2W_\alpha=D_q Z+2X_0Y$, $q_2D_q Z=2Z$ and $q_2X_0Y=2Z$. The norms follow from the Virasoro relations at energy zero for $p$ and one for $q$ on $Z$. Orthogonality follows from the distinct $p$-energies. Comparing norms gives $m\le c$.

## 6. Why 73 suffices

Each row costs $c_i$ on the first side, and each counted cell in it has dimension at most $c_i$. Every column meeting $D$ costs at least one by §5. There are at most twelve, hence $\dim D\le12\sum c_i\le144$. If each row has at most six counted cells then $\dim D\le72$.

Otherwise seven columns in one row are linked by §4. The seven stresses have common charge $c\le12/7$. They and suitable swaps give symmetric matrices of order seven. To see this choose one reference column, and identify each other column with it by a chosen swap. In these coordinates the swaps to the reference column are ordinary symmetric off-diagonal matrix units tensored with the identity. Their anticommutators give all other symmetric units. Lift using §1. The form is $c\operatorname{tr}(XY)/2$ by the stress norms, swap norms and orthogonality of different joint energy labels.

The [six-coordinate determinant calculation](SixCoordinates.md) now gives $c=1$, since $1\le c<2$. For two of the stresses $q,r$ and their swap $Z$ the expression

$$
q\cos^2 t+r\sin^2 t+Z\sin t\cos t
$$

is a charge-one stress for every $t$, by direct multiplication. This is the input for [the moving-stress argument](../Notes/HairMoving.md). That separate identification uses charge-one theory, modularity and the orbifold construction. The argument through the circle itself uses none of those classification results.

## 7. What happens at 144

Equality requires twelve occupied columns of charge one, every row to have all twelve counted cells and every first-side charge to be used. The common charges then give twelve rows of charge one and every cell is a line. There are no other cells. Both kernel ideals vanish since their stress components have zero norm.

Choose a unit vector in the first cell and transport it by fixed reference row and column swaps. The two actions commute, so the resulting basis realizes ordinary row and column operations. Each endpoint action is determined by its restriction to the first column or row since the opposite swaps transport this restriction everywhere. Thus the two images are precisely the two symmetric matrix algebras of order twelve. By §2 the tangent products lie in their sum, and their pairings with both sides are fixed by invariance. They are exactly the products of symmetric off-diagonal blocks, whose metric is the usual matrix entry inner product. This gives the full order-24 table and the [direct extraction of two perpendicular axes](MatrixAxes.md).

**What remains.** No step above forces a single regular equal division. Even a large family could have many directions on which all endpoint actions commute. The [examples and their failure modes](SplitTests.md) illustrate why those questions have to be separated. There is also a [bound for the scalar case](ScalarDirections.md).

## 8. A test on one direction

There is a sharper conclusion using [the three-coordinate determinant argument](ModeDet.md). That argument is independent of the six-coordinate proof used above.

Every counted cell already gives three coordinates. In the notation of §5 choose one pair $X,Y$. Then $p,q,r$ and $X,Y,Z$ give exactly the symmetric matrix table of order three. In particular $XY=Z$, $ZX=Y$ and $ZY=X$ since the column swap squares to the identity there. All three diagonal charges are $c$. The determinant argument therefore implies **each counted charge is a positive integer**.

Here is a way to look for just one useful motion. Take a unit vector $x\in D$. Diagonalize the $A$ component of $x^2$ in its matrix image, refining the spectral projections to minimal ones. This is allowed even when eigenvalues are repeated, by taking smaller corners. In this choice of rows write $s_i=\|P_i x\|^2$. The numbers are nonnegative with sum one. Pairing with $p_i$ and using §4 gives

$$
(x^2)_A=\sum_i (2s_i/c_i)p_i,\qquad
 \|x^2\|^2=4\sum_i s_i^2/c_i .
$$

Only rows meeting $D$ contribute. The definition of $D$ is independent of the chosen projections. If $\|x^2\|^2>2$, at least one counted charge is less than two. It must be one. Conversely a unit vector in a charge-one counted cell gives $\|x^2\|^2=4$. Thus for nonzero $D$ the maximum is either at most two or exactly four. In the second case the circle of §6 follows from that cell even when fewer than 73 directions were counted.

**Geometric meaning.** Use the metric of the original weight-two space, with $e$ as the moving point. In $(I-H)e''=x^2$ the right side belongs to $A+B$. On those spaces $I-H$ acts by signs. The only freedom left in the acceleration is its tangential component. Thus $\|x^2\|$ is the length of the normal acceleration of any curve with initial velocity $x$. The test asks for one unit-speed motion whose normal acceleration exceeds $\sqrt2$, in a direction detected by the commutators. At charge one it reaches two.

The open question can now be asked without a target dimension. Can the global hypotheses force even one regular division and one such direction?
