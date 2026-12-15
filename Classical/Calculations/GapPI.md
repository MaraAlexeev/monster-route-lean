# A positive local minimum one rank away

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review of [GapOperator](GapOperator.md). The ceiling, the ordinary one-slot test and the eight-triple example pass. Two further results seem worth keeping.

* At primary rank 47 the eight triples admit an **exact balanced descent**. The matrix model alone has a lower bound $2256/23$ at this rank.
* At primary rank **46** there is a positive local minimum on the **whole ordinary Grassmannian** in the reference Griess algebra. Its value is 92. This is one dimension short of the target. It rules out any argument that positive minima are impossible uniformly in the rank up to 47.

## Review and balanced descent

On the four stated eigenspaces the polynomial $(G+52)(G-2)$ has values $61060\cdot61006,3772\cdot3718,0,0$. The first two are $18920n,3036 A$. This confirms the quadratic identity conditional on the cited fourth-trace contraction. In the balance slice the scalar projection contributes $47^2/n$, and $G$ acts by 2 or $-52$ on its orthogonal complement there. Spectral decomposition of $T$ makes the Norton term nonnegative. The two losses give $(94+61006\cdot47^2/n)/54=9212/639$, with exactly the stated equality conditions. The peak saturation argument passes too. The value is an upper bound until existence of a frame is known.

For the triple blocks the ordinary matrix contractions give $4I$ for the sum of squares and $X+\operatorname{tr}(X)I$ for the sandwich sum on one block. I get the same gaps $0,6,8$ and lower bound 8 off the matrix model. In the proposed one-slot example the gap is $16/6$ and the margin is 2, giving the claimed descent.

Pair two triple blocks. For an orthonormal basis $w_1,w_2$ of $(1,1,1)^\perp$ in $\mathbb R^3$, set
$$
 X_a=\operatorname{diag}(w_a,-w_a),\qquad
 Y_a=\begin{pmatrix}0&\operatorname{diag}(w_a)\\\operatorname{diag}(w_a)&0\end{pmatrix}.
$$
Replace both $X_a$ by $X_a\cos t+Y_a\sin t$. All four starting vectors are orthonormal in the matrix metric. On each matching pair this is the same rotated traceless involution times a coefficient, so the two new directions commute and their individual squares are unchanged. The projection stays balanced. Delete the two old slots before computing the new incident gaps. All cross terms vanish by block support, and the sum of deleted corrections is
$$
 \sum_{a,b}\operatorname{gap}(X_a,Y_b)
 =4\sum_i\big(\sum_a w_{ai}^2\big)^2=16/3 .
$$
Thus $D(t)=120+(4-16/3)\sin^2 t$. The original triple projection fails even the local version of the convex norm maximization.

## A lower bound within all the symmetric matrices

Let $U\subset\operatorname{Sym}_{24}$ include the unit, have dimension $m$ and admit a basis $A_i$ orthonormal in $\operatorname{tr}(AB)/2$. Use ordinary matrix multiplication in $R=\sum A_i^2$. Put $P_{ab,cd}=\sum_i(A_i)_{ab}(A_i)_{cd}/2$ and $P^\Gamma_{ab,cd}=P_{ad,cb}$. Then
$$
 D=\tfrac12\operatorname{tr}R^2-2m+\|P-P^\Gamma\|_F^2
 \ \ge\ 2m^2/24-2m+\frac{2(m-24)^2}{24\cdot23}.
$$
Indeed the gap for two symmetric matrices is $\operatorname{tr}(A^2B^2-ABAB)$. Sum over ordered pairs and halve. For the last term project onto $C_{ab,cd}=\delta_{ab}\delta_{cd}-\delta_{ad}\delta_{bc}$. Its squared norm is $2\cdot24\cdot23$, and the pairing is $2(24-m)$ since $P(I)=I$. The first term uses $\operatorname{tr}R=2m$.

For $m=48$ this gives $2256/23$. For $m=47$ the bound is 92 and is attained. Take two real orthonormal bases with every cross inner product $\pm1/\sqrt{24}$. For example normalize a Hadamard matrix of order 24. Explicitly index the core by $\mathbb F_{23}$, use entries $\chi(i-j)-\delta_{ij}$ for the quadratic character with $\chi(0)=0$, and border by ones. Orthogonality follows by the usual sum $\sum_t\chi(t)\chi(t+a)=-1$ for $a\ne0$, obtained by dividing by $t$ off zero.

Take the sum of the two diagonal spaces. Their traceless parts are orthogonal. On a single diagonal space the gap sum operator is 4 times the complementary projection in the symmetric matrices, by testing diagonal units against off-diagonal entries. Subtracting the shared scalar line costs zero. Thus the resulting $G$ acts by 4 on the 46 primary directions of $U$, by 8 on the matrix complement, and $D=92$. Adding any one perpendicular unit matrix gives the upper bound 100 for $m=48$.

## Why the rank-46 minimum survives the ambient directions

Use [the reference actions](../Reconstruction/Coordinates.md). Write $r=47/12$. Here $R=rI$ by adding the two diagonal bases and subtracting the shared scalar. A matrix plane is stationary transversely since all its products stay in the matrices. On exterior velocities $z_i$ normal to that algebra, with the unit slot held fixed, the coefficient of squared time in $D$ is
$$
 \sum_i (z_i,(G-4I)z_i)
 +2\|\sum_i B_i z_i\|^2
 -\sum_{ij}(B_i z_j,B_j z_i)
 -\sum_{ij}(L_{A_i\cdot A_j}z_i,z_j),
$$
where $B_i=L_{A_i}$ on the complement, the dot denotes the algebra product and the basis is adapted to the unit. This follows by expanding the gaps of $A_i+t z_i$ and correcting by the inverse square root Gram matrix at second order. The components split into individual momentum lines and twisted copies.

On a momentum of direction $u$ this is precisely
$$
 (4r-8p-4)\|s\|^2-\operatorname{gap}(\sum_i s_i A_i,Y_u),
 \quad p=\|P(uu^t)\|_F^2 .
$$
Here $z_i=s_iY_u$. The gap is $4(\|Xu\|^2-(u^tXu)^2)$ for $X=\sum_i s_i A_i$, at most $4\|s\|^2$ by using a basis beginning with $u$ and counting both off-diagonal copies. Hence $p<23/24$ suffices.

Choose a common random rotation of the two bases. If $a,b$ are the largest squared coordinates of a fixed $u$ in each, then $p\le a+b-1/24$ by the two diagonal projections. Failure requires $a+b\ge1$. For each of the $24^2$ pairs of coordinates, the sum of their projectors has norm $1+1/\sqrt{24}$. The squared projection onto their random two-plane has tail $(1-t)^{11}$ at $t$ by normalizing 24 independent standard Gaussians. Thus the entire failure probability is at most
$$
 98280\cdot24^2(1+\sqrt{24})^{-11}<0.19.
$$
Fix one successful orientation.

On any twisted copy $B_i=\operatorname{tr}(A_i)I/16+A_i/2$, so $\sum B_i^2=bI$ with $b=48/256+2/16+r/4$. Then $G=(4r-b)I$. The first subtracted sum in the variation is bounded above by $b\sum\|z_i\|^2$ by Cauchy. The second is bounded above by $(1/4+r)\sum\|z_i\|^2$. Indeed its blocks are $\delta_{ij}I/4+(A_iA_j+A_jA_i)/2$, and the two matrix contractions are bounded by $r$ using the row operator $[A_1\ \cdots\ A_m]$ and Cauchy respectively. The margin $4r-4-2b-1/4-r$ is positive.

Consequently the transverse quadratic form is strictly positive. In local graph coordinates first project a nearby plane into the matrices, then write the remaining displacement as a graph into their orthogonal complement. The transverse linear term vanishes for every matrix plane, and strict positivity persists on a neighborhood by continuity. Since the projected plane has cost at least 92, this proves a full local minimum. Rotating the matrix configuration slightly leaves the value unchanged, so it is not strict. A commuting reference frame gives lower values elsewhere.

The next question is whether the 48-dimensional matrix bound is attained or nearly attained by a stationary configuration with positive transverse variation. Adding an arbitrary 48th slot to the two diagonal spaces does not preserve the present proof.
