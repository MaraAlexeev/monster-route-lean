# A symmetry after omitting three directions

[Why dimension matters](RankIdentity.md) · [Allowing errors in the splitting](ApproximateSign.md) · [Arithmetic](partial_symmetry.py)

**Proposed classical theorem for human review · 12 December 2026.** Omit any three perpendicular directions from the 196,883-dimensional real primary space. Discard every cubic entry involving any of them. **Every orthogonal symmetry of the remaining cubic extends uniquely to the full multiplication table.** The visible space need not be closed under multiplication.

This result extends a specified transformation. It leaves open whether the smaller cubic has any nonidentity symmetry.

## Assumptions and consequences

Take two real primary cubics $f,g$ with the normalization, first two traces and both rank bounds of [the rank identity](RankIdentity.md). Assume also that their symmetric slice matrices satisfy

$$
 \|F_x\|_{\rm op},\ \|G_x\|_{\rm op}\le4\qquad(\|x\|=1).
$$

For a strongly rational holomorphic VOA of CFT type with central charge 24, $V_1=0$ and a compact positive real form, this follows from [the unitary bound and Norton inequality](Slope.md#the-sharp-bound). Indeed $|(xy,y)|=|(x,y^2)|\le4$ for unit vectors. The slice bound is an extra assumption for abstract tables.

Suppose an orthogonal isometry of two subspaces of codimension $k\le3$ identifies the restricted cubics. Use any orthogonal extension to put the two tables on the same space $P=W\oplus E$ where $\dim E=k$ and $f=g$ on triples from $W$. We prove that after a unique orthogonal correction on $E$ the full cubics coincide. This also identifies the full weight-two tables since the stress direction and its products are prescribed.

For a partial involution, uniqueness implies that its extension squares to the identity. In particular a symmetry of the restricted cubic negating exactly 98,304 directions would suffice for Moonshine under the proposed [lifting](../Notes/Orbifold-next.md#consequence-for-recognition) and [involution](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) arguments. Indeed the negative dimension of the extension lies from 98,304 to 98,307. The two allowed values are 98,304 and 96,256. Only the former is possible, giving trace 276 on the full weight-two space.

## Comparing two tables

Here is a convenient version of the [tetrahedron estimate](../Notes/FirstOrbit.md#the-tetrahedron-estimate). Put

$$
 u=(g-f)/2,\qquad v=(g+f)/2,\qquad
 Q_{ij}=(U_i,U_j),\quad Z_{ij}=(U_i,V_j).
$$

Capital letters denote slices, and matrix pairings and unmarked norms are Frobenius. We have $m=\|u\|^2=\operatorname{tr}Q$ and $Z$ is skew since the two slice Gram matrices equal $AI$, where $A=13858/3$. Put $B=155/3$, $C=899$ and $\rho=3(C-B)/A=93/169$. Define

$$
 T(u)=\sum_{i,j}\operatorname{tr}(U_i U_j U_i U_j).
$$

We will use

$$
 744m\le \rho\big(\|Q\|^2+\|Z\|^2\big)-2T(u). \tag{1}
$$

For the proof let $K_f(Y)=\sum_i F_iYF_i$ and $\bar K=(K_f+K_g)/2$. The rank argument gives $K_f(F_x)=CF_x$, and on traceless symmetric matrices perpendicular to the slices the largest eigenvalue is at most $B$. The same facts hold for $g$. The slices $U_i$ are traceless. Projection onto the two families of slices uses the matrices $Z-Q$ and $Z+Q$, so

$$
 \sum_i(U_i,\bar K U_i)
 \le Bm+\frac{C-B}{A}(\|Z\|^2+\|Q\|^2).
$$

Subtract the two third trace identities and pair with $u$, dividing by two. The contraction of four symmetric cubics on a tetrahedron is symmetric in the four vertices. Each term with two copies of $u$ and two of $v$ therefore has the same value. This gives $Cm=3\sum_i(U_i,\bar K U_i)-2T(u)$ and proves (1).

## Align the unobserved directions

Consider the maps $E\to\operatorname{Sym}^2W$ with values $F_x|_{W\times W}$ and $G_x|_{W\times W}$. Apply an orthogonal change to the $E$ coordinates of the second table so that the cross Gram matrix of these two maps is positive semidefinite and symmetric. A singular value decomposition does this even if the cross Gram matrix is singular. The equality on $W$ is unchanged.

Denote by $a,b,c$ the squared norms of the blocks of $u$ on $EWW,EEW,EEE$, respectively, in the indicated slot order. Since $u$ vanishes on $WWW$,

$$
 w=\operatorname{tr}Q_{WW}=2a+b,\quad
 h=\operatorname{tr}Q_{EE}=a+2b+c,\quad
 m=w+h=3a+3b+c .
$$

Thus $a\le m/3$ and $w\le2h$.

In each matrix slice call a position hidden if its row or column belongs to $E$. For any unit input the squared norm on hidden positions is at most $32k$, by counting $k$ rows and $k$ columns with squared length at most 16 each. This applies to $F,G,U,V$.

**The blocks with a visible input.** For $i\in W$ the slice $U_i$ is supported on hidden positions. For any matrix $Y$ supported there,

$$
 \sum_j \big((Y,U_j)^2+(Y,V_j)^2\big)\ \le\ 32k\|Y\|^2 .
$$

Indeed the sum is the average of the analogous sums for $F$ and $G$ separately. Each is bounded by the squared operator norm of the map from unit inputs to hidden positions, times $\|Y\|^2$. Apply this to $U_i$ and sum over $i\in W$. By transposition, the contribution of the $WW,WE,EW$ blocks to $\|Q\|^2+\|Z\|^2$ is at most

$$
 64kw-\|Q_{WW}\|^2. \tag{2}
$$

We retain the subtraction because the $WW$ block was counted twice. Also $Q_{WW}\le32kI$.

**The remaining block.** Write $Q_{EE}=P_0+R_0$ by separating visible and hidden matrix positions. Both summands are positive semidefinite. Alignment gives $P_0\le AI/2$ by expanding the squared half-difference, and $\operatorname{tr} P_0=a$. Also $R_0\le32kI$. Hence

$$
 \|Q_{EE}\|^2\le(A/2)a+64kh .
$$

In $Z_{EE}$ the visible-position term is symmetric by alignment. Since $Z_{EE}$ is skew it is the skew projection of the hidden-position term. The latter has squared norm at most $32k\operatorname{tr}R_0$, by the same operator bound applied to the hidden part of $V$. Thus

$$
 \|Q_{EE}\|^2+\|Z_{EE}\|^2\le (A/2)a+96kh . \tag{3}
$$

## Controlling the tetrahedron

For symmetric matrices $X,Y$ we have $|\operatorname{tr}(XYXY)|\le\operatorname{tr}(X^2Y^2)$ by Cauchy–Schwarz. Since $\sum_{i\in E}U_i^2\le16kI$, the terms in $T(u)$ with both indices in $E$ are bounded below by $-16kh$. Terms with just one index there are bounded below by $-32kw$.

For $i,j\in W$ alone, form $D_{abcd}=\sum_{i\in W}(U_i)_{ab}(U_i)_{cd}$. The three pairings of the four slots give three tensors of squared norm $\|Q_{WW}\|^2$. Each cross pairing equals the part of $T(u)$ in question. The squared norm of the sum is nonnegative. This gives the remaining lower bound $-\|Q_{WW}\|^2/2$.

Insert these bounds and (2)–(3) into (1). Since $\|Q_{WW}\|^2\le32kw$,

$$
\begin{aligned}
 744m&\le \rho(A/2)a+(96\rho+32)kh+(96+32\rho)kw\\
 &\le 424m+85kh+114kw\\
 &\le (424+105k)m .
\end{aligned}
$$

For $k\le3$ the right side is at most $739m$, so $m=0$. The aligned extension preserves the entire cubic.

Finally the map $x\in E\mapsto F_x|_{W\times W}$ has squared norm at least $(A-32k)\|x\|^2$. It is injective. Thus any symmetry fixing $W$ pointwise must also fix $E$ pointwise, proving uniqueness.

**Limit.** For four omitted directions this numerical argument stops giving a contradiction. This does not imply there is a counterexample at four. In particular no partial symmetry has been obtained by deleting directions.

[Arithmetic checks](partial_symmetry.py) · [Licenses and reuse](../../LICENSING.md)
