# Active directions and commutators

Use the assumptions of [TwoForms](TwoForms.md) and write $C_{ab}=[X_a,X_b]$. Let $r$ be the dimension of their span $R$ with its positive trace pairing on skew operators. Let $d$ be the codimension of the central directions $C_{aP}=0$ in $P$. Take a complementary space $V$ of dimension $d$.

**Bounds.** For any family of real self-adjoint matrices one has $d\le 2r$. Under the tensor assumptions **$r=3,4,5$ implies $d\le r+1$**. Ranks one and two are already impossible by [the two-form argument](TwoForms.md). Here we count directions modulo the center. On a real irreducible invariant subspace, every central self-adjoint operator acts by a scalar, since each of its eigenspaces is invariant. This is where the bound meets the [determinant argument](Determinant.md).

## 1. A generic direction

Choose $x\in V$ maximizing $k=\operatorname{rank}(C_{x,-})$. Let $K=\ker(C_{x,-}|_V)$ and $U=C_{x,V}\subseteq R$. Then
$$
 C_{V,K}\subseteq U .
 \tag{1}
$$
Indeed each $(k+1)$-minor of $C_{x+ty,-}$ vanishes identically. Choose bases so that the upper left $k$-square of $C_{x,-}$ is identity and all other entries zero. The linear term of a minor using these $k$ rows and columns and one additional row and column is the corresponding lower right entry of $C_{y,-}$.

The trace identity of [TwoForms](TwoForms.md) reads
$$
 \langle C_{ab}, C_{ce}\rangle+
 \langle C_{ac}, C_{eb}\rangle+
 \langle C_{ae}, C_{bc}\rangle=0 .
 \tag{2}
$$
With $a=x$ and $c,e\in K$, (2) gives $C_{K,K}\perp U$. By (1), $C_{K,K}=0$.

For each $a\in K$ there is consequently a well-defined operator $F_a$ of $U$ given by $F_aC_{xb}=C_{ab}$. Formula (2) applied to $x,a,b,c$ gives self-adjointness of $F_a$. Applied to $a,a',b,c$ with $a,a'\in K$, it gives self-adjointness of $F_aF_{a'}$, so these operators commute. The linear family $a\mapsto F_a$ is injective since $V$ has trivial intersection with the center. Simultaneous diagonalization shows $\dim K\le k$ and hence
$$
 d=k+\dim K\le 2k\le2r .
$$

Choose an orthonormal joint eigenbasis $Z_i$ of $U$ and vectors $b_i\in V$ with $C_{xb_i}=Z_i$, for $1\le i\le k$. The $b_i$ complement $K$ and
$$
 C_{ab_i}=\lambda_i(a)Z_i\quad(a\in K),\qquad \lambda_i(x)=1 .
 \tag{3}
$$
The weights $\lambda_i$ span $K^*$. Distinct weights are linearly independent in pairs. Write $\gamma_{ij}^h=\langle C_{b_i b_j},Z_h\rangle$. Formula (2) on $a,b_i,b_j,b_h$ gives
$$
 \gamma_{jh}^i\lambda_i+\gamma_{hi}^j\lambda_j+\gamma_{ij}^h\lambda_h=0
 \qquad(i,j,h\text{ distinct}).
 \tag{4}
$$
Shifting any $b_i$ by a vector of $K$ preserves (3) and all coefficients in (4).

The following refinement of the maximal-rank argument works also when $k<r$.
$$
 \lambda_i\ne\lambda_j\quad\Longrightarrow\quad C_{b_i b_j}\in U .
 \tag{5}
$$
Indeed choose $a\in K$ with $\lambda_i(a)\ne\lambda_j(a)$ and put
$$
 x_t=x+t(b_i+b_j),\qquad a_t=a+t(\lambda_i(a)b_i+\lambda_j(a)b_j).
$$
The constant and linear terms cancel, so
$$
 C_{x_t a_t}=t^2(\lambda_j(a)-\lambda_i(a))C_{b_i b_j}.
$$
For small $t$ the image $C_{x_t,V}$ has basis $C_{x_t b_h}$ by maximality. For $t\ne0$ it contains $C_{b_i b_j}$, so the limiting span $U$ also contains that vector.

## 2. An isolated index

Suppose a weight $\lambda_i$ has multiplicity one. If no triple of pairwise distinct weights including it is dependent, then (4) and (5) give
$$
 C_{b_i b_j}\in \mathbb R Z_i+\operatorname{span}\{Z_h:\lambda_h=\lambda_j\}
 \quad(j\ne i).
$$
We show that this inclusion alone is impossible for such a singleton, even if some triple is dependent. Shift each $b_j$ for $j\ne i$ by a multiple of $x$ to remove the $Z_i$ component. For each $j\ne i$ choose $a\in K$ with $\lambda_i(a)=1,\ \lambda_j(a)=0$. For every $h$ with $\lambda_h=\lambda_j$, (3) and $C_{K,K}=0$ give $[X_a,Z_h]=0$ and $\partial_a Z_h=0$ by Jacobi and the tensor identity
$$
 \partial_p C_{uv}+\partial_u C_{vp}+\partial_v C_{pu}=0.
 \tag{6}
$$
Applying these two cyclic identities to $a,b_i,b_j$ therefore yields
$$
 [X_{b_j},Z_i]=0,\qquad \partial_{b_j}Z_i=0 .
$$
The same two vanishing identities hold for directions in $K\cap\ker\lambda_i$ and the center, using $Z_i=C_{xb_i}$.

These directions together span a codimension-two space $H$. Consequently $\operatorname{im}Z_i$ consists of trace-free symmetric tensors on the plane $H^\perp$ and has dimension exactly two, as in [TwoForms](TwoForms.md). Every $X_c$ for $c\in H$ acts by a scalar on this image. Let $E$ be their simultaneous eigenspace with these scalars. For $h\ne i$ choose $a\in K\cap\ker\lambda_i$ with $\lambda_h(a)=1$. Both $X_a$ and $X_{b_h}$ act by scalars on $E$, so $Z_h$ vanishes on $E$. Thus all commutators $C_{cx},C_{cb_i}$ for $c\in H$ vanish on $E$ by (3) and the shifted formula above. This makes $E$ invariant under $X_x,X_{b_i}$ and hence the entire family. The restricted span is one-dimensional since $Z_i$ acts nontrivially on its own image in $E$, contradicting [TwoForms](TwoForms.md).


## 3. How many commutators can vanish at a generic point?

For $u\in P$, define $S(u)\in W$ by $\langle S(u),w\rangle_W=w(u,\ldots,u)$. These vectors span $W$. Write $m$ for the maximal rank of $Z\mapsto ZS(u)$ on the entire space $R$. Then
$$
 r\le m(m+1)/2 .
 \tag{7}
$$
Choose $m+1$ generic vectors $v_i=S(u_i)$. For $1\le i\le m+1$ the previous $i-1$ vectors restrict to independent functionals on $R v_i$, which has dimension $m$. Indeed for any fixed $u_i$ achieving the maximum, the spanning property supplies such previous vectors. The rank tests are nonvanishing polynomial conditions and hence hold simultaneously on a dense open set of tuples.

Let $R_j$ consist of those $Z\in R$ killing the first $j$ vectors. Then
$$
 \dim R_{i-1}-\dim R_i=\dim R_{i-1}v_i\le m-(i-1),
$$
since skew-adjointness puts the image perpendicular to the previous vectors. To see $R_m=0$, fix the first $m$ vectors in such a tuple and vary the last one in an open neighborhood. Every $Z\in R_m$ kills $S(u_{m+1})$ on that neighborhood and hence everywhere by polynomiality. The vectors span $W$. Summing gives (7).

## 4. Relations from three distinct weights

Suppose $3\le k=r\le5$ and choose $x$ of maximal rank. For each $i$, write $V_i=\partial_x^s Z_i$ as an element of $W^*$. The span of these forms has dimension equal to $\dim R S(x)$ by skew-adjointness. For generic $x\in V$ this dimension is $m$. Indeed inserting a central direction in a commutator is zero by (6), so the maximum over $V$ equals the maximum over $P$.

Choose $x$ simultaneously maximizing this rank and the number $g$ of distinct weights among the maximal-rank $x$. The conditions are compatible. Near any maximizer of $g$, project a separating $y\in K$ continuously to the varying kernel. The operator $F_y$ on the fixed $R$ varies continuously by the formula in §1 using the images of the original complement, so the distinct eigenvalues remain separated. Thus a nonempty open set of choices gives this maximum, and the polynomial rank condition meets it. Choose $y\in K$ giving distinct $t_i=\lambda_i(y)$ for distinct weights.

Put $D_i=\partial_x Z_i$. By the cyclic insertion identity (6) on $a,x,b_i$ and on $a,b_i,b_j$, for $a\in K$,
$$
 \partial_a Z_i=\lambda_i(a)D_i,\qquad
 \lambda_i(a)\partial_{b_j}Z_i-\lambda_j(a)\partial_{b_i}Z_j
       +\sum_h\gamma_{ij}^h\lambda_h(a)D_h=0 .
$$
If $t_i\ne t_j$, set $a=y-t_j x$ in the second identity. Apply $\partial_x^{s-2}\partial_{y-t_i x}$. The first term vanishes by the first identity and the second already vanished. This gives
$$
 \sum_h \gamma_{ij}^{h}(t_h-t_i)(t_h-t_j) V_h=0,\qquad
 \gamma_{ij}^{h}=\langle C_{b_i b_j},Z_h\rangle .
 \tag{8}
$$
If $\gamma_{ij}^h\ne0$ for three pairwise distinct weights, then both other cyclic coefficients are nonzero by (4). The three relations from pairs in this triple are independent, since restricting their coefficient vectors to these three indices gives a nonsingular matrix with just one nonzero entry per row and column. Thus $m\le r-3$, contradicting (7) for $3\le r\le5$.

Therefore all coefficients involving three distinct weights vanish. By (4), a singleton weight would satisfy the inclusion in §2, which is impossible.


## 5. Counting the remaining cases

Suppose $3\le r\le5$ but $d\ge r+2$. If $k<r$, then $d\le 2k$ permits only $(r,k)=(4,3)$ or $(5,4)$. In the first case the weights are independent. In the second, they have at most one independent relation since $\dim K\ge3$. In either case some weight is a singleton in no dependent triple of distinct weights. This contradicts §2.

Thus $k=r$ and $\dim K\ge2$. The weights span $K^*$, and §4 excludes singletons. Only two distinct weights remain, of multiplicities $(2,2)$ or $(2,3)$, and $\dim K=2$. Take the group of size two first.

Denote the two joint eigenspaces by $A,B\subset R$. Denote the weights by $\alpha,\beta$ and their values at $y$ by $a,b$ respectively. By (4), commutators between lifts $b_i$ of one group lie in that group.

Fix $i$ with $Z_i\in A$ and write $M Z_j=C_{b_i b_j}$. Then $M$ preserves $A$ and its block $M_B$ on $R/A\cong B$ is symmetric by (4) with two indices in $B$. For small $t$ put
$$
 x_t=x+t b_i,\qquad y_t=y+ta b_i.
$$
Then $C_{x_t y_t}=0$ and $C_{x_t b_j}=(I+tM)Z_j$, so the rank is still $r$. The new operator defined by $C_{x_t v}\mapsto C_{y_t v}$ is
$$
 (F_y+ta M)(I+tM)^{-1}.
$$
It acts on $A$ by $aI$ and on the quotient by $(bI+ta M_B)(I+tM_B)^{-1}$. If $M_B$ had two distinct eigenvalues, their images under $z\mapsto(b+ta z)/(1+tz)$ for small nonzero $t$ would be distinct and both different from $a$, contradicting $g=2$. Hence $M_B$ is scalar.

Subtract from $b_i$ a vector of $K$ on which $\alpha$ is zero and $\beta$ equals this scalar. This kills the $B$ component of $C_{b_i b_j}$ for all $Z_j\in B$. Do this for all indices of $A$ and symmetrically for $B$. The changes do not interfere since $C_{KK}=0$. Now the two families, each consisting of its lifts and the corresponding dual direction in $K$ for the basis $\alpha,\beta$, commute across groups. Their internal commutators span $A$ and $B$ respectively.

By (6), images of operators in $A$ are tensors annihilated by all insertions from the second family and the center, and conversely for $B$. The two image spans therefore intersect trivially. Operators from $A$ and $B$ commute by Jacobi, so every cross product of these operators vanishes. On the invariant span of the images of $A$, all of $B$ still vanishes. Indeed in a word applied to such an image, move the second family next to the image, which it preserves, and commute $B$ past the first family. The restricted family has nonzero commutator span of dimension at most two, because a nonzero skew operator acts nontrivially on its own image. This contradicts [TwoForms](TwoForms.md), whose assumptions persist on invariant subspaces.

This proves $d\le r+1$ for $3\le r\le5$. The argument in §4 first permits a triple when $r=6$.
