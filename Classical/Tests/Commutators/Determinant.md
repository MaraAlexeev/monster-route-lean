# A determinant excludes small noncommuting blocks

Assume the [table and mixed traces](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#1-statement) and the [three tensor identities](Circle.md) at order $s\ge3$. Restrict to a common invariant subspace of the coordinate operators $X_a$. Call a direction scalar if $X_a$ acts as a multiple of the identity on this subspace. The dimension $d$ left after factoring out those directions will be called the number of active directions.

**Theorem.** On any such subspace with $d\le s$, the coordinate operators commute. In particular at order five one can allow five active directions.

Compare two hypothetical points. Their difference is killed by a matrix whose entries are affine functions of the two points. A maximal minor can therefore be nonzero only on the diagonal. We use this fact before we have any actual points, by applying it to tensor contractions. On the diagonal the same matrix is a derivative, and the missing eigenvalue 46 makes the derivative invertible.

## The tensor contractions we use

It suffices to exclude a real irreducible noncommuting block, since the operators are self-adjoint and restrictions can only lower $d$. Write $W$ for that block. Let $U$ be the orthogonal complement in $P$ of the scalar directions. Write $x=\rho+u$, where $\rho\perp U$ records the scalars and $u\in U$ has coordinates $u_1,\ldots,u_d$.

The [moment and inverse argument](Moments.md) provides a linear bracket $[p]\in W$ for polynomials through degree $s+1$. The brackets through degree $s$ span $W$, and
$$
 [u_i p]=X_i[p]\quad(\deg p\le s),\qquad [1]\ne0 .
$$
Here $X_i$ is indexed by the corresponding orthonormal vector of $U$. The functional $\mu$ through degree $2s+1$ satisfies $\mu(pq)=\langle[p],[q]\rangle$ if the factors have degrees at most $s+1,s$ respectively. The equations $F(x)=x*x-92x=0$ and $(x,x)=564$ hold in brackets including multiples through degree $s+1$. The matrix $J(x)=2F_x-92I$ has a quadratic inverse in this sense. Precisely, there is a matrix $D(x)$ of degree two with $[D(x)J(x)-I]=0$ and all multiples of this relation have zero moment through total degree $2s+1$.

Every commutator kills the brackets through degree $s-1$, since we can apply either word of length two to each such bracket. Their span $W_{s-1}$ must be proper in $W$.


## A minor gives an intertwining operator

For a second copy $y=\rho+v$, set $L(x,y)=(F_x+F_y-92I)|_U:U\to P$. Then $L(x,y)(u-v)=F(x)-F(y)$. Take any $d$ rows and let $B(u,v)$ be their determinant. It has total degree at most $d$ and is symmetric in $u,v$. The adjugate expresses each $(u_i-v_i)B$ as a sum of multiples of components of $F(x)-F(y)$ of total degree at most $d+1$.

Write $B=\sum_j f_j(u)g_j(v)$ using monomials of combined degree at most $d$. Define the self-adjoint operator $T_B=\sum_j [f_j]\,[g_j]^t$ with transposes for the positive inner product on $W$. Apply the bracket in the two sets of variables separately in the adjugate equation. Since $d\le s$, it gives $X_iT_B=T_BX_i$ for every $i$. Thus $T_B$ is scalar, since each of its real eigenspaces is invariant. But every term has at least one bracket of degree at most $s-1$. Its compression to $W_{s-1}^\perp$ is zero, forcing $T_B=0$.


For a monomial $q$ of degree at most $s$ write $q(X)$ in any order. In each summand,
$$
 \operatorname{Tr}\big(q(X)[f_j][g_j]^t\big)
 =\langle[g_j],q(X)[f_j]\rangle
 =\mu(g_j q f_j).
$$
Move factors to the left by self-adjointness until the two sides use at most $s$ and $s+1$ slots. This is possible since the total is at most $2s$. Taking the sum proves $[B(u,u)]=0$ because such test brackets span $W$. Thus all maximal minors of $J(x)|_U$ vanish in brackets.

## Descending through the minors

Suppose all $k$-rowed minors of $J(x)|_U$ vanish in brackets, for some $1\le k\le d$. Fix $k$ columns and $k-1$ rows. Let $z\in U$ be the vector of signed maximal minors of this rectangle, padded with zeros in the other columns. Then $J(x)z$ consists of $k$-rowed minors up to signs, including zeros for repeated rows. Each component has zero bracket, and so has zero moment against every multiplier of degree at most $2s+1-k$.

The inverse relation gives
$$
 \sum_j\|[z_j]\|^2=\mu(z^t z)=\mu(z^tD(x)J(x)z)=0 .
$$
Indeed the multiplier $z^tD(x)$ has degree at most $k+1$, and the total degree $2k+1$ fits exactly. Positivity kills all the $(k-1)$-rowed minors. Descending to $k=1$ gives $[1]=0$, a contradiction.

The bound $d\le s$ matters twice, in the adjugate calculation and in the last degree estimate. There is no appeal here to pointwise rank for hypothetical points of an empty set.
