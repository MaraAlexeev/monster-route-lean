# Six coordinates and a squared length

[Equal divisions](EqualDivisions.md) · [Stronger integrality theorem](ModeDet.md) · [Arithmetic checks](check_moving.py)

**Classical proof for review · 12 December 2026.** Here is the only determinant needed to pass from 73 counted directions to one moving stress of charge one.

Suppose the real weight-two table of a unitary VOA of CFT type with $V_1=0$ contains the symmetric matrices of size six with product $XY+YX$ and metric $c\operatorname{tr}(XY)/2$. Then

$$
c=1\qquad\text{or}\qquad c\ge2 .
$$

Thus seven such interchangeable coordinates within one half of charge twelve have to cost precisely one apiece. A charge strictly between one and two would make a certain squared length negative.

## Pair the first three coordinates with the last three

Write $x_{ij}=E_{ij}+E_{ji}$ for an off-diagonal unit and $p_i=E_{ii}$ for a diagonal unit. Each $x_{ij}$ has squared norm $c$ and square $2(p_i+p_j)$. Two edges on disjoint coordinates have commuting fields. Indeed $\|u_0v\|^2=(u^2,v^2)$ for weight-two vectors by $[u_2,u_0]=(u^2)_1$ and $V_1=0$. For disjoint edges this and all higher nonnegative products vanish. Indices on states are ordinary VOA modes.

For a permutation $\sigma$ of $1,2,3$ take the weight-six state

$$
v_\sigma=\prod_{i=1}^3 (x_{i,3+\sigma(i)})_{-1}\mathbf1 .
$$

Compute the inner product of two such states by contracting one edge at a time. The adjoint of mode $-1$ is mode $3$.

* A common edge contributes $c$, since all other edges commute with it.
* An edge $x=x_{ad}$ paired against distinct edges $y=x_{ae}$ and $z=x_{bd}$ reconnects the remaining ends with coefficient one. Precisely, $x_3 y_{-1}z=x_{be}$. Pair against any weight-two $t$ and apply the [weight-four identity](RankIdentity.md#why-a-voa-gives-these-bounds).

$$
(x_3y_{-1}z,t)=(y_{-1}z,x_{-1}t)
 =-(yt,zx)+2(yx,zt)=(x_{be},t).
$$

Here $yz=0$ and $x$ is orthogonal to $y,z$. Testing on all $t$ excludes an additional component perpendicular to the matrix table.

A common edge removes a fixed point. A reconnection shortens a longer cycle by one, preserving its count. Hence the Gram entry is $c^{\#\mathrm{cycles}(\sigma^{-1}\tau)}$. The alternating sum has squared norm

$$
\left\|\sum_{\sigma\in S_3}\operatorname{sgn}(\sigma)v_\sigma\right\|^2
   =6(c^3-3c^2+2c)=6c(c-1)(c-2).
$$

The analogous two-edge determinant gives $2c(c-1)$. Both are nonnegative and $c>0$. This proves the gap.

The same idea with **energy changes** in place of distinct coordinates gives a [stronger calculation](ModeDet.md) using just three coordinates. The short proof above is independent of that argument. Compare the determinant method in [Nikolov, Stanev and Todorov, §5](https://arxiv.org/pdf/hep-th/0110230#page=16), where a Lie algebra of bilocal modes is given at the start.
