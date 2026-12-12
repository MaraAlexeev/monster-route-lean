# Ten indices and one remaining scalar

[Earlier proof with three comparisons](TenSlots.md) · [Meaning of transfer](AxisConstruction.md#statement-and-inputs) · [Exact checks](six_indices.py)

**Conditional argument for human review · 12 December 2026.** The earlier ten-index approach to forcing real Ising axes used three extra scalar comparisons. We can remove two. **Only the mixed commutator test is needed**, in addition to transfer of the invariant tensors through ten free indices. Both requirements are open. At the end we give a negative test for a natural attempt to remove the last scalar.

## The two cancellations

Use the notation and real positive setting of [TenSlots](TenSlots.md). The coordinate operators on the lower layers $W$ and the last layer $L$ have blocks

$$
 X_i=\begin{pmatrix} B_i&A_i\\ A_i^t&Y_i\end{pmatrix},
 \quad G_{ij}=A_i A_j^t,\quad R_{ij}=A_i^t A_j,\quad
 cY_a=\sum_{ij} f_{aij}R_{ij},\quad Z_a=\sum_i A_i^t B_a A_i.
$$

Here $f$ is the primary multiplication tensor, $c>0$ and $\sum A_i^t A_i=\alpha I_L$. Assume ten-index transfer and

$$
 \sum_{jk}\|B_jA_k-B_kA_j+A_jY_k-A_kY_j\|_{\rm HS}^2=0. \tag{1}
$$

By the [width calculation](TenSlots.md#what-ten-indices-already-provide), $C_{jk}=[X_j,X_k]$ and $D_a=\sum_{ij}f_{aij}X_iX_j-bX_a$ have support only on the last diagonal block. Identify them with those blocks. The [commutator calculation](TenSlots.md#why-the-last-equation-follows-from-one-pairing), before using either of the other two tests, gives

$$
 \sum_q A_q C_{qi}=0,\qquad
 -A_i D_a=\sum_{pq} f_{apq}A_p C_{qi},\qquad
 \frac c2\sum_{jk}\|C_{jk}\|_{\rm HS}^2
 =\sum_a\operatorname{tr}\big(D_a(Z_a-\alpha Y_a)\big).
$$

We show directly that both pairings on the right vanish.

**The term with $Z$.** In the reference there is only one copy of $L$ in $P^{\otimes5}$ and none in smaller powers, by the [character calculation](LocalSupport.md#four-indistinguishable-supports). The nonzero array $A$ spans the equivariant maps from $L$ to $P\otimes W$. Thus for some real $\beta$,

$$
 \sum_{ap} f_{apq}B_a A_p=\beta A_q .
$$

This transfers. Join $f$ to $B$ first on $a$, with at most $3+9-2=10$ slots. Join $A$ on $p$ and the middle layer simultaneously, leaving at most $1+4+5=10$. Consequently

$$
 \sum_a\operatorname{tr}(D_a Z_a)
 =-\sum_{aipq}f_{apq}\operatorname{tr}(A_i^t B_a A_p C_{qi})
 =-\beta\sum_{iq}\operatorname{tr}(A_i^t A_q C_{qi})=0.
$$

**The term with $Y$.** Set $R^-_{ij}=(R_{ij}-R_{ji})/2$ and $K_{iq,jp}=\sum_a f_{aij} f_{aqp}$. In the reference,

$$
 K R^-=\gamma R^-
$$

for some real $\gamma$. Indeed $\Lambda^2P$ is the sum of the irreducibles of dimensions 21,296,876 and 19,360,062,527. Their multiplicities in $L\otimes L$ are 0 and 1 respectively. Hence the equivariant map space is one-dimensional. If $R^-=0$ the identity is automatic.

The array $R$ has twelve free indices. To transfer the identity, expand the squared norm of its difference. Every term contracts an invariant four-index kernel with

$$
 \operatorname{tr}(R_{ij}R_{kl})=\operatorname{tr}(G_{jk}G_{li}).
$$

Act on the two open coordinate indices of the first $G$ with that kernel and close against the second $G$. This uses at most ten indices. Positivity therefore transfers the identity. Now

$$
 \begin{aligned}
 c\sum_a\operatorname{tr}(D_aY_a)
 &=-\sum_{iq}\operatorname{tr}\big((KR)_{iq} C_{qi}\big)\\
 &=-\gamma\sum_{iq}\operatorname{tr}(A_i^t A_q C_{qi})=0 .
 \end{aligned}
$$

The first equality substitutes the expression for $-A_i D_a$ in $\sum_{aij}f_{aij}\operatorname{tr}(A_j^t A_i D_a)$. The second uses skewness in $i,q$ and the fact that $K$ preserves the skew subspace.

Thus all $C_{jk}=0$. Then all $A_iD_a=0$, so $D_a=0$ by $\alpha>0$. As in [TenSlots](TenSlots.md#why-the-last-equation-follows-from-one-pairing), the joint eigenvalues solve both axis equations and the constant vector supplies the required second moment. This proof does not require $Z$ to be proportional to $Y$ on the candidate.

## The remaining scalar

For six-index tensors $H$ put

$$
 \mu(H)=\sum_{abcdef}H_{abcdef}\operatorname{tr}(G_{ab}G_{cd}G_{ef}).
$$

The one extra comparison can be written as equality of this functional with its reference value on

$$
 H_{abcdef}=f_{acf} f_{bde}. \tag{2}
$$

To see this, expand (1). The terms containing two $B$ blocks use only products of two $B$ blocks paired with $G$. The linear terms use $\sum B_i A_i=0$, which transfers by absence of $L$ below order five, and $\sum\operatorname{tr}(Z_jY_j)$. For the latter, expand $Y$ and join the two $G$ blocks on the lower layer and the common coordinate simultaneously. This uses at most ten slots. Of the terms with two $Y$ blocks the square terms transfer by $\sum A_i^t A_i=\alpha I$ and the [formula for $\sum Y_i^2$](TenSlots.md#what-ten-indices-already-provide). The remaining cross term is

$$
 -2\sum_{jk}\operatorname{tr}(Y_k A_j^t A_k Y_j)=-2\mu(H)/c^2 .
$$

In particular, at the hypothetical costs of nine cubic vertices for $B$ and ten for $G$, the remaining scalar needs at most 32 vertices. The former estimates of 38 and 34 for the other two tests no longer constrain this argument. Obtaining such formulas and the ten-index transfer is still a separate problem.

## A linear approach that fails

Could we evaluate (2) by recoupling the six coordinates in smaller pieces? The following obstruction is about a particular set of **linear constraints on the functional**. It leaves open the use of other consequences of transfer or positivity.

In the reference, average the six-coordinate kernels under cyclic rotation by two slots and the reflection reversing all six slots. This preserves $\mu$ by cyclicity of trace and $G_{ab}^t=G_{ba}$. The invariant dimension after averaging is 59. Indeed average the character on six copies of $P$ for cycle types $1^6,3^2,2^3$ with weights $1,2,3$ divided by six.

There are two natural sources of known values.

1. For any invariant four-index kernels $U,V,W'$ viewed as matrices in their last two indices, use $\operatorname{tr}(U_{ab} V_{cd} W'_{ef})$. These comparisons transfer. Act on the coordinate pair of each $G$ with the corresponding kernel, then join neighboring blocks on the intervening layer and one coordinate. There are at most $4+4+2=10$ remaining slots. Each kernel is spanned by the three metric pairings and the three cubic pairings, by the character dimension and the rank of their Gram matrix. The averaged triangle contractions span 40 directions.
2. Read the cyclic trace instead as $\operatorname{tr}(R_{bc}R_{de}R_{fa})$. Projection of any one of these three pairs onto the smaller exterior-square constituent $J$ gives zero on both sides. The reference vanishing follows from multiplicity zero above, and transfers by the same squared-norm argument. These tests span 18 directions. To check the dimension, remove the smaller skew constituent on each of the three pairs. With characters denoted by the corresponding letters, the remaining character and the trace with the pair flipped are $Q(g)=P(g)^2-J(g)$ and $T(g)=P(g^2)+J(g)$. The group average of

$$
 \frac{Q(g)^3+2Q(g^3)+3Q(g^2)T(g)}{6}
$$

is 41. The three removed pair spaces together therefore account for $59-41=18$ dimensions after averaging.

The tests overlap. Here are exact ranks of Gram matrices of the averaged kernels.

| Kernels | Rank |
|---|---:|
| Smaller skew projections | 18 |
| Triangle contractions | 40 |
| Both families together | 51 |
| Both families and (2) | **52** |
| Also $\sum_{ijk} f_{ijk} f_{ibc} f_{jde} f_{kfa}$ | 53 |

For the skew projections the script uses $3K+I$ after antisymmetrizing. Indeed the [fourth trace](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) on skew matrices gives $(3K)^2=844(3K)+845I$. The trace of $3K$ there is $-13858\dim(P)/2$, by contracting with the antisymmetrizer. Hence the eigenvalues are 845 on the smaller constituent and $-1$ on the larger one. The script finds 18 independent images using permutations of six-leg forests. The dimension calculation shows that this suffices even if arbitrary six-index invariants are allowed as inputs.

Let $H_\perp$ be the nonzero component of the averaged (2) perpendicular to the first 51 directions. The linear functional $\mu_{\rm ref}+s\langle H_\perp,-\rangle$ preserves all those constraints but changes the required value for any $s\ne0$. A negative $s$ would make the expression for (1) strictly positive. This rules out deriving (2) from just these tests. It gives no example of actual matrices violating the transfer claim.

## Reproduction

Use the [GAP Character Table Library](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/) input `data/ctomonst.tbl` as in [LocalSupport](LocalSupport.md). The file used here has SHA-256 `e625b7b299b3de01f526b86758d400b1942066e0691a4534663fc84fd919231f`. With that file in the working directory, run `python3 -B /path/to/Classical/AxisMoments/six_indices.py`. The [script](six_indices.py) uses the existing [closed-graph evaluator](independent_hexagon.py) with cubic scaled by $\sqrt3$. Modular arithmetic selects candidate witnesses only. The five displayed ranks are recomputed by exact integer elimination.

[Licenses and reuse](../../LICENSING.md)
