# Check of the eleven-slot commutator argument

The proof works under the definition of [eleven-slot transfer](AxisConstruction.md). One can avoid identifying the lower block with a contraction on any particular wire. The only reference multiplicities required below are that the last layer $L$ is irreducible, occurs once in the axis functions $W$, and has $P$ once in $\operatorname{Sym}^2 L$.

Write $X_i$ for multiplication by the $i$th primary coordinate on the orbit. Use the [degree-layer embedding](AxisConstruction.md), with $W=W_4\oplus L$, $Q$ projection onto $L$, $Y_i=QX_iQ$ and $A_i=(1-Q)X_iQ$. All reference spaces here are real. Let

```math
S_a=\sum_{ij}f_{ija} A_i^* A_j,\qquad
\mathcal Y v=(Y_i v)_i,\qquad Rv=(X_i v)_i .
```

View $\mathcal Y:L\to P\otimes W$ as supported on the last output layer. The coordinate $a$ of $S$ is self-adjoint by symmetry of $f$. The reference has $S_a=cY_a$ by the stated multiplicity whenever $Y\ne0$.

## The scalar is positive

In the reference $\sum f_{ija}X_iX_j=bX_a$ because the coordinates act pointwise on centered axes satisfying $x*x=bx$. Taking the last block and pairing with $Y_a$ gives

```math
 c\|\mathcal Y\|^2
 =\operatorname{tr}\mathcal Y^*
       \left(bI-\sum_i F_i\otimes X_i\right)\mathcal Y .
```

The operator in parentheses acts pointwise as $bI-F_x$. Its kernel is exactly the radial copy $R(W)$, by the [primary axis spectrum](../Notes/GlobalGeometry.md#5-the-orbit-moments-now-follow). Its smallest positive eigenvalue is $35/24$. Equality to zero would force $\mathcal Y(L)$ into $R(W)$. The unique copy of $L$ there is $R(L)$, which has nonzero lower component. Indeed $A=0$ would make $W_4$ stable under every coordinate by self-adjointness, contrary to $W_5\ne W_4$. This proves $c>0$ for $Y\ne0$.

An independent numerical bound is available. Let $\ell=\dim L$ and let $q$ denote the nine-entry row orthogonal to $1,p,p^2,p^3,p^4,r,pr,p^2r$, normalized to one on the diagonal. These tests span the stabilizer-fixed part of $W_4$, so the integral kernel of $Q$ in the probability normalization is $\ell q$. From the [suborbit data](HexagonReview.md) one gets

```math
 \gamma=\frac{\|\mathcal Y\|^2}{\ell}
 =\ell\,\mathbb E\big[q^2(p/1024-1/192)\big]
 =\frac{49}{384},\qquad n-\gamma=\frac{15}{128}.
```

Here the kernel expression follows by expanding $\sum_i\operatorname{tr}(QX_iQX_i)$ in the point basis. Also $R^*R=nI$ and $R^*\mathcal Y$ is $\gamma$ times the inclusion of $L$ in $W$, by equivariance, multiplicity one and its trace on the last layer. The radial projection is $RR^*/n$. Hence $c\ge(35/24)(1-\gamma/n)=525/752$. The [exact check](top_scalar.py) verifies the character multiplicity and the numerical inputs. No numerical bound is needed for the transfer step.

## The widths

Each block is viewed as a tensor with its coordinate indices open. The last layer uses five slots and a lower layer uses $m\le4$. Transfer respects simultaneous joining of several wires. Realize $S_a$ by first joining $f$ on one coordinate of $A_j$, leaving $m+5+2\le11$ slots, then joining $A_i^*$ on the lower layer and the index $i$ together. Therefore $S_a=cY_a$ transfers.

Commutators with at least one lower exterior layer transfer directly since they leave at most $4+5+2=11$ slots. The identity $\sum_iX_i^2=nI$ joins the coordinate and middle layer at the same time. For $\sum f_{ija}X_iX_j=bX_a$, all blocks except the last-to-last one can first keep both coordinates open. The last block from a lower middle layer is exactly $S_a$ above. The remaining product is

```math
 \sum_{ij}f_{aij}Y_iY_j
 =\frac1c\sum_{ijpq} f_{aij} f_{ipq} A_p^* A_q Y_j.
```

Form $A_qY_j$ on each lower output layer, leaving at most eleven slots. Act on $q,j$ by the four-slot tensor $\sum_i f_{aij}f_{ipq}$, replacing them by $a,p$ without increasing the width. Join $A_p^*$ on both $p$ and the lower layer. This leaves eleven slots and proves transfer of the ordered quadratic equation. The argument has used no candidate commutation of the last blocks.

## Closing the last block

Now work entirely on the candidate, with $C_{jk}=[X_j,X_k]$ supported on $L$. Commuting the radial and quadratic equations with $X_k$ and taking upper-right blocks gives

```math
 \sum_j A_j C_{jk}=0,\qquad
 \sum_{ij} f_{ija}A_i C_{jk}=0 .
```

Terms with the commutator on the left have zero upper row. Left-multiply the second equation by $A_a^*$ and sum over $a$ to get $\sum_j S_j C_{jk}=0$, hence $\sum_jY_j C_{jk}=0$. Together these say $\sum_j X_j C_{jk}=0$. Taking adjoints gives $\sum_j C_{jk}X_j=0$ too. Thus for each $k$,

```math
 \sum_j\|C_{jk}\|_F^2
 =-\sum_j\operatorname{tr}\big((X_jX_k-X_kX_j)C_{jk}\big)=0
```

by cyclicity. Positivity proves commutativity. The use of twelve-slot operators in this final calculation is legitimate because no comparison with the reference remains. This argument assumes the eleven-slot transfer itself.
