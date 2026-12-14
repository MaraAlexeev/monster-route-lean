# Two energy insertions in the signed paths

Assume the [primary trace identities](../../../Notes/Local-algebra-next.md). This evaluates the last [shared path constraint](../../Averages/Reviewer2.md#the-two-other-proposals) with both free weights equal to $X=F_x$. It needs no assumption on the transverse sums of squares.

Include block zero, spanned by $x/\sqrt n$, with $d_0=1$, $r_0=a$, $x*x=ax$ and $n=(x,x)$. Write $W_{ijk}$ for the ordered block masses including this line. Thus $W_{0jk}=\delta_{jk}d_jr_j^2/n$. Put
$$
(U,H,H_2)_{ij}=\sum_k W_{ijk}(1,r_k,r_k^2).
$$
For $b=r_i$, $c=r_j$, $e=\delta_{ij}d_i$ and $g(t)=185t^2/9+10(at+t^2)/3$, the desired entry is
$$
\begin{aligned}
T_{ij}&=\sum_{u\in i,v\in j}\operatorname{tr}(X F_{u*v} X F_u F_v)\\
&=\tfrac{178}{3}H_2+\left(\tfrac{23}{3}(b+c)-22a\right)H\\
&\quad+\left(\tfrac{101}{3}bc+4a(b+c)-18(b^2+c^2)+\tfrac{10}{3}n\right)U\\
&\quad+\tfrac{185}{9}(2b^2+ab)e
 +\delta_{i0}d_jg(c)+\delta_{j0}d_i g(b).
\end{aligned}
$$
**The second weighted total survives** with coefficient $178/3$. For transverse $i,j$ both terms involving $g$ disappear.

## Expansion

Expand $u*v=\sum_l f_{uvl}v_l$ in an orthonormal eigenbasis and set $s$ equal to the eigenvalue of $v_l$. Apply the fifth trace in order $(x,v_l,x,u,v)$. The repeated $x$ kills its alternating remainder. For each of the three tree families the cyclic sum is the following multiplier times $f_{uvl}$, before including the outer $f_{uvl}$.

| Tree coefficient | Multiplier |
|---|---|
| $89/3$ | $2s^2+s(b+c)+bc$ |
| $4$ | $b^2+c^2+a(b+c)+bc$ |
| $-22$ | $b^2+c^2+s(b+c)+as$ |

Each $x$ acts diagonally or pairs with another $x$ to give $ax$. After summation, the adjacent metric terms before multiplication by $185/9$ give $(2b^2+ab)e+\delta_{i0}d_j c^2+\delta_{j0}d_i b^2$. The nonadjacent terms before multiplication by $10/3$ give $nU+\delta_{i0}d_j(ac+c^2)+\delta_{j0}d_i(ab+b^2)$.

## Checks

[The rational checker](double.py) evaluates the fifteen trees and ten metric terms directly on two small symmetric cubics, testing the expansion without assuming those cubics obey the trace laws. It also checks the [saved array](../array/final1.py) by closing an entire free block. In indices, summing first over $v,v_l$ with $u$ fixed leaves
$$
\sum_{w,t} r_w f_{uwt}\operatorname{tr}(F_u F_w X F_t)
$$
over basis vectors $w,t$. The fourth trace therefore requires
$$
\sum_j T_{ij}=\sum_j r_j\left[\tfrac{496}3(r_j U_{ij}+H_{ij})-116bU_{ij}\right]
+\tfrac{965}9d_i b(b+a)+\delta_{i0}\tfrac{40}3 n\tfrac{13858}3 .
$$
All fifteen sums agree. In the radial column $T_{i0}=(b/n)\sum_{j,k}r_j r_k^2 W_{ijk}$, in particular $T_{00}=(a/n^2)\operatorname{tr}X^5$. All radial entries agree separately. Run `python3 -B Classical/Tests/BlockTests/path/double.py` from the project root.
