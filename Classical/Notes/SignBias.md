# A fifth-trace test for the smaller mean

[Rank gap](SignRank.md) · [Exact check](check_sign_bias.py) · [Overview](../FirstGap.md)

**13 December 2026 · AI-generated classical argument for review**

In the second alternative of the [rank bound](SignRank.md) the estimate $t<0.016$ improves to $t<1/120$. This further separates it from the Ising value $1/\sqrt{564}$. We have no proof that this smaller mean has to vanish.

## The extra identity

Keep the notation of [the variance estimate](SignRank.md#2-the-variance-on-the-negative-space). Write $B_0=A/2$, $L=899-B_0$ and $M=K(Q)-B_0Q$, supported on $D$. For any symmetric matrix $X$ let $m(X)$ be the vector satisfying $(m(X),a)=\operatorname{tr}(XF_a)$. Then $m(M)=Ls$ since $K(F_a)=899F_a$. We claim

$$
22(s*s)+98Ms=(8383488-250r/3)s.
$$

Sum the [fifth trace](Local-algebra-next.md#the-equations-on-the-traceless-space) in the order $w,w,z,a,z$, with $w,z$ summed independently over an orthonormal basis of $W$ and $a$ arbitrary in $D$. The alternating ambiguity vanishes. Here are the contributions, each read as a vector paired with $a$.

On the matrix side the sum is the contraction of $\sum_z F_z K(Q) F_z$. Its $D$ block is $B_0 M$ by parity. Its $W$ block equals the restriction of $K(M)=K^2(Q)-B_0 K(Q)$, since only odd slices contribute there. The fourth trace on symmetric matrices gives

$$
K^2(Q)=\tfrac{148}3 K(Q)+\tfrac{1085}9 Q+
 \tfrac{965}9 rI+\tfrac{496}3 F_s.
$$

Thus the matrix side is $(c_0+B_0 L)s+(496/3)Ms$, where $c_0=(148/3-B_0)B_0+(1085+965r)/9$. Here $m(QF_s Q)=Ms$ follows by summing $(s,w*z)(a,w*z)$ over the two odd bases.

For the three cyclic tree sums, the two with coefficients $89/3$ and $4$ each give $2Ms+2B_0s+Ls$. The one with coefficient $-22$ gives $4B_0s+s*s$. To check this, when $a$ is the middle leaf, the two outer products give $s*s$ for equal-label pairs or $m(M)$ for cross pairs. When the middle leaf is odd, its label agrees with the partner of $a$ or differs, giving $Ms$ or $B_0s$ respectively. The metric terms contribute $(215/9)(r+2)s$. Equating the two expressions proves the identity.

## A rational exclusion

For $s\ne0$, pair with $u=s/\|s\|$. Since $(u,Mu)=\operatorname{tr}(QU^2)$, divide by $r\|s\|$ to obtain

$$
22p+98(g+v)=8383488/r-250/3 .
$$

Use $p\le3.874t$ to bound $v$ below in equation (7) of [the rank argument](SignRank.md#4-small-mean-squares). The [script](check_sign_bias.py) partitions the integer interval from 97,328 to 98,491 into successive blocks of at most 32 integers. It partitions the remaining test range into the intervals $[i/2400,(i+1)/2400]$ for $20\le i\le38$. These cover $1/120\le t<0.016$.

In a box $[r_0,r_1]\times[t_0,t_1]$, evaluate the lower bound for $v$ at the upper endpoints, where it is smallest. It stays positive. Since $z$ in (7) decreases in both variables, use $\max(0,z(r_1,t_1),-z(r_0,t_0))$ as a lower bound on $|z|$. Use the lower endpoints for the remaining positive factors on the right and to maximize the left side. In all 703 boxes the right side exceeds the left by more than three. This proves the exclusion. The argument uses no classification of involutions.
