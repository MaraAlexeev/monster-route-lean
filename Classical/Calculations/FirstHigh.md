# The first high Kac label cannot occur at index seventeen

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for review, 15 December. Use the assumptions and notation of [CoupledRows](CoupledRows.md). The exact example at the end of [ZeroReview](ZeroReview.md) uses one additional state with label 20 in $A$. **It cannot occur.** The obstruction uses the square of that state. This eliminates that example and any other occurrence of label 20 at index 17, even with greater multiplicity. It does not rule out index 17.

## 1. One use of the two-channel rule

Let $17\le n\le19$ in the discrete calculation of [TriAudit](TriAudit.md). Suppose the space $A_{n+3}$ is nonzero. Write $c=9(n-3)(n+4)/(5(n-1)(n+2))$ for the charge of $r$. The energy of $r$ on this space is
$$
 t=\frac{3((n+3)^2-1)}{4(n-1)(n+2)}=\frac{3(n+4)}{4(n-1)} .
$$
Let $R$ be the auxiliary stress of minimal index $j=n+1$ from the smaller positive root. As in CoupledRows it is $\alpha p+\beta r+\gamma m_y$ with $\beta=(n-1)/(3(n+1))$. Every unit $u\in A_{n+3}$ has Kac number $j+2$ for $R$, the label $(2,1)$. The product of two such labels allows only $(1,1),(3,1)$. Thus on $u^2$ the only possible $R$ energies are
$$
                 0,\quad 2,\quad 1+2/j .
$$
A level-one descendant over ambient weight one is absent. We may subtract $2e$ since $R$ kills it. Write $b=c(u,u)=u^2-2e$. This is in $\ker L_p\cap\ker L_e$.

For every transverse unit eigenvector $w$ in $Y$, $c(s,w)$ has $R$ energy of Kac number $|j-a|$ as in CoupledRows §1. This cannot equal $2j+3$ on the allowed interval, or 1 since $a\le n-2$ after the row pruning. Nor can the energy be two since $w$ is in $X$ and $R\perp e$. Hence
$$
      0=(b,c(s,w))\quad\Longrightarrow\quad (A_b y,w)=0,
$$
since $(b,m_w)=0$. Thus $A_b y$ is proportional to $y$.

## 2. Removing the $r$ part

Write $b=\lambda r+b_0$ for $\lambda=2t/c$, so $b_0\perp r$. Then $A_{b_0}y=0$. Indeed the $y$ coefficient is $(b_0,c_y)=0$ by the known expression for $c_y$. Consequently $m_y b_0=0$ by the identity $m_y a=m_{A_a y}$ for $a$ of $p$ energy zero in $C$. We have $R b_0=\beta r b_0$.

The three-space spanned by $p,r,m_y$ is invariant under multiplication by $R$ by the products in CoupledRows §2. Thus the orthogonal projection $b_0$ of $b$ to its complement has the same spectral restriction. Therefore
$$
 (1+2/j)(R b_0,b_0)\le\|R b_0\|^2
 =\beta^2\|r b_0\|^2\le 2\beta(R b_0,b_0).
$$
Here $0\le L_r\le2$ and $2\beta<1$. This forces $r b_0=0$. It is important to project off the three-space first.

## 3. Stationarity and a forbidden small stress

Thus $A_b$ commutes with $A_r$ and preserves $A$ and $A_{n+3}$. This holds for every choice of unit $u$ on this space. Maximize the quartic $\|b\|^2$ there. Its gradient is $4A_b u$ by invariance, so the maximizer is stationary in all of $X$. By [the stationary square identity](../AxisMoments/FourPeaks.md), $b^2=4\|b\|^2 b/3$. Comparing $r$ coefficients gives $4\|b\|^2/3=2\lambda$, since $r b_0=0$. Thus $b/\lambda$ is a stress containing $r$ as an orthogonal summand. Its complement has charge
$$
 \frac{3}{\lambda}-c=\frac{9(n-3)(n-6)}{5(n-1)(n+2)} .
$$
The total charge $3/\lambda$ also follows by pairing $b/\lambda$ against $\omega$, since $(b,\omega)=3/2$.

For $n=17,18,19$ the three charges are respectively $693/760,81/85,104/105$. None equals $1-6/(m(m+1))$ for integral $m\ge3$. This contradicts unitarity. As a control the same expression at $n=13$ gives $7/10$, precisely the extra stress of [OtherRows](OtherRows.md). No similar exclusion follows by this calculation for $n\ge20$ because the charge then exceeds one.

The next label $k=n+4$ also has small Kac coordinates. The same two-channel argument does not apply since this time the self-product can have a small nonzero $R$ energy.
