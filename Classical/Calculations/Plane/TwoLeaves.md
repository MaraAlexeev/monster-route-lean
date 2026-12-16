# Three extra lines still allow six halfway points

*AI-generated classical argument for independent review · [Research plan](../../Papers/Flag.md#proposed-research-plan) · [Exact checks](two_leaves.py)*

Draw four points $A,B,C,D$ in general position and their six joining lines. Erase the switch at $D$ but keep all the line switches. We can give the remaining **nine** switches all the required commutations and braids, close every straight walk on $ABC$ after six steps, and still have six different halfway points.

In particular the two extra lines $AD$ and $CD$ can coexist in this example. To test two neighboring triangles, the decisive addition is the **point** $D$, which commutes with all of $ABC$ and braids with both those lines. This partial diagram has nine switches, just as the two-triangle diagram does. The partial diagram has $BD$ in place of $D$ and contains only one triangle.

## Three lines at once

Use the [order-six example](Antipode.md#two-ways-to-get-the-wrong-answer) over

$$
R=\mathbb F_4[\varepsilon]/(\varepsilon^2),\qquad
\omega^2+\omega+1=0,\qquad \alpha=1+\varepsilon,\qquad
\lambda=\omega\alpha.
$$

Matrices are taken up to multiplication by a scalar unit. Number the hexagon $A,AB,B,BC,C,CA$ by $0,\dots,5$. For $1\le i\le5$ take $s_i$ to be the swap of coordinates $i$ and $i+1$. Let $s_0$ be the identity off coordinates 1 and 6, with block

$$
\begin{pmatrix}0&\lambda\\ \lambda^{-1}&0\end{pmatrix}.
$$

The swaps satisfy all the hexagon rules. Near either end we can remove the weights by a diagonal change of basis on the three coordinates involved. The product of $s_0$ with the ordinary end swap has diagonal entries $\lambda,\lambda^{-1}$ in the two end places. It has order six. Its permutation conjugates generate the sum-zero exponents modulo six, and passing to projective matrices identifies precisely the common shifts. Thus the [six-cut graph](Antipode.md#why-there-are-six-directions) has the straight rule and all six-step returns. The halfway points along axes $i,j$ differ by $3(e_i-e_j)$, nonzero for $i\ne j$. In particular the fourth power survives.

Write $\mathbf 1$ for the all-ones column. Take $D_i$ diagonal with its first $i$ entries $\lambda$ and the remaining entries 1. Set

$$
z_i=I+\alpha u_i v_i,\qquad
u_i=D_i\mathbf 1,\qquad v_i=\mathbf 1^tD_i^{-1}.
$$

This is an involution since $v_i u_i=6=0$. It touches only $s_i$. Indeed, in the basis given by $D_i$ all other switches become ordinary swaps, and $z_i$ becomes $I+\alpha J$ with $J$ the all-ones matrix. The remaining switch is a weighted swap with weights $\lambda,\lambda^{-1}$. Its difference $E$ from the identity satisfies $E^2=0$. For $F=\alpha J$, direct multiplication gives $EFE=E$ and $FEF=F$ because

$$
\alpha(1+\lambda)(1+\lambda^{-1})=1.
$$

These identities give the braid between $I+E$ and $I+F$.

**The reason three extra lines work is parity.** If $i<j$ are even, the last two products below vanish in characteristic two.

$$
v_i u_j=(6-j+i)+(j-i)\lambda=0,\qquad
v_j u_i=(6-j+i)+(j-i)\lambda^{-1}=0.
$$

Hence $z_i$ and $z_j$ commute. Use $z_0,z_2,z_4$ for $AD,BD,CD$. They are distinct since each braids with a different hexagon switch. Their matrices have all off-diagonal entries nonzero, distinguishing them from the swaps.

## Why this example stops at the missing point

In this particular projective representation **only the identity commutes with the whole triangle**. Suppose an invertible matrix $T$ commutes projectively with a switch $s$, so $Ts=c\,sT$ for some unit $c$. In the four untouched rows and four untouched columns this says $T_{ij}=cT_{ij}$. At least one such entry is a unit. Otherwise reducing modulo $\varepsilon$ would send a four-dimensional coordinate space into a two-dimensional space, contrary to invertibility. Thus $c=1$.

Commuting with the ordinary swaps now gives $T=aI+bJ$, with $a$ a unit by invertibility. Commuting with $s_0$ forces $(1-\lambda)b=0$, so $b=0$. This excludes $D$ in these matrices. It leaves open whether the two-triangle relations force a common halfway point in an arbitrary group.

The same argument also gives uniqueness of the attached switch at 0 here. Up to scaling, any candidate has the form $I+bJ$. A projective braid with $s_0$ is an ordinary braid since both sides fix $e_2-e_3$. Writing $F=bJ$ above, the braid gives

$$
(1+b(1+\lambda)(1+\lambda^{-1}))(E+F)=0.
$$

Apply this equation to $e_1+e_2$, annihilated by $F$ and sent by $E$ to a vector with a unit entry. This forces $b=\alpha$. Changing the basis by $D_i$ gives the result for every other attachment as well.

Run `python3 -B two_leaves.py` to check all 36 pairs, all twelve orientations and starting points of the triangle words, the transfer order and the possible matrices commuting with the five path switches.
