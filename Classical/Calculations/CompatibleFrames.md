# Joining any two cubic-zero frames

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument, December 15. Use the [real positive table hypotheses](../OneDirection/README.md), $j=\omega/2$ and the primary space $P=j^\perp$. Say a frame is cubic-zero if $(xy,z)=0$ for all vectors in its span. Multiplication and traces below use the full algebra.

**Given any two ordered primary cubic-zero orthonormal 24-frames, there is a third frame perpendicular to both, whose union with either one spans a cubic-zero space.** Two explicit quarter-circle motions join the original frames. The motions need not decrease the commutator norms.

This uses an idea from the last section of [CycleReview](CycleReview.md). A direct Hessian argument here treats the cubic equation too. There is no smoothness assumption on the set of frames.

## 1. A large negative space for every direction

For a primary unit $u$ write $X=L_u$, $M_k=\operatorname{tr}X^k$. The [full traces](../Reconstruction/Recovery.md) and the [bound on squares](Half.md) give
$$
 M_1=0,\qquad M_2=4620,\qquad M_4=216(\|u^2\|^2-1/3)+228\le3612 .
$$
For any nonzero traceless symmetric matrix put $N=\#\{\lambda<0\}$ with multiplicity and let $s$ be the fraction of the second moment on negative eigenvalues. The sum $p$ of the positive eigenvalues equals the absolute sum of the negative ones. Thus $p^2\le N s M_2$. Cauchy on the negative side and Hölder on the positive side give
$$
 M_4\ge \frac{(s M_2)^2}{N}+\frac{((1-s) M_2)^3}{p^2},\qquad
 N\ge\left(3s-3+\frac{1}{s}\right)\frac{M_2^2}{M_4}
 \ge (2\sqrt3-3)\frac{M_2^2}{M_4}.
$$
In our case this gives at least **2,743 strictly negative eigenvalues**, and the same bound on the positive side by negating $u$. Only the final numerical application is specific to this algebra.

## 2. Extending given vectors

Let $W\subset P$ have dimension $m\le71$. It need not be cubic-zero. Set
$$
 H=(\mathbb Rj+W+\operatorname{span}\{xy:x,y\in W\})^\perp .
$$
The codimension of $H$ is at most $1+m+\binom{m+1}2$. On its unit sphere minimize
$$
 B(z)=\|w\|^2+f(z)^2,\qquad w=\operatorname{proj}_W z^2,\qquad f(z)=(z^2,z).
$$
Suppose the minimum is positive. Then $u=w+3 f(z)z$ is a nonzero primary vector. For $h\in H\cap z^\perp$ the second derivative along the sphere is
$$
 4(L_u h,h)+8\|\operatorname{proj}_W(zh)\|^2+18(z^2,h)^2
 -\left(4\|w\|^2+6f(z)^2\right)\|h\|^2 .
$$
Inside the negative subspace of $L_u$ impose the conditions $h\in H$, $h\perp z$, $\operatorname{proj}_W(zh)=0$ and $(z^2,h)=0$. These cost at most
$$
 \binom{m+1}2+2m+3\le2701
$$
dimensions. The remaining nonzero variation has strictly negative second derivative, a contradiction.

At a zero of $B$, $z$ is a primary unit orthogonal to $W$ and every cubic entry on $W+\mathbb Rz$ involving $z$ vanishes. There is slack to impose 41 additional linear orthogonality conditions even at $m=71$.

## 3. The connection and what it buys

Start with the joint span of the two given frames. It has dimension at most 48. Apply §2 successively, adjoining one new vector at a time through dimension at most 71 before the last choice. This gives the third frame $Z$. All entries involving a vector of $Z$ vanish even with any mixture of original inputs. The arc from $X$ to $Z$ is the list
$$
 x_i\cos t+z_i\sin t,\qquad 0\le t\le\pi/2 .
$$
It stays orthonormal and cubic-zero. Use the reverse arc for the other frame. The search space is nonempty, compact and path connected. Starting instead with a prescribed primary cubic-zero direction gives a 24-frame containing it.

The [stronger topological cancellations](Frame.md) are unnecessary here. They have not been shown to persist along these paths. The two arcs can have an energy barrier.

**Further test.** On a global minimizing plane, evaluate the total gap along each of these arcs. The [supplementary review](BridgeFrameReview.md) investigates what the freedom to choose the third frame implies for stationarity even when the cubic equations are singular. The open step is to force the minimum itself to vanish.
