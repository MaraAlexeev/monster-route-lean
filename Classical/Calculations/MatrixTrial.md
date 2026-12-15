# A controlled example at the target rank

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation, December 15. This tests the **ordinary** 47-plane problem from [GapOperator](GapOperator.md) in the known reference algebra. The 24-plane problem has an additional cubic constraint and a different rank. [GapPI](GapPI.md) supplies the matrix lower bound, a true positive local minimum one rank lower, and the transverse formula.

**Result for review.** In the 300-dimensional matrix subalgebra the minimum at primary rank 47 is in the interval
$$
 2256/23\ \le D_{\min}\ <98.334 .
$$
The previous trial gave 100. The new trial has an orientation in which *every* variation out of the matrix subalgebra has strictly positive second variation with its matrix projection held fixed. It is not proved to be a minimum with respect to variations inside that algebra.

A more general orientation argument below gives an explicit sufficient condition on a matrix minimizer that would prove a positive local minimum on the full Grassmannian. A perfectly balanced matrix minimizer would meet this condition.

## Conventions and a bound for any minimizer

Adjoin the algebra unit to the primary space of dimension 47. Use **Frobenius orthonormal** symmetric matrices $X_1,\ldots,X_{48}$ spanning this enlarged plane, with $X_1=I/\sqrt{24}$. In [GapPI](GapPI.md) the matrices $A_i$ are $\sqrt2 X_i$. Write
$$
 P=\sum X_i\otimes X_i,\quad P^\Gamma_{ab,cd}=P_{ad,cb},\quad
 R=\sum X_i^2,\quad E=R-2I,\quad C_{ab,cd}=\delta_{ab}\delta_{cd}-\delta_{ad}\delta_{bc}.
$$
Here all squares of matrices mean ordinary composition. The energy identity is
$$
 D=96+2\|E\|_F^2+\|P-P^\Gamma\|_F^2,\quad
 \epsilon=D-\frac{2256}{23}=2\|E\|_F^2+\|H\|_F^2,\quad H=P-P^\Gamma+C/23.
$$
The sign follows from $(P-P^\Gamma,C)=-48$. Define $M$ as the compression to the primary 47-plane of the matrix gap operator
$$
 G_P X=2(XR+RX)-4\sum_i X_i X X_i .
$$
This kills the identity. For a unit Frobenius traceless $X$ in the plane,
$$
 \tfrac14(X,G_P X)_F=1+1/23+(E,X^2)_F+(H,X\otimes X).
$$
Indeed the sandwich term on the right of the operator formula is the action of $P^\Gamma$ on symmetric inputs. Since $H^\Gamma=-H$, the last tensor can be replaced by its anti-invariant part of squared norm $(1-\operatorname{tr}X^4)/2$. Also $\|X^2-I/24\|_F^2=\operatorname{tr}X^4-1/24$. Weighted Cauchy gives
$$
 m:=\lambda_{\max}(M)\le 4(24/23+\sqrt{23\epsilon/48}).
$$
In particular any matrix minimizer has $m<5.56$ using the trial bound below. This bound alone does not control the smallest eigenvalue of $R$ closely enough.

## Choosing an orientation without enumerating Leech lines

Let $r_-,r_+$ be the smallest and largest eigenvalues of $R$. For a random unit vector $u\in\mathbb R^{24}$ put $p=\|P(uu^t)\|_F^2$. With $Z=P(uu^t)$, differentiation on the sphere gives
$$
 \Delta p=4+8u^tRu-104p,\qquad
 |\nabla p|^2=16(\|Zu\|^2-p^2)\le8p(1-p).
$$
Indeed $\sum \operatorname{tr}(X_i)X_i=I$, and in a basis beginning with $u$, the off-diagonal entries of the first row count twice in $\|Z\|_F^2=p$. Integration of $\Delta p^{k+1}$ for integers $k\ge0$ gives
$$
 \mathbb E p^{k+1}\le
 \frac{4+8r_++8k}{104+8k}\mathbb E p^k .
$$
For $r_+\le2.063$, the 40th moment divided by $(4/5)^{40}$ and multiplied by 98,280 is below 0.864. Thus by a union bound there is a single common coordinate rotation for which **all** reference momentum directions have $p<4/5$. No independence among them is needed.

The quadratic coefficient in the normal graph toward a momentum of direction $u$, with unit velocity on the 47 slots, is
$$
 8(u^tRu-p)-s^t M s-4\big(\|Au\|^2-(u^tAu)^2\big),\qquad A=\sum_{i\ge2} s_i \sqrt2 X_i.
$$
The last difference of squares is at most one. This follows directly by expansion as in [GapPI](GapPI.md), retaining the nonconstant $R$ and $M$. Hence a strict lower bound is $8(r_--4/5)-m-4$.

On the twisted copies, put $b=48/256+2/16+r_+/2$. The sum of squares of the restricted actions is bounded by $bI$. In the variation formula the crossed action sum costs at most $b$, the product blocks cost at most $1/4+2r_+$ and the gap operator before compression is at least $8r_--b$. The lower margin there is
$$
 8r_--2b-1/4-2r_+-m.
$$
Different copies decouple. Whenever $r_+\le2.063$ and both margins are positive, one therefore gets a strictly positive normal graph variation after rotation. For example $r_-=r_+=2$ and $m<5.56$ suffice. A **matrix local minimizer** with those positive margins would be a full local minimizer by the graph argument in [GapPI](GapPI.md). This is a conditional statement.

## Certificate for the upper bound and the transverse margins

The [script](matrix_trial.py) uses NumPy to suggest 47 real matrices. A signed conference matrix over the field with 49 elements supplies the seed, two rows are deleted and a rank-two correction is applied. Near the resulting rank-one projectors, a short numerical descent finds the list. No convergence claim enters the test. Starting from any such list, the verification works as follows.

Round symmetric entries to multiples of $2^{-23}$ and adjoin $I/\sqrt{24}$. Let $V$ have these 48 columns in Frobenius coordinates and $Q=VV^t$. Exact integer and rational arithmetic checks
$$
 \|V^tV-I\|_F<\eta=10^{-5}.
$$
Thus the plane has dimension 48 and contains the unit. Its true orthogonal projector $P$ satisfies $\|P-Q\|_F<\eta$ by the singular values. For the partial trace of $Q$, the distance $a$ from $2I$ is less than 0.062. For $c=\|Q-Q^\Gamma\|_F$ one has $c<2$. The corresponding norm errors are bounded by $5\eta$ and $2\eta$. Applying the formula for $D$ gives
$$
 D\le96+2(a^2+10\eta+25\eta^2)+c^2+8\eta+4\eta^2<98.334 .
$$
The computed upper bound was about 98.333505. In particular $\|E\|_F<0.063$.

For the 47 rounded columns $V'$ the script forms $N=(V')^t G_Q V'$ using the same linear formula for $G$. It verifies $\operatorname{tr}((N-4.2I)^4)<0.6^4$ exactly. Thus the largest eigenvalue is below 4.8. Since $G_Q I=0$ and the smallest squared singular value of $V$ exceeds $1-\eta$, its compression to the true plane has top eigenvalue below $4.8/(1-\eta)$. Also $\|G_P-G_Q\|_{\mathrm{op}}\le24\eta$ by partial trace and the sandwich formula. Hence $m<4.81$ for the actual plane. The margins above are positive.

The script uses fixed-width integers only within explicitly bounded dot products, and Python integers for the larger fourth-power test. Run with NumPy and one BLAS thread. Different numerical libraries may propose different lists. The final checks certify each actual list separately.

**What remains.** The numerical plane is a competitor. There is no identification of its exact stationary point. Minimizing within the matrices could change the bounds on $R$ or $M$. A useful next step would bound $8(2-r_-)+m$ by less than 5.6 at a matrix minimizer while controlling $r_+$, or replace the moment estimate with one for $p-u^t E u$. The reference example tests descent strategies. It gives no evidence that an arbitrary table already contains the matrix algebra.
