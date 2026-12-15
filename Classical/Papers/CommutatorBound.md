# A sharp commutator inequality and its equality space

**Classical research draft · 15 December 2026 · AI-generated for expert review**

## Abstract

In a positive definite real commutative algebra with the Griess trace data specified below, let $Z$ be a nonzero element of the linear span of commutators of multiplication operators. The Hilbert–Schmidt norm of $L_yZ$ is at least $\|y\|\|Z\|/\sqrt{141}$. We prove that equality in a nontrivial direction yields a proper subalgebra with its own identity and hence three nonzero orthogonal stresses. The proof of closure comes from a quadratic identity suggested by the action of weight two on weight three. The identity itself uses only the four trace laws. The bound is sharp in the reference algebra. Attainment in an arbitrary admissible table remains open.

## Setting

Let $B$ be a real commutative algebra of dimension $196884$ with positive invariant inner product and unit $j=\omega/2$ of squared norm three. Write $L_x y=xy$, $P=j^\perp$ and $x*y$ for the projection of $xy$ to $P$. We assume the [four mixed primary trace laws](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) for the projected multiplication operators. We use [their consequences](../Reconstruction/Foundations.md), including Norton's inequality $(x^2,y^2)\ge\|xy\|^2$, the repeated-input fifth trace and the cubic bound $(x^2,x)\le4$ at unit vectors. A stress is a vector $e$ with $e^2=2e$. Its charge is $2\|e\|^2$.

Use the Hilbert–Schmidt metric on operators. Put $\mathcal L=\operatorname{span}\{[L_x,L_y]\}$ and let $\Pi$ project the skew operators on $P$ orthogonally onto $\mathcal L$. These commutators kill $j$. Define

$$
 W_x v=[L_x,L_v]/\sqrt{564},\qquad
 T_x Z=\frac{141}{26}\Pi(F_xZ+ZF_x)
$$

for $x\in P$, where $F_x v=x*v$ on $P$. Extend by $T_j=3I$ and $W_j=0$. We use the [two projection identities and their normalizations](../Calculations/GlobalSeven.md) and the [transport identity](SingularSquares.md). These algebraic reductions are the substantive input to the argument.

**Theorem 1.** For any nonzero $Z$ in the span $\mathcal L$ of the commutators and any $y$ in the full algebra, the [two identities in (2)](../Calculations/UniformMean.md) imply
$$
        141\|L_yZ\|^2\ \ge\ \|y\|^2\|Z\|^2 .                         \tag{1}
$$
Here matrices have the Hilbert–Schmidt norm. Equality at any **nonzero** $y$ implies that the total stress splits into at least three nonzero orthogonal pieces. In fact, for each $Z$ the equality space is exactly the primary part of a proper unital subalgebra, allowing the zero algebra if the equality space is zero. Its unit in the nonzero case differs from the ambient unit.

This leads from a vanishing condition on commutators to a different criterion involving a sharp **positive** minimum. We have no proof of attainment for every table. The constant is attained in the known example.

## 1. The equality condition

Normalize $\|Z\|=1$. Put $b=\|L_yZ\|^2$, $m=\|W_y^*Z\|^2$, $E=(L_yZL_y,Z)$ and $t=(y,j)/3$. In [UniformMean, (2)](../Calculations/UniformMean.md) the quantity $D$ equals $2b$. Adding five times the first equation to seventeen times the second and completing the square gives
$$
 141 b=\|y\|^2+\frac{1215}{108}t^2+
 \frac43\|T_yZ+\tfrac{27}4tZ\|^2+
 \frac{17\cdot564(b-E)-288m}{108}.
$$

Put $w=W_y^* Z=-\sqrt{564} Zy$. Then $w$ is primary, $\|L_w\|^2=4620m$ and $(L_w,[L_y,Z])=\sqrt{564}m$. Cauchy gives $2(b-E)\ge564m/4620$. Thus the last numerator is nonnegative and vanishes just when $[L_y,Z]=0$, which also implies $Zy=0$ by acting on $j$. See [the independent calculation](../Calculations/MeanAudit.md) for this proof of (1) and its equality test.

Write
$$
 \mathcal C_Z=\{y:[L_y,Z]=0,\ T_yZ=0\}.
$$
The equality space is $\mathcal C_Z\cap P$ where $P=j^\perp$. We show $\mathcal C_Z$ is a subalgebra. The extra scalar condition matters here since a primary square need not be primary.

## 2. Where a commutator can land

Write $F_x$ for primary multiplication by $x\in P$ and $\mathcal K(H)=\sum_i F_i H F_i$, where $F_i=F_{e_i}$ for an orthonormal basis $(e_i)$ of $P$. Use the decompositions and fourth trace in [RankIdentity](../AxisMoments/RankIdentity.md). On symmetric matrices orthogonal to $I$ and all $F_a$ the two eigenspaces of $\mathcal K$ are $G,N$ with eigenvalues $155/3,-7/3$. Write $\Pi_G$ for the first projection, $\Pi$ for projection to $\mathcal L$ on skew matrices. We claim
$$
                 [F_x,Z]\in G+\{F_a:a\in P\}.                 \tag{2}
$$
Indeed, take $H\in N$. On skew matrices $282\Pi=\mathcal K+I/3$. Thus
$$
 282\sum_i\|\Pi[F_i,H]\|^2
  =2\left(H,(899\mathcal K-\mathcal B+(A I-\mathcal K)/3)H\right)
$$
where $A=13858/3$ and $\mathcal B H=\sum_{i,a} F_i F_a H F_i F_a$.

This follows by expanding the two commutators with $\mathcal K(F_a)=899F_a$. For the crossed term use
$$
 (\mathcal B H)_{ps}=\sum_{q,r}(\mathcal K^2)_{pq,rs} H_{qr}
  =\left(\frac{992}{3}\mathcal K+\frac{1930}{9}I\right)H\bigg|_{ps}.
$$
In the last step use the fourth trace. The two uncrossed $\mathcal K$ and slice-projector terms give $\mathcal K H$ with coefficient $496/3$ each, and both metric terms with coefficient $965/9$ give $H$. The remaining two terms vanish by the product kernel and trace conditions. This is also the unweighted contraction of [the earlier average test](../Tests/Averages/Reviewer2.md).

The operator in parentheses therefore equals $568(\mathcal K+7I/3)$ here. Every summand vanishes. Taking adjoints proves (2), since a commutator is traceless. When $Zx=0$ the slice component vanishes too. Indeed $(L_a,[L_x,Z])=-564(a,Zx)$ and the scalar row is zero.

## 3. One quadratic identity

For primary $x$, put $X=F_x$, $x*x=F_x x$, $u\odot v=(uv^t+vu^t)/2$. The next identity holds for every $Z\in\mathcal L$.
$$
\boxed{\ \Pi_G[F_{x*x},Z]=\Pi_G\left(6[X^2,Z]-
 \frac{47}{13}[X,\Pi\{X,Z\}]+44 x\odot Zx\right).\ }            \tag{3}
$$
Braces denote the sum of the two matrix orders. This identity arose from the mode relation $2[x_1,x_0]=(x^2)_0$ on weight-three primaries. The following verification does not assume that the table has any modes.

Here is a finite squared-norm proof. Pair the four matrix expressions (without coefficients, in display order) against $H\in G$, sum the Gram matrix over orthonormal bases of $G,\mathcal L$, and average over a standard Gaussian $x\in P$. [The exact check](../Calculations/mean_closure.py) yields
$$
\begin{pmatrix}
1693396050013824&329563367505216&3586949606877312/47&-183294420192\\
*&4714816180947080/27&8930307812221120/47&-6387301392524/9\\
*&*&649479338694326400/2209&-794275820832/47\\
*&*&*&273668752370/3
\end{pmatrix}.
$$
It kills $(1,-6,47/13,-44)$. Positivity and full Gaussian support prove (3).

For reproduction, with input slots $H_{ab},Z_{cd}$ the four contractions are
$$
 2H_{ab}(F_{x*x})_{ac}Z_{cb},\quad
 2H_{ab}(X^2)_{ac}Z_{cb},\quad
 4H_{ab}X_{ai}\Pi_{ib,kd} X_{kc}Z_{cd},\quad H_{ab}x_a Z_{bd}x_d
$$
using repeated indices. For each pair use the symmetric projection in [FourthAction](../Calculations/FourthAction.md), the skew projection $(1+3\mathcal K)(1-\mathrm{flip})/1692$, and the three pairings of the four $x$ slots. The closed graphs use at most twelve cubic vertices and the same trace reduction as [GlobalSeven](../Calculations/GlobalSeven.md). Run the standard library script with assertions enabled.

## 4. Closure and the split

Take $y=x+tj\in\mathcal C_Z$ with $x$ primary. Then $Zx=0$, $[X,Z]=0$, and $\Pi\{X,Z\}$ is a scalar multiple of $Z$ since $T_x Z=-3t Z$. All three terms on the right of (3) vanish. We also have $Z y^2=Z L_y y=0$, so $Z(x*x)=0$. By (2) the remaining commutator lies entirely in $G$. Hence $[F_{x*x},Z]=0$ and $[L_{y^2},Z]=0$. Finally [GlobalSeven (3)](../Calculations/GlobalSeven.md) gives
$$
 27T_{y^2}Z=564\Pi[L_y,[L_y,Z]]+9T_y^2 Z-99W_yW_y^*Z=0 .
$$
Polarization gives closure. This subalgebra omits $j$ because $T_jZ=3Z$.

Let $D=\mathcal C_Z$ be nonzero and let $q$ be the orthogonal projection of $j$ onto $D$. For $u,v\in D$, closure and invariance give

$$
 (qu,v)=(q,uv)=(j,uv)=(u,v).
$$

Thus $q$ is the identity in $D$. We have $q\ne j$. If a nonzero primary $y$ gives equality, then $y\in D$ and $(y,q)=(y,j)=0$, so $\dim D\ge2$. The unit vector $q/\|q\|$ is a strict local **minimum** of its cubic, by the positive second derivative in every tangent direction. A positive maximum supplies another idempotent $p$ distinct from $q$. Thus $2p,2(q-p),2(j-q)$ give the three stresses.

**Control and open question.** If a nonzero primary $y$ is supported on one side of an idempotent split and the opposite endpoint contains $a,b$ with $W_a b\ne0$, equality holds for $Z=W_a b$. The opposite sides commute, have zero product and are subalgebras. Thus $[L_y,Z]=0$, and polarized transport gives $T_yW_a b=0$ term by term. For example, in the [symmetric matrix subalgebra](../Reconstruction/Recovery.md) of the reference algebra take $y=E_{11}-E_{22}$, $a=E_{33}$ and $b=E_{34}+E_{43}$. The first two coordinates and the remaining coordinates give opposite endpoints. Since $(a^2,b^2)-\|ab\|^2=1$, the commutator is nonzero. A decomposition into three stresses alone does not furnish $a,b$ by this argument. No converse or forced equality is claimed.

## References and computation

1. [Projection and rank identities](../AxisMoments/RankIdentity.md) and [sixth-degree identities](../Calculations/GlobalSeven.md).
2. [The weighted sums](../Calculations/UniformMean.md) and [second derivation with a stronger description of the equality space](../Calculations/MeanAudit.md).
3. [Gram computation](../Calculations/mean_closure.py) and [independent evaluator](../Calculations/mean_audit.py).
