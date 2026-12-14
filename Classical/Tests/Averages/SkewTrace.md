# A signed obstruction on a single energy block

Classical calculation for review. Under the [mixed trace hypotheses](../../Notes/SharpSign.md), **no tensor has the fourteen-block global masses in [Controls](../Cubic/Controls.md)**, even allowing all transverse square sums to change. This does not exclude the same energies with different masses or prove attainment of 4. The argument applies to stationary points, including saddles.

## 1. Weight a commutator by the energy of its input

Work on the primary space with $X=F_x$, $x*x=ax$, $(x,x)=n$. Use an orthonormal eigenbasis with $Xv_i=r_i v_i$, including $v_0=x/\sqrt n$. Let $P$ project onto a transverse block of dimension $d$ at eigenvalue $b$. Choose $p$ with $p+r_i\ge0$ on all transverse vectors. Use $F_i=F_{v_i}$, $C_i=[P,F_i]$, $K(Y)=\sum_l F_l Y F_l$. The skew bound in [SharpSign §2](../../Notes/SharpSign.md) gives

$$
L=\tfrac12\sum_i (p+r_i)\langle C_i,(K+I/3)C_i\rangle_F\ge0.
$$

The radial commutator vanishes. Allow $u,v$ to run independently through the block basis. Set
$$
z=\sum_u u*u,\quad V=(z,z),\quad J=(z,Xz),\quad
U=\sum_{u,v}\|u*v\|^2,\quad H=\sum_{u,v}(u*v,X(u*v)).
$$

Here $U,H$ are determined by the masses, including $db^2/n$ in $U$ and $adb^2/n$ in $H$ from the radial line. With $A=13858/3$ the claim is
$$
\begin{aligned}
G &= (992/3)U-116V+(1930/9)d+(40/3)d^2,\\
T &= (248/3)bU+(23/3)H-36bV+4J+(20/3)bd^2+65bd,\\
L &= p(899U-G)+(992/3)bU-116H+(40/3)bd-T\\
&\qquad+\tfrac13\big[d(pA+899b)-pU-H\big].
\end{aligned}
$$

**Derivation.** Write $D=pI+X$. The half norm term before multiplication by $1/3$ is $\operatorname{tr}(P K(D))-pU-H$ using $K(D)=pAI+899X$. For the signed term, expand the two differences of mask entries $(P_{jj}-P_{kk})(P_{mm}-P_{nn})$ against $f_{ijk}f_{imn}f_{ljm}f_{lkn}$. The positive placements agree and the negative placements agree by reversing both pairs. The half sum is

$$
\sum_{u,v,l} f_{luv}\operatorname{tr}(D F_u F_l F_v)
-\sum_{u,v}\operatorname{tr}(D F_u F_v F_u F_v).
$$

The third and fourth traces give the first sum as $899pU+(992/3)bU-116H+(40/3)bd$. The second is $pG+T$. For $T$ insert $(x,u,v,u,v)$ into the [cyclic fifth trace](../../Notes/Local-algebra-next.md). The alternating part vanishes. If $x$ is the central input of a tree the result sums to $H$ or $J$. If it is on an end, the result is $bU$ or $bV$. The script expands all five cyclic terms. No sign assumption enters.

## 2. One diagonal entry fails

Take block 3 at energy $1/5$, so $d=1031$, $b=1/30$, $a=5/3$, $n=11/12$, $p=1/10=-\min_{i>0}r_i$. Write $z=dbx/n+s$, $s\perp x$. For the global masses, evaluating at $s=0$ gives $-515179<L_0<-515178$. For arbitrary $s$,
$$
L-L_0=(116p+36b)\|s\|^2-4(s,Xs)\le (66/5)\|s\|^2.
$$
By the existing [projector bound](../../AxisMoments/MatrixTest.md), $U=\langle P,KP\rangle_F$ and $\ell=-7/3$ give
$$
\|s\|^2\le \frac{A}{899-\ell}
\left(U-\ell d-(A-\ell)d^2/196883\right)-d^2 b^2/n<18662.
$$
Consequently $L<-268800$, impossible. [Exact check](skew.py) runs with `python3 -B Classical/Tests/Averages/skew.py` from the project root. Its larger matrix tests assume all $s$ vanish. Only the single-block calculation at the end is needed.

**First open step.** Re-optimize masses using a block mask $\sum_j y_j P_j$ in place of $P$, and slice weight $p+q r_i$ nonnegative on the transverse spectrum. Use $u,v$ from blocks $j,k$ respectively to define $U_{jk},H_{jk}$ as above and write $V_{jk}=(z_j,z_k)$, $J_{jk}=(z_j,Xz_k)$. With $b=r_j,c=r_k$ the matrix of $L/4$ must be positive semidefinite. Its entries are

$$
(142p+31q(b+c))U_{jk}-31qH_{jk}
+(29p+\tfrac92q(b+c))V_{jk}-qJ_{jk}
-\tfrac56(4p+q(b+c))d_jd_k
+(\tfrac{994}{3}p+62qb)d_j\delta_{jk}.
$$

This follows by polarizing the mask placements above. In $T$, the coefficients $248b/3,-36b,20b/3$ use $(b+c)/2$ in place of $b$ and the final linear dimension term is diagonal. After removing the radial terms, $J$ lies between the extrema of transverse $r_i$ times the remaining Gram matrix $V$ in semidefinite order. There is no evidence yet that these tests reject every assignment. The sign test is evaluated by traces, so its final formula can again be tested on squares and square sums alone.

## 3. Two independent bets

* **Keep the intermediate paths.** For a fixed pair of outer blocks use the direct sum over $u,v$ of matrices $B_j=F_u P_j F_v$, including the radial projector. Keep both Gram matrices $R_{jk}=\langle B_j,B_k\rangle$ and $S_{jk}=\langle B_j,B_k^t\rangle$. Then $R\pm S\succeq0$ and $\sum S_{jk}=G$, $\sum r_j S_{jk}=T$ for the identical outer block above. For that block $R_{jk}=\|P_j K(P) P_k\|_F^2$ by summing the two outer indices. First test feasibility using $R_{jj}\ge \langle P_j,K(P)\rangle^2/d_j$ and $\sum R_{jk}=\|K(P)\|_F^2$ from the known spectrum. The open step is making the same intermediate matrices work across all outer pairs. This retains intermediate signs beyond the one weighted commutator.
* **Count attracting fixed points of squaring.** On primary unit vectors with $u*u\ne0$ put $B(u)=u*u/\|u*u\|$. At a fixed point of primary value $\beta>0$, the tangent eigenvalues are $2r_i/a$. Check the first candidate for a topological distinction by computing the local index. Both the control and Ising have all $|2r_i/a|<1$, giving the same index $+1$. A bare count cannot distinguish them. A stronger test is to ask if the full traces control a weighted fixed-point sum using $1/\det(I-DB)$ and signs of the nonattracting points. The first gap is treatment of square-zero directions and complex roots. [RealDegree](../../AxisMoments/RealDegree.md) already cautions against inferring real roots from a complex count. This is the lower-priority bet.
