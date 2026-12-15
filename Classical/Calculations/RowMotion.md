# An exact path and a false local minimum for the one-row problem

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. The [five-percent estimate](FivePercent.md) suggests several optimization problems. They behave differently even in the known table. Fix the primary metric, $W_x y=w(x,y)$, and $R_x=W_x^*W_x$ for unit $x$ in the primary space. Let $\eta_k$ be the sum of the smallest $196883-k$ eigenvalues of $R_x$.

## Penalizing the dimension can obstruct descent

If we optimize $k$ as well as the row, the score becomes
$$
 \Phi(x)=\min_k(k+5\eta_k(x))=\sum_{\lambda\in\operatorname{spec} R_x}\min(1,5\lambda).
$$
This is continuous. The extra zero along $x$ makes it immaterial to remove that direction. The [reference charge-one row](FivePercentReview.md) has rank 150,031, with smallest positive eigenvalue $93/368>1/5$. Hence this row is a **local minimum** of value 150,031 on the entire sphere. All 150,031 positive eigenvalues still contribute one nearby, and the rest contribute nonnegatively. The centered charge-half axes give 100,627 elsewhere. This counterexample uses a local minimum in the non-strict sense. The true sign or even the existence of axes in other tables cannot be deduced by descent of this particular score.

## Fixing the dimension gives a descent on the same example

Take two perpendicular charge-half stresses $e,f$. In the reference lattice example these occur as $e=P/2+y/(2\sqrt2)$, $f=P/2-y/(2\sqrt2)$ for the shortest-line coordinate $P$ and normalized momentum $y$, by [the product calculation](SkewRanks.md). The rest uses only their joint axis table. The operators commute. Off their two lines their energies belong to $\{0,1/16,1/2\}$, denoted $Z,W,H$ in that order. The joint dimensions are
$$
\begin{array}{c|rrr}
   &Z&W&H\\\hline
 Z&46851&47104&2300\\
 W&47104&47104&2048\\
 H&2300&2048&23
\end{array}
$$
Here the $ZZ$ entry includes the complementary stress. The mixed traces in [PairRoute §2](../OneDirection/PairRoute.md) determine the four positive-positive entries by an invertible two-by-two moment transform on each side. Marginal counts use [Foundations §3](../Reconstruction/Foundations.md), removing the opposite axis line from the zero energy.

For $0\le t\le1$ put $d=e+t f$, $x_t$ the normalized primary part of $d$. Its squared norm before normalization is $N=(47+47t^2-2t)/192$. The unit contributes no output. Thus $R_{x_t}$ has eigenvalue
$$
  [2(h+t^2 k)-(h+tk)^2]/N
$$
on joint energies $(h,k)$, with $h,k$ now energy labels. This follows from $d^2=2e+2t^2 f$ and $L_{d^2}-L_d^2$. The kernel in the full table consists of the two axis lines and $ZZ$ when $t>0$. Passing to primaries removes one zero for the unit. Thus the primary kernel has dimension 46,852 for $t>0$.

Keep the largest 100,627 singular directions. The tail contains 49,404 further entries. These can be taken as 47,104 from $ZW$ and 2,300 from whichever is lower of $ZH,WZ$. To check this in units of $1/(256N)$, the three entries are $31t^2,192t^2,31$. The $WW$ entry is $31+31t^2-2t$, at least 31 for $t\ge 2/31$ and above $192t^2$ otherwise. The $WH$ entry is $31+192t^2-16t$, at least $192t^2$. The remaining entries exceed 31. Therefore, by continuity also at zero,
$$
 \boxed{\quad\eta_{100627}(x_t)=
 \frac{5704t^2+2300\,\min(3t^2/4,31/256)}{N} .\quad}
$$
It increases strictly with $t$. Below $t=\sqrt{31/192}$ the derivative has the sign of $t(47-t)$. Above it the derivative has the sign of $5704t(47-t)-(2300\cdot31/256)(47t-1)>0$. At $t=1$ it equals $49941/4$. At $t=1/3$ it equals $89148/29$, small enough for the sharper threshold in [FivePercent](FivePercent.md) even though the rank has not changed at all. This arc is an exact descent from the charge-one center to either centered axis by decreasing $t$ and choosing which axis is first. Fixing the dimension distinguishes directions where both ordinary rank and the penalized score on the arc are locally constant.

## Necessary condition at a tied cutoff

Here no axes are assumed. At any local minimum of $\eta_k$ and for **every** bottom projection $D$ of rank $196883-k$,
$$
                         G(D)x=\eta_k(x)x .
$$
Indeed $\eta_k(y)\le\operatorname{tr}(D R_y)=(y,G(D)y)$ with equality at $x$, by the self-adjoint [gap transformation](GapOperator.md). Each such quadratic must have a local minimum there, so $x$ belongs to its lowest eigenspace. If a repeated eigenvalue is split by the cutoff, exchanging lines in that eigenspace forces $R_z x$ to be **the same vector** for every unit $z$ in it. To compare even nonorthogonal lines, hold the other chosen lines in their common perpendicular complement. This argument needs only equality of the vectors. If all strictly lower eigenvalues are zero, their directions contribute zero to the derivative and the common vector must be parallel to $x$, as observed in the [review](RowMotionReview.md).

For a centered stress $x$ from $P^2=2P$, consider any positive shared energy $h$ with $0<h<2$ whose entire space is in that tied eigenvalue of the row Gram. For unit $z$ there one has $R_z P=(L_P-hI)z^2$. Pair with any $u$ in $\ker L_P$. Then $(L_u z,z)$ is constant as $z$ varies because $h>0$. As $L_u$ preserves the energy space by the vanishing gap, it must be scalar there. The same conclusion holds for the top energy-two algebra, pairing instead with its elements and dividing by $2-h$. In the reference charge-one example the two axis multiplications fail this scalar test on energy $1/16$. This explains the descent without choosing the arc first.

**Boundary of this approach.** No argument here forces a minimizer to be a centered stress or the cutoff to be tied. Both questions merit negative controls. In particular one should test regular points of the fixed-rank objective in the matrix example before assuming local descent is sufficient.

## Every matrix direction misses the test

A stronger obstruction holds in the entire primary part of the 300-dimensional matrix subalgebra, in every orientation, assuming the [coordinate action](../Reconstruction/Coordinates.md). For each such unit input $x$,
$$
                    \eta_{100627}(x)\ge397807/44>9041 .
$$
Thus even the best choice of 100,627 output directions captures less than 85.2 percent of the squared norm. Yet a path toward a single momentum direction, as above, reaches an exact axis.

Diagonalize $x$ with entries $d_i$. They sum to zero with $\sum d_i^2=2$. Set $u=\sum d_i^4\le4$. On a twisted copy the eigenvalues of $R_x$ are $1/4+3d_i^2/4$ by the formula $L_{x^2}-L_x^2$. On the symmetric matrices the off-diagonal entries give $(d_i-d_j)^2$ and the diagonal gives zero. Removing the unit costs one zero. We obtain
$$
\begin{array}{c|cc}
 &\operatorname{tr}R_x &\operatorname{tr}R_x^2\\\hline
 \text{matrix}&48&24u+12\\
 \text{twisted}&30720&9216+2304u\\
 \text{momentum}&30240&8784+3744u
\end{array}
$$
The last line follows by subtraction from 61,008 and $19024+3036(2u-1/3)$ by [GlobalPI §3](GlobalPI.md). No high lattice design or classification is needed once the representation is given.

Cap all eigenvalues at $1/4$. Each twisted entry contributes the cap, and each momentum entry $\lambda$ contributes at least $a\lambda-a^2\lambda^2$ for $a=7/11$, since $a\le1$ and the quadratic has maximum $1/4$. Discarding the 100,627 largest entries can lose at most that many caps. Hence
$$
 \eta_{100627}\ge24576+30240 a-23760a^2-100627/4=397807/44.
$$
Finally $\sqrt{\eta_k}$ is distance to matrices of rank at most $k$, so the triangle inequality makes it $\sqrt{61008}$-Lipschitz on inputs. Every unit vector with tail $\le3103$ has distance **greater than 0.159** from every unit matrix vector. The test genuinely requires directions outside the matrix algebra, even after changing the orientation of its coordinate axes.
