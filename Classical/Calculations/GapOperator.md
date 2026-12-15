# Two variational tests without marked axes

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculations for independent review, December 15. These are necessary tests and reformulations. Neither establishes the existence of a pair. Assume the [four primary trace laws](../Reconstruction/Recovery.md) and positivity as in the [one-direction problem](../OneDirection/README.md). Write $j=\omega/2$, $P=j^\perp$, $n=196883$ and $F_xy=x*y$ for the primary product. Inner products of matrices below are Hilbert–Schmidt.

## A quadratic identity for the sum of the gaps

Let $M:\operatorname{Sym}^2P\to P$ be multiplication, so $M(xx^t)=x*x$ and $M^*x=F_x$. Let $K(T)=\sum_e F_e T F_e$ for a primary orthonormal basis. Define the self-adjoint linear transformation
$$
 G(T)=\tfrac13(\operatorname{tr} T)I+M^*M(T)-K(T)-T/3 .
$$
For a rank-one input $xx^t$, this is the restriction of $L_{x^2}-L_x^2$ to $P$. Indeed the upper scalar block of each full primary multiplication has off-diagonal column $x/\sqrt3$. Also $K(xx^t)=F_x^2$. The omitted direction $j$ lies in the kernel of the difference. Thus $G(T)$ is positive semidefinite whenever $T$ is, by Norton and spectral decomposition.

Here are all the possible eigenvalues of the transformation $G$ on symmetric matrices. Write $A=13858/3$.

| Subspace | $K$ | $G$ |
|---|---:|---:|
| Scalar matrices | $A$ | 61008 |
| Matrices $F_x$ | 899 | 3720 |
| Both trace and product contraction zero | $155/3$ or $-7/3$ | $-52$ or $2$ respectively |

Indeed $MM^*=A I$ and $M(I)=0$. The first three trace laws give the first two rows by contraction. For the last use [the fourth-trace contraction on symmetric matrices](../Notes/Local-algebra-next.md). On this subspace $K^2=(148/3)K+(1085/9)I$. In particular
$$
 G^2 +50G-104\,\mathrm{Id} =
 18920\,(\operatorname{tr}\cdot)I+3036 M^* M .
$$

For a rank-$m$ primary projection $T$ let $s=M(T)$ and $D=\langle T,G(T)\rangle/2$. This equals the sum of the unordered pairwise Norton gaps. For any $w$ in the range of $T$ when the frame is cubic-zero, $(w,s)=0$. Hence
$$
 \operatorname{tr}(G(T)+F_w)=61008m,\qquad
 \operatorname{tr}(G(T)+F_w)^2=
 18920m^2+104m-100D+3036\|s\|^2+A\|w\|^2.
$$
The second expression denotes the trace of the square. These identities apply to the 23-plane in [the replacement test](CycleReview.md) before compression. Do not use them unchanged on the compressed subspace.

## An unconstrained equality test on the primary space

Any subspace of commuting multiplications in the full algebra has dimension at most 48. To see this, adjoin $j$ if necessary. Simultaneously diagonalize the multiplications with joint characters $\ell_i$ and projections $P_i$. As in [the 24-direction proof](Frame.md), $w_i=\|P_i j\|^2$ satisfy
$$
 \sum_i w_i=3,\qquad \|x\|^2=\sum_i w_i\ell_i(x)^2 .
$$
Here $x$ need not have zero cubic, and $\|\ell_i\|\le4$ by the square bound. Taking the trace gives dimension at most 48. At equality all positive-weight characters have norm four. Set $x=\ell_i^\sharp/4$ and take a unit vector $y$ in the corresponding joint eigenspace. Then $(x,y^2)=4$ implies $y^2=4x$. Applying Norton to $x,y$ gives $4f(x)\ge16$, since $xy=4y$. Thus $x^2=4x$. The eigenvalue four of $L_x$ has multiplicity one by the cubic second variation at the peak. Hence $x$ spans that joint eigenspace. Each such peak accounts for weight $(j,x)^2=1/16$. There are exactly 48 mutually perpendicular peaks. Their squares sum to $16j$ because $(j,x)=1/4$ on all of them and $\|j\|^2=3$.

Consequently the minimum of $D$ on the **ordinary** Grassmannian of 47-planes in $P$ equals zero if and only if there is a full frame of 48 peaks. One implication uses the [exterior Gram identity](../Reconstruction/Foundations.md) to pass from zero gaps to commuting operators and then adjoins $j$. The converse uses $x^2=4x$ and Norton to give zero products of distinct orthogonal peaks. This test removes the cubic constraints, at the cost of requiring more directions. It does not show that the minimum is zero.

## A compact optimization with an explicit ceiling

Let $\Pi$ project onto the $-52$ eigenspace of $G$. Consider
$$
 \mathcal C=\{\,0\le T\le I,\ \operatorname{tr}T=47,\ M(T)=0\,\}.
$$
This convex set is nonempty, containing $(47/n)I$. For $T\in\mathcal C$ the identity from the three relevant rows of the table gives
$$
 54\|\Pi T\|^2
 = 2\|T\|^2 + 61006\cdot47^2/n-\langle T,G(T)\rangle
 \le 2\cdot47+61006\cdot47^2/n .
$$
Both losses are nonnegative. The precise ceiling is $9212/639$ for $\|\Pi T\|^2$. Equality forces $T$ to be an orthogonal projection with zero gaps. Conversely, the primary projector of a frame of 48 peaks has $M(T)=0$ by the sum-of-squares calculation. It attains this ceiling. Equivalently, for any unit matrix $H$ in the $-52$ eigenspace we may maximize the **linear** functional $\langle H,T\rangle$ over $\mathcal C$, and then take the largest value over $H$. The second maximization is nonconvex.

At an unconstrained local minimum on rank-47 projections, $T$ commutes with $G(T)$. Rotating one unit $x$ in its range toward one unit $y$ perpendicular to it gives
$$
 (y,G(T)y)-(x,G(T)x)\ \ge\ (x^2,y^2)-\|xy\|^2\ge0 .
$$
The first inequality follows by subtracting the removed rank-one term before rotating. In particular $T$ must project onto a lowest 47-dimensional spectral subspace of $G(T)$. This stationarity test is for the ordinary Grassmannian, not for $\mathcal C$ with a balance constraint or for cubic-zero planes.

**Next falsification.** Look for a positive-energy fixed point of the lowest-eigenspace operation in the known table before arguing it must converge. Merely finding the new ceiling numerically in Moonshine is not evidence for its attainment in an unmarked table.

## A strict counterexample to the simplest iteration

The fixed-point test above already fails as a sufficient condition inside the known Griess algebra. Use the [reference coordinate algebra and complementary actions](../Reconstruction/Coordinates.md). Split the 24 coordinates into eight triples and take $U$ to be all block-diagonal symmetric matrices on those triples. Then $\dim U=48$, $j\in U$. Let $T$ project onto the 47-dimensional primary part of $U$.

For an orthonormal basis $A_i$ of $U$ in the metric $\operatorname{tr}(AB)/2$ one has $\sum A_i^2=4I$ in ordinary matrix multiplication. Consequently
$$
 G(T)=16I_{\rm op}-N,\qquad N=\sum_i L_{A_i}^2
$$
on the primary algebra. Indeed the sum of the algebra squares is $8I=16j$, and adding the unit direction does not affect $G$. The eigenvalues of $N$ are as follows.

* On each diagonal block $N(X)=10X+2\operatorname{tr}(X)I_3$ since $\sum A_i X A_i=X+\operatorname{tr}(X)I_3$. This gives 16 on block scalars, 10 on blockwise traceless matrices.
* On off-block entries $N=8I_{\rm op}$.
* On a momentum line with unit coordinate direction $u$ the scalar is $8\sum_s\|u_s\|^4\le8$, where $u_s$ are the triple blocks. This follows by squaring and summing $2u^t A_i u$.
* On each twisted copy of 24-space the action is $\operatorname{tr}(A_i)I/16+A_i/2$. Squaring and summing gives $N=(48/256+2/16+1)I=21I/16$.

Thus the 47 primary block directions are the **unique** lowest spectral subspace of $G(T)$, with eigenvalues zero seven times and six forty times. All others have eigenvalue at least eight. The value of $D$ is 120, and $M(T)=0$. Updating by the lowest eigenspace alone makes no change.

It is not even a local minimum on the ordinary Grassmannian. Choose
$$
 x=\operatorname{diag}(2,-1,-1,-2,1,1,0,\ldots)/\sqrt6,\qquad
 y=E_{14}+E_{41}.
$$
These primary unit vectors have $G(T)$ eigenvalues 6 and 8 respectively. Their gap is the squared difference of the first and fourth diagonal entries, $8/3$. Replacing $x$ by $x\cos t+y\sin t$ decreases $D$ by exactly $\frac23\sin^2 t$. Here $T$ need not remain balanced during the motion. The example rules out the bare spectral step and explains why the subtraction in the one-slot criterion matters.
