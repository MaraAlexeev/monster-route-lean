# One family or three

[How the 24 coordinates arise](OneToTwentyFour.md) · [Research plan](FirstCoordinate.md) · [Rational checks](one_to_twenty_four.py)

**AI-generated classical argument for review · 12 December 2026.** Use the [hypotheses and notation of the proof](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication). We assume a charge-one stress $e$. We do not assume it is a local maximum or that it moves.

Can we locate the other coordinates from multiplication on weight two alone? Take the real space $E=\{x:ex=x\}$. For a unit vector $x\in E$, compute

$$
\mathcal A_e(x)=\|x^2\|^2-\tfrac54\|e(x^2)-4e\|^2-\tfrac83 .
$$

**Proposed result.** If $E=0$ there is no test direction. Otherwise the function is identically zero or its maximum is exactly $4/3$. In the second case the maximizing vectors form the unit sphere of a 23-dimensional linear space, or the union of the unit spheres of three pairwise perpendicular 23-dimensional spaces. Each such space, together with $e$ and the products of its elements, gives a complete table of 24 coordinates. Thus **one strictly positive value suffices**. Finding a qualifying $e$ remains open.

The proof below uses higher modes and modularity to explain the test. Its evaluation uses only multiplication and the inner product in weight two. The [earlier four-point method](../Notes/Reason-geometry.md#1-a-norm-identity-from-four-equal-insertions) already proposed the same strict inequality as a sufficient condition for Moonshine. Here the new question is the shape of the entire function and how to extract the coordinates directly.

## The measured quantity

Let $P$ be the pure primary space of weight four for $e$ and put $m(x,y)=\operatorname{proj}_P x_{-1}y$. The energy-one null relation gives

$$
x^2=2e+c_x+d_x,\qquad Hc_x=0,\quad Hd_x=d_x
$$

for unit $x$. In this note $c_x$ denotes just the energy-zero part. The formula below gives

$$
\mathcal A_e(x)=\|c_x\|^2-\tfrac14\|d_x\|^2-\tfrac23
=2\|m(x,x)\|^2 . \tag{1}
$$

If $P=0$ this proves the zero case. If $P\ne0$ the [23-direction argument](OneToTwentyFour.md#4-select-23-directions-and-rule-out-extra-components) gives an entire sphere with $\mathcal A_e=4/3$. The proof there uses only the earlier restricted mixed formula. It does not depend on this classification.

## How many choices are there?

Assume $P\ne0$. Use the product $\circ$ of the main proof and rescale the inner product on $P$ only, writing $\langle J,K\rangle=(J,K)/54$. In this metric the maximum of the cubic $\langle J\circ J,J\rangle$ on the unit sphere is one by [§3](OneToTwentyFour.md#3-why-the-coefficient-is-exactly-one).

The symmetric operators $Y_K=K_3$ for $K\in P$ [commute on $E$](FlatModes.md#diagonalizing-the-pure-operators). That proof uses the energy-one null relation and the commutator of pure zero modes. It does not require restrictions on $EE$. On a simultaneous eigenline define the vector $v\in P$ by

$$
Y_K x=-6\langle v,K\rangle x\quad(K\in P).
$$

There are only finitely many such vectors. For a unit $x$ on this line, $v=-9m(x,x)$ by adjunction. The operator identity on $E$ gives, for every $K$,

$$
36\langle v,K\rangle^2=18\langle K,K\rangle+18\langle v,K\circ K\rangle .
$$

By polarization, multiplication by $v$ is particularly simple,

$$
v\circ K=2\langle v,K\rangle v-K . \tag{2}
$$

Comparing $v\circ w$ with $w\circ v$ for **distinct** vectors of this kind gives $\langle v,w\rangle=-1/2$.

Every maximizing $J$ of the cubic occurs among these vectors. Indeed the 23-space $U_J$ constructed in [§4](OneToTwentyFour.md#4-select-23-directions-and-rule-out-extra-components) is preserved by the commuting operators. Their restrictions there vanish for $K\perp J$ and $Y_J$ is $-6I$. Conversely the joint space for the vector $J$ is contained in $U_J$.

Take such a $J$ and any perpendicular unit $K$. Equation (2) implies that the cubic on their unit circle is

$$
\cos(3t)+\langle K\circ K,K\rangle\sin^3 t
 \quad\text{at }J\cos t+K\sin t .
$$

Evaluate at $t=\pm2\pi/3$. The first term is already one and the second changes sign. Maximality forces the second coefficient to vanish, and both points also maximize. A space $P$ of dimension at least three would now give infinitely many maximizing points, impossible on the finite list. This leaves two cases.

* **One-dimensional $P$.** The possible vectors in (2) are $J$ and $-J/2$. Set $s=\|\operatorname{proj}_{U_J}x\|^2$.
* **Two-dimensional $P$.** The three maximizing unit vectors $J_i$ make angles of $120$ degrees and sum to zero. No fourth vector can have inner product $-1/2$ with all three. Thus $E$ is the perpendicular sum of the three $U_{J_i}$ and has dimension 69. Set $s_i=\|\operatorname{proj}_{U_{J_i}}x\|^2$.

For an arbitrary unit $x$, diagonalization gives $-9m(x,x)$ as the sum of the corresponding vectors weighted by the squared lengths of its projections. By (1) we multiply the squared length of this sum in the rescaled metric by $4/3$. Thus

$$
\begin{aligned}
 \dim P=1&:\quad \mathcal A_e(x)=(3s-1)^2/3,\\
 \dim P=2&:\quad \mathcal A_e(x)=2\sum_{i=1}^3 s_i^2-2/3 .
\end{aligned}
$$

The maximum is $4/3$ exactly when all the mass is in a single maximizing space. The three choices in the second case concern directions through the given stress. The argument constructs no automorphism interchanging the spaces.

## The actual families of solutions

Consider the algebraic set of all real $e$ satisfying $e^2=2e$ and $(e,e)=1/2$. The preceding test describes its nonisolated points. Each such point lies on exactly one or three copies of real projective 23-space arising from full matrix tables. In the latter case their tangent spaces at the point are perpendicular. We justify the assertion about actual solutions, since a linearized equation can have spurious solutions.

**Every nonisolated point gives a maximizing direction.** By real algebraic curve selection there is an analytic arc $e+t^k u(t)$ of stresses with $k>0$ and, after rescaling, unit $x=u(0)$. Here we use the real analytic version of the [curve selection lemma, Theorem 1.15](https://perso.univ-rennes1.fr/michel.coste/polyens/RASroot.pdf#page=10). With $\Pi$ the projection onto $E$ the equations give

$$
2(H-I)u=-t^k u^2,\qquad \Pi u^2=0 .
$$

As in the [arc calculation](../Notes/HairSingleFlex.md#1-what-an-arc-gives-even-at-its-singular-endpoint), write $u=a+b$ with $a=\Pi u$. Then $x\in E$, $d_x=0$ and inversion on the complement gives $b=t^k(-e+c_x/2)+O(t^{k+1})$. Thus $\Pi a^2=O(t^k)$. The derivative of $(a,a^2)$ is $3(a',\Pi a^2)=O(t^k)$ and the value at zero vanishes. In $(a,u^2)=0$ the coefficient of $t^k$ is therefore $2(x^2,-e+c_x/2)$. It follows that $\|c_x\|^2=2$ and $\mathcal A_e(x)=4/3$.

**Each maximizing space gives exactly one table through the point.** In any full table containing $e$, that stress is a rank-one orthogonal projection by its norm and square. Its tangent space within the rank-one projections consists of the off-diagonal blocks connecting its line to the other 23 coordinates. Every unit tangent has $\mathcal A_e=4/3$ by matrix multiplication. A 23-space contained in a finite union of 23-spaces must equal one of them. Its products and $e$ span the entire table, so the tangent determines the table uniquely. The construction in the main proof supplies the converse.

**There are only finitely many full tables.** In any such table choose a diagonal frame in which $\dim E$ at the first diagonal unit is minimal among its rank-one projections. This dimension is locally constant within the family by a nonzero maximal minor. We show it is 23.

Use the [energy-change calculation](MatrixAxes.md#how-energies-can-change) on the orthogonal complement $W$ of the table. If $W$ contained an energy-one vector for the first unit, take a simultaneous eigenvector $v$ there with $h_1=1$. Multiplication by any off-diagonal unit $x_{1j}$ preserves this energy on $v$, since the only patterns permitting a change have entries $9/16,1/16$. But differentiating the energy-one projection along the rotation of the first coordinate toward $j$ shows that multiplication by $x_{1j}$ has zero compression to $E$. Indeed, differentiate $(H(t)-I)\Pi(t)=0$ and multiply by $\Pi(0)$ on the left. Thus $x_{1j}v=0$. Along that rotation $v$ has eigenvalue $\cos^2 t+h_j\sin^2 t$. Some $h_j\ne1$ because the total is two. This is impossible under locally constant multiplicity. Near the point the rest of the spectrum stays separated from one. Thus $E$ consists just of the 23 matrix tangents.

At that projection the implicit function theorem applied to the complementary equations gives a unique graph over $E$ locally. The table's rank-one projections already fill this graph locally, since the tangents span $E$. Now any sequence of distinct full tables has a subsequence of isometric product embeddings converging to an embedding, by finite-dimensional compactness. Use the parameter of the preceding regular projection in the limit embedding. The projections from the sequence eventually lie in its graph neighborhood, where each nearby family has a patch in the limit table. Every open patch of rank-one projections spans its whole table, since a quadratic vanishing on the patch vanishes identically. This contradicts distinctness.

Finally the isolated points of a real algebraic set are finite by semialgebraic finiteness. This proves the local description. The argument concerns the families as subsets of weight two. The [shared-frame argument](SharedFrames.md) determines the intersections and their number without lattice coordinates.

## A mode proof of the norm formula

Here are details allowing the energy-one part of the product to be nonzero. Take unit $x,y\in E$. In the [mixed calculation](FlatModes.md#squares-in-different-directions) keep $b=(x,y)^2$, $v=x_0y$, $u$ the squared norm of its energy-one part, and now write

$$
xy=2(x,y)e+w+d,\qquad Hw=0,\quad Hd=d,\qquad
 t=\|w\|^2,\quad q=\|d\|^2,\quad C=(c_x,c_y),\quad \ell=(d_x,d_y).
$$

We claim

$$
C=\tfrac23 b+2\|m(x,y)\|^2+\tfrac12 q-\tfrac14\ell . \tag{3}
$$

We give the modifications to the commutator proof there. First $\|v\|^2=2+C+\ell$. Compared with the decomposition there, $v$ has the additional descendant $Dd/2$ at energy two of squared norm $q/2$. The additional descendant of $x_{-1}y$ at energy three is

$$
(\tfrac23L_{-2}-\tfrac16D^2)d .
$$

Its images under $L_1,L_2$ are $Dd,2d$, and its squared norm is $q$ by the level-two Gram matrix. These are precisely the extra terms in the positive-mode recursions. They exhaust the changes to the descendant list.

For $R(p)$ defined in the linked calculation, evaluating the same polynomial $\Phi(h)=h(h-1)$ on the energy components gives

$$
\begin{aligned}
 R(-1)&=-2(2+C+\ell)+2u+q,&R(0)&=4b-2t,\\
 R(1)&=12b+q,& R(2)&=4t+u+12\|m(x,y)\|^2+26b+6q .
\end{aligned}
$$

For the other evaluation, moving $D$ through the modes, with $T$ denoting ambient translation, gives

$$
\begin{aligned}
 x_2Dx &= 2c_x+d_x, & x_3Dx&=0,\\
 x_2D^2x &= 3Tc_x+Td_x+Dd_x,& x_3D^2x&=6c_x+2d_x .
\end{aligned}
$$

Use $o(Td_x)=-2o(d_x)$, and $o(Dd_x)=-o(d_x)$ between energy-one vectors by the energy commutator. Hence $B_2=2C+\ell$ and $B_3=2+6C+2\ell$. Substituting into

$$
2R(2)-5R(1)+4R(0)-R(-1)=B_2+2B_3
$$

gives (3). Setting $y=x$ makes $q=\ell$ and proves (1).

[Licenses and reuse](../../LICENSING.md)
