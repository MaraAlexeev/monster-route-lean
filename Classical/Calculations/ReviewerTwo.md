# Reviewer 2 · Two proofs and a way to test for a frame

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical review. I accept the main claims in [Antipodal](Antipodal.md) and [MixedSplit](MixedSplit.md), with a correction to the attribution of a weight-three contribution to an individual root. Neither proof forces a pair in an unknown algebra. My strongest addition is the equality characterization in §3. Section 4 gives a descent test in Moonshine and a specific way it could fail.

## 1. Antipodal

The lower bound is the ordinary two-dimensional variational principle. The useful converse is the odd cut. For unit $x$ put $H=\|x^2\|$, $p=x^2$ and $y=p/H$ when $H>0$. Norton gives $H^3 f(y)\ge\|xp\|^2\ge H^4$. At a zero of the proposed quintic with parameter $r^2$, the off-diagonal entry of $L_y-rI$ on $x,y$ is $-r(H-r)(x,y)/H$. When $H>r>0$ its absolute value is strictly below either diagonal. Positive definiteness of the matrix in this possibly nonorthogonal list proves independence as well. This proves the strict test, the optimal odd cut and the path converse, including an arbitrary continuous path. The optimal semicircle supplies attainment. The two numerical counterexamples at the end of the note check out.

The critical-point formulation also passes. In the case of a simple largest eigenvalue, differentiate the smaller root **on the stated fixed two-plane**. This avoids differentiating a potentially multiple second eigenvalue on the whole space. For the repeated largest eigenvalue the trial derivative is bounded below on the entire top space, as required. No ambient unit is necessary. For $a$ in the top space and $y^2=\tau y$, the positive operator $L_{a^2}-L_a^2$ has zero quadratic form on $y$, hence kills $y$. Therefore $L_y a^2=\tau a^2$. This gives closure and the unit $y/\tau$ in that subalgebra. The latest draft includes this argument.

### One more consequence of the cut

At **every** nonparallel critical point with $H=\tau$ put $v=p-f(x)x$ and
$$
K=L_p+2L_x^2-\tau^2 I .
$$
The spherical Hessian of $H^2$ is $4K$ on $x^\perp$. Since $xp=\tau^2x$, the quintic vanishes there and its gradient is
$$
g'=Kv=p^2+\tau^2 p-2\tau^2 f(x)x.
$$
Norton yields
$$
(v,Kv)=(p^2,p)+\tau^4-2\tau^2 f(x)^2\ge 2\tau^2\|v\|^2>0.
$$
Thus the spherical zero set is smooth here. On it $H^2$ has a maximum, so $K$ is nonpositive on $x^\perp\cap(g')^\perp$. Subtracting $(z,g')v/(v,Kv)$ from any tangent $z$ gives
$$
(z,Kz)\le (z,g')^2/(v,Kv).
$$
In particular the Hessian has exactly one positive direction, with no simplicity assumption. The ambient radial direction must be removed from this test.

The threshold assertion uses the separate [one-direction argument](../OneDirection/FirstPair.md), including its charge gap. The variational identity alone supplies no lower estimate close to that threshold.

## 2. MixedSplit

### Normalization and the perturbation

The factors $1/2$ in $q$, $1/\sqrt2$ in $X_i$ and $1/\sqrt2$ again in $b$ agree with [Shimakura, Lemma 1.5 and (1.3)](https://arxiv.org/pdf/1202.6107#page=4). In particular $\|q(A)\|^2=\operatorname{tr}(A^2)/2=12$, $X_i^2=4q(u_i u_i^t)$ and $\|b\|^2=12$. The frame is available by [Seysen (6.1.1)](https://arxiv.org/pdf/2002.10921#page=15). Distinct signed momenta are orthogonal in the ambient Hermitian lattice space, even though an individual signed state need not lie in the fixed real space. For the auxiliary norm-two roots one should take opposite currents with positive double pole. With the cocycle convention of [Dong and Lin, Lemma 4.11 and Theorem 4.12](https://arxiv.org/pdf/1308.2361#page=23) this requires a relative minus sign. The draft's adjoint convention accomplishes this. Only a single projected root at a time needs a lattice.

For the twisted contribution [Abe, Lam and Yamada, (2.1)–(2.2)](https://arxiv.org/pdf/1705.09022#page=4) give $1/16$ per direction. Equivalently the ground action of the quadratic energy is invariant under orthogonal changes of oscillator basis, hence proportional to trace, with proportionality $(24/16)/24$. Each half oscillator adds its own energy. This justifies the use on an irrational summand. Absence of lattice momenta at the unperturbed end is used grade by grade.

For a fixed grade the Schur complement has the stated minus sign. A root term has squared coefficient $1/4$, the second creation factor contributes $m$, and the inverse energy contributes $1/(2m)$, giving $1/8$. Normal ordering counts positive modes twice and zero modes once. The two projected bases then give the claimed sum of squared zero modes with coefficient $1/16$.

**Small correction at weight three.** For $P_v=I-vv^t$ the contribution per root to the *boxed zero-mode sum* is
$$
\tfrac12\big(\|P_v Mv\|^2+\|P_v M^t v\|^2\big).
$$
Indeed the positive root's zero mode has oscillator components
$-\sqrt2(P_vMv)(-2)$ and $-2(P_vM^tv)(-1)v(-1)$ on its new momentum. The squared norms are four times the two displayed squares. The other sign doubles them. Taking $v=e_1,M=E_{12}$ distinguishes $1/2$ from $1$. The draft's $\|P_vM^t v\|^2$ gives the correct **sum over each basis**, since $M,M^t$ have equal squared Frobenius norm and the same diagonal quadratic form. It also arises by redistributing the scalar part of the resolvent before summing. No multiplicity result changes.

### All grades

The rank-one argument counts trivial summands by weight zero minus weight two in each finite-dimensional $\mathfrak{sl}_2$ representation. The triangular square-coefficient symbols prove independence even at charge one. The tensor product description forces invariance under reflections in each basis. The closure contains rotations in all the indicated planes, whose infinitesimal generators span the skew matrices, hence it contains $SO(12)$ and a reflection. Invariance alone would allow many extra oscillator polynomials. The essential step uses the separate square symbols as well. At the highest index $N$, each partial derivative in $x_{i,N}$ vanishes on $x_{i,0}=0$. Orthogonal invariance rotates this into every direction perpendicular to $x_0$. The resulting equality of the top coefficient derivatives holds as a polynomial identity by algebraic independence. For $N>0$, the sum of the top coefficients varies freely with $x_N$ at fixed lower coefficients and $x_0\ne0$. Descent to $N=0$ and then subtraction by oscillator count are valid. I find no extra invariant.

For each grade take one nonzero minor bounding the nullity and one certifying the independent vacuum descendants at that grade. These are analytic on the *same connected local chart*. They need only be witnessed separately at some points of the chart. Taking their nonvanishing loci for both ends over countably many grades gives a dense residual set of full local measure. This does not furnish a single perturbation radius valid for every grade or an open set where every point has the all-grade property. The draft makes the correct generic assertion.

### Family dimension and the 155 products

The only diagonal matrix commuting with the block involution at a dense $U$ is scalar. Thus the diagonal derivative has rank 23 out of 144. The tree argument correctly removes the extra finite shortest-vector conditions after moving off the block locus. At this displaced point the zero block has dimension $144+24$ and its first derivative has rank $2\cdot23$ by adjointness. The 121 independent matrix variations and the angle variation supply 122 actual tangents. The derivative of $e^2-2e$ is $2(L_e-I)$, so the implicit-function bound is on precisely this kernel. The 122-dimensional parametrization is locally open in the submanifold cut out by independent equations. The other equations vanish there. At special block points the kernel could be larger.

I reran [the finite checker](check_split.py). It returned the two kernel lists ending in 12 and 7 respectively, then dimensions 121, 122 and 155. Here is a separate rank proof, including a genuine exceptional case. It concerns the **displayed variations** on the block locus. Suppose all entries of $U$ are nonzero. In the eigenbasis the allowed off-diagonal matrices are all skews plus
$$
\mathcal D=\{D=D^t:\ \operatorname{diag}D=\operatorname{diag}(U^t D U)=0\},\qquad \dim\mathcal D=55.
$$
Skews give all 78 equal pairs. The opposite pairs are spanned by $[K,D]$ with $K$ skew. Their orthogonal annihilator in the symmetric matrices is the common symmetric centralizer of $\mathcal D$.

If this centralizer is nonscalar, some common invariant subspace has dimension $m\le6$. The block-diagonal symmetric space has dimension $78-m(12-m)$. Hollow diagonal costs at least $12-m$ more constraints, by choosing that many independent projections of the coordinate vectors onto the larger block. Thus $m=1$. Write $u$ for its unit vector. All $D\in\mathcal D$ satisfy $P_uDu=0$. On hollow symmetric matrices this last map has rank 11 if $u$ has at least three nonzero coordinates. Indeed an annihilating vector $w\perp u$ satisfies $u_i w_j+u_j w_i=0$ for every distinct pair, forcing $w=0$. For support of size at most two its rank is at least 10. That small support is impossible, since hollow matrices on the zero coordinates alone give at least nine independent constraints from the second diagonal, by fixing one row of $U$ and multiplying entrywise by the other rows on that support.

Hence $\mathcal D$ is exactly the hollow kernel of $P_uDu$. For each column $v$ of $U$ the functional $v^t Dv$ vanishes on this kernel. There is $w\perp u$ with $v_i v_j=u_i w_j+u_j w_i$ for $i\ne j$. Two zero entries of $u$ contradict this directly, and one zero would force all columns restricted to the other eleven entries to be proportional. With full support, set $a_i=v_i/u_i$ and $b_i=w_i/u_i$. Then $a_i a_j=b_i+b_j$ on distinct indices. Subtracting on disjoint pairs shows $(a_i-a_j)(a_k-a_l)=0$, so the ratios are constant except possibly at one index $k$. A constant ratio is incompatible with $w\perp u$. If the common ratio is $c$, then $b_i=c^2/2$ away from $k$ and $b_k=ca_k-c^2/2$. Orthogonality now gives $v=c(u-e_k/(2u_k))$. Normalization gives exactly $v=\pm(2u_ku-e_k)$.

Thus the exceptional matrices are Householder reflections up to signed column permutations. Conversely the two diagonal conditions for such a reflection say precisely that $Du$ is parallel to $u$. A second common eigenline would give a forbidden invariant two-plane, so the symmetric centralizer has dimension two. The variation products have rank **154** there and **155** otherwise. This distinction does not affect the draft's generic result. Its explicit low-grade Householder witness should stay limited to that purpose.

As an independent numerical check I eliminated the hollow constraints and then the commutators modulo $1\,000\,003$. I used $6I-\mathbf1\mathbf1^t$ and the order-12 Hadamard matrix with first row and column all ones and remaining entries $+1$ on nonzero square differences mod 11, $-1$ otherwise. Scalar normalization drops out. The two difference ranks were 76 and 77 with diagonal-constraint rank 11 in both cases.

The extraction in §5 passes. The $67$-dimensional bound follows by taking $YX^t$ scalar plus skew. Squaring a traceless block supplies the missing trace, and the eventual symmetric actions generate both full matrix actions. The recovered $b$ has norm $\sqrt{12}$, so normalize to this length if using the original coefficients. Only its line matters for $Jb$.

## 3. Sharp criterion from the two notes

This uses only a positive invariant commutative real algebra with unit $j=\omega/2$, $\|j\|^2=3$, Norton and the unit cubic bound $f\le4$. Suppose a linear space $U$ satisfies
$$
 f|_U=0,\qquad [L_x,L_w]=0\quad(x,w\in U)
$$
on the **whole algebra**. Then $\dim U\le24$. At equality there are 48 pairwise perpendicular unit peaks grouped into 24 pairs. The normalized differences of the pairs are an orthonormal basis of $U$. In the VOA setting the half peaks are the required Ising vectors.

For any unit $y$, $\|y^2\|\le4$ follows by applying the Norton inequality of §1 to $y^2/\|y^2\|$. For any cubic-zero unit $x$, the [two-plane slope bound](../OneDirection/PairRoute.md) gives $\|x^2\|^2\le8$. For any unit $y$ set $t=(x,y^2)$. Since $x^2\perp x$,
$$
 t^2=(xy,y)^2\le\|xy\|^2\le(x^2,y^2-tx)
 \le\sqrt8\sqrt{16-t^2}.
$$
Squaring gives $(t^2-8)(t^2+16)\le0$. Thus $\|L_x\|\le\sqrt8$.

Simultaneously diagonalize the symmetric operators from $U$ with distinct joint characters $\ell_i$ and orthogonal projections $P_i$. From $x=L_x j$,
$$
 \|x\|^2=\sum_i\|P_i j\|^2\ell_i(x)^2,\qquad
 \dim U=\sum_i\|P_i j\|^2\|\ell_i\|^2\le3\cdot8 .
$$
At equality every active character, meaning $P_i j\ne0$, has norm $\sqrt8$. Take $x=\ell_i^\sharp/\sqrt8$ and any unit $y$ in its joint space. Every inequality above is equality. Consequently
$$
 y^2=x^2+\sqrt8 x,\qquad \|y^2\|=4 .
$$
Then $z=y^2/4$ has $f(z)=4$, hence $z^2=4z$. Also $(L_z y,y)=4$. The top eigenline is unique because the second eigenvalue is at most $\sqrt8$ by the cubic zero in every two-plane. Thus $y=\pm z$. The same reasoning proves uniqueness for the whole $+\sqrt8$ eigenspace of $L_x$, since the displayed square is independent of $y$.

Set $z'=z-\sqrt2 x$. From $L_x z=\sqrt8 z$ and $x^2=4z-\sqrt8 x$ one obtains $z\perp z'$, $\|z'\|=1$, $z'^2=4z'$ and $L_x z'=-\sqrt8 z'$. The last eigenspace is a line by the same argument for $-x$. Commutation makes it a joint eigenline with character $-\ell_i$, since that character attains its norm at $-x$. Each peak line contributes $(j,z)^2=1/16$ to $\|j\|^2$. There are exactly 48 active lines, paired by opposite characters. All are mutually perpendicular. Their pair differences divided by $\sqrt2$ belong to $U$ and are orthonormal, proving the assertion.

The $Jb$ in MixedSplit realizes this criterion. In the full trace or VOA setting, vanishing Norton gaps on a basis imply commutation by [the exterior Gram identity](../Reconstruction/Foundations.md). For a general algebra I require the commutation hypothesis explicitly. Dimension 23 alone cannot suffice at this generality. On 46 orthonormal lines with zero cross products and each basis square equal to $\sqrt{46/3}$ times itself, the unit has squared norm three and 23 paired differences work, but there is no peak of height four. This control does not satisfy the Moonshine traces.

## 4. One short experiment that can fail

**Correction, December 15.** The three-slot descent calculation below has a sign error. Its coefficient is +8. The [second review](CycleReview.md) identifies the missing term, rules out all the proposed reorderings at second order and gives a different exact descent after rotation. The original calculation is kept below as a record of the failed test.

Minimize the sum $D$ of the unordered pairwise Norton gaps on orthonormal bases of cubic-zero 24-planes. It is basis independent, since twice this sum equals $\|\sum e_i^2\|^2-\sum_{i,j}\|e_i e_j\|^2$. In the intended theory a zero suffices by §3. Existence of such a plane, let alone a zero, remains a separate issue. Test the proposed strategy of excluding positive local minima **first in Moonshine**.

I tested a concrete obstruction using the frame in MixedSplit. Take the oscillator quadratics
$$
 E_i=q(u_i u_{i+1}^t+u_{i+1}u_i^t)
$$
with indices cyclic modulo 24. They are orthonormal and span a cubic-zero plane because the cycle has no triangles. Neighbors have gap one and all other gaps vanish, hence $D=24$. With $Q_i=q(u_i u_i^t)$ we have $E_i^2=2(Q_i+Q_{i+1})$, $\sum E_i^2=4\omega$. The ambient frame gradient in slot $i$ is $4E_i$, since each neighboring $j$ gives $(L_{E_j^2}-L_{E_j}^2)E_i=E_i$. Thus the plane is stationary even before the cubic constraints. Replacing one $E_i$ by a cosine-sine rotation into any one frame momentum $X_k$ preserves cubic zero. It replaces total incident gap two by at least four at the other endpoint, with no linear cross term. Every such trial goes uphill.

**A simultaneous move breaks this trap.** Arrange the first four frame vectors in two coordinate pairs as in MixedSplit. Half their sum is again shortest. Let $Y$ be its unit momentum state. Add $tY$ to each of $E_1,E_2,E_3$. Orthogonalize the list without changing its span. Write $a_i=(E_i,Y^2)$ and $b_{ij}=(E_i E_j,Y^2)$. Here $a_1=a_2=a_3=1$, the other $a_i$ vanish, and $b_{12}=b_{23}=1,b_{13}=0$. For a general rank-one variation $t r_iY$ the coefficient of $t^2$ in $D$ is
$$
\sum_i r_i^2\left(6-(E_i^2,Y^2)-\sum_{j\ne i}a_j^2\right)
 -2\sum_{i<j}r_i r_j(a_i a_j+b_{ij}).
$$
Indeed $E_iY=a_iY$, the sum of the square pairings is eight, and orthonormalization contributes $-2\sum r_i^2$ by the frame gradient. In the three moving slots $(E_i^2,Y^2)=2$. The result is $6-10=-4$.

The first-order motion actually extends to a cubic-zero curve. Allow order-two and higher corrections to the three moving vectors by quadratics on the first four coordinates, with first and fourth diagonal entries zero. Every mixed cubic with the stationary edges still vanishes by support and those two diagonal restrictions. In the three moving slots the linearization spans the cubics obtained by multiplying each of
$$
 s_1^2+s_2^2,\quad s_2^2+s_3^2,\quad s_1s_2,\quad s_2s_3
$$
by any linear form in $s_1,s_2,s_3$. These span all ten cubics, by direct monomial elimination. The implicit function theorem supplies corrections starting at order two, since the initial momentum derivative pairs to zero with every oscillator product. They do not change the coefficient at a stationary plane.

**Next test.** Order the 24 frame directions so that no four successive ones support a shortest half-sum with any signs. Check that ordering against the actual shortest-vector list. Compute the displayed quadratic form for every shortest line, then test any negative vector for liftability through the cubic equations. A negative direction without a lift is insufficient. If these trials all fail, the next task is the full constrained Hessian including twisted states. A genuine positive local minimum in Moonshine would refute the proposed descent strategy, even though Moonshine itself has a zero. The successful three-slot calculation does not establish descent in an arbitrary table.
