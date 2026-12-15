# Two empty ends in Moonshine

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Research proof proposal for review.** The missing case in the [weight-five argument](../WeightTwo/double-top/WeightFiveReferee.md) occurs in the intended theory itself. In fact there are equal divisions $\omega=e+f$ in $V^\natural$ with

$$
\operatorname{Com}_V(\operatorname{Vir}(e))=\operatorname{Vir}(f),
\qquad
\operatorname{Com}_V(\operatorname{Vir}(f))=\operatorname{Vir}(e),
\qquad c_e=c_f=12.
$$

Each side has **one** pure weight-two state, only its derivative at weight three, and no additional pure primary at any positive weight. One can take the split on a smooth, 122-dimensional family. For $T=\ker(e_{(1)}-1)$ on weight two, even the product span $\langle TT\rangle$ has dimension **155**, the same as for the [144-dimensional oscillator example](../AxisMoments/PairControls.md). These claims hold together generically on an open patch, meaning off a countable union of proper analytic zero sets.

This defeats a proposed inference from a large middle space, or access to operators from the separate ends, to a repeated endpoint on the selected split. It leaves the existence of a *different* split open in an arbitrary candidate. Section 5 gives a way to find the perpendicular Ising pair from the middle products in this example, without premarking lattice states.

## 1. Mix all the shortest lines of a frame

Use the inversion construction of Moonshine. For lattice conventions and unitarity see [Dong and Lin, §§4.4–4.5](https://arxiv.org/pdf/1308.2361#page=21). Choose 24 orthogonal norm-four Leech vectors $\alpha_i=2u_i$. Both $(4,4)$ and $(4,-4)$ on each disjoint pair of positions, divided by $\sqrt8$, work by [Seysen, (6.1.1)](https://arxiv.org/pdf/2002.10921#page=15). Write

$$
q(M)=\tfrac12\sum M_{ij}u_i(-1)u_j(-1)\mathbf1,
\qquad X_i=(e^{\alpha_i}+e^{-\alpha_i})/\sqrt2 .
$$

The $X_i$ have norm one. With $xy=x_{(1)}y$, [Shimakura, Lemma 1.5](https://arxiv.org/pdf/1202.6107#page=4) gives

$$
q(M)q(N)=q(MN+NM),\quad q(M)X_i=2M_{ii}X_i,
\quad X_iX_j=4\delta_{ij}q(u_i u_i^t).
$$

Take any real symmetric orthogonal matrix $A$ with zero diagonal in this frame. Set
$$
a=q(A),\qquad b=2^{-1/2}\sum_i X_i,
\qquad s=a\cos t+b\sin t,\qquad (e,f)=((\omega+s)/2,(\omega-s)/2).
$$
Both $a,b$ are primary, $a^2=b^2=2\omega$ and $ab=0$. Thus $e,f$ are commuting real Virasoro stresses of charge 12 by the usual weight-two equations and positivity.

First use
$$
A=\begin{pmatrix}0&U\\U^t&0\end{pmatrix},\qquad U\in SO(12).
$$
Write $H_+,H_-$ for its two eigenspaces. No nonzero lattice vector belongs to either space for generic $U$, since each exclusion $x=\pm Uy$ is a proper analytic condition. Each $\alpha_i=\beta_i+\gamma_i$ has projections of squared length two to both sides. In each half the 24 projected roots divided by $\sqrt2$ are two orthonormal bases, one standard and the other the columns of $U$ up to signs. Require every mutual angle between bases to be an irrational multiple of $\pi$. This again removes only countably many proper analytic sets.

On a fixed grade $n$, let $H=a_{(1)}$, $K=b_{(1)}$. Energy zero for $f$ is eigenvalue $n$ of $H\cos t+K\sin t$. At $t=0$ this eigenspace $P$ consists precisely of the even zero-momentum oscillators on $H_+$ of grade $n$. Indeed the energy on $H_-$ excludes nonzero momentum, and costs at least $12/16$ on the inversion-twisted sector by the half-mode oscillator formula [Abe, Lam and Yamada, §2.2](https://arxiv.org/pdf/1705.09022#page=4). Each real direction contributes $1/16$ there. Energy zero for a commuting unitary stress is equivalent to membership in its commutant, by lowering and the norm of its translation.

## 2. The exact loss is a sum of current norms

Use $P$ also for the orthogonal projection. The first-order block $PKP$ vanishes by momentum. Eliminate the complementary block of $nI-H\cos t-K\sin t$, which is invertible at zero on $P^\perp$. The remaining block on $P$ is $t^2 B+O(t^3)$, where
$$
(y,By)=\tfrac n2\|y\|^2-(Ky,(n-H)^{-1}_{P^\perp}Ky).
$$
In particular the nullity for small nonzero $t$ is at most $\dim\ker B$ by a nonzero minor. The neighborhood may depend on $n$.

For a single projected root $\beta_i$ use auxiliary rank-one lattice currents $E^{\pm}=e^{\pm\beta_i}$, with phases chosen so that $E^+_m$ and $E^-_{-m}$ are adjoint. Use VOA mode indices. The operation on the zero-momentum oscillators is the usual exponential field. No common lattice of the projected roots is needed. We claim

$$
\boxed{\displaystyle (y,By)=\frac1{16}\sum_{i,\pm}\|E^{\pm}_{i,0} y\|^2.}
$$

In fact the term of $K$ at $\pm\alpha_i$ has coefficient $1/2$. Factor the lattice field on $y\otimes\mathbf1$ into the two projected exponentials. This uses only the creation and annihilation factors, with a unit scalar on the momentum line. If the first side uses mode $m$, the second uses the coefficient of $z^{m-1}$ in $Y(e^{\pm\gamma_i},z)\mathbf1$, so $m\ge1$. This coefficient has norm squared $m$ by the expansion of $(1-z)^{-2}$, or by the norm of successive translations of a primary of weight one. The two output energies are $(n-m,m)$, giving denominator $2m$. Distinct momenta and distinct $m$ give orthogonal outputs. Hence the resolvent term is
$$
\tfrac18\sum_{i,\pm,m>0}\|E^{\pm}_{i,m}y\|^2.
$$

For each root the sum of the two normally ordered opposite products equals $\beta_i(-1)^2\mathbf1=4\omega_i$, with $\omega_i$ the single unit-direction stress. This follows by taking the constant term after the double pole, where the two derivative terms cancel. The energy-preserving mode therefore gives
$$
4(y,(\omega_i)_{(1)}y)
=2\sum_{\pm,m>0}\|E^{\pm}_{i,m}y\|^2 +\sum_\pm\|E^{\pm}_{i,0}y\|^2.
$$
The two orthonormal bases contribute $2n\|y\|^2$ before the factor 4. Substitution proves the box.

**Direct check at weights two and three.** For a symmetric matrix $M$ on $H_+$ write $y=q(M)$ at weight two. At weight three use any matrix $M$ and $y=\sum M_{jk} h_j(-2)h_k(-1)\mathbf1$ for an orthonormal basis $(h_j)$ there. Put $v=\beta_i/\sqrt2$. The contribution of root $i$ to the boxed sum is respectively
$$
\tfrac14\|(I-vv^t)Mv\|^2,\qquad
\tfrac12\big(\|(I-vv^t)Mv\|^2+\|(I-vv^t)M^t v\|^2\big).
$$
In the second formula the two squared norms have the same sum over an orthonormal basis, by equality of the Frobenius norms of a matrix and its transpose. The earlier one-sided formula applies after this summation.
For weight two the mode-one output along $\beta_i$ has coefficient $v^t Mv$. For weight three the mode-one output is the oscillator $-\sqrt2 M^tv+2\sqrt2(v^t Mv)v$ on that momentum, and mode two has scalar coefficient $2v^t Mv$. These formulas follow by replacing $h(-j)$ by $h(-j)-(h,\beta_i)z^{-j}$ and multiplying by the creation exponential. They give the stated losses by the resolvent calculation with the two bases summed. A matrix making all basis vectors from both bases eigenvectors is scalar, since even one second-basis vector has no zero coordinates. Thus both multiplicities are one. The surviving vectors are the new stress and its derivative.

This low-grade conclusion needs only the exclusion of momenta of squared length at most six from $H_\pm$ and a column of $U$ with no zero entries. For the other end replace $(a,b)$ by $(-a,-b)$. Neither the irrational-angle nor the all-grade argument below is needed. A concrete choice, allowing $U\in O(12)$, is reflection in the hyperplane perpendicular to $(1,10,\ldots,10^{11})$. The coordinates of twice a lattice vector in the $u_i$ frame are integral. Up to squared length six they have magnitude at most four. A reflection taking one half-list to plus or minus the other would give a difference proportional to the displayed vector, necessarily zero by size. Orthogonality to that vector then forces the half-list to vanish by base-ten reduction.

## 3. Why the ends can stay empty at all grades

Here take the generic $U$ of §1. We prove the joint zero-mode kernel on the first oscillator space is exactly its total Virasoro vacuum subspace.

For one root, the two zero modes and the root Heisenberg zero mode act as $\mathfrak{sl}_2$, by their simple poles with the conventional choice of phases. In the auxiliary root lattice theory each grade is a finite-dimensional representation. On weight zero for this Lie algebra, the common kernel consists of trivial summands. Its dimension at grade $k$ is the weight-zero multiplicity minus the weight-two multiplicity, namely $p(k)-p(k-1)$, where $p$ counts partitions. The rank-one Virasoro vacuum vectors are killed by the zero modes since weight-one primaries have zero modes commuting with Virasoro. They already give this dimension. Indeed the leading symbols, for the filtration by oscillator count, of ordered products of negative Virasoro modes $L_{-j}$ with $j\ge2$ on the vacuum are the corresponding products of
$$
\tfrac12[z^{j-2}]X(z)^2,\qquad X(z)=\sum_{r\ge0}h(-r-1)z^r.
$$
Terms with annihilators lower the count. The square coefficients are algebraically independent by their triangular Jacobian when $X(0)\ne0$. This proves the assertion, including independence at charge one.

One orthonormal basis therefore cuts the oscillator space to the tensor product of twelve rank-one Virasoro vacuum spaces. The second basis does the same in its own coordinates. In particular a joint vector is invariant under reflections normal to all directions of both bases, since each rank-one Virasoro vacuum vector is even. These reflections generate a dense subgroup of $O(12)$. Indeed each pair from different bases generates a dense circle of rotations in its plane by the irrational-angle condition. Their infinitesimal generators span all skew matrices because the two lists each span the space.

Here is the extra polynomial step needed to recover *only* total Virasoro. The leading oscillator symbol of a joint vector is an orthogonally invariant polynomial
$$
F=F(p_{i,r}),\qquad p_{i,r}=[z^r]X_i(z)^2,
$$
where $X_i(z)$ now denotes the $i$th oscillator series. Independence of these variables prevents cancellation of the highest count in the tensor Virasoro basis. Write $x_r=([z^r]X_i(z))_i$. If $N$ is the largest index used, the derivative with respect to $x_{i,N}$ equals $2x_{i,0}\partial F/\partial p_{i,N}$, also when $N=0$. Thus it vanishes when $x_{i,0}=0$. Rotating this assertion shows that $\nabla_{x_N}F$ is parallel to $x_0$ whenever $x_0\ne0$. On the dense locus of nonzero coordinates all partial derivatives in the $p_{i,N}$ are equal. Independence makes this a polynomial identity. Hence $F$ uses the top coefficients only through $s_N=\sum_i p_{i,N}$.

For $N>0$ expand in powers of $s_N$. Each coefficient is invariant, since $s_N$ is invariant and can vary freely with $x_N$ when $x_0\ne0$. Descend in $N$ to obtain a polynomial in the sums $s_r$ alone. These are twice the leading symbols of the total Virasoro generators. Subtract a total Virasoro vector with that symbol and descend in oscillator count. This proves the kernel assertion.

Consequently at each grade the bound from §2 is the dimension of the Virasoro vacuum descendants. These descendants persist for the new stress. Independence for small $t$ follows already by continuity from the independent leading symbols at zero. Thus equality holds for sufficiently small nonzero $t$ at each fixed grade. More generally the rank tests for the energy operator and for the descendant span are analytic in $A,t$. For each grade they succeed somewhere in every neighborhood of the chosen $(A,0)$, so they hold simultaneously outside countably many proper analytic sets in a connected local parameter chart. This handles both ends without requiring a uniform perturbative radius.

## 4. A regular 122-dimensional family with 155 products

The following finite argument also works independently of §3. A symmetric orthogonal $A$ of signature $(12,12)$ varies on a Grassmannian of dimension 144. Vanishing of its diagonal imposes 23 independent additional conditions near the block matrices above with all entries of $U$ nonzero. Indeed a diagonal matrix annihilating all derivatives $[R,A]$ for skew $R$ commutes with $A$, hence is scalar by connectedness of its support graph. We have a 121-dimensional analytic chart.

For clarity we check that a generic matrix in a suitable chart has no shortest line of zero $A$-energy except the 24 frame lines. For a shortest vector $(x,y)$ supported in both halves, $x^tUy$ is generically nonzero. For support just on the first half, with two or more nonzero entries, a tangent to the zero-diagonal locus at the block matrix can have diagonal blocks $D,-U^tDU$ for symmetric $D$ with both diagonals zero. Generically one can arrange $x^tDx\ne0$. To see this take $U=\exp(\epsilon R)$ where $R$ is skew supported on the edges of a spanning tree avoiding one pair $i,j$ with $x_ix_j\ne0$. For hollow symmetric $D$, divide the second diagonal constraint by $\epsilon$. At zero it gives the signed incidence matrix of the tree applied to its edge entries, up to nonzero column factors. Its rank is 11. Thus solutions near zero approach every hollow $D$ vanishing on that tree, in particular $E_{ij}+E_{ji}$. This proves the required rank increase by a nonvanishing analytic minor on $SO(12)$. The second half follows by transposition. The finite exclusions therefore work together near a generic block matrix, by moving in the chart. They also preserve the low-grade open conditions.

Now $\ker H$ in weight two consists of the 144 off-diagonal oscillators relative to $H_+\oplus H_-$ and the 24 frame lines. The twisted states have eigenvalues $\pm1/2$. The compression of $K$ to this kernel exchanges the two summands by the diagonal map and its adjoint, up to normalization. Its rank is $2\cdot23=46$. Eliminating the complementary block as in §2, now to first order, leaves nullity at most $168-46=122$ for small nonzero $t$. All 122 variations actually occur. They span
$$
T=\mathbb R r\oplus S,\qquad r=-a\sin t+b\cos t,\quad
S=\{q(D):D=D^t,\ AD+DA=0,\ \operatorname{diag}D=0\}.
$$
The implicit function theorem applied to independent components of $e^2-2e=0$ gives local smoothness, since this family already fills the kernel dimension. The rank test persists on an open patch, which can be chosen in the chart of §3.

In the eigenspaces of $A$, write $D$ by its off-diagonal block $X$. Then $rS=0$, $r^2=2\omega$ and products from $S$ have block pairs
$$
(XY^t+YX^t,\ X^tY+Y^tX).
$$
Their traces agree. Generically they span the **entire** 155-dimensional equal-trace space. To verify a maximum-rank minor take the block $A$ and identify the two eigenspaces by $z\mapsto(z,\pm U^tz)/\sqrt2$. The constraints are $\operatorname{diag}X=\operatorname{diag}(U^tXU)=0$. In the preceding tree limit with a path, the space becomes all skew matrices together with hollow symmetric matrices supported off the path. Two skew inputs span $(C,C)$ for all symmetric $C$ by squares and cross terms of elementary skews. A skew input $K$ and a symmetric input $Y$ give $([K,Y],-[K,Y])$. Taking matching edges off the path yields all diagonal differences by connectedness of the complement. For any distinct $i,j$, choose $k$ away from $i,j$ with $jk$ off the path. The skew on $ik$ and symmetric entry on $jk$ give the off-diagonal $ij$. Thus all traceless differences occur. The rank persists near this limit and holds for generic $U$ by the same analytic minor argument, then on a nearby chart. All the generic choices used above are compatible.

## 5. What an additional multiplication detects

For the oscillator example the 155 products sit entirely at the two ends. Here their span $W$ meets those ends together only in $\mathbb R\omega$, since $s$ has a momentum component. A *second* multiplication separates the block stresses. More explicitly, use just the measured $T$ and products.

1. Find the line of $v\in T$ with $vT\subseteq\mathbb R\omega$. It is $\mathbb R r$. A nonzero $S$ component would have a matrix $X$ with $XX^t$ nonzero scalar by its square, hence invertible. The condition $XY^t+YX^t$ scalar then leaves at most $66+1$ dimensions for $Y$, fewer than 121.
2. Form $W+\langle WW\rangle$. It is the full 156-dimensional pair of symmetric blocks since squaring a traceless first block can break trace equality. The projection of $r$ orthogonally off this space is $b\cos t$, so normalization recovers $b$ up to sign. Adjoin $S=T\cap r^\perp$ to the two blocks and close under multiplication. This gives all oscillator quadratics $J$. Left and right symmetric matrix multiplication on any nonzero off-diagonal block generates every block, since symmetric matrices generate all matrices under composition.
3. The image $Jb$ is exactly the 24-dimensional span of the $X_i$ by §1. On its unit sphere the measurement $\|x^2\|^2$ is $8\sum_i c_i^4$ for $x=\sum_i c_i X_i$. Its maximizers are precisely the individual lines. For such a unit $x$, the vector $p=x^2/4$ has charge one and $px=2x$. The perpendicular Ising vectors are $(p\pm x/\sqrt2)/2$.

This explains why the pure-end route fails on this family even when all genuine motions and their first product rank are available. The two-copy permutation pairing still holds, since the ambient theory is Moonshine. No step supplies a favorable division in an unknown theory, and the example does not exclude arguments selecting a special stress by extremality or by charge one.

## Reproduction and limits

Run `python3 -B check_split.py` beside this file. The script checks the rank-one resolvent and normal-order coefficients through grade 10 on an oscillator basis, the simultaneous screening kernel for two rotated bases in dimension two through grade 8, and the path-limit product rank in dimension twelve. The checks use exact rational arithmetic. They do not verify the analytic arguments or replace independent review.
