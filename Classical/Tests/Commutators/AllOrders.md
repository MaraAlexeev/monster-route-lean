# The bound in every order from five onward

Fix $s\ge5$. Under [the same assumptions](OneDirection.md#the-hypotheses), write $k=\max_a\dim\operatorname{span}_{b}\{[X_a,X_b]\}$. **Either all operators commute or $k\ge s+2$.**

On a noncommuting irreducible block with $d$ active directions, [the earlier lower bound](OneMore.md) gives $d\ge s+2$. Suppose $k\le s+1$ on the full space. The maximum on the block cannot be larger, so [the commutator calculation](Weights.md) gives
$$
 d\le \max(k+1,2k-s)\le s+2 .
$$
We must therefore exclude $d=s+2$. The seven-variable proof extends to this case with the following degree counts.

## 1. Interpolating the points

Write $h$ for the height of the leading quadrics. By [the trace and geometry argument](HeightThree.md), $h\ge4$. The quadratic lifts and the [two families of cubic equations](OneMore.md#2-the-algebra-of-the-equations-consists-of-real-points) have a finite set of simple real solutions, possibly empty, and no common leading zero in projective space.

Choose $a$ quadrics with regular leading forms and complete them to a regular sequence of leading forms with $d-a$ cubics as in [the finite algebra proof](OneMore.md#4-a-complete-intersection-to-extend-the-functional). For $4\le a\le h$ this gives a filtered complete intersection $A$ with dimension and last degree
$$
 N=2^a3^{d-a}\le16\cdot3^{s-2},\qquad T=2d-a\le2s .
$$
The moment functional through degree $2s+1$ descends to $A$. If it further descends to the quotient by every remaining equation, there are at most $N$ points. Use the [shifted interpolation polynomials](HeightFour.md#2-four-quadrics-and-three-cubics), now raised to the power $s$. The off-diagonal row sums are at most
$$
 16\cdot3^{s-2}(23/117)^s<1 .
$$
This holds at five and decreases by a factor $23/39$ with each additional order. The resulting indicator polynomials have degree at most $s$. Their squared moments give nonnegative weights. Moments through $2s+1$ identify the operators with coordinate multiplication on the positively weighted points, contradicting noncommutation.

## 2. Descent when $h\ge5$

For $h\ge6$ choose $a=6$. Then $T=2s-2$ and every remaining equation can be paired against all of $A$ because $T+3=2s+1$.

For $h=5$ choose $a=5$, so $T=2s-1$. There are at least $d\ge7$ independent leading quadrics by [the rank test](OneMore.md#1-initial-reduction-and-a-rank-test). An additional independent quadric has nonzero leading class. Its products with all of $A$ have zero moment by $T+2=2s+1$. The perfect pairing of complementary graded pieces shows that its ideal reaches the last layer. After quotienting, degree $2s-2$ representatives suffice and all remaining equations can be imposed.

## 3. Descent or a factor when $h=4$

Take $a=4$, so $T=2s$. Use the functional $\tau$ on the last layer of $A$ and write $\mu(u)=\tau(bu)$ as in [the height-four proof](HeightFour.md#2-four-quadrics-and-three-cubics). For any quadratic lift $Q$, the element $bQ$ annihilates degrees through $2s-1$ under the pairing, so it is scalar. There are $m-4\ge d-4\ge3$ independent classes of such lifts, where $m$ counts the leading quadrics. Hence $bQ=0$ for all of them, since a single nonzero scalar would make $b$ invertible.

For a cubic equation $C$, $bC$ annihilates degrees through $2s-2$, hence is represented by an affine polynomial. If every $bC$ vanishes, §1 applies. Otherwise write $bC=L\ne0$. Then $LQ=0$ in $A$ for every quadratic lift. The $d-4$ selected cubic leading forms are independent modulo the linear multiples of all leading quadrics, since the quotient by those quadrics has dimension $d-4$ and fewer than $d-4$ further homogeneous equations cannot cut it down to dimension zero. Thus $LQ$ is already in the ideal of the four chosen lifts, with affine multipliers.

The [linear-factor argument](HeightFour.md#3-a-linear-annihilator-forces-a-factor) requires only four regular quadrics and three independent additional classes. It gives a nonconstant affine $M$ and $m-3\ge d-3$ affine forms $L_i$ with independent linear parts and $[M L_i]=0$. Choose $d-3$ of them. Then $\nu(p)=\mu(M^2p)$ is nonzero and confined to an affine three-space. Its available degree is $2s-1\ge9$, enough for the [three-variable conditioning step](HeightFour.md#4-conditioning-gives-a-joint-eigenvector). That step uses a degree-three indicator $p$, and $[Mp]$ is a common eigenvector. This contradicts irreducible noncommutation.

Every height is excluded, proving the corollary.
