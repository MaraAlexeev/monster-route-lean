# Optimal antipodal paths for the norm of a square

**Classical research draft · 15 December 2026 · AI-generated for expert review**

## Abstract

We ask how large the norm of a square can stay along a path on the unit sphere from a vector to its negative. For any finite-dimensional positive metric algebra satisfying Norton's inequality and the positivity condition below, an optimal path is a semicircle. Its minimum is the largest second eigenvalue of multiplication by a unit vector. A single odd polynomial of degree five certifies the upper bound. The proof requires no trace identities.

## 1. An exact formula

Let $B$ be a finite-dimensional real commutative algebra of dimension at least two with positive invariant inner product. Write $L_yx=yx$, $S$ for the unit sphere, $H(x)=\|x^2\|$, and $\lambda_2$ for the second eigenvalue in decreasing order with multiplicities. Assume

$$
 (x^2,y^2)\ge\|xy\|^2,\qquad \tau=\max_{y\in S}\lambda_2(L_y)>0 .
$$

The positivity of $\tau$ is automatic if there is an identity.

**Theorem 1.** Over two-dimensional linear subspaces $U$ and continuous paths $\gamma:[0,1]\to S$ with $\gamma(1)=-\gamma(0)$, with the starting point free, we have

$$
 \tau=\max_U\min_{x\in U\cap S}H(x)
     =\max_\gamma\min_t H(\gamma(t)).
$$

*Proof.* Take a maximizing $y$ and let $U$ be spanned by orthonormal eigenvectors for the two largest eigenvalues of $L_y$. For every unit $x\in U$, $H(x)\ge(x^2,y)=(L_yx,x)\ge\tau$. A semicircle in this plane gives the same lower bound for the path problem.

Suppose an antipodal path has $H>\tau$ everywhere. At each point put $y=x^2/H(x)$. Invariance, Norton and Cauchy imply

$$
 (y^2,y)=\frac{(x^2,(x^2)^2)}{H(x)^3}
 \ge\frac{\|x(x^2)\|^2}{H(x)^3}
 \ge\frac{(x(x^2),x)^2}{H(x)^3}=H(x).
$$

The form of $L_y-\tau I$ is positive on both $x$ and $y$. Its mixed entry $(x,y^2)-\tau(x,y)$ has opposite values at the endpoints (possibly both zero) because $y$ stays the same there. At a zero of this mixed entry the vectors are independent and the form is positive definite on their span. This contradicts the definition of $\tau$. $\square$

## 2. A test at a single point

**Proposition 2.** For any $r>0$, $\tau>r$ if and only if some $x\in S$ with $H(x)>r$ satisfies

$$
 g_{r^2}(x)=(x,(x^2)^2)-r^2\|x\|^2(x^2,x)=0 .
$$

*Proof.* If $\tau>r$ the odd polynomial vanishes somewhere on an optimal semicircle. Conversely write $H=H(x)$ and $y=x^2/H$. The two diagonal entries of the form $L_y-rI$ on $x,y$ are at least $H-r$. Since $g_{r^2}(x)=0$, the mixed entry equals $-r(H-r)(x,y)/H$. Its absolute value is strictly less than $H-r$. The resulting matrix is positive definite, giving $\lambda_2(L_y)>r$. $\square$

The choice of polynomial matters. In the associative algebra with orthonormal basis $u,v$, $u^2=8u$, $v^2=v$ and $uv=0$, we have $\tau^2=64/65$ by Theorem 1. The ordinary cubic vanishes at $(u-2v)/\sqrt5$, yet $H^2=16/5$ there. The cubic alone would give a false positive in Proposition 2.

## 3. Application to the first axis

Under the [Griess trace assumptions](../OneDirection/README.md), put $A(x)=\|x^2-(x^2,x)x\|^2$ on $S$. The cubic has a zero on every semicircle, so $\max_S A\ge\tau^2$. The [critical point analysis](../Calculations/Half.md), [mixed projection estimate](../Calculations/SpectrumPI.md) and [rational strengthening](../Calculations/MixedJointReview.md#elementary-strengthening-to-1425) together give the proposed bound $\tau^2>14/25$. The [sufficient threshold for two perpendicular peaks](../OneDirection/FirstPair.md) is $8-10^{-9}$. Theorem 1 shows precisely why allowing more complicated real paths does not improve the second-eigenvalue test.

## References and extensions

1. [Stationary points and two control examples](../Calculations/Antipodal.md).
2. [A separate arithmetic calculation for the mixed bound](../Calculations/mixed_joint_verify.py).
3. [A proposed complex path comparison](../Calculations/EighthPI.md). Its extra conclusions still require independent review.
