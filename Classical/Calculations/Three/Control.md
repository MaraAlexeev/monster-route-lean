# The limit of scalar tests at a maximizing split

*AI-generated classical research note for review · 15 December 2026*

## 1. Local maxima can have many energies

**The real Griess algebra supplies examples.** Use the known Leech construction in [Where a local maximum becomes a saddle](../../AxisMoments/LeechBoundary.md), §§1–2. For a norm-six Leech vector $w$ take $u=w/\sqrt6$ and the charge-one stress $e(u)$. The momentum energies $(\alpha,w)^2/12$ for shortest lattice lines are at most $3/4$ by the lattice minimum. Together with the two twisted energies and the oscillator tangent space, the interior levels are
$$
1/16,\quad 1/12,\quad 1/3,\quad 9/16,\quad 3/4,\quad 1.
$$
The Hessian is negative definite normal to the projective family of stationary points at constant height $2\sqrt2$. Thus this is a genuine non-strict local maximum. For generic nearby $u$, all 98,280 momentum energies are positive, distinct and below one, avoiding both twisted values. The exclusions are finitely many proper hyperplane sections of the direction sphere, since equality of two squared projections requires orthogonality to a sum or difference of two representatives. This gives **98,283 distinct interior energies** at a local maximum. It says nothing about strict local maxima.

## 2. A strict global maximum with eight levels under weaker hypotheses

**Scalar tests on a maximizing split alone do not suffice.** Here is a real positive unital algebra with Norton’s inequality, dimension 196884 and the correct first trace on every input. Its unique global maximizer $e$ and the complementary stress $f$ satisfy all the power sums through five and the adjusted seventh relation. The maximum is two. Other stresses occur and can fail even the second power sum. This table fails the mixed trace hypotheses.

Take perpendicular vectors $e,f$ of squared norms $1,11$ and orthogonal summands $U_i$, $0\le i\le8$, of dimensions
$$
 (11150,149596,268,10480,21172,292,292,3220,412).
$$
Put $h_i=i/9$, $b_i=h_i e+(2-h_i)f/11$. Define
$$
 e^2=2e,\quad f^2=2f,\quad ef=0,\quad
 eu=h_i u,\quad fu=(2-h_i)u,\quad uv=(u,v)b_i\quad(u,v\in U_i),
$$
with products between distinct $U_i$ zero. This makes $(xy,z)$ symmetric and $j=(e+f)/2$ the unit of squared norm three. The traces of $L_e,L_f$ are $32814,360954$ respectively, and $L_u$ has zero trace for $u\in U_i$.

Norton follows by evaluating the form $(xz,yt)-(xt,yz)$ on $x\wedge y,z\wedge t$. In an orthonormal basis of the $U_i$ the wedges of two distinct basis vectors are diagonal with entries $(b_i,b_j)>0$. For each basis vector $u\in U_i$ the two wedges with $e,f$ have matrix $h_i(2-h_i)\left(\begin{matrix}1&-1\\-1&1\end{matrix}\right)$. All other entries vanish, including those at $e\wedge f$.

For a stress $s=ae+bf+\sum u_i$, projection onto the two lines gives
$$
2a(1-a)=\sum h_i\|u_i\|^2,\qquad 22b(1-b)=\sum(2-h_i)\|u_i\|^2 .
$$
Hence $0\le a,b\le1$ and $\|s\|^2=(s,e+f)=a+11b$. Whenever $u_i\ne0$, its component of $s^2=2s$ gives
$$
1=h_i a+(2-h_i)b\le\tfrac89(a+11b).
$$
Thus every such stress has squared norm at least $9/8$. The only stresses in the plane are $e,f,e+f$, so $e$ alone has minimal norm. Since every positive maximizer rescales to a stress, whose normalized cubic is $2/\|s\|$, the unique maximizer is $e$. Its transverse energies are at most $8/9$ and this split has eight interior energies.

In fact $e$ gives the only positive strict local maximum. A stress with a nonzero component in any $U_i$ lies in a positive-dimensional orbit of the orthogonal group of that block, which preserves every product. The stresses $f$ and $e+f$ have transverse energies above one.

**Correction caught in review.** An initial argument claimed that there were no stresses outside the plane. The mixed term in the square occurs twice, giving the equation with left side one above. The example below explains why that correction matters.

**Failure at another stress.** For $u\in U_0$ of squared norm $11/4$, take $s=f/2+u$. Then $u^2=f/2$, $fu=2u$, so $s^2=2s$ and its charge is 11. The mixed term $\operatorname{tr}(L_fL_u)$ vanishes since $L_u$ exchanges the lines of $u,f$ and kills their orthogonal complement. Thus
$$
\operatorname{tr} L_s^2=\tfrac14\operatorname{tr} L_f^2+2
=166498\ne179201=1271\cdot11^2+2310\cdot11 .
$$

The spectrum at $e$ is the repaired row of [A charge bound for every local maximum](../../AxisMoments/MixedMaximum.md). [control.py](control.py) checks the scalar identities on the chosen pair $e,f$ and the failure at $s$. For any unit $v\in U_i$, $\operatorname{tr} L_v^2=2\|b_i\|^2<2$ in place of 4620. The stronger conclusion of [A fourth-trace bound excludes the repaired charge-two spectrum](../../AxisMoments/ChargeTwo.md) rules out every possible repair of the multiplication retaining this row.

**No split in this control has just two interior energies.** For $a\ne b$, the spaces $U_i\cap u_i^\perp$ with $i=1,\ldots,8$ already give eight different energies $a h_i+b(2-h_i)$ strictly between zero and two. If $a=b$ for a proper stress, the mixed equation forces $a=b=1/2$. Write $s=j+v$, $v=\sum u_i$. Then $v^2=j$, $\sum\|u_i\|^2=3$, $\sum h_i\|u_i\|^2=1/2$. At least two $u_i$ are nonzero since the weighted mean $1/6$ is absent from the list. Multiplication by $v$ is off-diagonal between the stress plane and its orthogonal complement. Its block $R$ from the plane to the complement sends $e,f$ to $\sum h_i u_i,\sum(2-h_i)u_i$, so has rank two. One singular value is one since $L_v$ interchanges $j,v$. For the other,
$$
1+\sigma^2=\|R\|_{\rm HS}^2
=\frac{10+12\sum h_i^2\|u_i\|^2}{11}\le\frac{46}{33}<2.
$$
Thus $0<\sigma<1$ and $I+L_v$ has all three interior energies $1-\sigma,1,1+\sigma$. This calculation concerns the control only.
