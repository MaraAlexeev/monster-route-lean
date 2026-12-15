# The second eigenvalue and paths to the opposite point

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for independent review, December 14, 2026. This note concerns a general multiplication table. It makes no claim of priority.

Let B be a finite-dimensional real commutative algebra of dimension at least two with positive invariant inner product. Write L_x for multiplication by x. Assume Norton’s inequality

    (x²,y²) ≥ ||xy||².

In particular L_{x²} is positive semidefinite for every x. On the unit sphere write f(x)=(x²,x), H(x)=||x²||. Let λ₂ count the second largest eigenvalue with multiplicity. Assume τ = max_{||y||=1} λ₂(L_y)>0, automatic with a unit.

**Claim.** The following three numbers agree.

1. τ.
2. The largest possible minimum of H on the unit circle of a two-dimensional linear subspace.
3. The largest possible minimum of H along any continuous path on the unit sphere from some x to −x.

Moreover the optimal path can be a semicircle. An arbitrary path need not have this form.

## A direct proof by one odd function

For a maximizing y take the top two orthonormal eigenvectors. On their entire circle, (u²,y)≥τ, so H(u)≥τ. Any semicircle connects opposite points.

Conversely suppose an antipodal path has H>τ throughout. Set y=x²/H at each point. Invariance, Norton on x and x², and Cauchy give

    (y²,y) = (x²,(x²)²)/H³ ≥ ||x(x²)||²/H³ ≥ (x(x²),x)²/H³ = H.

Consequently the quadratic form of L_y−τI is strictly positive on x and on y separately. Its mixed entry (x,y²)−τ(x,y) changes sign between the endpoints since y is unchanged by replacing x by −x. Somewhere it is zero. At this point x,y must be independent, and the form is positive definite on their span. This contradicts the definition of τ.

## An explicit degree-five cut

There is even an optimal odd polynomial for cutting these paths. Put

    g_c(x) = (x,(x²)²)−c ||x||² (x²,x).

For c=τ², each unit zero of g_c has H≤τ. Apply the proof of the equivalence below with r=τ. The mixed entry of the form of L_y−τI has absolute value strictly smaller than H−τ, while the diagonal entries are at least H−τ. Every continuous odd real function has a zero on the optimal semicircle where H≥τ. Thus the minimum, over all continuous odd functions on the sphere, of the maximum H on the zero set is attained by this explicit polynomial and equals τ. No special trace identities are needed.

For **any proposed level** r>0 these are equivalent.

* τ>r.
* Some antipodal path keeps H>r.
* There is a unit x with H>r and g_{r²}(x)=0.

The middle condition gives the last by oddness. For the reverse, both diagonal entries of L_y−rI on x,y are at least H−r. The mixed entry equals −r(H−r)(x,y)/H by g_{r²}(x)=0. Its absolute value is strictly smaller than H−r. Thus the two-by-two matrix is positive definite, implying independence and λ₂>r.

## What it gives

An odd cubic has a zero on every antipodal path. There H² equals A=||x²−f(x)x||². The present theorem explains why searching for such paths cannot outperform the second-eigenvalue test, even with curved paths. Conversely a single large H at f=0 does not produce an entire path.

In the proposed four-trace setting τ≤√8 by the slope inequality. If a path stays at H²≥8−10⁻⁹, then the near-peak argument would give perpendicular peaks. The existence of such a path is open.

## A second exact description

Under the same hypotheses τ is the largest value H(x) at a unit critical point of H² on the sphere for which x² is not parallel to x. Criticality means x(x²)=H²x.

For any such point let y=x²/H. Then L_y x=Hx and f(y)≥H by Norton on x,y. If the largest eigenvalue is greater than H, this gives λ₂≥H. If it is H then y is a top eigenvector too and is independent of x. Again λ₂≥H.

Conversely choose y maximizing λ₂. If the largest eigenvalue is strictly greater than τ, for every unit τ-eigenvector x we have x²=τy. Indeed for any unit top eigenvector w and any z perpendicular to y, the smaller eigenvalue on the plane spanned by w and x at (y+tz)/||y+tz|| is bounded by τ by the variational principle. Its derivative at zero is (x²,z), hence vanishes. Now y cannot be parallel to x, since y²=τy would imply L_y²≤τL_y by Norton. This supplies the desired point.

If the top eigenvalue is repeated, use z=y²−f(y)y. The compression of L_z to the top space is bounded below by τ(τ−f(y))I by Norton. If f(y)<τ, moving a small distance in this direction and renormalizing raises the second eigenvalue, impossible. Hence y²=τy. The top eigenspace E is a subalgebra with unit j=y/τ. Indeed for a in E the positive semidefinite operator L_{a²}−L_a² has zero quadratic form on y because (a²,y²)=||ay||². Hence it kills y, so L_y a²=τa². Polarization gives closure. This argument of Reviewer #2 dispenses with an ambient unit. Maximize the cubic on the unit sphere of E. The normalized unit is a strict local minimum there since its multiplication is τI and dim E≥2. The positive maximum gives a nontrivial idempotent p by scaling, and q=j−p is a nonzero orthogonal idempotent with pq=0. Then x=τ(p−q) is unit, x²=τy and yx=τx as required.

Independent reference cases should include unequal diagonal factors, the 4B table, and an example that fails Norton. No unbounded-genus argument or identification of Moonshine is assumed.

## What goes wrong with two tempting simplifications

**Ordinary cubic zero.** Take two orthonormal vectors u,v with u²=8u, v²=v and uv=0. The algebra is associative, so Norton holds with equality. On the circle, H²=64s⁴+(1−s²)², with s the u coordinate. Its minimum is 64/65, equal to τ² by the diagonal eigenvalues. At (u−2v)/√5 the cubic vanishes but H²=16/5, strictly larger. This rules out replacing the optimal odd test by the cubic in general.

**Dropping Norton.** Take a unit-length identity j and orthonormal u,v perpendicular to it, with u²=j+2u, uv=−2v and v²=j−2u. The trilinear form is symmetric and the metric positive. On the circle spanned by u,v the squared length H² is constantly 5. But multiplication by any unit vector in this plane is traceless with squared matrix norm 10. Its middle eigenvalue has absolute value at most √(10/6), since for a given nonnegative middle eigenvalue the first is at least that large, and the last is at most minus twice as large. Negating the matrix treats the other sign. Adding the scalar direction, Cauchy gives τ²≤1+10/6=8/3. Indeed Norton fails since (u²,v²)=−3 <4=||uv||².
