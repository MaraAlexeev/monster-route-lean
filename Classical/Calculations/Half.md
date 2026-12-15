# A whole circle guaranteed by the four trace laws

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proof proposal for review. We work under the positive real assumptions in [the one-direction question](../OneDirection/README.md). The unit is j=ω/2, with squared length three. Use Norton, the cubic bound four and the repeated-input fifth trace as derived in [Foundations](../Reconstruction/Foundations.md).

**Proposed result.** Some two-dimensional subspace satisfies ||x²||² > 1/2 on its entire unit circle. At a zero of the odd cubic f(x)=(x²,x) on that circle, A(x)>1/2. The previous estimate gave a single point above 0.4935. The distinction is the uniform circle and the use of a critical point that always exists. The threshold for reconstruction still lies near 8.

## One positive direction on the tangent space

Apply [the antipodal argument](Antipodal.md) to get a unit vector x with p=x² not parallel to x, u=||p||²=τ² and xp=ux. Write X=L_x, R=L_p. Then R≥X² by Norton. Write f=(x,p), v=p−fx, U=||v||²=u−f²>0. Set

    K=R+2X²−uI,     δ=(p²,p)−u² ≥0.

We have Kx=2ux. At x the odd polynomial g_u vanishes and its gradient equals Kv. Indeed it is p²+up−2ufx. Moreover (Kv,v)=δ+2uU>0. By the odd-cut theorem H² attains its maximum on the zero set at x, and this cut is smooth there. The spherical Hessian of H² is 4K on the tangent space, so K is nonpositive on {x,Kv} perpendicular. Thus it has precisely two positive eigenvalues, one radial. This observation was independently obtained by the PI and Reviewer #2.

On span{x,p} the two eigenvalues of X are ±√u and X²=uI. Since K≥3X²−uI and the positive index is two, the remaining eigenvalues of X have absolute value at most √(u/3). In particular ||X||=√u. Put l=||R||. The bound ||R||≤4√u follows from the cubic bound and Norton. Indeed at a unit maximizer w of ||w²||=H, we have w(w²)=H²w, so H²≤H f(w²/H) by Norton. Invariance then bounds every Rayleigh quotient of R. Also l≥u by Rx=ux and u≥1/3 by (p,j)=1.

## The possible large eigenvalue costs a defect

If l>u choose a unit top eigenvector w of R, automatically perpendicular to x. On x perpendicular,

    K ≥ l wwᵗ + 2u vvᵗ/U − uI.

Thus ρ=(w,v)²/U ≥ (l−u)/(2l). Indeed if w and v are independent, the determinant of this lower bound on their plane is u(l−u)−2luρ. A positive determinant would give two positive directions since the trace there is l. Dependence is immediate. Apply Cauchy to the positive operator R−X² on w and v. Its quadratic values are at most l and exactly δ, while the mixed entry is (l−u)(w,v). Therefore

    δ ≥ U(l−u)³/(2l²).

The inequality is immediate at l=u.

## Centering

Suppose u≤1/2. Negate x if necessary. Put t=(x,j)/3=f/(3u)≥0 by xp=ux. Write z=x−tj, y=p−j/3, Z=L_z, V=L_y, and r=u−1/3. Thus ||z||²=1−3t² and ||y||²=r.

The elementary trace test on B₀=X−4tI/5 gives

    tr K B₀² = 1552−3288u + (14076u−3660)t²−7200t⁴
       + (2/5)t²(19260u+8460−44640t²)
       + (1/25)t²(74868−196884u+366048t²).

This follows by the short traces below, expanding B₀=Z+tI/5. If 1/25≤t²≤1/3 then the minimum on the rectangle with 1/3≤u≤1/2 occurs at a corner by affinity in u and concavity in t². Every corner exceeds 2(1/2+2.84)(0.71+0.58)². But K has only two positive eigenvalues, each at most u+l, and ||B₀||≤√u+t. Hence t<1/5.

## Test the joint product

Use the generally nonsymmetric matrix B=(I+6V)Z. Write T=tr KBBᵗ. The radial eigenvalue is 2u with Rx=ux. One further positive eigenvalue is at most u+l. Since 0≤R≤lI and l≥1/3, ||I+6V||=||6R−I||≤6l−1. Thus

    T ≤ (0.71+t)² [2u(6u−1)²+(u+l)(6l−1)²] = W.

A direct trace expansion gives the following lower bound. The norm on XVZ below is Hilbert–Schmidt. All preceding matrix norm bounds use the operator norm. Only the positive square 72||XVZ||² and a positive multiple of ||y*y−(r−1/3)y||² are discarded. Here * denotes projection of multiplication perpendicular to j.

    T ≥ P(u,t)+C(u,t)δ,
    P=(21600−86400u)t⁴+(15552u³+54432u²−15876u−300)t²
       −5616u³−1872u²+1992u+208,
    C=1296t²−2376u+2904.

## A short numerical finish

On 1/3≤u≤1/2 and 0≤t≤1/5 we have P≥34+6400t². Indeed P−6400t² is concave separately in u and t². The second derivative in u is bounded above by −33696u−3744+(93312u+108864)/25<0, and checking the four corners suffices. Also CU/2≥309, since

    CU/2 ≥ (2904−2376u)u(1−9u/25)/2

and the right side is concave with endpoint values 309.76 and 351.78.

Put D=4+(l+1/2)(6l−1)². On 1/3≤l≤2.84 we have D≤864. Completing the square in t gives

    W ≤ (0.71+t)² D ≤ 6400t² + 0.59D,

since 0.71²/(1−864/6400)<0.59. This contradicts the lower bound immediately if l≤1/2, when D≤8. Otherwise set a₀=l−1/2, at most 2.34. By the defect estimate the lower bound exceeds the upper bound by at least

    34−0.59D+309a₀³/l².

Multiplying by l² gives

    7.32+25.15a₀+3.91a₀²+a₀³(251.77−56.64a₀−21.24a₀²).

Even at a₀=2.34 the parenthesis exceeds two. The contradiction gives u>1/2. All terminating decimals are rational. The [exact check](certify.py) also verifies the stronger unrounded comparison by Bernstein coefficients.

## Trace details

For reproduction write n=1−3t², b=f−t, m=f−3t+6t³, k=r−4tb+4t²n, d=r−2tb, h=r(b−t), w=r²n−2rtb+t²r, q=(y²,y), a=||y*y||². The primary products z*z=y−2tz and z*y=rz−ty give k=||z*z||², d=(z*z,y), h=(z*y,y), w=||z*y||². In particular q=r(r−1/3)+δ and a≥2(r−1/3)q−r(r−1/3)².

Put Cᵢ=tr Zⁱ, Dᵢ=tr ZⁱV, E=tr Z²V², J=tr Z²V³. The full-space traces are

    C₂=4620n, C₃=900m, C₄=216k+228n²,
    D₂=900d, D₃=216(h−2td)+228nb,
    D₄=12(q−4th+4t²d)+48(w−2t(h−2td))+24(2bm+3nd),
    E=166(q−2th)+50w+322nr/3+362b²/3,
    J=38a+164bh/3−144hrt−2dr²+134dr/3+62nq/3+24qr+98qt².

For D₄ differentiate tr Z⁵=60(z*z,z*(z*z))+120nm once in direction y and divide by five. For J use the cyclic fifth expression in [the primary trace formulas](../Notes/Local-algebra-next.md). Passing to the full trace while retaining primary trees changes 89/3 to 30 and 185/9 to 62/3. The other coefficients stay unchanged. The cyclic word here is z,z,y,y,y.

Finally tr KZ²=D₂+2C₄+4tC₃+(2t²−r)C₂. In the expansion of T add to this

    12[E+2D₄+4tD₃+(2t²−r)D₂] + 36[J−rE]+72||XVZ||².

The fourth, fifth and lower trace identities enter as equalities. The argument does not assume any axes or an ambient vertex algebra.
