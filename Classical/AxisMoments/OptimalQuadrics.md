# The geometry of equality

[Sharp bound](SquareZeroBound.md) · [Coordinate families](CoordinateQuartic.md) · [Overview](FirstCoordinateSearch.md)

**AI-generated classical proof proposal · 12 December 2026.** Assume the [charge 24 hypotheses](OneToTwentyFour.md#statement-and-a-test-using-only-multiplication). Use the Hermitian metric on complexified weight two, conjugate linear in the first slot. For unit $z$ set $N(z)=\|z\bar z\|^2$. The [weight-five calculation](SquareZeroBound.md) gives $N(z)\le4$ if $z^2=0$. This note describes equality. Existence remains open.

## 1. One complex direction selects a unique table

The projective directions with $z^2=0$ and $N(z)=4$ after normalization form a finite **disjoint** union of copies of the smooth complex quadric

$$
Q^{22}=\{[\ell]\in\mathbb{CP}^{23}:\ell^{\mathsf T}\ell=0\},
 \qquad [\ell]\longmapsto[\ell\ell^{\mathsf T}].
$$

There is one copy for each full real matrix table. Two full tables may share real coordinates, but they never share an optimal complex direction.

**Proof.** Write $z=(a+ib)/\sqrt2$ for real unit $a,b$. At equality put $w=z\bar z$ and $s=w/2$. The bound gives a charge-one stress $e=(s+a)/2$ and a tangent $b$ maximizing the [coordinate quartic](CoordinateQuartic.md#how-many-choices-are-there). This tangent lies in exactly one maximizing 23-space, which [determines a full table](CoordinateQuartic.md#the-actual-families-of-solutions). In the table $b^2=w$ also recovers $a=2e-s$. Any real table containing $z$ in its complexification must contain these real products and the tangent, hence must be that same table.

In the matrix convention $AB+BA$, the stress $e$ is a projection onto a unit vector $u$, and its unit tangent $b$ is $uv^{\mathsf T}+vu^{\mathsf T}$ for some perpendicular unit vector $v$. Hence

$$
s=uu^{\mathsf T}+vv^{\mathsf T},\qquad a=uu^{\mathsf T}-vv^{\mathsf T},\qquad
 z=(u+iv)(u+iv)^{\mathsf T}/\sqrt2.
$$

Conversely any isotropic line has a representative $\ell=u+iv$ of this form, and the displayed matrix has norm one, square zero and score four. Indeed the form on real matrices is $\operatorname{tr}(AB)/2$ and $w=2s$. The map is the degree-two Veronese embedding restricted to a smooth quadric. There are [finitely many tables](CoordinateQuartic.md#the-actual-families-of-solutions).

Each image spans the complex traceless part of its table. Test a symmetric matrix against the isotropic vectors $f_i\pm i f_j$ for coordinate vectors $f_i,f_j$. Vanishing on all those squares forces all off-diagonal entries to vanish and all diagonal entries to agree. Adjoining the total stress recovers the whole table.

## 2. A local estimate even at singular points

Let $M$ denote all **unit** optimal vectors, including every phase. If $M$ is nonempty it is a finite disjoint union of compact smooth submanifolds of the unit sphere by §1. Write $\delta(z)=\operatorname{dist}(z,M)$ in the ambient Hermitian norm. As unit square-zero points approach $M$,

$$
4-N(z)\ \ge\ \big(\tfrac92-o(1)\big)\delta(z)^2 . \tag{1}
$$

This is a lower estimate for the loss. We make no assertion of sharpness of the coefficient or of an effective neighborhood.

Fix an optimal $z$, and put $Z=\bar z$. We have $wz=4z$, so $N$ is stationary there on the **entire** unit sphere. For a variation $h$ with $(z,h)=0$ the second derivative on the sphere, obtained by normalizing $z+th$ for real $t$, is

$$
H(h)=2\|Zh+z\bar h\|^2+4(h,wh)-16\|h\|^2 .
$$

We only need the linearized condition $zh=0$. Split the space orthogonally into the complexified table $J$, its common lines and the remaining space $W$. The three parts are invariant under multiplication by every matrix in $J$ and under conjugation. The quadratic form splits accordingly.

**Table.** Write $\ell=u+iv$. The equation $zh=0$ is equivalent to $h\ell=0$ since the product matrix is proportional to $\ell(h\ell)^{\mathsf T}+(h\ell)\ell^{\mathsf T}$. Perpendicularity to $z$ removes the multiple of $\ell\ell^{\mathsf T}$. The remaining possibilities are sums of

$$
\ell d^{\mathsf T}+d\ell^{\mathsf T},\qquad h_\perp\in\operatorname{Sym}_{22}(\mathbb C),
$$

where $d$ and the support of $h_\perp$ are perpendicular to $u,v$. The first summand is tangent to the quadric in §1. On the second, both $Z$ and $w$ multiply to zero, so $H=-16\|h_\perp\|^2$ there.

**Common lines.** The scalar of $z$ on the line labeled by real $r$ is $\sqrt2(r^{\mathsf T}\ell)^2$. It vanishes precisely for $r\perp u,v$. Then $Z$ and $w$ act by zero too. This gives $-16$ times squared length.

**Remaining space.** Write $L_A$ for multiplication by $A$ on $W$. In every real orthonormal coordinate frame the [joint energy patterns](SharedFrames.md#1-directions-detected-from-outside-the-table) have one $9/16$ and 23 entries $1/16$. It follows that

$$
L_A=\tfrac1{16}\operatorname{tr}(A)I+\tfrac12\phi(A),
$$

where $\phi$ is linear and sends the 24 diagonal units of any orthonormal frame to mutually perpendicular projections summing to $I$. By real diagonalization, $\phi(A^2)=\phi(A)^2$ for ordinary matrix squares. Polarize and extend complex linearly. Thus on $W$

$$
L_Z^2=0,\qquad L_zL_Z+L_ZL_z=\tfrac12\phi(s),\qquad
 L_w=\tfrac14 I+\phi(s).
$$

Here $s$ has trace two, $w=2s$, and $\phi(s)$ is an orthogonal projection. Since $L_Z^*=L_z$, the condition $L_z h=0$ gives $\|L_Zh\|^2=\|\phi(s)h\|^2/2$. Also $L_Zh$ is perpendicular to its conjugate by symmetry for the complex bilinear form and $L_Z^2=0$. Consequently

$$
H(h)=-15\|h\|^2+6\|\phi(s)h\|^2\le-9\|h\|^2.
$$

**Passing from tangents to points.** Take unit square-zero points $q_j$ at positive distances $\delta_j\to0$ from $M$, nearest unit optimizers $z_j$, and $h_j=(q_j-z_j)/\delta_j$. Pass to a convergent subsequence of $z_j,h_j$. Nearest-point orthogonality to $M$ includes the phase direction. The unit norm gives $\operatorname{Re}(z_j,h_j)=-\delta_j/2$, and

$$
2 z_jh_j=-\delta_j h_j^2 .
$$

The limiting unit direction is therefore Hermitian perpendicular to the limiting optimizer, satisfies the linearized equation and is real-orthogonal to all tangents of $M$. In particular its first table summand above vanishes. Its Hessian is at most $-9$. Normalizing $z_j+t h_j$ and using the uniform second-order expansion at $t=\delta_j$ proves (1), since the first variation vanishes and the endpoint is already unit. This argument makes no smoothness assumption on the set $q^2=0$.

A direct sum of two perpendicular matrix planes gives [scores arbitrarily close to four from below](FirstCoordinate.md#a-first-check-on-the-square-zero-approach). Near equality does not imply equality for the proposed vector. Estimate (1) describes the shape around a maximum once it exists. A proof of existence still needs a global argument.

[Licenses and reuse](../../LICENSING.md)
