# One exceptional coordinate

Suppose a proposed special direction has $N$ coordinates. Replace each coordinate by a real self-adjoint matrix. If all the matrices commute, simultaneous diagonalization recovers a list of real numbers. What if one matrix fails to commute with the others?

**One exceptional coordinate still suffices to get a real axis.** The proof requires no bound on the number of independent commutators.

## The hypotheses

Use the project's [positive primary table and mixed traces](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#1-statement). Thus $P$ is a real Euclidean space of dimension $N=196883$ with commutative product $*$ and symmetric cubic $(x*y,z)$. The mixed trace identities through order four and the fifth with a repeated input enter the larger argument. The lemma below needs only the two constants in the tensor equations.

Take $s\ge2$ and a nonzero space $W\subseteq\operatorname{Sym}^s P$ with its own positive inner product. For each $c\in P$ take a self-adjoint operator $X_c$ on $W$, linear in $c$. Write $m$ for multiplying two slots, $\operatorname{tr}$ for contracting two slots with the metric, and $\partial_c$ for insertion in one slot with no degree factor. In an orthonormal basis $(e_i)$ of $P$, assume
$$
 Yw=\sum_i e_i\otimes X_{e_i}w\ \in\operatorname{Sym}^{s+1}P,\qquad
 mYw=92w,\qquad
 \operatorname{tr}Yw=\frac{564}{92}mw .
$$
We seek a real $x$ with
$$
 x*x=92x,\qquad (x,x)=564 .
$$

## Why at least one line reaches the sphere

Let $a$ be a unit vector such that the operators on $H=a^\perp$ commute among themselves. Choose an orthonormal basis with $a$ last. Diagonalize the first $N-1$ operators simultaneously on $W$. Each joint eigenvalue is a real vector $\ell\in H$. It specifies a line $\ell+\mathbb R a$.

At least one of these lines meets the sphere of squared radius 564. Indeed $m X_c w=92\partial_c w$ by symmetry, so
$$
 m\sum_i X_{e_i}^2w=92\operatorname{tr}Yw=564m w .
$$
The kernel of $m$ in $W$ is proper, since otherwise every $\partial_c w$ would vanish. Take a unit vector $v$ perpendicular to that kernel in $W$. The last equation and self-adjointness give
$$
 564=\sum_i\|X_{e_i}v\|_W^2
 =\|X_a v\|_W^2+\sum_\ell\|\ell\|^2\|v_\ell\|_W^2 ,
$$
where $v_\ell$ are its orthogonal components in the joint eigenspaces. Since their squared norms sum to one, some $\|\ell\|^2\le564$.

## Why an intersection point has the required square

Choose $0\ne w$ in this eigenspace. Then
$$
 Yw=\ell\otimes w+a\otimes X_aw.
$$
By symmetry all its slots lie in $\operatorname{span}(\ell,a)$. If $\ell=0$, then $Yw$ is a nonzero multiple of $a^{s+1}$, with exponents denoting tensor powers. The equation $mYw=92w$ and symmetry of $w$ imply $w$ is a multiple of $a^s$. Thus $w$ is a joint eigenvector and the result follows as in [the original circle argument](Circle.md).

Otherwise write $b=\ell/\|\ell\|$ and $t=\sqrt{564-\|\ell\|^2}$. Inserting $b$ gives $\partial_bYw=\|\ell\|w$ and $mX_bw=92\partial_b w$. The trace equation therefore says
$$
 \partial_a^2Yw=\frac{t^2}{\|\ell\|^2}\partial_b^2Yw .
$$
This determines all components with two or more $a$ slots from the first two.

For $t>0$ the two independent tensors $x_\pm^{s+1}$ with $x_\pm=\ell\pm ta$ solve this recurrence. Write $Yw=A x_+^{s+1}+B x_-^{s+1}$. Inserting $b/\|\ell\|$ gives $w=A x_+^s+B x_-^s$. Hence
$$
 0=A(x_+*x_+-92x_+)\otimes x_+^{s-1}
  +B(x_-*x_--92x_-)\otimes x_-^{s-1}.
$$
The last powers are independent. Every point occurring with nonzero coefficient has the required square, and at least one occurs.

For $t=0$ the two solutions are $\ell^{s+1}$ and the derivative of $(\ell+ha)^{s+1}$ at $h=0$. If the derivative occurs, compare the terms with one $a$ among the last $s-1$ slots in $mYw=92w$. This gives $\ell*\ell=92\ell$. If only the pure power occurs, the same conclusion follows immediately.

This proves existence even in the tangent case. The [stronger result](TwoForms.md) explains when the exceptional matrix too must commute.

## Where the symmetry enters

For the table under study, the [sharp equality theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) applied to $e=(x+\omega)/48$ shows that $F_x:y\mapsto x*y$ has a 96,256-dimensional eigenspace at 1. Every nonzero entry of the multiplication tensor in an adapted orthonormal basis uses either zero or two indices from it. Reversing the signs of these coordinates multiplies each nonzero entry by $+1$. This explains directly why the resulting linear map preserves the multiplication table. The [three-input calculation](../ThreeInputs/ThreeInputs.md) relates this to the original missing-direction test.
