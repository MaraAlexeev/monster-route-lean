# Two states can force three coordinates

[Geometry of equal divisions](EqualDivisions.md) · [Why the charge is integral](ModeDet.md) · [Boundary example](SplitTests.md#a-family-at-the-boundary)

**Classical proof proposal · 12 December 2026.** AI-generated for human review. This test avoids the smoothness and dimension assumptions in the geometric argument. It leaves the existence of the pair open.

In the oscillator model take the products of coordinates one and two, and of coordinates one and three. Squaring either state singles out the energy of its two coordinates. Each of the original states has half its energy in the plane picked out by the other. Multiplying the two states gives the product of coordinates two and three.

The calculation below runs this argument backwards. We can test two states before we have any coordinates. If their squares and their product meet three conditions, then the multiplication on six states is exactly that of symmetric matrices of order three. A positivity argument makes the charge per coordinate an integer. There is a gap between one and two.

**[Follow-up](FirstCoordinate.md#the-failed-product-that-points-to-a-third-family).** The first two rows alone can hold with zero product. The example leads to three different coordinate families. A [second test](CoordinateQuartic.md) starts from one stress and measures the square of one direction.

## The test

Work in the real weight-two space of a unitary VOA of CFT type with $V_1=0$, compact real form and vacuum norm one. Use $xy=x_{(1)}y$ and the invariant positive inner product. Take **unit** vectors $x,y$ and a real number $\lambda>0$. Require

$$
 \begin{aligned}
 (x^2)^2&=\lambda x^2, & (y^2)^2&=\lambda y^2,\\
 x^2 y&=(\lambda/2)y, & y^2 x&=(\lambda/2)x,\\
 \|xy\|^2&=\lambda/4 .
 \end{aligned}
$$

Here $x^2 y$ means $(xx)y$. In the first row neither square vanishes since $(x^2,\omega)=(y^2,\omega)=2$. Pairing with the total stress $\omega$ gives $\lambda=\|x^2\|^2=\|y^2\|^2$.

**Claim.** Necessarily $\lambda=4/c$ for a positive integer $c$. In particular **$\lambda>2$ forces $\lambda=4$** and a circle of real stresses of central charge one. Under the additional hypotheses of holomorphicity, strong rationality and central charge 24, this is the input to the [project's proposed moving-stress proof of Moonshine](../Notes/HairMoving.md). The local proof through the circle and that global identification are separate arguments.

Conversely any symmetric three-coordinate table with form $c\operatorname{tr}(AB)/2$ and product $AB+BA$ gives such a pair. Take the off-diagonal units $12,13$ divided by $\sqrt c$. Thus the known real oscillator table gives $\lambda=4$. The complex six-plane example in the link above gives $\lambda=2$ and has no charge-one stress.

## Recovering the common coordinate

Put $c=4/\lambda$, $X=\sqrt c\,x$, $Y=\sqrt c\,y$ and

$$
 e=X^2/2,\qquad g=Y^2/2,\qquad Z=XY.
$$

Then $e^2=2e$, $g^2=2g$, so $e,g$ are stresses. Both have squared norm $c$. The second row gives $eY=Y$ and $gX=X$, and $\|Z\|^2=c$.

Write $H_u=u_1$, $D_u=u_0$ in ordinary VOA modes and use $\partial$ for translation. For a stress $a$ on weight two, $H_a$ is nonnegative and has upper bound two. Indeed $\|D_a v\|^2=2(H_a v,v)$ since $a_2v=0$, and the same holds for $\omega-a$. Now $(eX,X)=2c$ forces $eX=2X$ and $D_e X=\partial X$. Likewise $gY=2Y$ and $D_gY=\partial Y$. The weight-two multiplier $H_X$ therefore commutes with $H_e$, and $H_Y$ with $H_g$. In particular $eZ=gZ=Z$. Note that $X,Y$ are automatically perpendicular.

**The length of the product controls its next mode.** For any real weight-two states $u,v$ one has $\|u_0v\|^2=(u^2,v^2)$ by $[u_2,u_0]=(u^2)_1$. Here $\|X_0Y\|^2=2c$ and $\|D_e Z\|^2=2c$. Also $e_2 X_0Y=2Z$ by the mode commutator and $D_eX=\partial X$. The two vectors thus have inner product $2c$, giving

$$
 X_0Y=D_e Z .
$$

Consequently $2Y=[X_2,X_0]Y=X_2 D_e Z=2XZ$. Exchanging the two states gives $YZ=X$. Applying the same length argument to $Y,Z$ gives $Y_0 Z=D_g X$, since $(Y^2,Z^2)=2c$.

**The square of the third state determines the overlap.** On weight two the commutator $[H_u,H_v]=(D_u v)_2+H_{uv}$ gives

$$
 \begin{aligned}
 2(e-g)&=[X_1,Y_1]Z=(H_e-I) Z^2,\\
 H_e Z^2&=[X_2,Y_0]Z=X_2D_g X=(2I-H_g)X^2=4e-2eg .
 \end{aligned}
$$

For the first line $(D_e Z)_2 Z=(H_e-2I)Z^2$ follows by commuting $H_e$ with $H_Z$. For the second use that $D_g$ is a derivation, $X_2X=0$ and the same commutator with $g,X$. Subtracting gives

$$
 Z^2=2(e+g-eg),\qquad H_e^2g=2H_e g .
$$

The latter identity comes from applying $H_e$ to the first formula and comparing with $4e-2eg$. By symmetry $H_g^2e=2H_g e$.

Set $p=eg/2$, $q=e-p$, $r=g-p$. Then $ep=gp=2p$. Hence $D_e p=\partial p$ and $H_p$ commutes with $H_e$. It follows that $p^2=H_p H_e g/2=H_e H_p g/2=2p$. Thus $p,q,r$ are pairwise perpendicular stresses with products zero. Their squared norms are all $c/2$, since $(p,e)=(g,e)=(g,X^2)/2=c/2$.

Finally $pX=H_X H_e g/2=H_e H_X g/2=X$ and likewise $pY=Y$. We have $Z^2=2(q+r)$, so $(pZ,Z)=0$, forcing $pZ=0$. Subtracting from the known $e,g$ actions completes the table.

| State | Its square | Stresses acting with eigenvalue one |
|---|---|---|
| $X$ | $2(p+q)$ | $p,q$ |
| $Y$ | $2(p+r)$ | $p,r$ |
| $Z$ | $2(q+r)$ | $q,r$ |

The remaining products are $XY=Z$, $YZ=X$, $ZX=Y$. The joint energy labels separate all six states. This proves the asserted table directly, without a hypothesis on how any other state decomposes.

## Why the threshold matters

The [mode determinant argument](ModeDet.md) produces a state of squared norm $n!\prod_{j=0}^{n-1}(c-j)$ for every positive integer $n$. For nonintegral $c$ the choice $n=\lfloor c\rfloor+2$ is impossible. Only $n=2,3$ are needed to exclude $0<c<2$ except for one. At one, for example,

$$
 p\cos^2 t+q\sin^2 t+X\sin t\cos t
$$

is the desired family of charge-one stresses.

**The next existence problem.** The first two rows of the test force $\|xy\|^2\le\lambda/4$ even without the third. Indeed $e_2X_0Y=2Z$ still holds, so projecting $X_0Y$ onto $D_eZ$ costs $2\|Z\|^2$ out of $2c$. The last equation asks for equality. Can the global hypotheses force a pair satisfying the first two rows with $\lambda>2$ for which this projection uses the whole norm? Neither a large tangent space nor a choice of automorphism is built into this question.
