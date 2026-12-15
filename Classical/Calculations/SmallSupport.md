# Three states supported on at most two units of charge

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. Assume a compact real form of a strongly rational holomorphic VOA of CFT type, central charge 24, with zero weight one. Use the positive form and normalization of [TriangleAlgebra](../AxisMoments/TriangleAlgebra.md). All uses of earlier project arguments are conditional on those proposals.

Take a real stress $a^2=2a$, of charge $C=2(a,a)$. Put $A=\ker(L_a-2)$ in weight two. These are the states with all their energy in this portion of the theory. They form a subalgebra with unit $a/2$.

**If $C\le2$ and $\dim A\ge3$, there is a real Ising vector somewhere in the theory.** Existence of such a support is open.

When a split inside $a$ is nearly even, multiplication forces every additional state to have energy nearly one for each half. The discrete series below charge one has a gap near energy one which is too large. At equality with two charge-one parts, the additional state gives a circle of splittings.

## 1. What the multiplication forces locally

Let $F(x)=(x^2,x)$ for unit $x\in D=A\cap a^\perp$. At a maximum $y$ on this sphere write $T=F(y)\ge0$. Then
$$
 y^2=4a/C+Ty,\qquad p=(c/C)a+\alpha y,\qquad
 \alpha^2=c(C-c)/(2C),\qquad \alpha T=2-4c/C.
$$
Take $\alpha>0$ and the unique $0<c\le C/2$ solving the last two equations. Substitution gives $p^2=2p$ and $2(p,p)=c$. Conversely, centering any stress of charge below $C/2$ shows $c$ is the smallest charge of a nonzero stress in $A$.

For a unit eigenvector $x\in D\cap y^\perp$ of $L_y$ write $yx=\lambda x$. Such a vector exists by the dimension hypothesis. The space is invariant since $ay=2y$ and $y^2$ lies in the span of $a,y$. Second variation gives $\lambda\le T/2$. The mean cubic at $-y/2\pm\sqrt3 x/2$ is $-(T+9\lambda)/8$, so $\lambda\ge-T$. Consequently the $p$-energy $h$ of $x$ obeys
$$
            1\ \ge\ h=2c/C+\alpha\lambda\ \ge\ 6c/C-2\ \ge\ 3c-2 .
$$
This needs no assumption that $p$ maximizes the ambient cubic.

For $c<1$ the unitary minimal-model list gives $c=1-6/[m(m+1)]$ with $m\ge3$. The vector $x$ is highest by orthogonality to $p$, grading and the absence of weight one. Among the allowed weights at most one the largest is $(m-1)/(m+1)$. In the formula $h=(k^2-1)/(4m(m+1))$ the endpoint $2m+1$ and the multiple $2m$ are absent, and $2m-1$ occurs. Thus
$$
      1-\frac{18}{m(m+1)}\le h\le 1-\frac2{m+1},\qquad m\le9 .
$$
This excludes the whole infinite tail for the **smallest** local charge.

If $c=1$, then $C=2$ and $T=0$. By oddness and polarization, $uv=2(u,v)a$ throughout $D$. For orthonormal $y,x\in D$ take $p=(a+y)/2$. Then $px=x$, $x^2=2a$, $p(x^2)=4p$ and $\|x^2\|^2=4$. This is the sufficient input of [OneToTwentyFour](../AxisMoments/OneToTwentyFour.md) for two perpendicular Ising vectors.

## 2. What transfers to the full theory

For $c<1$ the global maximum of the full cubic is at least $\sqrt{8/c}$. Its charge is therefore no greater than $c\le14/15$. The [signed gap](../AxisMoments/SignedSpectra.md) needs only indices 6 through 9 here. Index 4 is excluded by the energy-$3/2$ state. Thus the maximum is Ising or Potts. The latter supplies real Ising vectors by [PottsRotations](../AxisMoments/PottsRotations.md). In the former case we have a first axis without locating it in $A$.

At $C=2$, [FourStates](FourStates.md) gives a local argument that avoids the signed gap. **Four states at this charge force Moonshine**, conditional on the earlier charge-$4/5$ and charge-$6/7$ argument and the charge-one circle argument. The count includes $a$. Linear independence is enough. No prescribed products among the other three are assumed.

## 3. Limits

* Two states need not make the tangent space used above nonzero. At $C=1$, two states already give a perpendicular pair by [the elementary ceiling argument](../WeightTwo/double-top/Preliminaries.md).
* For $C>2$ the bound with $6c/C$ still holds. It no longer excludes arbitrarily high minimal indices this way. Also $c$ could exceed one.
* In the reference, a two-coordinate oscillator plane supplies three independent symmetric matrices. Taking the plane through a shortest lattice vector adds its even momentum sum at energy two, independent of the three oscillator states.
* None of the conditions follows just from counting all 196,884 states. One must exhibit a small joint support.
