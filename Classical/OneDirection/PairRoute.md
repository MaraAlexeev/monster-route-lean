# Two orthogonal peaks give all 24 coordinates

**Classical proof proposal for human review · 14 December 2026**

Let $`B`$ satisfy the positive real hypotheses and the four mixed primary trace laws of [the one-direction test](README.md). Write $`f(x)=(x^2,x)`$. Here $`J_{24}`$ denotes the real symmetric matrices of order 24 with product $`DE+ED`$ and inner product $`\operatorname{tr}(DE)/2`$. A peak is a unit vector with $`f(x)=4`$.

**Claim.** Two perpendicular peaks give a metric copy of $`J_{24}`$ with full diagonal $`\omega`$. Equivalently for the input, it suffices to find one unit $`x`$ with

```math
\|x^2-f(x)x\|=2\sqrt2.
```

The proof uses the repeated-input fifth trace deduced in [Foundations](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Reconstruction/Foundations.md). It requires no sixth-degree calculation. Finding either input in every table remains open.

## 1. A direct proof of the slope criterion

The bound and equality criterion also appear in [Slope](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/AxisMoments/Slope.md) for vertex algebras. Here is a two-dimensional proof using the cubic bound $`f\le4`$ on the unit sphere and Norton's inequality, both consequences of the four laws by Foundations.

Write $`t=f(x)`$, $`x^2=tx+\mu y`$ with $`y`$ unit perpendicular to $`x`$ and $`\mu\gt 0`$. The zero case already satisfies the bound. Put $`h=(xy,y)`$, $`n=f(y)`$ and $`z=xy-\mu x-hy`$. Diagonalize the compression of $`L_x`$ to this plane in the frame

```math
u=cx+sy,\qquad w=-sx+cy,\qquad c,s>0,\qquad c^2+s^2=1.
```

The positive off-diagonal entry $`\mu`$ permits this choice, with $`u`$ the larger eigenvector. Since $`(uw,x)=0`$, the plane projection of $`uw`$ is $`ky`$. Then

```math
\mu(c^2-s^2)=cs(t-h),\qquad k=cs(n-\mu)+(c^2-s^2)h,
```

and hence

```math
\mu k=cs\big((x^2,y^2)-\|xy\|^2+\|z\|^2\big)\ge0 .
```

Expanding $`(x^2,y)`$ using $`x=cu-sw`$ and $`y=su+cw`$ gives

```math
\mu=cs\big(c f(u)+s f(w)-k\big)\le4cs(c+s)\le2\sqrt2 .
```

Equality forces $`c=s=1/\sqrt2`$ and both vectors to be peaks. Conversely a peak $`u`$ satisfies $`u^2=4u`$ by differentiation. Orthogonal peaks have $`uw=0`$ by Norton, so $`x=(u-w)/\sqrt2`$ attains equality.

## 2. The common half-energy space has dimension 23

Set $`a=u/2`$, $`b=w/2`$, $`A=L_a`$, $`B'=L_b`$, $`e=a+b`$, $`T=A+B'`$. The stresses $`a,b`$ have squared length $`1/4`$ and annihilate one another. Their operators commute by exterior equality. By Foundations §3, each has its own line at energy 2 and otherwise has three energies

```math
Z=0,\qquad H=1/2,\qquad W=1/16.
```

Joint labels below are in the order $`A,B'`$. Thus $`E=\ker(T-I)`$ is exactly $`HH`$, and $`U=\ker T`$ is $`ZZ`$.

Put $`P=A(A-I/16)B'(B'-I/16)`$. It kills both axis lines and acts by $`(7/32)^2`$ on $`E`$, vanishing everywhere else. The mixed traces are

```math
\operatorname{Tr}(AB')=1271/4,\qquad
\operatorname{Tr}(A^2B')=\operatorname{Tr}(AB'^2)=403/8,\qquad
\operatorname{Tr}(A^2B'^2)=197/32 .
```

Consequently $`\operatorname{Tr}P=1127/1024=23(7/32)^2`$.

Here and below these constants can be reproduced by splitting each factor as $`L_d=L_{d_0}+(d,\omega)I/6`$, $`d_0\perp\omega`$. For primary inputs the full traces of lengths two and three are $`4620(x,y)`$ and $`900(x*y,z)`$, with $`*`$ the projected product. The fourth trace on $`x,y,z,v`$ is

```math
\begin{aligned}
&166\big((x*y,z*v)+(x*v,y*z)\big)-116(x*z,y*v)\\
&\qquad+\tfrac{322}3\big((x,y)(z,v)+(x,v)(y,z)\big)
         +\tfrac{40}3(x,z)(y,v).
\end{aligned}
```

These follow by restoring the scalar line in the four primary rules. For the two axes the scalar shifts are both $`1/24`$, the primary squared norms are $`47/192`$ and the mutual pairing is $`-1/192`$. Their projected products satisfy $`a_0*a_0=23a_0/12`$, likewise for $`b_0`$, and $`a_0*b_0=-(a_0+b_0)/24`$.

## 3. A quadratic polynomial isolates the score

Choose any unit $`p\in E`$ and put $`Y=L_p`$. For either axis, multiplication by an $`H`$ vector takes $`Z`$ to $`H`$, $`H`$ to the axis line plus $`Z`$, and $`W`$ to $`W`$. Indeed the zero space commutes with the axis action, and the zero $`HHH`$ and $`HHW`$ cubic blocks are proved in Foundations §3. Symmetry supplies the other restrictions.

Thus $`pq\in\mathbb Re+U`$ for $`q\in E`$, since the coefficients on the two axis lines both equal $`2(p,q)`$. The unit vector $`\sqrt2 e`$ maps to $`\sqrt2 p`$ and $`Y(a-b)=0`$. Away from $`U\leftrightarrow E`$ and $`\mathbb Re\leftrightarrow E`$, the only allowed joint blocks are $`HZ\leftrightarrow ZH`$, $`WW\leftrightarrow WW`$, $`WZ\leftrightarrow WH`$ and $`ZW\leftrightarrow HW`$.

In an orthonormal eigenbasis of $`T`$ with energies $`t_i`$, sum $`Y_{ij}^2`$ over ordered index pairs with weight

```math
Q(s,t)=(s+t-1)(s+t-1/4)+\tfrac9{16}(s-t)^2 .
```

This vanishes at $`(1/2,1/2)`$, $`(1/8,1/8)`$ and $`(1/16,9/16)`$, covering all the remaining blocks. It is $`9/16`$ at $`(0,1)`$ and $`97/16`$ at $`(2,1)`$. Writing $`S(p)=\sum_{v\in\mathcal B_U}\|vp\|^2`$ for an orthonormal basis, the sum is therefore $`(18S(p)+388)/16`$.

On the other hand, the full traces in the same normalization are

```math
\big(\operatorname{Tr}Y^2,\operatorname{Tr}TY^2,
\operatorname{Tr}T^2Y^2,\operatorname{Tr}TYTY\big)=(4620,1210,542,260).
```

For substitution in §2, $`p`$ is primary, $`e_0=e-\omega/24`$ has squared length $`23/48`$, $`e_0*e_0=11e_0/6`$, $`e_0*p=11p/12`$, and the scalar shift in $`T`$ is $`1/12`$. Expanding $`Q`$ now gives

```math
\frac{18S(p)+388}{16}
=\frac{25}8\cdot542+\frac78\cdot260-\frac52\cdot1210+\frac14\cdot4620
=\frac{205}4 .
```

Thus every unit $`p\in E`$ scores 24. In fact 23 orthonormal vectors from $`U`$ suffice to attain this total. The map $`v\mapsto vp`$ from $`U`$ to $`E`$ has rank at most 23. Use an orthonormal basis of its kernel complement and extend to 23 vectors if needed. The dimension of $`U`$ is at least 276 by the next section.

## 4. The complementary matrices

Put $`\Omega=\omega-e`$ and $`g(v)=L_v|_E`$ for $`v\in U`$. By exterior equality $`L_v`$ commutes with $`T`$, so $`U`$ is a subalgebra and the restriction is well-defined. We first show

```math
\operatorname{tr}g(v)=2(\Omega,v).
```

For $`v\perp\Omega`$ in $`U`$, also $`v\perp a,b,\omega`$. Every term of $`\operatorname{Tr}(P L_v)`$ vanishes. Indeed, after scalar splitting, the longest primary word has the repeated inputs $`a_0,a_0,b_0,b_0,v`$. The repeated fifth formula and shorter laws reduce each contribution to contractions. Cutting the single $`v`$ leaf pairs it with a vector in the closed algebra spanned by $`a,b,\omega`$, giving zero. Since $`P`$ is a nonzero multiple of the projector onto $`E`$, this proves trace zero. Finally $`g(\Omega)=I_E`$ and $`\|\Omega\|^2=23/2`$, proving the formula.

The positive exterior form on $`x\wedge v-e\wedge g(v)x`$ for $`x\in E`$ gives

```math
g(v^2)-2g(v)^2\succeq0 .
```

Taking traces gives $`\operatorname{tr}(g(v)^2)\le2\|v\|^2`$. In the ordinary matrix trace metric all squared singular values of $`g`$ are therefore at most 2. Their sum is $`23\cdot24`$ by §3 summed over a unit basis of $`E`$. The codomain has dimension 276. Thus all 276 squared singular values are 2, and $`g`$ is an isometry from $`C=(\ker g)^\perp`$ onto the symmetric matrices with pairing $`\operatorname{tr}(DE)/2`$.

For $`v\in C`$ the positive defect has trace zero and hence vanishes. Its linear term at $`v`$ in any direction $`u\in U`$ must vanish as well, giving

```math
g(vu)=g(v)g(u)+g(u)g(v).
```

In particular $`v\ker g\subseteq\ker g`$, so invariance gives $`CC\subseteq C`$. The trace formula places $`\Omega`$ in $`C`$.

Finally, for $`x,y\in E`$ we proved $`xy=2(x,y)e+\Pi_U(xy)`$. The projection pairs with $`v\in U`$ as $`(g(v)x,y)`$, so it belongs to $`C`$ and corresponds to $`xy^t+yx^t`$. Now $`e`$, $`E`$ and $`C`$ give respectively the first diagonal, the rectangular block and the complementary symmetric matrices. The metric and all products agree with $`J_{24}`$, and $`e+\Omega=\omega`$.
