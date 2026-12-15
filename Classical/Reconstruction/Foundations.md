# Three preliminary lemmas

Write $`P=\omega^\perp`$ and $`F_x y=x*y`$ for the projected product on $`P`$. The coefficients of the four mixed trace identities are displayed at the start of [Recovery](Recovery.md). The arguments below explain the dependence on those identities. Readers willing to grant the repeated-input fifth formula may omit §1.

## 1. Getting the repeated-input fifth trace

Let $`C`$ be the trace of the product of five primary multiplication matrices. Let $`D`$ be the cyclic sum on the right of the fifth formula in [Recovery](Recovery.md). For a tensor $`T`$ put $`U(T)=T+T^{(12)}`$. We need only $`U(C-D)=0`$. Cyclicity then gives antisymmetry under each adjacent swap, so $`C-D`$ vanishes whenever two inputs coincide.

To calculate the squared norm of $`U(C-D)`$ contract two copies with the five input slots paired. A trace is a cycle of cubic tensors. An inner product joins two ends. After removing metric vertices each scalar term is a trivalent graph. A closed metric loop contributes $`\dim P`$. Each other graph with at most eight vertices has a cycle of length at most four. Otherwise the first two levels around a vertex would contain $`1+3+6=10`$ distinct vertices. Contract the short cycle using the corresponding trace identity, which reduces the number of cubic vertices.

Terms with ten vertices occur only when both factors are pentagons. In the two orders under consideration, labels 1 and 2 are adjacent in both pentagons. The two edges so labelled and the two joining edges form a square. After a single reduction the preceding argument applies. Thus the squared norm depends only on the short trace laws.

Here are two ways to finish. Its value agrees with the standard positive real Griess table, where it vanishes by [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16) after conversion to the primary normalization. Alternatively put $`\widehat C=3^{5/2} C`$ and $`\widehat D=3^{5/2}D`$. The [integer contraction](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/AxisMoments/FifthFromRanks.md) gives the same value
```math
60\,315\,403\,447\,894\,794\,439\,968
```
for the three pairings of $`U(\widehat C)`$ and $`U(\widehat D)`$ with themselves and each other. Subtracting gives zero. Positivity turns that scalar equality into the tensor identity. The accompanying scripts reproduce the integer calculation with the fifth-order reduction disabled. There is no claim that the alternating part vanishes.

## 2. Positivity of the commutator form

Define $`K(M)=\sum_i F_i M F_i`$ for an orthonormal primary basis. If $`a_0,b_0`$ are the primary parts of $`a,b`$, write $`Z(a,b)=a_0 b_0^t-b_0 a_0^t`$. In the splitting into $`\mathbb R\omega`$ and $`P`$, the commutator $`[L_a,L_b]`$ kills $`\omega`$ and restricts to $`(K+I/3)Z(a,b)`$. The scalar correction comes from the off-diagonal column $`a_0/\sqrt3`$ of multiplication by $`a_0`$.

The matrix coefficient of $`K^2`$ between $`x\otimes y`$ and $`z\otimes t`$ equals $`\operatorname{tr}(F_xF_zF_tF_y)`$ by contracting indices. Antisymmetrizing in the two tensor factors and inserting the fourth trace yields
```math
 K^2=(496/3+116)K+(965/9-40/3)I
```
on skew matrices. Its two possible eigenvalues are $`845/3`$ and $`-1/3`$. Since $`K`$ is self-adjoint, $`K+I/3`$ is positive semidefinite there. Consequently
```math
 (ac,bd)-(ad,bc)=
 \tfrac12\langle Z(c,d),(K+I/3) Z(a,b)\rangle
```
defines a positive semidefinite form on the **whole** exterior square. The diagonal value is $`(a^2,b^2)-\|ab\|^2`$. If it vanishes then $`[L_a,L_b]=0`$. In particular if $`e^2=2e`$, all eigenvalues of $`L_e`$ lie in $`[0,2]`$, and $`ev=0`$ implies $`[L_e,L_v]=0`$.

## 3. The bound four and the sign at equality

We include the calculation so that the proof can be read without the [earlier axis note](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md). Let $`e^2=2e`$, $`c=2(e,e)`$ and exclude $`0,\omega`$. Set
```math
 x=e-c\omega/24,\quad u=(x,x)=c(24-c)/48,\quad
 t=c/12,\qquad x*x=ax,\quad a=2-2t.
```
Invariance gives $`(e,\omega)=(e,e)`$, so $`0<c<24`$. For $`X=F_x`$ the primary traces of powers zero through five are
```math
 196883,\quad 0,\quad \tfrac{13858}3 u,\quad 899au,\quad
 \tfrac{644}3a^2u+\tfrac{2050}9u^2,\quad
 \tfrac{175}3a^3u+\tfrac{1075}9au^2 .
```
On the complement of $`e,\omega-e`$ the eigenvalues $`h`$ of $`L_e`$ are those of $`X+tI`$ with the line through $`x`$ removed. Substitution gives
```math
 1024\sum_h h(h-1/16)^2(h-1/2)^2
 =(2c-1)(17298+4053c+6946c^2-432c^3+224c^4).
```
The quartic is positive since $`6946-432c+224c^2`$ has negative discriminant. Thus $`c\ge1/2`$. At a unit maximum $`p`$ of the full cubic of value $`M>0`$, differentiation gives $`p^2=Mp`$, so $`e=2p/M`$ has $`c=8/M^2`$. Hence $`M\le4`$.

At $`c=1/2`$ the transverse eigenvalues must be $`0,1/2,1/16`$. The dimension and first two moments give respective multiplicities $`96255,4371,96256`$. The two omitted lines contribute a zero and a two. To see the sign directly, denote the three transverse spaces by $`Z,H,W`$. On $`\mathbb R x,Z,H,W`$ the eigenvalues of $`X`$ are
```math
 a=23/12,\quad s=-1/24,\quad b=11/24,\quad r=1/48 .
```

For a unit $`z`$ from $`H`$ or $`W`$ set $`Y=F_z`$, $`Xz=vz`$. A pair of transpose blocks of $`Y`$ between $`X`$-eigenvalues $`i,j`$ contributes its total squared matrix norm times
```math
 V(i,j)=(1,(i+j)/2,(i^2+j^2)/2,ij)
```
to the list of traces of $`Y^2,XY^2,X^2Y^2,XYXY`$. Count a diagonal block once. On inserting the four trace laws the total is
```math
 \left(\tfrac{13858}3,899v,
 \tfrac{496av+148v^2}{3}+\tfrac{965u}{9},
 \tfrac{992v^2}{3}-116av+\tfrac{40u}{3}\right).
```
Subtract $`(2v^2/u)V(a,v)`$ for the primary line through $`x`$. Multiplication by any member of $`Z`$ preserves each energy by §2. For $`v=b`$ only $`ZH,HH,HW,WW`$ remain. Their feature vectors are independent. The polynomial $`(i-b)(j-b)`$ isolates $`WW`$, and on the other three a quadratic polynomial in the other endpoint separates the three distinct values. The unique squared norms in the indicated order are
```math
 (78660/47,\ 0,\ 0,\ 2944).
```
The zero at $`HW`$ excludes all $`HHW`$ coefficients. Now take $`v=r`$. Only $`ZW,HW,WW`$ remain and the first three features suffice. The answer is
```math
 (1636335/376,\ 2139/8,\ 0).
```
Thus $`WWW`$ vanishes too. All cubic coefficients with an odd number of $`W`$ entries vanish, including those involving $`\omega`$ by orthogonality. Negating $`W`$ and fixing its perpendicular preserves multiplication. This shorter sign calculation uses the fifth law only for the diagonal spectrum calculation above.
