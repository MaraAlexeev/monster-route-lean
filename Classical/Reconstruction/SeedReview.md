# Three coordinates suffice

**Proposed proof for review.** Under the trace and positivity assumptions of [Recovery](Recovery.md), a metric copy of $`J_3`$ extends to $`J_{24}`$. For this extension the fifth trace on the diagonal suffices. The argument does not supply the initial $`J_3`$.

Keep the notation of [Border](Border.md), with $`n=3`$, $`H=I_3`$, $`W=J_3^\perp`$. The preliminary commutation identities, positivity of $`T_{P_u}`$ and positivity of $`Q`$ on exterior pairs all hold exactly as there. We replace the four-index argument.

## 1. Separate the sizes of the changes

Complexify $`W`$ with its positive Hermitian form. Split $`X_{ij}=T_{S_{ij}}`$ into components $`X_{ij}(t)`$ shifting a joint $`H_i=T_{P_i}`$ weight by $`t(e_i-e_j)`$. These are all possibilities by commutation with the spare and the pair sum. The adjoint of $`X_{ij}(t)`$ is $`X_{ji}(t)=X_{ij}(-t)`$. With three distinct indices,
```math
 [X_{ij}(t),X_{jk}(s)]=\mathbf1_{t=s}\,tX_{ik}(t).
```
Indeed $`[X_{ij},X_{jk}]=[H_i,X_{ik}]`$ and the two shifts on the left are linearly independent directions, so comparison of each total displacement proves the formula.

For each $`t>0`$ occurring put $`E_{ij}^{(t)}=X_{ij}(t)/t`$. Then $`[E_{ij},E_{jk}]=E_{ik}`$ at this size. All other off-diagonal brackets involving three distinct indices vanish except those determined by skew symmetry, since a reversed arrow changes the sign of the shift parameter. Different positive sizes commute even on the same unordered pair. To see this, express one arrow as the bracket through the spare index and use Jacobi. The zero components commute with all arrows by the same argument and with each other directly.

At one size put $`D_{ij}=[E_{ij},E_{ji}]`$. Jacobi on $`E_{ij},E_{jk},E_{ki}`$ gives $`D_{ij}+D_{jk}=D_{ik}`$. Commuting $`D_{ij}`$ with arrows on the other two pairs gives the ordinary diagonal differences by Jacobi, and the bracket expression for $`E_{ij}`$ gives $`[D_{ij},E_{ij}]=2E_{ij}`$. Thus the $`D_{ij}`$ commute with each other too. This is a representation of $`\mathfrak{sl}_3`$ with matrix units exchanged by adjoint.

The operators $`H_i`$ act on every arrow by the standard diagonal bracket times its size. Subtracting these scaled traceless diagonal actions from $`H_i`$ leaves commuting self-adjoint operators centralizing all the arrows and the zero components. Split these central actions, then decompose orthogonally into irreducibles for the commuting simple Lie algebras. By ordinary highest-weight theory each piece is a tensor product of irreducibles. Use the polynomial extension of each factor to $`\mathfrak{gl}_3`$ with highest weight $`(a+b,b,0)`$, $`a,b\ge0`$, and set $`d=a+2b`$. Absorb the scalar adjustments into a symmetric $`F`$. On the piece,
```math
 T_D=\operatorname{tr}(FD)I+\sum_t t\rho_t(D),\qquad
 T_H=hI,\quad h=\operatorname{tr}F+\sum_t t d_t.                   \tag{1}
```
Omit trivial factors. On every factor a rank-one projection has zero among its eigenvalues by the last highest-weight coordinate and orthogonal conjugacy. Taking a tensor product of those zero vectors shows $`F\ge0`$ by positivity. No rotation of the ambient table is assumed.

## 2. A measured quantity with value zero

For traceless symmetric $`D`$ and $`k=2,3`$, let $`A_k`$ denote the average of $`\operatorname{Tr}T_D^k`$ over orthogonal conjugates of $`D`$, divided by $`p_k=\operatorname{tr}(D^k)\ne0`$. Write $`A_k[h^j]`$ for the same quantity inserting $`T_H^j`$. Then
```math
 A_2[h]-\tfrac74 A_3+\tfrac34 B=0,\qquad B=-\tfrac12\operatorname{Tr}_W [H_1,X_{12}]^2=277.       \tag{2}
```
Indeed put $`X=S_{12}`$, $`Y=P_1-P_2`$. On the full algebra $`[L_Y,L_X]=2[L_{P_1},L_X]`$. Thus before subtracting the corner the commutator value is $`\operatorname{Tr}(L_X^2L_Y^2-L_X L_Y L_X L_Y)/4=282`$ by the fourth law. On the corner $`[L_{P_1},L_X]`$ acts by infinitesimal plane rotation on symmetric matrices with speeds one and two on two real planes, contributing 5.

For the diagonal terms use the padded comparison of Border §3, valid in any dimension. In that comparison one has 21 ordinary copies, 4096 shifted copies, rank-one scalar actions and constant scalar actions. The first equality holds on each of these terms, with $`B`$ counting the fourth powers of the natural coefficients, totaling $`21+4096/16=277`$.

## 3. Separate each contribution in (2)

Use normalized traces on each tensor piece and multiply by its dimension at the end. For traceless $`D`$, all Lie factor actions have normalized trace zero. Their quadratic traces are rotation invariant, while the average of $`\operatorname{tr}(FD)`$ is zero. Consequently the averaged quadratic and cubic terms add separately across (1), including the scalar part. Commutator squares also add because each commutator is traceless.

For the scalar part let $`F_0=F-(\operatorname{tr}F)I/3`$. Its contribution to $`A_2`$ is a positive constant times $`\operatorname{tr}F_0^2`$. Its $`A_3/A_2`$ ratio when nonconstant is
```math
 \tfrac{12}{7}\frac{\operatorname{tr}F_0^3}{\operatorname{tr}F_0^2}
 \le\tfrac47\operatorname{tr}F\le\tfrac47 h.
```
Indeed the rotation averages at degrees two and three are separately invariant in each traceless argument, hence proportional to the power traces. Calibrate on a rank-one projection by the spherical formulas of Border. For the inequality write the largest eigenvalue of $`F_0`$ as $`l>0`$ and the other two as $`-l/2\pm r`$. The ratio of the two power sums is at most $`l/2\le\operatorname{tr}F/3`$. Equality throughout requires rank one and no other factors.

For a nontrivial Lie factor write $`\operatorname{tr}_{\mathrm{norm}}\rho(D)^k=I_k p_k`$ on traceless inputs, $`I_2>0`$. The ratio is
```math
 R=\frac{I_3}{I_2}
 =\frac{(a-b)(2a+b+3)(a+2b+3)}{5(a^2+ab+b^2+3a+3b)}
 \le \frac{2d+3}{5}.
```
For a verification use the [Weyl character formula](https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec_full.pdf#page=140) with $`x`$ the eigenvalues of $`D`$, $`y`$ the traceless shift of $`(a+b+2,b+1,0)`$ and $`y_0=(1,0,-1)`$. Divide $`\det(e^{z x_i y_j})`$ by the two Vandermondes and its leading power $`z^3`$, normalizing the constant to one. The next three coefficients are separately symmetric homogeneous polynomials in $`x,y`$ of degrees one, two and three, respectively. Hence the first vanishes and the next two are constants times $`p_k(x)p_k(y)`$. Divide the series by its counterpart at $`y_0`$ and calibrate both constants on the natural representation. This gives the ratio above by expanding $`p_3(y)/(p_2(y)-2)`$. For the bound the difference of cross products after removing the common 5 is $`3a^2b+9ab^2+6b^3+21ab+24b^2+18b`$.

The commutator contribution is $`t^4 I_2`$, since the skew matrix $`[P_1,S_{12}]`$ has eigenvalues $`i,-i,0`$. Thus the factor contributes
```math
 t^2 I_2\left(h-\tfrac74 t R+\tfrac34 t^2\right).
```
As $`h\ge td`$, the parenthesis is strictly positive when $`d\ge4`$ or $`R\le0`$. The only remaining factors are $`\operatorname{Sym}^a`$ for $`a=1,2,3`$.

## 4. Norton on two vectors rules out the larger symmetric powers

On the indicated factor take the normalized symmetric tensors $`v_1=e_1^a`$, $`v_2=e_1^{a-1}e_2`$. Test $`Q`$ on $`S_{23}\wedge v_1,S_{13}\wedge v_2`$, tensoring each vector with the same spectator vector. Use the Hermitian extension of positivity. Average over an orthonormal spectator basis, and choose a coordinate frame diagonalizing $`F`$. Average over permutations of this frame, with the chosen factor vectors defined in each new frame. Put $`s=(h-at)/3`$. The following matrix is positive semidefinite:
```math
 \begin{pmatrix}
 4s & \sqrt a\,t(1-t)\\
 \sqrt a\,t(1-t)&4s+(a-1)(2t-t^2)
 \end{pmatrix}.                                                    \tag{3}
```
Indeed $`S_{23}`$ kills $`v_1`$ on this factor and $`\rho(S_{13})v_2`$ has squared length $`a-1`$. The cross term uses $`\rho(S_{12})v_1=\sqrt a\,v_2`$ and $`\rho(S_{13})v_1=\sqrt a\,\rho(S_{23})v_2`$. The other factors have trace zero on swaps, and their squared lengths enter the two diagonal entries with a minus sign. Discarding these losses preserves positivity. The spectator terms in the cross entry vanish by orthogonality and zero traces.

The needed inequality is $`4s/t\ge (7-2a)/5-t`$. For $`a=1`$ it follows from (3). For $`a=2,3`$ it is strict. Indeed a nonnegative right side requires $`0<t\le(7-2a)/5`$. Substituting that right side for $`4s/t`$ into the determinant of (3) divided by $`t^2`$ gives $`-11/25+t/5`$ or $`-54/25+6t/5`$, respectively, both negative. The determinant is increasing with the nonnegative variable on this range.

All contributions in (2) are therefore nonnegative. Equality permits only scalar pieces as in Border and natural factors with $`h=(7t-3t^2)/4`$. Two natural factors on one piece are impossible since $`h\ge t_1+t_2`$ while $`h<7\min(t_1,t_2)/4`$. Alongside one natural factor $`F`$ must be constant by the scalar equality. The resulting actions descend to the real space directly. For each size and each $`i`$, any product $`E_{ij}E_{ji}`$ with $`j\ne i`$ gives the real projection onto the corresponding standard coordinate space across all copies of this size. The real matrix units identify their orthonormal bases. On the remaining space all operators commute.

## 5. Finish the count and extension

We now have precisely the scalar and natural types of Border §4 before its final count. In its notation $`T_4=B`$. Subtract $`T_4p_4`$ from the fourth diagonal trace to obtain $`S_4M_4`$. As there, $`A_3[h]`$ determines $`T_5`$ and the fifth diagonal determines $`S_5`$. Since $`S_4[h]=S_5`$, the $`H`$-weighted fourth trace now gives $`T_4[h]`$ by subtraction. All weighted traces here come from diagonal powers of $`D+zH`$ by commutation. The last three steps of Border §4 yield $`T_k=21+4096/2^k`$ through $`k=8`$, so its nonnegative polynomial forces $`t=1,1/2`$ with multiplicities 21 and 4096.

The proof of [Completion](Completion.md) applies at three since a constant scalar has $`s\le2/3<1`$, a common perpendicular exists, $`p_3`$ can be nonzero and the two natural energies differ. For the final trace test with $`y\in\ker L_H`$, the operators $`L_y,L_D,L_H`$ commute, so diagonal powers of $`D+zH+wy`$ again suffice. This realizes the full corner preserving the original three coordinates.

## A caution about prescribed tangents

Even in standard Golay coordinates the last star norm test of [SignReview](SignReview.md) is not automatic for a prescribed list. Use $`p_2`$ equal to the normalized sum of the two shortest-line vectors in directions $`(e_1\pm e_2)/\sqrt2`$. They annihilate each other and $`p_2^2=2(P_1+P_2)`$. Take $`p_j=S_{1j}`$ for $`j>2`$. Then $`p_2p_j=0`$ for all those $`j`$. This does not rule out choosing a different list.

## Why the same moment argument stops at two

There is no spare index in §1 for $`J_2`$, and the cubic power trace of a traceless input vanishes. Here is a specific obstruction even to using **all** corner words through degree five and positivity of $`Q`$ on corner–complement pairs. It uses nonnegative real weights on blocks. It does not produce an actual finite-dimensional table.

Write $`D=zI+A`$ on two coordinates with $`A`$ traceless. Use natural blocks $`hzI+tA`$ and scalar blocks $`hz+r u^t A u`$ averaged over unit $`u`$. The padded comparison starts with 22 natural blocks $`(h,t)=(1,1)`$, 4096 at $`(5/8,1/2)`$, constant scalar blocks at $`h=1/8`$ and zero, and rank-one scalar blocks with $`r=h`$ having positive density throughout $`0<h<2`$ by spherical projection.

The natural block satisfies the exterior positivity test if $`0<h<2`$, $`0\le t\le h`$, $`t^2\le h`$, $`t^2(2-h)\le h^2`$. Indeed in the three slots $`I\wedge w,Y\wedge Yu,X\wedge Xv`$ for $`Y=\operatorname{diag}(1,-1)`$, $`X=S_{12}`$, its matrix tensored with the identity is
```math
\begin{pmatrix}h(2-h)&t(2-h)&t(2-h)\\
t(2-h)&2h-t^2&t^2\\
t(2-h)&t^2&2h-t^2
\end{pmatrix}.
```
Scalar blocks with $`0\le r\le h\le2`$ satisfy it by Cauchy applied to the positive scalar functional of mass $`h`$. All these blocks also preserve commutation of commuting inputs.

Use sums with weights, writing $`N,S`$ for the two types. It suffices to preserve the following moments.
```math
\begin{array}{ll}
 M_j=\sum_S h^j+2\sum_N h^j &(0\le j\le5),\\
 A_j=\sum_S r^2h^j+4\sum_N t^2 h^j &(0\le j\le3),\\
 C_j=\sum_S r^4h^j,\quad B_j=\sum_N t^4h^j &(0\le j\le1).
\end{array}
```
Indeed odd numbers of traceless inputs have zero trace after averaging, the quadratic scalar average for $`Y`$ is $`1/2`$, and the two fourth-order block contributions are fixed separately for every word.

Here is a small deformation preserving these numbers. Perturb the first natural type to $`(1+\epsilon/22,1-\epsilon/110)`$ and solve for the other type by keeping $`B_0,B_1`$ fixed, first determining its $`t`$ and then $`h`$. The two derivatives of $`(h,t)`$ at zero, multiplied by their respective counts, are $`(1,-1/5)`$ and $`(-56/5,8/5)`$. For small positive $`\epsilon`$ both satisfy the displayed strict inequalities and neither is ordinary.

1. Restore $`A_{2+j}-C_j`$ for $`j=0,1`$ by adding a scalar block with $`h=u`$, $`r^2=9u^2/10`$. The natural changes have derivatives $`-51/10,-93/80`$. Thus take $`u`$ equal to the ratio of the second change to the first, tending to $`31/136`$, and weight equal to the first deficit divided by $`r^2(u^2-r^2)`$.
2. Restore $`M_{2+j}-A_j`$ for $`0\le j\le3`$ by varying constant scalar blocks. These are moments of the measures with weights $`h^2-r^2`$ for scalars and $`2h^2-4t^2`$ for naturals. The desired change in the constant scalar measure with weights $`h^2`$ is a four-moment vector vanishing at zero. Its derivative on a test polynomial $`f`$ is
   ```math
   -\left.\frac{d}{d\epsilon}\right|_0\sum_N (2h^2-4t^2)f(h)-\frac{314432}{2883}f(31/136),
```
   where the last term compensates for step 1. At $`(h-1/8)^2`$ and $`h(h-1/8)^2`$ the respective values are $`970247/230640`$ and $`13807/3720`$. Both are positive and the second divided by the first is $`v=856034/970247\in(0,2)`$.

   To realize this vector exactly, use two point masses $`m\delta_q+\epsilon b\delta_z`$ in place of the initial positive constant mass at $`q_0=1/8`$, leaving the zero blocks alone. Here masses absorb $`h^2`$. Solve the zeroth and first moments for $`m,q`$ near the initial mass and location. On the remaining two test polynomials above divide the equations by $`\epsilon`$. The first atom has a double zero on both tests at $`q_0`$, so at zero the left sides for the change become $`b(z-q_0)^2(1,z)`$. These have an invertible Jacobian at the solution $`z=v`$, $`b>0`$. The implicit function theorem yields positive masses for small positive $`\epsilon`$.
3. The remaining six discrepancies can be removed by the rank-one scalar measure. Indeed prescribe its moments of orders zero and one to restore $`M_0,M_1`$ and of orders two through five to restore $`A_0,\dots,A_3`$. The differences fixed in steps 1–2 stay fixed. Such small variations are possible by multiplying the initial density by one plus a small polynomial of degree at most five. Its moment Gram matrix is positive definite on the interval, and the perturbed density stays positive.

Thus even after restricting the operator models to the expected scalar and natural shapes, these averaged tests do not force the needed ordinary copies at size two. An argument exploiting integer multiplicities, additional products or other consequences of the full traces could still work.
