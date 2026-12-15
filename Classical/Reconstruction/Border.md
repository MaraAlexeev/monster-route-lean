# Counting the missing coordinates from four or more

**Claim checked on paper.** Let $`B`$ be the positive real algebra of the question, with the stated mixed primary traces through degree four and the diagonal fifth trace. Suppose it contains an isometric copy $`J_n`$ of the real symmetric $`n`$ by $`n`$ matrices with product $`D\cdot E=DE+ED`$ and metric $`\mathrm{tr}(DE)/2`$, for $`4\le n\le24`$. Write $`H=I_n`$ for its stress vector. Its matching to $`\omega`$ is automatic at $`n=24`$ by positivity, since $`(H,\omega)=(H,H)=n/2`$. For every such $`n`$, on $`W=J_n^\perp`$ the action by $`D`$ has precisely

* $`24-n`$ copies of the natural action $`D`$ on $`\mathbb R^n`$,
* 4096 copies of $`D/2+\mathrm{tr}(D)I/16`$,
* one-dimensional actions $`s\,\mathrm{tr}(D)+\delta u^tDu`$ with $`s\delta=0`$ and $`s,\delta\ge0`$.

In particular a corner of size 23 always extends to size 24. For smaller corners the argument here counts the natural copies. Constructing the joint missing corner from them is a separate step.

## 1. Operators on the perpendicular space

Invariance gives well-defined self-adjoint operators $`T_D=L_D|_W`$. We use the positive semidefinite form on the **whole** exterior square, in the convention
```math
 Q(A\wedge x,B'\wedge y)=(A\cdot B',xy)-(Ay,B'x).
```
Indeed this is the bilinear form of the commutator on the two skew tensors of primary parts. With $`Z(A,x)=A_0x_0^t-x_0A_0^t`$ for orthogonal projections to $`\omega^\perp`$, it equals
$`\tfrac12\langle Z(B',y),(K+I/3)Z(A,x)\rangle`$ by direct contraction. The two skew eigenvalues of $`K`$ are among $`845/3,-1/3`$ by the fourth trace, as in [SharpSign §2](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md). This is stronger than nonnegativity just on decomposable wedges. In particular zero Norton energy implies commuting multiplications, and $`L_P\ge0`$ for every rank-one projector $`P`$ by applying it to an eigenvector of $`L_P`$.

Here are details that also check the small endpoint $`n=4`$. Write $`H_i=T_{E_{ii}}`$ and $`X_{ij}=T_{S_{ij}}`$, $`S_{ij}=E_{ij}+E_{ji}`$, in any orthonormal frame. Commuting symmetric matrices have commuting actions by joint diagonalization and Norton equality for orthogonal projectors. Thus $`T_H`$ is central, the $`H_i`$ commute, and $`X_{ij}`$ commutes with $`H_i+H_j`$ and each spare $`H_k`$. Averaging the commutator relation for the commuting matrices $`E_{ii}+E_{kk}\pm S_{ik}`$ and $`S_{ij}\mp S_{jk}`$ gives
```math
 C_{ij}=[H_i,X_{ij}]=[X_{ik},X_{jk}].
```
The calculation of [ShellReview §1](ShellReview.md) for four distinct coordinates is independent of $`n`$. The full traces in orders $`AABB`$ and $`ABCD`$ for $`A=S_{12},B=S_{34},C=S_{13},D=S_{24}`$ are 52 and 50. The $`J_n`$ traces are 4 and 2. The resulting equality of both traces on $`W`$ with 48 gives a vanishing squared Frobenius norm and hence
```math
 X_{ij}X_{kl}=X_{ik}X_{jl}=X_{il}X_{jk}
```
for four distinct indices. Each expression commutes with the diagonal pair sums for that pairing. Together these sums span the four individual $`H`$ operators, so $`C_{ij}X_{kl}=0`$. Rotate the spare plane to get $`C_{ij}(H_k-H_l)=0`$.

Decompose orthogonally into real irreducible spaces for the family. On one such space $`T_H=hI`$ by self-adjointness. Simultaneously diagonalize all $`H_i`$. A nonzero block of $`X_{ij}`$ between distinct weights changes only positions $`i,j`$ and preserves their sum. On that block $`C_{ij}`$ is nonzero, so the initial weight has equal spare entries, say $`s`$. If both entries at $`i,j`$ differ from $`s`$, neither $`X_{ik}`$ nor $`X_{jk}`$ can change that weight for a spare $`k`$, because at least one more spare $`l`$ is available. Their commutator then preserves the weight space, a contradiction. This applies to the target too. Equal entries everywhere cannot move, since that would create a target with two exceptional entries. Thus every change moves a single exceptional entry among the coordinates.

The weight graph is connected by irreducibility. With no changes the entire family commutes by the displayed commutator formula and commutation on disjoint pairs, making the piece one-dimensional. On such a piece express $`T_D=\mathrm{tr}(FD)`$ with $`F`$ symmetric. In a diagonal frame for $`F`$ rotate independently through 45 degrees in two disjoint planes. The disjoint identity implies $`(f_i-f_j)(f_k-f_l)=0`$ for four distinct indices. Thus $`F=sI+\delta uu^t`$ for some real $`s,\delta`$ and a unit vector $`u`$. Positivity gives $`s\ge0`$ and $`s+\delta\ge0`$.

Otherwise all weights have the form $`s\mathbf 1+\delta e_i`$, where $`h=ns+\delta`$, $`\delta\ne0`$. In a rotated frame the same irreducible space still has dimension greater than one. The normalized trace sums
```math
 \frac1{\dim}\sum_i\mathrm{Tr}(H_i-hI/n)^r
 =\delta^r\left((1-1/n)^r+(n-1)(-1/n)^r\right),\qquad r=2,3
```
show continuous dependence of $`\delta`$ and $`s`$ on the frame. During a plane rotation a spare $`H_k`$ is unchanged. Any one of its eigenvalues belongs to $`\{s,h-(n-1)s\}`$, giving at most two possibilities for $`s`$. Therefore $`s`$ is constant. Plane rotations suffice to reach every rank-one projector. Consequently $`U_D=(T_D-s\,\mathrm{tr}(D)I)/\delta`$ sends rank-one projectors to projections that sum to the identity in each frame. They are mutually orthogonal, so $`U_D^2=U_{D^2}`$ by spectral decomposition.

For clarity this actually gives the ordinary natural representation. Polarization gives the Jordan anticommutator law. Put $`E_i=U_{E_{ii}}`$ and $`Y_{ij}=U_{S_{ij}}`$. The law shows $`Y_{ij}`$ has blocks only between $`E_i`$ and $`E_j`$ and $`Y_{ij}^2=E_i+E_j`$. All $`E_i`$ have equal nonzero ranks. For a unit vector $`x_1`$ in $`E_1`$ put $`x_i=Y_{i1}x_1`$ for $`i\ne1`$. Then $`Y_{ij}x_j=x_i`$ by the anticommutator with $`Y_{j1}`$ for $`i,j\ne1`$, and by the square law otherwise. The orthonormal span of these vectors is invariant, hence is the full irreducible space. Thus $`T_D=s\,\mathrm{tr}(D)I+\delta D`$ on this copy.

## 2. A local inequality for every natural copy

Use the form $`Q`$ on $`\xi=S_{23}\wedge x_1-S_{13}\wedge x_2`$. Each diagonal term is $`4s`$. The cross entry is $`\delta-\delta^2`$ since $`S_{23}\cdot S_{13}=S_{12}`$, $`S_{23}x_2=\delta x_3`$ and $`S_{13}x_1=\delta x_3`$. Therefore
```math
 0\le Q(\xi,\xi)=2(4s-\delta+\delta^2).
```
This calculation does not use any product between unknown vectors in the natural copy.

## 3. Numerical comparison requiring no reference algebra

For a symmetric $`24`$ by $`24`$ matrix $`D`$ define a formal sum of traces in each degree $`r\le5`$. Take the trace on $`J_{24}`$, add $`98280\,\mathbb E(2u^tDu)^r`$ for uniform unit $`u\in\mathbb R^{24}`$, and add 4096 traces of $`(D/2+\mathrm{tr}(D)I/16)^r`$ on $`\mathbb R^{24}`$. At degree zero it has dimension 196884. All three terms represent $`I_{24}`$ by the scalar 2. For traceless $`D`$ the last two terms sum, in degrees one to five, to
```math
 0,\quad 2284p_2,\quad 872p_3,\quad
 400p_4+36p_2^2,\quad 200p_5+30p_2p_3,\qquad p_j=\mathrm{tr}(D^j).
```
These are precisely the full primary-input traces after subtracting $`J_{24}`$ as in [ShellReview §1](ShellReview.md). For the lower degrees use $`\mathrm{Tr}_B L_D^2=2310p_2`$ and $`\mathrm{Tr}_B L_D^3=900p_3`$.

To use this comparison without assuming $`J_{24}`$ exists, take any $`D\in J_n`$ and compare with its zero-padded 24-dimensional matrix. The Jordan algebras generated by $`D,\omega`$ and by the padded matrix and $`I_{24}`$ have the same products and pairings of all words, since $`(D,\omega)=(D,H)=\mathrm{tr}(D)/2`$ and the matrix powers stay in the corner. Thus the full diagonal trace formulas for the primary part $`D-\mathrm{tr}(D)\omega/24`$ evaluate just as on the traceless shifted padded matrix. Restoring the scalar shift proves exact agreement of the formal traces on all inputs from $`J_n`$.

Subtract $`J_n`$ from both sides. In the formal comparison, the residual part of $`J_{24}`$ consists of $`24-n`$ natural copies with $`(s,\delta)=(0,1)`$ and a trivial space. The 4096 other 24-dimensional terms contribute 4096 natural copies with $`(s,\delta)=(1/16,1/2)`$ and scalar pieces with $`\delta=0`$. The spherical terms restrict to scalar actions with $`s=0`$, $`\delta=2\|\mathrm{proj}_{\mathbb R^n}u\|^2`$. Their moments are integrated with total mass 98,280. Thus every formal scalar piece satisfies $`s\delta^2=0`$, and each formal natural piece satisfies $`4s-\delta+\delta^2=0`$.

## 4. Separation by measured moments

Let $`S_r[h^j]=\sum_{\mathrm{scalar}}\delta^r h^j`$ and $`T_r[h^j]=\sum_{\mathrm{natural}}\delta^r h^j`$, counting a natural copy once. Omit brackets for $`j=0`$. In both types $`h=ns+\delta`$. For traceless $`D\in J_n`$, averaging the trace with $`r`$ copies of a rotated $`D`$ and $`j`$ copies of $`H`$ gives
```math
 S_r[h^j] M_r(D)+T_r[h^j] p_r,
 \qquad M_r(D)=\mathbb E_{u\in S^{n-1}}(u^tDu)^r.
```
These expressions agree with the formal comparison for $`r+j\le5`$, by taking coefficients in the diagonal trace of $`D+tH`$ and using commutation. Put $`d_r=n(n+2)\cdots(n+2r-2)`$. The spherical moments, by the Gaussian generating function, are
```math
 M_2=2p_2/d_2,\quad M_3=8p_3/d_3,\quad
 M_4=(48p_4+12p_2^2)/d_4,\quad
 M_5=(384p_5+160p_2p_3)/d_5.
```
Set $`c_2=2/d_2`$, $`c_3=8/d_3`$. Since $`p_4,p_2^2`$ are independent already in dimension four, $`S_4,T_4,S_4[h],T_4[h]`$ agree separately with the comparison. Also $`c_r S_r[h^j]+T_r[h^j]`$ agrees for $`r=2,3`$ and all available $`j`$.

The decisive measured combination is
```math
 \begin{aligned}
 &c_2S_2[h]+T_2[h]-\tfrac{n+4}4(c_3 S_3+T_3)+\tfrac n4 T_4\\
 &\qquad= n c_2\sum_{\mathrm{scalar}}s\delta^2
   +\tfrac n4\sum_{\mathrm{natural}}\delta^2(4s-\delta+\delta^2).
 \end{aligned}
```
It vanishes in the comparison. Every summand on the right is nonnegative by §§1–2. Hence a scalar with $`\delta\ne0`$ has $`s=0`$, $`h=\delta>0`$. Every natural copy has
```math
 h=a\delta-b\delta^2,\qquad a=(n+4)/4,\quad b=n/4,
```
since its $`\delta`$ is nonzero. These identities also hold in the comparison on the indicated summands.

Now recover the higher natural moments successively. Each quantity on the left agrees with the comparison for the reason given.

1. The cubic mixed moment $`c_3S_3[h]+T_3[h]=c_3S_4+aT_4-bT_5`$ gives $`T_5`$.
2. The fifth diagonal trace after subtracting $`T_5p_5`$ gives $`S_5`$ since $`M_5`$ is not identically zero. Take eigenvalues $`2,-1,-1,0,\ldots`$. This order of steps avoids any independence assumption on $`p_5,p_2p_3`$, which would fail at $`n=4`$.
3. The separated fourth mixed moment $`T_4[h]=aT_5-bT_6`$ gives $`T_6`$.
4. The cubic mixed moment $`c_3S_3[h^2]+T_3[h^2]=c_3 S_5+a^2 T_5-2abT_6+b^2T_7`$ gives $`T_7`$.
5. Use the quadratic mixed moment to determine $`T_8`$.

    ```math
    \begin{aligned}
    c_2 S_2[h^3]+T_2[h^3]
       &=c_2 S_5+a^3 T_5-3a^2bT_6\\
       &\qquad +3ab^2T_7-b^3T_8.
    \end{aligned}
```

Consequently the sum over natural copies of $`\delta^4(\delta-1)^2(\delta-1/2)^2`$ agrees with the comparison and vanishes. The only possibilities are $`\delta=1`$ and $`1/2`$, with $`s=0`$ and $`1/16`$, respectively. The separated moments
$`T_4=24-n+256`$, $`T_5=24-n+128`$ give the claimed counts.

## 5. Filling a single missing coordinate when n is 23

Let $`P_0=\omega-H`$. This has squared length $`1/2`$, $`P_0^2=2P_0`$ and annihilates $`J_{23}`$. Write $`u\mapsto x_u`$ for the isometric natural copy, so $`D x_u=x_{Du}`$ and $`P_0 x_u=x_u`$. For a unit vector $`u`$, every rank-one projector $`P_a=aa^t`$ with $`a\perp u`$ kills $`x_u`$. Norton equality then gives $`[L_{P_a},L_{x_u}]=0`$, so $`P_a`$ kills $`x_u^2`$ as well.

On the natural copy this confines the projection of $`x_u^2`$ to $`\mathbb R x_u`$. Thus the cubic $`(x_u^2,x_u)`$ has zero tangential derivative everywhere on the unit sphere. It is constant there and odd, hence zero. All 4096 shifted copies are excluded by strict positivity of $`T_{P_a}`$. On a scalar piece the vanishing for every $`a\perp u`$ forces either a trivial action or its direction equal to the line of $`u`$. The latter possibility occurs for only finitely many lines, so continuity excludes all nontrivial scalar contributions for every $`u`$.

Any remaining vector orthogonal to $`P_0`$ with trivial $`J_{23}`$ action satisfies $`P_0 v=2v`$. For a unit such $`v`$, the same sharp-bound argument as [ShellReview §4](ShellReview.md) produces commuting axes $`P_0/2\pm v/(2\sqrt2)`$. On the eigenvalue-one space of $`P_0`$ both energies must be $`1/2`$, hence $`v x_u=0`$. This excludes its contribution too. Finally $`(x_u^2,D)=u^tDu`$ and $`(x_u^2,P_0)=1`$ yield
```math
 x_u^2=2(P_u+P_0).
```
Polarizing after homogeneous extension to arbitrary $`u`$ gives exactly the missing row and column of $`J_{24}`$. The form agrees, since $`S_{i0}`$ has norm one and the new diagonal vector has squared norm $`1/2`$. This proves the extension for size 23.
