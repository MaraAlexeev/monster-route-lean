# AI review of the shell reconstruction

**Verdict.** The shell step passes. A unital copy of $`J=\mathrm{Sym}_{24}`$ suffices under the indicated trace laws and positivity. The line hypothesis can be derived. This does not establish the existence of such a copy, or identify all remaining structure constants. Below, $`D^2`$ in a matrix expression is the ordinary square and $`D\cdot E=DE+ED`$ is the algebra product. The metric on $`J`$ is $`\mathrm{tr}(DE)/2`$, so $`I=\omega`$.

I use only the Norton equality criterion, the sharp cubic bound and the equality spectrum in [SharpSign §§2–3](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md). These parts use the diagonal fifth trace and lower mixed traces. No sign automorphism is needed.

## 1. Direct trace checks on the complement

Write $`W=J^\perp`$ and $`T_D=L_D|_W`$. Invariance and closure make this a self-adjoint restriction. For traceless $`D`$, write $`p_j=\mathrm{tr}(D^j)`$. Direct evaluation gives

| Space | Fourth trace | Fifth trace |
|---|---|---|
| $`B`$ | $`432p_4+39p_2^2`$ | $`240p_5+40p_2p_3`$ |
| $`J`$ | $`32p_4+3p_2^2`$ | $`40p_5+10p_2p_3`$ |
| $`W`$ | $`400p_4+36p_2^2`$ | $`200p_5+30p_2p_3`$ |

For the first row set $`n=p_2/2`$, $`Y=D*D=2D^2-(p_2/12)I`$ in the primary product. Restoring the stress direction in the primary traces gives $`216(Y,Y)+228n^2`$ and $`60(Y,D\cdot Y)+120np_3`$. The corrections for one visit to the stress direction in the two traces are $`4(Y,Y)/3`$ and $`5(Y,D\cdot Y)/3`$. Two visits contribute $`2n^2/9`$ and $`5np_3/9`$. The second row follows by summing $`(d_i+d_j)^k`$ over $`i\le j`$ for the eigenvalues of $`D`$.

For four primary inputs the full trace has adjacent tree coefficient 166, opposite tree coefficient $`-116`$, and coefficient 52 on all three metric pairings, with full products at each tree. Put $`S_{ij}=E_{ij}+E_{ji}`$ for distinct indices. For $`A=S_{12}, B'=S_{34}, C=S_{13}, D=S_{24}`$ the full traces in orders $`AA B'B'`$ and $`AB'CD`$ are 52 and 50. On $`J`$ they are 4 and 2. Indeed on symmetric tensors $`L_A L_{B'}`$ restricts $`A\otimes B'+B'\otimes A`$, and the trace there is half the sum of ordinary and swap-inserted traces. This gives 48 both times on $`W`$.

## 2. Why a copy of J supplies the lines

Here is an independent check of the representation argument. Every step works in every orthonormal coordinate frame. Put $`P_i=E_{ii}`$, $`H_i=T_{P_i}`$ and $`X_{ij}=T_{S_{ij}}`$. Commuting symmetric matrices have commuting actions by simultaneous diagonalization and Norton equality on orthogonal projectors. In particular all $`H_i`$ commute, $`[H_i+H_j,X_{ij}]=0`$, and $`[H_k,X_{ij}]=0`$ for spare $`k`$. The two commuting pairs $`P_i+P_k\pm S_{ik}, S_{ij}\mp S_{jk}`$ give, by averaging,

```math
 C_{ij}=[H_i,X_{ij}]=[X_{ik},X_{jk}].
```

The two traces 48 above and their relabelings give the zero squared Frobenius norm of $`X_{ij}X_{kl}-X_{ik}X_{jl}`$ on four distinct indices. All three pairings therefore give the same product. That product commutes with every pair sum of the four diagonal operators, hence with each of them. Thus $`C_{ij}X_{kl}=0`$. A 45-degree rotation in the spare plane gives $`C_{ij}(H_k-H_l)=0`$.

Decompose $`W`$ into orthogonal irreducible common invariant spaces of the $`T_D`$. On a fixed piece diagonalize the $`H_i`$ simultaneously. A nonzero off-diagonal block of $`X_{ij}`$ changes a joint weight only at $`i,j`$, preserving their sum. The corresponding block of $`C_{ij}`$ is nonzero, so all spare entries of the starting weight agree, say at $`s`$. If both entries at $`i,j`$ differ from $`s`$, neither $`X_{ik}`$ nor $`X_{jk}`$ can change this weight for any spare $`k`$. Both preserve its whole weight space. Their commutator then cannot realize that block. The same reasoning applies to the ending weight by symmetry. A weight with all entries equal cannot move either, since its target would have two exceptional entries. Thus every move exchanges the unique exceptional entry with a spare one. Connectivity follows by irreducibility, since a union of connected components spans an invariant space.

If no weight changes, $`C_{ij}=0`$ everywhere on this piece. The commutator formula and the disjoint commutations make all operators commute. Such a real self-adjoint irreducible piece is one-dimensional. Otherwise its weights are $`s\mathbf 1+\delta e_i`$ with $`\delta=2-24s\ne0`$. The same argument holds in each rotated frame on the very same irreducible space. For clarity, the normalized sums of traces of $`(H_i-I/12)^r`$ over $`i`$, dividing by the piece dimension, are
$`\delta^r((23/24)^r+23(-1/24)^r)`$ for $`r=2,3`$. They determine $`\delta`$ continuously. Along any plane rotation an unchanged $`H_k`$ has spectrum in $`\{s,2-23s\}`$, so $`s`$ has only finitely many possibilities. It stays constant. Plane rotations reach every unit vector. Consequently $`D\mapsto (T_D-s\mathrm{tr}(D)I)/\delta`$ takes rank-one projectors to projections summing to the identity in any frame. These are mutually orthogonal by positivity. The rank is constant by connectedness. Hence on traceless inputs such a piece contributes $`m\delta^r p_r`$ in degree $`r`$, where $`m`$ is the common rank. A classification of Jordan modules is unnecessary.

On a one-dimensional piece write $`T_D=\mathrm{tr}(FD)`$ with $`F`$ symmetric. Diagonalize $`F`$ and rotate independently by 45 degrees in two disjoint planes. The disjoint relation gives $`(f_i-f_j)(f_k-f_l)=0`$ for four distinct indices. Thus all but at most one eigenvalue agree, and $`F=sI+\delta uu^t`$. Since $`L_P\ge0`$ for every rank-one projector by Norton, $`s\ge0`$ and $`\delta=2-24s\le2`$.

Average the last row of the trace table over conjugates of traceless $`D`$. The one-dimensional pieces contribute $`\sum\delta^r`$ times the spherical moment of $`(u^tDu)^r`$. In degrees four and five its numerators are $`48p_4+12p_2^2`$ and $`384p_5+160p_2p_3`$, with denominators $`24\cdot26\cdot28\cdot30`$ and $`24\cdot26\cdot28\cdot30\cdot32`$. These follow by expanding $`\det(I-2tD)^{-1/2}`$ for a standard Gaussian and dividing by the radial moment. In each degree the two displayed power-sum monomials are independent on traceless matrices by the elementary symmetric polynomial theorem. Only one-dimensional pieces contribute to $`p_2^2`$ or $`p_2p_3`$. This yields

```math
 \sum\delta^4=98280\cdot 2^4,\qquad
 \sum\delta^5=98280\cdot 2^5.
```

Thus $`\sum\delta^4(2-\delta)=0`$, forcing $`\delta=0`$ or 2. Precisely 98,280 orthogonal unit vectors satisfy the desired line law. No comparison with a reference algebra entered.

## 3. Short direct proof from the lines

This part also works when the line law is given independently. Write $`v_i`$ for the vectors, $`u_i`$ for their unit directions and $`M`$ for the residual orthogonal complement of the lines in $`W`$. For $`R=aa^t`$ of rank one the full traces of $`L_R`$ in degrees one through four are
$`(16407,3581,1458,1531/2)`$. Indeed the primary part $`x=R-I/24`$ has squared norm $`23/48`$ and $`x*x=(11/6)x`$. The full trace in degree $`k`$ is $`2^k+\mathrm{Tr}(F_x+I/12)^k-(23/12)^k`$.

Subtract $`2^k+23`$ for $`J`$ and average over the unit vector $`a`$. The line contributions are $`2^k`$ times the successive entries of
$`(4095,945/2,675/8,315/16)`$, by the elementary spherical moments of one coordinate. The remaining averages in $`M`$ are
$`(8192,1664,752,823/2)`$, exactly $`4096((9/16)^k+23(1/16)^k)`$, also correct at $`k=0`$ by dimension. Hence
```math
 \mathbb E_a\mathrm{Tr}_M\left((L_R-I/16)(L_R-9I/16)\right)^2=0.
```
The integrand is nonnegative and continuous. The identity holds pointwise and $`U_R=2L_R|_M-I/8`$ is a projection. Its rank is constantly 4096. In an orthonormal frame these projections sum to the identity, so they are mutually orthogonal. Spectral decomposition gives $`U_D^2=U_{D^2}`$ for $`U_D=2L_D|_M-\mathrm{tr}(D)I/8`$. In particular the four line moments just computed hold pointwise for every $`a`$. Only the first three are needed next.

## 4. Angles and triangle products

For $`P=uu^t`$ and its line $`v`$ set $`e_\pm=P/2\pm v/(2\sqrt2)`$. Each has squared norm $`1/4`$. The mean of the two cubic values is $`1/2`$ by $`Pv=2v`$, so both attain the sharp bound. Differentiation gives $`e_\pm^2=2e_\pm`$ and $`v^2=4P`$. Thus $`e_+e_-=0`$ and their operators commute by Norton. The eigenvalue 2 of each is simple and the remaining possibilities are $`0,1/16,1/2`$. Consequently the eigenvalue 2 space of $`L_P`$ is exactly the span of $`P,v`$. This excludes repeated directions.

In fact the input could have been 98,280 distinct $`P`$ for which $`L_P`$ has multiplicity at least two at 2. Take $`v`$ in the excess space orthogonal to $`J`$. On the eigenvalue 0 and 1 spaces of $`L_P`$, the joint eigenvalues of the two axes must be equal. Therefore $`L_v=\sqrt2(L_{e_+}-L_{e_-})`$ kills both spaces. The decomposition of $`J`$ under $`L_P`$ now yields the full line law, and distinct directions have orthogonal vectors by self-adjointness.

For another line $`w`$ of direction $`b`$ put $`t=(u^tb)^2`$. If $`vw=0`$ the two energies on $`w`$ both equal $`t`$, giving $`0,1/16,1/2`$ as possibilities. If $`vw\ne0`$, invariance first excludes $`J`$ and the two given lines from the product. For any $`D`$ supported on $`u^\perp`$, $`Dv=0`$ and $`(D^2,v^2)=0`$, so $`[L_D,L_v]=0`$ by Norton. Taking a rank-one $`D`$ perpendicular to both directions shows that $`vw`$ has no $`M`$ component since the action there is strictly positive. If a line $`y`$ of direction $`c`$ occurs with nonzero coefficient, then $`c`$ and $`b`$ have the same projected dyad on $`u^\perp`$. Up to sign $`c`$ is the reflection of $`b`$ across $`u^\perp`$, since the original line is excluded. The same reasoning for every pair of this triple by invariance forces equal absolute inner products, so $`|1-2t|=\sqrt t`$. As $`t\ne1`$, this gives $`t=1/4`$. There is only one possible third line.

Finally sum $`q(t)=t(t-1/16)(t-1/4)`$ over every line including the chosen one. The first three pointwise line moments give $`45/64=q(1)`$. Every other possible value gives zero except $`1/2`$, where the contribution is positive. This excludes $`1/2`$. The angle $`t=1/4`$ forces a nonzero product. For that angle the joint energies on the entire $`L_P`$ eigenvalue $`1/2`$ space are $`(0,1/2)`$ or $`(1/2,0)`$. Thus $`L_v^2=I/2`$ there and the coefficient of the unique third line is $`\pm1/\sqrt2`$.

The antipodal set $`\{\pm u_i\}`$ now consists of 196,560 distinct unit vectors with inner products at most $`1/2`$ between distinct vectors. Take unit spheres centered at $`\pm2u_i`$ around the central unit sphere. [Bannai and Sloane, *Uniqueness of Certain Spherical Codes*, Theorem 22, p. 446](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/DC891B62D2C6DE939B3FAAD16EF91B75/S0008414X00032521a.pdf/div-class-title-uniqueness-of-certain-spherical-codes-div.pdf#page=10) gives uniqueness up to isometry and identifies the centers with the Leech minimal shell. This theorem concerns arbitrary kissing arrangements, with no lattice hypothesis.

**Scope.** The shell and absolute triangle coefficients are forced. Compatibility of the triangle signs and recovery of products involving the residual space require separate arguments.

## 5. Shorter variant for extracting the lines without a fifth trace

For a full size-24 copy, an alternative suggested in the review uses only degrees three and four after decomposing the representation. Let $`S_r`$ sum $`\delta^r`$ over the $`N`$ one-dimensional pieces and $`T_r`$ sum over the $`m`$ natural copies, with multiplicities as in [Border §1](Border.md). Then $`N+24m=196584`$. The measured fourth degree gives $`S_4=16\cdot98280`$, $`T_4=256`$. Positivity gives $`-2/23\le\delta\le2`$ on the scalar pieces, so $`N\ge98280`$. Write $`m=4096-q`$, $`N=98280+24q`$ with $`q\ge0`$. The cubic trace gives
```math
 S_3/2184+T_3=872.
```
By Hölder and the tangent line of the concave fourth root,
```math
 S_3\le N^{1/4}S_4^{3/4}\le8\cdot98280+48q,
 \qquad T_3\le m^{1/4}T_4^{3/4}\le512-q/32.
```
Since $`48/2184<1/32`$, the measured 872 forces $`q=0`$ and equality throughout. The scalar pieces all have $`\delta=2`$ and all natural copies $`\delta=1/2`$. This variant only removes the fifth trace from extraction of the lines. The sharp axial bound used subsequently has its own hypotheses.
