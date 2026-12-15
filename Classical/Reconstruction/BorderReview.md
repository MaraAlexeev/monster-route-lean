# Independent check of the four-coordinate extension

**AI review, 14 December 2026.** The argument in [Border](Border.md) and [Completion](Completion.md) passes under the positive metric, multiplication and trace assumptions of [Recovery](Recovery.md). In particular, an isometric copy of the symmetric matrices of order four extends to a copy of order 24 with identity matrix $`\omega`$. The same proof preserves a given corner of any size from four to 24, including eight by the restriction below. Existence of the first corner remains a separate question.

## 1. The small rank and the curvature test

Write $`p=I_n`$ in the corner and $`H=L_p`$. The curvature used here is positive on the whole exterior square. In fact, on primary parts put $`Z(b,c)=b_0c_0^t-c_0b_0^t`$. Direct contraction gives
```math
(bd,ce)-(be,cd)
=\tfrac12\langle Z(d,e),(K+I/3)Z(b,c)\rangle .
```
The skew eigenvalue calculation in [SharpSign §2](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md) makes the right hand side a positive semidefinite pairing of arbitrary sums. This justifies both tests involving two distinct wedges. A bound restricted to single wedges would be insufficient.

For the four-index identity, the full fourth traces $`52,50`$ lose $`4,2`$ on the given corner even at $`n=4`$. Indeed the two disjoint coordinate matrices $`A,B`$ have $`AB=0`$ and their multiplication operators compose on symmetric tensors as $`A\otimes B+B\otimes A`$. The range lies entirely inside the four-coordinate square. Subtracting the two corner traces gives the same value 48, so the two products on the perpendicular space agree by the squared norm test. Rotating the last pair gives $`[H_i,X_{ij}](H_k-H_l)=0`$.

For an $`i,j`$ change, the two spare entries at $`k,l`$ agree. If both $`i,j`$ entries differ from them, an $`i,k`$ change would require the entries at $`j,l`$ to agree, and a $`j,k`$ change would require agreement at $`i,l`$. Both are impossible. The commutator formula therefore excludes the original change. This needs exactly four indices. The central $`H`$ has a single eigenvalue on each real irreducible piece by self-adjointness. No assumption that this eigenvalue is 2 enters the frame rotation or rank-one projection argument.

On a natural piece with parameters $`s,\delta`$, the curvature matrix at $`S_{23}\wedge x_1,S_{13}\wedge x_2`$ has equal diagonal entries $`4s`$ and off-diagonal entry $`\delta-\delta^2`$. This gives the required lower bound $`4s-\delta+\delta^2\ge0`$ with the stated sign.

## 2. The formal comparison and the fifth moment

The padding step does not assume the conclusion. Invariance gives $`(D,\omega)=(D,p)=\mathrm{tr}(D)/2`$ for corner matrices. All words in $`D,\omega`$ therefore have the same pairings as the corresponding words in the padded matrix and $`I_{24}`$. The primary shift is $`\mathrm{tr}(D)\omega/24`$. The diagonal traces evaluated on that shift can consequently use the ordinary 24 by 24 matrix calculation. Restoring the scalar part shifts both operators by the same multiple of the identity. The formal comparison only uses power traces and integration over the Euclidean sphere.

For a traceless 24 by 24 matrix $`D`$ let $`p_i=\mathrm{tr}(D^i)`$, $`Y=2D^2-p_2I/12`$. The full diagonal traces in degrees four and five are
```math
216(Y,Y)+228(p_2/2)^2=432p_4+39p_2^2,
\qquad
60(Y,D\cdot Y)+120(p_2/2)p_3=240p_5+40p_2p_3 .
```
Here $`(Y,Y)=2p_4-p_2^2/12`$ and $`(Y,D\cdot Y)=4p_5-p_2p_3/3`$. Subtraction of the symmetric square leaves $`400p_4+36p_2^2`$ and $`200p_5+30p_2p_3`$. The spherical terms supply respectively $`144p_4+36p_2^2`$ and $`72p_5+30p_2p_3`$, and the 4096 shifted natural terms supply $`256p_4`$ and $`128p_5`$. In degrees two and three their combined coefficients are $`1260+1024`$ and $`360+512`$. These checks use no statement about an actual shell.

The required weighted traces are coefficients of diagonal powers of $`D+tp`$ since $`L_D,H`$ commute. For $`n=4`$ the two fourth invariants are independent, as witnessed by diagonals $`(1,-1,0,0)`$ and $`(1,-1,1,-1)`$. The identity $`p_5=5p_2p_3/6`$ on traceless four by four matrices causes no loss. With the notation of Border one has $`c_2=1/12`$, $`c_3=1/24`$. The nonnegative combination becomes
```math
c_2 S_2[h]+T_2[h]-2(c_3S_3+T_3)+T_4
=\tfrac13\sum_{\mathrm{scalar}}s\delta^2
+\sum_{\mathrm{natural}}\delta^2(4s-\delta+\delta^2).
```
The comparison makes it zero. Thus $`h=\delta`$ on nonconstant scalar pieces and $`h=2\delta-\delta^2`$ on the natural ones. The mixed cubic with one $`H`$ determines $`T_5`$ before use of the fifth diagonal trace. Then $`M_5`$ is nonzero on $`(2,-1,-1,0)`$, so $`S_5`$ follows. In order, $`T_4[h]`$, the cubic with $`H^2`$, and the quadratic with $`H^3`$ give $`T_6,T_7,T_8`$ with leading coefficients $`-1,1,-1`$. The resulting natural moments are
```math
(T_4,T_5,T_6,T_7,T_8)=(276,148,84,52,36).
```
They give zero for the sum of $`\delta^4(\delta-1)^2(\delta-1/2)^2`$. Natural pieces already have $`\delta\ne0`$. This proves the claimed multiplicities using only the diagonal fifth in Border.

## 3. The mixed products and the trace on the natural copies

For orthogonal unit vectors $`u,v`$, commuting with a rank-one projection that kills the other input puts $`x_{u,a}x_{v,b}`$ in the joint $`(1,1)`$ space. The finite set of nonconstant scalar actions is excluded on a dense set of orthonormal pairs, since each equation $`\delta(u,w)^2=1`$ has empty interior on the unit sphere. The identity extends by continuity. One detail worth spelling out is independence of the square remainder. Apply that product identity to $`(u+v)/\sqrt2,(u-v)/\sqrt2`$ with the same unit $`a`$ in both positions. It gives
```math
\tfrac12(x_{u,a}^2-x_{v,a}^2)=P_u-P_v.
```
Any two directions have a common perpendicular, so $`x_{u,a}^2-2P_u`$ is constant in $`u`$. This establishes the assertion without assuming equivariance of products under rotations.

In rank four the averaging operator of Completion has eigenvalues $`0,p_3/8,p_3/128`$ on the scalars, the ordinary natural copies and the shifted natural copies. Multiplication by $`H-3I/4`$ gives $`p_3/32`$ times the ordinary natural projector. The trace against $`L_y`$ for $`y\in\ker H`$ perpendicular to $`\Omega`$ uses words of length at most five. Every length-five word retains at least two equal copies of the traceless $`D'`$ even after expanding the corner stress. All contractions vanish since $`y`$ is orthogonal to the subalgebra $`J_n+\mathbb R\omega`$. The restriction to $`J_n^\perp`$ costs no trace term since $`L_y`$ annihilates the corner. This proves the vector identity $`\sum r_a=\Omega`$ without assuming the missing matrices exist.

**A weaker fifth hypothesis suffices for this extension.** The trace test itself follows from the diagonal fifth. For the indicated $`y`$, the three operators $`L_y,L_{D'},L_p`$ commute pairwise. With $`q=k+j+1\le5`$ one has
```math
[t^j s]\mathrm{Tr}\,L_{D'+tp+sy}^{q}
=\frac{q!}{k!\,j!}\mathrm{Tr}\left(L_{D'}^k L_p^j L_y\right).
```
The diagonal full trace formula has zero coefficient linear in $`y`$ by the same orthogonality and closure. This observation concerns the extension alone.

**Preserving an eight-coordinate corner.** The polynomial using $`H`$ for the entire eight-coordinate corner cannot distinguish its two natural types. Instead choose a four-coordinate subcorner. Its ordinary natural copies include the four rectangular copies inside $`J_8`$ and the sixteen copies on $`\mathbb R^4\otimes\mathbb R^{16}`$ inside $`X_8`$. These exhaust the twenty ordinary copies by dimension. For $`y\in U_8`$ perpendicular to $`\Omega_8`$ the four-coordinate trace test applies since $`y`$ also annihilates $`J_4`$ and is perpendicular to $`\Omega_4`$. It kills the four rectangular copies inside $`J_8`$, leaving $`0=4\mathrm{tr}\,g_8(y)`$. This supplies exactly the missing trace test while keeping all of $`J_8`$ fixed. The same restriction works for general $`n`$ with $`n-4`$ and $`24-n`$ copies.

## 4. Closing the missing corner

The two-wedge matrix in Completion has determinant $`4\|r_a\|^2-2`$. Nonnegative cross terms for perpendicular $`a,b`$ and the vector sum force equality at every $`a`$. For $`z\in U`$ Norton gives $`2(r_a,z^2)\ge\|x_{u,a}z\|^2`$. Therefore $`L_{r_a}`$ on $`U`$ is positive and the basis sum is $`2I_U`$. For $`A=L_{r_a}|_U`$ one has $`A\Omega=2r_a`$, $`\|A\Omega\|^2=2`$, $`(\Omega,A\Omega)=1`$. It follows that $`A(2I-A)\Omega=0`$, proving $`r_a^2=2r_a`$ in the full algebra. The perpendicular products vanish by positivity. Spectral decomposition and polarization therefore give the missing symmetric corner including its metric. Invariance fixes its action on the rectangular blocks, and the orthogonal and equal-coordinate products give all rectangular products by bilinearity. This closes the extension.
