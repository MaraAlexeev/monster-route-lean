# Extending a small coordinate system to twenty-four

**Proposed proof for review · 14 December 2026**

We assume the positive real weight-two algebra and the mixed traces of [Recovery](Recovery.md), including the fifth trace on repeated inputs. A metric copy of $`J_n=\operatorname{Sym}_n(\mathbb R)`$ has product $`D F+F D`$ and pairing $`\operatorname{tr}(DF)/2`$. The construction works for $`3\le n<24`$ under the corresponding decomposition in [Border](Border.md) or [the three-coordinate argument](SeedReview.md). We handle the coincident eigenvalues at $`n=8`$ in §2.

Write $`p=I_n`$, $`\Omega=\omega-p`$, $`U=\ker L_p`$, $`H=L_p|_{J_n^\perp}`$. In particular $`p^2=2p`$, $`(p,\omega)=(p,p)=n/2`$, and $`\|\Omega\|^2=(24-n)/2`$. We do not assume that $`p`$ is the entire stress vector. The algebra $`U`$ is closed because for $`y\in U`$ the operator $`L_y`$ commutes with $`L_p`$ by Norton equality. All matrices in $`J_n`$ annihilate $`U`$ since the actions of the coordinate projections are positive and sum to $`L_p`$. Thus $`L_y`$ commutes with every coordinate action (first take projections, then linear combinations). The stress on $`U`$ is $`\Omega`$.

## What the short traces have supplied

On $`J_n^\perp`$ the operator $`\pi(D)=L_D|_{J_n^\perp}`$ splits into real orthogonal summands of three sorts, as proved in [Border](Border.md).

* Scalar summands carry $`s\operatorname{tr}D+\delta u^t D u`$ for unit $`u`$, with $`s\delta^2=0`$.
* There are $`4096`$ natural summands carrying $`\operatorname{tr}(D)I/16+D/2`$.
* There are $`m=24-n`$ natural summands carrying $`D`$ itself.

These last summands are the ones we need. Denote their sum by $`X`$ and choose the simultaneous orthogonal identifications above. This gives a **bilinear** notation $`x_{u,a}=u\otimes a\in X`$, with $`u\in\mathbb R^n`$, $`a\in\mathbb R^m`$, and $`D x_{u,a}=x_{Du,a}`$. The choice of basis of the multiplicity space is free. For every $`y\in U`$ the commuting operator $`L_y`$ preserves $`X`$, since the natural summands of the two types are inequivalent and there is no intertwiner with a scalar summand. Commuting with the elementary symmetric matrices on $`X`$ gives $`L_y|_X=I\otimes g(y)`$.

## 1. Recover the mixed products

Write $`P_u=uu^t`$ for a unit vector and $`S_{uv}=uv^t+vu^t`$ for an orthonormal pair. We claim
```math
 x_{u,a} x_{v,b}=(a,b)S_{uv}\quad(u\perp v),\qquad
 x_{u,a}^2=2P_u+2r_a\quad(\|u\|=\|a\|=1),                    \tag{1}
```
with $`r_a\in U`$ independent of $`u`$.

Indeed for orthogonal unit $`u,v`$, $`P_u`$ kills $`x_{v,b}`$, so $`L_{P_u}`$ commutes with $`L_{x_{v,b}}`$ by Norton equality. Thus their indicated product has energy one at both $`P_u`$ and $`P_v`$. On $`J_n`$ this gives just the $`S_{uv}`$ line. On a natural module the two energies cannot both be one. A scalar module with $`\delta=0`$ has $`ns\le2`$ and $`n\ge3`$, so $`s<1`$. On a scalar module with $`\delta\ne0`$, a generic choice of $`u`$ avoids energy one for all finitely many directions. The identity for all orthonormal pairs now follows by continuity, with its coefficient computed by invariance.

For fixed unit $`a`$, apply the first formula to the orthogonal pair $`(u+v)/\sqrt2,(u-v)/\sqrt2`$. This gives
```math
 (x_{u,a}^2-x_{v,a}^2)/2=P_u-P_v.
```
Any two unit vectors have a common perpendicular. Thus $`x_{u,a}^2-2P_u`$ is independent of $`u`$. This vector is orthogonal to $`J_n`$ by invariance. For any unit $`v`$ choose $`u\perp v`$. Commutation with $`L_{P_v}`$ shows the vector is killed by $`P_v`$, so it lies in $`U`$. This proves the second assertion. Extend $`r_a`$ by homogeneity and polarize to get $`r_{ab}`$ with $`r_{aa}=r_a`$. Then
```math
 (r_a,\Omega)=1/2\quad(\|a\|=1),\qquad (g(y)a,b)=2(y,r_{ab}).
```
The first equality follows from $`\Omega x_{u,a}=x_{u,a}`$.

## 2. The sum of the missing diagonal matrices

We need the **vector** equality $`\sum_{a\in\mathcal B} r_a=\Omega`$ for any orthonormal basis $`\mathcal B`$ of $`\mathbb R^m`$. It suffices to show $`\operatorname{tr}(L_y|_X)=0`$ for $`y\in U`$ perpendicular to $`\Omega`$, since that trace is $`2n\sum_a(y,r_a)`$ and $`(\Omega,\Omega)=m/2`$.

Here is a polynomial way to isolate $`X`$. Fix a traceless symmetric $`D`$ with $`p_3=\operatorname{tr}(D^3)\ne0`$, write $`p_2=\operatorname{tr}(D^2)`$, and average over its orthogonal conjugates $`D'`$ in $`n`$ coordinates. On $`J_n^\perp`$ put
```math
 K=\mathbb E\left[\pi(D')^3-\frac{4p_3}{(n+4)p_2}\,H\pi(D')^2\right].
```
This average uses no group action on $`B`$. On a scalar summand it vanishes. For $`\delta=0`$ this is immediate. For $`s=0`$ use $`H=\delta I`$ and the ratio of the third to the second spherical moments of $`u^tD'u`$. On a natural summand with parameters $`s,\delta`$, the answer is
```math
 \frac{p_3}{n}\left[\delta^3-\frac4{n+4}(ns+\delta)\delta^2\right]I
 =\frac{p_3}{n+4}\delta^4 I .
```
Here $`4s=\delta-\delta^2`$. Thus $`(H-(n/16+1/2)I)K`$ is a nonzero scalar multiple of the orthogonal projector onto $`X`$ for $`n\ne8`$.

For $`y\in U`$ perpendicular to $`\Omega`$, also $`y\perp\omega`$. The trace against $`L_y`$ of each word in this formula is zero. Indeed $`L_y`$ kills $`J_n`$, so calculate on the full space. The operators $`L_y,L_{D'},L_p`$ commute. Extract the coefficient of $`t^j s`$ in $`\operatorname{Tr}(L_{D'}+tL_p+sL_y)^{k+j+1}`$ to get a positive multiple of each trace in question. This uses only the diagonal laws through five. On expanding $`p`$ along $`\omega`$, every contraction pairs the single $`y`$ with a vector of $`J_n+\mathbb R\omega`$, since that space is a subalgebra. Each such pairing is zero. This proves the vector equality when $`n\ne8`$.

For $`n=8`$, apply the trace argument inside any four-coordinate subalgebra. Write $`X_4`$ and $`X_8`$ for the respective spaces of ordinary copies. The $`20`$ ordinary copies for four coordinates consist of the restrictions to those coordinates of the $`16`$ ordinary copies in $`X_8`$ and four rectangular columns of $`J_8`$. These subspaces are orthogonal and exhaust the count. Our $`y`$ is also perpendicular to $`\omega-I_4`$ and annihilates $`J_8`$. Consequently $`0=\operatorname{Tr}(L_y|_{X_4})=4\operatorname{tr} g(y)`$, as required. This preserves the original eight-coordinate subalgebra.

## 3. Positivity determines each missing projection

The curvature form on exterior pairs is
```math
 \mathcal R(a\wedge b,c\wedge d)=(ac,bd)-(ad,bc).
```
It is positive semidefinite on the entire exterior square, as follows from the [fourth-trace operator calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative). In particular this statement is stronger than its restriction to decomposable vectors. For a unit $`a`$, test the two exterior pairs $`x_{u,a}\wedge x_{v,a}`$ and $`P_u\wedge S_{uv}`$ for $`u,v`$ orthonormal. Their matrix by (1) is
```math
 \begin{pmatrix}4\|r_a\|^2-1&1\\1&1\end{pmatrix}.
```
Its determinant gives $`\|r_a\|^2\ge1/2`$. Taking orthogonal $`a,b`$ instead in the two $`X`$ slots of the first pair gives $`4(r_a,r_b)\ge0`$. Now sum $`r_b`$ over a basis containing $`a`$. Since $`(r_a,\Omega)=1/2`$, every inequality is an equality. Thus $`\|r_a\|^2=1/2`$ and $`(r_a,r_b)=0`$ for perpendicular $`a,b`$.

On $`U`$, $`L_{r_a}\ge0`$ by Norton applied to $`x_{u,a}`$ and a member of $`U`$ using (1). Their sum over a basis is $`2I_U`$. Thus $`0\le L_{r_a}|_U\le2I`$. Since $`L_{r_a}\Omega=2r_a`$,
```math
 \|L_{r_a}\Omega\|^2=2(\Omega,L_{r_a}\Omega).
```
The operator $`L_{r_a}(2I-L_{r_a})`$ is positive on $`U`$ and has zero quadratic value at $`\Omega`$, hence kills it. This proves $`r_a^2=2r_a`$. Orthogonal $`a,b`$ give $`r_ar_b=0`$ because $`(r_b,L_{r_a}r_b)=2(r_a,r_b)=0`$.

## 4. Assemble the missing corner

Let $`R:\operatorname{Sym}_m\to U`$ be the linear map $`R(aa^t)=r_a`$ from polarization. Diagonalizing each symmetric matrix gives
```math
 R(F)^2=2R(F^2),\qquad \|R(F)\|^2=\operatorname{tr}(F^2)/2 .
```
Polarization gives an isometric algebra embedding, with $`R(I_m)=\Omega`$. The pairing in §1 now gives $`g(R(F))=F`$.

Place $`J_n`$ and $`R(\operatorname{Sym}_m)`$ in the two diagonal blocks of a symmetric matrix of size 24. Send the rectangular block $`ua^t`$, together with its transpose, to $`x_{u,a}`$. The diagonal actions are the two ordinary matrix actions. The product of rectangular blocks is fixed by (1) and polarization, first for equal or orthogonal coordinate vectors, hence for arbitrary vectors by bilinearity. The metric agrees on all three blocks. This is the required copy of $`J_{24}`$, with stress $`p+\Omega=\omega`$.

**Scope.** The argument extends a given matrix subalgebra once the indicated decomposition is known. Existence of an initial copy remains open.
