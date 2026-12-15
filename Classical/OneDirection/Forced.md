# What the laws already force

**A lower bound under the four trace laws · Classical argument for review**

For every table satisfying the [four trace laws and positivity hypotheses](README.md) there is a unit vector $`x`$ for which

```math
\|x^2-(x^2,x)x\|>7/10 .
```

This gives $`\max A\gt 0.49`$ in the [one-vector test](FirstPair.md). Sections 4 and 5 give an entire space of starting choices and improve the lower bound to $`0.4935`$. The gap to 8 is large. The point of this estimate is that it starts in an arbitrary table and constructs a direction without any assumed symmetry, coordinate or special eigenvalue.

## 1. Two eigenvalues of one multiplication operator

On the primary space $`P=\omega^\perp`$ maximize the cubic on the unit sphere. Write $`v`$ for a maximizer, $`m`$ for the maximum and $`F`$ for multiplication by $`v`$ projected onto $`P`$. The second trace makes the cubic nonzero, so $`m\gt 0`$ by oddness. The first and second derivatives give $`Fv=mv`$ and $`F\le mI/2`$ on $`v^\perp`$ in $`P`$. The [short laws, including their repeated fifth consequence](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Reconstruction/Foundations.md), give the traces $`M_j=\operatorname{tr}F^j`$ for $`j=0,\ldots,5`$ as

```math
196883,\quad 0,\quad 13858/3,\quad 899m,\quad
 644m^2/3+2050/9,\quad 175m^3/3+1075m/9 .
```

These formulas use only $`v*v=mv`$ and $`\|v\|=1`$.

For every quadratic $`p`$, sum $`(m/2-\lambda)p(\lambda)^2`$ over the transverse eigenvalues. The result is nonnegative. Hence the three-by-three matrix with entries $`mM_j/2-M_{j+1}+m^{j+1}/2`$, $`j=i+k`$ for $`0\le i,k\le2`$, is positive semidefinite. Its determinant divided by $`m`$ is

```math
-6061013600/3+2847219960m^2+1377274410m^4+97457085m^6/2 .
```

It increases for positive $`m`$ and is still negative at $`0.746`$. Therefore $`m\gt 0.746`$.

Write $`-l`$ for the smallest eigenvalue, negative by trace zero. We also have $`m+2l\gt 1`$. For $`m\ge1`$ this is immediate. For $`0.746\lt m\lt 1`$, take the trace on all of $`P`$ of

```math
(F+(1-m)I/2)(F-0.09 I)^2(F-0.37 I)^2 .
```

With $`d=m-0.746`$, expanding gives a cubic with constant less than $`-4`$, linear coefficient below $`-508`$, quadratic coefficient below 214 and cubic coefficient $`-49`$. It is negative since $`0\lt d\lt 1`$. Thus some eigenvalue is below $`-(1-m)/2`$. The factors squared are nonnegative weights. Only their exact rational values enter this test.

## 2. Three directions suffice for the estimate

Take a minimum eigenvector $`y`$ of unit length and put $`E=\omega/\sqrt{12}`$. We will choose a vector in the span of $`v,y,E`$. The following angles are fixed rational approximations chosen for a simple bound. Use both choices of sign, with

```math
z=(\sqrt3 v\pm y)/2,\qquad D=(v\mp\sqrt3 y)/2 .
```

Rotate slightly toward $`-E`$ and choose a perpendicular test direction,

```math
c=255/257,\quad t=32/257,\qquad
 x=cz-tE,\qquad H=\tfrac12\big(D+\sqrt3(tz+cE)\big).
```

Then $`x,H`$ are orthonormal. Since $`(v^2,y)=0`$ and $`(vy,y)=-l`$, averaging over the two signs gives

```math
\operatorname{avg}(z^2,D)=\frac{3m+5l}{8},\qquad
 \operatorname{avg}(z^2,z)=\frac{3\sqrt3}{8}(m-l).
```

Multiplication by $`E`$ is $`I/\sqrt3`$. Consequently

```math
2\operatorname{avg}(x^2,H)
 =c(1-2t^2)+Um+Vl,\qquad
 U=c^2(3+9t)/8,\quad V=c^2(5-9t)/8 .
```

Here $`U\gt V/2\gt 0`$. Substitution of $`m\gt 0.746`$ and $`m+2l\gt 1`$ gives a right side greater than $`1.4003`$. Thus at least one sign gives $`(x^2,H)\gt 0.7`$. Projection perpendicular to $`x`$ proves the claim. The exact numerical comparisons are in [forced.py](forced.py).

This calculation controls a direction inside a three-dimensional span. Multiplication of vectors in that span can have components outside it. No closure or special product table was used.

## 3. The exact terms omitted by the estimate

The following variant allows any unit $`y\in P\cap v^\perp`$. Now define $`l=-(vy,y)`$ and decompose

```math
vy=-ly+b,\qquad y^2=E/\sqrt3-lv+d y+R,
 \qquad b,R\perp E,v,y.
```

Keep the two rotations from §2 and let $`A(x)=\|x^2-(x^2,x)x\|^2`$. Set

```math
U_0=c^2(3m+5l)/8,\qquad
 V_0=\frac{c}{\sqrt3}\big(1-2t^2+9ct(m-l)/8\big).
```

There is an exact identity

```math
\begin{aligned}
 \operatorname{avg} A(x)
 &=U_0^2+V_0^2\\
 &\quad+c^4\left(\frac{3+t^2}{64}d^2+
       \frac{\|R\|^2}{16}+\frac{3\|b\|^2}{4}\right).
\end{aligned}
```

To check it, the two coordinates of $`x^2`$ along $`D`$ and $`tz+cE`$ are $`U_0\mp c^2\sqrt3\,d/8`$ and $`V_0\pm c^2td/8`$. Outside the three-dimensional space the vector is $`c^2(R/4\pm\sqrt3 b/2)`$. Squaring and averaging cancels all mixed terms that depend on the sign.

Thus the variance $`\|b\|^2`$ of the eigenvalues seen by $`y`$, the cubic $`d`$ and the part $`R`$ of the square outside the trial space have separate contributions. Choosing an exact eigenvector makes the first one vanish. A search over a small band of eigenvalues retains it.

There is a useful control against demanding $`R\ne0`$ for every minimizing eigenvector. Given perpendicular axes $`a,b_*`$ in the known table, take $`v`$ along $`a-\omega/48`$ and $`y`$ along the nonzero component of $`b_*`$ perpendicular to $`a,\omega`$. This $`v`$ maximizes the primary cubic. Indeed a positive stationary value $`m`$ at a primary unit vector corresponds, by adjoining the scalar line, to a stress of charge $`k`$ in $`(0,12)`$ with

```math
m=(2-k/6)/\sqrt{k(24-k)/48}.
```

To see this, the right side decreases from infinity to zero. Choose its unique $`k`$ and square $`k\omega/24+\sqrt{k(24-k)/48}\,v`$. The primary equation $`v*v=mv`$ gives twice that stress. The lower bound $`k\ge1/2`$ now proves maximality at $`a`$. On the transverse space, the minimum eigenvalue of $`F_v`$ comes from energy zero for $`a`$. Our $`y`$ has that energy. Since $`\operatorname{span}\{a,b_*,\omega\}`$ is closed, $`R=0`$ for this choice. Estimates involving $`R`$ must allow that case.

## 4. A whole space of starting choices

The two-sign lower bound works whenever $`m+2l\gt 1`$, even if $`y`$ is not an eigenvector. The additional term $`b`$ is perpendicular to the trial space. We show that at least 250 orthonormal transverse eigenvectors qualify, so every unit $`y`$ in their span qualifies as well. The sign may depend on $`y`$.

For a transverse eigenvalue $`z`$ of $`F`$, Norton applied to its unit eigenvector and $`v`$ gives

```math
z^2\le 1/3+mz .
```

Since $`m\gt 0.746`$, this implies $`z\gt -0.32`$. If $`m\ge1`$, take all negative eigenvalues. The sum of their absolute values is at least $`(13858/3)/8`$ since the trace vanishes, the sum of squares is $`13858/3`$ and all absolute eigenvalues are at most 4. Thus there are more than 250.

Suppose $`m\lt 1`$. In the final trace test of §1 let $`g(z)=(z-0.09)(z-0.37)`$. On $`[-0.32,0.5]`$ we have $`g(z)^2\lt 0.081`$. The absolute contribution of a negative summand is at most $`0.081(0.193+d/2)`$ where $`d=m-0.746`$. The trace itself is less than $`-4.4-294d`$ by the same cubic expansion. Yet

```math
250\cdot0.081(0.193+d/2)<4.4+294d.
```

Hence more than 250 summands are negative. Each has $`z\lt -(1-m)/2`$ as required.

## 5. Retaining the terms outside the plane

We can improve the squared lower bound to **0.492**. The following argument pays attention to the products that the first estimate omitted.

Let $`S`$ be the span of the $`k=10000`$ eigenvectors with smallest eigenvalues in $`P\cap v^\perp`$. Denote the mean and population variance of the negatives of those eigenvalues by $`L,V`$. Then $`m+2L\gt 1`$. For $`m\ge1`$ this follows from the negative sum $`-m`$ of the entire transverse spectrum and sorting. For $`m\lt 1`$ use the weights $`g(z)^2`$ of §4 on the transverse spectrum. Their sum exceeds 1000. Indeed, the sum before removing $`g(m)^2`$ is

```math
196883(0.0333)^2+0.2782 M_2-0.92 M_3+M_4,
```

decreasing on $`[0.746,1]`$ and greater than 1118 at 1. The normalized individual weights are below $`1/k`$. By the trace test the weighted average of $`-z`$ exceeds $`(1-m)/2`$, since the removed top contribution was positive. Sorting gives at least this average to the largest $`k`$ values of $`-z`$ with equal weights.

Now take $`y`$ uniformly on the unit sphere in $`S`$ and retain the average over the signs in §3. For the notation there,

```math
\mathbb E l=L,\quad \mathbb E l^2=L^2+2V/(k+2),\quad
 \mathbb E\|b\|^2=kV/(k+2).
```

Let $`P_S`$ be the orthogonal projector, $`w=\sum_{j=1}^k y_j*y_j`$ for an orthonormal basis of $`S`$, and $`K(M)=\sum_i F_i M F_i`$ for an orthonormal basis of all primaries. Then

```math
\mathbb E\|y*y\|^2=\frac{\|w\|^2+2\langle P_S,K(P_S)\rangle}{k(k+2)} .
```

These formulas follow by the spherical fourth moment, the sum of the three pairings divided by $`k(k+2)`$. For instance the two cross pairings in the last numerator both give $`\sum_{ij}\|y_i*y_j\|^2`$ with indices in $`S`$.

The [fourth-trace decomposition](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Notes/SignRank.md) gives eigenvalues $`M_2`$ on scalars, 899 on slices and a lower bound $`-7/3`$ elsewhere on symmetric matrices. The squared norms of the projections of $`P_S`$ onto scalars and slices are $`k^2/196883`$ and $`\|w\|^2/M_2`$. Thus

```math
\langle P_S,K(P_S)\rangle\ge
 -7k/3+\frac{13865k^2}{3\cdot196883}
 +\frac{899+7/3}{M_2}\|w\|^2 .
```

Since $`(w,v)=-kL`$, we have $`\|w\|^2\ge k^2L^2`$. The coefficient of $`L^2`$ left after subtracting $`\mathbb E l^2`$ is nonnegative since $`2k(899+7/3)/M_2\gt 2`$. Consequently

```math
\mathbb E(d^2+\|R\|^2)=\mathbb E(\|y*y\|^2-l^2)
 \ge\frac{2(13865k/(3\cdot196883)-7/3)-2V}{k+2}.
```

Here $`d`$ again denotes the cubic of §3. Put $`\beta=(3+t^2)/64\lt 1/16`$. In §3 use Jensen on $`U_0^2+V_0^2`$ and use the smaller coefficient $`\beta`$ on both $`d^2`$ and $`\|R\|^2`$. The resulting bound is

```math
\begin{aligned}
 \mathbb E A(x)&\ge U_0(L)^2+V_0(L)^2\\
 &\quad+\frac{c^4}{k+2}\left[2\beta\left(\frac{13865k}{3\cdot196883}-\frac73\right)
 +(3k/4-2\beta)V\right]\\
 &> 0.49+0.0021+0.72 V .
\end{aligned}
```

The first two squares contribute more than $`0.49`$ because $`(U_0(L)+\sqrt3 V_0(L))/2\gt 0.7`$ by §2. This proves the claim. The improvement is small. The argument shows how the fourth trace guarantees a contribution from a whole space of nearby eigenvectors even when a selected eigenvector has no such contribution.

**A sharper estimate from the same polynomial.** For $`0.746\lt m\lt 1`$ the full squared weight sum is below 1234, by evaluating at the left endpoint. Adding $`0.0035`$ to the linear factor of the trace test increases the trace by less than $`0.0035\cdot1234\lt 4.4`$. It remains negative. Sorting as before gives $`m+2L\gt 1.007`$. Substituting into §2 gives $`(U_0(L)+\sqrt3 V_0(L))/2\gt 0.701`$. More precisely the square exceeds $`0.4914`$. For $`m\ge1`$ use $`m\ge1,L\gt 0`$ for a larger bound. The same final estimate therefore gives $`\max A\gt 0.4935`$. This minor refinement does not address the large separation from 8.
