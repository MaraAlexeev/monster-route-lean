# At least one extra leading quadric

Argument for review. Use the [moment hypotheses](Moments.md) at order $s\ge3$. Let $x=\rho+u$ with $u\in U$, $\rho\perp U$, be the smallest affine space of a nonzero block. Write $d=\dim U\ge2$ and $b=564-\|\rho\|^2>0$. Let $K$ consist of the homogeneous quadratic parts of all polynomials of degree at most two with zero bracket, and put $m=\dim K$.

**Claim.** One has $m\ge d+1$. In particular the seven-variable problem has at least eight independent leading quadrics.

## 1. What equality would require

Write $F(x)=x*x-92x$, $F_x v=x*v$, $J(x)=2F_x-92I$ and $B\subseteq P$ for the span of the vector coefficients of $F(\rho+u)$. In particular $J(x)U\subseteq B$ identically, and $u*v\in B$ for $u,v\in U$ by polarization. The [rank test](OneMore.md#1-initial-reduction-and-a-rank-test) gives
$$
 \dim(\operatorname{pr}_U B)\ge d-1,\qquad d\le\dim B\le m .
$$
Indeed the same argument there excluding $m<d$ excludes $\dim B<d$ directly. If $\dim B<d$, projection is injective and $J(x)a=0$ identically for $0\ne a\in U\cap B^\perp$, contradicting the quadratic inverse. The upper bound uses uniqueness of the lifts, since no nonzero affine polynomial has zero bracket.

Suppose $m=d$. Then $\dim B=d$, and the components of $F$ span all the quadratic lifts. In particular some $c\in P$ satisfies the polynomial identity
$$
 (c,F(\rho+u))=\|u\|^2-b .                                      \tag{1}
$$
If $\operatorname{pr}_U B=U$, we can choose $c\in U$ because vectors of $U$ then represent all functionals on $B$. The degree-one part of (1) says $J(\rho)c\perp U$ by symmetry. Since $J(\rho)c\in B$ and projection is injective, $\rho*c=46c$. This gives $(c,F(\rho))=(\rho,\rho*c)=0$, contrary to $-b<0$.

## 2. The remaining direction

Now $\dim\operatorname{pr}_U B=d-1$. Choose a unit $a\in U\cap B^\perp$, put $Y=U\cap a^\perp$, and write $u=y+ta$ with $y\in Y$. Set $g=a*a$. For every $x=\rho+u$, symmetry gives $J(x)a\in B\cap U^\perp$. Subtracting the value at $\rho$ shows $a*U\subset B\cap U^\perp$. Also
$$
 (\rho,g)=46,\qquad (\rho,J(\rho)a)=2(a,F(\rho))=0 .
$$
The first identity follows from $(a,J(\rho)a)=0$, the second from $a\perp\rho$. Thus $g$ spans the one-dimensional space $B\cap U^\perp$ and $J(\rho)a=0$. Moreover $a*y=0$ for $y\in Y$, since it belongs to this line and $(\rho,a*y)=46(a,y)=0$. We obtain
$$
 F(x)=F(\rho+y)+t^2g,\qquad J(x)a=2t g .
$$

By (1), $(c,g)=1$. Define
$$
 G(y)=F(x)-(\|u\|^2-b)g=F(\rho+y)+(b-\|y\|^2)g .
$$
This vector polynomial has zero bracket componentwise and takes values in $B\cap c^\perp$. Projection $\pi$ onto $Y$ identifies that space with $Y$, since its kernel on $B$ is $\mathbb R g$. Hence some $z\in Y$ satisfies $(\rho,G(y))=(z,G(y))$ identically.

Comparing quadratic terms and polarizing gives $\pi(F_\rho-46I)|_Y=\pi F_z|_Y$. Comparing linear terms gives $\pi(\rho*\rho)=\pi(F_\rho-46I)z=\pi(z*z)$. Consequently
$$
 \pi G(y)=\pi\big((y+z)*(y+z)\big),\qquad
 DG(y)(y+z)=2G(y).
$$
The second equality follows by differentiating the first and using injectivity of $\pi$ on $B\cap c^\perp$.

## 3. Additional quadratic relations

Put $v=t(y+z)-(y,y+z)a$. Differentiating the formula for $G$ along $y+z$ at fixed $t$ gives
$$
 J(x)v=t\,DG(y)(y+z)=2tG(y).
$$
For the [quadratic inverse](Moments.md) $D(x)$ this implies
$$
 \ell(\|v\|^2)=\ell(v^tD(x)J(x)v)=2\ell(t v^tD(x)G(y))=0.
$$
The first substitution pairs the degree-three inverse relation with multipliers of degree at most four. The last expression pairs degree-two zero brackets with multipliers of degree at most five. Both use moments only through degree seven. Positivity gives $[v]=0$ componentwise.

In particular for each coordinate $y_i$ in $Y$, the quadratic $t(y_i+z_i)$ has zero bracket. Its leading form $ty_i$ belongs to $K$. These $d-1$ forms are independent and odd in $t$, whereas every component of $F(x)$ is even in $t$. This contradicts spanning by those components when $d\ge2$ and proves the claim.

In fact, if $\dim B=d$ and (1) holds, the argument gives $m\ge2d-1$ without assuming $m=d$.
