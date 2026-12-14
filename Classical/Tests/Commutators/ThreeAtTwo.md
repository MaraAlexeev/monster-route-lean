# Three active directions at tensor order two

Classical argument for review. Under the assumptions of [Circle](Circle.md), let $s=2$. On a common invariant block on which all but at most three independent coordinate operators are scalar, **all the operators commute**.

The proof uses [the moment construction, §1](Moments.md), including the degree-five functional and the zero brackets through degree three. It uses no cubic spectral relation in the moment quotient. Only at actual real axes do we use the spectrum $92,-2,1,22$ from [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md).

## 1. At most five real axes in an affine three-space

Use $x*x=92x$, $x\cdot x=564$ as the equations for an axis. For distinct axes $x,z$ put $c=(x,z)/564$. Resolve $z$ into its projection onto $x$ and its orthogonal complement. The extreme transverse eigenvalues give
$$
92c^2-2(1-c^2)\le 92c\le92c^2+22(1-c^2),
\qquad -1/47\le c\le 11/35 .
$$

Six distinct axes in an affine three-space would lie in a vector space of dimension at most four. Normalizing them to unit length, their Gram matrix $G$ would satisfy
$$
9=(\operatorname{tr}G)^2/4\le \operatorname{tr}(G^2)
\le 6+30(11/35)^2<9,
$$
a contradiction.

## 2. The bracket kernel at degree two

For the block write $x=\rho+y$, $y\in U$ with $U$ minimal as in [Moments §1](Moments.md). In dimensions at most two, [Circle](Circle.md) applies directly. Assume $\dim U=3$ and suppose some commutator is nonzero. Rescale the block form by a positive constant so $\ell(1)=1$.

Let $K$ be the subspace of homogeneous degree-two parts of all zero-bracket polynomials of degree at most two in $y$. Because no nonzero affine polynomial has zero bracket, each element of $K$ has a unique such lift. Write $h=\dim K$. In particular $K$ contains $q=y\cdot y$ with lift $q-b$, $b=564-\|\rho\|^2$. Here $b>0$ since $\ell(q)$ is the sum of the squared lengths of the three nonzero coordinate brackets. The polynomials $(x*x-92x)_a$ are also lifts.

We have $\dim W=10-h$, $\dim W_1=4$ and $\dim W/W_1=6-h$. All commutators are skew and vanish on $W_1$. If $h\ge4$, that complement has dimension at most two and all skew operators on it span at most one dimension, contrary to [Circle](Circle.md). Thus $h\le3$. At every real common zero of the lifted quadrics their differentials span $U^*$. Indeed $x$ there is a real axis, and the components of $x*x-92x$ have differential $(2F_x-92I)|_U$ of rank three since 46 is absent from the spectrum. In particular each such point is isolated and simple.

If $h\le2$, the sphere $q=b$ and at most one further quadratic have no real common zero by this rank condition. This is impossible. With a further quadratic it must have a strict constant sign on the connected sphere. But the matrix $\ell((1,y)^t(1,y))$ is a convex combination of the corresponding point matrices on that sphere. To see this, it is positive semidefinite with top entry one and trace $b$ on the bottom block. At rank at least two there is a nonzero symmetric perturbation supported on its image preserving both constraints, because the available space has dimension at least three. That perturbation has trace zero. Move to each endpoint of the positivity interval and write the matrix as a convex combination of the resulting matrices of smaller rank. Iteration ends at rank one, which gives points of the sphere. This contradicts the zero moment of the additional quadratic. We are left with $h=3$.

## 3. No common complex direction at infinity

First assume the forms in $K$ have no common complex projective zero. Choose three real combinations of them forming a regular sequence, with respective lifts $B_1,B_2,B_3$. This is possible by successively avoiding the finitely many components of the previous intersection, since the whole system has no projective base point. Put
$$
A=\mathbb R[y_1,y_2,y_3]/(B_1,B_2,B_3).
$$
The degree filtration on $A$ has layer dimensions $1,3,3,1$. In particular $\dim A=8$ and every element has a representative of degree at most three.

For the filtered assertion, homogenize the lifts using a variable $t$. The three homogenizations followed by $t$ form a homogeneous system of parameters in four variables, hence a regular sequence. Multiplication by $t$ is injective in the quotient by the three homogenizations. Therefore in each degree that quotient identifies by dehomogenization with the corresponding filtered piece of $A$. Indeed a relation after dehomogenization homogenizes after multiplying by some power of $t$, which can be cancelled. Modulo $t$, the Hilbert series of the regular sequence of three quadrics is $(1+z)^3$. In particular each relation of degree at most five in the affine ideal is a sum of products of degree at most five with the $B_i$.

Consequently $\ell$ through degree five induces a functional on $A$.

The symmetric form $(a,b)\mapsto\ell(ab)$ on $A$ has positive index at least seven. Indeed the degree-two Gram matrix in this algebra is precisely the bracket Gram matrix of rank seven. Let $N$ be the number of real points. Every real local factor is one-dimensional by the differential rank proved in §2. On the other local factors the form has equal positive and negative indices. To see the latter assertion, each such real Artin local algebra has residue field $\mathbb C$, so it contains $j$ with $j^2=-1$. Lift $i$ from the residue field and correct by Newton iteration for $T^2+1$ until the nilpotent error vanishes. Multiplication by $j$ sends the form to its negative. Distinct local factors are orthogonal because their products are zero. The positive index is thus at most $N+(8-N)/2$.

It follows that $N\ge6$. All such real points are axes. This contradicts §1.

## 4. A common direction at infinity

Suppose instead a nonzero complex $z$ is killed by all of $K$. From $q(z)=0$ choose real orthonormal coordinates $u,v,t$ on $U$ such that $z$ is proportional to $(1,i,0)$. Every real form in $K$ then restricts on $t=0$ to a multiple of $u^2+v^2$. Hence
$$
K=\mathbb R q\oplus tL,
$$
with $L$ a real space of linear forms of dimension $h-1$.

Choose a basis $L_1,L_2$ of $L$ and write the corresponding lifts as
$$
B_i=tL_i-b_i-c_i,
$$
where $b_i$ is linear homogeneous and $c_i$ is constant. The polynomial $L_1B_2-L_2B_1$ has zero bracket, by multiplication through degree three. It has degree at most two, so $L_1 b_2-L_2 b_1$ belongs to $K$. Evaluating at a nonzero real point with $L_1=L_2=0$ shows its $q$ coefficient is zero. Thus for some real $\gamma_1,\gamma_2$,
$$
L_1(b_2-\gamma_2 t)=L_2(b_1-\gamma_1 t).
$$
The linear forms $L_1,L_2$ are coprime, so $b_i=\lambda L_i+\gamma_i t$ for the same real $\lambda$. Completing the factors gives
$$
B_i=(t-\lambda)(L_i-\gamma_i)-\delta_i .
$$
The combination $(L_1-\gamma_1)B_2-(L_2-\gamma_2)B_1$ is affine with zero bracket. Hence it vanishes identically and $\delta_1=\delta_2=0$.

For $p=L_1-\gamma_1$ we have $[p]\ne0$ and $[tp]=\lambda[p]$. Hence
$$
 b\|[p]\|_W^2=\sum_{j=1}^3\|[y_jp]\|_W^2\ge\lambda^2\|[p]\|_W^2.
$$
The sphere $q=b$ therefore meets $t=\lambda$. Each intersection point is a common zero of the lifts, and there all three differentials lie in the span of $dq,dt$. This contradicts the rank-three conclusion in §2.

This finishes the three-direction case at order two. It does not assert that a small block exists for every table.
