# Two vectors generate the primary multiplication table

[Overview](../FiniteSymmetry.md) · [Equations](Local-algebra-next.md#the-equations-on-the-traceless-space) · [Arithmetic checks](check_two_vectors.py)

**Proposed classical theorem for review · 13 December 2026.** The argument works over a positive real space. It uses the first four mixed traces alone. It assumes neither a group action nor any bound from unitarity on individual products.

Let $P$ be a Euclidean space of dimension $d=196883$ with a symmetric trilinear form $f$. Write $F_x y=x*y$ for the product specified by $(x*y,z)=f(x,y,z)$. Assume the [mixed trace equations through length four](Local-algebra-next.md#the-equations-on-the-traceless-space). For the application to weight two these are the projected [Norton–Matsuo identities](https://arxiv.org/pdf/math/0007169#page=17). The product here omits the energy direction.

**Claim.** For a generic pair $x,y$ in $P$, the following vectors span $P$.

$$
W_{abc}(x,y)=F_x^a\big((F_x^b y)*(F_x^c y)\big),
 \qquad 0\le a,b,c<d .
$$

Here generic means outside the zero set of a nonzero polynomial. The products have the parentheses shown. In particular, two generators suffice for this nonassociative algebra. For the full weight-two algebra, adjoin the known identity and restore the prescribed scalar part of the product.

The idea is to split $y$ into components according to the eigenvalues of multiplication by $x$. One component per eigenvalue could miss most of a repeated eigenspace. The fourth trace gives two bounds that work together. No eigenspace is very large for a generic $x$, and multiplication by a vector in it has high rank. As a result, pairwise products of the components of $y$ detect every direction in that eigenspace.

## 1. What a repeated eigenvalue requires

Choose $x$ maximizing the number of distinct eigenvalues of $F_x$. Denote the orthogonal eigenspaces by $H_1,\ldots,H_s$. Fix one of them, $H$, of dimension $m$, and let $Q$ be its orthogonal projector.

For every $z$, the compression $QF_zQ$ is scalar on $H$. Indeed, near $x$ the separated groups of eigenvalues remain separated, so none can split. For $F_{x+\epsilon z}$ let $Q(\epsilon)$ be the spectral projection onto the chosen group. It is differentiable, for instance by integrating the resolvent on a small circle around that eigenvalue. The common eigenvalue $\lambda(\epsilon)$ is the trace on that group divided by $m$. Differentiate

$$
F_{x+\epsilon z}Q(\epsilon)=\lambda(\epsilon)Q(\epsilon)
$$

and multiply on the left and right by $Q$. The terms involving $Q'(0)$ cancel. Thus $QF_zQ=\lambda'(0)Q$. By symmetry of $f$ there is a vector $w$ such that

$$
u*v=(u,v)w\quad (u,v\in H).
$$

Write $t=\|w\|^2$. In particular all unit vectors in $H$ have the same square.

## 2. Comparing multiplicity with rank

Set $A=13858/3$ and $K(X)=\sum_i F_{e_i} X F_{e_i}$ in an orthonormal basis. With the Frobenius pairing this operator is self-adjoint. The [trace calculation](PowerDescent.md#1-how-to-distinguish-one-copy) gives $K(I)=AI$ and $K(F_z)=899F_z$. On symmetric matrices perpendicular to the scalars and the slices $F_z$, its eigenvalues belong to $\{-7/3,155/3\}$. These statements follow by contracting the mixed traces through length four.

By symmetry, $\langle Q,K(Q)\rangle$ sums the squared products over ordered pairs of orthonormal basis vectors of $H$, hence equals $mt$. The squared lengths of the scalar and slice projections of $Q$ are respectively $m^2/d$ and $m^2t/A$. Indeed $\operatorname{tr}(QF_z)=m(w,z)$ and $\operatorname{tr}(F_uF_v)=A(u,v)$. Applying the lower eigenvalue bound to the remainder and dividing by $m$ gives

$$
m\left(\frac5{213}+\frac8{41}t\right)\le\frac73+t.
$$

Since $t\ge0$, this forces $m\le99$. For $m\ge2$ take orthonormal $u,v$ in $H$. The matrix $D=uu^T-vv^T$ is perpendicular to scalars and slices because $u*u=v*v$. As $u*v=0$,

$$
2t=\langle D,K(D)\rangle\le (155/3)\|D\|^2=310/3.
$$

For every unit $u$ in $H$, the fourth trace with all entries equal and Cauchy–Schwarz on the nonzero eigenvalues give

$$
\operatorname{rank} F_u\ \ge\
 \frac{(\operatorname{tr}F_u^2)^2}{\operatorname{tr} F_u^4}
 =\frac{A^2}{(644/3)t+2050/9}.
$$

Here is the comparison we need. The second and third bounds on $t$ follow by taking $m=6$ and $m=16$ in the preceding multiplicity inequality.

| $m$ | Upper bound on $t$ | Rank exceeds | Largest $396(m-1)$ |
|---|---:|---:|---:|
| 2 to 5 | $155/3$ | 1,885 | 1,584 |
| 6 to 15 | $13$ | 7,000 | 5,544 |
| 16 to 99 | $1$ | 48,000 | 38,808 |

For $m=1$, positive rank follows from the second trace. Thus in every case

$$
\operatorname{rank} F_u>396(m-1).
$$

## 3. A block matching supplies independent tests

Fix a unit $u$ in $H$. Draw a graph on the eigenspaces of $F_x$. Join $H_j$ and $H_k$ when the corresponding block of $F_u$ is nonzero. Allow a loop for a nonzero diagonal block.

There are at least $m$ edges with mutually disjoint endpoints, counting a loop as using one vertex. Otherwise take a maximal disjoint collection. Its endpoints meet every edge. The corresponding spaces have total dimension at most $2(m-1)\cdot99$. All entries of $F_u$ outside the rows and columns of these spaces vanish. The rank would be at most twice this dimension, contrary to the bound above.

Let $y_j$ be the component of $y$ in $H_j$. If $u$ is perpendicular to every $y_j*y_k$, then in particular it satisfies

$$
(F_u y_j,y_k)=0
$$

on those $m$ edges. Each equation is a nonzero polynomial in its own variables. A loop gives a nonzero quadratic because the block is symmetric. The variables for different edges are disjoint. Thus for this $u$ the bad choices of $y$ have real dimension at most $d-m$.

We must exclude all $u$ at once. Consider the semialgebraic set of pairs $(u,y)$ with $u$ on the unit sphere of $H$ and **all** these pairings zero. The sphere has dimension $m-1$. Every fiber over the sphere has dimension at most $d-m$, even though the matching may vary. Hence the incidence set and its projection to $y$ have dimension at most $d-1$, by [semialgebraic triviality and dimension, Coste, §§3.3–4.1](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf#page=63). Take the union over the finitely many choices of $H$.

## 4. Recover the products

For any $y$ outside this union, the projections of the products $y_j*y_k$ onto each $H$ span $H$. Every spectral projector of $F_x$ is a polynomial in $F_x$ of degree at most $s-1$, by interpolation at its distinct eigenvalues. Apply these polynomials once to get $y_j,y_k$ and once more after multiplying. The displayed words therefore span all of $P$.

At this pair, some $d$ word columns have nonzero determinant. Fix those words. Their determinant as a polynomial in both inputs is nonzero, proving genericity.

## 5. What survives passage to a finite field

Suppose the complexification of this positive real table is given in some number field model. Such models are the subject of the separate [finiteness argument](Local-algebra-next.md#from-rigidity-to-finiteness), which uses further identities. The spanning condition is invariant under change of coordinates. Thus the same word determinant is a nonzero polynomial over the model field.

Exclude primes where the table or inverse metric is not integral, and primes killing a chosen nonzero coefficient of the determinant. Only finitely many primes are excluded for a given model. At every remaining prime the words span for a pair over some finite extension. Indeed the determinant has total degree at most

$$
d(3d-1)=116288550184,
$$

since each word uses $a+b+c$ copies of $x$ and two of $y$. A field larger than this conservative bound suffices, by interpolation in one variable at a time. One may instead check a single nonzero determinant directly.

This argument does **not** specify which small primes survive. Even a prime with a perfect metric could require a separate generation check. We do not apply real spectral inequalities in finite characteristic.

The [finite counting test](PairCount.md) needs only a generating pair, so it works with other words too. The [asymmetric example](Asymmetric19.md) explains why generation alone leaves the symmetry question open.
