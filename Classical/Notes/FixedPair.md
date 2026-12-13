# Recovering a possible fixed space from two vectors

[Overview](../FirstDirection.md) · [Why the prime 59 matters](FixedQuotient.md) · [Examples and checks](check_fixed_pair.py)

**Classical research proposal · 13 December 2026.** In the known Monster an order-59 symmetry gives a 3,337-dimensional fixed space after reduction at 59. We can recover a candidate for that whole space from **two** of its vectors if a certain matrix is cyclic. The two vectors are required to be fixed, unlike the [generating pair](TwoVectors.md) used to describe the entire multiplication table.

We have not proved that such a pair occurs in the actual Monster reduction or that the trace laws force one in an unknown table. We give an exact search conditional on a pair, an artificial family in the target dimensions and two tests that defeat a stronger conclusion.

## 1. Why take a commutator?

Let $P$ have dimension $mp$ over a finite field $k$ of odd characteristic $p$, with nondegenerate symmetric form and symmetric cubic $f$. Write $F_x$ for multiplication by $x$. If an order-$p$ symmetry $h$ fixes $x,y$, it commutes with $F_x,F_y$ and hence with

$$
C=F_xF_y-F_yF_x.
$$

A cyclic operator has a vector whose successive images form a basis, or equivalently its minimal polynomial has full degree. Every operator commuting with it is a polynomial in it, as is seen by prescribing the image of a cyclic vector. A single self-adjoint $F_x$ cannot be cyclic under the stated symmetry. Otherwise $h$ would be self-adjoint as well as orthogonal, forcing $h^2=I$. The skew-adjoint commutator avoids this obstruction.

## 2. A necessary space and an exact search

Assume $C$ is cyclic. Suppose all the Jordan blocks of $N=h-I$ have size $p$, the [pattern in known Moonshine](FixedQuotient.md#1-what-happens-in-the-known-monster) at $p=47,59,71$. Write $W=\ker N$. Each quotient in the filtration by powers of $N$ has the same $C$ action as $W$, since multiplication by $N^{p-1-i}$ identifies $N^iP/N^{i+1}P$ with $W$. Therefore

$$
\det(zI-C)=q(z)^p,\qquad q(z)=\det(zI-C|_W).
$$

We can read $q$ directly from the first polynomial since the finite field is perfect. Now use cyclicity to identify $P$ with the regular module of $R=k[z]/(q^p)$, on which $C$ acts by $z$. The commuting operator $N$ is represented by a polynomial $D$. Since $q^p$ divides $D^p$, $q$ divides $D$. This gives $\ker q(C)\subseteq\ker N$. Both dimensions are $m$, so

$$
\boxed{W=\ker q(C).}
$$

No squarefreeness is required. There may be other ideals of that same dimension. The divisibility is essential.

For a proposed pair, check cyclicity and the polynomial condition. Reject if $x,y$ are outside the recovered space, or if it fails [closure or total isotropy](FixedQuotient.md#1-what-happens-in-the-known-monster). The remaining group search is inside $1+qR$. All its elements fix $\ker q(C)$ pointwise and have order dividing $p$. An element $1+qa$ has full-length blocks precisely when $a$ is a unit modulo $q$, by computing the dimension of the kernel of $qa$ in $R$ using $\gcd(qa,q^p)$. To find the subgroup preserving the metric and cubic use the [successive linear tests](FixedQuotient.md#2-testing-a-proposed-subspace) in multiplicative coordinates on this elementary abelian group. Check the unit condition on the resulting subgroup. The subgroup computation uses linear algebra. Finding a unit in it need not be linear.

A failure excludes this pair and pattern over the chosen field. A successful test still needs [good reduction and lifting](LiftTable.md) for the characteristic-zero application.

## 3. A full-size example where the commutator works

Here is a family showing that cyclicity is compatible with a symmetric traceless cubic and a full-length symmetry. It does not establish the higher trace laws. Take $m\ge3$, $m\not\equiv2\pmod 3$. Index an orthonormal basis $e_{i,r}$ by $1\le i\le m$ and $r$ modulo $p$. Let $h$ advance $r$ by one. Set $x=\sum_r e_{1,r}$ and $y=\sum_r e_{2,r}$.

For each $r$ specify the following entries and their permutations once each, writing $i$ for $e_{i,r}$ and $i'$ for $e_{i,r+1}$. Unlisted entries are zero. Put $b=-2-\lfloor m/2\rfloor$.

| Indices | Entry |
|---|---:|
| $111$ | $2$ |
| $1ii$, even $i$ | $1$ |
| $2,i,i+1$ for $2\le i<m$ | $(-1)^i$ |
| $123$ | $1$ |
| $1,2',3'$ | $-1$ |
| $333$ | $-1$ |
| $133$ | $b$ |
| $1,3,3'$ | $-b/2$ |

The equal-index sums vanish. For label 1 the sum is $2+\lfloor m/2\rfloor+b$, and for label 3 the two terms are $1,-1$. The simultaneous shift preserves the tensor.

Represent the space as a free module of rank $m$ over $A=k[s]/s^p$ with $h=1+s$. Modulo $s^2$, $F_x$ is diagonal with entries $2,1,0,1,0,\ldots$. The correction at entry 33 is $b(1-(h+h^{-1})/2)$, zero to this order. The tridiagonal part of $F_y$ has zero diagonal and adjacent entries $1$ at the first link and $(-1)^i$ at links $i\ge2$. Its extra entries at 13 and 31 are $1-h^{-1}$ and $1-h$. Thus

$$
C=J+2s(E_{13}+E_{31})\pmod {s^2}
$$

where $J$ has upper adjacent entries 1, lower adjacent entries $-1$, and all others zero. Write $q_0=1,q_1=z,q_j=zq_{j-1}+q_{j-2}$. The tridiagonal determinant and the two oriented triangles involving the extra link give

$$
\det_A(zI-C)=q_m(z)-4s q_{m-3}(z)\pmod {s^2}.
$$

Adjacent polynomials are coprime by the recurrence. For $m\ge4$ use

$$
q_m=z(z^2+2)q_{m-3}+(z^2+1)q_{m-4}.
$$

Modulo $z^2+1$ the sequence repeats $1,z,0$. Hence $q_m$ and $q_{m-3}$ are coprime under the stated condition. At $m=3$ the second polynomial is 1. Cayley–Hamilton now gives $q_m(C)=sU$, where $U$ reduces to the invertible matrix $4q_{m-3}(J)$. Since $J$ is cyclic on the first basis vector by its nonzero subdiagonal, the vectors

$$
C^i q_m(C)^j e_{1,0},\qquad 0\le i<m,\quad 0\le j<p
$$

give a basis on successive $s$ layers. This proves cyclicity, in particular at $(p,m)=(59,3337),(47,4189),(71,2773)$. The proof is symbolic. The script verifies the recurrence for these sizes and performs direct matrix tests in fifteen smaller examples.

## 4. Why the recovered space is insufficient

The script also constructs two smaller shift-invariant cubics, now without trace constraints, with three blocks of length $p=3$ or $5$. In each case the commutator is cyclic, $q=z^3+z$, and the simultaneous commutant of $F_x,F_y$ has dimension exactly $p$ by an independent rank test inside $k[C]$. It therefore equals $k[h-I]$.

Add $\ell^{\otimes3}$ where $\ell$ subtracts two neighboring coordinates of the first block. This vanishes when any argument is fixed by the shift. It changes neither $F_x,F_y$ nor the recovered space nor **any** multiplication by a vector in that space.

Any symmetry fixing the pair must commute with $F_x,F_y$. Its constant coefficient in $k[h-I]$ must be one since it fixes $x\ne0$. The script exhausts the $p^{p-1}$ candidates, retaining precisely the orthogonal ones that preserve all products.

| Dimension | Field | Symmetries fixing the pair before | After |
|---:|---:|---:|---:|
| 9 | 3 | 3 | 1 |
| 15 | 5 | 5 | 1 |

Thus even recovering the entire fixed multiplication data cannot replace checking products between the other vectors. The calculation makes no assertion about symmetries moving the pair. Run the linked script with Python 3.9 or later and assertions enabled.
