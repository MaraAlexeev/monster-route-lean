# Recovering the families from the minimizing stresses

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private mathematical note. Assume the identification in [the sparse-line argument](HairSparseLine.md). Keep only the finite distance table of all the minimizing stresses. The families can be recovered by linear algebra and a graph with a simple edge test. Their meeting stresses can then be constructed in the same Euclidean space. No group enumeration or assumption about the closest pairs is needed.

Use the invariant Euclidean metric. Realize the table in its affine span by the usual Gram construction with any one point as origin. Write $`X`$ for this configuration and


```math
t(x,y)=1-d(x,y)^2=2(x,y)
```


where the last pairing is in the original weight-two space. A direction $`u`$ of unit length in a Leech presentation gives the stress $`Q(uu^t)`$ with
$`2(Q(A),Q(B))=\operatorname{tr}(AB)`$ on symmetric matrices. The marked directions in that presentation are precisely the lines of Leech vectors of squared length six. Each belongs to only one family by [the intersection argument](HairAxisGeometry.md).

## The interpolation fact

Every nonempty Leech shell on rescaling to the unit sphere is an 11-design. For completeness, a harmonic homogeneous polynomial of positive even degree $`j\le10`$ gives a weighted theta cusp form of weight $`12+j`$ by Poisson summation. Its order at infinity is at least two by the absence of roots. The valence bound forces zero. Odd moments vanish by symmetry, and harmonic decomposition gives the assertion.

Consequently any real polynomial of degree at most two in the ambient coordinates that vanishes on the marks of one family vanishes on that entire family. Substitute $`Q(uu^t)`$ and square. This gives a nonnegative polynomial of degree at most eight whose spherical integral vanishes by the design. The affine-linear case shows that each whole family already lies in the recovered affine span. Polynomials given just on that span can be extended to the ambient space.

## A finite edge test

Find the vector space of all real polynomials of degree at most two vanishing on $`X`$. At each $`x\in X`$, let $`T_x`$ be the common kernel of their differentials at $`x`$, in the translation space. Both steps are linear systems.

**Join distinct points $`x,y`$ when**


```math
t=t(x,y)>0,\qquad
 \|\operatorname{proj}_{T_x}(y-x)\|^2=t(1-t).
```


The rule is symmetric as a consequence of the proof. The connected components are exactly the marked families.

First $`T_x`$ is precisely the ordinary 23-dimensional tangent to the family at $`x`$. Interpolation gives one inclusion. For the other, the coordinates of the Griess equation $`z_1z=2z`$ give qualifying polynomials, whether or not the observer knows this equation. Differentiation forces $`x_1v=v`$. In the Leech presentation for $`x`$, the weight-two oscillator space has this eigenvalue exactly on the mixed oscillators between its line and its perpendicular. For a momentum $`a`$ of squared length four the eigenvalue is $`(a,w)^2/12`$, where $`w`$ on the marked line has squared length six. The minimum of the lattice gives $`|(a,w)|\le3`$. The twisted weight-two space has energies $`1/16`$ and $`9/16`$ along that line. These exhaust the possibilities and prove the tangent claim.

Write $`Q(A)`$ for the orthogonal projection of $`y`$ to the oscillator space of this presentation. The matrix is positive semidefinite with trace one. Indeed $`Q(I)=\omega`$ gives the trace, and for every unit $`u`$,


```math
u^t A u=2(Q(uu^t),y)=(Q(uu^t)_1 y,y)\ge0.
```


Here invariance and $`y_1y=2y`$ give the equality, and the single-line energy is nonnegative in both Leech summands.

Take the first coordinate along $`x`$. Then $`t=A_{11}`$ and the projected squared length in the test is $`\sum_{j>1} A_{1j}^2`$ by the mixed-oscillator normalization. For a point of the same family $`A`$ is a rank-one projector so the equality holds. Conversely the equality says $`(A^2)_{11}=A_{11}`$. All eigenvalues of $`A`$ lie in $`[0,1]`$, so the first coordinate vector is supported on eigenvalues zero and one. Since $`t>0`$, one occurs. Trace one makes $`A`$ a rank-one projector, and $`\|Q(A)\|^2=1/2`$ exhausts $`\|y\|^2`$. Thus $`y`$ lies in this same family. This also gives a strict, data-dependent bound for every positive cross-family overlap $`t`$,


```math
\|\operatorname{proj}_{T_x}(y-x)\|^2<t(1-t).
```

Finally any two distinct orthogonal lines in one family have a marked line nonorthogonal to both. The product of their two squared projections on a random unit vector has positive spherical mean, hence positive shell mean by the design. Each component therefore has diameter at most two.

## Construct the meeting points

For each component repeat the degree-at-most-two interpolation on that component alone and take the common real zero set in its own affine span. This recovers exactly its whole projective family. Inclusion follows as above. Conversely the span sits inside the trace-one symmetric matrices of this presentation, where $`A^2=A`$ is a system of qualifying equations and cuts out precisely the rank-one projectors. Now intersect the recovered families. The [meeting theorem](HairAxisGeometry.md) identifies the resulting points and frames. All distances and identifications are retained, including those between different families.

There is a second route without the tangent test if one grants the full classification of moving stresses. Take the common real zero set of the original global quadrics and discard its isolated points. Every family is included by interpolation. Every solution satisfies $`z_1z=2z`$ and $`\|z\|^2=1/2`$, so is a real charge-one Virasoro vector by skew symmetry and the absence of weight one. Hence every nonisolated solution belongs to the moving locus. This recovers exactly the union. The meetings are its nonmanifold points, since locally three balls meet only at their centers. Removing them and taking closures of the connected components recovers the individual families.

## How close can points from two meeting families come?

For distinct marks in one family the largest possible $`t`$ is $`4/9`$ by the lattice minimum, attained for inner product four. In the standard Leech coordinates divide $`(5,1^{23})`$ and $`(1,5,1^{22})`$ by $`\sqrt8`$.

For two different families that meet, the exact maximum is **$`9/32`$**. In the shared frame let $`\alpha_i`$ be the squared-length-eight lattice vectors of the first presentation. Put $`m_i=(w,\alpha_i)`$ for a squared-length-six vector $`w`$. All $`m_i`$ have the same parity because all $`\alpha_i`$ are congruent modulo twice the lattice. Also $`|m_i|\le5`$ by the minimum and $`\sum m_i^2=48`$. Use $`n_i`$ for the corresponding integers of the second mark in its own presentation. The [cross pairing](HairDistances.md) gives


```math
t=\sum_i m_i^2n_i^2/48^2.
```


For odd entries the square budget permits either one absolute five or three absolute threes, all others of absolute value one. Thus $`\sum m_i^4\le648`$. For even entries three absolute fours are impossible. They would give $`2w=\pm\alpha_i\pm\alpha_j\pm\alpha_k`$, contradicting the common nonzero class modulo twice the lattice. Two or fewer fours give at most $`576`$ for the fourth sum. Cauchy gives $`648/48^2=9/32`$.

For attainment fix any frame position in each presentation. On the shell the inner product $`m`$ with that frame vector has


```math
\mathbb E\prod_{j=0}^4(m^2-j^2)=5760/13>0,
```


by the degree-ten design and the spherical moment formula $`\mathbb E m^{2k}=48^k(2k-1)!!/(24\cdot26\cdots(24+2k-2))`$. Thus absolute five occurs at the chosen position in both families and gives equality.

This last numerical argument uses a shared frame. It leaves open a uniform closest-pair comparison for disjoint families. The finite tangent test works for those pairs as well.
