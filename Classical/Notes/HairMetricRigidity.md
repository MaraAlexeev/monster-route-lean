# Can one bend the geometry while keeping each family rigid?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The answer appears to be **no**, even if one allows as many extra Euclidean dimensions as one likes.

Keep the actual finite list of marked Moonshine meeting points, including the identifications between families. Measure distances only between points belonging to a common family. Subject to the [linear gluing lemma](HairGluing.md), every Euclidean placement with these measurements has the original distances everywhere.

This is a private proposed proof. The other [reconstruction from triples](HairTriangles.md) can start with much less information. The question here is whether **every placement of the individually marked points** must give the same answer. We impose no symmetry on a competing placement.

## First recover a linear map

A frame can be recognized as any 24 mutually distance-one marks in a family, since this means their directions are perpendicular. Every shared frame consists of 24 points with centroid $`\omega/24`$. All frames in a family have that same centroid. Every affine relation within a family persists in the new placement. Indeed, for coefficients summing to zero the squared length of a linear combination of points is


```math
-\tfrac12\sum_{ij} c_i c_j d_{ij}^2 .
```


So all the centroids in a family still agree. They agree between neighbors by the shared frame, hence everywhere by connectedness.

Subtract this common center in both placements. Within each family there is now a linear map sending every centered point $`a=e-\omega/24`$ to its new position. The marked projectors span the symmetric matrices (the coordinate frames and four-coordinate signs suffice, as in the gluing proof). Extend the centered map by zero on the trace direction. These maps agree at every identification. The gluing lemma therefore makes them restrictions of **one linear map** $`T`$ on the traceless weight-two space $`P`$ of dimension $`d=196883`$.

It remains possible in principle that this map stretches an unmeasured distance. But each original $`a`$ has squared length $`n=23/48`$, fixed by the distances to the points of a frame in its own family. Consequently


```math
\langle T^*T-I,aa^t\rangle=0
```


in the trace inner product for every marked point. We will show that these tests detect every symmetric matrix. Then $`T^*T=I`$.

## Why even one orbit measures every quadratic form

Here we use the actual Monster action on the original points. By the [classical decomposition, equation (3)](https://archive.mpim-bonn.mpg.de/id/eprint/1389/1/preprint_1990_64.pdf#page=6), the symmetric square of $`P`$ has four inequivalent irreducible constituents, each once. It suffices to show that the matrix $`X=aa^t`$ has a nonzero component in each. Indeed the span of its orbit is an invariant subspace.

Here is a short proof for the meeting points, adapted from [the interpolation argument](Interpolation.md). Denote projected multiplication by $`F_a`$. The scalar projection of $`X`$ is nonzero by its trace. Its projection on the copy of $`P`$ is proportional to $`F_a`$ and nonzero. Indeed $`x\mapsto F_x`$ is equivariant, its adjoint sends $`X`$ to $`F_a a=(11/6)a`$ by the stress equation, and composing with the adjoint acts by a scalar on the image.

If either remaining constituent were missing, every equivariant linear operator would send $`X`$ into the span of $`I,F_a,X`$. This follows by taking the projections of $`X`$ on the at most three constituents present. Apply this observation to the linear operator defined by $`xx^t\mapsto F_x^2`$, which exists by polarization. On $`a^\perp`$ it would give a quadratic equation for $`F_a`$, allowing at most two eigenvalues.

But three eigenvalues are visible in the Leech lattice. Take the first coordinate of a meeting frame as the direction of $`e`$. Multiplication by $`e`$ gives zero on the difference of two other coordinate squares and one on a mixed oscillator with exactly one first index. On a symmetrized shortest momentum supported on a Golay octad containing the first coordinate it gives $`(2/\sqrt8)^2/2=1/4`$, the first coordinate's share of the momentum energy. Such momenta include the all-positive octad in the usual coordinates. All three vectors are perpendicular to both $`a`$ and $`\omega`$. Passing to $`F_a`$ shifts all three eigenvalues by the same $`-1/12`$. This contradiction proves the assertion.

## A second check that also works away from meetings

The following computation gives the exact size of all four projections. An independent model calculation reproduced the four fractions. The [gluing argument has its own review](HairGlueReview.md). Human review remains open.

Let $`F_x`$ be multiplication by $`x`$ projected back to $`P`$, and write $`F`$ for the map $`x\mapsto F_x`$. In an orthonormal basis put


```math
K(X)=\sum_i F_i X F_i .
```


This self-adjoint operator commutes with the group. The [trace formulas of Matsuo](https://arxiv.org/pdf/math/0007169#page=16) give


```math
\operatorname{tr}(F_x F_y)=A(x,y),\qquad A=13858/3,
 \qquad
 \operatorname{tr}(F_xF_yF_z)=899(F_xy,z).
```


By symmetry of the cubic, $`K`$ therefore has eigenvalue $`A`$ on $`I`$ and $`899`$ on $`F(P)`$. These spaces are orthogonal since $`P`$ has no invariant linear functional.

On symmetric matrices the fourth trace gives


```math
K^2(X)=\tfrac{148}{3}K(X)+\tfrac{496}{3} FF^*(X)
       +\tfrac{965}{9}\operatorname{tr}(X) I+\tfrac{1085}{9}X.
```


To check the contraction, write $`(K^2 X)_{ij}`$ as the sum of $`X_{kl}\operatorname{tr}(F_i F_k F_l F_j)`$ over $`k,l`$. In cyclic order each adjacent pairing of two cubic vertices has coefficient $`496/3`$, the opposite pairing $`-116`$. The two adjacent metric pairings have coefficient $`965/9`$ each and the opposite one $`40/3`$. These are the traceless coefficients. To pass from full traces, multiplication by $`x\in P`$ has blocks $`0,x^t/\sqrt3,x/\sqrt3,F_x`$ in the splitting off of the unit direction. Expand the trace and subtract the terms passing through that direction. The [trace calculation](Local-algebra-next.md) gives details.

On the remaining orthogonal complement the quadratic equation has roots $`155/3`$ and $`-7/3`$. To see that both occur, compute the four squared projection lengths $`u,v,w,r`$ of $`X`$ in order. Since $`e_1e=2e`$ and $`\omega`$ acts by two, $`F_a a=b a`$ with $`b=11/6`$. Thus


```math
u=n^2/d,\qquad v=b^2 n/A,
```


the latter because $`F^*X=F_a a`$ and $`F^*F=A I`$. Also $`\langle X,KX\rangle=\|F_a a\|^2`$. Therefore


```math
w+r=n^2-u-v,\qquad
 \tfrac{155}{3}w-\tfrac73 r=b^2 n-Au-899v.
```


The four answers are


```math
\frac{529}{453618432},\quad
 \frac{2783}{7982208},\quad
 \frac{3151}{93152},\quad
 \frac{732665}{3749096}.
```


All are positive. Four nonzero invariant eigenspaces exhaust the four irreducible constituents, so each is irreducible. This proves the required spanning assertion. In fact this last calculation applies to the orbit of any real charge-one stress in the actual Moonshine theory.

## An explicit prescription

Take formal vectors for the marked points. Set a frame centroid to zero and impose every within-family affine relation. The resulting space has dimension $`196883`$ by gluing. Indeed each local affine span is precisely the trace-one hyperplane of its matrix space, and the shared frame identifies the trace directions. Solve the **linear** equations $`B(a,a)=23/48`$ for a symmetric bilinear form $`B`$ on that quotient. The original placement gives a solution and the orbit calculation proves uniqueness. This is an exact prescription, far too large for routine computation.

Allowing a different list of identifications changes the problem. See the [controls](HairGluingControl.md). We still need an independent reason for this global pattern.
