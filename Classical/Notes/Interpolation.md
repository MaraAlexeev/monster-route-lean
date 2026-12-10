# How to recover multiplication from the points

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for review. The first observation works in any real algebra. The reconstruction theorem concerns known Moonshine and uses a classical representation calculation.*

Imagine keeping just the places where three Leech descriptions meet. Erase the circles, the labels, the lengths and the multiplication table. Leave the points on the page, even allowing an arbitrary stretch or shear of the whole picture.

**There is only one way to put the multiplication back**, in the usual Moonshine normalization. One can recover it by solving linear equations.

This gives both directions of the connection. Multiplication tells us which small pieces can move and where their families meet. The places where they meet determine multiplication, including products between vectors that belong to different families.

How multiplication finds Conway’s deep holes (additional notebook, Holes.md) explains why some directions that seem possible at first cannot continue.

## How a few points force a circle

Take any real algebra with a positive inner product. Mark the points satisfying


```math
e^2=2e,\qquad (e,e)=1/2.
```


Suppose five distinct marked points lie in an affine plane. The plane cuts the sphere in a circle. **Every point of that circle must be marked.**

Indeed, on writing the circle as $`m+u\cos t+v\sin t`$, every component of $`e^2-2e`$ becomes a trigonometric polynomial of degree at most two. Five distinct zeros force it to vanish identically. Equivalently, multiply by $`\exp(2it)`$ to obtain an ordinary polynomial of degree at most four in $`\exp(it)`$.

Thus, under the [proposed recognition argument](Reason-geometry.md), five coplanar charge-one stresses suffice to recognize Moonshine in the unitary holomorphic class at charge 24 with no currents. Conversely Moonshine contains whole circles. This gives a finite test that asks for no derivatives or prescribed angles. It leaves open whether every candidate passes it.

The number five is sharp for this elementary circle argument. In coordinatewise multiplication on $`\mathbb R^4`$, give each coordinate basis vector squared length $`1/16`$. Twice the indicator of a two-element subset is marked. The four subsets $`12,34,13,24`$ give a rectangle, since opposite pairs have the same sum. All solutions are isolated. This example tests the elementary inference only.

## How the actual meeting points force motion

Five points on one circle are a useful thought experiment. The actual argument uses points spread over many different planes.

In a single Leech description a unit direction $`h`$ in 24 dimensions gives a point $`e(h)`$ by a quadratic formula, the oscillator square divided by two. The [meeting points](Crossings.md) in this description are precisely those for lattice vectors of squared length eight, rescaled to unit length.

Take any quadratic equation in the large space that holds at all these meeting points. Substitute $`e(h)`$ and square the error. This produces a nonnegative polynomial of degree at most eight in $`h`$.

Here is the special property of the lattice. On the norm-eight shell the average of **every** polynomial of degree at most eleven is exactly its average over the corresponding sphere. This is the [Leech shell design theorem](https://www.unige.ch/~laharpe/articles/10HaPaVe2006.pdf#page=16). For even harmonic degrees two through ten, the weighted theta series vanishes because it is divisible by $`\Delta^2`$ and has weight less than 24. Odd degrees cancel in opposite pairs. Harmonic decomposition gives the assertion.

The squared error averages to zero on the shell. So it averages to zero on the sphere. Being continuous and nonnegative, it vanishes everywhere.

**Every quadratic law true at the meeting points holds throughout their moving families.** In particular, even a different bilinear multiplication that satisfied $`e^2=2e`$ at those points would have to satisfy it on the full families. This part uses no Monster character table. It does require the configuration of points in the quadratic image of the sphere.

## Why the multiplication itself is unique

Here we need one fact about the known Monster. Write $`P`$ for the 196883-dimensional space perpendicular to the stress $`\omega`$. Its symmetric square is a sum of **four distinct irreducible representations**, each occurring once. Two are the scalars and $`P`$ itself. See [Meyer and Neutsch, equation (3)](https://archive.mpim-bonn.mpg.de/id/eprint/1389/1/preprint_1990_64.pdf#page=6). The decomposition holds over the complex numbers. We work in its real model.

Center the meeting points by subtracting their mean $`o`$. By invariance the mean lies on the stress line. Pairing with $`\omega`$ gives $`o=\omega/24`$. Write $`y=e-o`$. If $`*`$ denotes multiplication projected onto $`P`$, direct expansion gives


```math
(y,y)=23/48,\qquad y*y=(11/6)y.
```


Let $`F_y`$ denote multiplication by $`y`$ on $`P`$ using this projected product.

**Key fact.** The symmetric matrices $`yy^t`$ of the centered meeting points span *every* symmetric matrix on $`P`$.

Here is a short way to check it. Start with one such $`y`$ and all its images under the Monster. Its square matrix has a nonzero scalar projection because its trace is positive. Its projection onto the copy of $`P`$ is a nonzero multiple of $`F_y`$. Indeed the adjoint of the map $`v\mapsto F_v`$ sends $`yy^t`$ to $`y*y=(11/6)y`$, and composing the map with its adjoint acts by a scalar on its image.

Suppose one of the other two irreducible pieces were missing. Every equivariant linear operator on symmetric matrices acts by a scalar on each of the four pieces. It would therefore send $`yy^t`$ into


```math
\operatorname{span}\{I,F_y,yy^t\}.
```


There is a particularly useful such operator. It sends $`vv^t`$ to $`F_v^2`$, and extends linearly by polarization because the formula is quadratic in $`v`$.

Consequently on the perpendicular complement of $`y`$ in $`P`$ we would have $`F_y^2=aI+bF_y`$. This allows at most two eigenvalues. But three are visible immediately in one Leech description.

| Vector perpendicular to $`y`$ and $`\omega`$ | Eigenvalue of multiplication by $`e`$ |
|---|---:|
| Difference of two other coordinate squares | $`0`$ |
| Mixed oscillator in the chosen coordinate and another | $`1`$ |
| A twisted weight-two state excited in another coordinate | $`1/16`$ |

These are the ordinary and half-integer oscillator energies along the chosen line. See the local description (additional notebook, Four.md) and twisted calculation (additional notebook, Tangents.md). Subtracting $`o`$ shifts all three by $`-1/12`$. They stay distinct. This contradiction proves the key fact.

## Instructions for recovering the table

The input is just the finite set of points in its affine span. The only additional information used in the recipe is the usual normalization for the known Moonshine problem.

1. Take the mean as origin and call the resulting vectors $`y`$. They span the translation space by the key fact.
2. Find the quadratic form taking the constant value $`23/48`$ on every $`y`$. It exists because the original metric does this. It is unique because the matrices $`yy^t`$ span. Polarization gives every inner product.
3. Find the vector-valued homogeneous quadratic map $`Q`$ with $`Q(y)=(11/6)y`$ on all the marked vectors. The same argument, one output coordinate at a time, gives existence and uniqueness. Then


```math
u*v=\tfrac12\big(Q(u+v)-Q(u)-Q(v)\big).
```


4. Adjoin an identity $`i`$ perpendicular to this space with $`(i,i)=3`$. The original product is


```math
uv=u*v+(u,v)i/3.
```


The last term follows by pairing with the identity. Restore the original points as $`e=y+i/12`$.

In particular the group of **affine** permutations of this point configuration is exactly the Monster. Each must preserve the two unique interpolants and hence the table. Conversely the Monster preserves the points and acts faithfully since they span after centering. Here we use the [known full group theorem](https://arxiv.org/pdf/2508.01037).

## Even the directions suffice for the group

Replace each centered point by the unoriented line through it. Forget the lengths and allow all real projective transformations. **The group is still exactly the Monster.**

Here is the argument from the [independent review](Review-interpolation.md). Any linear transformation fixing all these lines individually is scalar. Otherwise the spanning representatives split into different eigenspaces and their squares miss all mixed terms between the eigenspaces. Thus the projective group acts faithfully on a finite set. Lifting its members with absolute determinant one gives a finite linear group, including both signs. Average an inner product over it. By Monster irreducibility the result is proportional to our original metric, so every such lift is orthogonal.

To recover orientations, join two lines when the absolute cosine exceeds $`1/23`$. In the original orientation all such pairs have positive inner product. Indeed $`(e,f)=(ef,f)/2\ge0`$ by nonnegativity of intrinsic energy, so the centered cosine is at least $`-1/23`$.

This graph is connected. In one Leech description the centered cosine for two norm-eight vectors of inner product $`r`$ is $`(3r^2/8-1)/23`$. Thus $`|r|\ge3`$ suffices for an edge. Use standard Leech coordinates scaled by $`1/\sqrt8`$. The coordinate representatives have one entry eight. Vectors with four entries $`\pm4`$ and all others zero belong to the lattice for every choice of the four signs, by the coordinate congruences. They connect any two coordinate representatives. Every other norm-eight vector either has a coordinate of magnitude at least three or has at least four of magnitude two, since the sum of the integer squares is 64. In the latter case match four signs to get an edge to a connector. Finally the descriptions meet in a connected union by [triality](Crossings.md).

It follows that an orthogonal lift either preserves all the actual orientations or reverses them all. Exactly one sign therefore permutes the original centered points, and that lift preserves multiplication.

## What all quadratic equations see

There is another way to state the result. Write down *every* scalar polynomial of degree at most two that vanishes on the meeting points in their affine span. Its constant and linear terms can be replaced there by the quadratic expressions in steps 2 and 3. The resulting homogeneous quadratic vanishes on the centered points, so it vanishes identically.

Thus the common real zeros of all those equations are exactly


```math
(y,y)=23/48,\qquad Q(y)=(11/6)y .
```


On restoring $`i/12`$ these are precisely the charge-one stresses. This includes any isolated solutions at that length. In particular quadratic equations alone cannot cut the finite meeting set away from the moving families.

The reconstruction assumes that the finite configuration is already present. It explains how much the points determine. The open problem is to force even a first circle from the general hypotheses in the illustrated argument (additional notebook, Motion.md).

See also the halving test in the opposite direction (additional notebook, Half.md) and [the independent check and extension to other orbits](Review-interpolation.md).
