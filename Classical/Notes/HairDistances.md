# Recovering the Monster from distances

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The symmetry group of a regular solid can be recovered from a table of distances between its vertices. There is an analogous statement here. Once the theory is identified, keep only the possible charge-one local stresses and their pairwise distances. The full group preserving those distances is exactly the Monster.

In fact any nonempty Monster-invariant selection of such stresses suffices. In particular we may use just the finite set where the continuous families meet, provided we use the [proposed description of those meetings](HairAxisGeometry.md). The distance argument itself needs none of that description.

This is a corollary of classical representation theory. It explains why discarding the multiplication table at the **end** retains the symmetry group. Constructing the configuration or its distances independently is a separate problem.

## The geometry on three meeting families

Use the actual Euclidean metric from the invariant form on the real weight-two space. A stress from a unit free direction $`u`$ is denoted by $`e(u)`$. For two lines in the same Leech presentation,


```math
2(e(u),e(v))=(u,v)^2,\qquad
          \|e(u)-e(v)\|^2=1-(u,v)^2 .
```


This follows by pairing the two free oscillators in both ways. Opposite directions give the same point. Thus one family is a copy of real projective 23-space with the indicated distance.

In the [explicit triality construction](LeechReason.md), start with the 24 orthogonal directions belonging to one norm-eight class. Here norm means squared length. In the neighboring lattice calculation there is a triple of orthogonal currents at each position and the simultaneous rotation cycles the three axes. Each current in a triple has the same square stress, the charge-one stress of its position. Thus all 24 coordinate points are shared by the three presentations.

For directions in **different** members of this triple write the real unit coordinate vectors as $`a,b`$ in those matched axes. Then


```math
2(e(a),e'(b))=\sum_{i=1}^{24}a_i^2 b_i^2 .
```


Indeed in each presentation the diagonal terms are the common coordinate stresses with coefficients $`a_i^2`$ or $`b_i^2`$. The mixed terms have one current in each of two distinct positions. They are perpendicular to all the diagonal terms by their separate energies. They are also perpendicular to mixed terms in the other presentation. Different position pairs have different energies, and at the same pair the corresponding currents are orthogonal. The states being paired lie in the intersection of the common fixed algebra and the root tensor product inside the neighboring lattice theory $`V_N`$. Their vacuum pairings agree there by restriction. The other pairings follow by the order-three symmetry.

The sum equals one exactly at matching coordinate lines. Thus any two members of this triple meet at exactly those 24 points, and their tangent spaces there are mutually perpendicular. For the latter assertion vary one direction about a coordinate point in each presentation and take the mixed derivative of the displayed pairing.

In fact this accounts for every intersection if we use [the three-family result](HairAxisGeometry.md). Take any intersection and use one incident presentation as the starting one. Its point comes from a Leech vector of squared length eight. The simultaneous rotation for that vector gives three distinct families through the point. Since exactly three are possible, these exhaust the incident ones. **Any two families that meet have exactly 24 points in common, and the same third family passes through all 24.**

Within one family these intersections occur in $`398034000/48=8292375`$ sets of 24 perpendicular lines. The numerator counts squared-length-eight vectors in the Leech lattice. For the partition into sets, see [the reduction modulo twice the lattice](LeechReason.md). This is a statement about the movable solutions. Isolated charge-one stress vectors are outside this description.

## Why distances determine every symmetry

Let $`X`$ be any nonempty Monster-invariant subset of real charge-one stress vectors in Moonshine. Write $`\omega`$ for the total stress. Use the full first-mode product. For every $`e\in X`$,


```math
e_1 e=2e,\quad (e,e)=(e,\omega)=1/2,\quad
       (\omega,\omega)=12,\quad \omega_1e=2e.
```


Center at $`\omega/24`$ and put $`a=e-\omega/24`$. Then $`a`$ belongs to the 196883-dimensional primary space $`P=\omega^\perp`$ in weight two. Every centered point has squared length $`23/48`$. Consequently the pairwise distances determine the entire Gram matrix of the centered points.

These points span $`P`$ by irreducibility. A distance-preserving permutation therefore extends uniquely to an orthogonal map of $`P`$. To see why it preserves the algebra, consider the symmetric cubic


```math
C(x,y,z)=(x_1 y,z),\qquad x,y,z\in P.
```


It is invariant under the Monster. Its value at every centered point is


```math
C(a,a,a)=2(1-2/24)\|a\|^2\ne0 .
```


By the [classical symmetric-square decomposition, equation (3)](https://archive.mpim-bonn.mpg.de/id/eprint/1389/1/preprint_1990_64.pdf#page=6), $`P`$ occurs just once in its symmetric square. Hence the invariant symmetric cubic is unique up to scale.

There is even a direct reconstruction prescription. Form the Euclidean space from the Gram matrix and find the symmetric trilinear form $`D`$ of **smallest squared norm** subject to the linear equations


```math
D(a,a,a)=253/288
```


at all the centered points. The norm is the sum of squared entries in any orthonormal basis. The feasible set is a nonempty closed affine subspace because $`C`$ works. Hence it has a unique nearest point to zero, for finite or infinite $`X`$.

The minimizer is invariant under every isometry of the point set by uniqueness. In particular it is Monster-invariant. The multiplicity-one result forces it to be a scalar multiple of $`C`$, and the prescribed nonzero value fixes the scalar. Thus $`D=C`$. The group is used in proving this prescription works. No group elements are required to carry it out from a given finite distance table.

Explicitly, choose a basis $`a_i^{\otimes3}`$ among the centered cubes for their span. Independence and the coefficients use only distances. Their Gram matrix is


```math
H_{ij}=\big(23/48-d_{ij}^2/2\big)^3 .
```


The minimizer lies in the span since the orthogonal part would increase the norm without affecting the constraints. Solve $`H\lambda=(253/288)\mathbf1`$ with the all-ones column on the right. Then $`C=\sum_i\lambda_i a_i^{\otimes3}`$, using the inner product to identify vectors and linear forms.

Extending by the identity on $`\omega`$ recovers preservation of the full multiplication. Indeed $`C`$ determines the primary part of each product, and its component along $`\omega`$ follows from $`(x_1y,\omega)=2(x,y)`$. The [classical full group theorem](https://arxiv.org/pdf/2508.01037#page=25) identifies that group with the Monster acting faithfully. Conversely every Monster element preserves these distances and permutes $`X`$ by assumption.

Even a distance-preserving map from one such set into arbitrary real charge-one stresses comes from a unique Monster element. It extends orthogonally because the source Gram space has the full dimension and all targets have the same centered norm. Pull the target cubic back to the source. It satisfies the source equations and has the same norm as their unique minimizer, hence equals it.

This proof takes the whole distance table as input. For the actual marked meetings, the [rigidity argument](HairMetricRigidity.md) recovers that table from distances within individual families. Even [which families meet](HairTriangles.md) determines the group.

## A finite polytope

Take all the points at which the movable locus fails to be locally a smooth manifold. By the intersection description these are precisely the triple meetings. The set is finite, nonempty and intrinsic. Take its convex hull in its affine span.

Every selected point is a vertex. They all lie on a common sphere, and the tangent hyperplane there singles out that point. The mean of the vertices is $`\omega/24`$, since the centered mean is Monster-invariant in a nontrivial irreducible representation. Thus their affine span has dimension 196883. Every Euclidean symmetry of the polytope permutes its vertices and conversely every distance-preserving permutation extends to this span. The result above proves that **the full Euclidean symmetry group of this finite polytope is the Monster**.

Even without classifying the meetings one can take any single Monster orbit of an explicit triality meeting point and get a vertex-transitive polytope with the same full symmetry group. The advantage of the first definition is that it picks the vertices without naming a group or choosing an orbit. No assertion of flag transitivity or of historical priority is intended.
