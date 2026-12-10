# Finite Euclidean tests for the meeting rules

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Preliminary, awaiting a separate adversarial check. Private calculation using the local Leech charts of [the controls](HairGluingControl.md). I found a forbidden configuration, a finite example if perpendicularity is dropped, and a finite construction with exact distances on every prescribed bounded neighborhood. **A faithful finite rival with all the cross distances is still open here.** The last construction has a precise test for extra coincidences. It provably fails that test on some graphs of arbitrarily large girth.

Use all $`8\,292\,375`$ disjoint Leech frames in every family. Each meeting joins three families and matches all 24 positions bijectively. In the strong problem we want a finite connected arrangement, no further intersections and the complete metric across each meeting. I allow any Euclidean dimension. I use no multiplication or global group of Moonshine.

For calculations double the inner product of the controls. A chart then has unit vectors $`p(u)=uu^t`$ with pairing $`(u^tv)^2`$. Across a meeting the pairing must be the dot product of the two lists of squared coordinates. Divide squared distances by two to return to the usual normalization. Equivalently use just the centered charts $`p(u)-I/24`$ and restore the same scalar coordinate everywhere. Orthogonal frame centroids agree by the within-chart metric and connectedness. On the sum-zero coefficients of any frame its 24 projectors give an isometry into the centered space.

## 1. A forbidden array with just one specified crossing

Arrange nine distinct families in a square. Each of its three rows is a meeting triple, as is each of its three columns. Call the common row frames $`X_i`$ and column frames $`Y_j`$, with their own position labels. At cell $`(i,j)`$ the two frames are in the same family.

**The square is impossible if even one cell changes from a coordinate frame to the following odd Leech frame**, up to chart symmetries, permutations and exchanging the two frames. The other eight changes and their matchings are unrestricted. This uses Euclidean distance and the cross formula. No global symmetry is required.

### A change with a large simple singular value

Use the usual Golay coordinates with denominator $`\sqrt8`$ suppressed, as in [the local lattice calculation](HairGlueReview.md). Choose three positions $`T`$. Take these 24 vectors.

* Three have entries $`(5,-3,-3)`$ in some order on $`T`$ and $`1`$ elsewhere.
* For each octad through $`T`$, put $`-3`$ on its other five positions and $`1`$ everywhere else.

All have norm eight. Each has odd coordinates congruent to 1 modulo four and sum 4 or 20. Their pairwise half differences are even-coordinate lattice vectors. Indeed the positions congruent to 2 modulo four in a half difference form the symmetric difference of two sets, each either $`T`$ or an octad through $`T`$ with $`T`$ removed. This is a codeword, and the coordinate sum is divisible by eight. Thus all 24 lines belong to the same frame.

Write $`A`$ for the squared orthogonal change restricted to sum-zero coefficients. Its top singular value is simple and equals $`a=5/8`$. The two unit singular vectors $`u,v`$ are normalized centered indicators of the respective triples, namely the three coordinate positions and the three exceptional vectors above.

For a direct check, the 21 sets of five give a $`2`$-$`(21,5,1)`$ design by the Steiner property. In the full squared change multiplied by 64 subtract the all-ones matrix and divide by eight. The result has two diagonal blocks, $`2I_3+J_3`$ and the incidence matrix of that design, up to transpose. Both have row and column sums five. The remaining singular values of $`A`$ are all $`1/4`$.

We also need a fact about **any** squared Leech change starting on a frame with three distinguished positions. Its transpose cannot kill that centered triple indicator. Otherwise every target axis has the sum of its squared coordinates on the triple equal to $`3/24`$. The three absolute lattice numerators there must have squares adding to eight, hence be $`2,2,0`$ in some order. But the target axes are congruent modulo twice the Leech lattice. On the three positions their supports of numerators congruent to two modulo four can only agree or complement, since a lattice vector has uniform parity. Complementation would change the support size. Thus one coordinate is zero on every target axis, an impossibility. Here we used the standard fact that any Leech frame can be put in the usual coordinate form.

### Propagation around a rectangle

Regard the frame labels as isometries $`X_i,Y_j`$ on sum-zero coefficients. Write $`A_{ij}=X_i^tY_j`$. The cross formula across column $`j`$ implies


```math
X_i^t X_k=A_{ij} A_{kj}^t \qquad(i\ne k).
```


Likewise $`Y_j^tY_l=A_{ij}^t A_{il}`$ for $`j\ne l`$. Place the specified crossing at $`(0,0)`$. Each rectangle using that corner has matrices


```math
\begin{pmatrix}A&B\\ C&D\end{pmatrix},
 \qquad AC^t=BD^t,\quad A^tB=C^tD.
```


Hence $`AA^tB=BD^tD`$, so $`BB^t`$ commutes with $`AA^t`$. Likewise $`C^tC`$ commutes with $`A^t A`$. Simplicity gives eigenvectors $`u`$ for $`BB^t`$ and $`v`$ for $`C^tC`$. Write


```math
B^tu=b y_j,\qquad Cv=c x_i
```


with unit vectors and positive coefficients, possible by the preceding nonvanishing fact. Then $`By_j=bu`$ and $`C^t x_i=cv`$. The rectangle equations give


```math
b D y_j=ac x_i,\qquad c D^t x_i=ab y_j .
```


Taking the same scalar product gives $`b=c`$ and $`D y_j=a x_i`$, $`D^t x_i=a y_j`$. This works for all four rectangles. Thus the positive coefficient $`b`$ is common. Compare the pairing of $`Y_1y_1`$ with $`Y_2y_2`$ through row zero and through row one. This gives $`b^2=a^2`$.

Set $`x_0=u,y_0=v`$. Among the six unit vectors $`X_i x_i,Y_j y_j`$ all mixed pairings are $`a`$ and all distinct same-side pairings are $`a^2`$. Consequently


```math
\left\|\sum_i X_i x_i-\sum_j Y_j y_j\right\|^2
 =6(1-a)(1-2a)=-9/16 .
```


This proves the obstruction. It uses only pairings of marked points. For a repeated identical change the last contradiction applies directly, without the rectangle propagation.

I independently checked the witness by generating the extended binary Golay code from the cyclic polynomial $`1+x+x^5+x^6+x^7+x^9+x^{11}`$ and adding parity. The 24 exact integer vectors passed both lattice membership tests and had Gram matrix $`64I`$. For the matrix $`M`$ of squared numerators and $`t=(7,7,7,-1,\ldots,-1)^t`$, the checks gave $`Mt=M^tt=40t`$ and $`MM^t=256I+160J+8tt^t`$.

## 2. A finite faithful arrangement if tangent angles are dropped

Index families by $`s\in(\mathbb Z/3)^{\mathcal F}`$, one coordinate for each frame. Meeting triples vary one coordinate $`F`$, always matching the same 24 positions in that frame.

For a frame $`F`$, write $`D_F`$ for diagonal projection in its coordinates, and $`m=|\mathcal F|`$. Send a matrix $`Z`$ in chart $`s`$ to


```math
\frac1{\sqrt m}\bigoplus_{F\in\mathcal F}
 \left(D_F Z,\ e_{s_F}\otimes (1-D_F)Z\right),
```


where $`e_0,e_1,e_2`$ are orthonormal. Each chart embeds isometrically. Equality of two chart points implies equality of their original matrices, by summing the three slots in any one block and adding the diagonal part. At every differing coordinate the common matrix must be diagonal. A rank-one projector is diagonal only on a frame line, and different frames have disjoint lines. Hence every intersection is precisely intended. The arrangement is finite in families, compact, connected and has diameter at most one in the original normalization, since all cross pairings are averages of nonnegative pairings. The number of families $`3^m`$ is already too large for the actual geometry.

For a meeting at $`F`$ the cross operator is


```math
(1-1/m)I+D_F/m .
```


In particular corresponding unit tangents have pairing $`1-1/m`$. The array obstruction shows **no change of embedding** can fix the complete cross formula on this gluing.

Even just perpendicular tangent spaces are impossible on this particular full marked product. Suppose such a placement existed. Take its normalized orthogonal direct sum over all simultaneous Leech chart automorphisms, permuting the frame coordinates of the product index accordingly. Each summand still has all matchings and perpendicular tangents. To apply sign averaging at a particular meeting, also average over all product translations of the indices, so the averaged cross operator depends only on the changed coordinate and its increment. It is invariant under the Golay signs in that frame. Distinct off-diagonal position pairs have distinct nontrivial sign characters by dual code distance eight. So only corresponding off-diagonal pairs can have nonzero cross entries. But each such pair is a tangent at a common coordinate point of the two charts. Those entries vanish too. Diagonal pairings are already prescribed by the meeting. This would give the forbidden full cross formula.

### Even local commuting turns fail

Suppose for each of the two specified frames at one family there is an orthogonal turn cycling its meeting triple and fixing its common points. Let $`Q`$ project off the fixed subspace of the first turn, and $`R`$ similarly for the second. For a unit off-diagonal vector in the initial chart the vector and its next two images are orthonormal by the cross formula. All have the same fixed projection, whose squared norm is at most $`1/3`$ by Bessel. On the initial chart,


```math
Q\ \text{compresses to at least}\ (2/3)(I-D_X),
```


and likewise for $`R`$ with $`Y`$. Each kills its own diagonal.

If $`Q,R`$ commute, $`QR`$ kills the sum of those diagonals and $`Q+R\le I+QR`$. On the principal plane for $`a=5/8`$ the largest eigenvalue of $`(I-D_X)+(I-D_Y)`$ is $`1+a`$. Thus $`1\ge(2/3)(1+a)`$, impossible. This excludes commuting turns even with nontrivial return action on chart coordinates. It does not require that either turn act on the rest of the arrangement.

## 3. Exact Euclidean neighborhoods on one finite graph

For any prescribed radius there is a **finite** graph with every required incidence and a map of all its charts into one Euclidean space giving the exact tree distances throughout neighborhoods of that radius. It even has diameter at most one. The map may identify distant points. This distinction is essential.

Start with a connected finite incidence graph of sufficiently large girth, carrying a global frame labeling. For example take the finite coset construction in [the controls](HairGluingControl.md), with one generator of order three per frame and no short relations. Thus a meeting vertex of color $`F`$ has three incident families, each using its own frame $`F`$, identically labeled. Every family sees each color exactly once.

Use the finite projective Leech group $`H`$ acting by conjugation on symmetric matrices. For each frame the subgroup $`S_F`$ of Golay signs, modulo the central sign, has two elementary properties.

* Its average is $`D_F`$, as every off-diagonal entry transforms under a nontrivial character.
* Its common invariant real lines in the original 24-space are just the axes of $`F`$, since those sign characters before quotienting are distinct.

Assign to **each incidence edge** at $`F`$ an independent value in $`S_F`$. Use the entire finite product $`\Omega`$ of such assignments, with uniform weights. Give each oriented edge its joint label in $`H^\Omega`$, reversing by inversion.

Take the connected component starting at a chosen family and identity in the following finite cover. A lift carries an additional transport $`h\in H^\Omega`$. Traversing an edge multiplies $`h`$ on the right by its joint label. At a lifted family place


```math
J_h Z=|\Omega|^{-1/2}\bigoplus_{\omega\in\Omega}h_\omega Z ,
```


where the action on matrices is conjugation. The formula is independent of sign representatives. Every chart is isometric, and every indicated match is exact. All rank-one pairings are nonnegative. The entire construction uses only a finite group of isometries and the given local charts.

On any path projecting to a simple path, successive incidence labels are independent. Averaging the product of transports therefore gives exactly the product of the successive diagonal projections, using $`D_F^2=D_F`$ at a meeting. This is precisely the tree pairing of the controls. Choose the girth large enough to cover all paths of length twice the desired neighborhood radius in incidence edges. Thus all nearby cross distances, and all nearby exclusions of intersections, hold simultaneously. The construction imposes genuine Euclidean distances globally.

## 4. Where faithfulness first needs proof

A coincidence uses the **same original line** $`u`$ on both sides, by the all-trivial assignment. Take a path joining the two lifted carriers. If a base incidence occurs an odd number of times, vary only its sign. Then all of $`S_F`$ must preserve $`u`$, so $`u`$ belongs to $`F`$. Every odd incidence must have that same color, since the frames are disjoint.

The odd incidence set has boundary exactly the two base endpoints modulo two. The subgraph of one color is a disjoint union of stars. Hence distinct base endpoints must be intended neighbors. In that case take the prescribed two-edge step from the first lift across the shared frame. The image point is unchanged, and we are reduced to a coincidence between two lifts of the **same** base family. For such a coincidence there are no odd incidences, since a union of stars has no nonempty cycle modulo two.

Here is the resulting exact finite test. At every base family form the subgroup $`K`$ of joint products on closed walks based there. For every $`1\ne h\in K`$, check that the matrices $`h_\omega`$ have **no common invariant real line**. One can use either sign representative and intersect real $`\pm1`$ eigenspaces, keeping all possible choices of signs. Only products of walks with zero incidence parity need testing. This test is necessary and sufficient for faithfulness of this construction. Indeed the transports at the lifts of one base family form a right orbit under $`K`$, freely, and the formula for $`J_h`$ detects equality exactly by that common line condition.

There is a danger from independent simple factors. Suppose one assignment maps the based loop group onto the simple projective Leech group. Collect all surjective assignments with that same kernel. Their outputs differ by fixed automorphisms. The joint image contains a copy of the simple factor supported only on this class. To see this, project the loop group to all other coordinates. If the chosen simple quotient factored through that image, successively taking kernels of coordinate projections would make it a section of one coordinate subgroup. More precisely, restrict to the kernel of the preceding coordinates at the first step where its image in the simple quotient drops from full to trivial. This gives a surjection from a subgroup of the next coordinate group, forcing equality by order. The induced map from this subgroup is then an isomorphism. Conjugation and trivial center force the original simple quotient map on the entire loop group to equal that coordinate up to automorphism, contrary to removing its class.

Thus if some nonidentity element and all its images under these particular automorphisms fix one common real line, there is an accidental equality.

## 5. A genuine failure of the transport construction at arbitrarily large girth

We can force exactly the simple-factor danger just described. This part uses the standard simplicity of $`H=\mathrm{Co}_1`$. It shows why a large girth by itself cannot settle the finite problem.

Start with two family vertices $`v,w`$ joined through a single meeting of coordinate color $`F`$. Add many internally disjoint long paths between $`v`$ and $`w`$, one for each Golay sextet. A sextet partitions the 24 coordinates into six tetrads. Along its path alternate **two different noncoordinate frame colors**, both with every axis supported inside one of its six tetrads.

Here is why the colors exist and never repeat between different sextets. The signed sextet change gives one such frame, with four axes on each block, all four entries of equal absolute value. Changing one sign of such a vector adds the coordinate class modulo twice the lattice. On each block the other sign parity gives four orthogonal lines in this second frame. Indeed two sign changes differ by twice a lattice vector of two-coordinate type, and the single-coordinate difference from changing one sign represents the coordinate class. The supports recover the sextet. See [the frame change calculation](HairGluing.md). Thus the paths fit at both ends without repeating any incident color.

Every possible transport along the path for a given sextet preserves **each** of its six coordinate subspaces, because diagonal signs in either path frame do so. The intersection of these block-preserving groups over the sextets preserves every coordinate line. Indeed every tetrad belongs to a sextet, and the coordinate line is the intersection of the tetrad subspaces containing it. These statements make sense modulo the central sign.

In one selected assignment put the identity on all long paths. Give the short path a nonidentity coordinate sign $`g`$. For any other assignment inducing the same kernel on based loops, all long paths must have **equal transport** from $`v`$ to $`w`$. This follows by comparing any two of them as a loop. Their common transport must therefore preserve every coordinate line. So must the short transport. Hence the based loop going out on the short path and returning on one long path has image $`g`$ in the selected assignment and preserves every coordinate line in all assignments with its kernel.

We can ensure the selected assignment is onto. The union of the Golay sign groups in all frames generates $`H`$, being nontrivial and conjugacy invariant. Attach a finite branching tree through a spare color at $`v`$, with one leaf per desired generator and a long polygon of meetings attached at each leaf. Choose consecutive colors different, reserve the generator's frame on one polygon step, and avoid the incoming tree color on the two steps incident to the leaf. There are ample colors for these choices. Use identity transports on the tree and all polygon steps except the designated one, where we use the chosen sign. Each prescribed step transport is implemented by labeling one of its two incidence edges. Give every partial meeting a fresh third family if needed. All cycles so far can be made as long as desired.

For clarity, any such finite partial colored graph can be completed without shortening the girth below a prescribed bound $`L`$ in family steps. Take copies indexed by the elements of a finite group with a separate order-three generator for each missing family-color incidence in the partial graph, and no reduced relation through length $`L`$, as in [the controls](HairGluingControl.md). For each missing incidence join copies of that family in triples according to right multiplication by its generator, using the missing color. In a short simple cycle record only the new meeting steps. Two consecutive recorded letters cannot belong to the same factor. That would require returning to the very same missing incidence inside one copy, either revisiting a vertex or immediately reusing the meeting. Thus a cycle using new meetings would give a forbidden short relation. Keep the connected component containing the original partial graph and extend the selected assignment by identities.

Now apply the independent-factor argument at $`v`$. The joint loop image contains an element equal to the short-return loop on its entire surjective kernel class and identity elsewhere. It is nonidentity, but all its coordinate matrices preserve each of the 24 coordinate lines. Distinct lifts of $`v`$ therefore coincide there. These are distinct chart images. Equality as sets would force equality at every original line by the trivial assignment, and then trivial projective action in every coordinate. Nor can an entire chart agree with one above a different base vertex, by the odd-incidence test on an ordinary line. Thus the intended three carriers at each such point acquire extra carriers in the map. If desired the radius can be chosen greater than two, so that a successful faithful construction would also differ from the actual short-cycle geometry.

This rules out automatic faithfulness of the finite transport method, even with arbitrarily large prescribed Euclidean neighborhoods. It does not rule out a different choice of base graph, assignment system or representation. No arbitrary finite Euclidean uniqueness claim follows.
