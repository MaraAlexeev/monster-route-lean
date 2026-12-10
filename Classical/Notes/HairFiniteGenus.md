# A finite genus test against Moonshine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

A later [polynomial argument](HairGenusAdvance.md) and its [independent check](HairGenusAdvanceCheck.md) substantially reduce the bound below. This note supplies the original channel comparison.

The [independent review](HairGenusBoundReview.md) caught a moment calculation, now corrected, and proposes a smaller bound. For the main conclusion one can go directly to the elementary fallback after the general separation argument.

**Claim for review.** Set $`n=196884`$, $`D=415`$, $`b=3D=1245`$. The following integer suffices.

```math
N=1+(b-2)b^n <10^{609393}.
```

Let $`W`$ be a complex self-dual VOA of CFT type and central charge $`24`$. If its ordinary formal partition functions agree with Moonshine through genus $`N`$, then $`W`$ is Moonshine. Even the following data suffice.

* The graded dimensions agree.
* For $`2\le g\le N`$ the coefficients of $`q_1^2\cdots q_g^2`$ agree as functions of all $`2g`$ marked positions.

The first condition follows from genus one by [Carpi–Codogni, Remark 3.3](https://arxiv.org/pdf/2605.26972v1#page=18) or the triangular recovery in [the word argument](HairComplexCheck.md). In fact **any one available full channel at the top genus alone** suffices, even for the self-dual class. Vacuum specialization gives smaller genera, and the bridge argument below handles arbitrary channels. For holomorphic competitors [Carpi–Codogni, Corollary 8.2](https://arxiv.org/pdf/2605.26972v1#page=47) already gives channel independence. This gives an effective bound for the specific holomorphic Moonshine comparison proposed immediately after [their Question 9.4](https://arxiv.org/pdf/2605.26972v1#page=49). For arbitrary self-dual pairs the [counterexample](HairNonunitary.md) rules out even reconstruction from all genera.

There is no claim of optimality, practical computation of the partition functions at this cutoff, or equality at these genera from the weight-one gap. The improvement over applying general invariant degree bounds comes from testing **one variable vector**, instead of eliminating a change of basis matrix. The potential point needing the closest review is the single-generator construction below. I give an independent, larger fallback at the end.

## Recovering the ordinary tests from a separating channel

Here we only use [Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17), adjunction and the three global conformal operators. In any full channel the constant term in a handle variable deletes that pair of insertions. In a separating channel the constant term of the bridge variable replaces both extra insertions by the vacuum. In particular a single full channel at genus $`N`$ supplies the ordinary genus-one series. Thus the dimensions agree and weight one vanishes. All weight-two letters are quasi-primary.

Fix any desired collection of retained handles in the separating channel and take their all-weight-two coefficient, leaving the bridge series intact. Write $`A`$ for the product of fields on the left and $`B'`$ for that on the right, suppressing the external pair sums. In bridge degree $`k`$ take the constant term in the left bridge position $`w`$ (creation on vacuum) and the coefficient of $`z^{-2k}`$ at the right bridge position $`z`$. Let $`D_-=L_{-1}`$ and $`F=L_1`$. For any degree-$`k`$ bridge vector $`v`$, adjunction gives on the right


```math
(\mathbf1,Y(v,z)B'\mathbf1)
  =(-1)^k z^{-2k}(e^{z^{-1}D_-} e^{zF}v,B'\mathbf1).
```


Thus the paired extraction, up to $`(-1)^k`$, gives


```math
(\mathbf1,A H_k\Pi_k B'\mathbf1),\qquad
  H_k=\sum_{r\ge0} D_-^r F^r/(r!)^2 ,
```


where $`\Pi_k`$ is the weight projector. We used that $`H_k`$ is self-transpose. All identities hold after the same paired sums.

On a tower $`D_-^{k-a}\ker(F|_{V_a})`$ of lowest weight $`a>0`$ the operator $`D_-F`$ is scalar $`(k-a)(k+a-1)`$, distinct for distinct $`1\le a\le k`$. The tower splitting needs no positivity, as detailed in [the word argument](HairComplexCheck.md). Each summand of $`H_k`$ has a nonnegative rational eigenvalue by repeated lowering, and the first is one. Hence there is a universal polynomial in $`D_-F`$ realizing $`H_k^{-1}`$ by interpolation. On vacuum use the identity.

Insert that polynomial immediately after $`A`$ by differential operators in its positions. Indeed


```math
(\mathbf1,A L_j T)=-(\mathbf1,[L_j,A]T)
 \qquad(j=-1,1)
```


for any remaining state $`T`$. The commutator acts by the sum over left positions $`x`$ of $`x^{j+1}\partial_x+2(j+1)x^j`$. Recurse with the shorter operator word inside this differential operator. This works on the summed series since the operators have no label dependence. We have recovered $`(\mathbf1,A\Pi_k B'\mathbf1)`$ for every $`k`$. Dropping the projectors gives the ordinary amplitude. On any specified mode tuple only the weight of $`B'\mathbf1`$ can occur, so there is no infinite summability issue. The argument extends channel choice for the tests used here without claiming full channel equivalence for arbitrary self-dual VOAs.

## From partitions to cubic graphs

Weight one vanishes. Equip weight two with its nondegenerate normalized invariant symmetric bilinear form $`B`$. The cubic


```math
C(a,b,c)=B(a_{(1)}b,c)
```


is symmetric by skew symmetry and adjunction. All weight-two letters are quasi-primary. Use the inverse of $`B`$ on each edge. A connected complete contraction on $`m>0`$ cubic vertices has $`3m/2`$ edges. Keep a spanning tree and cut the other $`g=1+m/2`$ edges. The resulting tree has $`2g`$ leaves paired by the cuts. This includes loops and parallel edges.

The paired sphere amplitude on these leaves is exactly the indicated coefficient in [Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17). Permute the leaves by rational locality, retaining the labels of all variables. Collapse any two sibling leaves by taking the coefficient of $`(z-w)^{-2}`$ with the parent at $`w`$. By ordinary VOA associativity this inserts $`a_{(1)}b`$, still of weight two. Make these Laurent extractions one after another, with the other points distinct at each step. Equivalently expand the rational sphere matrix coefficient in the corresponding iterated collision coordinates. At two remaining leaves the fourth-order pairing coefficient gives $`B`$. One can root at an internal edge or leave one chosen exterior leaf to the end. The result is precisely the tree evaluation summed over cut labels, including when two sibling leaves were paired. Thus contractions through $`2(N-1)`$ vertices agree. Evaluate disconnected diagrams component by component. This avoids assuming any nodal sewing theorem and improves the genus cost over concatenating cubic vacuum words.

Once the two metric algebras are isometric, [Dong–Griess–Lam, Theorem 2](https://arxiv.org/pdf/math/0506321#page=2) applies. It requires simplicity, charge 24, zero weight one, the Griess algebra under the first product and the upper bound by Moonshine dimensions in every weight at least three. Self-duality and CFT type imply simplicity. A proper ideal has zero vacuum projection, hence pairs to zero with the whole VOA by adjunction. No assumption of rationality, generation, or a compact form for $`W`$ is being introduced.

## Separation by one moving vector

Use the compact real form on Moonshine weight two (see the references in [the word argument](HairComplexCheck.md)) and complex bilinear orthonormal coordinates on both sides. Call the real reference cubic $`P`$ and the competing cubic $`Q`$. The complex orthogonal stabilizer of $`P`$ is finite by [Höhn–Seysen, Theorem 2.7](https://arxiv.org/pdf/2508.01037#page=9). Even real finiteness gives this dimension assertion since the Lie equations are real and complex algebraic groups in characteristic zero are smooth. Consequently if the orbit closure of $`Q`$ contains $`P`$, their orbits coincide. A proper boundary orbit would have smaller dimension, whereas the orbit of $`P`$ already has the full group dimension.

Suppose one real vector $`a`$ has $`n`$ fully bracketed words $`w_i(a)`$ of lengths at most $`D`$ forming a basis in the reference algebra. The proof below actually suffices over the complex numbers, since a nonzero word determinant stays nonzero somewhere on the real form. Use exactly these words in both algebras. Form the polynomial map $`F_C`$ in one variable vector $`x`$ recording all entries


```math
B(w_i(x),w_j(x)),\qquad C(w_i(x),w_j(x),w_k(x)).
```


Its coordinate degrees in $`x`$ are at most $`b=3D`$. Their degrees in $`C`$ are at most $`b-2`$.

If $`F_P(a)`$ is in the Zariski closure of the image of $`F_Q`$, take a complex sequence of image points tending to it. This is possible by constructibility. The limiting Gram matrix is nonsingular. Near it choose continuously a change of basis normalizing the Gram matrix to the identity, using a fixed initial normalization followed by the local matrix inverse square root. In these orthonormal frames the competing cubics converge to the reference cubic in an orthonormal frame. This gives orbit closure containment and hence equality.

Otherwise there is a complex polynomial $`R`$ of degree at most $`b^n`$ vanishing on the image of $`F_Q`$ but nonzero at $`F_P(a)`$. Here are the two elementary degree facts used in this assertion.

1. If the image closure has dimension $`r`$, its degree is at most $`b^r`$. Intersect it with $`r`$ general affine hyperplanes. The resulting distinct points are actual image points with fibers of dimension $`n-r`$, by genericity. Intersect the inverse images further with $`n-r`$ general affine hyperplanes of the domain. Each fiber supplies an isolated point, so ordinary affine Bézout gives the bound. For $`r=0`$ the degree is one.
2. Project the projective closure to a projective space of dimension $`r+1`$ with center disjoint from the join of the closure with the excluded point. Such a general center exists by dimension. The projection is finite on the closure, since a positive-dimensional projective fiber would meet the center. Its image is a hypersurface of degree at most the degree of the closure and misses the projected point. Pull back its equation and dehomogenize. In codimension one take the equation directly.

Let $`\bar R`$ mean conjugate **coefficients only**. For a standard real Gaussian vector $`X`$ compute the scalar polynomial


```math
I(C)=\mathbb E\,[R(F_C(X))\bar R(F_C(X))].
```


It vanishes for $`Q`$, including for a genuinely complex competitor. For $`P`$ this is an integral of an absolute square, positive by the value at $`a`$. Wick pairing expands $`I`$ entirely in complete metric contractions with at most $`2(b-2)b^n`$ cubic vertices. A bare metric circle just gives $`n`$. The partition data therefore preclude this case. This is where one-sided reality suffices. There is no inference that zero bilinear norm forces a competing polynomial to vanish.

## A short spanning list in one variable

Here are details of the reference computation. All coordinates and auxiliary limits may be complex. Word length counts occurrences of the one input vector. Linear combinations are free and multiplication adds costs. No unit is supplied as a second input.

### The weight-two model

Use [Frenkel–Lepowsky–Meurman, *Vertex Operator Algebras and the Monster*, especially Chapters 8–9 and 12](https://shop.elsevier.com/books/vertex-operator-algebras-and-the-monster/frenkel/978-0-12-267065-7). See also [Höhn–Seysen, §2](https://arxiv.org/pdf/2508.01037#page=5) for the three spaces, [Abe–Dong–Li, (4.7) and the following displayed exponential](https://arxiv.org/pdf/math/0310425#page=21) for the oscillator part, and [Nguyen, (5.6.2)](https://arxiv.org/pdf/1903.04665#page=14) for the group factor. Write $`H=\mathbb C\otimes\Lambda`$ for the Leech space. The three summands are

* the symmetric matrices $`J`$ on $`H`$,
* one line $`X_\alpha`$ for each antipodal pair of norm-four lattice vectors,
* $`H\otimes T`$ from one half-oscillator on the irreducible 4096-dimensional ground representation of the extraspecial group over $`\Lambda/2\Lambda`$.

Write $`L_A`$ for multiplication, locally in this calculation. Identify the rank-one coordinate projector $`E_i`$ in $`J`$ with **half** the rank-one Heisenberg conformal vector. Thus $`J`$ has product $`(AB+BA)/2`$ and $`I`$ is the algebra unit. On the lattice line $`L_A`$ acts by $`\alpha^t A\alpha/4`$. On $`H\otimes T`$ it acts on the first factor by


```math
(\operatorname{tr} A)I/32 + A/4.
```


Indeed the one-boson twisted ground weight is $`1/16`$ and the half oscillator adds $`1/2`$ on its own coordinate. Divide both by two. Polarization gives the formulas for arbitrary symmetric matrices.

Two further products will be used. Squaring a nonzero vector in $`X_\alpha`$ gives a nonzero multiple of $`\alpha\alpha^t`$ in $`J`$. This follows from the two opposite lattice exponentials at power $`z^{-2}`$, with the single derivative terms canceling. On $`H\otimes T`$ multiplication by that vector is proportional, by a **nonzero** scalar, to


```math
(I-2\alpha\alpha^t)\otimes e_\alpha.
```


To check the latter assertion take the $`z^{-2}`$ coefficient of the twisted exponential of norm four. After its nonzero scalar, $`z^{-2}`$ and the group operator, the relevant creation and annihilation terms are $`2\alpha(-1/2)z^{1/2}`$ and $`-2\alpha(1/2)z^{-1/2}`$. The commutator on $`h(-1/2)`$ is $`(\alpha,h)/2`$. This gives the stated matrix, invertible with exceptional eigenvalue $`-7`$. The inversion-fixed combination doubles this integral coefficient since twisting by inversion continues the field by one turn. Overall choices of signs of line vectors do not affect the calculation.

### Making a free mixture in a limit

Choose minimal vectors $`v,u`$ of norm four with inner product one. Such a pair occurs, for instance, between coordinate shapes $`(4,4,0^{22})/\sqrt8`$ and $`(-3,1^{23})/\sqrt8`$ with the $`-3`$ outside the two marked coordinates. Take the first orthonormal direction along $`2v+u`$, whose squared length is 24. Complete it generically. No minimum is parallel to that lattice direction, since the length ratio $`\sqrt6`$ is irrational. Arrange that every minimum has every one of its last 23 coordinates nonzero.

For diagonal $`A=\operatorname{diag}(a_i)`$ the other summands have simultaneous weights $`p`$, meaning that the eigenvalue is $`p\cdot a`$. These are probability vectors with entries $`\alpha_i^2/4`$ on lattice lines and $`1/32+\delta_{ij}/4`$ on the $`j`$th spin coordinate. Each has a component strictly between zero and one other than $`1/2`$.

Consider the degree-four word difference


```math
r(x)=(x^2)(x^2)-x(x(x^2)).
```


It vanishes on diagonal matrices. Differentiating at $`A`$ in any of those weight spaces gives the scalar


```math
3(p\cdot a)(p\cdot a^2)-(p\cdot a^3)-2(p\cdot a)^3,
```


where powers inside scalar products are componentwise. This polynomial is nonzero, as seen by taking the indicator of the component just described. Hence for generic $`A`$ all these scalars are simultaneously nonzero.

Prescribe a mixture $`Y`$ consisting of a nonzero vector in every lattice line, summed with $`h\otimes t`$ where $`h`$ has every coordinate nonzero and $`t\ne0`$. Choose $`Z_A`$ by dividing this mixture componentwise by the derivative scalars. For the **one** marker $`x=A+s Z_A`$, $`r(x)/s`$ tends to $`Y`$ as $`s\to0`$. Ordinary powers of $`x`$ tend to the corresponding diagonal powers of $`A`$.

Now take the second limit of generic $`A`$ tending to $`E_1`$. In this order of limits we have

* $`Y`$ at cost four,
* $`E_1`$ at cost one,
* all diagonal matrices as vectors at cost 24, interpolating in the first through 24th powers at the distinct nonzero diagonal entries **before** taking the second limit,
* the action of any diagonal matrix at additional cost 23, since a constant term now acts just by the identity operator.

The use of limits here is only a determinant argument. At each stage every desired vector is a limit of linear combinations of words at the indicated cost, with the same marker for all the combinations. Nested limits are taken successively for a finite list. Independence at the end implies independence for some actual choices in reverse order, even when interpolation coefficients or $`Z_A`$ diverge. In particular we have not adjoined an independent diagonal algebra to the marker.

### Separating all three summands

On $`Y`$, the eigenvalues of $`96L_{E_1}`$ on the lattice part are $`(\alpha,2v+u)^2`$. On $`X_v`$ this is $`81`$. All other values are among $`0,1,4,9,16,25,36`$, since distinct nonopposite minima have absolute inner product at most two, and $`u`$ itself gives six before squaring. The spin values are $`3,27`$. Thus degree-nine interpolation gives a nonzero vector of $`X_v`$ at cost 13. The polynomial killing the eight possible lattice values, of degree eight, gives $`h'\otimes t`$ at cost 12 with all coordinates of $`h'`$ nonzero. For the entire lattice mixture we can simply use


```math
(96L_{E_1}-3)(96L_{E_1}-27)Y
```


at cost **six**, retaining every lattice line with nonzero coefficient.

Square the $`X_v`$ vector to obtain $`vv^t`$ at cost 26. Two distinct diagonal coordinate projector actions isolate any chosen off-diagonal entry of this matrix together with its transpose. None vanish. Thus $`J`$ is available at cost $`26+2\cdot23=72`$. On the lattice mixture the action of $`\alpha\alpha^t`$ has possible eigenvalues $`0,1/4,1,4`$, with the last isolating exactly $`X_\alpha`$. Degree-three interpolation now gives **all** lattice lines at cost $`6+3\cdot72=222`$.

Diagonal actions on $`h'\otimes t`$ give $`H\otimes t`$ at cost $`12+23=35`$. For clarity the map from diagonal matrix entries to spin eigenvalues is invertible, being a nonzero multiple of the identity plus a positive multiple of the all-ones matrix. By the short-vector fact below, applying at most two lattice line actions then spans $`H\otimes T`$. The matrices on $`H`$ are invertible and the images of any nonzero $`t`$ under the group span its irreducible representation. The cost is $`35+2\cdot222=479`$.

Stopping here gives the simpler version of the theorem with $`D=479`$. This construction uses only the unmarked cubic after the word list is chosen.

### Saving word length by interpolating six coordinates at once

For the advertised $`415`$ it suffices to obtain each lattice line at cost $`190`$ in place of $`222`$. We already have $`H\otimes t`$ at cost 35. Any product of Jordan multiplication operators applied to $`Y`$ has its spin component in that space and we may subtract it. So we may work directly on the lattice components of $`Y`$, costing four. On these components the filter for a single line in the preceding argument is a polynomial in the line coordinates $`z_i`$ of even degrees through six. I claim every such polynomial multiplier can be implemented at additional cost at most $`186`$.

Choose the second limit more specifically with $`A=\operatorname{diag}(1,\epsilon c_2,\ldots,\epsilon c_{24})`$ for generic distinct $`c_i`$. This preserves the derivative condition off finitely many parameter values by homogeneity. At additional cost $`r`$, for $`1\le r\le23`$, we can apply any diagonal multiplier $`L_{\operatorname{diag}(d)}`$ with


```math
d_1\text{ arbitrary},\qquad d_i=f(c_i)\ (i>1),\quad \deg f<r.
```


Indeed use the identity action and $`A`$, and for $`1\le j<r`$ take the limit of $`(A^j-A^{j+1})/\epsilon^j`$.

For two such arrays $`d,e`$, apply their two Jordan multiplications to $`vv^t`$, obtained at cost 26. The $`ij`$ entry of the result is


```math
v_i v_j(d_i+d_j)(e_i+e_j)/4.
```


Subtract half the action of the diagonal with entries $`d_i e_i`$ on $`vv^t`$, costing $`26+23`$ at most. What remains has entries $`v_i v_j(d_i e_j+d_j e_i)/4`$. Consequently for $`r\ge12`$ a Jordan state costing $`26+2r`$ implements, up to nonzero scalar, multiplication on lattice components by


```math
\left(\sum_i v_i d_i z_i\right)
        \left(\sum_i v_i e_i z_i\right).
```

For $`k=2,4,6`$ take $`r=24-k`$. Products of $`k`$ linear forms, with the cost adjustment below at position one, span all squarefree degree-$`k`$ monomials **modulo monomials with a repeated variable**. To see this first omit position one. For a particular $`k`$-set $`S`$ of the other 23 positions, use the $`k`$th power of the linear form with $`d_1=0`$ and $`f(X)=\prod_{i>1,\ i\notin S}(X-c_i)`$. Its degree in $`X`$ is $`23-k<r`$, and the sole surviving squarefree coefficient is nonzero. For a set containing position one use one factor supported there and $`k-1`$ identical factors on the remaining positions. In this case the polynomial that kills the complement would have degree $`24-k`$, one too high. Instead charge **one** factor at cost one for position one and the other $`k-1`$ at $`r+1`$. The same two-action calculation has total cost at most


```math
26k/2+\max(23,1+r+1)+(k-2)(r+1).
```


For $`k=6`$ this gives $`78+23+76=177`$, within the budget. For $`k=4,2`$ it gives $`117`$ and $`50`$ respectively. Here $`r+1\le23`$.

Finally order the monomials by the number $`k`$ of indices of odd exponent. Factor out the even powers with diagonal actions, at cost at most $`23(6-k)/2`$. The remaining squarefree part is available by the calculation above modulo terms with strictly fewer odd indices, already available by induction. Without position one the total cost bound is


```math
23(6-k)/2+(k/2)(26+2(24-k)),
```


giving $`69,116,155,186`$ for $`k=0,2,4,6`$. The position-one costs also fit. This proves the claim by linear combination. The total cost is now $`35+2(4+186)=415`$.

### Why two lattice lines suffice

Every class of $`\Lambda/2\Lambda`$ has a representative which is a sum of at most two minima, allowing the empty sum. Here is a short moment proof. Use the standard spherical 11-design property of the minima, recalled in [Cohn–Kumar](https://annals.math.princeton.edu/wp-content/uploads/annals-v170-n3-p01-p.pdf). It also follows immediately by applying the harmonic theta series theorem in degrees $`2,4,6,8,10`$. Each weighted form starts in $`q^2`$ and has weight less than 24.

Take a shortest representative $`z`$ of squared length $`s`$. For a uniform minimum $`\alpha`$, $`t=(z,\alpha)`$ is integral with $`|t|\le4`$ by comparing $`z\pm2\alpha`$. Its even moments up to order ten equal


```math
(4s)^j(2j-1)!!/(24\cdot26\cdots(24+2j-2)).
```


The polynomial $`\prod_{i=0}^4(t^2-i^2)`$ vanishes identically on these values. Its average by this formula is $`s(s-4)(s-6)(s-8)(3s-26)/52`$. Integrality rules out $`26/3`$. If $`s=6`$ or $`8`$, also $`|t|\le s/2`$ by the lattice minimum applied to $`z\pm\alpha`$. For six the average of $`\prod_{i=0}^2(t^2-i^2)`$ is $`184/91`$, and for eight the average of $`\prod_{i=0}^3(t^2-i^2)`$ is $`368/39`$. Thus some $`t=s/2`$ occurs after a possible sign change, and $`z-\alpha`$ is another minimum.

## A fallback independent of the generator calculation

Even taking $`n`$ independent marker vectors and the individual letters as words proves an effective cutoff $`1+3^{n^2}`$. The same projection argument now uses $`n^2`$ affine variables and $`b=3`$. Integrate over independent real Gaussian vectors for the different letters. Thus the finite answer in this comparison does not hinge on any special product calculation or a general degree-bound citation.

## Next check

A concrete way to improve the bound is to exhibit a shorter spanning word list by modular arithmetic in an integral Griess model. A full-rank minor at one prime of good reduction certifies the characteristic-zero word determinant. The degree bound then changes immediately. The much larger obstacle is the exponential elimination step. The ideal of the **competing** Gram-and-cubic image may depend on the competitor. Finding low-degree equations only for Moonshine's image, or squaring their violations on a complex competitor, does not justify replacing that step. A short separating family with a proof excluding complex isotropic errors would be substantially stronger.

This is a private classical argument submitted for checking. No numerical search for a sharp genus, full literature priority check or formal verification is asserted.
