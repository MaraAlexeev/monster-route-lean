# An asymmetric table in all 196,883 dimensions

[Overview](../FiniteSymmetry.md) · [Trace equations](Local-algebra-next.md#the-equations-on-the-traceless-space) · [Graph checks](check_asymmetric19.py) · [Two-generator check](check_cyclic19.c)

**Computational counterexample for review · 13 December 2026.** Over the field with 19 elements there is a symmetric cubic with the standard nondegenerate metric and the first **three** prescribed mixed traces whose orthogonal stabilizer over the algebraic closure is trivial. Even the [two-vector spanning property](TwoVectors.md) holds over an extension. The fourth trace fails.

This is a counterexample to inferring symmetry from reduced data. It makes no claim about lifting this table to characteristic zero with the prescribed identities, or realizing it by a vertex operator algebra.

## The construction

Take a collection of 8,378 unordered triples on 4,189 vertices. Write $A$ for the adjacency matrix joining two distinct vertices if they occur together in a triple. Use the following properties, certified by the [Python script](check_asymmetric19.py).

1. Each vertex belongs to six triples. No pair repeats. The adjacency graph is connected. Two different vertices have at most one common neighbor.
2. The triple-by-vertex incidence matrix over $\mathbb F_2$ has column rank 4,189.
3. For $D=A^3-A$ the diagonal is 12. No off-diagonal entry is congruent to 12 modulo 19.
4. The graph has no nonidentity automorphism. For a certificate, initially color each vertex by the histogram of its row of $D$ over the **integers**, including zeros. This gives 2,788 colors. Refine once by attaching the multiset of colors of the neighbors. The 4,189 refined colors are all distinct. Both operations are invariant under graph automorphisms.

Use 47 copies since $47\cdot4189=196883$. In an orthonormal coordinate basis let $f_{ijk}$ equal $5$ or $-5$ on the six orderings of each triple, and zero elsewhere. A sign change at a vertex changes the sign of each incident triple. Choose 4,189 independent incidence rows. Keep those triples positive on every copy. Use all positive signs on the first copy. On each of the other 46 copies negate one different triple from the remaining rows.

## Which traces survive?

Write $F_i$ for the symmetric slice at coordinate $i$. It acts on six disjoint pairs by interchanging their coordinates with coefficient $\pm5$. It vanishes on the others. Each slice has trace zero. Distinct slices have disjoint matrix supports since a pair determines its third vertex. Thus

$$
\operatorname{tr}(F_iF_j)=12\cdot25\,\delta_{ij}
 =15\delta_{ij}=(13858/3)\delta_{ij}\quad\text{in }\mathbb F_{19}.
$$

A summand of $\operatorname{tr}(F_iF_jF_k)$ requires a triangle of internal indices. Every such triangle is a triple of the construction, since an adjacent pair already has its unique common neighbor on that triple. Its three opposite labels are necessarily distinct, and determine the internal indices uniquely in the specified order. The trace is therefore $25f_{ijk}=899f_{ijk}$ in this field.

At four identical inputs the required formula already fails. The square of a basis vector in the primary product is zero, so the prescribed value is $2050/9=4$ modulo 19. The actual trace is $12\cdot 5^4=14$. This is a local failure even within one connected component.

## Why there is no hidden change of basis

Asymmetry of a graph alone only excludes permutations. To rule out arbitrary orthogonal maps we recover the coordinate lines from the cubic and metric.

Define $K(X)=\sum_i F_i X F_i$. This operator commutes with conjugation by any orthogonal symmetry of the cubic. On diagonal matrices, identified with vectors, it acts by $6A$ on each copy since $25=6$ modulo 19.

On a matrix unit $E_{ij}$ with $i\ne j$, the sum has at most one nonzero term, from the unique possible common neighbor. If nonzero the result is $\pm6$ times another off-diagonal unit. Applying the same slice again reverses this transition with the same coefficient, and no other slice can contribute. Consequently

$$
K^3-36K
$$

annihilates the off-diagonal part and acts on the diagonal by $6^3D$ on each copy. Its image consists of diagonal matrices that collectively distinguish every pair of coordinates. Indeed the column indexed by a coordinate has its unique value $6^3\cdot12$ there, including when the other coordinate is in another copy.

The common eigenlines of this image are exactly the coordinate lines, even over the algebraic closure. Every symmetry permutes them, and orthogonality restricts the coefficients to $\pm1$. Connectivity and the color certificate leave just permutations of whole copies with identical vertex labels. Preservation of the positive independent triples forces all vertex sign changes to be trivial by full binary rank. The differing remaining signs then forbid any exchange of copies. This proves the claim.

## The same table passes the generation test

For each signed copy of size $n=4189$, the [optional C check](check_cyclic19.c) exhibits vectors $x,y$ such that $F_x$ is invertible and $y,F_x y,\ldots,F_x^{n-1}y$ span that copy. Here is how to verify the certificate without relying on the search algorithm.

Consider the scalar power series

$$
S(T)=e_0^T(I-TF_x)^{-1}y.
$$

The adjugate formula gives a numerator of degree at most $n-1$ and denominator of degree at most $n$, with denominator constant term one. From the first $2n$ coefficients the program proposes such a fraction by a linear recurrence. It checks agreement to order $2n$, denominator degree exactly $n$, and coprimality by the polynomial Euclidean algorithm. Cross multiplication proves equality since the difference numerator has degree below $2n$. Thus $\det(I-TF_x)$ has degree $n$, proving invertibility. A smaller cyclic span of $y$ would give a smaller denominator by restricting to that invariant span.

Over the algebraic closure, scale the 47 inputs $x$ independently to make the spectra on distinct copies disjoint. Only finitely many ratios must be avoided since none of the eigenvalues is zero. The 47 characteristic polynomials are then pairwise coprime. Polynomial interpolation modulo these polynomials separates the components, so the combined $y$ is cyclic by the Chinese remainder theorem. All choices lie in some finite extension. Products of the resulting spanning family span the entire space, since every coordinate occurs in a triple. Even the words $W_{0bc}$ in the [two-vector theorem](TwoVectors.md) suffice.

**Consequently a proof which uses the fourth identity only to obtain two generators, then uses the first three identities modulo 19, still lacks a step.** The fourth identity or other information must impose an additional restriction.

## Reproduce

From the repository root, with assertions enabled, the first command checks the whole counterexample except generation. The remaining commands include the cyclic certificates and require a C99 compiler.

~~~sh
cd Classical/Notes
python3 -B check_asymmetric19.py
work=$(mktemp -d)
cc -std=c99 -O3 -Wall -Wextra -pedantic check_cyclic19.c -o "$work/cyclic19"
python3 -B check_asymmetric19.py "$work/cyclic19"
~~~

The graph construction uses a fixed pseudorandom seed. All properties are checked from the completed edge list. On CPython 3.9.6, the SHA-256 of its printed list of triples was `b6599c94d55b20d5e45cb8df2fa58b1bc1d41126386e89aec0041f5fe1bca243`. The cyclic test verified 47 copies in 59 deterministic trials. The search order and timing have no role in the proof.
