# Recovering a unitary VOA and its automorphism invariants

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private independent argument. The numbering refers to [Carpi and Codogni, arXiv:2605.26972v1](https://arxiv.org/pdf/2605.26972v1), especially Definitions 3.1, 3.2 and 12.4, Remark 12.3 and Conjecture 14.4.

## Conclusions

For every simple unitary VOA in the paper's conventions,

```math
P V=V^{\operatorname{Aut}(V)}
    =V^{\operatorname{Aut}_{\rm unitary}(V)}.
```

In particular, the usual unitary Moonshine VOA with full automorphism group the Monster satisfies **Conjecture 14.4**. The two classical facts used for this application are recalled on p. 84 of the paper.

For any two simple unitary VOAs, equality of the formal sequence $`Z_{V,g}`$ of Definition 3.2 in all genera is equivalent to **unitary VOA isomorphism**. The ordinary sequence alone suffices. Neither statement requires rationality, strong locality, holomorphicity or a separate equality of central charges.

The key point is that each vacuum coefficient of total weight shift zero acts on the vacuum line as a scalar. Concatenating such words therefore realizes a product of tensors inside one vacuum expectation. Locality gives access to arbitrary pairings of their slots. A single unpaired slot gives an actual state by inserting its partner as a creation mode at the far left.

## 1. Real tensors and the conformal vector

Use $`Y(a,z)=\sum_m a_{(m)}z^{-m-1}`$ throughout. Write $`\mathbf1`$ for the vacuum, $`D=L_{-1}`$, $`\theta`$ for PCT, and $`B`$ for the normalized invariant bilinear form. The real spaces $`E_n=(V_n)^\theta`$ are Euclidean for $`B`$ and complexify to $`V_n`$. All modes preserve the real form in real inputs. Simplicity and unitarity imply CFT type, in particular $`V_0=\mathbb C\mathbf1`$. These conventions and facts are in §§2 and 12.1–12.2.

Consider the collection $`t`$ of real multilinear tensors

```math
t_{\mathbf d,\mathbf m}(a_1,\ldots,a_s)
=B(\mathbf1,a_{1,(m_1)}\cdots a_{s,(m_s)}\mathbf1),
\qquad a_i\in E_{d_i},\qquad
\sum_i(d_i-m_i-1)=0 .
```

Lengths $`1,2,3`$ already suffice. We use the Euclidean metrics to identify slots and dual slots. The length-one tensor of weight zero with mode $`-1`$ specifies the unit vector $`\mathbf1`$.

One length-two tensor on $`E_n`$ is

```math
Q_n(a,b)=B(\mathbf1,a_{(2n-1)}b)
=(-1)^n B\left(\sum_{j\ge0}\frac{D^j L_1^j}{(j!)^2}a,b\right).
```

Here the last mode of the word is $`b_{(-1)}`$. For the formula, apply invariance to move $`Y(a,z)`$ to the vacuum and use creation. In
$`e^{z^{-1}D}e^{zL_1}(-z^{-2})^{L_0}a`$ only terms with equally many $`D`$ and $`L_1`$ contribute against $`b`$. The sum is finite. Since $`D^*=L_1`$, the operator after removal of the common sign has quadratic form $`\sum_j\|L_1^ja\|^2/(j!)^2`$, which includes $`\|a\|^2`$. Thus $`Q_n`$ is nondegenerate even on descendants.

If $`a_{(m)}b`$ has predicted weight $`n\ge0`$, the tensor

```math
(c,a,b)\longmapsto B(\mathbf1,c_{(2n-1)}a_{(m)}b_{(-1)}\mathbf1)
=Q_n(c,a_{(m)}b)
```

recovers this product uniquely. Negative predicted weights give zero. A graded real isometry identifying these tensors therefore complexifies to a unitary vertex algebra isomorphism. It intertwines $`D`$ by creation and consequently $`L_1=D^*`$.

It also preserves the conformal vector. In the target let $`d`$ be the difference of the transported conformal vector and the target one $`\omega`$. Then $`d`$ has weight two, $`L_1d=0`$ and $`d_{(1)}=0`$ because both grading operators agree. Skew symmetry gives

```math
0=d_{(1)}\omega
=L_0 d-DL_1d+\tfrac12D^2L_2d=2d .
```

The last derivative kills a vacuum multiple and higher terms vanish by weight. In particular, for $`K=\prod_{n\ge0} O(E_n)`$ the stabilizer $`H=K_t`$ consists exactly of the unitary VOA automorphisms. The reverse inclusion uses uniqueness of $`B`$, which together with unitarity forces commutation with $`\theta`$.

## 2. Which contractions the formal series supply

A complete contraction of copies of the tensors in $`t`$ means any pairing of all their slots, matching equal weights and summing an orthonormal basis independently on each pair. Pairs within a tensor and repeated equal weights are allowed.

**Formal reordering.** Assign a distinct variable to every occurrence of a slot. Fix a pairing with $`g`$ pairs and sum the paired basis assignments in an ordered product of all $`2g`$ fields applied to $`\mathbf1`$. Denote this vector series by $`F_\sigma`$ for order $`\sigma`$. When the pairs are adjacent in the prescribed order, the vacuum projection is the corresponding coefficient in the $`q_i`$ of $`Z_{V,g}`$. Variables keep their labels as fields move. Pairs of weight zero may simply be deleted, since their fields are identities and only their $`-1`$ modes contribute.

Locality implies that for some nonzero
$`P=\prod_{i<j}(x_i-x_j)^N`$, the coefficient arrays $`P F_\sigma`$ agree for all orders. One may take $`N`$ uniform because there are finitely many assignments and pairs. Each adjacent swap gives the same cleared array because $`P`$ contains the relevant locality factor. For comparison of two VOAs one may take a common larger $`N`$ even before the dimensions are identified.

Thus equality of the vacuum projections in paired order implies equality in every order. Indeed after clearing factors they agree, and in the **desired** order each vacuum projection belongs by truncation to the iterated Laurent series field
$`\mathbb C((x_{\sigma(1)}))\cdots((x_{\sigma(2g)}))`$, where $`P`$ cancels. Likewise, if all vector coefficients belong to a subspace $`A`$ in paired order, they do so in every order. Apply any linear functional annihilating $`A`$ and cancel in the desired order. This argument never equates individual coefficients of two different expansions.

**Complete contractions.** Choose the desired order to be the concatenation of the tensor words. For each fixed assignment of basis elements, every word $`W`$ has weight shift zero. Hence $`W\mathbf1=B(\mathbf1,W\mathbf1)\mathbf1`$. Taking the modes in the concatenation and projecting to the vacuum gives precisely the product of the requested tensor entries. Summing gives the contraction. Consequently equal formal partition functions give identical complete contractions.

**One free slot.** Pair all but one slot of weight $`n`$. Interpret the result as a vector of $`E_n`$ by the metric. Add one extra occurrence paired to that slot, place it to the left of the concatenation, and take mode $`-1`$ there. The same calculation, now keeping the output, gives exactly the desired vector, since $`e_{(-1)}\mathbf1=e`$. This is a coefficient of a fully paired vector series in the chosen order.

All coefficients of every paired-order vector series belong to $`P V`$ by Proposition 12.6 of the paper. Consequently formal reordering puts **every contraction with one free slot in $`P V`$**. Here is a direct verification of the only inclusion needed from that proposition.

Fix an orthonormal basis $`e`$ of a grade, with the summation sign below ranging over it. Write $`C_s=\sum_e e_{(s)}e`$, the generators of Definition 12.4 after shifting the mode index. For $`v\in P V`$ put $`A_{m,r}=\sum_e e_{(m)}e_{(r)}v`$. Take an integer $`p\ge0`$ so large that $`e_{(p+j)}v=0`$ for every $`e`$ and $`j\ge0`$. Borcherds' identity, equation (8) with parameters $`(p,m-p,r)`$, gives

```math
\sum_{j\ge0}\binom pj(C_{m-p+j})_{(p+r-j)}v
=\sum_{j\ge0}(-1)^j\binom{m-p}{j} A_{m-j,r+j}.
```

The reversed terms vanish by choice of $`p`$. The left side belongs to $`P V`$. Descending induction on $`r`$, simultaneously for all $`m`$, gives $`A_{m,r}\in P V`$ since $`A_{m,r}=0`$ for $`r\ge p`$. Iterate on the vacuum.

## 3. Compact orthogonal invariant theory

We spell out the infinite-family step. Let $`K=\prod_n O(E_n)`$ act on the product $`X`$ of the real tensor spaces carrying the data. Use the product topology. A polynomial here depends on finitely many tensor coordinates.

* Invariant polynomials are spanned by complete contractions and constants. Equivariant polynomials to $`E_n`$ are spanned by contractions with one free slot of weight $`n`$.
* Complete contractions separate $`K`$-orbits.
* At $`t\in X`$, the values of contractions with one free slot of weight $`n`$ span $`E_n^{K_t}`$.

For the first assertion polarize each multihomogeneous piece, identifying dual factors by the metrics. In the equivariant case pair the output with one additional test vector. The resulting invariant multilinear coefficient tensor is a linear combination of pairings by the orthogonal first fundamental theorem, separately at each weight. Only finitely many weights enter. In the equivariant case undoing the pairing with the test vector leaves one free slot.

For clarity, the needed orthogonal theorem also follows by averaging pure basis tensors over a Haar orthogonal matrix. Group equal basis labels, whose images are repeated copies of one random orthonormal column per label. Given the earlier columns, the last column is uniform on the unit sphere of their orthogonal complement. Its odd moments vanish. Each even moment is proportional to the sum over pairings of copies of the orthogonal projector onto that complement. Indeed the diagonal moment on a vector $`u`$ is proportional by rotation invariance to the corresponding power of the squared projected norm, and polarization suffices. Substitute the identity minus the earlier column projectors for this projector. Inducting down through the columns leaves only metric pairings. Haar averaging projects onto invariants, proving the assertion in every dimension in which slots occur.

For separation, on the compact union of two distinct orbits take the continuous function equal to zero on one and one on the other. Real coordinate polynomials separate points and contain constants, so Stone–Weierstrass gives a uniform approximation to error less than $`1/3`$. Haar averaging preserves that error and produces an invariant polynomial. Indeed the finitely many tensor spaces used are each $`K`$-stable and finite dimensional, so averaging only changes coefficients.

Finally, for $`v\in E_n^{K_t}`$ the map $`kt\mapsto kv`$ on the compact orbit is well defined and continuous by the quotient description. Approximate coordinatewise by a polynomial $`p`$ and average equivariantly,

```math
\bar p(x)=\int_K k^{-1}p(kx)\,dk .
```

This is an equivariant polynomial with the same uniform error bound in Euclidean norm. Therefore $`v`$ lies in the closure of the span of the stated contraction values. That span is closed since $`E_n`$ is finite dimensional. The reverse inclusion follows from equivariance. In particular the conclusion uses an algebraic span in each grade, with no completion of the VOA.

## 4. Applications

**Conjecture 14.4.** By §3, all real vectors of $`E_n`$ fixed by $`H`$ are spanned by the one-free-slot values. By §2 these lie in $`P V`$. Complexifying grade by grade gives $`V^H\subset P V`$. Every complex VOA automorphism preserves the normalized invariant form and each grade, hence fixes all Casimir generators. Thus

```math
V^H\subset P V\subset V^{\operatorname{Aut}(V)}\subset V^H .
```

Apply this to $`V^\natural`$.

**Reconstruction.** First recover each dimension without assuming a common orthogonal group. Let $`T_n`$ be the real matrix of $`Q_n`$ in an orthonormal basis. For each $`r\ge1`$, $`\operatorname{tr}(T_n^r)`$ is a complete contraction by pairing the second slot of each copy to the first of the next, cyclically. Equality of the sequences gives equality of all these numbers. Hence it gives the same polynomial

```math
\det(I-uT_n)
=\exp\left(-\sum_{r\ge1}\operatorname{tr}(T_n^r)\frac{u^r}{r}\right)
```

as a formal series. Its degree is exactly $`\dim E_n`$ by nondegeneracy, including degree zero for a missing grade.

Choose graded real isometries to put the two tensor collections on common Euclidean spaces. Section 2 gives equality of all complete contractions. Section 3 places the collections on one $`K`$-orbit. Section 1 turns the resulting simultaneous isometry into a unitary VOA isomorphism. Conversely such an isomorphism carries each paired sum to the corresponding sum and hence preserves every formal partition function.

This argument uses equality of all the specified formal functions. It supplies neither a finite genus cutoff nor an independent reason that two given VOAs of the same central charge and graded dimension must have equal partition functions.
