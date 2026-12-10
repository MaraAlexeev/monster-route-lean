# One-sided reconstruction at Moonshine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** The strengthening works. The only orthogonal group needed is on weight two. There is no cutoff on intermediate weights. Indeed no open trivalent diagram calculation is needed here.

**Claim.** Let $`M=V^\natural`$. If $`W`$ is any complex self-dual VOA of CFT type with the same formal partition functions as $`M`$ in [Carpi–Codogni, Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17), then $`W\simeq M`$ as a VOA. It suffices that the graded dimensions match and that for each $`g\ge1`$ the one coefficient of $`q_1^2\cdots q_g^2`$ matches as a function of all insertion variables.

In particular, combined with [their Corollary 9.3](https://arxiv.org/pdf/2605.26972v1#page=49), their weak slope Conjecture 9.2 would imply full holomorphic Moonshine uniqueness with their definition of holomorphic. No unitarity hypothesis on the competitor would remain. This does not establish that slope bound or derive the partition equalities directly from $`W_1=0`$.

## Inputs and degree check

Use Moonshine's compact real form, vanishing weight one, generation by weight two and finite automorphism group. See [Frenkel–Lepowsky–Meurman, Chapter 12](https://shop.elsevier.com/books/vertex-operator-algebras-and-the-monster/frenkel/978-0-12-267065-7), in particular Theorem 12.3.1(g) for generation as identified by [Höhn, p. 2](https://www.math.ksu.edu/~gerald/papers/shortout-revision2.pdf#page=2), [Miyamoto, Theorem 9.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v159-n2-p02.pdf), and [Carpi–Codogni, §14](https://arxiv.org/pdf/2605.26972v1#page=84) for the unitary references. Finiteness alone suffices.

Write $`B`$ for each normalized invariant symmetric bilinear form, nondegenerate on every degree, with $`B(\mathbf{1},\mathbf{1})=1`$. Use modes $`x_{(n)}`$ of power $`z^{-n-1}`$. The genus-one equality gives equal graded dimensions by the triangular change of parameter in Remark 3.3. Here is also a purely formal check.

Set $`D=L_{-1}`$ and $`F=L_1`$. Then $`D`$ and $`F`$ are transposes, so $`F W_1=0`$ by $`D\mathbf{1}=0`$. In either VOA put $`Q_a=\ker F`$ in degree $`a`$. Every positive degree $`h`$ is the orthogonal direct sum of the nondegenerate spaces $`D^{h-a}Q_a`$ for $`1\le a\le h`$. Induct on $`h`$. The old towers shifted up by $`D`$ stay mutually orthogonal and nondegenerate since


```math
F D^r x=r(2a+r-1)D^{r-1}x\qquad(x\in Q_a,\ r>0).
```


Their orthogonal complement is $`Q_h`$ by transposition. Hence in a complex bilinear orthonormal basis the full bilocal and quasi-primary bilocal satisfy


```math
\gamma_h=\sum_{a=1}^h\frac{(\partial_w\partial_z)^{h-a}\gamma_a^{\rm qp}}{(h-a)!(2a)_{h-a}},
```


with rising factorial. This inverts on genus-one vacuum series. The left $`(2a-1)`$-mode and right $`(-1)`$-mode coefficient in the quasi-primary vacuum series equals $`(-1)^a\dim Q_a`$ by invariant adjunction. This recovers graded dimensions without positivity or convergence.

Thus $`W_1=M_1=0`$. In particular every weight-two vector is quasi-primary, with transpose


```math
x_{(n)}^t=x_{(2-n)}.
```


Identify both weight-two spaces by bilinear isometries with one complex orthogonal space $`E`$, using a real orthonormal basis of the PCT-fixed form for $`M`$. All Moonshine mode tensors below are real in these coordinates. There is no real-form requirement on $`W`$.

## 1. Extract invariants on a single space

For all finite integer strings $`\mathbf n`$ record the multilinear vacuum tensors on $`E`$


```math
T_{\mathbf n}(x_1,\ldots,x_r)=
 B(\mathbf{1},x_{1\,(n_1)}\cdots x_{r\,(n_r)}\mathbf{1}).
```


Only words with $`\sum_j(1-n_j)=0`$ can contribute. Importantly **every such operator word sends the vacuum to a scalar vacuum**. Thus the product of any number of these tensors is exactly the vacuum coefficient of their concatenation, before any indices are paired. A word of nonzero total degree gives the zero tensor and can be discarded. This step handles contractions from one tensor to another without a multi-sphere sewing assumption.

A complete pairing on $`2g`$ slots of this concatenation is obtained by summing a basis label independently on each pair. In the order putting partners together, every mode coefficient comes from the indicated $`q_1^2\cdots q_g^2`$ term of Definition 3.2. To obtain the other orders, attach independent variables to the labelled slots. The same scalar vacuum product with its indices summed is independent of order after multiplication by


```math
R=\prod_{i<j}(z_i-z_j)^4,
```


as a coefficient array. This holds by locality since two weight-two states have zero $`n`$-th product for $`n\ge4`$. Hence equality in the adjacent order implies equality after clearing in every order. For each chosen order, both uncleared scalar products belong to the same iterated Laurent field, by lower truncation from the right. Cancel the nonzero $`R`$ there. This avoids cancellation on arbitrary formal distributions.

Consequently **all** complete contractions of the vacuum tensors agree. For every finite sublist their full polynomial invariants for $`G=O(E,\mathbb C)`$ agree by polarization and the [orthogonal first fundamental theorem](https://arxiv.org/abs/1207.5889). The disconnected group is intentional.

## 2. What simultaneous alignment would give

Suppose an isometry of $`E`$ identifies all the tensors. Consider arbitrary states given by words of weight-two modes on vacuum, allowing nonzero total degree. Their bilinear Gram matrices match after applying the isometry to their letters. Indeed move one word to the other side in reverse order with $`n\mapsto2-n`$. This gives exactly a vacuum tensor.

In degree $`h`$ choose $`d_h=\dim M_h`$ Moonshine words forming a basis. Generation suffices, since ordinary Borcherds iteration on a state rewrites a mode of a product as a finite sum of successive modes. The Gram matrix of this basis is nonsingular. The corresponding $`W`$ words have the same matrix and $`\dim W_h=d_h`$, so they form a basis there. Every further word has the same coordinates, determined by pairing with the chosen basis. In particular no assumption that $`W_2`$ generates or that its word span was nondegenerate has slipped in.

The resulting graded bilinear isometry $`\Phi`$ fixes vacuum and intertwines every mode of every weight-two letter by prefixing words. It intertwines all fields by generation. Explicitly, the set of states whose modes it intertwines contains vacuum and the letters and is closed under $`u_{(m)}v`$ by the iterate identity on each test state. It preserves the conformal vector too. Both the transported and original conformal vectors have first mode equal to the grading, so their difference $`\delta`$ has $`\delta_{(1)}=0`$. Skew symmetry gives


```math
0=\delta_{(1)}\omega=2\delta-DL_1\delta+\tfrac12D^2L_2\delta=2\delta
```


since $`W_1=0`$ and $`L_2\delta`$ is scalar vacuum. This proves the extension claim, including when both copies are $`M`$.

## 3. A finite list with finite stabilizer

Apply step 2 to two copies of $`M`$. Each orthogonal stabilizer element of the full family extends to a VOA automorphism, uniquely by generation. The simultaneous stabilizer is finite. Since $`G`$ is a finite-dimensional affine algebraic group, Noetherianity gives a **finite sublist** $`A`$ with exactly this stabilizer. Equivalently take polynomial generators of the ideal of constraints, each involving only finitely many of the original equations.

There is also an explicit choice. The single tensor $`T_{(3,1,-1)}(x,y,z)=B(x,y_{(1)}z)`$ records the Griess product, so its orthogonal stabilizer is finite by classical Griess algebra finiteness, discussed in [Tits, Le Monstre](https://www.numdam.org/item/SB_1983-1984__26__105_0.pdf). If one uses the traceless presentation, every automorphism of the unital algebra fixes its identity and every orthogonal one preserves the perpendicular complement and its projected multiplication. The Noetherian version avoids any convention issue concerning the two presentations or the field of a chosen finiteness reference.

## 4. Why the real orbit cannot be a proper boundary

For any finite list containing $`A`$, let $`p`$ be the real Moonshine tuple and $`q`$ the complex competitor tuple in the same finite direct sum of tensor representations. The finite stabilizer gives $`\dim Gp=\dim G`$. The real tuple has Zariski closed complex orbit by the minimal-vector criterion. Here are details avoiding that citation.

Give the tensor space its coordinate Hermitian norm. Write $`g=k\exp(iX)`$ by polar decomposition with $`k\in O(E_{\mathbb R})`$ and $`X`$ real skew-symmetric. Indeed $`g^*g`$ is positive Hermitian and orthogonal, so its logarithm is Hermitian and skew-transpose. For a unit $`X`$, put $`f_X(t)=\|\exp(itX)p\|^2`$, with the group acting in the given representation. The infinitesimal action of $`iX`$ is Hermitian, so this is a sum of positive multiples of real exponentials on the eigenspaces with nonzero components. Its derivative vanishes at zero because $`p`$ is real and the infinitesimal $`X`$ is real skew. Its second derivative is positive since the Lie stabilizer is zero. Thus $`f_X(1)-f_X(0)`$ has a strictly positive minimum on the unit sphere. By convexity $`f_X(t)`$ tends uniformly to infinity as $`t\to+\infty`$. Any convergent orbit sequence therefore has bounded polar parameters, giving an orbit limit by compactness. The dimension-zero group case is immediate. The orbit is Euclidean closed, hence Zariski closed since complex algebraic orbits are constructible and the Euclidean and Zariski closures of a complex constructible set agree.

Equality of polynomial invariants forces $`Gp\subseteq\overline{Gq}`$. Otherwise these two closed invariant sets are disjoint. The Nullstellensatz gives a polynomial taking zero and one respectively on them. Average over the compact real orthogonal group to make it invariant while preserving those values. The average is a complex polynomial, invariant also under $`G`$ by analytic continuation along $`\exp(tX)`$ and polar decomposition. This contradicts step 1. Finally a proper boundary orbit has strictly smaller dimension than the orbit whose closure contains it. This holds also for disconnected $`G`$ by considering the finitely many identity-component orbits of equal dimension. No orbit can have dimension larger than $`\dim Gp=\dim G`$. Hence $`q\in Gp`$.

For the list $`A`$ there are only finitely many aligning isometries. Each additional finite set of word constraints can be met by one of them by the previous paragraph. The finite intersection property on this **finite set** gives one isometry working for every tensor. Step 2 now proves the claim.

## Boundaries of the result

Generation by weight two alone would not justify that every all-grades truncation has finite stabilizer. It allows intermediate weights to exceed the truncation. The single-space proof never takes that step. The genus of each contracted concatenation is half its total number of slots. No bound on these lengths, or effective threshold of genera, follows from choosing the finite stabilizer list.

This argument also works for a unitary reference with zero weight one, generation by weight two and finite automorphism group. It makes no general claim for two arbitrary complex orbit tuples or a reference with positive-dimensional stabilizer. It is a private mathematical review without a formal verification or a priority claim.
