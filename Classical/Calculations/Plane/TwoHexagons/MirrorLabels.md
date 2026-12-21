# Why the two drawings use the same vertex labels

[Two mirrors and a third-turn](TwoMirrors.md) · [The 24 vertices](SixthAxis.md#from-six-tetrahedra-to-24-vertices) · [Verification](two_mirrors.txt)

**Label lemma.** Take the even marks $M$, odd mirror $P$, second mirror $Q$ and turn $T=QP$ of [the overlap problem](TwoMirrors.md#the-rule-on-one-sheet). Assume $T^3=I$. On a spanning set of octads modulo complementation, assume only that $X_e$ permutes $QM$. Then $B_e=QX_eQ$ acts on the rays of $M$ by changing coordinate signs on a legal set. It cannot permute the 24 vertices. The order of the two marks over a ray is still free at this stage.

The issue is real. Each individual permutation of $M$ could include a change of vertex names. We eliminate these permutations by showing that each orbit on **pairs** of vertices must have square size. That is incompatible with any nontrivial relabeling here. We use no classification of code automorphisms.

## Recover the vertices

On two different rays the inner product between any choices of marks is the square of the cosine. The two marks above the same ray are perpendicular. Counting inner products $1/16$ therefore gives twice the number of rays at absolute cosine $1/4$.

The counts on even rays are

| Original ray | Pair neighbors | Octad neighbors | Total |
|---|---:|---:|---:|
| Pair | $0$ | $2(253-77)\cdot64$ | $22{,}528$ |
| Octad | $2\cdot8\cdot16$ | $(448+280)\cdot32$ | $23{,}552$ |

Here are the details. Every five vertices lie in one octad, so the numbers through one, two and four specified vertices are $253,77,5$ by counting completions. A given pair needs exactly one endpoint in the octad to get absolute cosine $1/4$. For a fixed octad $O$, another octad meets it in four vertices in $\binom84(5-1)=280$ cases, and in two vertices in $\binom82(77-1)-6\cdot280=448$ cases. Through a specified pair in $O$, exactly $77-1-\binom62(5-1)=16$ meet $O$ in just that pair.

For intersections of size two and four, half the sign assignments give absolute cosine $1/4$. The common signs must agree up to simultaneous reversal on two vertices, or disagree in an odd number of positions on four vertices. Supports equal to $O$ contribute zero because the number of differing signs is even.

Among pair marks, join two at inner product $1/4$, corresponding to absolute cosine $1/2$. Adjacency means exactly one common endpoint. Equal neighbor lists identify the four marks on each support $ij$. After identifying these quartets, the cliques of size 23 are the stars through single vertices. Indeed a family of pairwise intersecting edges with no common endpoint fits in a triangle. Thus we recover the 24 vertices up to permutation.

The quarter-angle pair neighbors of an octad mark record the cut between its eight vertices and the other sixteen. Hence the vertex permutation preserves octads, and therefore preserves the code. Undo this permutation for now.

Inside a quartet, any octad mark containing both endpoints distinguishes the two marks on one ray from the two on the other by inner products $1/4$ and $0$. Record a bit on $ij$ if the two rays are exchanged. On any triangle of vertices these bits add to zero. Indeed a single octad mark through the triangle reads the three relative signs of its coordinates, and its image reads the changed signs. Thus the bits are differences of vertex bits, as seen by fixing one vertex. The resulting sign word meets every octad evenly because both sign patterns on an octad must have even parity. Self-duality makes the word legal.

All relative signs on any octad are read in this way, so the image of every ray is determined. This proves that an arbitrary isometry permuting $M$ gives a signed coordinate permutation on rays, with possibly independent sheet exchanges.

## The same discrepancy both ways

Write $A_e=X_e$, $B_e=TA_eT^{-1}$ and $C_e=T^{-1}A_eT$. Since $P$ commutes with $A_e$ and $PTP=T^{-1}$, we have $B_e=QA_eQ$ and $C_e=P B_e P$. In particular $B_e$ and $C_e$ have the same permutation of rays. Define

$$
D_{ef}=[A_e,B_f]=A_eB_f A_eB_f.
$$

It is a pure sheet exchange since $B_f$ merely transports the pairs on which $A_e$ exchanges sheets. Thus $D_{ef}$ is an involution or the identity. It depends only on the underlying ray permutation of $B_f$. Conjugation by $T^2$ takes it to

$$
[C_e,A_f]=[A_f,B_e]=D_{fe}.
$$

Reversing the order of a commutator inverts it, which here makes no change. Conjugation by $T^2$ has order dividing three, so interchanging two objects forces equality. In particular $D_{ef}=D_{fe}$ and $T$ commutes with each $D_{ef}$.

These discrepancies commute with all $A_g$, being sheet exchanges, and hence also with all $B_g,C_g$ by conjugation. Moreover $D_{ee}=I$. Indeed $B_e C_e=B_e P B_e P$ is a pure sheet exchange, so $B_e,C_e$ commute. Conjugate back by $T$.

**A bookkeeping point.** Use 11 basis octads of the legal code modulo the all-ones word. For a general vector $f$ in this binary space $V$, let $A(f)$ be the product of the corresponding basis switches. Define $B(f)$ and $C(f)$ the same way. The discrepancies of these products are bilinear and alternating, since each individual discrepancy commutes with all factors and the diagonal discrepancies are trivial. We do not assume that multiplying row switches adds their binary subsets on every octad block. Only their actions on pair marks add this way.

## The square orbit argument

Write $\pi_f$ for the coordinate permutation of $B(f)$. The $\pi_f$ are commuting involutions, allowing the identity, and $\pi_{f+g}=\pi_f\pi_g$. Put $\delta_{ij}(e)=e_i+e_j$ in binary arithmetic. This is well-defined on $V$. Distinct unordered pairs give distinct functionals by self-duality and distance eight.

On the two difference directions at $ij$, the discrepancy of $A(e)$ and $B(f)$ has sign $(-1)^{H_{ij}(e,f)}$, with

$$
H_{ij}(e,f)=\delta_{ij}(e)+\delta_{\pi_f(i),\pi_f(j)}(e).
$$

This follows by reading the switch on a pair before and after the permutation. Both ray signs on this support give the same bit. By the preceding argument, $H_{ij}$ is an alternating bilinear form. As $f$ varies, the number of distinct functionals $H_{ij}(-,f)$ equals the size of the orbit of $ij$. But it also equals $2^{\operatorname{rank}H_{ij}}$. Alternating forms have even rank, since one can split off a nonsingular plane whenever the form is nonzero. **Every pair orbit has square size.**

### A vertex cannot have four or more images

Suppose $i$ has an orbit of size at least four. Take $f,g$ acting independently there, so $i,\pi_f i,\pi_g i,\pi_{f+g}i$ are distinct. For each vertex $j$ take the binary sum of four coordinate units

$$
w_j=u_j+u_{\pi_f j}+u_{\pi_g j}+u_{\pi_{f+g}j}.
$$

Here the $u_j$ are binary unit vectors. Bilinearity in the displayed formula for $H_{ij}$ says that $w_i+w_j$ is orthogonal to all legal words. Thus it is legal. The weight of $w_i$ is four, and each $w_j$ has weight zero or four since any repetition cancels in pairs. Weight zero is impossible by minimum distance eight. Thus every orbit has size at least four.

Now take any nonidentity permutation $\pi_f$, choose an $i$ it moves, and choose $g$ independently on this orbit. Repeating the argument gives weight four everywhere, so $\pi_f$ has no fixed vertices. The permutation group therefore acts freely. Its order $2^r$ divides 24, hence is 4 or 8, and there is more than one orbit.

A pair in one vertex orbit has orbit size $2^{r-1}$, since exactly one nonidentity element interchanges its endpoints. A pair crossing two orbits has orbit size $2^r$. These cannot both be squares.

### Even two images are impossible

All vertex orbits now have size at most two. On a two-element orbit $\{i,i'\}$ let $\ell_i(f)$ be the nonzero linear functional recording whether it flips. For a fixed vertex use zero. Since $H_{ij}(e,e)=0$, the value

$$
e_i+e_{\pi_e i}=\ell_i(e)(e_i+e_{i'})
$$

is independent of the vertex, using zero for fixed vertices. Suppose there is a two-element orbit. The two nonzero functionals $\ell_i$ and $\delta_{ii'}$ can both take value one, even if they coincide. This yields a nonempty affine set of codimension at most two. Throughout it the displayed value is one at every vertex.

There can be no fixed vertex. For all twelve two-element orbits the endpoint bits must differ on this whole affine set. Even three of these conditions are independent, since a sum of at most three disjoint pair indicators has weight at most six and cannot be a nonzero dual word. This contradicts codimension at most two.

Consequently all coordinate permutations are trivial. Any additional tested octad can be included in a basis, so the same conclusion holds for it too. This finishes the label lemma.

[Return to the disjoint-octad argument](TwoMirrors.md#why-a-switch-changes-its-own-eight-vertices)

*The alternating-form argument incorporates an independent AI-generated check by Surfer.*

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
