# Finite comparisons can miss every orthogonal symmetry

[Overview](../AllSizes.md) · [The sharp bound](SharpSign.md) · [One-ended diagrams](OneEnd.md)

**13 December 2026 · Proposed classical argument for human review**

The following two real symmetric cubics in dimension **196,883** have the same closed diagrams through **2,236** vertices. Both have a positive definite metric, zero trace and exactly the second mixed trace of the Moonshine primary cubic. In the reference all one-ended diagrams vanish. In the candidate they vanish through 2,236 vertices, but together they span the entire space.

This disproves extrapolation from these hypotheses alone. The reference in this example is auxiliary. It is **not** Moonshine. Neither example has the fourth mixed trace or a claimed VOA realization. The comparison with Moonshine and the extra identities are substantive restrictions on the original problem.

## Four cyclic blocks

Use the usual orthonormal coordinates on each cyclic block $\mathbb Z/n$. A block with parameters $(k,a)$ has two families of triples, with $i$ arbitrary,

$$
R_i=\{i,i+1,i+k\},\qquad B_i=\{i,i+a,i+ak\}.
$$

The cubic is $+1$ on all orderings of all triples except $B_0$, where it is $-1$. All other entries vanish. Both examples are orthogonal direct sums of four blocks. Multiply every entry by the common scalar $\sqrt{13858/36}$.

| $k$ | $a$ | period $p$ | Reference block lengths | Candidate block lengths |
|---|---|---|---|---|
| 3 | 4 | 7 | 26,873 and 26,880 | 26,874 and 26,879 |
| 4 | 8 | 15 | 71,565 and 71,565 | 71,566 and 71,564 |

Until restoring the common scalar, write $F_i$ for the slice at basis vector $i$. The six positive differences
$D=\{1,k-1,k,a,a(k-1),ak\}$ are distinct. Each neighboring pair occurs in just one triple. Each coordinate occurs in six triples, so $F_i$ is a signed swap on six disjoint pairs and zero elsewhere. Distinct slices have disjoint supports. Thus the traces are zero and $\operatorname{tr}(F_i F_j)=12\delta_{ij}$, giving the required second trace after scaling. Already $\operatorname{tr}(F_i^4)$ after scaling equals $12(13858/36)^2$, whereas the required trace is $2050/9$ because $e_i*e_i=0$.

## Diagonal signs

Over $\mathbb F_2$ a diagonal sign pattern $(-1)^{s_i}$ respects the first family exactly when

$$
s_i+s_{i+1}+s_{i+k}=0.
$$

With $T$ the shift, the second family imposes $(1+T+T^k)^a s=0$, automatic since $a$ is a power of two. For $k=3,4$, multiplication by $t$ modulo $1+t+t^k$ cycles through all $2^k-1$ nonzero residues. This is a direct check of at most 15 steps. Equivalently the recurrence on $k$ consecutive bits, which is the dual of this multiplication, has every nonzero state of period $p=2^k-1$. Indeed $T^p=I$ and $T^j-I$ is invertible for $0<j<p$.

Every reference length is a multiple of its period. A nonzero solution and its translates can negate any particular coordinate. Thus no nonzero vector is fixed by every sign symmetry. All one-ended outputs vanish in the reference. None of the candidate lengths is divisible by its period. There is no nontrivial diagonal sign on a candidate block.

## Local agreement

Fix a connected diagram with $v\ge1$ cubic vertices. A nonzero summand lies in one block. Specify at each vertex the family of its triple and the bijection between its three slots and the offsets $0,b,kb$ for $b=1$ or $a$. An internal edge identifies its two labels. This prescribes an integer difference of the two starting positions $i$ with magnitude at most $ak$.

For a spanning tree these differences determine all positions up to one translation. Every other edge checks an integer sum around a cycle with at most $v$ edges. When $v ak<n$ this sum vanishes modulo $n$ exactly when it vanishes over the integers. This includes loops and parallel edges. Thus feasibility depends only on the local choices and $k,a$. Likewise, any two offsets of starting positions differ by at most $(v-1)ak$, so equality modulo $n$ means integer equality.

For a feasible choice in a closed diagram sum over translations. Among the starting positions of the $B$ vertices, let $h$ count the distinct positions occurring an odd number of times. Exactly $h$ translations give a negative product of signs, as those positions can land at the single negative marker. The value summed over translations is therefore $n-2h$. Summing over choices gives an affine function of $n$ for each block type. The two examples have the same number and total length of blocks of each type. Products handle disconnected diagrams, and a bare closed wire has value 196,883 in both.

For a one-ended diagram the same feasibility check suffices. In fact no feasible choice exists in this range. Otherwise it also works on the integer line. Multiply the sign constraints of a period-$p$ solution over the vertices. Internal signs cancel in pairs, forcing the sign at the external label to be positive for every translate of this solution, a contradiction. Thus vanishing extends all the way to the local threshold without doubling the cost.

For both block types $v ak<n$ holds throughout $v\le2236$.

## Why every candidate symmetry is monomial

Continue in the unscaled normalization. In an orthonormal basis define the self-adjoint operator $K(X)=\sum_i F_i X F_i$. Every orthogonal symmetry commutes with $K$ under conjugation. On diagonal matrices $K$ is the adjacency operator of the union of the cyclic graphs with differences $\pm D$. On off-diagonal matrix units its columns have absolute sum at most 11. Indeed each common neighbor contributes a signed off-diagonal unit, and distinct vertices cannot have the same 12 neighbors. Within a block this last claim follows because a nonzero period of the neighbor set would generate a subgroup of size at most 12, but the whole set lies in an interval of length 64, too short to contain a nontrivial coset for these lengths. Between blocks there are no common neighbors. Consequently every eigenspace of $K$ with eigenvalue greater than 11 is diagonal.

For a single block the adjacency eigenvalues are

$$
\lambda_m=2\sum_{d\in D}\cos(2\pi md/n).
$$

The constant and first harmonic eigenspaces satisfy $\lambda_0=12$ and $\lambda_1>11$. Indeed $\sum_{d\in D}d^2\le1690$ and

$$
\sum_{d\in D}(1-\cos(2\pi d/n))\le 20\cdot1690/n^2 <8/64^2 .
$$

Constants on individual blocks and the cosine and sine of the first harmonic on each block distinguish every coordinate. Hence the common eigenlines of the matrices in the $>11$ spectral space of $K$ are exactly the coordinate lines. Every orthogonal symmetry must permute those lines.

Such a signed permutation preserves the support and hence the adjacency graphs, whose connected components are the blocks. The candidate lengths are distinct. Within a block the largest nonconstant adjacency eigenvalue occurs only at $m=\pm1$. To see this, take $2\le m\le n/2$. For $m\le n/64$ every cosine weakly decreases from its value at $m=1$ and the term for $d=1$ strictly decreases. For $m\ge n/64$ the $d=1$ deficiency alone is at least $8m^2/n^2\ge8/64^2$ by the elementary sine bound. The permutation must preserve the first harmonic plane. Its projector entries are $(2/n)\cos(2\pi(i-j)/n)$, so the permutation preserves cyclic nearest neighbors. It is a rotation or a reflection.

A reflection sends $R_i$ to a translate of $\{0,k-1,k\}$, absent from the support. A rotation preserves the two families separately. Since the first family has all positive coefficients, the signs of the signed permutation solve the recurrence above. Only the trivial choice exists on a candidate block. The unique negative marker $B_0$ now forces rotation by zero. This proves that the candidate orthogonal stabilizer is trivial.

By the same real fragment theorem used in [OneEnd](OneEnd.md), its one-ended outputs span the whole space. The local vanishing and the symmetry computation are independent of that theorem.

## Scope and checks

The two lengths per type may grow indefinitely, always keeping the reference lengths divisible by $p$ and the candidate lengths obtained by adding one and subtracting one. Choose distinct candidate lengths. This gives arbitrary agreement thresholds as dimension grows. It makes no claim against a finite bound depending on dimension. The construction also does not address arbitrary diagram size at a fixed assembly width.

Run `python3 -B check_cyclic_pair.py` in this directory to check the integer bounds, periods and local incidence calculations.
