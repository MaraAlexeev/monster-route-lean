# An elementary bound for a frame stabilizer

*AI-generated calculation, 15 December 2026. All spaces in the counting argument are binary.*

## Input and result

Let $C$ be a self-dual doubly even binary code on 24 coordinates with minimum distance eight and 759 words of weight eight. Call their supports octads. These hypotheses follow by counting the 4,096 sums of the twelve flag rows in [the construction](FromFlag.md). The all-ones word $\Omega$ belongs to $C$ by self-duality.

Write $[E]\,(d)=|E\cap d|\bmod 2$. Thus $C^*$ is the cocode $\mathbb F_2^{24}/C$. The parity of a functional $b$ is $b(\Omega)$, and $C^*_0$ denotes the even cocode. Put
$$
 V=C\oplus C^*,\qquad q(a,b)=b(a),\qquad w=(\Omega,0).
$$
The polar form is $\langle(a,b),(c,e)\rangle=b(c)+e(a)$. Use the function $\theta:C\to C^*$ of the construction. The required identities are $\theta(0)=0$, $\theta(d+\Omega)=\theta(d)$, $\theta(d)(\Omega)=0$ and $\theta(d)(d)=P(d)=|d|/4\bmod 2$. Indeed $\theta(d)$ is a sum of evaluations of four-element intersections, hence is even.

Use the following short labels $S$. Addition of coordinate sets denotes symmetric difference.

* For $i<j$ take $B_{ij}=(0,[\{i,j\}])$ and $C_{ij}=B_{ij}+w$.
* For an octad $d$ and an even subset $E\subseteq d$ modulo complement in $d$, take $(d+(|E|/2)\Omega,\theta(d)+[E])$.
* For $d$ modulo $\langle\Omega\rangle$ and any coordinate $i$, take $W_{d,i}=(d+(P(d)+d_i)\Omega,\theta(d)+[\{i\}])$.

The second row uses $[d]=0$. The third uses $P(d+\Omega)=P(d)$ and $(d+\Omega)_i=d_i+1$. All labels are singular by substitution and distinct by parity, first component modulo $\Omega$, and minimum distance eight. Indeed, within one octad two equal evaluations differ by the empty set or the full octad. The counts are $552+759\cdot64+2048\cdot24=98\,280$.

For **any** subgroup $J$ of the orthogonal group of $q$ preserving $S$,
$$
 |J_w|\le 2^{11}\cdot244\,823\,040,\qquad
 |J|\le8\,292\,375\cdot2^{11}\cdot244\,823\,040 .
$$
There are $2^{12}+(2^{12}-1)2^{11}$ singular vectors by counting $b$ with $b(a)=0$ separately at zero and nonzero $a$. Subtract zero and the short labels to get $8\,292\,375$, an upper bound for the orbit of $w$ since $w$ is singular and belongs to neither excluded set.

## Recovering coordinates

The labels $v\in S$ with $v+w\in S$ are exactly the 552 pair labels. For the other shapes the phase component, together with the first component modulo $\Omega$, fixes the entire label. Passing to $V/\langle w\rangle$ gives 276 distinct pair classes.

Two different classes sum to another such class precisely when their coordinate pairs intersect. A shared point cancels, whereas an equality for disjoint pairs would put a nonempty set of at most six elements in $C$. Thus the 276 classes determine the graph of intersecting pairs. Its 23-cliques are the 24 stars at individual coordinates. A family containing $ij,ik$ either has a common point or contains $jk$ and then has at most three members. Every pair is the intersection of two stars. Hence a frame fixer induces a coordinate permutation determining its action on all 276 classes.

Four disjoint pairs have class sum zero exactly when their union is an octad. Thus the induced permutation preserves the octads.

## The permutation bound

The octads form a Steiner system $S(5,8,24)$. No five-set belongs to two octads by minimum distance, and $759\binom85=\binom{24}5$. Two distinct octads intersect in $0,2$ or $4$ positions by orthogonality and distance.

Fix five ordered coordinates, their unique octad $O$, and a coordinate $v$ outside $O$. For each of the other 15 coordinates $y$ outside $O$, form the collection $\mathcal T_y$ of four-subsets $T\subseteq O$ for which $T\cup\{v,y\}$ lies in an octad. Each $T$ occurs in exactly three collections, because $T\cup\{v\}$ extends uniquely and that octad meets $O$ in exactly $T$. Within one collection different tetrads have at most two points in common, since their octads already share $v,y$. Consequently each collection has size at most $\binom83/4=14$. The average is $3\binom84/15=14$, so every collection covers each triple in $O$ exactly once.

Each collection is closed under complement in $O$, by adding the codeword $O$ to the witnessing octad. Thus two noncomplementary distinct tetrads in a collection meet in exactly two points. Intersection one would give intersection three with the complement, impossible. For $y\ne z$, distinct common tetrads in $\mathcal T_y\cap\mathcal T_z$ have witnessing octads sharing $v,y,z$ by uniqueness through $T\cup\{v\}$. Therefore they cannot meet in two further points and must be complementary. In particular two different collections share at most two tetrads.

The stabilizer of the ordered five and $v$ injects into the permutations of the three remaining members of $O$, because the 15 collections are distinct. No transposition on $O$ is possible. For any two given points, three tetrads in a collection contain both by the triple property, and three contain neither by complementation. A transposition would fix six tetrads, forcing the collection to map to itself by the intersection bound. It moves any other tetrad to a different one sharing three points, which is forbidden. The stabilizer has order at most three. Orbit-stabilizer gives
$$
 24\cdot23\cdot22\cdot21\cdot20\cdot16\cdot3=244\,823\,040
$$
as an upper bound for the permutation image.

## The kernel and the eleven binary choices

The pair labels span
$$
 L=\langle(\Omega,0)\rangle\oplus(0,C^*_0).
$$
Indeed the coordinate pairs span all even subsets before quotienting by the code. This space has dimension 12 and equals its own orthogonal complement for the polar form.

Let $g$ fix the frame and act trivially on its 24 coordinates. It fixes $w$, and on $L/\langle w\rangle$ it fixes every pair class. By linearity its action on $L$ is
$$
 (k\Omega,b)\longmapsto ((k+\lambda(b))\Omega,b),
 \qquad \lambda\in (C^*_0)^*\simeq C/\langle\Omega\rangle .
$$
In particular $\lambda([\{i,j\}])=d_i+d_j$ for a codeword $d$ determined modulo $\Omega$. This gives at most $2^{11}$ possibilities. It remains to rule out further freedom away from $L$.

Suppose $g$ fixes $L$ pointwise. For every $u\in V$, the difference $ug-u$ is orthogonal to $L$ and hence lies in $L$. This difference is constant on each coset of $L$, and depends linearly on the coset. The cosets are indexed by $(d\bmod\Omega,\epsilon)$ where $\epsilon=b(\Omega)$ is phase parity. In each coset with $\epsilon=1$, the short labels are exactly its 24 entries $W_{d,i}$. Their phase components are the 24 singleton evaluations translated by $\theta(d)$.

No nonzero translation preserves the set of singletons in the cocode. It would pair the 24 singletons into twelve pairs with the same sum, whereas all 276 pair sums are distinct. Thus the phase component of the displacement of this coset vanishes. Translation by $w$ also fails because the phase component singles out a unique short label in that coset. Every odd coset has zero displacement. The odd cosets span $V/L$, so $g=1$. This proves the kernel bound.

## What a lower certificate must show

For a concrete subgroup $J_0\le J$, equality follows from all three tests.

1. The $w$-orbit has size $8\,292\,375$.
2. Words fixing $w$ act on the recovered coordinates as a permutation group of order at least $244\,823\,040$.
3. Words fixing those coordinates realize eleven independent functionals on $C^*_0$. The sign changes $d_i+d_j$ for a basis modulo $\Omega$ suffice.

These tests imply $J_0=J$ by the upper bound. They also identify the full automorphism group of the octad design with the recovered coordinate image. This proof uses no classification or order formula for the Conway or Mathieu groups.

For the full ternary matrix group one must additionally contain the kernel on $Q/Z$ and justify its upper bound. Consider the group of coherent triples $(R,S_0,\phi)$ acting by the symmetric square of $R$, signed conjugation on the short representatives and $S_0\otimes R$. Assume $R$ is orthogonal on 24 variables, agrees on short lines with the binary action, and $S_0$ induces $\phi$ on the Pauli group by conjugation. Trivial binary action fixes all lines $u_i\pm u_j$ individually. Therefore $R$ fixes the coordinate plane spanned by the two lines of each pair, hence all coordinate axes, and the two-coordinate lines force $R=\pm I$. The automorphism $\phi$ is a central sign character of $Q/Z$, hence conjugation by a Pauli element $q_0$ by nondegeneracy of the commutator. The quotient of $S_0$ by that element commutes with every translation and phase, hence is scalar. Over $\mathbb F_3$ the scalar is $\pm1$, and the resulting tensor sign is itself in $Q$. The three blocks together therefore give an element of $Q$.

In the ternary model the short lines remain distinct. Their supports have sizes 2, 8 and 23 respectively. A singleton line loses the coordinate $i$ under reduction, and its other signs still determine $d$ modulo $\Omega$ by minimum distance eight. The other two shapes retain every sign up to a common reversal. Thus a signed coordinate permutation on the 24 variables fixes $w$ on binary labels, since it takes the two pair lines for $ij$ to the two for the permuted pair and their binary sum is $w$.

The projection of these matrices to binary transformations is well defined. Their signed middle block determines the permutation of all short labels, which span $V$ because they span $L$ and meet every odd coset. Thus a subgroup containing $Q$ and attaining the binary bound is the entire coherent group. This deduction requires checking coherence on the proposed local generators. Normalizing $Q$ alone would leave an uncontrolled centralizer.
