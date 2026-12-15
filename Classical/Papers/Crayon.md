# Three sign changes and the order of the Monster

*AI-generated exposition and computational proof proposal · 15 December 2026 · For independent review*

**How can one extra symmetry make such a large group simple?** Start with the symmetries preserving a particular sign change. Add an operation that cycles it with two others. Any normal subgroup must now obey the restrictions coming from all three at once.

![Three sign changes. Each reverses two of three equal spaces. Their product fixes every vector.](figures/triality.svg)

The diagram gives the part of the construction that is easy to draw. There is a second part. One must put actual operators on those spaces and prove they preserve the same multiplication. [Seysen's construction](https://arxiv.org/abs/2002.10921) supplies that part here. The dimensions and the signs alone would allow many groups.

The [companion construction](Flag.md) builds the two generators from the plane. Its ternary simplicity argument is under review. This article uses the established action and centralizer theorem.

## 1. The argument that fits on one page

Work in the rational Griess algebra. Take the group $G$ built from the Leech lattice, with its central sign change $z$. Adjoin triality $\tau$, an operation of order three. Put $M=\langle G,\tau\rangle$. Here are the structural facts the argument uses.

* The three sign changes $z,z^\tau,z^{\tau^2}$ commute and have product one. Each reverses 98,304 dimensions. Thus the three nontrivial simultaneous eigenspaces have the same dimension, half of 98,304. This gives the diagram.
* The full centralizer $C_M(z)$ is $G$. Every nontrivial normal subgroup of $G$ contains $z$. The conjugates of $z$ in $M$ generate $M$. We explain the last two facts below.
* The orbit of one distinguished vector, called an **axis**, spans the algebra. Each axis $v$ satisfies $v^2=16v$. Multiplication by $v$ has eigenvalues $16,0,4,1/2$.

**Finiteness.** All entries have denominators that are powers of two. Reduce the axes modulo 127. If distinct axes agree, write $w=v+127^e d$ with $e>0$ and $d$ nonzero modulo 127. Subtract their equations, divide and reduce. This gives $2vd=16d$. It would require eigenvalue 8, which is absent even modulo 127. Thus the axes inject into a finite set. They span, so their permutations determine the group elements.

**Simplicity.** Let $D$ be normal in $M$. If $D$ meets $G$ nontrivially, it contains $z$, hence all of $M$. Otherwise the only element of $D$ commuting with $z$ is the identity. Then $d\mapsto d^{-1}d^z$ on $D$ is injective and therefore surjective. Conjugation by $z$ inverts every value of this map, so it inverts every element of $D$. Its two conjugates do the same. **Two inversions cancel.** Their product is the third sign change, so inversion on $D$ is also the identity. Every element of $D$ commutes with $z$, forcing $D=1$.

**Order.** Mark an axis and then a particular orthogonal partner. Count the choices for the first, the compatible choices for the second and the symmetries fixing both. Multiply.

| Quantity | Count | Prime factors above 13 |
|---|---:|---|
| First axis | 97,239,461,142,009,186,000 | 29, 41, 59, 71 |
| Partner for a fixed first axis | 11,707,448,673,375 | 17, 19, 31, 47 |
| Ordered pair stabilizer | 709,767,191,322,427,392,000 | 23 |

The product is the Monster order. The table locates exactly where each large prime enters this counting argument. An [independent calculation from elliptic curves](TwoMoves.md) reaches the same integer. Explaining the agreement is open.

## 2. What has to be built

The argument follows [Höhn and Seysen, §§2–5](https://arxiv.org/pdf/2508.01037). The signs and the inversion argument are established mathematics. Our contribution here is a way to check the counts with short lists of group elements, including an alternative to the second transition matrix. We make no claim of priority.

The rational space has three summands

$$
 \operatorname{Sym}^2(\mathbb Q^{24})\ \oplus\
 \mathbb Q^{98280}\ \oplus\ (\mathbb Q^{4096}\otimes\mathbb Q^{24}).
$$

The second has one coordinate for each opposite pair of shortest Leech vectors. The last is the negative space of $z$. Splitting by **all three** signs gives the different decomposition shown above. A pair of short axes on a single Leech line has the same symmetric part and opposite second coordinates. Their sum gives a rank-one symmetric matrix and their difference gives a coordinate vector. Varying the line fills the first two summands. Triality moves these vectors into the third. This is the spanning argument in [Höhn–Seysen, Theorem 2.7](https://arxiv.org/pdf/2508.01037#page=9).

The difficulty is to realize such a triality consistently on all the coordinates. A permutation of three equal spaces does not automatically respect the products with the rest of the algebra. The [local matrix formulas](https://arxiv.org/pdf/2002.10921) and [centralizer theorem](https://arxiv.org/pdf/2508.01037#page=10) are substantial inputs.

## 3. Why the conjugates suffice

Inside $G$ there is an extraspecial 2-group $Q$ of order $2^{25}$ with center $\langle z\rangle$. Its quotient by the center is the binary Leech space. The quotient $G/Q$ acts faithfully there, so $C_G(Q)=\langle z\rangle$. If a normal subgroup of $G$ meets $Q$ trivially, it commutes with $Q$ and is trivial. If it meets $Q$ nontrivially, commutation inside $Q$ gives $z$ unless the intersection is central, when it already contains $z$.

Now let a normal subgroup of $M$ contain $z$. Triality sends $z$ to a member of $Q$ whose binary image is a coordinate frame. The orbit of this vector spans the entire binary space, so the subgroup contains $Q$. A member of $Q$ inverts triality, and hence killing $Q$ in the quotient also kills triality. The coordinate signs follow by conjugation. The [last two explicit word checks](../Calculations/Finite/Action.md) give the remaining generators using simplicity of the Mathieu group $M_{24}$. The same note states the local group facts needed for those checks.

## 4. Counting without listing all axes

The [first certificate](../Calculations/Finite/first.json) divides the axes into twelve orbits under $G$. Start with the 196,560 signed short axes. In each orbit count the transitions to other orbits by the two directions of triality together. Reversing each transition shows that the orbit sizes are in inverse proportion to the two transition counts. The graph is connected, so one known size determines the others. The essential coverage check is on 8,292,375 binary frame vectors per orbit. It reduces the group computations to 251 representatives and 502 words.

For the **second** count, take a representative in each orbit and ask which of the 196,560 short axes can serve as its first partner in the prescribed ordered pair. Zero inner product modulo 127 gives an upper bound. Explicit group elements in a [second certificate](../Calculations/Finite/transports.json) exhibit enough partners to attain that bound in every row. Counting the same pairs by the first coordinate gives the middle line of the table. Finally the pair determines $z$, so its stabilizer lies in $G$ and has index 196,560 there.

[Read the detailed calculation](../Calculations/Finite/Action.md) · [Run the checks](../Calculations/Finite/README.md)

The two data files total 54,431 bytes. The verifier uses the existing implementation of the generator actions. Independent computational checks included repeating the 502 triality endpoints modulo 31. These are classical calculations awaiting human review.

## 5. The remaining construction problem

Can one write down the common fixed space and the three equal spaces, prescribe the action between them using a short rule, and deduce the local group and centralizer from that rule? A useful test of any answer is whether it produces the two counts above without importing the Monster matrices. The [two-generator experiment](TwoMoves.md) gives a second test involving just thirteen points.
