# How much room is there for an exchange?

[Overview](../WhatCommutingReveals.md) · [The rank comparison](InversionSigns.md) · [Arithmetic](rank_checks.py)

**Classical counting argument for human review · 12 December 2026.** This question came from an independent reader given no project notes. Suppose a sign distinguishes the part of an algebra we constructed first from the part we added. Could a change of coordinates turn that sign into an operation of the group already acting inside the first construction?

We state a finite-dimensional model. The size of the added space is left free. An exchange of the specified kind would force its dimension to be **98,304**.

## Inputs

Let $L$ be rootless, positive definite, even and unimodular of rank $n\ge24$. Write $Q$ for an extraspecial 2-group with central involution $z$, quotient $L/2L$, commutator given by the pairing modulo two and square given by half the squared length modulo two. Thus $|Q|=2^{1+n}$. Let $Q$ act by automorphisms of a finite-dimensional complex commutative algebra $B$. Decompose it under $z$ as $B_+\oplus B_-$. Assume

* $B_+$ consists of the symmetric matrices on the complexified coordinate space, fixed pointwise by $Q$, and one line for each antipodal pair of norm-four lattice vectors $\pm x$. On this line the class of $v$ acts by $(-1)^{(v,x)}$. Here norm means squared length.
* Products of members of $B_-$ span $B_+$.

Suppose an automorphism of $B$ conjugates $z$ to an element of $Q$ different from $z$. We will deduce the rank, the two dimensions and the length class. The assumption specifies the destination of the conjugation. An automorphism moving $z$ outside $Q$ need not satisfy it.

## Two counts

Write $B_-$ as $m$ copies of the unique complex irreducible representation of $Q$ with $z$ negative. Its degree is $2^{n/2}$. Indeed the noncentral conjugacy classes are the pairs $\{g,zg\}$ by the nondegenerate pairing. Besides the $2^n$ linear characters there is just one irreducible, whose degree follows by summing squares. Its character vanishes off the center.

By Schur's lemma the space of invariant bilinear forms on one copy has dimension one, with either symmetric or alternating symmetry. On $m$ copies the number of independent invariant symmetric forms is therefore at most $m(m+1)/2$. The multiplication map surjects onto a space containing the fixed matrices, giving

$$
\frac{n(n+1)}2\le\frac{m(m+1)}2 .
$$

In particular $m\ge n$. Now a noncentral involution lifting $v$ is negative on exactly half of $B_-$. If conjugate to $z$, its total negative dimension must equal $\dim B_-$. Hence

$$
n2^{n/2-1}\le m2^{n/2-1}
 =\#\{\{\pm x\}:(x,x)=4,\ (v,x)\text{ odd}\}
 \le\binom{n+4}{5}.
$$

For the last bound choose one sign on each shortest line. Distinct lines have inner products in $\{0,\pm1,\pm2\}$ by the minimum norm. The polynomials $t(t^2-1)(t^2-4)$ with $t=(x,u)$ separate the lines by evaluating at their representatives. On this sphere they can all be homogenized to degree five using $(u,u)/4=1$. They are independent, giving the bound.

At 32 the two ends are 1,048,576 and 376,992, in the wrong order. The ratio of the lower to the upper bound increases thereafter since its successive ratio is $\sqrt2(n+1)^2/(n(n+5))>1$. Even unimodular rank is divisible by eight, so $n=24$. By [Conway's characterization](https://doi.org/10.1007/BF01389796) the lattice is Leech.

## Which involution?

The nonzero singular classes have representatives of norm four or eight by the [shell count](InversionSigns.md#checks-and-controls). The norm-six classes lift to elements of order four. On the 98,280 shortest lines we can count odd pairings with $v$ by moments. Use the [Leech spherical 11-design](https://arxiv.org/pdf/math/0403263#page=3). The possible squared inner products are $0,1,4,9,16$, using the minimum norm again. On them interpolate the indicator of $1,9$ by a quartic. For $s=(v,v)$ the successive spherical moments of $(v,x)^2$ through the fourth are

$$
M_0=1,\qquad M_{j+1}=M_j\frac{4s(2j+1)}{24+2j}.
$$

The [exact calculation](rank_checks.py) gives 47,104 odd lines for norm four and 49,152 for norm eight. Dividing by $2^{11}$ gives respectively $m=23$ and $m=24$. The symmetric matrices required $m\ge24$. Thus the second choice is forced. The class has a frame, and the dimensions are

$$
300+98,280+24\cdot4096=196,884.
$$

The smaller option fails by **one copy** of the nonlinear representation.

## Why the product hypothesis matters

In the standard Leech orbifold the added weight-two states consist of one half oscillator in any of the 24 directions on a 4,096-dimensional twisted ground space. The action of the retained weight two on this space is faithful. A symmetric matrix $A$ acts as $\operatorname{tr}(A)I/16+A/2$ on the directions, by the [oscillator formula](InversionSigns.md#the-ingredients). This is injective. On each even shortest momentum line the action is nonzero by the [two Ising energies](ThreePieces.md#a-short-calculation-before-constructing-the-rotation). These actions have distinct nontrivial $Q$-characters under conjugation, since the shortest lines are distinct modulo twice the lattice. The invariant form now gives the product hypothesis by duality. Compare [Seysen, §§6–10](https://arxiv.org/pdf/2002.10921#page=14).

This explains a numerical restriction on a possible exchange. The existence of an exchange requires a construction such as [triality](ThreePieces.md). At rank 32 the twisted ground space already occurs at weight two, without a half oscillator. The symmetric matrices of trace zero act there by zero. The product hypothesis fails, exactly where this dimension argument would otherwise exclude the example.

[Licenses and reuse](../../LICENSING.md)
