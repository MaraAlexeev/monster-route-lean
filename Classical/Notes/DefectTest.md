# Three commuting symmetries of order three

[The question](../WhatForcesTheProducts.md) · [The prime calculation](Fifty-nine.md) · [The binary case](Three-involutions.md)

**Proposed classical recognition test, 11 December 2026.** Let $V$ be strongly rational, holomorphic and of CFT type over the complex numbers, with $c=24$ and $V_1=0$. Either of the following would suffice to identify $V$ with Moonshine.

* There is an anomaly-free symmetry of order four.
* There are three independent commuting symmetries of order three. This test allows anomalies.

The second test asks what happens when we change which sectors count as ordinary states. If two short states can be put into the same twist, their multiplicity violates a modular bound. Avoiding every such collision requires 13 perpendicular directions in a space of dimension six, or, in the anomalous case, 18 different labels in a group of size nine.

These arguments require actual automorphisms. They leave open why any such symmetries must exist. The second argument uses a reflection suggested by [Volpato’s parafermion construction](https://arxiv.org/pdf/2609.03043#page=17). We need only the symmetry of two charge spaces at a single energy. We do not assume a duality defect in $V$.

## The short test at four

For $g$ of order four, anomaly-free means that its twisted lowest weight belongs to $\frac14\mathbb Z$. In the [van Ekeren–Möller–Scheithauer (EMS) labeling, Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18), the weight residue is $ij/4$ and duality negates both labels. In the $g^2$ twist the half-weight states are divided between $(2,1)$ and $(2,3)$. These are dual, so their total dimension is even. The [involution calculation](Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state) leaves only the 24-current case. Orbifolding by $g^2$ gives Leech and reversing gives Moonshine.

This explains a limitation of the [free fermion picture of Lin and Shao](https://arxiv.org/abs/1911.00042). The lone fermion cannot occur in such a square. Dropping anomaly freedom breaks the proof. For type $4\{2\}$ the residue in row two is $j/2+1/2$ and the half-weight labels $(2,0),(2,2)$ are individually self-dual.

## The cyclic input at three

A *mark* will mean the label of a simple module having a state strictly between weights zero and one. We use the [torsion residue calculation, §§1–2](Fifty-nine.md#2-one-modular-residue) at $p=3$. Here are the details at the exceptional prime. The possibilities for the full twist of an element of order three are

| Cyclic type | States strictly below one | Currents in the cyclic orbifold |
|---|---|---|
| 0 | none | 24 |
| 0 | one at $2/3$ | 0 |
| 2 | one at $8/9$ | no type-zero orbifold |

For type zero the calculation there uses only primality, including the exclusion of weight zero. For nonzero type $t$ use its lifted square of side nine. The support condition is $j=ta\bmod 3$. For each unit $r$ the positive sum
$$
\sum_{a\ne0}\sum_{1\le d u_a\le9}d\,c(a,-rd;d u_a)=1,
\qquad u_a=[ra]_9
$$
uses least positive residues and multiplicities at weight $1-d u_a/9$. Rows divisible by three have only ordinary states and can contribute only through a vacuum with $3\mid d$, already too expensive. In a unit row $a$, take $r=a^{-1}$. Any pole of depth $k/9$ costs $k$ by the weight residue $aj/9$. Thus only $k=1$ survives. Every $r$ now requires that pole at $(a,-a^{-1})$ for $a=r^{-1}$, with multiplicity one. Support forces $t=2$. In a given unit row the three allowed columns label the three distinct cyclic constituents, so the lift has introduced no multiplicity in that row. These anomalous rows have no integral weights.

If the first case occurs, [Dong and Mason](https://arxiv.org/abs/math/0203005) identify the orbifold with Leech. Its reverse order-three symmetry fixes no current. The [odd prime Leech argument](../../PaperProof.md#5-prime-moves-out-of-leech) then identifies the starting theory with Moonshine. Suppose henceforth that every nonidentity element of $E=C_3^3$ falls in one of the last two cases.

## One mark per coset

Put $U=V^E$. Every twist has a one-dimensional ground space, including the untwisted vacuum. Its implementers of $E$ are unique up to scalars. Making each fix this line pointwise makes their products agree exactly. This deals directly with a possible projective stabilizer even when cyclic information alone would miss it.

By [fixed regularity](https://arxiv.org/pdf/1603.05645#page=34) and [Dong–Ren–Xu, Theorems 3.1–3.3, 4.4 and 5.3](https://arxiv.org/pdf/1507.03306#page=10), the 27 characters in each of the 27 twists give all the distinct simple $U$-modules. Each twist has quantum dimension one relative to $V$ by the cyclic calculation in the proof of Proposition 5.4 there. Its full stabilizer and ordinary one-dimensional characters therefore give dimension one for each $U$-constituent. All nonvacuum modules have positive bottom weight. Thus fusion gives a group $D$ of order $3^6$ with nondegenerate weight form $q$ modulo one and polar pairing $b$ by [EMS §3](https://arxiv.org/pdf/1507.08142#page=7). No constituent has a current.

The ordinary characters form an isotropic subgroup $H\cong C_3^3$, equal to $H^\perp$. Each twist occupies one coset of $H$. Indeed the twisted action of any ordinary character space carries each constituent into the corresponding translated character space, and is nonzero there by twisted associativity applied to an opposite pair with nonzero vacuum coefficient. These restricted fields are intertwining operators over $U$. Hence there is exactly one mark in each nonzero coset of $H$.

We have $3D\subset H$ by pairing with $H$. On the three-dimensional space $D/H$ define
$$
Q(\bar x)=9q(x)\bmod 3.
$$
This is well-defined since $q$ has denominator dividing nine and pairing with $H$ costs only thirds. Its only values are 0 and 2, from the two possible marks. Thus its rank is at most one. Two nonzero diagonal entries would both be 2 and their sum would represent 1. Every zero of $Q$ is therefore radical. Every label $x$ above such a zero satisfies $3x=0$, since $9b(x,y)=0\bmod3$ for all $y$. In particular every $2/3$ mark has order three.

## Why the two-thirds marks are orthogonal in pairs up to sign

For two such marks $x,y$ with $x\ne\pm y$, a nonzero $b(x,y)$ would make one of $x\pm y$ isotropic, since $q(x)+q(y)=1/3$ modulo one. Duality preserves marks. Change the sign of $y$ so $\delta=x-y$ is isotropic. Then $\delta\notin H$ by uniqueness in each coset. Set
$$
L=(H\cap\delta^\perp)+\langle\delta\rangle.
$$
It is isotropic of order 27 and exponent three. By [EMS Theorem 4.2 and the coset formula in its proof](https://arxiv.org/pdf/1507.08142#page=11), extending $U$ along $L$ gives a holomorphic theory $W$. It still has no currents.

Here is the key check on changing extensions. Take $K=L\cap x^\perp$ of index three in $L$, since $L=L^\perp$ and $q(x)\ne0$. The character of $L$ given by pairing with $x$ acts on $W$ with fixed algebra the extension by $K$. Its simple modules are the coset sums labeled by $K^\perp/K$. The single coset $x+K$ already contains **both** marks. Indeed

$$
b(x,\delta)=q(x)+q(\delta)-q(y)=0,
$$

so $\delta\in K$ and $y=x-\delta\in x+K$. By [EMS Theorem 5.2](https://arxiv.org/pdf/1507.08142#page=12), the corresponding simple module occurs in one twist of $W$. Its fractional weight excludes the ordinary sector. The two independent states of weight $2/3$ in this twist contradict the cyclic input. This proves the orthogonality.

If $Q=0$, the 26 marks give 13 opposite pairs. Representatives are mutually orthogonal with nonzero self-pairing $1/3$. They generate a group of size $3^{13}$ inside $D$, impossible.

## The anomalous case

If $Q$ has rank one, its zero plane gives eight $2/3$ marks. The four orthogonal representatives generate a subgroup $P$ of size $3^4$. There are 18 remaining marks $z$, all of order nine, with $q(z)=-1/9$ modulo one.

**Each such $z$ is perpendicular to $P$.** To see this, add the rank-one lattice of squared length 18. Its labels are charges modulo 18 with weight residue $m^2/36$. Extend the product with $U$ by the isotropic generator $(z,2)$. The two opposite marked states dressed with charges $\pm2$ become currents. They pair nontrivially by contragredience. The only charge-zero current is the lattice Cartan $J$, normalized to have eigenvalues $m$. Thus their bracket is a nonzero multiple of $J$ by invariance, giving an $\mathfrak{sl}_2$ triple after rescaling. We will use only that on each finite-dimensional grade of an extension module, the $\mathfrak{sl}_2$ weights occur in opposite pairs.

Suppose a $2/3$ mark $x$ has $b(x,z)\ne0$. Since $3x=0$, choose $m=3$ or $-3$ with $m\equiv-9b(x,z)\pmod 9$. Then $(x,m)$ is orthogonal to $(z,2)$ and defines an extension module by the EMS coset formula. It contains a state of charge $m$ and energy

$$
\frac23+\frac{m^2}{36}=\frac{11}{12}.
$$

There must be a state of charge $-m$ at this same energy. Its summand has label $x-mz$, since changing the charge from $m$ to $-m$ requires adding $-m$ copies of $(z,2)$ modulo the lattice. At energy below one there is no room for an oscillator. After subtracting the lattice energy $1/4$, the new label is another $2/3$ mark. Yet $mz$ is a nonzero element of $H$ since $z$ has order nine and $3D\subset H$. The two marks in $x+H$ contradict uniqueness.

All 18 remaining marks would therefore lie in $P^\perp$, of size only $3^6/3^4=9$. This contradiction finishes the proposed test.

## Trying to break the count

At rank two the orthogonality bound is sharp as a statement about labels. On $\mathbb F_3^4$ take $q(v)=-\sum v_i^2/3\bmod1$ and mark the eight signed coordinate vectors. The span of $(1,1,1,0)$ and $(1,-1,0,1)$ is maximal isotropic. No difference of distinct marks is isotropic, so the marks occupy the eight nonzero cosets of **every** maximal isotropic plane once each. The reflections in the marked directions also preserve this set. This is a countertest to a rank-two inference from these data alone. It makes no assertion about existence of a new VOA.

Run [check_defect.py](check_defect.py) with Python 3.8 or later and assertions enabled. It checks the fourfold duality labels, anomalous pole indices, charge congruences, all 729 ternary quadratic forms and the eight isotropic planes in the rank-two example.

*AI research argument for human review. The residue and odd prime Leech steps depend on the linked project arguments. No claim of priority or formal verification is made.*
