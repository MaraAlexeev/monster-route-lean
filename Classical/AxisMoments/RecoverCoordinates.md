# Can we hear the 24 positions from which operations commute?

[Overview](../WhatCommutingReveals.md) · [The sign group](FrameSpaces.md) · [Finite check](commuting_coordinates.py) · [A 32-position comparison](ThirtyTwoControl.md)

**Classical proof proposal for human review · 12 December 2026.** AI-generated. We study a specified subgroup, with the geometry and the names of all its elements erased. We give the precise structural inputs below.

Imagine a list of operations with a light beside each pair. The light goes on when changing the order changes the result. The display gives no products, no names of states, no coordinates and no multiplication of group elements. The same ordering is used on both axes of the display.

**What can one recover?** For the group below, the lights determine a set of 24 positions, the entire binary Golay code on them, three coordinate systems as abstract labels, and the three coordinate sign patterns of every operation, up to relabeling and the unavoidable complements.

The key numerical distinction is between **352 and 384**. It identifies which patterns of lights correspond to pairs of positions. One can then recover a position as all the pairs containing it.

The input is the whole yes-or-no commuting relation of the $2^{35}$-element group $G$ of [the frame calculation](FrameSpaces.md#5-why-the-exponents-are-2-11-and-22). The reader is given the subgroup as a set. Finding it inside the Monster is a different question. The output concerns the combinatorics of the coordinate systems. It gives no actual vectors in a VOA. Central multiples with identical rows cannot be distinguished.

## 1. Structural inputs, for the proof only

Write $C$ for the extended binary Golay code and $V=C/\langle\mathbf1\rangle$. Addition is symmetric difference. Define

$$
T(b,c,d)=|b\cap c\cap d|\pmod2 .
$$

Self-duality makes this independent of complements and alternating. We use the following group facts.

* There are normal subgroups $Z\subset K\subset G$, with $Z$ central of order four, $K$ elementary abelian of order $2^{13}$, and $K/Z=V^*$.
* Modulo $K$, the group is the triples $(x,y,x+y)$ with $x,y\in V$. Write $X_b,Y_b,Z_b$ for the three cosets with just one zero entry and the other two equal to $b\ne0$. The letter names the zero position. We call these three kinds of cosets pure. A mixed coset has all three entries nonzero.
* For $k\in K$ with functional $f$, the commutator of $k$ with a representative of $X_b$ is $z_X^{f(b)}$, and likewise for $Y,Z$. Here $z_X,z_Y,z_Z$ are the three nonidentity elements of $Z$.
* Within one kind of pure coset all commutators lie in the corresponding order-two subgroup, for example $\langle z_X\rangle$. Between two different kinds with labels $b,c$, the commutator modulo $Z$ is $T(b,c,-)$ in $V^*$. The commutator modulo $Z$ is bilinear since $[G,K]\subset Z$.

There are two routes to these inputs. The [preceding calculation](FrameSpaces.md#2-the-group-fixing-one-table-pointwise) derives them from the three coordinate systems and the Ising involutions. In particular the preimage of the first type together with $K$ lies in the group fixing the first table pointwise. Its commutators lie in $\langle z_X\rangle$. The other rules are in [§§4–5](FrameSpaces.md#4-a-three-way-intersection-measures-the-failure-to-commute).

One can also start directly from [Seysen's description of Conway's group, §§3 and 5, especially Theorem 5.1 and (5.3.1)](https://arxiv.org/pdf/2002.10921#page=12). Pass to the quotient by his $K_0$ and take the normal 2-group, omitting the permutation factors. The elements $x,y,z$ give our central four-group. The even cocode is the next layer and pairs with $C/\langle\mathbf1\rangle$. The three families $x_d,y_d,z_d$ give the three types above. The common cocode term of the mixed commutator is the intersection of the two codewords, evaluated by their triple-intersection form. The central correction in that commutator need not be known. Thus the graph question can be studied independently of the proposed VOA derivation. We make no claim of priority.

## 2. Which rows should we keep?

A nonzero member of $V$ has a representative of size 8 or 12, called an octad or a dodecad. A dodecad and its complement represent the same class. For such a representative $b$, the rank of the bilinear form $T(b,-,-)$ is

$$
\begin{cases}6& |b|=8,\\ 10& |b|=12.\end{cases}
$$

Indeed restrict $C$ to the positions of $b$. In the binary space on those positions the perpendicular of the restriction consists of exactly the codewords supported there, by self-duality. Only $0,b$ qualify. A proper nonzero subword would split $b$ into two nonzero words, each of size at least eight. The restriction is therefore the even-weight hyperplane, whose dot product has one-dimensional radical. Pulling back this dot product gives $T(b,-,-)$, with rank $|b|-2$. Passing to $V$ does not change the rank.

For each row $g$ let $p(g)$ be the fraction of all entries commuting with it, including itself. For an operation outside $K$, the map $h\mapsto[g,h]\bmod Z$ has rank $r\ge6$. Indeed restricting $h$ to one pure type gives contraction with the entry of $g$ in that position. For a pure $g$ of label $b$ the full rank is exactly the contraction rank of $b$. The kernel has fraction $2^{-r}$. On this kernel the remaining commutator is a homomorphism to the central group of order four. Therefore

$$
2^{-r-2}\le p(g)\le2^{-r}.
$$

We can now carry out the following selections using the display alone.

1. Select $K$ by $p(g)\ge1/4$. Every element of $K$ qualifies since its commutators are central. No other element qualifies.
2. Select the pure rows by requiring that they commute with exactly half of $K$. Rows in $K$ commute with all of it. A mixed row tests two independent bits of $f$, so commutes with a quarter.
3. Group the pure rows by their identical restrictions to $K$. This gives the 2,047 nonzero $b$ without giving us their names. Each group consists of three cosets, one of each type. The functionals separate the labels.
4. Among these groups keep the ones with $p(g)\ge1/256$. For octads this follows from the lower bound. For dodecads the upper bound is $1/1024$. Thus we obtain 759 groups.

The distinction between commuting exactly and commuting modulo the center costs a factor of at most four. The two contraction ranks give a factor of sixteen. This is why the procedure works without knowing which central corrections occurred.

## 3. From 759 unnamed labels to 24 positions

Use a one for failure to commute. For each $k\in K$, read one bit against each of the 759 groups just selected. All rows in a group give the same answer against $k$. Delete repeated signatures. What remains is precisely the evaluation of the 2,048 functionals in $V^*$ on the octads. The octads span $C$ by [the five-position argument](FrameSpaces.md#5-why-the-exponents-are-2-11-and-22).

To see the hidden meaning of the signatures, every functional is represented by an even set of positions modulo the code. There is the empty set, there are $\binom{24}2=276$ distinct pairs, and there are $\binom{24}4/6=1771$ classes of four-sets. Indeed a four-set belongs to five octads by the five-position design. Taking the other four positions of each of these octads gives its five other representatives. Distinct equivalent four-sets have to be disjoint by minimum distance eight. Pairs cannot be equivalent to four-sets or to other pairs. The count exhausts the dual.

The numbers of octads through one, two, three or four given positions are respectively $253,77,21,5$, by counting five-sets. A pair has an odd intersection with $2(253-77)=352$ octads. A four-set has an odd intersection with

$$
4\cdot253-2\binom42\cdot77+4\binom43\cdot21-8\cdot5=384
$$

octads, by expanding the indicator of odd parity. Thus we can select precisely the 276 pairs with no position labels at hand.

Two different pair signatures disagree in 352 places if they have a position in common, and in 384 otherwise. Join them in the first case. This gives the graph of pairs of a 24-set, joined if they intersect. Its cliques of size 23 are exactly the 24 stars, one per position. Indeed a pairwise intersecting family of pairs without a common point fits in a triangle.

Each star gives a position. For any one of the 759 groups the corresponding bit is one on 16 pairs in the star if that position is inside the octad and on eight pairs if outside. So the procedure recovers **all 759 octads as actual subsets of the reconstructed positions**. Their span recovers the code. Each other pure label is determined up to complement by its bits on the same pairs, since they say which positions lie on opposite sides.

## 4. Separating the three coordinate systems

The three cosets of a given label have so far been indistinguishable. Say two labels $b,c$ are incompatible if $T(b,c,-)\ne0$. This can now be evaluated from the recovered code. A pair of operations of incompatible labels can commute only if they have the same type.

For two pure operations in the **same** group of label $b$, apply this test. Is there a pure operation of some incompatible label $c$ that commutes with both? If so they have the same type. The converse also holds. Suppose $g'=gk$ with $k\in K$, and let $f$ be the functional of $k$. We can choose $c$ in $\ker f$ outside the radical of $T(b,-,-)$ because that radical has dimension at most five, while $\ker f$ has dimension at least ten. A lift of $c$ of the same type as $g$ has commutator with $g$ in the corresponding group of order two. Multiplying that lift by a suitable element of $K$ corrects this one bit. The new lift commutes with both $g$ and $g'$.

This separates the three types in each group. Across incompatible labels, the existence of a commuting pair matches the equal types by the same one-bit correction. The incompatibility graph is connected. Two radicals of dimension at most five cannot cover an 11-dimensional space. This recovers the three names consistently up to a single simultaneous permutation.

## 5. Reading the signs even on mixed rows

Let a mixed row $g$ have entry $a$ in the first position of its triple. There exists some commuting operation in $X_c$ precisely when $T(a,c,-)=0$. Necessity follows from the commutator modulo $Z$. Sufficiency uses $[g,K]=Z$, so both central bits can be corrected.

This determines $a$. For a dodecad the radical has just one nonzero label, the dodecad itself. For an octad it has that octad and the 30 octads disjoint from it. Indeed $T(a,c,-)=0$ means that the intersection lies in $C$. Inside an octad that means either zero or the whole octad, so we may choose the representative of $c$ disjoint from $a$. A dodecad disjoint from $a$ would give a word of weight 20, impossible. The dimension five gives the count. Inside this list, $a$ is the only octad disjoint from all the others. For any other listed octad there is room for only one more disjoint octad in the 16 positions outside $a$. The same procedure reads the second and third entries. The rows of $K$ have zero sign triple.

Thus an observer with no product table can locate the three coordinate systems and recover the coordinate signs of every operation up to the natural choices. This works because the three-way parity rule constrains *which pairs can possibly commute*, including how much freedom remains to correct a central sign.

## Test and limits

Run the [standard-library check](commuting_coordinates.py) from the repository root with

~~~sh
python3 -B Classical/AxisMoments/commuting_coordinates.py
~~~

It constructs a scrambled basis for the binary model, calculates ranks for all 2,048 classes, and passes only the shuffled distinct signatures to the position decoder. It compares all 24 returned membership profiles with the originals. This is an exact test of the compressed coordinate calculation in §3. The group-theoretic reductions in §§1–2 and §§4–5 are arguments on paper. No enormous commuting table is stored or simulated.

[Why the same shortcut fails at 32 positions](ThirtyTwoControl.md) · [Licenses and reuse](../../LICENSING.md)
