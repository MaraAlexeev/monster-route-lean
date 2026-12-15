# One pair of positions forces all 81

*AI-generated classical proof proposal for review · 15 December 2026 · [Illustration](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-pair) · [Verification](point_lines.py)*

**Question.** In the [five-switch proposal](../../../docs/five-switches.pdf) we asked to detect every moved position by a product of order three. Can an incidence condition on a single pair of positions do the job?

Here we use six-point lines. The [alternative proof](CloseTriples.md) uses a different geometry in which a line has three switches. Each criterion is local. See [From the triangle to the plane](AcrossTriangles.md) for what is required to recover the global relation.

Take three noncollinear points and their three joining lines, with switches $a,b,c,d,e,x$ in cyclic order. Let $z$ touch only $x$. The dual choice interchanges points and lines. All seven are involutions. Touching pairs braid (their product has order three), and the others commute. Write $H$ for the triangle group and $z^h=h^{-1}zh$.

* **Points** are the positions $z^h$ for $h\in H$.
* **One line** is the orbit of $z$ under the path obtained by omitting $a$. Take all its images under $H$ as lines.
* Two distinct points **see** each other if they share a line.

**One-pair test.** Are there two distinct points $P,Q$ that do not see each other, yet $Q$ sees a point on every line through $P$?

This is equivalent to **five-switch detection** for this triangle and this $z$. Every position other than $z$ must braid with at least one of $a,b,c,d,e$. Even five of the six lines in the test suffice. Four do not.

## The six lines

Use the [triangle calculation](TriangleDimension.md). The first five switches act as adjacent swaps generating $S_6$. They fix $z$. Putting $t_{61}=x(61)$, its relabellings $t_{ij}$ are commuting transfers $e_i-e_j$. Thus the positions are

$$
D/K,\qquad D=\{u\in\mathbb Z^6:\sum u_i=0\},
$$

where $K$ consists of transfers fixing $z$ and is invariant under permutations. Take $z$ as zero. Since $z^x=z^{t_{16}}$, and $b,c,d,e$ permute $2,\ldots,6$, our first line contains $0$ and the five $e_1-e_j$ for $j\ne1$. This is the entire orbit, since the path group is $S_6$ and its $S_5$ fixes $z$. The five transfers give distinct nonzero points, since a collision would put a root in $K$, forcing $x$ to fix $z$.

The lines through $P$ are consequently

$$
L_i(P)=\{P+e_i-e_j:1\le j\le6\}.
$$

Recentring at the $j$th member makes this its line $j$. The six indexed lines exhaust the lines through $P$, since transfers translate these sets and permutations relabel them. Seeing another point means differing by a root.

## What a relation can do

Let $m$ be the order of $t=t_{ij}$, allowing infinity. It is also the order of the root on positions. Indeed, put $r=(ij)$ and $X(k)=t^k r$. Both $X(\pm1)$ braid with $z$ by relabelling $x$. Whenever $X(-k)$ braids with $z$,

$$
z^{t^k}=z^{X(-k)}=X(-k)^z.
$$

Conjugating $X(k)$ by a transfer $q$ gives $X(k+q_j-q_i)$, since $r$ swaps the two entries. If $t^h$ fixes $z$, so does $t_{i\ell}^h$ for a spare index $\ell$. Conjugating $X(-1)$ by this transfer shows that $X(-1-h)$ also braids with $z$. The formula at $1$ and $1+h$ now gives $t^h=1$.

Every $d\in K$ therefore has all entries congruent modulo $m$, by subtracting its image under each transposition. For infinite order read this as equality.

In particular the six lines through $P$ really are distinct. Two roots use at most four indices between them. A spare coordinate forces any common shift between them to be zero modulo $m$. Thus roots coincide only for the same ordered pair, or for the same unordered pair when $m=2$. In the latter case two indexed lines share just one further point, so they still differ.

**Binary exception.** If $m=2$, the constant ones cannot fix $z$. Otherwise $t_{12}t_{34}t_{56}$ fixes $z$. By the displayed formula the positions reached by $t_{12}$ and $t_{34}$ commute, since the corresponding $X$'s on disjoint pairs commute. Conjugating by $t_{12}$ gives commutation of $z$ with $z^{t_{56}}$, contradicting their braid.

## Why five suffice

Set $P=0$. A path to $Q$ via line $i$ gives a representative

$$
w=e_i-e_j+e_k-e_\ell.
$$

Its $i$th entry is nonzero modulo $m$. Cancellation would leave at most one root. If the entry is $2$ and $m=2$, the other two negative units likewise give a root or zero.

One such $w$ uses at most four indices. If five lines work, one of their indices is missing from that support. That line supplies another representative $w'$ using the missing index. Thus $d=w'-w\in K$ has a common **nonzero** residue in all six entries. Its positive and negative parts each total at most four.

Equality of the six entries is impossible since they sum to zero. If $m\ge4$, reverse signs if necessary so at least three entries are positive. One must be $1$. Every negative entry is then at most $-3$, so there is at most one. That leaves at least five positive units, impossible. The binary exception excludes $m=2$. Hence $m=3$, and $K$ kills precisely the constants modulo three. The positions are

$$
W=\{u\in\mathbb F_3^6:\sum u_i=0\}/\langle(1,1,1,1,1,1)\rangle.
$$

Every nonzero position has unequal neighbouring entries somewhere. Conjugating that adjacent swap back gives $X(1)$ or $X(-1)$ on the corresponding pair, proving detection.

In fact $d$ itself is the Soicher shift up to sign and permutation. Choose residue $1$. An entry $4$ would force five negative entries, so only $1$ and $-2$ occur. The zero sum forces four ones and two minus twos. This proves the shift fixes $z$. Its action elsewhere is a separate question.

## The converse and the geometry

Detection itself gives $W$. If $m>2$, the move $t_{61}^2$ changes $z$. Only an end swap can detect it, so conjugating back and relabelling gives a braid with $X(-2)$. The positions reached by $t$ and $t^2$ braid, being translates of $z,z^t$. Their product is conjugate to $X(-1)X(-2)=t$, giving $m=3$. For either $m=2$ or $3$ every constant residue commutes with all five swaps, so detection forces it to fix $z$. This excludes two and gives $W$.

Now label the lines by sum-one vectors modulo constants, with incidence $P\in L$ when $L=P+e_i$. Of the 81 lines, six contain zero. The rest have representatives

$$
(2,2,0,0,0,0)\quad\text{or}\quad (2,1,1,0,0,0)
$$

up to permutation. Zero is the most frequent entry, so these give $15+60$ distinct classes. In either case exactly two subtractions of a unit vector give roots. By translation **every point off a line sees exactly two of its members**. Noncollinear pairs exist, for example zero and $(1,1,1,0,0,0)$.

**Identification.** These are exactly the points and lines of the [van Lint–Schrijver partial geometry, Construction I, pp. 69–70](https://ir.cwi.nl/pub/9913/9913D.pdf#page=7). To see this, take a primitive fifth root $u$ in $\mathbb F_{81}$. Send the six basis vectors to the negatives of the six elements of

$$
S=\{0,1,u,u^2,u^3,u^4\}.
$$

On sum-zero vectors the kernel is precisely the common shifts. Indeed $u$ has degree four since $3$ has order four modulo five. Every relation among the five powers is a multiple of their sum, and the zero sum of the six coefficients determines the remaining coefficient. The points therefore give the additive group of the field. Each line $L-\{e_j\}$ becomes a translate of $S$. The explicit identification matters since [other geometries have the same parameters](https://doi.org/10.1016/j.jcta.2021.105493).

## A version with no line labels

Join two points when they share a line. **It suffices that one nonadjacent pair have seven or more common neighbors.** This gives the same criterion.

As above let $P=0$. Each common neighbor supplies a two-root representative of $Q$. Unless we have already forced $W$, all representatives agree coordinatewise modulo $m$ by the argument bounding the positive and negative parts. Every index used survives by the same cancellation argument as for the first index. If the support has size at most three, at most six directed roots can be first steps. With four indices each is used once. For $m=2$ there are six unordered pairs. Otherwise the two positive and two negative entries allow at most four first steps.

In $W$ take the class of $(1,1,-1,-1,0,0)$. Adding a constant cycles the three pairs of entries through the values $+1,-1,0$. Each of the three readings gives four choices of first transfer. These twelve are distinct, and the two points are nonadjacent.

![Each row represents a line through the starting point. A colored cell is a common neighbor.](../../Papers/figures/one-pair.svg)

## Sharpness and scope

In the [full binary reflection model](five_switches.py), the path end swap has direction the sum of the five path vectors. It commutes with $x$ because the path contains two neighbours of $x$. Thus $m=2$ and the binary exception gives all 32 even binary vectors. A weight-four point sees members of precisely the four lines through zero indexed by its support. Its six common neighbors with zero are the six two-element subsets of that support. Thus six common neighbors do not suffice.

A weaker rule would require exactly two visible members whenever a point off a line sees any member at all. This fails to force detection. The full ternary model has the same two visible shapes above without quotienting by constants, plus 162 invisible lines. Indeed, a visible line through a neighbour of zero has label $e_i-e_j+e_k$, giving exactly those shapes off zero. This model fails detection. The one-pair test is an extra local assumption. The incidence rules alone do not imply it.
