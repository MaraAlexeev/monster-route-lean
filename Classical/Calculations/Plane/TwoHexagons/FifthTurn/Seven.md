# Seven point switches pick the same turn

[The octahedron](Octahedron.md) · [Geometric checks](Octahedron.py) · [Independent calculation](Seven.cpp) · [Transcript](Seven.txt)

The elementary construction gives a permutation of twelve beads. Can one recognize it by testing the switches themselves? Here is a proposed answer for the specified cycle, without a length minimum, a choice of triangular face, or an identification with the Monster.

## The seventh point

Work in any nonabelian realization of the [eighteen-switch presentation](../Completion.md#1-the-rules), with exterior point $e$ on $Q,P,R$. Use the [affine extension](../AffineInverse.md). Its starting exterior point is called E. Interchanging columns $u,v$ changes E into our $e$ and its other two exterior points into $X,Y$ below. In the notation of the [table of exterior points](../Completion.md#2-one-point-for-each-short-arm) these are U and W.

$$
X=G\cap T\cap L,\qquad Y=F\cap J\cap S .
$$

The six sides form two pencils of three. Among the five sides other than S, the only triple intersection is $X$.

Write $x^g=g^{-1}xg$ and read words from left to right. Consider the 64 bead movements $g$ covering the side cycle $G\to L\to J\to T\to F\to G$ with S fixed as a side. Each pair can be put down in either order.

**Test.** For each of $v,B,u,A,w,C,X$, require that its switch commute with its own image under $g$.

**Claim.** Exactly one movement passes. It is the turn for face $vBC$. Its fifth power is S. Reversing the prescribed cycle gives the inverse movement.

This is an extra test on $g$. Ordinary point switches commute with one another. Their transported images need not be ordinary point switches.

## Six points leave two choices

The ring acts by its twelve-bead swaps by the [ring calculation](../OneComparison.md#what-the-calculation-proves). Its symmetric group acts faithfully in a nonabelian realization. Adjacent generators cannot coincide, since equality on an incident edge propagates by commutation and braiding through the connected bipartite diagram. Thus their products have order three, excluding the proper quotients of the symmetric group on twelve letters.

A ring point is a transposition joining two successive side pairs. Its image uses a different pair of sides. Consequently it commutes with its image exactly when the two transpositions use disjoint beads.

* At B the old sides are $G,F$ and the new ones $L,G$. To avoid the old bead of B on G, the arriving bead from F must land at the other end. This requires F to move without reversal.
* The same test at $u,A,w$ settles T, J, and L. At $v,C$ it forces the two beads on S to exchange.
* G travels across the gap to L. Both orders are still possible.

Write $b=(\mathtt{GBFuTAJwL})^2$. This word rotates the five pairs without reversals and fixes both ends, as one sees by running the nine adjacent swaps twice. The two survivors are $Sb$ and $SGb$.

## How the seventh point decides

We will prove the transport identity

$$
X^b=C^{SY}.
$$

The first candidate has $X^{Sb}=X^b$, which commutes with $X$ since $C,S,Y$ all do. For the second, $G^b=L$, so

$$
X^{SGb}=(C^{SY})^L=L^{CSY}.
$$

Here L commutes with S and Y, and braids with C. Since L braids with X, conjugating by $CSY$ shows that the second image braids with X and their product has order three. The second candidate fails. Inverting the movement preserves the test.

## A proof by rotating the whole ring

This argument uses the [block method for a rotation](../../Singer.md#the-rotation-on-all-26-nodes). It replaces a lookup in a table of 31,671 switches. It still uses the earlier deflation theorem, which has a computer-assisted proof.

Number the beads from 1 to 12 on the path $\mathtt{vGBFuTAJwLC}$. Write $\rho$ for the shift of all twelve positions by $-2$ modulo 12. This is a word in the ring swaps. In that symmetric group,

$$
bCS=vS\rho.
$$

Indeed $bCS\rho^{-1}$ moves just $1\to2\to12\to1$. Both $v$ and S commute with X. It suffices to show $X^\rho=Y$, since then $X^b=Y^{SC}=C^{SY}$ on the three-switch path $C,S,Y$.

**Available rings.** The affine plane has the nine points $v,B,u,A,w,C,e,X,Y$. Its line triples are

~~~text
G vBX   F BuY   T uAX   J AwY   L wCX   S CvY
Q Ave   P Bwe   R Cue   m ABC   n uvw   h eXY
~~~

The [affine argument](../AffineInverse.md#consequences-for-finiteness-attempts) gives the comparisons for every parallel pair of lines. For any two parallel triples, six joins omitting a matching give a ring. Relabel the two triples in the [fourteen-switch calculation](../OneComparison.md#what-the-calculation-proves) to get deflation for that ring. Thus it acts by consecutive swaps, and any one letter is the end swap along the other eleven. This is a substitution in a theorem, with no assumption that a relabeling acts on the quotient.

**Two missing joins.** In each row, the first switch moves to the opposite one by walking its two beads out along the two halves of the indicated auxiliary ring. Both rings have point triples on $m,n$.

| Ring | Word | Transport | Bead block on the original ring |
|---|---|---|---|
| RuTAJwPBGvSC | uTAJwCSvGB | $R\to P$ | $6,\ldots,11\to4,\ldots,9$ |
| PBFuTAQvSCLw | BFuTAwLCSv | $P\to Q$ | $4,\ldots,9\to2,\ldots,7$ |

In the original ring R meets only $u,C$. Deleting these swaps separates positions 6 through 11 from the other six. Every permutation within the two blocks commutes with R, since the remaining adjacent swaps generate those permutations. The first word and $\rho$ take the block to the same set, so their quotient stabilizes it. Therefore $R^\rho=P$. The second row with $B,w$ gives $P^\rho=Q$.

**One missing point.** The point $e$ commutes with the entire original ring. Using the two transports just proved, $\rho$ takes eleven specified letters in the first ring to the corresponding eleven in the second.

~~~text
T X G v S C R e P w J A
F Y S C L w P e Q A T u
~~~

The alternating point triples lie on $Q,L$ in the first row and $J,R$ in the second. Both pairs are parallel. The second letter in each row is determined by the other eleven, so $X^\rho=Y$ as required.

## A smaller check on the original six points

There is also a test avoiding X. Make two copies of the six points. Join an old point to a transported point when their switches do not commute. The six commutations above forbid a point from joining its own copy. For the remaining candidates the neighborhoods are as follows. A dash means no neighbors.

| Transported point | v | B | u | A | w | C |
|---|---|---|---|---|---|---|
| $Sb$ | w,C | v,C | — | — | — | v,w |
| $SGb$ | — | v,w | — | — | — | v,w |

The first graph has a hexagon. The second has a square. Forbidding two old points from having two common new neighbors therefore singles out the same answer. The projective plane has this uniqueness property for its own points and lines. Invoking it here for a mixed diagram is an additional assumption.

## Checks and limitations

The specified direction matters. For a two-step rotation the seven comparisons admit eight answers, four with each inner parity. Over all 1,536 choices with arbitrary five-cycle, 54 pass. All exchange the ends, but only 28 return just S. The other 26 also reverse all five pairs. The comparisons alone do not select the order.

[Octahedron.py](Octahedron.py) checks the bead identity, blocks, auxiliary rings, and mixed diagrams. The independent [Seven.cpp](Seven.cpp) uses the old conjugation table with the dual names below. The plain turn becomes the square of ATuFBGvSC and both sides of the transport identity give row 101.

~~~text
table    m A B C n u v w F G J L T S
plane    X G T L Y F J S u A v C B w
~~~

For the controls, when the table reports a braid with X, the two switches are distinct. The image of the three moving sides through X is a different triple, since a five-cycle has no invariant three-element subset. The differing incidences exclude equality. Thus the counted failures are valid also in nonabelian quotients.

~~~sh
python3 -B Octahedron.py
c++ -O2 -std=c++17 Seven.cpp -o seven
./seven
~~~

The [output](Seven.txt) uses source flip bits in increasing order $G,F,T,J,L,S$. The four columns give end bit and inner parity in the order 00, 01, 10, 11.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
