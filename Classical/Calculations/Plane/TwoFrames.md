# Two ways to exchange two points

*Classical proof proposal for independent review · 15 December 2026 · AI-generated*

[Illustrated introduction](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#two-frames) · [A sufficient condition on one triangle](TriangleDimension.md) · [Elementary checks](two_frames.py) · [From rings to the spider](RingReflection.md)

**The short question.** Color six consecutive nodes of a twelve-node circuit teal and the other six red. Can the teal generators and the red generators perform even one common operation other than the identity?

For a chordless circuit in the incidence graph of the plane of order three, a yes answer is equivalent to **deflation**. This is the extra relation in the [Conway–Simons presentation](https://doi.org/10.1006/jabr.2000.8494) of the Bimonster. There is also a version entirely in the language of two four-point configurations, with a precise count of their common operations.

## 1. The drawing

Take two lines meeting at $O$. Match the other three points on one line to the other three on the second line in any order. Draw the six cross-joins between **unmatched** pairs. They form a hexagon, since removing a perfect matching from $K_{3,3}$ gives a six-cycle. Each cross-join meets each supporting line just once. Thus the six points and the six cross-joins form a chordless twelve-cycle in the incidence graph. We call it a ring.

![Two routes from A to D and the corresponding twelve switches.](../../Papers/figures/two-frames.svg)

Choose a matched pair $A,D$. The routes between them are $A,B,C,D$ and $A,B',C',D$. Each is an ordered projective frame, meaning no three points are collinear. Conversely, given the first frame, set $O=AC\cap BD$. Take $C'$ to be the fourth point of $AC$ after $A,C,O$, and $B'$ the fourth of $BD$ after $B,D,O$. These are the same two routes. The order of the points matters.

**Why this covers every ring.** Among the seven lines other than the six sides, let $n_j$ meet the six chosen points in $j$ points. Such a line cannot contain consecutive points, so $j\leq 3$. Only the two alternating triples can be collinear. Counting incidences and pairs gives

$$
n_1+2n_2+3n_3=12,\qquad n_2+3n_3=9.
$$

Consequently $n_1=3n_3-6$ forces $n_3=2$. Both alternating triples are collinear. Their two lines and the unused matching recover the drawing. There are $\binom{13}{2}3!=468$ rings. Each has six choices of starting point and two directions, giving 5,616 ordered frames.

## 2. The only group theory we need

Put a nonidentity involution at every node. Adjacent nodes satisfy the braid relation $sts=tst$ and distinct nonadjacent nodes commute. Exclude the quotient where all generators coincide. Write $s^g=g^{-1}sg$.

A path of $k$ nodes with no chords has the relations of the adjacent swaps of $k+1$ letters. We use the usual type $A$ presentation of the symmetric group. In our applications the path group really is $S_{k+1}$. To see this, a nontrivial kernel on at least five letters would identify two different transpositions by conjugation. If they are disjoint, conjugate the equality by swapping one letter with a spare letter to identify two overlapping transpositions. All transpositions then coincide. Equality on an edge propagates in this connected triangle-free diagram, since a node next to one endpoint commutes with the other and hence must equal both by the braid relation. This is the excluded collapse.

Number the ring switches $s_0,\ldots,s_{11}$ in cyclic order. **Deflation** means that they obey the rules of the swaps $(i,i+1)$ on twelve letters, with indices modulo twelve. These letters can be drawn as the gaps between successive switches. In particular any eleven successive switches generate the ring group.

**Cut lemma.** If any switch can be made using the other eleven, the ring deflates. Indeed, remove it to get a path on twelve letters. The missing switch commutes with the nine inner generators. In $S_{12}$ the only nonidentity permutation commuting with their $S_{10}$ is the swap of the two end letters. That is precisely the closing swap.

## 3. The two-color test

Split the ring into consecutive runs of six switches each. Each half generates $S_7$. If an operation belongs to both halves, it commutes with the four inner switches of the first half, since every switch of the second half commutes with them. In the first $S_7$ it can therefore only be the identity or the swap of the two ends.

If the latter is available from the other half, the first switch can be recovered. Conjugate the end swap by the five remaining switches of its own half in the order that walks the far end back to the second letter. The cut lemma applies. Conversely, in a deflated ring the two routes have the same end letters. Both produce their swap.

**Thus the intersection has order one or two.** We never had to specify which operation they should have in common. For an explicit word, with the first half numbered $0,\dots,5$, the swap is $s_0s_1s_2s_3s_4s_5s_4s_3s_2s_1s_0$. The other half uses the same pattern with all indices increased by six.

## 4. The two-frame test

Give each route both endpoint switches. In cyclic order the first path is $A,AB,B,BC,C,CD,D$. The return path is $D,DC',C',C'B',B',B'A,A$. Set

$$
 F=\langle s_0,\ldots,s_6\rangle,\qquad
 F'=\langle s_6,\ldots,s_{11},s_0\rangle.
$$

**Claim.** There are exactly two possibilities.

| Ring | Common group | Can a common operation interchange $A$ and $D$? |
|---|---|---|
| Without deflation | $\langle s_0,s_6\rangle\cong C_2\times C_2$ | No |
| With deflation | $S_4$ | Yes |

**Proof.** Work inside the first path's $S_8$ with $s_i=(i,i+1)$ on letters $0,\ldots,7$. Every $h$ common to the two groups commutes with $s_2,s_3,s_4$, so it fixes letters $2,3,4,5$ individually. It can permute only the four letters $0,1,6,7$.

If $h$ does anything beyond the two independent endpoint flips, some letter of the first pair crosses to the second. By applying $s_0$ first if necessary, arrange that $1$ crosses. Now $s_1^h$ is either $(2,6)$ or $(2,7)$. Both swaps can be made with $s_2,\ldots,s_6$. Since $h$ also has a word in the second path, undoing the conjugation recovers $s_1$ without $s_1$. Apply the cut lemma.

With deflation the two $S_8$ groups permute the letters $0,\ldots,7$ and $6,7,8,9,10,11,0,1$ respectively. Their intersection permutes exactly the four shared letters, as claimed. This proves the table.

**An explicit exchange.** Reverse all eight letters along a path, then reverse the four middle letters back. The first path gives $(0,7)(1,6)$. The second gives the same operation in a deflated ring. It interchanges the two endpoint involutions by conjugation. It fixes the four intermediate point involutions, which themselves form a projective frame. Thus this operation cannot be a collineation of the plane. The drawing specifies two allowed sets of generators. It does not itself perform this exchange.

## 5. What follows for the Monster?

It suffices to require one successful split or one successful frame comparison **on each ring**. The choice within that ring is immaterial by the proof. A transitive action on rings by relabellings that preserve the group relations reduces the check to one ring. The incidence diagram itself is transitive on rings because projectivities carry ordered frames to ordered frames. A particular quotient need not retain that symmetry.

As a presentation, requiring an exchange may be written as equality of the two explicit reversal words on each ring. The resulting group is the Bimonster by [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494). This uses their identification theorem. Any further quotient satisfying the tests is a quotient of that group. The [ring reflection](RingReflection.md) and [triangle argument](SpiderTest.md) also derive the [spider relation](YDiagram.md) directly, before identifying the group. Passing to a single Monster additionally uses one factor of the even subgroup.

The two-frame argument uses only swaps on paths. It supplies an elementary **equivalent geometric condition** for the extra relation. It does not prove the condition from incidence or supply an elementary proof of the identification theorem.

## 6. Two counterexamples

**Finiteness and relabelling symmetry.** Use a binary vector space with one basis vector $e_i$ for each of the 26 nodes. Let $B$ be the adjacency matrix and use the transvections

$$
 r_i(v)=v+B(e_i,v)e_i.
$$

Each is an involution. They commute off edges, and for adjacent $i,j$ conjugating either by the other gives the transvection with direction $e_i+e_j$. Hence they satisfy the braid relations. Every diagram symmetry acts by permuting coordinates. This group is finite.

On a ring, the closing swap made with eleven successive switches is the transvection in the direction of the sum of their eleven vectors. This follows by conjugating along the path, adding one basis vector at a time. Its direction differs from the twelfth vector, and both transformations are nonidentity. Thus **none** of the 468 rings deflates. This example also rules out any unconditional claim from the local rules.

**Exactly one good ring.** Work over the field with four elements. Write $\omega^2+\omega+1=0$. Fix a ring and modify $B$ to a Hermitian matrix. At each outside node with three neighbors on the ring, weight its entries toward them by $1,\omega,\omega^2$, in any order. Give reverse entries the squared weights and keep all other entries. The same transvections satisfy the Coxeter rules since the weights on an edge multiply to one. The sum of the chosen ring's basis vectors is in the radical. Indeed an outside node has zero, two or three neighbors there by the incidence count and its dual. The weights in each case sum to zero in characteristic two.

Quotient by the span of this sum. For the chosen ring the eleven-vector sum now equals the missing vector. Every other ring has twelve independent directions in the quotient. Its long-path swap has direction supported on all eleven path vectors with nonzero coefficients, by the same conjugation argument. Hence it cannot equal the twelfth switch. This gives a finite example with exactly one deflated ring.

## Further checks and sources

[What deflation implies for six-node circuits](Hexagon.md) gives a further consequence using an alternative path around one twelve-cycle.

Run `python3 -B two_frames.py` in this directory. It enumerates rings both from the drawing and directly from the graph, checks all ordered frames, the explicit swaps and the two finite counterexamples. The proof of the intersection statements is independent of this computation.

* [A transport test and the counting gap](FrameTransport.md) give alternative ways to detect the same relation.
* [Simons, Theorems 3.1–3.2](https://arxiv.org/pdf/math/0105197#page=6) records the classical deflation and 26-node closure presentations. [Allcock and Basak, §1](https://msp.org/gt/2025/29-2/gt-v29-n2-p04-p.pdf#page=4) give the long-path relation and its connection to affine translations.
* [Heckman, Theorems 1.1–1.2](https://www.math.ru.nl/~heckman/Allcock%20ball%20quotient.pdf#page=2) gives both Bimonster presentations. The [triangle argument](SpiderTest.md) derives the spider from the half-turn rule. No priority claim is intended.
