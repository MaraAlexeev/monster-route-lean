# The Y inside the projective plane

[View the labelled diagram](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [Combinatorial check](ymap.py) · [The rotation as a word](Singer.md)

The relationship to $Y_{555}$, also called $M_{666}$, is classical. See [Allcock, pp. 4–5](https://web.ma.utexas.edu/users/allcock/research/monstrous.pdf#page=4) and [Heckman, Theorems 1.1 and 1.2](https://www.math.ru.nl/~heckman/Allcock%20ball%20quotient.pdf#page=3). Here is an explicit dictionary in the numbering of our calculator. We use right actions.

## A copy through our chosen edge

Put $P_i$ on $L_j$ when $i+j$ is $0,1,3,9$ modulo 13. In the incidence graph take centre $a=P_0$ and the following three arms, in order outwards.

| Arm | $b_i$ | $c_i$ | $d_i$ | $e_i$ | $f_i$ |
|---|---|---|---|---|---|
| 1 | $L_0$ | $P_1$ | $L_{12}$ | $P_4$ | $L_5$ |
| 2 | $L_1$ | $P_{12}$ | $L_4$ | $P_5$ | $L_{11}$ |
| 3 | $L_3$ | $P_6$ | $L_7$ | $P_7$ | $L_6$ |

Testing all pairs gives exactly fifteen edges. The tree has five edges per arm and six vertices per arm counting the centre. The nine-letter spider word in this numbering is
$$
 (P_0L_0P_1)(P_0L_1P_{12})(P_0L_3P_6).
$$
It has odd length. The optional software comparison in [ymap.py](ymap.py) gives order ten in the existing **Bimonster** model. That comparison uses the external package. The diagram and the following recovery do not.

## Two rounds of twelve-cycles

For an induced cycle of twelve nodes, deflation imposes the symmetric-group rule for transpositions around a ring. If the known path in cyclic order is $r_0,\ldots,r_{10}$, the missing node equals
$$
 r_{10}r_9\cdots r_1 r_0 r_1\cdots r_9 r_{10}.
$$
Indeed conjugating the first swap successively carries its second endpoint along the path. The rule uses the extra relations of [Conway and Simons](https://doi.org/10.1006/jabr.2000.8494).

Below, the left column is the missing node and the rest of each line is the known path. The first three paths use only the tree. The next seven use only the first nineteen nodes.

~~~
P11  L11 P5 L4 P12 L1 P0 L0 P1 L12 P4 L5
P8   L6 P7 L7 P6 L3 P0 L0 P1 L12 P4 L5
P3   L6 P7 L7 P6 L3 P0 L1 P12 L4 P5 L11
P2   L7 P7 L6 P8 L5 P11 L3 P0 L0 P1 L12
L10  P12 L4 P5 L11 P11 L3 P0 L0 P1 L12 P4
L8   P1 L12 P4 L5 P11 L3 P0 L1 P12 L4 P5
L2   P7 L7 P6 L3 P0 L1 P8 L5 P4 L12 P1
P10  L4 P5 L11 P11 L5 P8 L1 P0 L0 P1 L12
P9   L7 P6 L3 P0 L1 P8 L6 P3 L11 P5 L4
L9   P4 L12 P1 L0 P3 L6 P8 L1 P12 L4 P5
~~~

These substitutions express all 26 generators in terms of the sixteen. They are not a proof of the presentation theorem. The two isomorphisms with the Bimonster are the classical results cited above.

[Two ways to exchange two points](TwoFrames.md) replaces each twelve-cycle relation by an equivalent question about the operations common to two paths. [Ring reflections](RingReflection.md) and [half-turns](SpiderTest.md) lead directly from this rule to the spider on the displayed Y.

## What the two matrices represent

The product $x_i=P_i L_{-i}$ is even. The adjacent flags at $i$ and $i+1$ form a four-node path. In the Coxeter group of that path one obtains
$$
 P_iP_{i+1}=x_i x_{i+1} x_i^{-1} x_{i+1}^{-1} x_i
$$
by writing the four nodes as successive adjacent transpositions. At $i=0$ this is exactly the start of the first arm above. Telescoping gives every point pair. With the $x_i$ this gives every even word, **already in the incidence Coxeter group**. To implement the cyclic shift by an internal word, [Singer.md](Singer.md) uses the extra deflation relations.

After the Bimonster identification take one projection of its even subgroup $\mathbb M\times\mathbb M$. The projected $x_0$ is $X$, and the projected Singer shift $U$ gives $x_i$ by $U^i XU^{-i}$. For $i=1$ this gives $P_1L_{12}$. The separate [signed coordinate comparison](Comparison.md) checks the two matrices against this implementation. An individual odd node cannot be treated as a generator in a single projected factor.

## What the new comparison uses

[When two lines commute](LineRigidity.md) uses the point powers, a local star commutation and the equality of the two orders of multiplying lines. It works before invoking the spider relation or twelve-cycle deflation. The ambient ternary space, the chosen point and star actions, the matrix of the rotation and part of the second move are given. This is a question about extending that partial representation. It makes no claim that the infinite Coxeter group is the Monster or that the incidence graph by itself has only one representation.
