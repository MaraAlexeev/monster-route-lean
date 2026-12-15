# How a ring reflection gives the pencil half-turn

*AI-generated classical proof proposal for independent review · 15 December 2026. All labels, paths and changes of coordinates can be checked with [bridge_check.py](bridge_check.py).*

**Where this fits.** The implication from twelve-cycle deflation to the spider is classical via the [two Bimonster presentations](https://www.math.ru.nl/~heckman/Allcock%20ball%20quotient.pdf#page=2). The aim here is to follow the implication on the diagram using swaps and small reflection calculations, without using either identification with the Bimonster. We make no claim of priority.

**Theorem.** Put involutions at the points and lines of the plane of order three, commuting off incidence and braiding on incidence. Assume every chordless twelve-cycle **deflates**, meaning its switches in order are images of the adjacent swaps around a circle of twelve letters. Then every pencil word $Q(m,c;x)$ below acts by conjugation as the half-turn with centre $c$ and line at infinity $m$. The dual words have the same action. In particular the hypothesis of [the triangle proof of the spider relation](SpiderTest.md) follows.

The [two-color test](TwoFrames.md) is one way of imposing deflation. Here we use the symmetric groups it supplies. We need no identification of the resulting group, no faithfulness of the ring groups and no assertion that words giving the same action must be equal.

The key move is to **fold a ring across two opposite switches**. We choose an outside line that meets three equally spaced points of the ring. We prove that this line switch stays fixed under the fold. Reading the fold as three separate reversals then identifies an end swap with a reflection in a six-node tree.

## The local word and the one point to move

Write points as $0,\ldots,12$ and lines as $13,\ldots,25$. A point and a line are adjacent if their sum modulo 13 belongs to $\{0,1,3,9\}$. Use right actions and $p^g=g^{-1}pg$. Products act from left to right. For a path of $k$ switches use the adjacent swaps on $k+1$ letters. Its **end swap** exchanges the two extreme letters. Its **reversal** reverses all $k+1$ letters.

Take $m$ at infinity, $c$ the origin and $x\in m$. At $y\in m$ let $b_y=yc$ and let $d_y,e_y$ be the other two lines there apart from $m,b_y$. Put

$$
w_y=d_y\,y\,e_y\,d_y\,y\,d_y.
$$

This is the reversal on the path $d_y,y,e_y$. At $x$ suppress the subscripts and put

$$
Z=(x\,b\,d\,e)^3(c\,b\,x\,d\,e\,x\,b\,c),\qquad
K=\prod_{y\in m-\{x\}}w_y,\qquad Q=ZK .
$$

Every switch in one of the four factors $Z,w_y$ commutes with every switch in the other three. In the $D_5$ on $c,b,x,d,e$ use simple roots
$f_1-f_2,f_2-f_3,f_3-f_4,f_4-f_5,f_4+f_5$.
The two parts of $Z$ change signs on $2345$ and $15$, so $Z$ changes signs on $1234$. It fixes the switches $c,b,x$ and exchanges $d,e$. Each $w_y$ fixes $y$ and exchanges $d_y,e_y$. All four factors square to one. This leaves the action on $b_y$ for $y\ne x$ open.

Choose $m=18,c=3,x=11$. Here is the entire pencil diagram.

| $y$ | $b_y$ | $d_y,e_y$ |
|---|---|---|
| 11 | 24 | 16, 15 |
| 4 | 23 | 22, 25 |
| 8 | 19 | 21, 14 |
| 9 | 13 | 17, 20 |

The desired half-turn swaps

$$
(0\ 1)(6\ 12)(7\ 10)(2\ 5)
\quad\text{and}\quad
(16\ 15)(22\ 25)(21\ 14)(17\ 20)
$$

and fixes all other labels. Our task is to show $0^Q=1$, where $1$ here denotes point 1. Since $K^2$ is the identity, we want $0^Z=1^K$.

On the seven-switch path

$$
(22,4,25,\ 1,\ 21,8,14)
$$

the two reversals $w_4,w_8$ reverse the first and last blocks of four letters. They take the middle swap to the end swap. The third reversal $w_9$ commutes with point 1. The displayed path completes to a chordless ring by appending

$$
I=(12,17,9,20,7).
$$

Both arcs have the same extreme letters in the deflated ring. Consequently $1^K=h$, the end swap on $I$. Also $h$ braids with $e=15$, since point 1 braids with $e$ and every switch in $K$ commutes with $e$.

## Fold a second ring

Keep $I$ and complete it another way. Number the switches $s_0,\ldots,s_{11}$ of this ring in order.

$$
C=(12,17,9,20,7,\ 19,\ 3,24,11,16,0,\ 14).
$$

Let $J=(3,24,11,16,0)$ and $L$ be its reversal. The only neighbors of $e$ on $C$ are $s_0,s_4,s_8$. Label the gaps so that $s_i=(i,i+1)$ with indices modulo twelve. The reflection $R$ sending gap $j$ to $5-j$ sends $s_i$ to $s_{4-i}$. Its factors on disjoint letters are

$$
R=\underbrace{(0\ 5)}_{h}
  \underbrace{(1\ 4)(2\ 3)}_{D}
  \underbrace{(6\ 11)(7\ 10)(8\ 9)}_{L}.
$$

**Fold lemma.** $e^R=e$.

It suffices to follow just two switches outside $C$. Write $g$ for the word

$$
 (0,\ 16,\ 11,\ 24,\ 3,\ 7,\ 20,\ 9,\ 17,\ 12)
$$

where entries are node labels. Consider the auxiliary ring

$$
 (22,\ 0,\ 16,\ 11,\ 24,\ 3,\ 23,\ 12,\ 17,\ 9,\ 20,\ 7).
$$

In this ring $g$ walks the two ends of the first switch out along the two paths to the ends of the opposite switch. Hence $22^g=23$.

Now read the same word in the gap letters of $C$. Switch 22 meets $C$ only at $s_4,s_{10}$. Removing those two swaps divides the letters into the block $\{5,6,7,8,9,10\}$ and its complement. Both $g$ and $R$ carry that block to $\{7,8,9,10,11,0\}$. Thus $gR^{-1}$ preserves the original block. Its setwise stabilizer is generated by all the switches except $s_4,s_{10}$, and these all commute with 22. So $22^R=22^g=23$. This is the block argument of [the Singer calculation](Singer.md).

Switch 8 meets $C$ only at $s_5,s_{11}$. Here $R$ itself preserves the corresponding block $\{6,7,8,9,10,11\}$, so $8^R=8$. Switches $1,25,4$ miss $C$ entirely and are fixed. Consequently $R$ takes the last eleven switches of the first row below to the last eleven of the second.

~~~
15    1 25  4 22  0 14  8 19  3 24 11
15    1 25  4 23  3 19  8 14  0 16 11
~~~

Both rows are chordless rings. In each, the first switch is the end swap along the other eleven. Therefore $15^R=15$, proving the fold lemma.

## Read off the six-node identity

The middle factor $D$ uses only $s_1,s_2,s_3$, all commuting with $e$. The fold lemma implies $e^h=e^L$. Using the braid already established between $h$ and $e$ gives

$$
h=e(ehe)e=e(heh)e=e(e^h)e=e^{Le}.
$$

Now $J$ and $e$ form the finite $E_6$ tree with $e$ attached at the middle node 11. In the simple-root basis ordered $3,24,11,16,0,15$, the roots of $e^{Le}$ and $0^Z$ coincide. Here are the short computations. The action of a switch replaces its coordinate by the sum of its neighboring coordinates minus itself, leaving all other coordinates alone.

| Starting root | Word applied | Result |
|---|---|---|
| root of 15 | $L$ | $(1,2,3,2,1,1)$ |
| preceding result | $e$ | $(1,2,3,2,1,2)$ |
| root of 0 | $(11\,24\,16\,15)^3(3\,24\,11\,16\,15\,11\,24\,3)$ | $(1,2,3,2,1,2)$ |

For $L$ one can reverse the six letters by successively appending the reversed prefixes of $J$ of lengths one through five. Equal roots give equal reflections in the [faithful Coxeter representation](https://people.math.osu.edu/davis.12/second_edition.pdf#page=455) of $E_6$. This identity descends to our group. We have proved $0^Z=e^{Le}=h=1^K$ and therefore $0^Q=1$.

## Finish the plane

All the calculations can be relabelled by a projectivity. This simply applies the same proof to other labels, since the hypotheses concern every ring. There is no assumption that a chosen quotient admits a projective action. In the affine chart the linear maps fixing the direction $x$ act transitively on the six points off $b$. Indeed one may take any nonzero vector on $b$ and any vector off it as a basis. These maps preserve the word $Q$, since swapping the two outer lines of a pencil preserves its reversal and the formula for $Z$. They commute with the geometric half-turn. Thus $Q$ acts correctly on all six points off $b$.

The local calculations already handled all points on $m$, point $c$, line $b$ and the eight lines $d_y,e_y$. Only $2,5,18,13,19,23$ remain. Each row below is a chordless ring whose first entry is its sole remaining unknown.

~~~
 2   25  4 22  7 15 11 16  6 21  8 14
 5   17  9 20  7 15 11 16  0 14  8 21
18    9 17 12 15  1 21  6 16  0 22  4
13    1 21  8 14 12 17 10 16 11 24  3
19    3 24 11 16  0 14 12 17  9 20  7
23    3 24 11 15  1 21  8 14  0 22  4
~~~

Apply $Q$ to the end swap of the last eleven switches and use deflation on the geometric image of the ring. This gives the correct action at the first switch as well.

Changing projective coordinates allows arbitrary $m,c,x$. Interchanging points and lines gives the dual recipes. In coordinates with $m$ the line at infinity and $c$ the origin the projective matrix is $\operatorname{diag}(-1,-1,1)$, equal to its own inverse transpose, so the two constructions give the same action. This proves the theorem.

The conclusion is equality of actions, which is all the next argument needs. The triangle and central commutator argument of [SpiderTest.md](SpiderTest.md) then gives the tenth-power spider relation for noncollinear tips. This does not prove the identification theorem for the presentation.
