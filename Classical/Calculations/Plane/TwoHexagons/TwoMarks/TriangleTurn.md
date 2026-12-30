# Turning one switch distinguishes the two sign rules


[One negative pair by hand](MinusOne.md) · [The two rules](Erased.md) · [Overview](README.md)

The old tests allow two explicit consistent families. A comparison with the additional rotation separates them using one triangle. **The comparison is an extra geometric condition.** This argument does not assume the two families exhaust all possibilities.

## The one-triangle test

Use the [common numbering](TriangleTurn.py). Divide 1 through 24 into consecutive blocks of four. The first three blocks are H, J, and K. Start on the octad

    O = 1, 2, 5, 6, 9, 10, 21, 22.

Apply the row move distinguished by H. In each block it subtracts half the sum from every entry. It then reverses the signs in H. Write C for the resulting drawing of 120 rays. All the entries are even because O meets every block evenly. The edges of the triangle 1, 5, 9 become three rows on HJ, HK, and JK, where joining letters means union.

Use a second octad

    e = 1, 3, 4, 5, 10, 15, 19, 21.

Reversing the coordinate signs in e gives a drawing C′. There are two ways to move an extra mark of C to the space of C′.

* Apply the ordinary moves distinguished by (1,3,4,5) and (10,15,19,21). They are in the same sextet and produce this reversal on coordinates.
* Undo the third-turn, apply the ordinary mark switch indexed by twice the indicator of e, and turn back. This uses only the even marked space.

On each of the three new rays, exactly one old mark is perpendicular to the extra mark. Use switches to make these choices agree along the first two sides. **Must they then agree on the third?** Equivalently, compare the two products of the three signs. The two first choices can always be arranged, because on the initial octad two distinct ray columns are independent binary characters, and this property transports to C′.

With positive transport the answers disagree. With the bilinear rule they agree. For the latter rule, even the entire 256-point orbits agree on every such all-even drawing.

## Conventions that matter

On an eight-dimensional drawing C, write its extra point as

$$
m_C(f)=\frac18\left(P_C+\sum_{r\in C}(-1)^{f(r)}d_r\right),
$$

where $P_C$ is the orthogonal projector onto its span. The old marks on a ray are $u_ru_r^{\mathsf T}\pm d_r$ for a unit vector $u_r$ on it. Their inner products with this point are $1/8\pm(-1)^{f(r)}/8$.

Use the [third-turn](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneMark.md) defined by the same coordinate-octad orbits as the signs. In the conventions below every coordinate octad has the all-positive list in its orbit. A change of ordering of the marks conjugates **both** the moves and the turn. It is invalid to change one ordering while keeping the other fixed.

Write $T$ for the positive cyclic permutation $a\to b\to c\to a$ of the edge axes there, with $b=(d_-+d_+)/\sqrt2$ and $c=(d_--d_+)/\sqrt2$. On differences indexed by even minus sets $x$ modulo complement in an octad, use

$$
T d_x=\frac{q(x)}8\sum_z(-1)^{|x\cap z|}d_z,\qquad q(x)=(-1)^{|x|/2}.
$$

Write $X$ for the switch from $2\mathbf1_e$ and $Y=TXT^{-1}$ in column convention. On edge axes X has signs $(1,\eta,\eta)$, where $\eta$ is negative when e separates the two endpoints. Thus Y has signs $(\eta,1,\eta)$. This implements the coordinate reversal on the midpoint matrices and exchanges edge differences where required with no extra sign. On octad U, let $h=e\cap U$. The switch X has sign $q(h)(-1)^{|x\cap h|}$. Fourier conjugation gives

$$
Y d_x=q(h)d_{x\triangle h}.
$$

Indeed substituting this formula gives $TX=YT$ entry by entry. Consequently the triangle under the second route has the additional factors $+,+,-$, because the three intersection sizes are 4, 4, and 2.

## Why the bilinear rule works

Use integer coordinates of squared norm 32 on roots. In the lattice modulo twice itself choose a bilinear form $\beta$ with diagonal $x\cdot x/16$ modulo two and $\beta(x,a)=0$ whenever $a$ is an edge. Such a choice is possible by starting the basis with the totally singular edge span and taking the polar form above the diagonal.

In the positive model the bit of the three-sign product of any transported triangle is zero. In the bilinear model it is

$$
p(x,y,x-y)=\beta(x,y).
$$

This is independent of ordering because the three vectors are singular and pairwise orthogonal modulo two. To realize the second rule, on each ordinary move $s$ take a quadratic sign function with polar form $\beta(x,y)+\beta(sx,sy)$. The polar form is alternating, so an upper triangular primitive exists. Its three signs give exactly the change in p. Adding a switch makes no difference. Each coordinate-octad triangle contains an edge, so p vanishes there and the coordinate lists lie in the all-positive orbit. This fixes the convention for T.

Let $R$ reverse the coordinates of e. On any all-even triangle containing an edge, the p change under R and the sum of the three Y bits both vanish. Any remaining all-even triangle has supports HJ, HK, JK for three disjoint four-sets in a sextet. Indeed the supports sum to zero modulo two, and the three rows agree up to sign on their common parts after orientation. Write its first two rows as $x=a+b$ and $y=a+c$, with the pieces on H, J, and K respectively. Each piece has entries of magnitude two on its support.

Now $Rx-x$ and $Ry-y$ are sums of edges, since they have entries of magnitude four on even sets. Terms with an edge on the right vanish. Thus

$$
\beta(Rx,Ry)+\beta(x,y)=\beta(Rx-x,y)=
\frac{(Rx-x)\cdot y}{8}=|e\cap H|\pmod2.
$$

The middle equality uses the polarization of $\beta$. The three intersection counts in H, J, and K have the same parity because their pairwise unions are octads. The sum of the three Y bits is their total modulo two, precisely that same parity. This proves the equality on every all-even triangle and gives one on the chosen example.

On the target drawing the two lists therefore differ by a switch, by the [triangle criterion on eight coordinates](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md). Indeed, transport the difference back to the coordinate octad. Zero sums on difference edges give vertex cuts, and sum edges have the same cuts plus a common bit. Flipping four disjoint pairs in an octad row returns to the same line. Hence the cut list has even parity. Ordinary switches realize all these cuts and the common bit, leaving only a constant on the octad rows, also a switch.

## Strength and limit

Alternatively require the usual interval $[0,1/4]$ for distinct points in the two orbits. For one target drawing the lists at Hamming distance $d$ have inner product $(64-d)/32$. If the new point is outside the 256-point orbit, all 256 dot products of sign lists would have absolute value at most 8. Their mean square is 120 by column orthogonality, a contradiction. In the positive convention, switching the ordinary target point by $4(e_3+e_{13})$ gives distance 96 and inner product $-1$ with the second route. The bilinear rule passes. The [replay](TriangleTurn.py) and [results](TriangleTurn.txt) compare both marked lists on 120 rays, all 1,120 triangles, and the two switch orbits. [Different drawings](MixedBounds.md) addresses the angle bounds across unequal spans.

The extra premise is that the turned-switch image is subject to the geometric comparison too. The starting ray geometry and consistency of ordinary moves admit positive transport. They cannot imply this extra premise by themselves. The argument neither chooses a distinguished member of an orbit nor determines the action on the two remaining copies of the odd differences.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
