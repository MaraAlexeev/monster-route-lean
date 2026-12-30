# Why opposite sides have the same signs

[Rectangle argument](Rectangles.md) · [Switches](FromThreeStrings.md) · [Local checks](Wedge.py) · [Output](Wedge.txt)

A point in a plane in binary projective three-space determines a cell of four labels, once the row and column bits are fixed. There are three ways to split four labels into two pairs. They correspond to the **three lines in the plane through the point**.

One switch selects a line by intersecting two planes. The other joins two points. Unless the lines agree, two contributions cancel the other two. When the lines agree, the four corners admit labels that give equal signs on opposite sides.

Here is a proof for the nonconstant directions of the interior cells in the sector with all six unchanged signs positive. It uses two small tables of local data. It does not compare products of switches on a list of rectangles.

## The four labels at a point in a plane

Use the [mask numbering](FromThreeStrings.md#one-coefficient-selects-the-sign), with $n=1$. Work in the original physical coordinates, undoing the relabeling $\tau$ in the second frame. The changed triples are $A=584$ through the origin and $B=2320$ through the neighbor. Write $K$ for the six unchanged bits. In this sector the first mask is zero on $K$. The two frames exchange first and second masks on the changed bits and have the same second mask $u$ on $K$. The exchange sign is positive because the binary dot product of a short label's masks vanishes.

Let $H$ here denote the four-space of subsets even on each triple, with the binary dot product. It is alternating and nonsingular. The two readings in an interior cell are

$$
x+iB,\qquad y+jA,\qquad x,y\in H\setminus\{0\},\quad i,j\in\mathbb F_2.
$$

Thus $x\cdot y=0$. Regard $x$ as a point and $y^\perp$ as a plane containing it. Hold $i,j$ fixed in each cell.

Identify $K$ with $\bigwedge^2 H$. In the symplectic basis $(72,520,272,2064)$ for $H$, the wedges in order $12,13,14,23,24,34$ correspond to masks $(1,166,1154,1156,1062,1191)$. The star on wedges exchanges $12,34$ and fixes the other four. It sends the wedge of two independent vectors to the wedge of a basis of their perpendicular space. Indeed the coefficient of the volume form in $(a\wedge b)\wedge *(s\wedge t)$ is

$$
(a\cdot s)(b\cdot t)+(a\cdot t)(b\cdot s).
$$

This holds on the basis and extends by multilinearity. In particular wedging $*(s\wedge t)$ with any vector perpendicular to $s,t$ gives zero.

### Two local facts

Index the sixteen cards meeting the changed bits by $s\in H$, taking their changed bits and complementing each odd triple. Call them $c_s$. In the first frame put $\phi(s)=(c_s\text{ on }K)+(c_s\cdot A)n$.

1. For reading $x+iB$, the offset has no changed bits. The octad consists exactly of the eight cards with $x\cdot s=1+i$. Each active card meets $B$ oddly.
2. The four-card sum satisfies $\phi(s)+\phi(t)+\phi(s+t)+\phi(0)=*(s\wedge t)$.

In the second frame interchange $A,B$, use its own card table, and omit the star on the right. [Wedge.py](Wedge.py) checks these facts directly on the cards and offsets. All additions of masks are binary.

In the row octad, an even subset $E$ modulo complement gives a short label by the [octad formula](FromThreeStrings.md#make-the-space). Its indices sum to $y$. In fact the changed bits of its second mask are $y+jA$, with

$$
j=|E|/2+\sum_{s\in E}c_s\cdot A\pmod2,
\qquad
u=\text{offset}(x+iB)+jn+\sum_{s\in E}\phi(s).
$$

The offset is the function denoted by $t$ in the construction. Fixing $y$ leaves eight choices. The summation map on the six-dimensional space of even subsets modulo complement is onto the three-space $x^\perp$ by taking pairs.

Toggle a plane of the octad by imposing $s\cdot r=\text{constant}$ with $r$ outside $\langle x\rangle$. Its four indices sum to zero. These seven plane choices modulo complement, together with doing nothing, account for the eight possibilities. The change of $j$ is $r\cdot y$ by counting the intersection with $E$ modulo two. The card parity term contributes zero since parity on $A$ is linear in $s$ (the card omits the marked bit $G$ of $A$). Thus for nonzero $y$ exactly four choices give each $j$.

To keep $j$ fixed take $r\in y^\perp$. The change in $u$ is then $x\wedge r$. Indeed the four-card sum on the toggled affine plane equals the star of the wedge of its two direction vectors by the quadratic identity above. Those directions span $\langle x,r\rangle^\perp$. So the four labels form a translate of $x\wedge y^\perp$.

## Which split does each switch choose?

Consider a row move from $(x,y)$ toward $(x,z)$, retaining $i$ and allowing a new column bit. Its sign is determined by $|E+F|/2$ modulo two, where $F$ indexes the target label. Toggling the plane above at the source multiplies the sign by

$$
(-1)^{r\cdot(y+z)}=(-1)^{r\cdot z}.
$$

This factor is independent of the particular target label. The analogous rule at the target follows by symmetry. Hence the four-by-four block has rank one. Its source sign pattern is constant when $z=y$. Otherwise its kernel line is $y^\perp\cap z^\perp$ through $x$ (take the quotient by $\langle x\rangle$ for the actual two-element kernel).

Similarly the column move toward $(t,y)$ is constant if $t=x$. Otherwise its kernel line is $\langle x,t\rangle$. Indeed the second frame uses the other quadratic identity, so a column plane toggle with normal $v\in x^\perp$ changes $u$ by $*(y\wedge v)$ and preserves the edge sign exactly for $v\cdot t=0$. Its nonzero kernel change is therefore $x\wedge t$.

The three nonconstant patterns are mutually orthogonal. Each has two pluses and two minuses, and distinct splits agree in two places. Consequently the two blocks at an intermediate cell contribute zero unless the lines coincide. For $x\ne t$ and $y\ne z$ this is exactly $t\cdot z=0$ when the intermediate cell is $(x,y)$. In a comparison between opposite corners, a missing intermediate corner therefore gives zero in both orders. When all four corners exist, the two paths select the same one-dimensional sign spaces at the endpoints as well. Only their relative sign remains to check.

## Make opposite sides equal

Take a rectangle with distinct rows $x,t$ and distinct columns $y,z$, with both rows perpendicular to both columns. Allow arbitrary parity bits on each row and column. We can select one label at each corner so their four $u$ masks sum to zero.

Write $R_x=x\wedge H$. Choose any $a$ with $x\cdot a=1+i$. Expand the quadratic identity for $\phi$ on the affine hyperplane $a+x^\perp$. The polar terms between two directions of $x^\perp$ belong to $R_x$, since the perpendicular space to those two directions contains $x$. Summing over $E$ gives

$$
u\equiv\text{offset}(x+iB)+jn+\phi(y)+\phi(0)+*(a\wedge y)\pmod{R_x}.
$$

In detail, write $s=a+h_s$. The sum of $h_s$ is $y$ because $E$ is even. The function $h\mapsto\phi(h)+\phi(0)$ is additive modulo $R_x$ on $x^\perp$, and the terms $*(a\wedge h_s)$ add to $*(a\wedge y)$.

Sum the four formulas modulo $R_x+R_t$. Each row offset and each column term occurs twice. Each star term vanishes separately by the volume identity, since $x,t$ are both perpendicular to its column. Here $R_x+R_t$ is exactly the kernel of wedging with $x\wedge t$, as is immediate in a basis starting with $x,t$.

Finally, in row $x$ the available changes sum to $x\wedge y^\perp+x\wedge z^\perp=R_x$, since the two planes are distinct. Row $t$ supplies $R_t$. These changes can therefore make the total zero.

With this choice, the full four labels sum to zero since the other bits are constant by row or column. Opposite edges in either frame have equal second-mask differences. The switch kernels depend only on these differences, with positive octad prefactors in both frames. So the two products of edge signs agree. At each intermediate cell the four terms reinforce by the matching split, giving the same factor $4/8^2$ in magnitude. Since the endpoint sign lines also agree, this single coefficient proves equality on the entire pair of cells.

If just one of point and plane changes, a constant pattern meets a nonconstant one and the sum vanishes. With neither changed, both blocks are constant and vanish on the nonconstant directions. This proves the interior comparison on those directions. The [remaining argument](Rectangles.md) deals with constants and the boundary.

Run `python3 -B Wedge.py` with NumPy and [ThreeStringAction.py](ThreeStringAction.py) in the same folder.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
