# One turn, five drawings

[How the five solids fit](SolidAxes.md) · [Twelve letters and two braids](TwoBraids.md#the-drawing) · [Replay](five_solids.py) · [Larger check](five_anchor.py) · [Output](five_solids.txt)

[Follow-up on the overlaps](SixBeads.md) · [40 drawings from one board](Forty.md) · [Reconstruct the binary group](CubeGraph.md) · [The 364-point action](Triple.md)

**Start with a dodecahedron.** Five different cubes fit inside it. Every two share a long diagonal. In each cube, color four alternate corners to make a tetrahedron. Try to use every corner of the dodecahedron exactly once.

![Cube in a dodecahedron, alternate tetrahedron, and an octahedron inscribed in an icosahedron. Two axes cycle through three angles.](FiveSolids.svg)

There are two solutions. Each tells us which way to cycle the three axes joining opposite faces of each cube. Look from any colored corner of that cube and take the three nearest face centers counterclockwise. On two cubes, start at any two axes. Advance both once, then again. The angle between them visits $60^\circ,36^\circ,72^\circ$ in some order.

**Why?** Look down the diagonal the cubes share. The two colored ends are opposite, so the two cycles go opposite ways. Their relative positions change by a third of a turn each time. Reverse one cycle and the two advance in step, keeping the angle fixed. The [angle calculation](SolidAxes.md#why-the-parts-fit) shows the three values and the two possible orders.

Here is the surprise. In the project's [switch problem](TwoBraids.md), each cube supplies a word of six switches. **The same two choices out of 32 make the five words agree**, provided the original twelve-letter group survives. The words give one operation of order three. With the last switch we obtain seven independent commuting operations of order three.

This is a proposed local theorem for review. Geometry specifies the labels and the directions. The equality uses the switch relations. A physical half-turn and the switch labeled by its axis are different operations. In a single cube the physical half-turns commute, while the switches braid.

## A game on paper

Write five digits in a row, one per cube, then two more at the right. Each digit is 0, 1 or 2. Count modulo three. Call the last two digits $u,v$. Choose **any** cube and call its digit $x$.

1. Add $x+v$ to both $x$ and $u$, using the old values.
2. Replace $x$ by $-x$.
3. Replace $x$ by $1-x$.

Repeat the same three steps once. **Only $u$ changes. It increases by one.** After the first round $x$ has become $1-x+v$, so the two additions to $u$ total $x+v+1-x+v+v=1$. The other four cube digits never enter. For example, the all-zero row goes to $10000\,00$, then $00000\,10$ if you use the first cube.

The last switch exchanges $u$ and $v$. It gives the seventh direction immediately. This little game realizes the relations checked [below](#what-seven-digits-capture). Why must the same rule occur inside a much larger group?

## From cubes to letters

Number the cubes 0 to 4. A half-turn about a face axis fixes its cube and pairs up the other four. This gives each axis a name. Here are the cycles from [one choice of tetrahedra](SolidAxes.md#on-five-letters).

~~~text
0     12|34    13|24    14|23
1     02|34    04|23    03|24
2     01|34    03|14    04|13
3     01|24    04|12    02|14
4     01|23    02|13    03|12
~~~

At each cube write a blank or one of its three axes. Add two copies of an axis to get a blank, and two different axes to get the third. Each slot is thus a binary plane. Put $q(x)$ equal to the parity of the number of occupied slots. Its polar form $b(x,y)$ counts, modulo two, the slots with **two different nonblank axes**.

Use the $15+270+243=528$ drawings of odd weight as marks. The switch $t_x$ at a mark acts by

$$
y\longmapsto y+b(x,y)x.
$$

Choose a cube $i$ as the hub. The twelve axes at the other four cubes are the letters. Encode an unordered pair as follows.

* Same cube. Put the third axis there.
* Different cubes $j,k$. Put the two chosen axes in their slots. At $i$ put the axis that pairs $j$ with $k$.

This gives a table $T_i$ of 66 marks. For example, with hub 0, every pair from cubes 1 and 2 uses $12|34$ at 0. Every two tables share 18 marks. Nine are the single axes on the three remaining cubes. The other nine use both hubs and one other cube, with three choices there and the two hub axes prescribed.

**Why this is exactly the twelve-letter drawing.** The three sides of a letter triangle add to zero. For three distinct cubes this uses the three different pairings at the hub. Hence the rule extends linearly to even subsets by splitting them into pairs. For two pairs, $b$ records the parity of their common letters. For instance two cross-cube pairs on the same two cubes disagree in an odd number of slots just when one letter agrees. Edges on three different cubes use different hub axes, and opposite edges on four use the same one. The single-cube cases follow from the third-axis rule.

The images span all ten dimensions, since the single axes off the hub and then the three hub axes are in the span. The kernel on even subsets is the one-dimensional radical of the letter pairing, generated by the full set. Disjoint pairs are mutually orthogonal and have $q=1$, so $q$ becomes half the subset size modulo two. Thus the other 462 marks are the six-against-six cuts. In particular, each single hub axis is the cut grouping two full letter triples against the other two.

## The precise claim

Let $L$ be the concrete binary group generated by the $t_x$. Adjoin an involution $B$ commuting with the switches of one pair table, and braiding with the cuts. Here “braiding” means $sts=tst$. Write $B_i$ for the conjugate corresponding to $T_i$. The conjugations are supplied below. The stabilizer of a pair table in $L$ is its ordinary letter group. Indeed the eleven mutually intersecting pairs at each letter recover the twelve letters, and the pairs span. Thus the conjugate is well defined. The last involution $G$, when used, commutes with $L$ and braids with $B$, hence with every $B_i$.

Use functions acting **rightmost first**. At cube $i$ take consecutive axis switches $a_i,b_i$ in the displayed cyclic order. Put

$$
r_i=b_i a_i,\qquad z_i=(r_i B_i)^2.
$$

The three axis switches at one slot are the transpositions of its three labels, so the starting axis does not matter. We will prove

$$
z_0=z_1=z_2=z_3=z_4=z,\qquad z^3=1.
$$

No injectivity hypothesis is needed for these identities. If $L$ embeds, $z$ has order exactly three. Reversing a cycle inverts its word. Thus exactly the two tetrahedral choices make all five words agree. If $G$ is present and $L$ embeds, the $r_i$, $z$ and $GzG$ generate an elementary abelian subgroup of order $3^7$.

## Three cubes at a time

The central observation is that **the words for any three cubes multiply to one**. Compare two triples with two places in common to get equality at the other places. The following calculation proves the triple rule.

Take three cubes $i,j,k$. Order the remaining two $p,q$ so that $(i,j,k,p,q)$ is even. Start at $i$ with axes $jk|pq$ and $jp|kq$. At $j,k$ use the cyclic substitutions on $i,j,k$. These are consecutive in the displayed orders. The mark $m$ carrying the first axis at all three cubes is a pair in all three tables.

Use three perpendicular real planes with roots $\alpha_l,\beta_l$ for $l=i,j,k$. Each has squared length two and the two in a plane have inner product $-1$. Set

$$
M=-\tfrac13\sum_l(\alpha_l+2\beta_l).
$$

It has squared length two, is perpendicular to the $\alpha_l$ and pairs to $-1$ with each $\beta_l$. Let $Q$ be the lattice generated by these seven vectors. Omitting $\alpha_i$ gives a basis. Modulo two we recover the three binary slots with $\alpha_l,\beta_l$ the chosen axes and $M$ the mark $m$. The six plane roots give a binary basis because the index of their lattice in $Q$ is three. Ordinary reflections $s_w$ reduce to the corresponding switches on those slots, fixing the other two.

Replace the reflection at $\alpha_i$ by the reflection $H_i$ in $(x,\alpha_i)=1$. The seven mirrors have this diagram.

~~~text
             H_i
              |
             β_i
              |
 α_j — β_j — M — β_k — α_k
~~~

The seven switches satisfy every commutation and braid drawn here, with $H_i$ represented by $B_i$. Indeed $m$ is a pair at $i$, the other two planes give pairs, and the single axis at $i$ is a cut.

**Why calculations with the mirrors transfer.** On the space of affine functions the seven defining functions of the mirrors form a basis. The constant term at $H_i$ breaks the sole dependence. Precomposing by a reflection negates its own function, adds it to each neighbor and leaves the others unchanged. This is the faithful geometric representation of the Coxeter group by [Tits's theorem, Theorem 1.10 in these notes](https://www.discretization.de/media/filer_public/2017/10/02/lecture_notes-update-cl_cox.pdf#page=7). Thus the mirror group maps **to** the switches. The reverse implication would not suffice.

The six ordinary mirrors already give every reflection of squared root length two in $Q$. In the indicated basis off-diagonal products are nonpositive. A vector of norm two cannot have both signs among its coefficients, since the two parts would contribute at least two each in this even positive lattice. For a positive such root some basis vector in its support pairs positively with it. Unless it is that vector, the pairing is one. Reflect to lower the coefficient sum and repeat. The six mirrors form a connected diagram, so all these roots are conjugate, including their negatives.

Now $H_i s_{\alpha_i}$ translates by $\alpha_i$. Its image $B_i a_i$ has cube one. By conjugating, **all translations by $3Q$ have trivial image**.

### Bringing the other two cubes into the same calculation

Let $H_l$ denote the parallel mirror at level one for $\alpha_l$. We must check that $H_j,H_k$ actually map to $B_j,B_k$. The following four mutually perpendicular roots do the job for $j$.

$$
\alpha_k,\quad M,\quad M+\beta_i+\alpha_j+\beta_j,\quad
M+\alpha_i+\beta_i+\beta_j .
$$

Their reflections multiply to an involution $d$ sending $\alpha_i$ to $\alpha_j$ and $\beta_i$ to $-\alpha_j-\beta_j$, with the reverse rule from $j$ to $i$, and acting by $-1$ on plane $k$. This follows by subtracting the four projections, using $s_w(x)=x-(x,w)w$.

Thus $dH_i d=H_j$. Modulo two it interchanges slots $i,j$, identifying their axis names by the transposition of the cube names $i,j$. It fixes the other slots. This takes the hub pairing rule for $T_i$ to the rule for $T_j$. The individual names at nonhub slots do not matter, since all three are used. Hence $H_j$ maps to $B_j$. Interchange $j,k$ in the four roots to obtain the other case. In particular the five tables really are conjugate, and $B_i,B_j$ commute for distinct indices.

### Adding three translations

For any of the three indices $l$, the motion $(s_{\beta_l}s_{\alpha_l}H_l)^2$ translates by

$$
-2\alpha_l-\beta_l \equiv \alpha_l+2\beta_l \pmod{3Q}.
$$

Indeed $s_{\alpha_l}H_l$ translates by $-\alpha_l$, and squaring adds its reflection through $\beta_l$. The three right sides sum to $-3M$. Thus $z_i z_j z_k=1$. They commute, have exponent dividing three and each commutes with the axis switches and hub involutions of the triple, since the translation pairs to multiples of three with every plane root. Vary the triple to get the claimed common $z$ and these commutations at all five cubes.

The reverse word is $(r_i^{-1}B_i)^2=B_i z^{-1}B_i=z^{-1}$. If $z=1$, $B_i$ inverts $r_i$, and by letter permutations it inverts every product of two cut switches whose halves meet in three letters. Take the cuts

$$
123456,\quad123789,\quad14578A\qquad(A=10).
$$

Call their switches $x,y,w$. All three overlaps have size three. Inverting $xy,yw$ and their product $xw$ forces $xy,yw$ to commute. In the binary drawing their two orders on the middle mark $Y$ give $Y+W$ and $X$, which differ. This proves nontriviality if $L$ embeds.

## The seventh coordinate

Put $z'=GzG$. It too centralizes all fifteen axes. Suppress the subscript on $B_i,r_i$ momentarily. We have $BrB=r^{-1}z$. Since $GBG=BGB$ and $G$ commutes with $r$,

$$
z'=(rBGB)^2,\qquad Bz'B=(r^{-1}zG)^2=rzz'.
$$

Conjugating $z$ by $BGB$ and by $GBG$ gives $rzz'$ and $rz'z$. Thus $z$ and $z'$ commute. They are independent if $L$ embeds. Otherwise $z'$ would be a power of $z$, and the last equation would put $r$ in that cyclic group. But an axis switch inverts $r$ and centralizes $z$. The five $r_i$ are independent since they rotate separate slots. Their subgroup intersects $\langle z,z'\rangle$ trivially, since flipping a single slot inverts just its $r_i$ and fixes $z,z'$. This proves the rank-seven assertion.

## What seven digits capture

Write $e_i,u,v$ for unit directions corresponding to $r_i,z,z'$. On this abelian subgroup conjugation by $a_i$ negates $e_i$, $G$ exchanges $u,v$, and $B_i$ sends

$$
e_i\longmapsto -e_i+u,\qquad v\longmapsto e_i+u+v
$$

and fixes the other basis vectors. This is exactly the first step of the game. To see actual shifts as well, take a **separate affine model**. Use $x\mapsto c-x$ for the three axis switches in a row, $c=0,1,2$ in cyclic order. Use the stated linear maps for $B_i$ and $G$. The product of the first two switches in order adds one. The six presses shift $u$.

The [small replay](five_solids.py) checks involutions, braids within rows, commutation between rows, and the relations with $G$ on all 2,187 positions. The linear parts preserve the form $\sum x_i^2+2uv$. Their three nonzero orbits have sizes 728, 756 and 702 for form values 0, 1 and 2. This model illustrates the local relations. We do not assume that all relations of the full group hold on these digits.

**Where the game breaks.** A switch $t_m$ using three slots $i,j,k$ cannot be added as another affine map on these seven digits while retaining the binary group faithfully. Conjugation by an affine map sends translations to translations, so $t_m r_i t_m$ would commute with $r_j$. In the binary drawing the image of $r_i-1$ is the whole $i$-plane. The image of $t_m r_i t_m-1$ is therefore the plane $t_m(V_i)$, where $V_i$ is the $i$-plane. Its projection on slot $j$ is a single nonzero line, which $r_j$ moves. The two operations cannot commute.

## Exactly what survives a change of cubes

Assume $G$ is present and $L$ embeds. Write $E=\langle r_0,\ldots,r_4,z,z'\rangle$. Each of the five binary planes is a triangle of three nonzero vectors. A switch on three or five slots performs a very simple change to this partition into planes.

> Pick one axis in each selected triangle. Keep the selected axes. To each of the other two axes of a selected triangle add the sum of **all** the selected axes. Leave unselected triangles alone.

This is $t_m$ with $m$ the sum of the chosen axes. Let $E_m=t_m E t_m$. Then

$$
\boxed{E\cap E_m=\langle r_j\mid j\text{ is unselected}\rangle.}
$$

A three-cube move leaves exactly two independent turns, hence nine elements in the intersection. A five-cube move leaves only the identity. Retaining an axis is weaker than retaining the turn of its triangle.

**First remove the turns of the selected cubes.** In a selected slot $i$, the switch at the chosen axis commutes with $t_m$ and normalizes $E$. On $E$ it inverts just $r_i$. Therefore it preserves the intersection. If an element of the intersection has nonzero $i$-coordinate, comparing it with its conjugate puts $r_i$ itself in the intersection. This is impossible. As in the plane projection argument above, $t_m r_i t_m$ does not commute with $r_j$ for any other selected $j$.

**Then remove the two extra turns.** The unselected turns lie in both groups, so it remains to consider $w=z^a(z')^b$ in the intersection. As $t_m$ exchanges the two groups, $t_m w t_m$ also has zero coordinates on the selected cubes. Consequently it commutes with every axis switch there. Pick an axis switch $s$ in a selected slot different from the chosen axis. Then $w$ commutes with $s$ and with $t_m s t_m$. Since $s$ and $t_m$ braid, $w$ commutes with $t_m$ itself.

Conjugating by the individual axis switches shows that $w$ commutes with every switch on that support. If all five slots are present, take two such marks differing at exactly three slots. They pair oddly and their sum is a three-slot mark. In either case $w$ commutes with the special three-slot switch $t$ of the [three-cube calculation](#three-cubes-at-a-time), for some triple $i,j,k$.

Now $t$ commutes with $G$ and $B_i$. If $w$ is nontrivial, exchange $z,z'$ by $G$ if necessary to take $b\ne 0$. Thus $t$ commutes with

$$
B_i w B_i w^{-1}=(r_i z)^b .
$$

Conjugate by the axis at $i$ in the new special mark defining $t$, which fixes $t,z$ and inverts $r_i$. Comparing gives that $t$ commutes with $r_i$, impossible since $r_i$ moves its mark. This proves the formula.

### A drawing with 513 neighbors

There are $\binom53 3^3=270$ three-slot changes and $3^5=243$ five-slot changes. They give **513 different groups**. Here is how to recognize them without listing any group elements.

The only element of $L$ commuting with all fifteen axes is the identity. It fixes their vectors by conjugation and they span. Hence $E\cap L=\langle r_0,\ldots,r_4\rangle$. The five binary planes can be recovered from this intersection as the images of $h-1$ of rank two, since each active turn contributes rank two. Conversely any element of $L$ permuting the five planes normalizes $E$. Indeed, the axis switches and the swaps $d$ above generate all such permutations with all internal relabelings. Each $d$ sends the common turn to its inverse by reversing the axis order at the exchanged hubs. It commutes with $G$.

The changed set of planes tells us which original triangles were changed and which single axis was retained in each of them. The other two vectors in each changed triangle have support on all selected slots. Thus we can recover the switch. Using the [table count and stabilizer](BinaryTables.md#the-tables), the orbit of $E$ under $L$ has size

$$
\frac{104448\cdot12!}{6^5\cdot5!}=53\,616\,640.
$$

### What to try next

Only three-slot changes are needed to connect the drawings in this orbit. In fact the fifteen axes and one mark on each of $012,013,014$ generate all binary switches. Rotate the occupied axes freely. Two triples sharing two slots can agree at one shared slot and disagree at the other. Their sum is a new triple, obtained by conjugating one switch by the other. This gives all triples. Two triples meeting in one slot with different axes there then give a five-slot mark.

**What is now known.** [The 40-point drawing](Forty.md#what-comes-back-around-a-loop) gives the returns of the three active cubes. The [364-point model](Triple.md) realizes every such drawing on a triple. Moving between triples leads to [one remaining comparison](SixBeads.md#one-remaining-commutation).

**The original test.** Choose two three-slot marks $m,n$ with the same support, different at every slot. Then $t_m t_n t_m=t_{m+n}$, so three changes and a direct change reach the same drawing. Can one define the missing actions on this little diagram using the triangle labels alone? Any proposal must explain how to compare all seven directions, since only two are shared across each edge. Merely making the binary drawings agree cannot settle this.

### Checks and scope

Run `python3 -B five_solids.py` with Python 3.10 or later. For an independent test of the five words in the [earlier colored model](Anchor/README.md), install NumPy and run `python3 -B five_anchor.py`. The [transcript](five_solids.txt) covers all 920,808 colored positions. That action has no $G$. The common turn fixes 4,455 positions, so it differs from the fixed-point-free color shift in [the earlier problem](Anchor/Directions.md). The proofs here leave open an independent geometric construction of the full action. We make no priority claim.

## A smaller game with one tetrahedron

At each corner put a blank or an arrow to another corner. Two drawings interact if an odd number of corners carry two different nonblank arrows. This is the same binary pairing on four slots, giving the [255 nonzero marks](Chain.md#the-255-set) that occur in [the triangle count](OneIn256.md).

Start at any corner. Draw an arrow to another corner, then a second arrow from there, allowing a return. These nine drawings interact pairwise. Two different first moves disagree at the start and have no other shared source. Two equal first moves disagree at the second source.

Nine is best possible. The binary matrix of pairings has zeros down the diagonal and ones everywhere else, so its rank is at least the size of the family minus one. There are only eight binary dimensions.

Even the shape of a maximum family of **two-arrow** drawings is forced, up to renaming the directions at each corner. Its two-source sets intersect pairwise, so they form a star or a triangle. On the same two sources, any two drawings must differ at exactly one source. There are at most three such drawings, with one arrow fixed. Three use every direction at the other source, excluding any other support through that source. This rules out nine in a triangle. A full star must have three drawings per spoke and different fixed directions at the center. Relabel these center directions to point along their spokes and the nine walks reappear.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
