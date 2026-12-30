# Which signs are forced?

[The construction](FromThreeStrings.md) · [The two drawings](TwoDrawings.md) · [Commutation](Cancellation.md) · [Sign count](Joint.md) · [Counterexample](Forward.md#a-sign-the-six-lines-cannot-choose-alone)

**Rule.** Compare the two ways to go from one short label to another. Whenever one way uses only fixed entries and the other uses two exchanges with nonzero overlap, the two exchanges must keep or reverse their signs together. The geometry tells us which overlaps are nonzero.

Here is a relative uniqueness theorem. Fix the labels, affine action, and all formulas in the [three-string construction](FromThreeStrings.md) except the signs of two kinds of exchange at the origin.

* Independently for each of the 49,152 odd short labels, allow a sign change in its exchange with a tensor vector.
* Independently for each of the 276 unordered card pairs at reading zero, allow a sign change in the exchange of the short difference with its symmetric off-diagonal unit.

Change both directions of an exchange together. Keep the point invariant under the prescribed stabilizer $H$, and transport it by the specified affine action. Suppose neighboring points commute. **All the signs then agree with the prescribed ones up to simultaneous changes of basis.** We will give those basis changes explicitly. In particular one cannot reverse just the 23 attachments at the blank, as in the [counterexample](Forward.md#a-sign-the-six-lines-cannot-choose-alone).

We compare two commuting solutions. One may be the prescribed solution, whose existence uses the [computer-assisted proof](Cancellation.md). Color each exchange by the ratio of its signs in the two solutions, $+1$ or $-1$. All comparisons below use only products of these colors. The argument proves uniqueness in this family. It does not prove existence or allow arbitrary changes to the 64-by-64 kernels, the card action, or the even tensor signs.

## The picture at one point

Fix a point $v$ and choose any of the eight others, $w$. Use the physical line names in both frames. Six lines change status, the three through each point missing the other. Write $K_w$ for the six unchanged lines, consisting of the common join $n$ and the five lines missing both points. For a short label $x$ write $k$ for the restriction of its first mask to $K_w$, the same in both frames.

At $v$ color eight of the 24 cards white. These are the avoiding cards $O_w$ in the coordinates for this pair. When changing the marked line, carry the card names by the bracket rule. Their description before brackets is simple.

* Take the blank and the five single lines missing both points.
* Add the parallel class of $n$ and the pencil at the third point of $n$.

The other sixteen cards form the board in the [first drawing](TwoDrawings.md#first-drawing--mark-the-common-line). Translation between frames has no entries between white and board cards. Within each part every entry is nonzero.

For two distinct neighbors $w,z$, exactly four cards are white for both. If the three points are collinear, the common cards are the blank, the two parallel lines missing all three points, and the parallel class. Otherwise they are the blank and the three lines missing the triangle. Hence all four combinations of white and board occur.

For an odd short at $v$ with first mask $a$ and card $c$, its parity at $w$ is

$$
q_w(k)+[c\notin O_w],\qquad
q_w(k)=\tfrac12\#\{i\in O_w:k\cdot i=1\}\pmod2.
$$

Use the common unmarked representatives above for the dot product. See [the two odd readings](DoublyOdd.md). Here is a quick check. Work in the horizontal frame used there, and let $B$ be the exclusive triple at $w$. The other parity is $a_n+t(a)\cdot B+c\cdot B$, where the last term is the board indicator. Each pair of unmarked lines occurs in four of the 24 cards, and the marked line never occurs, by the card list. Thus the total pair term over all cards is zero modulo two. The board contribution to $t(a)\cdot B$ equals the white contribution. Each unchanged line occurs twice on the white cards, so that contribution is

$$
\sum_{i\in O_w}\binom{|k\cap i|}{2}
=|k|-q_w(k)\pmod2.
$$

Indeed $\binom r2\equiv\lfloor r/2\rfloor$ modulo two. The linear term from the three lines in $B$ is zero and each of the five missing lines contributes one when selected, by the remainder rule. This gives $|k|-a_n$, as required. Transport the horizontal calculation by $H$ to treat the other choices of join.

## Compare the paths

Write $V,W$ for the two point switches. Use self-adjointness to compare the same scalar in two orders,

$$
\langle xV,yW\rangle=\langle xW,yV\rangle.
$$

Here $x,y$ are short labels. Signed relabeling between frames cancels from the ratios. The three families of coordinates are perpendicular. A tensor overlap between two frames is nonzero exactly when $k$ agrees and the two cards belong to corresponding parts, since the remaining six bits have a Fourier matrix with no zeros.

### 1. The first odd signs

Take $k\ne0$. Let $x$ be odd at $v$ and even at $w$, and $y$ the reverse, both with that $k$. Each reading that is even is nonzero, so the right side involves only the fixed short kernels. The left side is a nonzero tensor overlap. Indeed the parity formula selects the same part in both frames, white if $q_w(k)=0$, board otherwise. Thus the colors at $v$ for every such $x$ and at $w$ for every such $y$ agree. Call this color $f_w(k)$.

**One bit at a time.** Pick a second neighbor $z$. Any nonzero $k$ on $K_w$ and nonzero $l$ on $K_z$ agreeing on their intersection extend to a first mask odd at $v$, since they prescribe at most two of the four lines through $v$. Choose a card with the two memberships that make the label even at $w$ and $z$. All four combinations occur. The same exchange now gives $f_w(k)=f_z(l)$.

To change just one bit of $k$, choose $z$ so that this line changes status from $v$ to $z$. The two settings then agree on $K_w\cap K_z$. Extend that common restriction to a nonzero $l$ by marking one line in $K_z\setminus K_w$. Therefore changing the bit preserves the color whenever neither setting is empty. All nonempty sets connect by adding lines until full. This proves a single color for every $w,k\ne0$, common to all origins by affine transport. If necessary negate the entire tensor summand to normalize it to $+1$.

### 2. The first symmetric signs

Use the horizontal pair in [the eight-card proof](EightCards.md). For an edge $i$ of the 24 cards at $v$, take $x$ to be its second zero-reading short, the one with $M$ added. Take $y$ similarly for an edge $j$ at $w$. Suppose both edges have two white ends or both have two board ends. Then the opposite readings are even and nonzero. Evenness follows by adding the board indicators of the two ends. Nonvanishing follows because the marked bit of $M$ is present, absent from every bracketed card, and among the six changed bits in this horizontal comparison.

The right side therefore has fixed entries. In the left side the short contribution is fixed. The symmetric contribution is a nonzero constant times the two colors whenever the off-diagonal units overlap. For edges $ab,cd$ the overlap up to normalization is

$$
R_{ac}R_{bd}+R_{ad}R_{bc}.
$$

* On white edges this is $5/8,-1/8,1/8$ for equal, incident, and disjoint edges after relabeling. Hence all white-edge colors agree.
* On board edges the two terms have the same sign exactly when the row difference is perpendicular to the column difference in the binary four-space of the board. This follows by multiplying the four signs in the rectangle. Given any two row differences, some nonzero column difference is perpendicular to both, since two linear conditions leave at least two dimensions. Every such difference occurs. Thus all board-edge colors agree.

Transport these equalities by $H$ to each neighbor. At $v$ the white edges for any two neighbors overlap, as do the board edges, and two cards white for one and on the board for the other identify the two colors. A pair is left out only when its ends have complementary white memberships for all eight choices of neighbor. The number of white memberships is eight for the blank, five for a singleton, two for a parallel class, one for a pencil, and zero for a partition. Thus only the three **blank–partition pairs** remain. Negating the entire symmetric summand if necessary normalizes the other 273 attachments to $+1$.

### 3. Where the two kinds of sign meet

Now take $k=0$. The shorts odd at $v$ and even at $w$ are **exactly** the two zero-reading shorts at $w$ on each mixed edge, meaning one white and one board end. Indeed each such short has odd opposite parity by the board indicator, and there are $2\cdot8\cdot16=256$ of them. The parity formula at $v$ counts the same number, 32 odd choices on the six changed bits and eight white cards.

Choose $x$ of this kind and $y$ of the reverse kind. The left side is a nonzero tensor overlap. The right side has no short contribution, since each mixed pair of zero shorts is odd in the other frame. Its symmetric overlap is nonzero, with just one of the two terms in the rectangle surviving. Thus the product of the odd and zero colors at $x$ equals the corresponding product at $y$. All such products coincide.

One ordinary example fixes their value. In the [line numbering](FromThreeStrings.md#one-coefficient-selects-the-sign) use $x=d(8,2)$, the line $Q$ and the card $m$. In the other frame it is the zero short on the singleton pair $2,32$, whose attachment is normalized. At the point $z=Q\cap m$ it is even, with nonempty unchanged reading $Q$: the join occurs on two white cards and $m$ is on the board. Thus its odd color is normalized by step 1. The product is $+1$. Consequently the odd and zero colors on every such label agree.

### 4. Where both readings are odd

Fix any $k$, including zero. Take $x$ and $y$ both odd at both points with that $k$. Each side is a nonzero tensor overlap, using the part opposite to the even choice in step 1. Thus the ratio of the two odd colors for $x$ equals the ratio for $y$.

For a witness $y$, choose a third point $z$, and an odd first mask extending $k$ at $v$. Select the card making the label odd at $w$ and even at $z$. Again all four combinations occur. If the reading at $z$ is nonzero, both odd colors on this witness are normalized by step 1, since step 3 rules out an empty unchanged reading in either comparison with $z$. If it is zero, both equal the same attachment color by step 3. Thus the ratio is one for every $x$.

## The remaining freedom

After normalization, any short with a nonzero even reading has all its odd colors fixed. A zero reading on a regular edge also fixes every odd color by step 3. At an exceptional blank–partition edge, both shorts are odd at all eight other points, since the edge is mixed for every neighbor. Their colors there equal the same attachment color.

For each exceptional edge of color $-1$, negate both its short vectors. Do this simultaneously at every point, with the transported colors. Each such label has just one zero reading, so the prescription is unambiguous. For labels odd at all nine points, negate precisely those whose common color is $-1$. These choices are constant on affine orbits, by construction. They are diagonal changes on short coordinates, commute with the line and star signs there, preserve the prescribed affine actions, and affect no nonzero even kernel. Negating both zero shorts together preserves their fixed sum line and changes the attachment sign. These basis changes remove exactly the remaining differences. Conversely each of these changes preserves commutation by conjugation.

The argument isolates the assumptions. It fixes two exchange families up to coordinates once commutation and affine transport are required. The six changed lines alone still admit incompatible local choices.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
