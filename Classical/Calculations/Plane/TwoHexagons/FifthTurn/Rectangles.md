# The last two inputs, when all six shared signs are positive

[Overview](Cancellation.md) · [Definitions](FromThreeStrings.md) · [The interior rectangles](Wedge.md) · [Local checks](Rectangles.py) · [Output](Rectangles.txt)

**The idea.** A row move and a column move commute on a board when each acts on its own coordinate. Here the board has holes. The key is to give each occupied square four labels. Split their space into the constant vector and the three directions with two pluses and two minuses. On the latter, a missing corner forces cancellation. For the constant vectors, extra positions along the boundary complete the squares. The boundary calculation also explains why the signs on the symmetric matrices matter.

Use the [physical line names](DoublyOdd.md#the-four-readings-to-keep) with $A=584$ exclusive to the origin and $B=2320$ exclusive to its neighbor. The common line is $n=1$. This convention for $A,B$ is the reverse of the one in [EightCards](EightCards.md). The unchanged six bits $k$ are zero throughout. Let $H$ be the binary four-space of even subsets of each triple, paired by the ordinary binary dot product. It is nondegenerate. Write $\bar a$ for the part of a mask on the two triples, complementing each odd triple to make it even.

Use normalized sums and differences, always in the order bit zero, bit one. The two frames are related by the [six-bit change of coordinates](FromThreeStrings.md#the-same-change-on-all-three-families). The eight cards missing both triples are called white. In either frame index the other sixteen cards by $r=\bar c\in H$. Change the sign of such a card $c$ by $(-1)^{c\cdot A}$ in the first frame and $(-1)^{c\cdot B}$ in the second. In this basis the card overlap on the sixteen is simply

$$
F_{rs}=\tfrac14(-1)^{r\cdot s}.
$$

On the white cards the overlap is $R_8=I-J/4$ with $J$ all ones. The [checks](Rectangles.py) verify all the following label identifications and single-switch entries directly from the formulas. They do not compare the two orders.

## A square with a white card

This covers $(24,0)$ and the other short labels with one odd and one zero reading. A short odd at $V$ has reading $x+A+iB$, where $x\in H$, with white card $c$ in this case. Its other reading is zero. There it names the edge joining $c$ to the board card $d$ with $\bar d=x$. In the second frame its second mask is

$$
c+d+(i+d\cdot B)(n+B).
$$

All these short translations have positive sign. Thus $V$ exchanges the two shorts indexed by $i$ with their two tensor partners, with positive sign. The other switch $W$ fixes the sum over $i$ and exchanges the difference with **minus** the symmetric unit on $c,d$ in the new card signs. Indeed the bit $d\cdot B$ reverses the order of the two labels exactly when the card sign changes. The unit here has two equal entries of magnitude $1/\sqrt2$. Interchange frames for the other 256 shorts.

Use the paired tensor bases $u_{\alpha\beta},v_{\alpha\beta}$ of [DoublyOdd](DoublyOdd.md#four-copies-of-the-same-transform) with $s=\chi=0$. In the first frame $\alpha$ specifies the parity at $V$ and $\beta$ selects sum or difference over $i$. The roles reverse in the second frame. The change on each of the four spaces is $F\otimes R_8$, by summing the two binary characters. Both switches fix their even tensor inputs here. Consequently the short sums and their partners form exchanges with the other switch acting identically. On the differences the square is

~~~text
       tensor (11)  ─── V ───  first short difference
            │                            │
            W                            W
            │                            │
      second short  ─── V ───  negative symmetric unit
       difference
~~~

The top left bases have overlap $F\otimes R_8$. At bottom right the mixed symmetric units have the identical overlap, because the white and board factors are orthogonal and only one matching of the endpoints contributes. The two minus signs agree. The matrices $F$ and $R_8$ are symmetric, so the reversed frame order at the bottom makes no difference. The square commutes. This is the first place where the signs connecting the two families must agree.

## A board of 105 occupied squares

The remaining 2,160 shorts have either two nonzero even readings or one such reading and one zero. The two frames give a row and column. The interior has readings

$$
x+iB,\qquad y+jA,\qquad x,y\in H\setminus\{0\},\quad x\cdot y=0 .
$$

There are 15 rows and seven occupied columns per row. Each choice of the two bits $i,j$ gives four short labels at $(x,y)$. We call those four a cell. All have positive translation sign. This accounts for $105\cdot4\cdot4=1,680$ labels including $(16,8)$. For each cell split off its normalized sum $C_{ij}(x,y)$. The [four-point proof](Wedge.md) deals with the three perpendicular directions in every cell. We give the calculation on the sums and boundary here.

For fixed $x,i$, the boundary at column zero contains eight shorts. Use the matching $r\leftrightarrow r+x$ on the sixteen board cards in the second frame. Each edge occurs once. With endpoints $c,d$ the zero-reading label has second mask

$$
c+d+\big(i+(c+d)\cdot B\big)(n+B).
$$

Write $b_i(r)$ for this short, indexed by $r$ modulo $x$. Thus $W$ fixes its sum over $i$ and exchanges the difference with minus the symmetric unit in the changed signs. Define a boundary basis for $y\perp x$, including zero, by

$$
B_i(x,y)=\tfrac1{\sqrt8}\sum_{r\bmod x}(-1)^{y\cdot r} b_i(r).
$$

Write $D_j(x,y)$ for the analogous boundary along row zero, exchanging frames. These two boundaries account for $2\cdot15\cdot2\cdot8=480$ shorts. The symbol $B_i$ denotes a vector, distinct from the triple $B$.

### A single row

In the matrix of $8V$ for fixed $x,i$, the local tests give the following.

* All entries between two boundary positions are $+1$.
* From a boundary position $r$ to any one of the four labels in cell $(x,y,i,j)$ the entry is $(-1)^{j+y\cdot r}$.
* Between cells with the same $y$ all entries are $+1$. To a different $y$ each row sums to zero on the four labels.

Summing these entries shows that $V$ fixes $B_i(x,0)$. For each $y\ne0$ it fixes the sum of $C_{ij}$ over $j$ and exchanges their difference with $B_i(x,y)$. For example the coefficient from $B_i(x,y)$ to the normalized cell sum at $y$ is $(-1)^j/\sqrt2$, by summing eight matching signs and four equal entries. At other columns the character sum is zero. The column calculation for $W$ interchanges $x,i$ and $y,j$ and uses $D_j$.

### Where the boundaries meet

In the second card frame define a symmetric unit matrix of norm one by putting $(-1)^{y\cdot r}/4$ at $(r,r+x)$ for every $r\in H$, and zero elsewhere. Call it $Z_{xy}$. Symmetry follows from $x\cdot y=0$. Conjugating by $F$ gives the same formula with $x,y$ exchanged. Indeed summing over $r$ forces the other two indices to differ by $y$, and the remaining sign is the character of $x$. These $16+15\cdot8=136$ matrices are an orthonormal basis of the symmetric matrices on the board.

For nonzero $x,y$, write $+$ for sum and $-$ for difference in either bit. Thus $C_{-+}$ is the difference over $i$ of the sums over $j$. The vector $C_{++}$ is fixed. The pairs $C_{+-}, B_+$ and $C_{-+}, D_+$ are exchanged by one switch while fixed by the other. The last four vectors form the square

~~~text
           C₋₋  ─── V ───  B₋
            │               │
            W               W
            │               │
           D₋   ─── V ─── −Zₓᵧ
~~~

In particular the same minus sign occurs at the two meetings with the symmetric space. When $x\ne0,y=0$, the two $B_i$ are fixed by $V$, as is $Z_{x0}$ because it is diagonal in the first frame. The case $x=0,y\ne0$ is symmetric. The scalar matrix $Z_{00}$ is fixed by both. This proves commutation on the sums and both boundaries.

Together with the earlier 120 shorts on [eight cards](EightCards.md) and the 512 [doubly odd](DoublyOdd.md) shorts at this reading, these arguments cover all 3,304 shorts with $k=0$.

## Why the boundary entries have these signs

Here is a shorter way to check the label formulas used above. In the [wedge coordinates](Wedge.md#two-local-facts), put $g=A+G=72$ and $g'=B+\tau^{-1}G=272$, where $G$ is the marked vertical. Use a prime for the other deck. The board card at $r$ is

$$
c_r=r+B+(g\cdot r)(A+n)+\phi(r).
$$

This clears the marked bit. With $p'$ the polar form of $\phi'$, the offset satisfies

$$
t(x+iB+eA)=\phi'(x)+in+(1+e)\big(\phi'(0)+p'(g,x)\big).
$$

Both sides are quadratic in the six changed bits. To verify the formula it suffices to check the empty mask, the six single lines, and their fifteen pairs in each frame. The [replay](Rectangles.py) does this and also checks the resulting entries directly.

**Mixed edges.** When $e=1$, a white card $c$ gives second mask $c+\phi'(x)+in$ since the reading misses the support of both $c$ and the offset. Exchanging the changed bits makes this the zero label on $c,c'_x$ with bit $i+g'\cdot x$. When $e=0$ the tensor signs on white cards are positive by the same disjointness.

**Board edges.** Take $e=0$, $x\ne0$. Inside the octad $x\cdot s=1+i$, the opposite edge $c'_r,c'_{r+x}$ with bit $i+g'\cdot x$ gives the label of the empty subset if $r+g\in\langle x\rangle$. Otherwise it gives an affine plane $E$ cut out by prescribing $(r+g)\cdot s$. To see this, the opposite zero label has changed bits $x+iB$ and its unchanged bits differ from the row offset by $p'(x,r+g)$. This is the sum of the four cards on $E$, since the direction plane is $\langle x,r+g\rangle^\perp$ and the two polar maps interchange perpendicular planes. The two choices of cut are complementary.

All boundary-to-boundary signs are positive, since these planes modulo complement form a subspace with $q=0$, where $q(F)=|F|/2\bmod 2$. At an interior target $y+jA$ the even subset $F$ has sum of indices $y$ and $q(F)=j+g\cdot y$. Thus

$$
q(E+F)=q(F)+|E\cap F|=j+g\cdot y+(r+g)\cdot y=j+r\cdot y\pmod2.
$$

This gives the claimed character, also for empty $E$ since then $(r+g)\cdot y=0$. For the constant entries between cells with the same $y$, the difference of their even subsets has index sum zero. It is empty or a plane modulo complement by the [plane description](Wedge.md#the-four-labels-at-a-point-in-a-plane).

[Local transcript](Rectangles.txt) · [Reproduce the whole argument](Cancellation.md#replay)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
