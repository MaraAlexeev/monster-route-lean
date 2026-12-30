# Six blocks, eight rows, and eight columns

[Calculation](Sixteen.py) · [Output](Sixteen.txt)

**One old mark suffices as a starting point.** For any given return fixing the common space pointwise, we can use exactly 49,152 images of that mark to test whether the return acts by a common sign on the 49,152 old odd directions. Fewer fixed input pairs do not suffice, even when testing every return of the form $TgTr$. The geometric part fits in an eight-by-eight grid. The [short return argument](ShortReturns.md) specifies which routes to compare.

Start with the setting of *Why the same 24 coordinates occur again*. On each of the 768 pieces of the drawing, take an orthonormal basis of 64 directions. This alone permits independent sign changes on every basis vector. **Add one vector for each row and each column of the grid.** All signs must now agree. One can even exchange these 16 new vectors for 16 of the original ones.

## The partner rule

Let $F$ be any orthogonal map fixing the common space $U$ pointwise. Write $x=a+b$ with $a$ a unit vector of $U$ and $b$ a unit vector of the old odd space $W_0$. Its partner is $hx=a-b$. Compare $Fx$ with $x$ and with $hx$, requiring inner product below one whenever the points are distinct. The readings sum to two. Thus the partner test is equivalent to $Fb=\pm b$ even if we did not know $F$ preserved $W_0$.

Two nonperpendicular vectors passing this test have the same sign. We need a spanning set connected by nonperpendicularities.

## One mark produces a rectangle

Use the usual common turn $T$ on the octad $1,\ldots,8$. Start with the positive mark on the row of eight plus signs. Turning it once gives the positive added point by the formula in *One extra mark supplies the other two drawings*. Its images by the ordinary switches give 64 choices whose signs on the 64 octad rows form the character table of even subsets modulo complement, up to whole-row signs. Indeed, a codeword meeting the octad in $s$ gives the sign $(-1)^{|s|/2+|s\cap t|}$ at row $t$. Choose one such switch per even subset modulo complement. All even restrictions occur, and the pairing on even subsets modulo complement is nonsingular.

Use the partition $P$ whose blocks, in order, are

    1  2  3 10      6 15 18 24      5 13 20 23
    8 14 17 21      4  9 11 12      7 16 19 22.

Apply its row move distinguished by the first block. The 56 edge rays remain even. The 64 octad rows become odd. The odd parts of our 64 points therefore form an orthonormal basis on their support. The entry magnitudes are $1/8$, and arbitrary old lift signs merely reverse columns. The common parts have squared norm $(8+56)/64=1$.

Index each odd ray by its exceptional position $j$ and a label $d$ in the binary Golay code modulo complement $D$, using $(-1)^d(\mathbf1-4e_j)$. Let $L(P)$ be the space of **even unions of blocks of $P$, modulo complement**. It has dimension four.

The odd support has the form

$$
P_1\times(d_0+L(P)).
$$

Here is why. Choose a representative of the input ray with a majority of plus signs on the first three positions. If all three are positive, the exceptional position is 10. Otherwise it is the lone minus. After expressing the output as $(-1)^d(\mathbf1-4e_j)$, the bits on the first block are either just 10 or its complement there. Choose the representative of $d$ with just 10 on that block. On each other block, subtracting the half-sum leaves one sign at its unique original position and the opposite sign at the other three. Varying the input therefore changes $d$ by whole blocks outside the first. The number of changed blocks is even since $d$ is a codeword and a single block is not. There are exactly 16 possibilities for each exceptional position and 64 distinct outputs. This proves the support formula.

A code negation translates $d$ by any element of $D$. Code permutations can send the first tetrad to any other tetrad and then carry along its unique partition. Thus one starting mark, one turn, and ordinary moves give such a basis on every rectangle of this kind. We use here the elementary permutation and switch results of *One exchange forces the commutators of the switches* and *Why the 24 positions have to move like the original coordinates*. No action on the unmarked spaces is used.

## The grid

Take $Q=\pi P$ and $R=\pi^2P$ using the ordinary coordinate permutation

    π = (1 6 21 14 4 13 7 3 22 16 18 2 9 8 20 17 11 15 5 23 19 12 24).

Use $L=L(P)$, $A=L(Q)$, and $B=L(R)$. The only small binary calculation is

$$
\dim(L+A)=\dim(L+B)=8,\qquad \dim(L+A+B)=11.
$$

For a hand check, each list uses the unions of its first block with blocks 2 through 5. Complement any union containing 1, then eliminate by the least occupied position. In the order $P,Q,R$ the pivots are $4,5,6,7$ then $3,9,10,13$ then a zero row and $11,17,2$. The second pair dimension follows also by checking that no union of two blocks of $P$ is a union of two blocks of $R$. These are the only nonzero classes in either space, represented by their weight-eight members.

There are 128 labels $c$ in $D/L$. The images of $A$ and $B$ each have 16 elements and sum to this entire quotient. Draw their cosets as eight rows and eight columns. Each cell holds two labels because their intersection has size two.

The original 768 rectangles are indexed by $(i,c)$ for $1\le i\le6$ and $c\in D/L$. Each is $P_i\times c$, where $c$ denotes a coset of size 16 in $D$. Test the 64 basis vectors of each rectangle using the corresponding marked points.

Now take the two blocks in this table. The numbers count intersections with successive blocks of $P$.

| Block | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $Q_1=\{6,9,10,22\}$ | 1 | 1 | 0 | 0 | 1 | 1 |
| $R_2=\{6,9,14,23\}$ | 0 | 1 | 1 | 1 | 1 | 0 |

For each row choose any $d\in D$ projecting into it. Test just one point supported in its odd part on $Q_1\times(d+A)$. Do the same for each column with $R_2\times(d+B)$. Each of the 16 new odd vectors meets 64 original rectangles in **exactly one entry each**. This follows from the table and the injectivity of the projections of $A$ and $B$. Its inner product with every original basis vector on each touched rectangle is therefore $\pm1/64$, regardless of signs.

Every row and column meet on the rectangles of blocks 2 and 5 in their shared cell. Their two vectors agree in sign since both have nonzero inner product with a vector of the same rectangle. The table covers all six blocks. Thus all vectors have one sign and $F|_{W_0}=\pm I$.

## Why sixteen is optimal for this tiling

Keep the orthonormal bases of the 768 original rectangles. Add points of the same mixed type, allowing any legal partition. There are 128 coset labels $c$ of the original tiling, each with six rectangles $(i,c)$. If a label is touched by only one added point, that point can touch at most four of its six rectangles, since its exceptional positions form one tetrad. An untouched rectangle is orthogonal to all the added odd parts and to all the other original rectangles. Its sign can vary independently. Every label must therefore be touched at least twice. Each new point has just 16 possible code labels and so touches at most 16 of the original coset labels. At least $2\cdot128/16=16$ added points are necessary.

This argument applies only when keeping the original tiling and adding mixed points of this form. Exchanging vectors instead of adding them reduces the total number of test points.

There is a useful lower bound even without that tiling. Each mixed drawing covers 64 coordinate directions. The supports of the chosen drawings must cover all 49,152 directions and be connected by intersections, or independent signs remain possible. In a connected ordering each drawing after the first adds at most 63 directions. Thus $1+63N\ge 49{,}152$, requiring at least **781 drawings**. This construction uses 784. We have not settled the minimum between those bounds.

## The sharp count and its limit

Each row has a rectangle in block 1 touched by no other new vector. Each column has one in block 3. Choose one such rectangle per row and column. Delete one old basis vector in each of these 16 rectangles. None of the connections is lost. Project the new vectors onto the span of the deleted ones. The matrix is diagonal with nonzero diagonal, so the 49,152 vectors still span.

No smaller list of this form can certify the same conclusion for an arbitrary $F$. Reflecting in an untested perpendicular direction of $W_0$ fixes all tested points and is nonscalar on $W_0$. This lower bound counts partner pairs for a single unrestricted orthogonal map fixing $U$. A stronger statement holds for the original return rule too.

## Sharp even for all two-turn returns

Suppose we test every $F=TgTr$ fixing $U$ pointwise, with $g,r$ ordinary words, always on the same list of pairs $a\pm b$. The list suffices **if and only if** the $b$ vectors span $W_0$ and their graph of nonzero inner products is connected.

For necessity, if either property fails, choose a nonscalar orthogonal $J$ on $W_0$ preserving every tested line. A reflection in an unused direction works in the nonspanning case. For a disconnected graph reverse one component's span, fixing its orthogonal complement.

Start with the reference construction and let $C$ act as $T^{-1}JT$ on $W_2$, fixing the rest. Replace every ordinary row lift $s$ by $CsC^{-1}$, keeping the same turn. Since $C$ commutes with $h,z$, this conjugates the entire ordinary group. Its old actions, coordinate tests, and word relations are unchanged.

The returns to be tested are unchanged as a list of words. Indeed, $TgTr$ fixes $U$ only if $r$ and $g$ both preserve $U$, a condition determined by their old actions. To see this, $Tr(U)$ must lie in the old space because $g$ preserves it, so $r(U)$ cannot have an old odd component. The pointwise condition can then be read on $U$.

In a tested reference return $r$ preserves $W_0$ and $g$ takes $W_1$ onto $W_2$, since $F$ acts on $W_0$ by one sign. Thus on an input in $W_0$ the only surviving change is $C$ just before the last turn. The new return acts as

$$
(TCT^{-1})F|_{W_0}=\pm J.
$$

Every tested pair passes. Yet this map is nonscalar and cannot pass the connected basis above. At least one tested word exists, namely the mirror return. This gives a lower bound on the number of distinct input pairs for this particular form of comparison. It gives no lower bound on other types of geometric rule.

## Keeping one starting mark

Equivalently, transport the two comparisons back to the initial mark $x_0$. If $x=S T x_0$ with $S$ an ordinary word, test $x_0$ against

$$
T^{-1} S^{-1} h^i F S T x_0,\qquad i=0,1.
$$

Only one mark is needed in that formulation, at the cost of more words. The argument does not assume a bound on every pair in the full orbit. It gives a prescribed list of comparisons and leaves open why a smaller local rule should enforce them.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
