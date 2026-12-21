# All ten bead chains on one sheet

[The dodecahedron](SixFaces.md) · [How the boards overlap](BoardRoutes.md) · [The bead game](SixBeads.md) · [Exact group size](Derivative.md) · [Uniqueness check](bead_uniqueness.py) · [The next test](#what-the-next-switch-would-have-to-do)

**A local existence and uniqueness result, with a limit.** Use the same five cubes for all ten pairs. The ten numbers from the overlapping boards give one rule that works for all pairs, including all thirty chain reversals. One extra color suffices. Fix the seven-digit moves and the color rules for the axes and $G$. Even if every hub can permute its three colors arbitrarily at each row, the stated comparisons force this game up to relabeling. The next switch in the larger geometry cannot act on these particular states.

**Scope.** We construct a single action of the local moves. The uniqueness claim requires exact reversal and transport of the names of the switches. It does not deduce those requirements from incidence alone. In fact the [shared subgroup alone](SixBeads.md#one-remaining-commutation) cannot force the last commutation between the two full groups.

[Follow-up on the larger representation](TwoTriangles.md) · [Why the two ends must agree](TwoTriangles.md#why-the-two-ends-must-agree)

## The rule on paper

Draw a square. Write the cube names $0,4,1,3$ around it. Leave cube 2 aside. Mark opposite edges with the same sign.

~~~text
                  +
              0 ───── 4
              │       │
            − │   2   │ −
              │       │
              3 ───── 1
                  +
~~~

Write seven digits $x_0,x_1,x_2,x_3,x_4,u,v$, each $0,1,-1$. Calculate modulo three. Use nonzero rows satisfying

$$
q=\sum_i x_i^2+2uv=0.
$$

There are 728 rows. Give each an extra color $t$ with three possible values. These are the 2,184 positions of the game.

* **Axis $A_i(c)$.** Subtract $cx_i$ from the color. Negate $x_i$. Each cube has three axes, numbered $c=0,1,-1$ in [tetrahedral order](FiveSolids.md#from-cubes-to-letters).
* **Switch $G$.** Exchange $u$ and $v$.
* **Hub $B_i$.** Find the signed number $m_i$ of neighbors of $i$ in the square whose digits are nonzero. For example $m_0=x_4^2-x_3^2$, and $m_2=0$. Put $d=x_i+v$. Add $d$ to both $x_i$ and $u$, and add $d m_i$ to the color. Use the old values throughout.

The square is exactly the [table of ten board offsets](SixFaces.md#read-off-the-move). Its entries are $h_{04}=h_{13}=1$, $h_{03}=h_{14}=-1$, and zero elsewhere, with $h_{ij}=h_{ji}$. The rule is cubic because the square of a ternary digit tells us whether it is nonzero.

**Why an extra color helps.** Two different axes on the same cube flip the same digit. The color distinguishes them. We write products with the rightmost operation first. In fact $A_i(1)A_i(0)$ adds $x_i$ to the color, and pressing this turn and its hub twice adds $v$. Conjugate by $G$ to add $u$. All seven additions are independent because the permitted rows span the seven-space. For example, take the two unit rows at $u,v$ and the five rows with $x_i=u=v=1$ and the other digits zero.

### Which moves agree

Take any pair $i,j$ and any third cube $k$. At $i$ use the axis pairing $jk$ with the other two names. Use the corresponding axis at $j$. The following five involutions act as the consecutive interchanges of six places.

$$
A_i(p_i(jk)),\quad B_i,\quad G,\quad B_j,\quad A_j(p_j(ik)).
$$

Here $p_i(jk)$ is the axis number in the printed order. Reversing the chain and flipping the prescribed axes on the three unused cubes gives the genuine exchange of the two **cube names**. The answer is independent of $k$. The resulting permutations of cube names transport every hub and axis to its new name. In particular cycling the other three cubes commutes with both retained hubs, at every pair simultaneously.

There is also a full [six-bead group](SixBeads.md#changing-the-third-cube) at each pair. The permutations of the three unused cubes act on the shared group by exactly the stated conjugations, since they transport the axis names and fix the two hubs and $G$. They intersect the shared group trivially. A nonidentity permutation moves an unused axis to a different cube, while every shared move commutes with every such axis. This gives the semidirect product of order $58\,320\cdot6=349\,920$.

These are actions of the local groups, so the same move can have different pictures on the row and on the six beads. For instance the cycle of the three unused cubes acts by conjugation on the shared moves just as [subtracting one at both ends](SixBeads.md#changing-the-third-cube) does. We do not identify the 2,184 positions with 243 bead words.

## Proof of compatibility

Every base move preserves $q$. For the hub the change in $q$ is $2d(x_i+v)+d^2=0$. The next press has increment $-d$, so undoes the first one.

The hub commutes with the axes on all other cubes because they only change signs in $m_i$. Two hubs commute because changing $x_i$ changes $x_i^2$ by $vd_i$. The extra amount in the second color update is $h_{ij}v d_i d_j$ in either order.

For the braid with $G$, keep $m_i$ fixed and read $t-m_i(u+v)$ instead of $t$. Both moves leave this color fixed. Their base moves satisfy the braid by substitution. The same color change removes the hub correction for the braid with its own axis. In three repetitions of the axis followed by the hub, the successive inputs at that axis are $x_i,x_i+v,x_i+2v$. Their sum vanishes, as does the sum of the three increments to $u$. This proves the braid.

The remaining adjacent-swap rules follow immediately. The action of these five swaps on the four independent color additions $x_i,x_j,u,v$ is faithful by the [six-difference calculation](SixBeads.md#the-common-subgroup). Thus the shared group $3^4{:}S_6$ acts without collapsing at every pair.

### Why the square can move

To change the color origins at the five cubes, add $b_i$ to the three axis names at cube $i$. Write $b_*=\sum_i b_i$. This changes the offsets by

$$
h'_{ij}=h_{ij}+b_*-b_i-b_j\qquad (i\ne j).
$$

The corresponding change of the extra color is $t\mapsto t+\Phi_b$, where

$$
\Phi_b=-\sum_i b_i x_i-(u+v)\sum_i b_i x_i^2-b_*(u+v)(1+uv).
$$

It is linear in $b$. It is unchanged by $G$, and its change under a sign flip at $i$ is $-b_i x_i$. Under $B_i$ its change is

$$
d_i\sum_{j\ne i}(b_*-b_i-b_j)x_j^2.
$$

For the last identity use $\sum_j x_j^2=uv$ and the change $vd_i$ of $x_i^2$. In particular the change of $-(u+v)(1+uv)$ is $d_i(uv-x_i^2)$. These differences are exactly what the two rules for $h$ and $h'$ require.

Now permute the five cube names by $\rho$. Write $\epsilon$ for its sign. The new number of an axis formerly numbered $c$ at $i$ is $\epsilon c+b_{\rho i}$, since odd permutations reverse all five cyclic orders. First permute the five entries and multiply **all seven** digits by $\epsilon$, leaving the extra color untouched. This transports the coefficients to $\epsilon h_{ij}$ at the new names. Then use $\Phi_b$ at the new row to restore the numerical origins. The resulting operation preserves the game with its original square. These operations compose as permutations of the five names because $\Phi$ adds under successive shifts and is equivariant under simultaneous signed permutation of rows and offsets.

### Why a reversal is exactly the exchange of names

By the transport just proved it suffices to check $i,j,k=0,1,2$. The preferred axes there are numbered zero. Exchanging names 0 and 1 takes every axis number to its negative, so all five origin shifts vanish.

On the four active entries read consecutive bead differences as

$$
(x_0,\ x_0+v,\ u-v,\ x_1+v,\ x_1).
$$

The five switches give the ordinary swaps. Reversal therefore sends $(x_0,x_1,u,v)$ to $(-x_1,-x_0,-u,-v)$. The other three axis flips supply exactly the remaining minus signs.

**The color check needs no long word.** Here $m_0=-m_1$, and neither changes during the walk. Each time the second swap acts, its increment is the loss in the sum of the first two bead colors. The fourth swap measures the same loss for the first four. Over a reversal those losses are equal. Both are the original first two colors minus the original last two. No other swap affects the respective sum. The two signed contributions to the extra color therefore cancel.

This proves the exchange for every pair and every choice of third cube. The cube permutations really are words in the switches. The [companion calculation](Derivative.md) gives the order $20\,056\,328\,248\,320$ of the group on this small game, using finite checks.

## Why those four edges are forced

Keep the same rules but allow arbitrary coefficients $w_{ij}$ in $m_i=\sum_{j\ne i}w_{ij}x_j^2$. Start at the row with just $v=1$. Commuting hubs $i,j$ requires $w_{ij}=w_{ji}$ by comparing the second updates.

Fix three names $i,j,\ell$. Write $a=p_i(j\ell)$, $b=p_j(i\ell)$, $c=p_\ell(ij)$. Form the reversal on $i,j$ with third cube $\ell$, followed by the three spectator flips. It should exchange names $i,j$ and hence commute with $B_\ell$.

On the same starting row, compare the two orders. The entries in the table give the contributions to $t$. The hub $B_\ell$ itself contributes zero in either order.

| When $B_\ell$ is pressed | Two end axes in reversal | Two hubs in reversal | Spectator flips |
|---|---:|---:|---:|
| After the exchange | $-a-b$ | $-w_{ij}$ | $0$ |
| Before the exchange | $a+b$ | $w_{i\ell}+w_{j\ell}$ | $-c$ |

To check these entries, use the reversal word $12345\,1234\,123\,12\,1$ read left to right. The inputs $(x_i,x_j,u,v)$ are respectively $(0,0,0,1)$ and $(0,0,1,1)$. Equating totals gives

$$
w_{ij}+w_{i\ell}+w_{j\ell}=a+b+c=h_{mn},
$$

where $m,n$ are the other two dots. Thus **each triangle has the value of the opposite edge**. The original $h$ satisfies this rule by [balance at every dot](BoardRoutes.md#one-remaining-choice-of-three-values).

Subtract the two solutions. For any distinct $k,l$, put $f_i=(w-h)_{ik}-(w-h)_{il}$ on the other three dots. Subtracting triangle sums gives $f_i+f_j=0$ for every pair of the three dots. Hence every $f_i=0$. The difference is constant on all edges. Adding a common constant $c$ to the weights is just changing the extra color by $-c(u+v)(1+uv)$, as above.

So in this family, the board numbers are forced up to the choice of color names.

## What if a hub can shuffle its colors in any way?

Keep the base moves and the axis and $G$ rules. Allow a different permutation of the three colors for every hub at every row. We first show by hand that one can name the colors so that the hubs only add to them. The key observation is that a permutation commuting with a three-cycle is itself a power of that cycle.

1. If any other digit $x_j$ is nonzero, $B_i$ commutes with the turn at $j$. This turn adds the same nonzero $x_j$ before and after the hub. So the hub can only add to the color.
2. Suppose all five cube digits vanish. Call the four remaining rows poles. On a pole with $v=0$, the hub fixes the row. The zero axis there acts trivially, so the braid with that axis forces the hub to fix the color too.
3. At a pole with $v\ne0$, pressing $B_i$ or $B_j$ produces a nonzero cube digit. Compare the two orders of pressing both. The second press is even by step 1, so the first presses have the same parity. **All five hubs have one common sign at this pole.** If odd, reverse the color names there and at its partner under $G$. This preserves all axis and $G$ rules. It makes all five departures and hence all returns even.
4. If just $x_i$ is nonzero among the cube digits, then $uv=1$, so $u=v=\pm1$. If $x_i=v$, the hub goes to a pole, already covered. Otherwise it fixes the row. Compare it with a different hub $B_j$. The latter is even, and creates a second nonzero digit. The two orders therefore force $B_i$ even here too.

Even permutations of three colors are exactly the additions. This exhausts the cases. The [binary rank check](bead_square.py) independently leaves exactly the two choices of orientation at the pole pairs, out of 3,640 initial signs.

## Even arbitrary additive corrections give the same game

The rest of the uniqueness proof uses a finite calculation. For every hub allow **any function** of its input row to add to $t$. Allow the same freedom for pure adjacent slot swaps, which carry axes to the same numerical positions, transpose the corresponding entries, and negate $u,v$. These swaps are words, since a chain reversal followed by suitable flips on its two ends gives the pure swap. Explicitly, for third cube $k$ the two flips both have number $-p_i(jk)-p_j(ik)$, by the axis table. Thus the swaps too are additive. Require the braid, commutation, transport and reversal rules above. No polynomial degree is prescribed.

For clarity, the requirements are the involution, commutation and braid laws for the listed switches, the symmetric group laws for the pure swaps, the stated reversal formula, and conjugation of each hub to its namesake by every exchange of cube names. The [rank calculation](bead_uniqueness.py) records an unknown for every correction. A hub commutes with sign flips on the four other slots. Its unknown can therefore depend on those entries only through their zero patterns. The pure adjacent swaps intertwine the five zero-axis flips and commute with $G$, so their unknowns depend only on all five zero patterns and the unordered pair of last digits. Every word gives a linear expression in these unknowns since the base move is fixed.

On $q=0$, excluding the origin, the system has **982 unknowns and rank 920** over the three-element field. Its 62 degrees of freedom are accounted for as follows. Change $t$ by any function constant on the orbits of the five sign flips and $G$. There are 63 such orbits. Since the hubs and swaps connect these orbits, exactly the constant functions have no effect. Thus $63-1=62$ independent changes of color origin already give every solution. The [transcript](bead_uniqueness.txt) includes the connectivity check and a second calculation at $q=1$, using the axis color increment $+cx_i$ there.

## What the next switch would have to do

The very same set of positions **cannot** support the missing three-cube switch. The obstruction can be drawn with five dots.

Let $a=A_0(0)$, $b=A_0(1)$ and $B=B_0$. In the full drawing the three-cube switch $P$ on the preferred axes of $012$ commutes with $a$ and $B$, and braids with $b$. The last switch $G$ commutes with both axes and braids with $B$. Thus the following are four paths of three switches, with braids between neighbors and commuting ends.

~~~text
a — b — P        P — b — B        b — B — G        a — B — G
~~~

On each path the two adjacent products are conjugate, as for three consecutive interchanges of four objects. Interchanging the order of the two factors also gives a conjugate. So $ba$ and $Ba$ must have the same number of fixed positions.

But $ba$ fixes exactly the positions with $x_0=0$. The base action of $Ba$ forces **both** $x_0=0$ and $v=0$ at a fixed position. For the printed rule both conditions suffice, giving **780 versus 294** fixed positions. Even without counting, the row with just $v=1$ distinguishes the sets, one strictly inside the other. This excludes even changing the hub color functions arbitrarily while the base actions and axis rules stay fixed.

**Could we put two different games together?** In the [second-row model](Derivative.md), $ba$ fixes nothing and $Ba$ has a fixed position. The discrepancy runs in the opposite direction. But even a union of any positive number of copies of the two games fails, allowing $P$ to move between copies.

Look only at positions fixed by the spectator turn $A_3(1)A_3(0)$. All five operations $a,b,B,G,P$ commute with this turn, since the [three-cube switch](Triple.md#the-binary-dictionary) uses only $012$. Hence the same conjugacy argument works on this smaller set. The turn translates the bottom row in the second game, leaving no positions. In the first it picks out $x_3=0$. The counts per copy are now **240 versus 78**, still different. A union containing only second-row games fails by its original counts.

Here is the small count. With $x_0=x_3=0$, the three remaining cube digits have either zero or three nonzero entries in nine cases, and one or two in eighteen. There are five choices of $u,v$ when $uv=0$ and two for each other value. After removing the zero row and allowing three colors this gives $3(9\cdot5+18\cdot2-1)=240$. Requiring $v=0$ gives $3(9\cdot3-1)=78$.

These tests rule out particular permutation actions. They leave open extending the abstract local group on different objects. The [separate character test](BeadSignTest.md) addresses a much larger candidate.

## Why keep an extra color at all?

One tempting alternative is to stay on the original [81 words of total one](SixFaces.md#recover-the-six-beads-without-starting-with-the-solid). Require the hubs of a triple to act as the three disjoint bead interchanges $AF,CE,BD$, and allow $G$ to be **any permutation** of the words preserving the family of ten equal-sum tests. This proposal fails even if $G$ can permute the tests.

Up to adding a constant, the words have three forms. Count the divisions of six beads into two triples with the same sum.

| Nonzero entries | Words | Tests passed |
|---|---:|---:|
| $1$ | 6 | 0 |
| $-1,-1$ | 15 | 6 |
| $1,1,-1$ | 60 | 3 |

For the 15 marked pairs the four missed tests put the two beads on the same side. Pairs sharing a bead miss one common test, the cut isolating their union. Disjoint pairs miss two common tests. Thus any allowed permutation acts on the 15 pairs preserving incidence. It must permute the six stars of five pairs through one bead, since a pairwise intersecting family without a common bead has size at most three. The pairs themselves are recovered by intersecting stars.

Consequently $G$ acts on the 15 pairs through a permutation of six beads. The required braid with each hub would make its image conjugate to a transposition. A transposition equal to a hub misses the other two, and any other transposition can meet at most two of the three disjoint pairs. Distinct disjoint transpositions cannot braid. This explains why keeping the ten tests as an invariant family on this slice is too restrictive.

## Relation to the literature

Masaaki Kitazume's [Some Non-split Extensions of the Orthogonal Group Ω(7, 3)](https://doi.org/10.1006/jabr.1999.8084), *Journal of Algebra* 224 (2000), 59–76, describes an explicit nonsplit extension of this shape in the Fischer group. The point of the present calculation is the formula from the four marked edges, its uniqueness within the specified action, and the obstruction to adding the next switch. We make no priority claim for the group or identification of these particular generators with the earlier construction.

For replay, keep the two Python files together. Run `python3 -B bead_square.py` and `python3 -B bead_uniqueness.py` with Python 3.10 or later. Both use only the standard library.

[Direct check of the moves and the forcing test](bead_square.py) · [Output](bead_square.txt) · [Full rank check](bead_uniqueness.py) · [Output](bead_uniqueness.txt)

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
