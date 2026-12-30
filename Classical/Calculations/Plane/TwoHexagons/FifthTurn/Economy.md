# Why go beyond a rotation?

[Two turns recover eighteen switches](TwoTurns.md) · [One split](OneSplit.md) · [Check](Economy.py) · [Output](Economy.txt)

There are three different questions. Does a nonrigid turn exist as a word? Can a local task select it? Can we dispense with it if we want the whole group? The first has a four-bead answer. The second depends on the task. For the third, [even allowing all line-pair movements is insufficient](OneSplit.md).

## A quarter-turn at one corner

Use the order $v,G,B,F,u,T,A,J,w,L,C,S$ around a ring. Read words from left to right. Let $r$ advance every bead by two positions, one rim side, in the displayed direction. It interchanges the old lines $m,n$ by the [line calculation](ShortTests.md#why-the-rows-have-group-meaning). Either direction of rotation interchanges them.

At $v$ take just four beads.

~~~text
1 — S — 2 — v — 3 — G — 4
~~~

The shuffle $D=vSGv$ exchanges the two whole pairs in order. Put $q=DS$. This sends $1,2,3,4$ to $3,4,2,1$. Hence $q^2=SG$. The two square roots of $SG$ on these four beads are $q$ and its inverse. A square root has to be a four-cycle alternating the two pairs.

Follow $r$ by $q$. The result $t=rq$ sends the six sides as follows.

~~~text
before    G F T J L S
after     F T J L G S
~~~

Only S reverses. Replacing $q$ with its inverse leaves a bead at its starting corner. Omitting the correction gives the rigid rotation. All three are words in the original switches.

**The third line has a name.** At the fork with center $v$ and leaves $n,S,G$, put $v^*=v^{nSGv}$. This is the fourth commuting switch in the [fork calculation](../OneComparison.md#eight-switches-move-together). Since $n^v=v^n$ by braiding, $n^D=v^*$. It commutes with S, so $n^q=v^*$. Also $m$ commutes with every letter of $q$. Thus under $t$ we get

$$
n\longmapsto m\longmapsto v^*.
$$

In a nonabelian realization $v^*$ differs from $n$, since $D$ breaks the four-bead partition belonging to $n$. It differs from $m$ by injectivity. This supplies a third line conjugate directly. The choice to make that correction is still extra.

## A shorter way to carry the lines

Count individual presses of the twelve ring switches. A rigid rotation through one side takes **20** presses. If the forward displacement of a bead is measured along the ring with sign, it is 2 modulo 12. If at least two beads have negative displacement, they take at least ten backward steps apiece. Otherwise at least eleven beads each take at least two forward steps. Each press contributes just one step each way. Sliding one pair past the other five achieves 20.

The corrected turn takes **17**. Slide one pair past four, costing four presses per crossing of pairs, then flip the stationary pair. Although we defined it by correcting the rotation, there is no need to carry out that longer word.

Here is a lower bound for any turn. Sort the twelve clockwise displacements $d_i$ in the range 0 through 11. Their sum is $12k$. The signed displacements are $d_i-12r_i$ with $\sum r_i=k$. At least $k$ downward adjustments are needed. The first adjustment on a bead costs at least $12-d_i$ backward steps, and every further one on it costs twelve. The cheapest bound uses the $k$ largest residues. Equivalently, add the $12-k$ smallest residues. For the forward corrected turn the list consists of one 1, eight 2s, two 4s, and one 11. The bound is $1+8\cdot2=17$. Inversion preserves length.

* With the [face and row rules](ThreePairs.md), this is a hand proof that every shortest turn is nonrigid.
* With just the [two overlap tests on four drawings](Overlaps.md), there are 786 arrangements and 36 local turns. The displacement bound is at least 18 for every local turn except the two intended directions. Thus minimizing the cost on even one drawing selects the same two arrangements. The other drawings need no cost condition.
* Merely asking to move every bead off its corner and transfer a row allows the destination list $120534$, without flips. Sliding a pair past two others in each half costs 16 presses altogether. It passes one adjacency but fails to extend to four drawings.

The 17 counts presses on the closed rim. The earlier [37-press problem](README.md) forbids using the very switch that flips the two ends.

### Two further tests

Among the same 36 turns, exactly the two winners can be made with two of the twelve gaps disabled. Cutting at the two missing gaps gives a proper nonempty interval of beads preserved by the permutation. Conversely either interval can be permuted using its internal exchanges. The check examines all 66 cut pairs. The winners omit $C,v$, the two gaps bounding S.

There is also an incidence test. Circle the old points whose switches braid with **both** transported line switches, with product order exactly three. A point crosses a line's block partition precisely when its two sides have become members of different pairs. An internal exchange commutes with the line. A cross-block exchange can be carried to an incident point by permutations within the blocks, so it braids. This uses the [partition proof](ShortTests.md#why-the-rows-have-group-meaning).

Ask for a nonempty set of circled points contained in a single middle face. The two answers give $BC$ and $vw$. Four other turns produce $BuC,BAC,vuw,vAw$. Each of these includes an opposite pair or forms an alternating triangle. The other thirty turns circle nothing. These are alternative tests, with no assertion that the presentation imposes them.

## Why all six drawings cannot agree

Fix the two original rows. Each rim omits one matching in the three-by-three table. Two rims are neighbors if their missing matchings differ by a transposition. There are three even matchings and three odd ones, with every even one neighboring every odd one.

Use the [face and row rules and shared-path agreement](ThreePairs.md#how-four-drawings-agree). A nonrigid choice propagates the same stationary side along every comparison. But each side occurs on just four of the six rims. So a choice on **all six** forces every turn to be rigid. All $2^6$ choices of rotation direction work. A connected family carrying a nonrigid choice lies in one of the nine four-ring squares, one per side. This is why we retain a marked occurrence of a ring when making a move.

Run `python3 -B Economy.py` with Python 3.10 or later. The check imports the earlier overlap enumeration. The global propagation argument is by hand.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
