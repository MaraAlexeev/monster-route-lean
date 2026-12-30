# Two turns recover eighteen switches

[Try the drawing](https://maraalexeev.github.io/monster-route-lean/#two-turns) · [Why the change of pairs matters](OneSplit.md) · [Local tests](Economy.md) · [Word translator](TwoTurns.py) · [Replay](TwoTurns.txt)

**Proposed generation theorem.** Two copies of the same bead move, applied to different strings, generate the entire [eighteen-switch presentation](../Guide.md#draw-the-group). In one string the pairs stand for lines. In the other they stand for points. This distinction matters. Even allowing *every* permutation that preserves line pairs, on *every* affine ring, misses all the point switches in a nonabelian realization.

The argument gives instructions for expressing old switches in two letters. It works in a quotient even if the switches all become equal. Proving that they remain distinct is a separate problem.

## The drawing

Here is the whole input. Put $A,B,C$ on line $m$ and $u,v,w$ on line $n$. Give the nine joins the following names. Add point $e$ on $Q,P,R$.

| | $u$ | $v$ | $w$ |
|---|---|---|---|
| $A$ | T | Q | J |
| $B$ | F | G | P |
| $C$ | R | S | L |

Each switch is an involution. Incident point and line switches braid, $aba=bab$. Every other distinct pair commutes. Impose $(mABC)^3=(nuvw)^3$. Write $a^b=b^{-1}ab$, so instructions run from left to right.

Draw these strings. Each letter is a gap between two beads. Brackets show how to group the beads. A vertical bar separates the pair that stays in place.

~~~text
x     [• T •] u [• n •] v [• Q •] e [• P •] B [• m •] C | [• L •]
y     [• u •] | T [• A •] J [• w •] L [• C •] S [• v •] G [• B •]
~~~

Each string is an induced path. Its eleven switches satisfy the relations of the adjacent exchanges of twelve beads. Thus any equality proved on one string by bead permutations holds for those switch words in the presentation. We never identify a bead on the top string with a bead on the bottom string. **Equal letters identify switches.**

**The move.** Exchange the beads of the isolated pair. Move the other five pairs one place in cyclic order without reversing them. In the first string move right, wrapping at the end of the five. In the second move left. These word spellings follow by sliding the last pair to the front or the first pair to the back.

~~~text
x = (BPeQvnuT)(mBPeQvnu)L
y = (JwLCSvGB)(AJwLCSvG)u
~~~

Each uses 17 presses. This choice comes from the [single crossing](ThreePairs.md). Inverting either generator leaves the subgroup unchanged.

## Four equalities start the proof

$$
x^5=L,\qquad y^5=u,\qquad u^x=v,\qquad v^y=C.
$$

The first two equalities follow because the five moving pairs return and the isolated pair has flipped an odd number of times. For the third, $u$ lies between $T$ and $n$. These move to $n$ and $Q$, so its gap goes to $v$. Now look for $v$ in the second string. Its pair moves to $C$.

**A useful fact about either string.** Suppose we have the turn, one exchange between consecutive moving pairs, and the exchange across the bar. Then we can make every permutation of the twelve beads.

To see this, draw an edge for each exchange we know. Following the exchange across the bar under powers of the turn gives ten edges. Each isolated bead joins the same end of all five moving pairs, because two and five are coprime. Following the other exchange gives five edges, each attaching a remaining bead to one already reached. The graph is connected. The swaps on a connected graph generate every swap, by walking an endpoint along a path and undoing the walk.

* In the top string use $u$ and $C$. This gives every top letter, including $T$.
* In the bottom string use $L$ and $T$. This gives every bottom letter.

We now have sixteen of the eighteen switches. Only $F$ and $R$ are missing. Everything so far used only the path relations.

## Close two rings

At this last step we use the [earlier computer-assisted ring lemma](../OneComparison.md#what-the-calculation-proves). On a rim alternating between the two rows and using six distinct joins, any one switch is the end exchange on the path of the other eleven. Both rims below are instances of the lemma by renaming the points on each line. The line comparison is unchanged by the renaming.

| Ring, read cyclically | Missing switch | End exchange |
|---|---|---|
| `vGBFuTAJwLCS` | $F$ | $F=L^{wJATuCSvGB}$ |
| `AQvGBFuRCLwJ` | $R$ | $R=Q^{AJwLCvGBFu}$ |

The second row uses the first. This completes the proof. No affine completion, classification, or matrix witness is needed for the generation implication.

## Could the second turn just rotate?

**No, if these moves are to generate a nonabelian realization.** This separate argument uses the [affine completion](../AffineInverse.md). Close the first string with the affine point on $G,T,L$ and the second with $F$. The first ring alternates between the points of $R$ and $G$, the second between those of $n$ and $m$.

The top turn preserves the six pairs centered on lines. A rigid one-side rotation on the bottom ring would preserve its own line pairs too, because a two-bead shift preserves both alternating ways of pairing twelve beads. By [one split](OneSplit.md), the two movements would fix the same involution $z$. They could never produce the point switch $u$, which moves $z$. The actual bottom turn has fifth power $u$.

This explains the need to go beyond rotation for this generating task. No single word was designated as a turn by the original relations.

## What the two words generate

Both words have **odd word parity**. They generate the full switch group, whose even subgroup is the target. In any nonabelian realization the strings act faithfully. Indeed equality on a neighboring pair propagates throughout the connected bipartite diagram, and every proper quotient of the symmetric group on twelve letters is abelian. Thus both turns have order ten there, and their fifth powers are distinct commuting involutions.

There are two ways to use the answer for the even subgroup.

* Keep the even-length words in the two turns. For instance $x^2,xy,y^2$ generate that subgroup. They also give $xy^{-1}$ and $x^{-1}y$, and $yx=y^2(xy)^{-1}x^2$. Every pair of signed letters follows.
* Under the [established identification](../Completion.md) with $C_2\times\mathbb M$, project both turns to the Monster factor. Equivalently multiply both by the central odd involution to get generators inside the even subgroup. The projections still have order ten because neither fifth power is central.

The celebrated fact that the Monster has two generators is classical. The point here is the common drawing for these particular words and the short recovery argument. We make no priority claim. This result does not give a new proof of existence, simplicity, order, or an independent way of deciding equality of arbitrary words.

## Check or translate

Run `python3 -B TwoTurns.py` from this directory. The [script](TwoTurns.py) checks the incidences, the exact word actions, the two connected graphs, and the two end exchanges. It expands every original letter in $x,y$ and their inverses. For example, `python3 -B TwoTurns.py mn` prints a word for $mn$. Uppercase X and Y in the output denote inverse turns. Input letters are case-sensitive.

To check the imported lemma, compile and run [one_table.cpp](../one_table.cpp) as described in [One comparison](../OneComparison.md). The local Python calculation checks its application, not the lemma itself.

[A nonabelian action from three four-bead strings](FromThreeStrings.md)

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
