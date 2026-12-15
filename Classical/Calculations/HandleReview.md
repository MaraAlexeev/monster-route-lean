# From forty-one ordered symbols to six, with one further test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. I checked [ElevenFlagsAudit §7](ElevenFlagsAudit.md) with the earlier hypotheses there. The calculation passes. I obtain the stronger necessary conditions
$$
 m_1=\cdots=m_{17}=2,\qquad
 m_{18}\in\{2,3\},\qquad m_{19}=3,\qquad m_{20}\in\{3,4,5\}.
$$
The reduction to six has a separate [independent check](HandleAudit.md). A subsequent argument in §6 proposes to eliminate $(2^{18},3,5)$ as well. This last step needs its own review. The pencil arguments use the genus-five and genus-four inputs from [Genus19](../Notes/Genus19.md) and [TwoMoreHandles](../Notes/TwoMoreHandles.md). The elliptic test uses [SevenTests](../Notes/SevenTests.md) with a different order of taking poles. No particular choice of a vertex algebra is involved.

## 1. Assessment of the original reduction

I assume the boundary order and mobile-pencil geometry of [Genus19Proof §§1,3](../Notes/Genus19Proof.md), and the two-flag exclusion through sum eleven from ElevenFlagsAudit §2. The latter is used only for the case $m_{19}=2$. There is no need for the later proposed improvements of the K3 estimates in [ElevenFlags](ElevenFlags.md).

* In the genus-six test the fixed marks in the first bound should be the **first** seven pairs. At $M=3$ one order two indeed saves two in the bound, giving $-1$. If they are all three, the nine-moving-pair test has upper degree zero, including the cross term $36/3=12$. Every cross divisor tested has positive degree on the normalized cover. If all had strictly larger orders, the bound would be strictly negative. This proves existence of an exact order-three divisor. This assertion needs the generic collision floor on the ordered moduli space, with no assertion of transversality to the residual divisor.
* On extracting this collision there are twelve intact pairs plus three weight-three marks. The three-pointed tail has no moduli. The old irreducible divisor on the main component and collisions of intact pairs meet this tail independently, so the subsequent eight-pair test is valid. Its upper degree is $72+33+24+28/3-141=-8/3$. This avoids a claim that arbitrary, higher cross coefficients are intrinsic.
* The increments $k(k-7)/18$ for the sextic and $k(k-21)/8$ for the quartic are correct. The two quartic tests give $107.5-27m_{18}$ and $96-20m_{19}$. The nodal quartic model is also the one in SevenTests. Restrict to lines away from the blown-up center, so their moving cotangent degrees and pair-collision counts are unchanged.
* At the last cut the mate contributes an ordinary zero $\ge 10c-12$. The remaining pole budget must also pay for the degree $-2c$. This gives $12c-12\le 72+2(k+b)$, hence $c\le 7+\lfloor(k+b)/6\rfloor$. The count $2+21+18=41$ checks. These are necessary conditions on successive first nonzero orders. A weighted minimum alone would not give them.

## 2. Two more forced squares

I use disjoint successive fusions. A fusion starts with a cross collision of ordinary marks from two intact weight-two pairs, with actual stable order $a=2$ or $3$. Take the first nonzero coefficient there and fix the new attachment. The four old marks are replaced by the two untouched mates and the new mark of weight $a$. The fixed-plus-moving total drops by $4-a$. Every floor on later disjoint collisions survives, as does the nonseparating order. If no further order-two fusion of intact pairs is possible, all their cross floors are at least three. If order three is exhausted as well they are at least four. This procedure concerns particular successive **nonzero** symbols, and does not require that the fusions commute.

For $r$ moving ordinary pairs on lines in a plane model of degree $D$, each costs $8-28/D$ after subtracting the mate floor. Each pair of pairs costs at most $4(4-a)/D^2$ when the cross floor is $a$. All fixed marks have unit cotangent degree. We use original marks of intact pairs only until §3.

**Genus five.** After fifteen cuts the remaining thirty marks all have weight two. Use the degree-six del Pezzo model with Hodge and irreducible degrees $5,40$. Move ten intact pairs and fix the rest. Two disjoint order-two fusions still leave eleven intact pairs. The upper degree before subtraction of $40m_{16}$ would be
$$
 60+16+10\cdot10/3+2\binom{10}2/9=119\tfrac13<120.
$$
Thus if $m_{16}\ge3$, a maximal chain has length zero or one. Its intact cross floors are at least three, giving at most
$$
 60+20+10\cdot10/3+\binom{10}2/9=118\tfrac13<120.
$$
This proves $m_{16}=2$.

**Genus four.** The quintic model has Hodge and irreducible degrees $4,34$. Suppose $m_{17}\ge3$, so the target upper degree must be at least $102$. Four disjoint order-two fusions would leave eight intact pairs to move and twelve fixed marks. The bound is
$$
 48+24+8\cdot12/5+8\binom82/25=100.16<102.
$$
At a maximal chain of length $1\le t\le3$ move ten intact pairs. The bound is
$$
 48+(24-2t)+24+4\binom{10}2/25=103.2-2t<102.
$$
Thus every initial cross floor is at least three. Now try disjoint **order-three** fusions. After two, one can still move ten intact pairs. The bound is $103.2-2<102$. If the maximal number is zero or one, the remaining intact crosses cost at most zero, giving at most $48+24+24=96$. This proves $m_{17}=2$. All fixed-mark counts in these genus-four tests are at most twelve, within the capacity fourteen.

## 3. The genus-two bound improves to three

By §1 write $m_{18}=2+k$ with $k=0$ or $1$. On the genus-two normalization consider a maximal succession of $t$ disjoint order-two fusions among the $18-k$ ordinary pairs. Thus $0\le t\le\lfloor(18-k)/2\rfloor$. Each fusion gives two surviving original marks whose **mutual** collision has stable order at least ten. Indeed their collision makes an elliptic cycle with exits the first and second tail nodes. The two-exit ideal has order at least twelve by Genus19Proof §2, and the first exit consumed two. Other disjoint extractions preserve the ideal. Cross floors involving surviving original marks are still the original ones. In particular their cross with an order-three mark has floor three. No new attachment will move.

Use the quartic lines of §1. Set
$$
 r=13-\lfloor t/2\rfloor,\qquad q=\max(0,r-18+2t),\qquad p=r-q-k.
$$
Move $p$ intact ordinary pairs, all $k$ raised pairs and $q$ pairs of surviving marks from fused triples. This uses $p\le18-k-2t$, $q\le t$, and leaves $36-t-2r$ fixed marks, nine or ten, all of weight two. Costs are respectively $1,-3/2,2$. The cross cost between moving pairs is at most $1/2$, reduced to $1/4$ for two intact ordinary pairs by maximality. The degree bound before subtracting $20m_{19}$ is
$$
 24+2(36-t-2r)+p-3k/2+2q+\tfrac12\binom r2-\tfrac14\binom p2.
$$

| $t$ | $r$ | $q$ | $k=0$ | $k=1$ |
|---:|---:|---:|---:|---:|
| 0 | 13 | 0 | 76.5 | 77 |
| 1 | 13 | 0 | 74.5 | 75 |
| 2 | 12 | 0 | 72.5 | 72.75 |
| 3 | 12 | 0 | 70.5 | 70.75 |
| 4 | 11 | 1 | 72.25 | 72 |
| 5 | 11 | 3 | 76.5 | 75.75 |
| 6 | 10 | 4 | 76.75 | 75.5 |
| 7 | 10 | 6 | 79 | 77.25 |
| 8 | 9 | 7 | 77.75 | 75.5 |
| 9 | 9 | 9 | 78 | — |

Every value is strictly below $80$. Hence $b=m_{19}\le3$.

## 4. An elliptic procedure that absorbs every singleton

After nineteen cuts put $c=m_{20}$. Use the elliptic function of SevenTests obtained by translating all marks relative to one mark, identifying the cotangent lines with the Hodge line, and dividing by the discriminant to the power $c$. It has Hodge weight
$$
 W=12+2\sum_{i=1}^{19}m_i-12c=84+2(k+b)-12c.
$$
The function has no cusp pole at generic distinct positions. Its only possible fiber poles are diagonals. Each mate diagonal has order at least $10h-12\ge8$, where $h$ is the pair's weight. Other diagonals have order at least $-\min(h_i,h_j)\ge-3$. These bounds concern ordinary frames.

Taking the leading coefficient at a pole of order $l$ merges two positions into one block and costs $l$ units of Hodge weight. The order on its diagonal against another block is at least the **sum** of the two previous orders. Orders between untouched blocks do not decrease. These statements follow by removing all diagonal factors locally before restriction. The generic cusp remains pole-free by the same local calculation on the product of the smooth parts of the universal elliptic curve. One may choose a different label as origin at any stage. At termination, with no pole left, the function is constant in the positions by properness on each smooth fiber. Thus a nonzero holomorphic modular form remains, and the sum of costs cannot exceed $W$. Also a positive diagonal order at termination is impossible.

Here is the change to the procedure.

1. While any pole joins two singleton labels, merge such a pair. When this ends, blocks have size one or two and no pole joins singletons. A singleton still has positive order against the block containing its mate. The order is at least eight if its mate is alone, and at least $8-3$ otherwise.
2. As long as a singleton remains, vary it on a general smooth elliptic curve with other positions fixed generally. Its mate zero forces a pole. It must be against a nonsingleton block. Merge there. The key invariant is that each nonsingleton block consists of one of the two-element blocks from step 1 plus some of the former singletons. A remaining singleton has nonnegative diagonal orders against all those former singletons, measured at the end of step 1. Its order against the two-element seed is at least $-6$. Thus even when **both mates were singletons after step 1** and one has since joined a block, the other has order at least $8-6>0$ against that block. If its mate was in the seed then the old bound $8-3$ remains. If the mate is still a singleton the original zero persists. This proves the invariant needed for the next merge. No singleton survives.
3. Take any remaining poles to reach termination. Every block now has size at least two. Each terminal block of size two uses two labels from different original pairs, since mates cannot merge alone. Moreover, the mate of either label must lie in a block of size at least three. Indeed if two 2-blocks share an original pair of weight $h$, their diagonal order is at least
$$
 (10h-12)-2h-3=8h-15\ge1.
$$
Here two of the three unmatched cross terms have pole order at most $h$ and the third has order at most three. A second shared pair only improves the inequality.

Consequently there are at most nine terminal 2-blocks, since each uses two distinct labels with mates outside all those blocks. If there are $j\le9$ such blocks, the total number of blocks is at most
$$
 j+\lfloor(38-2j)/3\rfloor\le15.
$$
At least 23 merges were needed, so $W\ge23$. In particular $c\ge6$ is impossible since $W\le20$ then. If $b=2$ the first nineteen pairs all have weight two and the two-flag exclusion from ElevenFlagsAudit §2 rules out the last pair at every $c\le5$, including the square case. Hence $b=3$ and $3\le c\le5$.

## 5. Scope

The six remaining sequences concern nonzero ordered first coefficients only. They are not examples. To force global vanishing one still needs to exclude them or prove a separate injectivity statement. In particular neither the all-square test alone nor a calculation on one numerical configuration would supply the missing implication.

## 6. A further proposed exclusion when $m_{18}=2$ and $c=5$

This section is separate from the reduction to six. It uses $P(d,d+2)$ from ElevenFlagsAudit §1 at *all* relevant valences. I obtain a contradiction for the list $(2^{18},3,5)$. Here $W=30$. There is exactly one raised pair among the 38 original labels on the elliptic curve.

### A restriction at termination

A pole merger with ordinary pole order $l$ is an ordinary-frame description of a first stable coefficient of order $w_1+w_2-l$ at a two-point rational tail, where the two old weights are $w_1,w_2$. This follows from the same cotangent change as for the initial marks. Thus a block of size $a$ encodes a rooted trivalent tree with $a$ original labels. Put $e_A=\sum(l-1)$ over the merges building that tree. Its root weight is $a+1-e_A$ if all its original labels are ordinary.

At termination the elliptic section in ordinary frames is constant in its arguments and generically nonzero. For any three terminal blocks containing only ordinary labels, bubble their three roots together at a general position. The stable order is **exactly** the sum of the three root weights. Indeed no power is supplied by a nonzero constant in ordinary frames, and the stable cotangent frames add this sum. This can be done successively by two binary collisions. The Hodge and discriminant factors are units at a general smooth elliptic fiber.

If altogether the three blocks contain $n\ge9$ original labels, smooth the edges inside this combined rational tree, regarding the original labels and the outgoing node to the elliptic component as its external flags. There are $d=n+1$ flags, the last of weight at most $n+3=d+2$ and all others of weight two. An original pair entirely in the tree is a loop. The exclusion $P(d,d+2)$ applies before reintroducing the internal edges. Its monomial ideal is unaffected by leading extractions at those internal edges, by independent ordered equations. This contradicts the nonzero symbol. Thus **any three ordinary-only terminal blocks have total size at most eight**. This conclusion is independent of the order of pole selection.

### A first selection rule

Let $e=\sum_A e_A$ at any stage. Choose a pole of largest order, breaking ties by minimum sum of the two block sizes. Continue under this rule so long as the next merge would keep $e\le5$. For a mate pair of weight $h$, follow its original zero of order $z=10h-12$ until the two mates are in the same block or until the rule stops. While in separate blocks their diagonal order can drop only on a merge involving one of those blocks. Suppose $B$ merges with $C$ at cost $l$, opposite $A$. The loss is at most $l$, by maximality applied to $A,C$. If $|B|>|A|$ the loss is at most $l-1$, by the tie rule. Symmetrically on exchanging $A,B$.

Consequently, if the current blocks $A,B$ have sizes $a\le b$, the diagonal order is at least
$$
 z-(2a-1)-e_A-e_B.
$$
Indeed there were at most $a-1$ merges on the first path, and at most $a$ on the second path before its size exceeded $a$. The remaining drops on the second path are charged entirely to excess. If the mates have already joined in a block of size $a$, its previous two subblocks had to have a pole before joining. The total cost of their previous merges was at most $a-2+e_A$, which therefore strictly exceeds $z$. In particular a block containing both raised labels has size at least $21-e_A$.

The process cannot terminate under this rule with $e\le5$. With $N$ terminal blocks the total expenditure is $38-N+e\le30$, so $N\ge8+e$. Every ordinary label would occupy a block of size at least $\lceil(9-e)/2\rceil$. For $e\le4$, at least six ordinary-only blocks of size at least three contradict the restriction on triples. For $e=5$ all blocks have size at least two and at least eleven of them contain ordinary labels only. In any family of at least three such blocks, at most two can exceed size two. The bound of nine 2-blocks from §4 leaves exactly eleven ordinary-only blocks, nine of size two and two of size three. There must be two other blocks, one for each raised label, and each has size at least seven since $z=18$. The total $9\cdot2+2\cdot3+2\cdot7=38$ forces equality. The raised blocks together consume all five excess units by the displayed bound. No 2-block can have a mate in an ordinary-only block, since then its diagonal has order at least $8-3-0=5$. The 18 labels in the 2-blocks cannot all have mates in the two remaining blocks of total size 14.

### Crossing the threshold and restarting

We arrive at a stage with $e\le5$ and a pole of order at least $L=7-e$. Among **all** poles of order at least $L$ choose one minimizing the sum of the two block sizes, breaking ties by highest order. This one step raises the excess to at least six.

Before this step every singleton has a mate zero of order at least $7-e=L$ against the opposite block. Suppose a surviving singleton $x$ loses that zero when its mate block $B$ joins $C$. The pole of $x$ against $C$ must have order at least $L$. Therefore $B$ itself was a singleton, or $x,C$ would have had strictly smaller size sum. Now the old mate order was at least eight. The new merger cost is at least eight by the tie rule on $x,C$ and $B,C$. Only one singleton can suffer this loss, since two singleton inputs to the step could not have a pole of that order. Thus after the crossing, each exceptional singleton with no positive mate order can be charged one excess unit **above six**.

Now exhaust poles between singletons. No additional singleton loses its positive mate order, since a singleton pair had mutual order at least eight if mates and any other singleton pole is at most three. Among remaining singleton-to-block poles always choose one of highest order, until none remain. An unmerged singleton already having its mate in a nonsingleton block cannot lose its zero, since the newly added singleton contributes nonnegative order. To lose a zero when its mate first joins a block, it must have a pole of order at least eight against that block. The chosen pole then costs at least eight by maximality. Charge one of the seven new excess units to this possible loss. At the end every remaining singleton has been charged, since an uncharged one would have a zero in its variable and hence also a pole. Finish the process arbitrarily. No new singleton can be created.

Write $s$ for the terminal number of singletons. We have $e_{\rm final}\ge6+s$. Consequently
$$
 N-s\ge8+e_{\rm final}-s\ge14.
$$
At least twelve nonsingleton blocks contain ordinary labels only, so at least ten have size two by the restriction on triples. This contradicts the nine-block bound, which still holds in the presence of singletons. This rules out $(2^{18},3,5)$ under the stated inputs. The argument at this threshold does not settle $(2^{17},3,3,5)$, where there are four raised labels and $W=32$.

**Subsequent review.** [HandleFiveAudit](HandleFiveAudit.md) checks §6 under the stated assumptions. Five lists remain.
