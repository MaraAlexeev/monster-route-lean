# The order-three collisions on a plane quartic

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for review, 15 December 2026. Assume the unmarked genus-twenty hypotheses, ordered normal-symbol rules and quartic pencil of [HandleAudit](HandleAudit.md), the two-exit ideal used there, and the order-two forest bound of [FourRaised §7](FourRaised.md#7-a-restriction-before-the-eighteenth-cut). I obtain a contradiction to $m_{18}\ge3$ once $m_1=\cdots=m_{17}=2$. This eliminates all the lists beginning $(2^{17},3,\ldots)$ with these inputs. In particular it is independent of the last cusp order and the pole calculations at the last two cuts.

## 1. Only collide original marked points

Take the nonzero section $S$ after the first seventeen cuts. It is on the ordered genus-three factor with seventeen pairs of marks. All 34 weights are two. The irreducible boundary order is at least three by hypothesis. Original mates have stable collision order at least twelve. A cross joins two original marks of distinct original pairs.

If some cross has exact stable order two, take that one first coefficient, keeping the resulting three marks fixed in every subsequent pencil. These three are the untouched mate from each of the two pairs and the new attachment. Call the other fifteen original pairs available. Every cross between marks of available pairs now has stable order at least three. Otherwise one further order-two fusion between different pieces would contradict FourRaised §7. In the case of no exact square cross, keep $S$ itself and all seventeen pairs available. The same lower bound three then holds from the outset.

In either case take the chosen section as the starting one. From now on use crosses between available pairs only. For a collection $M$ of crosses with disjoint sets of marked endpoints, take the simultaneous coefficient of **exactly three on each collision divisor**. The two ends of one original pair may be used in two different crosses, provided each marked endpoint is used at most once. Call $M$ admissible when this coefficient is nonzero. The empty collection is admissible.

The following are the precise order rules.

* In an ordered chart near the simultaneous collisions let $v_e$ be their node parameters. The starting section is divisible by $\prod_{e\in M}v_e^3$, since the stable floor on every one of these distinct divisors is three. The coefficient is the restriction of the quotient to the simultaneous stratum. Changes of ordered equations multiply it by units. The trivalent factors are constant, leaving one new mark of weight three per cross.
* Admissibility passes to **every subcollection**. Indeed after dividing and restricting in those variables, the other factors $v_e^3$ persist. A zero section at this stage would give zero after the remaining restrictions. If $e'$ is another cross with both marked endpoints unused, the coefficient for $M$ still has order at least three at that collision. Its order is at least four if $M\cup\{e'\}$ is inadmissible. This is the same product-ideal argument, with $v_{e'}$ independent of the other variables. In particular there is no loss back to order two among the original unused marks. No arbitrary higher Taylor coefficient has been exchanged.
* The irreducible order at least three and the floor twelve on intact mates are retained by independence. If two available pairs participate in a single cross and neither participates in another one in $M$, their two untouched mates form a **surviving pair**. Its stable mutual order is at least nine. The two original handles joining the two three-pointed bubbles form a genus-one cycle at the collision of those mates. The exits are the selected cross $v$ and that new collision $w$. The two-exit ideal $F\in(v,w)^{12}$ persists after all independent original cuts, any initial square extraction and the other disjoint collisions. Taking order three in $v$ leaves order at least nine in $w$. This is the same computation as [HandleAudit §1](HandleAudit.md), with three spent instead of two.

An available original pair neither of whose ends occurs in $M$ is called intact. In particular, if every cross joining distinct intact pairs would produce an inadmissible enlargement, all such collisions have stable order at least four. We never need to move any new weight-three attachment.

## 2. The degree test

Put $s=1$ if an initial square was taken and $s=0$ otherwise. For $t=|M|$, there are $34-s-t$ marks on the main factor. Before moving any marks, the Hodge contribution and total mark weight give
$$
 B=36+68-2s-t=104-2s-t.
$$
The initial square replaces weight four by two. Each selected cubic collision replaces four by three.

Use one independent general line for each moving pair on the plane quartic, fixing the remaining marks at general base points. All moving marks have weight two. In the normalized degree calculation a moving pair of mutual floor $h$ changes the baseline by
$$
             5+(4-h)/2-4 .
$$
This is $-3$ for an intact pair and $-3/2$ for a surviving pair. Two moving pairs contribute at most $1/4$ between them when all four crosses have floor three, and at most zero when they have floor four. The covering and collision calculation is the one in [HandleAudit §2](HandleAudit.md). The fixed count is $34-s-t-2r$ with $r$ moving pairs in all and is at most thirteen below.

A nonzero coefficient requires the resulting upper degree to be at least $27\cdot3=81$. The following useful savings from intact pairs alone already allow floor three on their mutual crosses.
$$
 -3\cdot11+\binom{11}{2}/4=-77/4,\qquad
 -3\cdot12+\binom{12}{2}/4=-39/2 .
$$
When the intact crosses have floor four, eleven moving intact pairs save $33$.

## 3. If a square was taken

Two cubic collisions using four distinct available pairs leave eleven intact. If admissible they give
$$
               102-2-77/4=323/4<81.
$$
Now choose a maximal admissible collection of cubic collisions in which each original pair is used at most once. Its size is zero or one, by the preceding test and heredity. At least thirteen pairs remain intact. Every cross between distinct intact pairs has floor four by maximality. Moving eleven of them gives at most $102-33=69$, impossible. Thus this case is excluded.

## 4. If no square was taken

There are seventeen available pairs.

**Four collisions using at most six original pairs are impossible.** Eleven intact pairs would remain and give
$$
             104-4-77/4=323/4<81.
$$

**Two collisions using exactly three original pairs are impossible.** Suppose such a collection is admissible. Fourteen pairs are intact. Unless a further cubic collision joining two intact pairs gives an admissible enlargement, the floor-four test gives at most $104-2-33=69$. Take such a third collision. It uses two fresh pairs and leaves twelve intact. Its two surviving marks have mutual floor nine. Each cross between either of these two survivors and a mark of any intact pair must have floor four. Otherwise the four collisions would involve only six original pairs. Move that surviving pair and the twelve intact ones. There is no positive interaction cost between the surviving pair and the intact pairs. This gives
$$
               104-3-39/2-3/2=80<81.
$$

**Two collisions using four distinct original pairs are impossible.** Suppose they are admissible. They leave thirteen intact pairs and create two surviving pairs. Every cross from a survivor to an intact mark has floor four. Indeed an admissible enlargement would contain a two-collision subcollection using three original pairs, the preceding impossibility. This uses heredity for the subcollection formed by the new cross and the original cross that produced that survivor. Move both surviving pairs and twelve intact pairs. Charge the full $1/4$ between the two surviving pairs. The upper bound is
$$
           104-2-39/2-2\cdot(3/2)+1/4=319/4<81.
$$

Finally take a maximal admissible collection using each original pair at most once. The last test forces size zero or one. The intact crosses have floor four, giving at most $104-33=71$. This is the final contradiction.

## 5. Counts and scope

| Initial square | Cubic collisions | Intact pairs moved | Surviving pairs moved | Fixed marks | Upper degree |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 11 | 0 | 9 | $323/4$ |
| 1 | 0 or 1, maximal | 11 | 0 | 11 or 10 | $\le69$ |
| 0 | 4 | 11 | 0 | 8 | $323/4$ |
| 0 | 2, no fresh enlargement | 11 | 0 | 10 | $69$ |
| 0 | 3 | 12 | 1 | 5 | $80$ |
| 0 | 2, two surviving pairs | 12 | 2 | 4 | $319/4$ |
| 0 | 0 or 1, maximal | 11 | 0 | 12 or 11 | $\le71$ |

The proof only addresses the unmarked section under the preceding geometric inputs. In combination with [HandleAudit](HandleAudit.md) and the two-anchor exclusion of [FourRaised §6](FourRaised.md), alternatively finished in [CuspAudit §7](CuspAudit.md), it forces that section to vanish under those inputs. See [QuarticVerification](QuarticVerification.md) for an independent check of §§1–5.

## 6. Direct verification of the square-forest input without a valence bound

There is a short variant of [FourRaised §7](FourRaised.md#7-a-restriction-before-the-eighteenth-cut). It drops the one-flag input from this particular step by allowing a single moving mark on a general line as well as two. It still uses the same quartic pencils and the elliptic exit bound for at most five exits. It does not change any earlier inputs used to determine the first seventeen orders or to settle the two-anchor case.

Follow the successive order-two mergers joining distinct pieces until none remain. Begin with the seventeen separate pairs. An initial pair has two exterior flags. Joining pieces of sizes $a,b$ by a trivalent vertex consumes two flags and creates one new weight-two flag, leaving size $a+b-1$. At all times the pieces are trees. For a terminal history of $t$ mergers the sizes $d_i$ satisfy
$$
    0\le t\le16,\qquad d_i\ge2,\qquad \sum_i d_i=34-t,\qquad \#\{i\}=17-t.
$$
The nonseparating floor three persists on the genus-three factor. At termination every cross between different pieces has floor three by maximality.

Use the same-piece floor $h_d=\max(2,16-2d)$ of FourRaised §7. For two flags from a piece of size $d=2$ this is the original mate floor. For $3\le d\le6$ the collision bubble and the tree give a genus-one piece with $d-1$ exits. On smoothing the interior, the initial normal symbol at the exits retains the nonseparating square on this genus-one factor. The cubic pencil through $d-1\le5$ base marks gives $12+\sum x_i\ge24$ for its exit powers. Hence the section lies in the twelfth power of the exit ideal, also at the degenerate piece. Ordered interior parameters are independent. Taking order two at $d-2$ other exits leaves the new exit order at least $12-2(d-2)$. For $d\ge7$ just use the node floor two. No upper constraint on a tree size is needed.

A mark moved alone on a general line has ordinary cotangent degree $5/4$ normalized by the cover. In fact the line misses the base locus of the quartic pencil and the relative dualizing class on its strict transform has degree five. The covering degree is four. There is no correction for a second mark on the same line. Equivalently one can project the ordered two-point line cover to its first mark before forming the marked family. Each pair on distinct general lines has normalized collision degree $1/16$ from their one intersection point. Two marks on the same line have collision degree $1/2$, as in the original quartic test. These statements can also be read on the full product of the ordered line covers with auxiliary points forgotten. An unmarked point colliding with a marked one requires no bubble.

To see coverage on every component, fix a general smooth member with general fixed data. On this member the incidence of an ordered pair of distinct points with a line is an open subset of the product of two copies of the curve, since the points determine the line. Over general lines the projection is finite. Products over the separately varied lines are irreducible and forgetting the auxiliary points is dominant onto the required moving configurations. The bad locus where the coefficient vanishes has smaller dimension, so its image misses a general tuple of lines. Consequently all sheets above the chosen member avoid the bad locus. Each component of the normalized finite cover of the pencil contains such a sheet.

### A short proof from the reviewer

The following choice of lines, suggested in [QuarticVerification](QuarticVerification.md), avoids any enumeration. Write $r=17-t$. There are $17+r$ marks. The baseline degree is $104-2t=70+2r$.

* For $t=2,3$ at least $17-2t$ original pairs are intact. Move twelve for $t=2$ and eleven for $t=3$. Their mutual crosses have floor three by maximality of the forest. The costs are bounded by $100-39/2=80.5$ and $98-77/4=78.75$.
* For $4\le r\le13$ move one pair in every piece. This leaves $17-r\le13$ fixed marks. In size $d$ the pair changes the baseline by $3-h_d/2\le d-5$. Summing gives at most $17-4r$ before the interactions between different pieces. The degree is at most $87-2r+r(r-1)/8$. This convex function is $80.5$ at both endpoints.
* For $t=14$ the three sizes sum to twenty. Move seven marks on separate lines in counts three, two and two, leaving thirteen fixed. If the smallest piece has size at least three, put three on that piece. If it has size two, put two there and three on the largest. There are sixteen interactions between different pieces, each costing at most $1/16$, and five inside pieces, each costing at most $2/16$. The smallest piece has size at most six. If it has at least three marks, its three internal interactions cost at most zero each. At size two its one internal interaction costs at most $-8/16$. Either way at least $6/16$ is saved. The bound is $76+7/2+(16+10-6)/16=80.75$.
* For $t=15,16$ move all but thirteen marks on separate lines. This takes at most six lines. Using just floor two the degree is at most $74+6/2+2\binom62/16<81$.

This excludes every terminal history with $t\ge2$. Any two initial mergers could be extended to a terminal history, so the square-forest input of §1 follows.

### Optional arithmetic check

For $k$ moving marks from a piece of size $d$, divide them into $b=\lfloor k/2\rfloor$ pairs on shared lines if $h_d>4$, leaving any odd mark alone. If $h_d\le4$, take $b=0$ and move every mark on a separate line. Always use distinct lines for distinct pieces. Changing one fixed weight-two mark to a moving one adds $2\cdot5/4-2=1/2$ before collision corrections. In units of a sixteenth the full increment inside the piece is therefore
$$
       8k+(4-h_d)\left(\binom{k}{2}+7b\right).
$$
The coefficient seven replaces one sixteenth by eight for each pair on a shared line. Between different pieces the increment is at most $k_i k_j$ in the same units.

For each shape start at $16(104-2t)$. For each successive piece of size $d$, try every $0\le k\le d$. Add its displayed increment plus $jk$ if $j$ marks on previous pieces are moving. Keep the minimum at each resulting moving count $j+k$. Finally take the minimum over counts leaving at most thirteen fixed marks. The recurrence is exact for this family of upper bounds since all later interactions depend only on the previous total count.

I ran [quartic_closure.py](quartic_closure.py), which enumerates every nondecreasing shape with the displayed size and length, with no extra restrictions. For $t=2,\ldots,16$ respectively the shape counts are
$$
      2,3,5,7,11,15,22,29,38,44,47,39,24,8,1.
$$
The maxima of the resulting bounds, still in sixteenths, are
$$
     1288,1260,1248,1248,1248,1248,1248,1236,1224,1228,1248,1267,1278,1253,1212.
$$
All are below $16\cdot81=1296$. Thus a history with two or more mergers could not terminate, whereas any history terminates in at most sixteen steps. This proves the square-forest input for §1.
