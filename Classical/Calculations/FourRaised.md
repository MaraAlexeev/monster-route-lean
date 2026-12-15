# A cusp test after the elliptic pole calculation

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument, 15 December 2026. For independent review. Under the geometric inputs of [HandleAudit](HandleAudit.md) and the flag exclusions [ElevenFlagsAudit §§1–2](ElevenFlagsAudit.md), I obtain a contradiction for the list
$$
                (2^{17},3,3,5).
$$
The test uses a new rational component **containing one branch of the last node**. It needs no K3 calculations beyond the cited inputs. The improvements in §5 concern a different choice of rational component and are not needed to exclude this list.

## 1. Costs and ordinary labels

Follow the successive first nonseparating coefficients through nineteen cuts. In the stated case the elliptic curve has 34 ordinary labels of weight two and four raised labels of weight three. Each label has its original mate. Use translation to identify the cotangents with the Hodge line, and divide by the discriminant to the fifth power. The initial weight is
$$
          W=12+34\cdot2+4\cdot3-12\cdot5=32.
$$
I use the following consequences of [HandleReview §4](HandleReview.md) and [HandleAudit §3](HandleAudit.md). The function has no generic cusp pole. A mate diagonal has ordinary order at least eight, and a nonmate pole has order at most three. Merging the two positions at an actual pole of order $l$ takes their first nonzero coefficient. This spends $l$ in weight, preserves generic cusp regularity, and adds the old diagonal bounds against each third position. Each merge adds one trivalent vertex to a rooted rational tree. In stable frames the outgoing weight is the sum of the incoming weights minus $l$. It is the exponent of the new node. Other independent node parameters are retained.

At termination the result is a nonzero holomorphic modular form $H$ independent of all positions. Write $N$ for the number of terminal blocks, $s$ for the number of singleton blocks and $e=\sum(l-1)$ for the total excess. The weight of $H$ is
$$
                32-(38-N+e)=N-6-e\ge0 .
$$
There are at most nine size-two blocks. Indeed two of them cannot share an original pair of weight $h$. The diagonal order would be at least $(10h-12)-2h-3>0$, impossible at termination. A pair of mates alone cannot form a size-two block either. Thus every label in those blocks needs its own mate outside all of them. Consequently $N-s\le15$, since $j\le9$ size-two blocks leave at most $\lfloor(38-s-2j)/3\rfloor$ larger blocks.

## 2. Selecting poles to retain at least eight ordinary labels

Call a block ordinary if **all** its original labels are ordinary. We can terminate with at least eight original labels in ordinary blocks and $e\ge s$. Here is a short version of the selection in [HandleFiveAudit §§2–3](HandleFiveAudit.md).

While $e<2$, take a pole of highest order, breaking ties by smallest sum of the two block sizes, provided the next step still leaves $e<2$. During this first stage a mate pair in separate blocks of sizes $a\le b$ has diagonal order at least
$$
                    8-(2a-1)-e .
$$
Indeed on a merge of cost $l$ involving one side of that pair, the order can drop by at most $l$ by maximality. When the merging side was larger than the opposite block before merging, the drop is at most $l-1$ by the tie rule. There are at most $a-1$ merges on the path to size $a$, and at most $a$ on the other path while that side was no larger than its opposite. All other drops are covered by the excess. Mates together in a block of size $a$ would already have needed to lose strictly more than eight before their first common merge, with previous cost at most $a-2+e$.

If termination occurs at this stage, each block has size at least $\lceil(9-e)/2\rceil$. At $e=0$ there are at least six blocks, hence at least two ordinary blocks of size at least five. At $e=1$ there are at least seven blocks, hence at least three ordinary blocks of size at least four. Both cases suffice and have no singletons.

Otherwise, among all poles of order at least $3-e$ choose one with least sum of the block sizes, breaking ties by highest order. This one step raises excess to at least two. Before the step every singleton has positive order at least $7-e$ against the block containing its mate. If a surviving singleton $x$ loses this positivity when its mate block $B$ joins $C$, the competing pole of $x$ against $C$ has order at least $7-e$. Thus $B$ itself was a singleton by minimality. Now the mate order was at least eight and the tie rule gives chosen cost at least eight. Both inputs could not be singletons at that cost. Thus at most one singleton can suffer such a loss, and if it does, one unit of excess **beyond two** is available for it.

Next exhaust poles between singletons. A surviving singleton cannot lose positive mate order in these steps. If its mate was one input, the previous order was at least eight and the other input costs at most three. Then, while poles involving a singleton remain, choose one of highest order among them. All remaining singletons have nonnegative order against one another. If the mate of a surviving singleton is already in a larger block, joining another singleton to that block cannot lower the mate order. If the mate is the very singleton joining a larger block, a loss of positivity needs a competing pole against the larger block of order at least eight, so the chosen cost is at least eight too. Assign one of the new excess units to this possible loss.

When no pole touches any singleton, every surviving singleton has had such a loss. Otherwise, varying it on a general smooth elliptic fiber gives a regular function with a zero and a generically nonzero value. Complete the pole mergers arbitrarily. No additional singleton is created, so $e\ge 2+s$. Now
$$
                   N-s\ge 6+e-s\ge8 .
$$
At most four nonsingletons contain raised labels. Hence there are at least four ordinary nonsingletons, providing at least eight ordinary labels as asserted.

## 3. The first nonzero coefficient at the cusp

In both branches of §2 we have $0\le N-6-e\le9$. Thus $H$ has nonzero value at the cusp. A positive cusp order would allow division by the discriminant, producing a nonzero holomorphic modular form of negative weight. **After** all the pole extractions, the actual first stable cusp order of the elliptic symbol is therefore still five. This need not hold at a general earlier step. It follows here from the surviving discriminant factor and the low terminal weight.

Normalize that nodal elliptic curve to the projective line with branches $0,\infty$ and multiplicative coordinate $z$. Write $w_A$ for the weight of each terminal root $A$. Up to nonzero constants and the trivalent factors, the cusp coefficient in ordinary frames is
$$
     \big(dz|_0\otimes d(1/z)|_\infty\big)^5
             \prod_A \left(\frac{dz_A}{z_A}\right)^{w_A}.
$$
Indeed the elliptic translation differential restricts to $dz/z$, and the cusp conormal on the normalization is the product of the two branch cotangents. The discriminant has a simple cusp zero with a leading scalar independent of any positions, by pullback from the one-pointed elliptic base. Scaling $z$ to fix another root as origin changes the branch frames by inverse factors. No position-dependent coefficient occurs. The remaining Hodge determinant on the rational normalization uses the residue trivialization; it contributes no diagonal or branch order.

Bring one ordinary root $A$ to $0$ keeping the other roots general. The ordinary order there is exactly $-w_A$. The stable cotangent rescaling contributes $5+w_A$, so the first stable order is exactly **five**. In coordinates $z=z_A u$ on the new bubble the branch at $0$ has frame $z_A\,du$ and the moving root form becomes $du/u$ at $u=1$ in relative differentials. The new mark on the remaining sphere has weight five and the coefficient as a function of the remaining positions has exactly the same form. Thus we may repeat this step with any number of ordinary roots. At least one root containing a raised label stays outside, so the residual sphere remains stable.

## 4. Applying the flag exclusion to the chain

Use ordinary roots with altogether $n\ge8$ original labels. Smooth **only the internal rational-tree edges** of the chain just made together with the selected trees. Keep all original handle edges, even one whose two ends are in the selected trees. The resulting rational component has $d=n+2$ incident flags. The original $n$ are all of weight two. The first and last exits of the chain are the old cusp branch and the last new node, both of weight five. There are $10\le d\le36$ flags and $5+5\le11$, contradicting [ElevenFlagsAudit §2](ElevenFlagsAudit.md).

For the monomial assertion, let $q_i$ run once through each original handle incident to this combined tree, and $u,v$ be the two exits. The required local implication of the flag exclusions is
$$
 F\in \Big(\prod_i q_i^2\Big)u^2v^2
             (q_1,\ldots,q_r,u^4,v^4).
$$
Indeed, after dividing the square floors and setting residual $q_i$ to zero, every pair of residual exponents from zero through three in each exit is forbidden. This uses the squares, the one-flag test and the two-flag test. The ideal extends over further degenerations of both the complement and the central rational factor, as in [HandleFiveAudit §1](HandleFiveAudit.md). The internal smoothing parameters are independent and are nonzerodivisors modulo the displayed residual monomial ideal. Multiplying ordered node equations by units preserves it. Successive first coefficients in these internal variables and in the other handles therefore cannot yield a nonzero term of the displayed forbidden type. This argument does not exchange arbitrary higher Taylor coefficients.

## 5. A separate stronger two-flag test

At every $10\le d\le40$ the list $(x,3,2^{d-2})$ is excluded through $x=d-2$. At $d=10$ this is already the sum-eleven bound. At each higher valence proceed in increasing $x$ starting at three. This ensures all componentwise predecessors vanish, also in the case of loop mates. Vary $x$ alone. At an ordinary flag a pole $t$ needs a new weight $x+2-t\ge d-2$ by the preceding valence and the single-flag result. At the other three the stable weight is at least $d+2$ by $P(d-1,d+1)$, so the ordinary order is at least $d-1-x$. For $x=d-2$ the required differential degree gives
$$
                 2x\le 2(d-2)-(d-1-x)=x+d-3 ,
$$
which is impossible. At $x=d-3$ at most $d-2$ simple poles are available, and at smaller $x$ none are available. These tests also contradict degree. The same ordered chart and complement conventions as in ElevenFlagsAudit apply.

For instance, on a smooth elliptic fiber $k$ terminal roots with $n\ge9$ labels of which exactly one has weight three yield an outgoing weight $n+k+1-e'$ with $e'$ the excess inside these trees. Here $d=n+1$, so the new exclusion applies when $e'\ge k+2$. It does **not** exclude every cluster with one raised label. With no excess, its outgoing order exceeds the proved cutoff. The cusp argument avoids this loss.

## 6. Two raised labels and either remaining last order

This is a separate extension for review. I obtain contradictions also for
$$
                  (2^{18},3,c),\qquad c=3,4 .
$$
It uses §5 and a small integer enumeration [four_raised.py](four_raised.py). Work with the elliptic symbol before the final cut, with 36 ordinary labels and two raised labels of weight three. The initial modular weight after division by the discriminant is $90-12c$. Call the raised positions the two anchors. Their mutual diagonal order starts at least $18$.

### Step I. Remove poles between ordinary positions only

Choose the highest order among such poles at each step, breaking ties by least sum of block sizes. Stop when no two ordinary groups have a mutual pole. An ordinary group $A$ now has size $a$, excess $e_A$ and weight $w_A=a+1-e_A$. We have
$$
                   1\le a\le8,\qquad 0\le e_A\le a-1 .
$$
The weight is at least two by the node floor. A group with $a\ge9$ would contradict $P(a+1,a+3)$ at the rational tree with its one outgoing flag. All ordinary labels are still present. Here and below the monomial interpretation includes trees, as in §4 and [HandleFiveAudit §1](HandleFiveAudit.md).

A pole of $A$ at either anchor has order at most $w_A$. Indeed the stable order of that collision is at least three. Just before the weight-three cut, the collision node becomes a nonseparating edge on restoring the raised pair, since its mate sits on the other side of the cut. Thus it has the same floor three on the eighteen-pair symbol as the raised handle. Independent earlier group extractions retain this floor. Restoring the ordinary labels on the tree does not change which side contains the other raised branch.

For two different ordinary groups $A,B$ write $a,b$ for their sizes, $e,f$ for their excesses and $m$ for the number of original pairs joining them. The diagonal order is bounded below by
$$
\begin{aligned}
 Z_0(A,B)&=
 \begin{cases}
  2+e+f&\text{if }a+b\ge9,\\
  0&\text{otherwise},
 \end{cases}\\
 Z_m(A,B)&=\max\{Z_0(A,B),10m-2ab,9-2\min(a,b)-e-f,
                    10-a-b-e-f\}\quad(m>0).
\end{aligned}
$$
For the first line apply $P$ on their combined tree. The outgoing weight must be at least $a+b+4$ and the two input weights sum to $a+b+2-e-f$. Next, the original cross orders contribute at least $8m-2(ab-m)$. The estimate of §2 on one shared mate costs at most $2\min(a,b)-1+e+f$, and the crude estimate counting every step on both paths costs at most $a+b-2+e+f$. Each is subtracted from eight. Because only ordinary mergers occur here, the competing pole in each mate estimate is always allowed by the rule.

Any internal pair inside $A$ requires $a+e\ge11$. To bring its mates into their first common merger, previous losses had to exceed eight and they cost at most $a-2+e$. For every ordinary group,
$$
             \sum_{B\ne A} Z_{m(A,B)}(A,B)\le 2w_A-1 . \tag{1}
$$
Indeed varying its position on a general elliptic curve gives an elliptic function with poles only at the two anchors, of orders at most $w_A$ each. Equality with $2w_A$ would prescribe the entire divisor on independent general positions. Its sum in the elliptic group could not be zero identically, since at least one prescribed zero has strictly positive multiplicity. This is the elementary necessary condition for a principal divisor. The same reasoning works after fixing any origin, since a degree-zero sum is invariant under translation.

At most two groups are singletons. For such a group the mate must be in some $B$ with $f\ge4$ by (1), since the zero costs at least $7-f$ and the budget is three. Every such $B$ has size at least five. Two of them would force order at least ten between them by $Z_0$, whereas their individual budgets are at most $2(8+1-4)-1=9$. Thus they are all the same $B$ if there are any singletons. For $b\ge7$ every other nonsingleton would cost at least six against $B$, so at most one such other nonsingleton could occur. At most $b$ singletons could then have mates in $B$, accounting for at most $8+8+8<36$ labels altogether. For $b\le6$, $f\le5$ and the budget is at most five, while each singleton costs at least two against $B$. This proves the claim.

### Step II. Remove ordinary poles at the two anchors

Never join the anchors at this step. Repeatedly choose a highest-order pole of an ordinary group against either anchor and take its leading coefficient. Keep calling the new position that same anchor. Let $Q_i$ be the family of ordinary groups assigned to anchor $i$, with $n_i$ original labels, $k_i$ groups and $E_i=\sum_{A\in Q_i}e_A$. Let $D_i$ be the sum of $l-1$ over these new mergers. The remaining ordinary positions still have no mutual poles and a remaining group's pole order at either anchor cannot increase. At the end all unassigned groups are independent of their positions by regularity on a compact elliptic fiber.

The order between the two anchors drops by at most the chosen cost $l$ at each step, by comparison with the competing pole of that same group at the other anchor. At the end a positive order between the anchors is impossible since this would leave no poles at all. It follows that
$$
             18\le (k_1+D_1)+(k_2+D_2). \tag{2}
$$
The final weight on anchor $i$ is $n_i+3-E_i-D_i$, at least three by the nonseparating floor. If $n_i\ge8$, the rational tree around that anchor has $d=n_i+2$ flags, one original three, $n_i$ ordinary labels and that outgoing weight. Section 5 requires the outgoing weight to exceed $n_i$. In particular
$$
                 E_i+D_i\le
                 \begin{cases}
                   2&n_i\ge8,\\
                   n_i&n_i\le7 .
                 \end{cases} \tag{3}
$$

Finish any pole between the two anchors. The groups not assigned at Step II remain independent and unmerged. Indeed the elliptic function was already independent of those positions. If $C$ is the total cost so far, $C\ge19$ by (2) and at least one merger in Step I. Without such a merger the original zero of order eight for an ordinary pair would violate (1). The first nonzero terminal cusp order $c'$ satisfies
$$
                 c\le c'\le c+\lfloor(90-12c-C)/12\rfloor\le5
$$
by dividing the final modular form by the discriminant to its actual cusp order. The cusp argument of §§3–4 works identically with $c'$ in place of five. It would give two flags of total at most ten. Hence at most **seven** original labels remain unassigned, and $n_1+n_2\ge29$.

Write $t$ for the number of Step I groups with zero excess. For any family $k_i-E_i$ is at most its number of such groups. Equations (2)–(3) give $t\ge14$ if both $n_i\ge8$ and $t\ge9$ otherwise, since at most one $n_i$ is small.

### Step III. The integer check and the large family

[The script](four_raised.py) enumerates all sorted lists of pairs $(a,e)$ satisfying the Step I ranges, total size 36, at most two singletons and at least nine groups with $e=0$. For each, reserve the lower bounds $Z_0$ in (1). Allow $a$ labels at each group. Match the labels of the first remaining group among the others, allowing every possible number $m$ of matches to each group and spending $Z_m-Z_0$ once from the remaining budget of **each** endpoint. Allow any even number left over as internal pairs if $a+e\ge11$. Discard that first group and repeat with the residual label counts and budgets. This gives exactly the necessary numerical matching test described here, with no demand to realize the merger histories or the divisors.

There are 176,576 lists. The numbers passing this test are
$$
\begin{array}{c|rrrr|c}
t&9&10&11&12&\ge13\\ \hline
\text{profiles}&201&70&18&3&0 .
\end{array}
$$
This rules out two large families. The larger one, say $Q$, contains at least $29-7=22$ labels. At least four original pairs must have both ends in $Q$, since at most fourteen labels have their mate outside it.

There can be no internal pair within a single member of $Q$, since $a+e_A\le8+2<11$. For two groups $A,B$ of $Q$ sharing a pair, suppose $A$ merges first at cost $l_A$ and $B$ later at $l_B$. Just before the first merger the pole of $B$ at that anchor has order at most $l_A$ by maximality. The merger subtracts at least $Z_m$ from that pole bound. It cannot increase afterwards, so
$$
                     Z_m(A,B)\le l_A-l_B\le D_Q\le2-E_Q. \tag{4}
$$
The mate bound $9-2\min(a,b)-e-f$ consequently gives $a,b\ge4$. For $a=b=4$ the bound $10-a-b-e-f$ gives $Z_m\ge2-e-f$. If either is larger then $Z_0\ge2+e+f$.

There is a minor equality issue in (4) when both sizes are four. To handle it, first note the following simple-pole restriction. **Any three members assigned to one anchor at simple poles have total size at most eight.** At the time of the first of these three assignments every pending ordinary pole at either anchor has order at most one. For three ordinary groups of total size $n\ge9$ their simultaneous collision at a general point must have ordinary order at least one. In fact the outgoing stable weight is at least $n+4$ by $P$, whereas their input weights sum to at most $n+3$. Their mutual diagonals are regular. Clear the simple poles at the chosen anchor for all pending groups. Locally the resulting regular numerator vanishes on the triple diagonal, since it vanishes there away from the anchor and the triple diagonal is irreducible. Taking simple coefficients amounts to restricting that numerator at the chosen anchor. Any intervening assignments also have at most simple poles at the distinct anchors, and the three eventually coincide. This would give zero.

Now suppose a shared pair has sizes four and four. The estimates give $l_A-l_B\ge 2-e-f$ and $D_Q+E_Q\le2$. If $E_Q=1$ or $2$, at most one assignment in $Q$ has cost greater than one. The simple-pole restriction leaves at most one size-four-or-larger member among the simple assignments, since $Q$ has at least $22$ labels and at most eight per member. More explicitly, if there are only two simple members and at most one higher assignment, both size-four members together with the last member give at most sixteen labels. With at least three simple assignments the assertion follows by adjoining any third to two of size at least four. Thus all four required pairs would join these same two groups of size four, forcing $Z_m\ge40-32=8$, impossible. If a pair instead uses sizes summing to at least nine, (4) requires $E_Q=0$ immediately.

It remains that $E_Q=0$. Every shared pair then needs the earlier cost at least three, hence exactly three by (3). All other assignments in $Q$ have cost one. If all sizes are at most four, the simple-pole restriction again leaves at most one other size-four group. Four pairs between the two size-four groups are impossible as above. Therefore $Q$ is a sublist of the zero-excess groups with total size at least 22, largest size at least five and second largest at least four. Removing its largest group must leave the three largest remaining sizes with sum at most eight, if three remain. Indeed removing a largest group minimizes this sum, and the actual cost-three removal already satisfies this bound.

The last loop of the script checks exactly this sublist condition on the 292 remaining lists. **There are no such sublists.** This completes the two-anchor exclusion under the stated inputs. The two-anchor pole budget (1) and the comparison in (2) do not carry over as stated to four raised labels.

## 7. A restriction before the eighteenth cut

This observation concerns $m_{18}\ge3$ once the first seventeen orders are two. It uses the plane-quartic pencils of [TwoMoreHandles](../Notes/TwoMoreHandles.md). This section is independent of §§1–6 and the longer flag recursion. On the genus-three coefficient with seventeen ordinary pairs, at most **one** successive order-two merger is possible if each merger joins different trees. In particular every two disjoint weight-two mergers using four separate original pairs are forbidden. The order-three argument in [QuarticClosure](QuarticClosure.md) then finishes the genus-three test. See [the independent check](QuarticVerification.md).

Initially count each original loop on the main component as an edge with two external flags. A collision of two marks from different pieces creates a rational trivalent vertex joining the two pieces, and a new outgoing edge. If the first stable exponent is two, extract that coefficient. All edges of the resulting tree have weight two. Trivalent tails have constant factors, and the genus-three coefficient retains weight two at every mark and order at least three at the irreducible divisor.
A tree with $d\ge10$ external flags has $d-2\ge8$ trivalent vertices. Choose any **eight connected vertices**. Their ten exits lead to a connected complement. Indeed every tree branch remaining off this connected subtree attaches to it only once, and has at least one terminal edge to the main component by trivalence. Each exit is a distinct edge. Smoothing internally on either side gives a rational component attached at ten nodes to a curve of genus $20-(10-1)=11$. On this cut every monomial must have total exit order at least 24, by the [basic genus-eleven K3 pencil](../Notes/Genus18.md#3-genera-13-through-16). In detail, the first nonzero total normal symbol at a general cut, with a fixed general rational factor, gives a nonzero component on the genus-eleven side retaining its nonseparating order two. For total exit order $S$ the degree bound is $144+S-2\cdot84\ge0$. The ideal of the ten ordered exit parameters to power 24 persists under internal degenerations as in §4. Ten squares cannot survive. Thus after $t$ such mergers the pieces have
$$
             2\le d_i\le9,\qquad \sum d_i=34-t,\qquad
             \#\{i\}=17-t,
$$
and $t\le14$. Choose the mergers until none between different pieces can continue. At that stage the floor for every cross between different pieces is at least three by maximality.

A collision of two flags of the same piece of size $d$ has stable floor
$$
                         s_d=\max(2,16-2d).
$$
For $d=2$ this is the original mate bound. For $3\le d\le6$, the new bubble and the old tree have genus one with $d-1$ exits. The total order on those exits is at least twelve by the cubic pencil through $d-1\le5$ base marks. This is the same exit-ideal argument as in [FlagReview](FlagReview.md), with up to five prescribed general points on a smooth cubic. Independent evaluations on the degree-nine restriction allow this many base points, and general choices give transverse base loci and a Lefschetz pencil. The remaining $d-2$ exits already spend $2(d-2)$, proving the bound. For higher $d$ only floor two is used. It would be erroneous to exclude a same-piece merger by counting an additional independent handle. The graph still has first Betti number seventeen.

If two distinct pieces have sizes $a,b$ with $a+b\ge11$, their collision at order $x$ gives a rational tree of $a+b-1$ external flags with all but the outgoing $x$ equal to two. Choose eight connected vertices **including the new vertex**, starting with that vertex and successively adjoining neighbors. The new outgoing edge goes to the main component. As above, this yields ten exits to a connected complement, with nine square exponents and $x$. Thus $x\ge24-18=6$. This argument is about the entire first coefficient on the new divisor.

For $2\le t\le13$ use $k_i$ disjoint moving pairs within piece $i$, $0\le k_i\le\lfloor d_i/2\rfloor$, one general line per pair. Fix the other $34-t-2\sum k_i\le13$ marks at base points. With every position charged initially at the fixed cost two, a moving pair changes the cost by $5+(4-s_d)/2-4$. The four crosses between two pairs in the same piece cost at most $(4-s_d)/4$ and between different pieces at most $1/4$. Thus four times the upper degree before subtracting the nonseparating cost is
$$
       4(104-2t)+\sum_i\left((12-2s_{d_i})k_i
                   +(4-s_{d_i})\binom{k_i}2\right)+\sum_{i<j} k_i k_j.
$$
[forest_lines.py](forest_lines.py) minimizes this over the allowed moving pairs and then maximizes over every partition of the indicated size. In order from $t=2$ through $13$ the maxima are
$$
       322,\ 315,\ 312,\ 312,\ 312,\ 312,\ 312,\ 309,\ 307,\ 307,\ 318,\ 319.
$$
All are less than $4\cdot27\cdot3=324$.

At $t=14$ the three sizes sum to twenty, and the largest is at most nine. Every two sizes therefore sum to at least eleven, giving floor six across different pieces. Choose one moving pair in each, and a second pair on the smallest piece if its size is at least four, otherwise on the largest. There are twelve fixed marks. In the formula for four times the degree replace the last coefficient $+1$ by $-2$ since the cross floor is six. For the ordered triples
$$
 (2,9,9),(3,8,9),(4,7,9),(4,8,8),(5,6,9),(5,7,8),(6,6,8),(6,7,7)
$$
the largest upper degree is $318/4<81$. This proves the claimed restriction. At zero and one such mergers the same optimization reaches only $84.5$ and $82.5$ in unscaled degrees, both above the required 81. [QuarticClosure](QuarticClosure.md) treats those cases.

## 8. A test that does not replace the flag bounds

At Step I of §6 there is a stronger necessary elliptic degree condition. Use a translation differential to make the symbol a function on the fixed elliptic fiber. Let $w_i$ be the root weights, $Z_{ij}$ lower bounds on their mutual ordinary orders, and let $a,b,t_i$ now denote integer velocities of the two anchors and the ordinary roots. Translate every position from a general starting tuple by that velocity times a common elliptic parameter. The degree of the pulled-back diagonal is the square of the velocity difference. The orders imply
$$
 \sum_i w_i\big((t_i-a)^2+(t_i-b)^2\big)
       \ \ge\ 18(a-b)^2+\sum_{i<j}Z_{ij}(t_i-t_j)^2.
$$
A general translate avoids containment in the divisor. Effective residual zeros can only improve the inequality. By homogeneity this holds also for real velocities. In particular the matrix $2\operatorname{diag}(w_i)-L_Z$ is positive semidefinite, where $L_Z$ is the graph Laplacian with edge weights $Z_{ij}$. Testing just coordinates $i,j$ against their common diagonal gives $Z_{ij}\le 2w_iw_j/(w_i+w_j)$. Setting the anchors to opposite velocities and every ordinary root stationary gives $\sum_i w_i\ge36$.

Here is a control on these inequalities. Take nine groups of size four and excess one each. Use binary trees with two initial pair mergers of cost one and final cost two, so all leaf paths have cost three and each root has weight four. In the cycle of nine groups put two mate pairs on every cycle edge. The path bound on each such edge is $8-3-3=2$. Take these lower bounds and zero elsewhere. In the displayed inequality the difference is exactly
$$
                         2\sum_i(t_i+t_{i+1}-a-b)^2 .
$$
Even the corresponding elliptic function exists on a fixed smooth fiber. Writing $x_i$ for root positions, $p,q$ for anchors and $\theta$ for the odd theta function on its universal cover, use
$$
 \frac{\theta(p-q)^{18}
       \prod_i\theta(x_i-x_{i+1})^2\theta(x_i+x_{i+1}-p-q)^2}
      {\prod_i\theta(x_i-p)^4\theta(x_i-q)^4}.
$$
All powers are even, and the preceding square identity cancels the exponential multipliers under every period translation. The extra factors in the numerator give effective zeros.

This is a test on the **postulated root positions only**. It does not realize an earlier section or the sequential merger history. Indeed, taking two nonadjacent roots simultaneously to $p$ gives ordinary order $-8$ and hence stable order $3+4+4-8=3$. There are eight original ordinary labels and one original three on the proposed rational component. This violates the two-flag exclusion already at valence ten. Thus the degree inequalities alone cannot substitute for the flag tests here.
