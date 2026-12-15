# Two anchors on the elliptic normalization

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review of [FourRaised §6](FourRaised.md) and [CuspAudit §§4–7](CuspAudit.md). I find the exclusion valid for all three lists $(2^{18},3,c)$, $c=3,4,5$, conditional on the stated ordered-symbol rules, $P(d,d+2)$ and the two-flag exclusions. The covering-pencil and K3 inputs are outside this check. The argument below uses the alternative simplification by distributing simple residues between the two anchors. It avoids the profile enumeration, the strict Abel bound, the singleton count and the separate family cases.

## Bounds needed before choosing the simple residues

Use the two stages of FourRaised §6. In Stage I keep the maximum pole and minimum size-sum tie rule. Each resulting ordinary group $A$ has size $1\le a\le8$, excess $0\le e\le a-1$ and root weight $w_A=a+1-e$. Indeed the node floor gives $w_A\ge2$, and a larger group violates $P(a+1,a+3)$. Its pole at each anchor is at most $w_A$ because restoring the raised pair makes this collision node nonseparating on the genus-two symbol of order three. The two nodes have independent parameters. If no Stage I merger occurred, a single ordinary label would have a mate zero of order at least eight but total pole degree at most four.

For groups $A,B$ sharing a pair, of sizes $a,b$ and excesses $e,f$, the mutual order is at least
$$
                 9-2\min(a,b)-e-f .
$$
The initial mate zero has order at least eight. Maximality limits the loss at each merger to its cost $l$. For $a\le b$ the first path has at most $a-1$ mergers. The second has at most $a$ while its prior size is at most the opposite size. When its prior size is larger the competing pole has order at most $l-1$ by the tie rule. This proves the estimate. The mutual orders of pending groups never decrease in Stage II, and a pending group's poles at either anchor never increase.

Call a Stage II assignment simple if its pole order $l_A$ is one and heavy otherwise. For the groups $Q_i$ assigned to anchor $i$ let $D_i=\sum_{A\in Q_i}(l_A-1)$, $E_i$ be the sum of group excesses there, and $n_i$ its ordinary label count. A side is large when $n_i\ge8$. The two bounds used below are
$$
       \sum_{A\in Q_1\cup Q_2} l_A\ge18,\qquad E_i+D_i\le2\quad(n_i\ge8).
$$
Each assignment loses at most its cost from the original anchor zero of order at least eighteen by maximality. A positive terminal order there would leave an everywhere regular elliptic function with a zero. For the second bound the outgoing weight $n_i+3-E_i-D_i$ must exceed $n_i$ by the stronger two-flag test at $d=n_i+2$. In this test the ordinary collision bound is $t\le x+4-d$ on a positive pole, and the zero against the other three has order at least $d-1-x$. At $x=d-2$ even the maximum net pole degree $2(d-2)-1$ is too small. At $x=d-3$ even the $d-2$ available powers are too few. The lower cases have no poles. This checks the induction from valence ten.

## The cusp with unassigned groups

After Stage II the scalar is independent of the unassigned positions by regularity on each general smooth elliptic fiber. Finish a pole between the anchors if present. There is always at least one remaining root carrying a raised label. The total cost $C$ includes at least one Stage I merger and at least eighteen units in Stage II. The modular form before removing the actual cusp power has weight $90-C$, so
$$
          c\le c'\le\lfloor(90-C)/12\rfloor\le5.
$$
The upper bound uses the discriminant and holds even when the original cusp order increases during the extractions.

If $n\ge8$ labels were unassigned, make a rational cycle on the terminal genus-one factor, placing each unassigned root on its own successive component and leaving the raised root or roots on the complementary component. This is stable even for a single unassigned group and a single remaining raised root. The position-independent form times the evaluations of the invariant differential to the root weights equals the stable section by agreement on smooth curves. Each evaluation is a unit at the chosen point since the dualizing differential is a nonzero multiple of $dz/z$ on each cycle component. The discriminant has multiplicity one on each cycle-edge divisor, checked at its generic point. Dividing by its actual power $c'$ leaves a unit. Hence each cycle parameter occurs to exactly $c'$ simultaneously.

After smoothing only the internal edges of the selected chain and trees, its valence is $n+2\le38$. The two distinct exits have sum $2c'\le10$. The forbidden rectangle in ordered coordinates gives the ideal
$$
       \Big(\prod q_j^2\Big)u^2v^2(q_j\text{ for all }j,u^4,v^4)
$$
with one $q_j$ per incident original handle, even for two ends on the chain. Interior parameters are nonzerodivisors modulo this ideal, so the earlier extractions preserve it. Taking the $q_j$ squares precludes the simultaneous orders $c',c'$ just found. Thus $n_1+n_2\ge29$.

## Reassigning simple residues

Fix one anchor as origin and a nonvanishing invariant differential $\omega$ on a general smooth elliptic fiber. Suppress the Hodge frame. All assignments of order above one precede the first simple assignment. From that moment every pending variable $x$ has at most simple poles at the two distinct anchors $\alpha,\beta$ and no others. If chosen, $f(x)\omega(x)$ has opposite nonzero residues there. In translation frames these are exactly the two merger coefficients up to fixed nonzero trivalent normalizations. This identity holds as a function of all remaining positions. Keep each anchor position unchanged on receiving a group. Changing its destination therefore changes the remaining scalar by a nonzero constant, leaving every later maximal choice available. The root weights can differ between histories, but their total Hodge weight is unchanged. The original heavy assignments stay fixed.

Any three simply assigned groups have total size at most eight. Redirect them to the same anchor. At the start of the simple stage, their simultaneous collision away from the anchors, if of size $n\ge9$, needs stable order at least $n+4$ by $P(n+1,n+3)$. Their weights sum to at most $n+3$. Thus the ordinary scalar vanishes on the triple diagonal. Near the final corner clear one local anchor factor for each variable to be assigned, using its chosen destination. The numerator is regular by absence of mutual poles and normality of the smooth product. It still vanishes on the whole triple diagonal by density. Taking all simple coefficients evaluates this numerator, up to units, so the result would be zero. This proof allows intervening assignments at either anchor. All heavy assignments were completed before clearing the factors.

Each side has at most sixteen labels in heavy assignments. If its original final size is large, $D_i\le2$ gives at most two heavy groups, each of size at most eight. Otherwise it has at most seven labels. Redistribute the simple groups to make both sides large. If one heavy subtotal is below eight, it can receive enough groups since its subtotal plus all simple labels is at least $29-16=13$. Stop on first reaching eight, at most fifteen, and send the rest opposite. The opposite side has at least fourteen. If both heavy subtotals are already large, any distribution works.

In this history $\sum D_i\le4$, so at least fourteen groups were assigned, at most four of them heavy. Of the at least ten simple groups at most two have size three or more by the triple restriction. At least eight simple groups therefore have size at most two.

For any such $A$, no mate lies inside $A$ since a mate pair alone cannot merge at a pole. If a mate lies in another assigned group $B$, then $f\le2$ by the balanced bounds. Their mutual zero has order at least
$$
           9-2a-e-f\ge7-2a-e\ge a+1-e=w_A .
$$
Before the earlier assignment the later group's pole at the receiving anchor is at most $w_A$. This is the original cap if $A$ is later, and maximality gives at most one if $B$ is later. The merger kills this pole permanently. Yet the later assignment is simple and needs a pole at both anchors. Thus each of these at least eight labels has a distinct unassigned mate, contradicting the cusp bound of seven.
