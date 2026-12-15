# A boundary vanishing problem in genus twenty

*Classical research article · 15 December 2026 · AI-generated draft for independent review*

## Abstract

We study sections of the twelfth power of the Hodge determinant on the stack of stable curves of genus twenty. Must a section vanishing to order at least two on the irreducible boundary be zero? We reduce this question to a local assertion about ten branches on a rational component and the covering properties of certain pencils. The main outstanding verification concerns the proposed proof of the local assertion using linear systems on K3 surfaces. The pencils force the first eighteen successive nonseparating orders to equal two. On the last elliptic curve the residue theorem lets us choose the positions at which to take simple pole coefficients. Two counts of the remaining marks are then incompatible.

## 1. Statement and motivation

Work over $\mathbb C$. Write $\lambda$ for the Hodge determinant, $\psi_i$ for a cotangent line and $\Delta_{\mathrm{irr}}$ for the irreducible boundary. We use additive notation for line bundles and measure orders in the smoothing parameters on the stack. The statement under consideration is

$$
H^0\!\left(\overline{\mathcal M}_{20},12\lambda-2\Delta_{\mathrm{irr}}\right)=0. \tag{1}
$$

Why study this particular space? In the setting of [Carpi and Codogni, Theorem 8.1 and Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=46), a holomorphic vertex operator algebra of central charge 24 has partition sections of $12\lambda$. Suppose two such algebras have zero weight-one space and their normalized partition sections agree through genus 19. Consider the difference in genus 20. In a common sewing frame at a nonseparating node, the constant term agrees by the genus-19 hypothesis. The linear term vanishes in each theory because the weight-one space is zero. The difference therefore lies in (1).

Thus (1) would give equality of the **entire** genus-20 sections and all their sewing coefficients. It would apply in particular to comparison with Moonshine, subject to the earlier proposals [through genus 18](../Notes/Genus18.md) and [in genus 19](../Notes/Genus19Proof.md). Equality up to this genus leaves the uniqueness of Moonshine open. There are no external marked insertions in (1).

**Reduction theorem.** Assume the ten-branch assertion in §2 and the covering properties of the pencils in §3. Then (1) holds.

The geometric reduction uses neither a vertex algebra nor the conclusion of the genus-19 argument. We give the geometric inputs separately so that one can test them without accepting the rest of the paper. The [verification guide in §8](#8-verification-guide) identifies the additional arguments needed for an unconditional proof.

## 2. Orders at a node

Let $F$ be a putative nonzero section, viewed as a section of $12\lambda$ with its boundary zeros retained. Its order is at least two at **every** boundary divisor. For the separating divisors this follows from [Farkas and Popa, Theorem 1.1](https://arxiv.org/pdf/math/0305112#page=2) applied to the residual divisor after all boundary components have been removed. The [specialization to genus twenty](../Notes/Genus20Test.md) gives at least 12 at the elliptic tail, at least 24 for splits with smaller genus 2 through 9, and at least 21 even in the exceptional $10+10$ case.

**Leading coefficients.** Work on a local deformation chart with branches labelled. Each node has a smoothing parameter, unique up to a unit. Its conormal line is the tensor product of the cotangent lines on its two branches. The Hodge determinant pulls back to the product on the components up to a constant determinant from the ordered graph. See [Arbarello and Cornalba, Lemmas 1.3–1.4](https://arxiv.org/pdf/math/9803001#page=4) and [Graber and Pandharipande, Appendix A](https://arxiv.org/pdf/math/0104057#page=17).

At a nonseparating node, divide by the smoothing parameter raised to the actual order of vanishing and restrict to the gluing source. Repeat on the normalization. After $b$ steps there is a nonzero section on $\overline{\mathcal M}_{20-b,2b}$ of

$$
12\lambda+\sum_{i=1}^{b}m_i(\psi_{i,+}+\psi_{i,-}),
\qquad 2\le m_1\le\cdots\le m_{20}. \tag{2}
$$

We call $m_i$ the weight of the two points introduced at the $i$th cut and call these points mates. The orders are nondecreasing because the known factors at two independent nonseparating nodes divide simultaneously. Dividing by one factor and restricting preserves the other.

A collision of two marks of weights $a,b$ creates a rational tail. Call the vanishing order at its attaching node the *stable order*. In cotangent frames on the smooth curve the order on the ordinary diagonal is the stable order minus $a+b$. Indeed in the rescaling $z=z_0+t u$ the two differentials contribute $t^{a+b}$ in relative cotangent frames. At a pole of ordinary order $\ell$, the leading coefficient therefore replaces the two points by a mark of weight $a+b-\ell$. The three-pointed tail has no moduli.

**Lemma 1.** The stable order for mates of weight $a$ is at least $12a-12$. For marks of different original pairs it is at least the larger weight. Moreover, if a genus-one subcurve has $k\le5$ attaching nodes and no other marks, the total order in the $k$ attaching parameters of the original section is at least twelve.

*Proof.* Just before cutting the handle of weight $a$, consider an unmarked elliptic tail and let $s$ be the order at its attachment. On the elliptic factor the leading coefficient has class $12\lambda+s\psi$ and retains order at least $a$ at the cusp. A plane cubic pencil gives $12+s\ge12a$. Cutting the nodal elliptic tail gives the mate collision. For different pairs, just before the later cut the collision node is itself nonseparating after identifying the two ends of that cut. Both smoothing parameters carry the later order.

For the last assertion take the first nonzero homogeneous term in the attaching parameters. On the ordered gluing source choose a nonzero component with exponents $s_1,\ldots,s_k$, fixing the complementary data generally. A plane cubic pencil with $k$ general prescribed base points gives $12+\sum s_i\ge24$ because the nonseparating double zero persists. These pencils cover the pointed elliptic curves since the restricted degree-nine series has projective dimension eight. The assertion at more degenerate curves follows by vanishing of the lower normal terms on the entire gluing source. $\square$

**The ten-branch assertion (geometric input).** On a rational component write one weight at each incident branch. A self-node contributes its exponent twice, once on each branch. For ten branches the following lists of local monomials in $F$ are excluded, with all unlisted weights equal to two.

* All weights equal to two, or a single exceptional weight $3\le x\le12$.
* Two exceptional weights $x,y\ge3$ with $x+y\le11$.

The assertion includes any configuration of the complement. Its precise meaning is ideal membership. Divide out the square of each incident smoothing parameter once per edge. This reduces each exponent by two, including at a self-node. The forbidden range is downward closed. The germ lies in the monomial ideal generated by the complementary range. For instance, for two distinguished attachments $u,v$ to the complement, each incident only once at the rational component, and other distinct incident edges $q_i$, exclusion through weights five on both distinguished edges gives

$$
 F\in u^2v^2\Big(\prod_i q_i^2\Big)(q_1,\ldots,q_r,u^4,v^4). \tag{3}
$$

This formulation avoids assigning intrinsic meaning to arbitrary higher Taylor coefficients. The ideals are invariant under unit changes of parameters. They persist when the central component breaks into a tree, retaining its original incident edges. In an ordered chart each additional internal smoothing variable acts injectively modulo the ideal, so the inclusion after inverting those variables implies the original inclusion. This also allows intervening leading extractions in independent variables. See [the local ideal calculation](../Calculations/CuspAudit.md).

**Lemma 2.** For every $10\le d\le40$ the corresponding exclusions on a rational component of $d$ branches are

1. all twos, or one exception through $d+2$,
2. two exceptions of sum at most eleven,
3. one three and a second exception through $d-2$.

*Proof.* Induct on $d$. Within each range test the lists in increasing order, so the strictly smaller componentwise terms are already zero. A hypothetical first nonzero coefficient can be tested by varying one point of weight $x$ with the others general and fixed. In ordinary frames this gives a meromorphic $x$-differential on $\mathbf P^1$ of degree $-2x$. At each collision apply the smaller-valence exclusion on the remaining sphere before extracting any powers of edges internal to its complement.

For all twos a pole produces a single new weight at most three, impossible at $d-1$. For one exception $x$ a pole of order $t$ requires $x+2-t\ge d+2$. There are no poles for $x\le d$, at most $d-1$ pole powers for $x=d+1$, and at most $2(d-1)$ for $x=d+2$. All three bounds contradict the degree.

For two exceptions $x\ge y$ of sum at most eleven, varying $x$ gives at most simple poles at the $d-2$ ordinary marks. At $y$ the order is at least $d+2-x-y$ by part 1 at $d-1$. Thus $2x\le x+y-4$, impossible. This also applies to two ends of one loop.

Finally for $(x,3)$ with $x\le d-2$ a pole at an ordinary mark requires $x+2-t\ge d-2$. At the three there is a zero of order at least $d-1-x$. For $x=d-2$ this leaves at most $2(d-2)-1$ net pole powers. For $x=d-3$ only simple poles are available, and below it none. Each case contradicts the degree. $\square$

## 3. Moving points in a pencil

We assume the existence of Lefschetz pencils on rational surfaces with the following data and the covering and transversality properties specified below. Here $h$ is the genus of the normalization, $D$ the degree of the plane model and $\delta$ the degree of the nonseparating boundary. The last column gives the number of general fixed marks allowed.

| $h$ | Plane model | $D$ | $\deg\lambda$ | $\delta$ | Fixed marks |
|---:|---|---:|---:|---:|---:|
| 6 | Sextic with four nodes | 6 | 6 | 47 | 14 |
| 5 | Sextic with five nodes | 6 | 5 | 40 | 11 |
| 4 | Quintic with two nodes | 5 | 4 | 34 | 14 |
| 3 | Smooth quartic | 4 | 3 | 27 | 13 |
| 2 | Quartic with one node | 4 | 2 | 20 | 10 |

The indicated plane nodes are resolved before taking the pencil. We require the families with the specified base marks and moving points to cover general pointed curves, with irreducible one-node singular fibers and the transverse collisions described below.

For genera five and six use $|-2K_S|$ on the del Pezzo surface of degree $h-1$. For genus four start with a curve of bidegree $(3,3)$ on the quadric and project from an additional unmarked base point. A general genus-two curve maps to the stated quartic by a general line bundle of degree four. On the rational surface before blowing up the pencil, the Euler characteristic calculation gives $\delta=e(S)+C^2+4h-4$ for a member $C$. The fixed marks come from the restriction series on a smooth member. A transverse base divisor spans the hyperplane it cuts out, so a general pencil admits an independent subset of the specified size. The incidence of pencils through independent points is a projective bundle on that open set. For the model and coverage calculations see [genera six and five](../Notes/Genus19.md), [four and three](../Notes/TwoMoreHandles.md) and [two](../Notes/SevenTests.md).

Choose one general plane line per moving pair and take the normalized cover of the pencil choosing two distinct intersections in order, of degree $D(D-1)$. For a single moving mark choose one intersection on a separate line. Use the full normalized fiber product and divide degrees by its total degree. Two general points determine a line. Thus a general configuration on a general member occurs, and a general choice of lines avoids the exceptional configurations on that fiber on every sheet.

A fixed point has cotangent degree one. Before collisions the moving cotangent degree is $2-3/D$ by the relative canonical class. The map of a general line to the pencil has $2D-2$ simple branch values, so the normalized collision degree within a pair is $2/D$. For marks on distinct lines it is $1/D^2$ from their intersection. Each collision contributes one to each of the two cotangent degrees on stabilization, and the prescribed stable zero is subtracted. See [the moving line computation](../Notes/Genus19Proof.md).

Write $B$ for the resulting upper bound on degree **before** subtracting the irreducible boundary zeros. A nonzero section of next order $m$ requires

$$
 B\ge m\delta. \tag{4}
$$

Begin with $12h$ and count fixed marks at their weights. A moving pair of mates of weight $a$ contributes at most

$$
 2a(2-3/D)+(12-10a)\,2/D.
$$

For $a=2$ this is $8-28/D$. Two such moving pairs contribute at most $4(4-s)/D^2$ in addition if each of their four cross collisions has stable order at least $s$.

**Proposition 3.** The first seventeen orders in (2) are two.

*Proof.* After fourteen cuts fix the first seven pairs and move the last seven. In genus six a moving pair costs $4-a/3$. Two moving pairs of weights $a\le b$ interact at cost at most $a/9$. The total moving contribution is at most 28, its value at all twos. Each successive level increase affects a terminal segment of $k$ pairs, changing this bound by $k(k-7)/18\le0$. Thus

$$
0\le 72+14m_{15}+28-47m_{15}=100-33m_{15}.
$$

If $m_{15}=3$ even one earlier two saves two in the fixed contribution and gives a contradiction. With all threes, moving nine pairs gives $72+30+27+12=141$, exactly the required degree. There must be a cross of exact order three, since otherwise the cross bound decreases strictly. Take its leading coefficient. Among the twelve intact pairs move eight and fix the remaining eleven marks. Now $B\le72+33+24+28/3<141$. Hence $m_{15}=2$.

In the following tests merge two marks of different intact pairs at a collision of exact order $s=2$ or $3$. Keep the new point and both unused mates fixed. Each merger reduces the total fixed weight by $4-s$ relative to leaving those marks fixed. All subsequent tests on intact pairs retain their lower bounds on disjoint divisors. At the end of a maximal sequence at the current minimum order $s$, every intact cross has order at least $s+1$.

For genus five suppose $m_{16}\ge3$. Move ten intact pairs. If two mergers of order two are possible, stop there. Otherwise take a maximal sequence of at most one. The respective upper bounds are

$$
 60+16+100/3+90/9,\qquad 60+20+100/3+45/9 .
$$

Both are below 120. Thus $m_{16}=2$.

For genus four suppose $m_{17}\ge3$. We need $B\ge102$. Four order-two mergers would leave eight intact pairs to move and give $B\le48+24+96/5+224/25=100.16$. At a maximal sequence of $1\le t\le3$ move ten intact pairs. The bound is $48+24-2t+24+180/25\le101.2$. Thus all initial crosses have order at least three. Two order-three mergers give the same bound $101.2$ with ten moving pairs. Fewer at maximality give $B\le48+24+24=96$ because intact crosses now cost at most zero. This proves the proposition. $\square$

## 4. The eighteenth cut

**Proposition 4.** On the genus-three component $m_{18}=2$.

*Proof.* Suppose $m_{18}\ge3$. By (4) we must have $B\ge81$. For quartics, changing from two fixed marks of weight two to a moving pair with stable collision order at least $s$ changes our bound by $3-s/2$.

**Order two.** Regard the seventeen original pairs as edges with their ends on the main component. When two ends from distinct pieces meet at stable order two, take the leading coefficient. This joins their trees at a trivalent vertex with one new edge to the main component. Continue to maximality. After $t$ steps there are $r=17-t$ pieces with $d_i\ge2$ ends each and $\sum_i d_i=17+r$. The starting degree with all points fixed is $70+2r$. Different pieces now have cross order at least three.

Two ends of the same piece have collision order at least $\max(2,16-2d_i)$. The collision closes a genus-one cycle with $d_i-1$ exits. For $d_i\le6$ the other exits already have weight $2(d_i-2)$ and Lemma 1 applies. For larger $d_i$ use the universal lower bound of two.

* For $4\le r\le13$ move one pair from each piece. This fixes $17-r\le13$ points and changes the bound by at most $d_i-5$ per pair before interactions. Hence by convexity
$$
 B\le70+2r+17-4r+\frac14\binom r2
 =87-2r+\frac{r(r-1)}8\le80.5 .
$$
* For $t=2,3$ move twelve or eleven intact pairs respectively. For $k$ such pairs the change is at most $-3k+\binom k2/4$, giving at most $80.5$ in either case.
* For $t\ge15$ move at most six single points on independent lines to leave thirteen fixed. Each change costs $1/2$ and each interaction at most $2/16$. Thus $B\le74+3+30/16<81$.
* For $t=14$ distribute seven single points as $3,2,2$ among the three pieces. Five interactions are within pieces and sixteen are between pieces. The smallest piece has size at most six. If it has at least three ends, put three there. Its internal order is at least four, saving $6/16$ over the bound with order two. If its size is two, put two there and three in a largest piece. This saves $10/16$ by the mate bound. In either case $B\le76+7/2+20/16<81$.

Thus at most one merger of order two can occur.

**Order three.** If there was an order-two merger, keep its three remaining marks fixed. Otherwise retain all seventeen pairs. Among the available original pairs all crosses have order at least three. Take a collection of crosses with disjoint marked endpoints and call it admissible if the simultaneous coefficient at order three on each divisor is nonzero. Two ends of one pair may occur in different crosses. Since the section is divisible by the product of the chosen cubes, admissibility passes to every subcollection. This is the reason to keep track of individual endpoints.

Before moving marks, the bound is $102$ or $104$ according as the initial merger occurred or did not, minus one per cubic collision. Moving eleven or twelve intact pairs changes it by at most $-77/4$ or $-39/2$, respectively. With cross orders at least four, eleven pairs save 33. The two unused mates from an isolated cubic collision have mutual order at least nine by the two-exit case of Lemma 1. Moving these two as a pair therefore saves at least $3/2$ before interactions.

If the initial merger occurred, two cubic collisions using four fresh pairs would leave eleven intact and give $102-2-77/4=323/4<81$. A maximal admissible collection using each available pair at most once therefore has size at most one. Intact crosses then have order at least four. The saving of 33 is impossible.

Assume now there was no initial merger.

1. Four cubic collisions involving at most six original pairs would leave eleven intact and give $104-4-77/4=323/4<81$.
2. Suppose two cubic collisions involve exactly three pairs. A third on two fresh pairs must be possible, since otherwise eleven intact pairs save 33. The survivors of this third collision have cross order at least four against every intact point by step 1. Move that surviving pair and twelve intact pairs. This gives $104-3-39/2-3/2=80$.
3. If two cubic collisions use four different pairs, a further order-three collision between a survivor and an intact point would contain the forbidden subcollection in step 2. Move the two surviving pairs and twelve intact ones, allowing $1/4$ between the surviving pairs. This gives $104-2-39/2-3+1/4=319/4$.

Once again a maximal admissible collection using each original pair at most once has size at most one, giving the impossible saving of 33. This proves the proposition. For the full fixed-mark counts see [the quartic calculation](../Calculations/QuarticClosure.md). $\square$

**Corollary 5.** We have $m_{19}\le3$.

*Proof.* On the genus-two normalization take a maximal sequence of $t$ order-two mergers involving distinct intact pairs, $0\le t\le9$. Put $r=13-\lfloor t/2\rfloor$, $q=\max(0,r-18+2t)$ and $p=r-q$. Move $p$ intact pairs and $q$ surviving pairs. The latter have mutual order at least ten within each pair by Lemma 1. There are nine or ten fixed points. Intact pairs cost one and surviving pairs two. The interaction costs at most $1/2$, reduced to $1/4$ between intact pairs. Thus

$$
 B\le24+2(36-t-2r)+p+2q+\frac12\binom r2-\frac14\binom p2 .
$$

For $t=0,\ldots,9$ these bounds are $76.5,74.5,72.5,70.5,72.25,76.5,76.75,79,77.75,78$. Every bound is below $4\cdot20$. $\square$

## 5. On the elliptic normalization

We have 38 points on an elliptic curve. Put $b=m_{19}\in\{2,3\}$ and $c=m_{20}\ge b$. There are 36 marks of weight two and a pair of weight $b$. Use the translation differential to identify the cotangent lines with the Hodge line. Divide by the $c$th power of the modular discriminant. The result has weight

$$
 W=12+72+2b-12c. \tag{5}
$$

On a smooth fiber it is a meromorphic function of the positions, up to a constant line. It is regular at the generic cusp for distinct smooth positions. Its only possible fiber poles are diagonals. We can work with one point as origin or pull back to the full product of the elliptic curve with itself as many times as there are marks.

At a pole of order $\ell$ take the first nonzero coefficient, merging the two positions into one root. Its weight is the sum of the old weights minus $\ell$. This operation lowers the modular weight by $\ell$. Write $\nu(A,B)$ for the order on the ordinary diagonal between the roots carrying label sets $A$ and $B$, positive for a zero and negative for a pole. Merging $A$ with $B$ gives

$$
 \nu(A\cup B,C)\ge \nu(A,C)+\nu(B,C). \tag{6}
$$

Indeed remove all local diagonal factors, then restrict the regular residual function. Orders between untouched positions cannot decrease. The same argument over the smooth locus of the nodal cubic retains regularity at the generic cusp. When there are no poles left, the function is constant in the positions by compactness. The remaining nonzero holomorphic modular form has nonnegative weight. Thus the sum of all pole orders used cannot exceed $W$.

**Lemma 6.** The case $b=2$ is impossible.

*Proof.* Exhaust poles between single marked points, obtaining blocks of size two and remaining singletons. No two remaining singletons have a mutual pole. While a singleton remains, it has a zero against the block containing its mate. Indeed the initial mate zero is at least eight. The two labels forming the initial pair in that block can cost at most two pole powers each. All later additions are from the remaining singletons and can only increase the order, except that the mate itself contributes its original zero if it is one of these additions. The assertion follows from (6).

Varying the singleton therefore forces a pole against a nonsingleton block. Merge it there and repeat. After all singletons have been absorbed, there are at most nineteen blocks, so at least nineteen mergers have occurred. Continue taking leading coefficients until every remaining pole between blocks has been exhausted. This can only raise the total cost. By (5), $88-12c\ge19$, hence $c\le5$. But the final nonseparating cut in (2) gives a rational curve with 38 ordinary branches and two of weight $c$. Lemma 2 excludes this list, including $c=2$. $\square$

## 6. Two distinguished points

It remains to consider $b=3$. Call the two marks of weight three the *anchors*. By Lemma 1 their ordinary diagonal order is at least eighteen. The other 36 marks, called ordinary labels, come in eighteen mate pairs. We first merge ordinary positions, then take poles against the two anchors.

**Lemma 7.** Repeatedly take a pole of highest order between ordinary positions, breaking ties by least combined group size. Stop when no such pole remains. For a resulting group $A$ let $a$ be its size and let $e$ be the sum of $\ell-1$ over the mergers forming it. Then

$$
 1\le a\le8,\qquad 0\le e\le a-1,\qquad w_A=a+1-e .
$$

A pole of $A$ at either anchor has order at most $w_A$. If two groups $A,B$ of sizes $a,b'$ and excesses $e,f$ contain opposite ends of one ordinary pair, then

$$
 \nu(A,B)\ge9-2\min(a,b')-e-f. \tag{7}
$$

*Proof.* There are $a-1$ internal mergers. Subtracting their orders from $2a$ gives $w_A$. The root is a node of stable order at least two. If $a\ge9$, the rational tree of this group has $a+1$ branches with one exceptional weight at most $a+1$, contrary to Lemma 2. Here we smooth the tree edges while retaining the original handle edges. A collision with an anchor creates an edge of stable order at least three. Restoring the anchor pair makes this edge nonseparating on the genus-two section of order three. This gives the asserted ordinary pole bound. At least one ordinary merger has occurred, since otherwise a singleton's mate zero of order eight would have to be supported by at most four pole powers at the two anchors.

To prove (7), follow the two mate labels until the end of this procedure. Their initial diagonal order is at least eight. A merger of order $\ell$ on one side can lower this bound by at most $\ell$ by (6) and maximality of the chosen pole. If that side already has more labels than the opposite side, the loss is at most $\ell-1$. An equal competing pole would have a strictly smaller combined size. Suppose $a\le b'$. Along the first path there are at most $a-1$ steps. Along the second path at most $a$ steps start with the second size no larger than the first, since each step increases the size. The other losses are covered by the excesses. Subtracting $2a-1+e+f$ from eight gives (7). $\square$

**Assignments.** While possible, choose a highest-order pole of any remaining group against either anchor. Merge the group into that anchor, retaining the anchor position. We call this an assignment. By (6), no new pole arises between pending groups and their pole bounds at the anchors cannot increase. The mutual order of the anchors drops by at most the selected order, since the competing pole of that group at the other anchor could be no greater. At termination a positive mutual order would give a regular function with a zero on a compact fiber. Consequently

$$
 \sum_{\mathrm{assignments}}\ell\ge18. \tag{8}
$$

Let $n_i$ count ordinary labels assigned to anchor $i$, let $E_i$ sum the internal excesses of these groups and put $D_i=\sum(\ell-1)$ over the assignments there. The root at this anchor now has weight $n_i+3-E_i-D_i\ge3$. If $n_i\ge8$, its tree has $n_i+2$ branches with exceptional weights three and this root weight. Part 3 of Lemma 2 requires the latter to exceed $n_i$. We have proved

$$
 n_i\ge8\quad\Longrightarrow\quad E_i+D_i\le2. \tag{9}
$$

**Lemma 8.** At most seven ordinary labels are unassigned.

*Proof.* If a pole remains between the anchors, take its leading coefficient. The function was already constant in each unassigned position and remains so. Let $C$ be the sum of the pole orders used in all mergers. By (8) and the first ordinary merger, $C\ge19$. Restore the discriminant factor. The resulting nonzero modular form has weight $90-C$, hence its actual cusp order $c'$ satisfies

$$
 3\le c\le c'\le\left\lfloor(90-C)/12\right\rfloor\le5 .
$$

The last inequality uses the nonnegative weight after division by the full cusp power.

Degenerate the elliptic curve to a cycle of rational curves. The terminal coefficient in the cotangent lines is the modular form times the evaluations of the invariant differential in the corresponding powers. This identity on smooth elliptic curves extends across the cycle by regularity. The dualizing differential restricts on each component to a nonzero multiple of $dz/z$ in a coordinate with the two cycle points at zero and infinity. Its evaluations at smooth roots are units. The pullback of the modular discriminant has order one on each cycle edge, as one sees at the generic point of its divisor by forgetting all but one mark. These are all branches of the cusp there. Hence in an ordered chart the terminal coefficient is a unit times the product of the cycle parameters to the power $c'$ each.

If at least eight labels are unassigned, put all their roots on consecutive components of this cycle, with one root per component. Keep the remaining anchor data on the complementary component. The chain and the attached ordinary trees together form a rational tree if the original handle edges are kept separate. It has at least ten incident branches, all of weight two except the two ends of weight $c'$. By (3), taking the internal leading coefficients cannot produce that nonzero term. This contradicts Lemma 2 and proves the lemma. $\square$

![In a cycle of rational components, a chain of four ordinary roots each carrying a pair of labels has eight original branches and two exits. Smoothing just the internal tree edges gives one rational component with ten branches.](figures/two-anchors.svg)

*Figure 1.* The local test in Lemma 8 for four groups of size two. The dashed edges are smoothed. Each of the eight branches labelled two comes from an original handle. Two such branches can belong to the same handle. The two ends of the chain both have exponent $c'$, even when their other branches lie on the same complementary component.

## 7. Choosing a simple residue

**Lemma 9.** Each assignment of order one can be directed to either anchor independently, with the same assigned groups and the same subsequent pole orders.

*Proof.* Once the largest allowable order is one, all later assignments have order one. For the variable $x$ under consideration fix an invariant differential $\omega$ on the smooth elliptic curve and write the coefficient in translation frames as a scalar $f$. The only possible poles of $f\omega$ in $x$ are the two distinct anchors. With local parameter $z=\int_{a_i}^x\omega$ at anchor $a_i$, the simple coefficient is precisely the residue, using the ordered tail frame with anchor, moving point and attaching node at $0,1,\infty$. The residue theorem gives opposite coefficients at the two anchors. In particular both are nonzero if either is.

The equality up to sign is an identity in **all remaining positions**. Retaining the parent anchor position, the next scalar functions in translation frames therefore differ by a fixed sign. Every subsequent test gives the same pole orders. Repeating this argument proves the claim. $\square$

**Proof of the reduction theorem.** The assignments of order greater than one contribute at most sixteen labels to each side. Indeed a side having at least eight labels permits at most two such assignments by (9), each of size at most eight by Lemma 7. By Lemma 8 there are at least 29 assigned labels. Using Lemma 9, make both sides contain at least eight. If one subtotal is below eight, send simple assignments there until it first reaches eight. There are enough since $29-16\ge13$. That side now has at most fifteen labels, leaving at least fourteen for the other.

By (9) the assignment excess across the two sides is at most four. From (8) we need at least fourteen assignments. At most four have order greater than one. Thus **at least ten assignments are simple**.

Any three simple assignments together contain at most eight ordinary labels. To see this, use Lemma 9 to direct the three to the same anchor. If their total size $n$ were at least nine, first consider their simultaneous collision at a general point away from both anchors. The corresponding tree has $n+1$ branches. Lemma 2 requires outgoing weight at least $n+4$, while the incoming root weights sum to at most $n+3$. Thus the scalar function has a zero on the triple diagonal.

More explicitly, work immediately before the first simple assignment. Fix the anchors at distinct positions and clear the pending simple pole factors at both in each variable. There are no other polar divisors. By regularity in codimension one on the smooth product the numerator is regular, including at intersections of the divisors. Its restriction to the triple diagonal vanishes generically and therefore everywhere. Taking the remaining simple coefficients amounts to evaluating this numerator up to units. Sending all three to the chosen anchor gives zero, even if other evaluations intervene. This contradicts the nonzero coefficients in Lemma 9.

Return to the distribution with both sides of size at least eight. At most two simple groups can have size at least three. Consider any of the other **at least eight** simple groups $A$, of size $a\le2$ and excess $e$. No mate pair can lie inside $A$, since two mates alone have a zero. If a mate belongs to another assigned group $B$, its excess $f$ satisfies $f\le2$ by (9). Equation (7) gives

$$
 \nu(A,B)\ge9-2a-e-f\ge7-2a-e\ge a+1-e=w_A.
$$

If $B$ goes first, its assignment removes every possible pole of $A$ at that anchor by (6). If $A$ goes first, all remaining poles are already at most simple and the assignment removes the pole of $B$ there. The later assignment in either order must be simple, hence requires poles at both anchors. This contradiction leaves at least eight distinct unassigned mates. Lemma 8 permits only seven. $\square$

## 8. Verification guide

The reduction isolates three places where an error would affect the conclusion. The following notes are technical supplements to this draft. Independent human verification remains open.

**The ten-branch input.** The precise target is the local ideal in §2 for every complementary graph, including loops. The proposed proof uses the following sequence.

1. [A moving node on a genus-eleven K3 surface](../Calculations/Middle.md) treats the genus-ten exceptional case. [The moving net](../Calculations/NodalNet.md), [the flag recursion](../Calculations/FlagRecursion.md) and [its checks](../Calculations/FlagReview.md) compare totals at neighboring valences. In the connected ten-attachment case the opposite genus is eleven. The basic K3 pencil has Hodge degree 12 and discriminant degree 84, so an incident total $S$ must satisfy $144+S\ge168$. This estimate alone allows equality and does not give the assertion.
2. [The nodal incidence calculation](../Calculations/TwelveFlags.md) and [its audit](../Calculations/TwelveAudit.md) study that equality and higher orders by varying a marked point in a net with nine prescribed points. Check the separation of jets on the blowup, dominance over the marked moduli space and extension over the ramification curve.
3. [The Hessian calculation, §§1–4](../Calculations/ElevenFlags.md) addresses the remaining one-branch exponent twelve and two-branch sum eleven. The crucial local issue is whether the allowed leading term at the two branches of a marked node gives the claimed restriction to the line of Hessians. Compare [the calculation of the transverse quadratic](../Calculations/ElevenFlagsAudit.md). The later fixed-point variants are unnecessary for this reduction.

**Pencils.** Check the incidence and transversality assertions of §3 with the indicated numbers of fixed points, especially thirteen on the smooth quartic. The [degree audit](../Calculations/HandleAudit.md), [quartic verification](../Calculations/QuarticVerification.md) and [arithmetic check](../Calculations/quartic_closure.py) separate numerical estimates from questions of coverage.

**Elliptic specialization.** The main issue is preserving the incident monomial ideal while taking leading coefficients on a tree. The [cusp calculation](../Calculations/CuspAudit.md) and [two-residue argument](../Calculations/FinalCheck.md) give details. [A different counting argument](../Calculations/AlternateBalance.md) proposes an alternative to the cycle specialization. The [fixed-fiber example in §8](../Calculations/FourRaised.md) illustrates why simply bounding degrees on a product of elliptic curves loses information about simultaneous collisions.

## References

1. E. Arbarello and M. Cornalba, [Calculating cohomology groups of moduli spaces of curves via algebraic geometry](https://arxiv.org/abs/math/9803001), Lemmas 1.3–1.4.
2. S. Carpi and G. Codogni, [Vertex operator algebras, partition functions and Teichmüller modular forms](https://arxiv.org/abs/2605.26972), §§7–9.
3. G. Farkas and M. Popa, [Effective divisors on the moduli space of stable curves, curves on K3 surfaces and the Slope Conjecture](https://arxiv.org/abs/math/0305112), Theorem 1.1 and §2.
4. F. Flamini, A. L. Knutsen, G. Pacienza and E. Sernesi, [Nodal curves with general moduli on K3 surfaces](https://arxiv.org/abs/0707.0157), Theorem 5.1 and Remark 5.2.
5. T. Graber and R. Pandharipande, [Constructions of nontautological classes on moduli spaces of curves](https://arxiv.org/abs/math/0104057), Appendix A.
6. A. L. Knutsen, [On kth-order embeddings of K3 surfaces and Enriques surfaces](https://arxiv.org/abs/math/0008169), Theorem 1.1.

[Reuse terms](../../LICENSING.md)
