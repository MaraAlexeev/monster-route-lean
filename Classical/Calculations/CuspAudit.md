# Cusp and principal parts on the last sphere

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, 15 December 2026. I used [HandleAudit](HandleAudit.md), the indicated ordered extraction rules in [HandleReview](HandleReview.md) and the one- and two-flag exclusions of [ElevenFlagsAudit §§1–2](ElevenFlagsAudit.md) as inputs. I did not recheck the earlier K3 and covering-pencil arguments.

**Conditional pass.** [FourRaised](FourRaised.md) excludes $(2^{17},3,3,5)$, including the repeated cusp-branch step. Its §5 proves the stated stronger two-flag exclusion. [PrincipalParts](PrincipalParts.md) then excludes $(2^{18},3,3)$ independently of the repeated cusp-branch step. The settings of the two proofs have different ordinary labels and different terminal objects. Only the first proof needs a modular form at the cusp.

## 1. Keeping the incident orders

Both calculations can be done in the same type of ordered regular deformation chart. Use one variable per edge even for a self-loop. Write $q$ for the distinct ordinary handles incident to a proposed rational component, and $u,v$ for the two other incident edges. In the applications the latter are distinct and neither is among the $q$. Write
$$
 D=\left(\prod_i q_i^2\right)u^2v^2.
$$
If the flag exclusions cover the rectangle of incident exponents $2$ on each $q_i$, $2,\ldots,A+1$ on $u$ and $2,\ldots,B+1$ on $v$, the local conclusion is
$$
 F\in D\,(q_i\text{ for all }i,\ u^A,\ v^B).
$$
The rectangle contains every coordinatewise predecessor above the floors. Thus each successive vanishing is intrinsic once its predecessors have vanished. Multiplying ordered node equations by units preserves the ideal.

Here the intended central component may have split into a rational tree. Smooth its interior edges while keeping every incident handle, including a handle with both ends on the tree. The result just quoted applies to the smooth central component with the prescribed flags. It also applies at the original point. Indeed the quotient by the displayed monomial ideal is torsion free in each interior deformation variable, as is seen directly on the surviving monomials in a completed chart. Inverting these variables and then contracting the ideal changes nothing. This works for additional complementary degenerations too.

Leading extractions in independent parameters preserve this inclusion by the same nonzerodivisor argument. Taking each incident $q_i$ at order two removes its factor and sets its residual variable to zero. Once this has been done the remaining section lies in $u^2v^2(u^A,v^B)$. If its first $u$ order is $h<A+2$, taking that order leaves divisibility by $v^{B+2}$. This follows by reducing modulo $v^{B+2}$, where the section is divisible by $u^{A+2}$. Independent extractions can intervene at any point. In particular, no argument here requires exchanging arbitrary higher coefficients under a change of ordered chart.

## 2. The elliptic pole choice

For the first list the weight after division by $\Delta^5$ is $32$. At termination the weight is $N-6-e$. Two terminal pairs of size two sharing a mate pair would have diagonal order $\ge8h-15>0$. This uses the sharper $-\min(h_i,h_j)$ on the two crosses incident to the mates. The weaker uniform bound $-3$ on all three crosses would not suffice at $h=2$. The labels in the size-two blocks therefore use as many distinct mates outside those blocks. It follows that $j\le9$ and $N-s\le j+\lfloor(38-s-2j)/3\rfloor\le15$.

I checked the two phases of selection separately.

* While maximal order with minimum size sum keeps $e<2$, a split mate zero has lost at most $2a-1+e$ for smaller final size $a$. The path to size $a$ contributes at most $a-1$ steps. The other path has at most $a$ steps whose prior size is at most the opposite size. Every remaining loss on that path fits into the excess by the tie rule. A first common merge would already require loss greater than eight on the two disjoint paths. At termination the minimum sizes are consequently five for $e=0$ and four for $e=1$. The respective minimum counts of ordinary-only blocks are two and three.
* At the crossing it is important to minimize size sum among **all** orders at least $3-e$. A surviving singleton losing its mate zero would have a competing pole of order at least $7-e$. Its mate block must have size one. The old zero was then at least eight, so the tie rule forces a cost at least eight. A second loss would require both inputs singletons, impossible at that cost. Exhausting singleton pairs costs no other surviving singleton its zero. Later a singleton acquiring a nonsingleton mate block for the first time can lose its zero only by a competing pole of order at least eight. Maximality among singleton poles pays for that one survivor. At the end of this stage an uncharged singleton would give a regular elliptic function with a zero. Thus $e\ge2+s$, even after further merges. The weight inequality gives $N-s\ge8$. At least four nonsingletons are ordinary-only.

In either case at least eight ordinary labels are available in whole ordinary-only blocks, and $0\le N-6-e\le9$.

## 3. What the cusp actually contributes

The terminal nonzero modular form $H$ has nonzero value at the cusp. Otherwise division by $\Delta$ would give a nonzero holomorphic form of strictly negative weight. This refers to the form after completing all pole choices.

An independent way to check the chain in FourRaised §3 is to keep all the terminal positions on the stable genus-one factor. Suppress the constant trivalent factors and write $\omega$ for a local frame of the Hodge line. The section on the smooth locus is the product of $H\Delta^5$ with the evaluations of the invariant differential at the roots, using the Hodge powers to make the identifications. More precisely each evaluation is a section of $\psi_A\otimes\lambda^{-1}$, with $\psi_A$ denoting the cotangent line here. Since $\operatorname{wt}(H)=12+\sum_A w_A-60$, this gives exactly $\lambda^{12}\otimes\bigotimes_A\psi_A^{w_A}$. The identity extends to the boundary by regularity.

After making the chain, the genus-one factor is a cycle of rational components. On each component a generator of the dualizing differentials has opposite nonzero residues at its two cycle points. In a coordinate sending those points to $0,\infty$ this is a nonzero multiple of $dz/z$. No smooth root is a zero, and the differential stays a frame of the Hodge line. Forgetting to the one-pointed elliptic base pulls the discriminant back with order one along each cycle-edge divisor. This can be checked at its generic point, where the curve is a singly nodal rational curve with distinct smooth marks. Locally these are all the branches of the cusp divisor. Thus the section is a unit times the product of **fifth powers of all cycle parameters**. This also verifies the iterated leading coefficient without choosing simultaneous higher derivatives.

In the branch calculation itself $z=z_A t$ makes $dz|_0=z_A\,dt|_0$ in relative differentials, while at $t=1$ the moving differential becomes $dt/t$. The opposite branch does not acquire a factor. A change of scale on the normalization rescales the two branch frames inversely. The exact order five at each step agrees with the cycle calculation.

Select the ordinary-only blocks from §2. At least one unselected raised-containing block remains, so the last complementary sphere still has at least three flags. The chain together with its selected trees gives $d=n+2$ with $8\le n\le34$. Its two exits are the old cusp edge and the outermost new edge. The first has order five and the second has order five. The rectangle of §1 has $A=B=4$, since all exit pairs from two to five have sum at most ten. It forces order at least six on the second exit, a contradiction.

## 4. The stronger two-flag induction

For $(x,3,2^{d-2})$, $3\le x\le d-2$, valence ten follows from the sum-eleven input. At the induction step proceed in increasing $x$. All coordinatewise predecessors at this valence are covered by the one-flag input or earlier steps, even if lowering one loop parameter lowers both threes.

Move $x$. A pole of order $t$ at an ordinary flag would produce $x'=x+2-t$ at valence $d-1$. If $x'\le d-3$, use the previous valence, the single-flag test or the node floor. Thus $t\le x+4-d$. At the other three the new order must be at least $d+2$ by $P(d-1,d+1)$, hence the ordinary order there is at least $d-1-x$. This reasoning also covers a pair of loop mates. On collision with an ordinary flag the other mate becomes an attachment. On collision with the mate the loop becomes internal. The smaller-valence exclusion is imposed before extracting the internal edge.

At $x=d-2$ the available net pole degree is at most $2(d-2)-1$. At $x=d-3$ it is at most $d-2$. Below this no poles are available. Each is less than $2x$ for the stated range. This proves §5 and independently checks the off-by-one used below.

## 5. Ordinary trees, simultaneous collisions and principal parts

Now use 36 ordinary labels and four weight-three anchors. The pole mergers on ordinary positions produce positive cotangent weights $w_i=n_i+1-e_i\ge2$ by the stable node floor. The estimate for singletons in PrincipalParts §2 works **before** any further merger of two nonsingletons. After stage 1 mutual orders among surviving singletons stay nonnegative. At the end of stage 2 a survivor has degree $-4$ and at most eight pole powers at the four anchors. Its order against its mate block is therefore at most four. A mate already in a stage-1 pair would still give at least six, and a mate still alone gives at least eight. The only remaining possibility is a loss of at least four when its mate joined a larger block during stage 2. Later singletons can only improve that order. The competing pole has order at least four, so the selected pole pays at least three excess units. Each selected step accounts for at most one survivor. With at least one nonsingleton block this gives $3s\le36-s-1$, hence $s\le8$.

Fix general distinct anchors. The ordered coefficient is a meromorphic section of the external product of the $K_{\mathbf P^1}^{w_i}$ over the root positions, with constant lines suppressed. Its only polar divisors are anchor hyperplanes. In particular, clearing these finitely many divisors extends the result across **all** corners by regularity in codimension one on the smooth product. Absence of a mutual pole at the generic point of each root diagonal is sufficient. This is why one can take independent Laurent expansions even when several positions approach the same anchor.

For a group $I$ assigned to one anchor with $n=\sum_I n_i\ge8$, §1 applies with $A=2$ and $B=n-1$. The anchor's mate is outside the bubble, and three anchors remain on the other sphere. The test concerns every $v$ order from two to $n$ with anchor order two or three. Taking anchor order three thus leaves $v^{n+1}$. This conclusion holds after extracting all the internal tree edges.

In a fixed local coordinate put $z_i-a=\epsilon b_i$ with general distinct nonzero $b_i$. The ordinary coefficient is measured in the original cotangent frames. Passing to stable frames gives a factor $\epsilon^{3+\sum_I w_i}$, including the **fixed** anchor differential. This is a comparison of relative cotangent frames even though the base position of the anchor does not move. Thus
$$
 \operatorname{ord}_\epsilon f\ge n-2-\sum_I w_i.
$$
For a Laurent term with powers $-l_i$ this gives $\sum_I(l_i-1+e_i)\le2$. Indeed at each total exponent the sum is a finite Laurent polynomial in the $b_i$ with coefficients meromorphic in the remaining positions. Different monomials of the same total stay distinct even on fixing one $b_i=1$. A smaller total exponent cannot vanish generically by cancellation. A coefficient identically zero with the other positions general stays zero after taking Laurent coefficients there.

Finally the principal-part functionals of orders $l\ge1+b_a$ are jointly injective in any one variable if $\sum b_a<2w$. A section in their kernel has too few poles for degree $-2w$. One may work in a finite space by imposing the actual maximal pole orders along the anchor divisors. Successive extraction preserves the remaining pole bounds and the other differential factors, so a nonzero simultaneous coefficient exists. For each nonsingleton its contribution is at least
$$
 e+\left\lfloor\frac{2n+1-2e}{4}\right\rfloor
 =\left\lfloor\frac{2n+1+2e}{4}\right\rfloor
 \ge\lfloor n/2\rfloor\ge n/3.
$$
Each singleton contributes at least one except at the designated first anchor. Each of the last three anchors can receive at most seven labels. At the first, if the bound for $n\ge8$ applies, at most six labels come from nonsingletons and at most eight from singletons. The total capacity is at most 35. This contradicts the required 36.

## 6. The two-anchor extension and its enumeration

I reviewed the initial §6 of FourRaised with Steps I–III and ran [four_raised.py](four_raised.py) locally. This extension also passes under the stated inputs. Section 7 below gives an alternative to the enumeration.

After the first eighteen cuts the remaining genus-two section has nonseparating order three. A collision of an ordinary group with an anchor gives another nonseparating node when the two anchor branches are joined. Its order at least three is preserved in the ordered chart when taking the first anchor-handle coefficient and the interior ordinary tree coefficients. This gives the required ordinary pole cap $w_A$. The bound $a\le8$ follows from $P(a+1,a+3)$, and the same input for a pair of groups gives $Z_0=2+e+f$ when $a+b\ge9$. The three further bounds in $Z_m$ respectively use the original pairwise orders, the maximality tie rule and the two full paths. A first common merge of mates in one group requires $a+e\ge11$.

The strictness in (1) is justified. If the prescribed zeros exhaust $2w_A$, both anchors must contribute poles exactly $w_A$. The prescribed divisor of degree zero has a nonconstant Abel sum as the other positions vary freely, impossible for a principal divisor. One may use one anchor as origin. The singleton bound then follows. Its mate's group needs $f\ge4$. Two such distinct groups would have $Z_0\ge10$ against budgets at most nine. At size at least seven such a group leaves room for at most one other nonsingleton and at most eight singletons, too few labels. At size at most six its budget is at most five and every singleton spends at least two.

The successive maximum in Step II bounds the loss on the anchor diagonal by the assigned pole order. If no ordinary poles remain, positivity on that diagonal is impossible by compactness, giving (2). The stronger two-flag test and the same nonseparating order give (3). When the anchors are finally merged, if necessary, the unassigned groups remain independent. The terminal cusp order is at most $\lfloor(90-C)/12\rfloor\le5$ since $C\ge19$. Section 3 of this audit applies with that order throughout the cycle. At most seven ordinary labels therefore remain outside the assignments.

The code lists all sorted profiles within the stated bounds. Its size pruning uses the maximum possible number of remaining groups, and its equal-size pruning orders the excesses. In the matching recursion each unordered pair of groups is charged exactly once. The endpoint budgets have already reserved all $Z_0$ contributions, including those against vertices later removed when no pending labels remain. Keeping only residual budgets, sizes, excesses and pending counts is sufficient for this necessary test. The internal-pair relaxation can only enlarge the search. The run gave 176,576 initial lists, then 201, 70, 18 and 3 profiles at $t=9,10,11,12$, none higher, and no final sublists.

For the large family, (4) uses the bound on the second group's pole immediately *before* the first assignment. The interaction persists, since ordinary groups still pending never have mutual poles. The triple restriction also passes. At the first simple assignment in question every outstanding pole of an ordinary group at an anchor has order at most one. Clearing those divisors makes the numerator regular at the corner. Its restriction to the chosen triple diagonal vanishes at a general point by the stable order $\ge n+4$ for $n\ge9$ and therefore vanishes everywhere there. Taking the remaining simple coefficients evaluates this regular numerator. The argument allows intervening assignments at either anchor. The final code test removes the largest group, minimizing the sum of the three largest remaining members, as required for a necessary condition.

## 7. An alternative finish without the enumeration

Retain Steps I and II, (4) and the simple-pole triple restriction. Call an assignment simple when its cost in Step II is one, and call a family large when $n_i\ge8$.

**Claim.** Every label in a simply assigned group $A$ of size $a\le2$ has its mate in a group $B$ of excess $f\ge3$.

The mate cannot lie inside $A$ by $a+e\ge11$ for an internal pair. Immediately before the assignment of $A$ its only possible poles are at the two anchors, at most simple by maximality. It actually has a simple pole at each. A single simple pole on an elliptic curve is impossible, for instance by multiplying by a nowhere vanishing invariant differential and summing residues. Write $Z=Z_m(A,B)$.

* If $B$ was assigned earlier, the pole of $A$ at the anchor that received $B$ was initially bounded by $w_A$. It lost at least $Z$ at that step and cannot increase later. Hence $Z\le w_A-1=a-e$.
* If $B$ is still pending, including if it will never be assigned, then immediately before $A$ is assigned both poles of $B$ are at most simple. If $Z\ge2$, after that assignment $B$ would have a zero at the receiving anchor and at most one simple pole elsewhere on the elliptic curve. This contradicts generic nonvanishing. Thus $Z\le1$.

In both cases $9-2a-e-f\le Z\le a-e$ since $0\le e\le a-1$. Hence $f\ge9-3a\ge3$, proving the claim.

If both families are large, (2) and (3) give at least fourteen assignments, at most four of cost greater than one. Within each family at most two simply assigned groups have size at least three, by the restriction on triples. Thus at least six simple assignments have size at most two. At most two are singletons, so they contain at least ten labels. The claim requires ten distinct mates in groups of excess at least three. Neither large family can contain such a group by (3). There are only seven unassigned labels.

Otherwise the large family $Q$ contains at least $29-7=22$ labels and some original pair entirely inside it. That pair joins distinct groups, since $a+e\le8+2<11$ throughout $Q$. By (4) both groups have size at least four. If two assignments in $Q$ had cost above one, both costs would be two and $E_Q=0$. The shared pair then has $Z_m\ge2$, by $10-a-b$ at sizes four and four and by $Z_0$ at larger sum. This contradicts (4), since any two costs differ by at most one. Hence at most one assignment is nonsimple, and at least one simple group has size at least four.

The simple groups contain at least $22-8=14$ labels. The loss-of-pole argument for (4) also works for groups sharing no mate, using $Z_0$. Two simply assigned groups in $Q$ must therefore have $Z_0=0$ and size sum at most eight. With at most two such nonsingletons and at most two singletons one would have at most ten simple labels. Thus at least three simple nonsingletons occur.

The triple restriction now forces the largest simple group to have size four and all other simple nonsingletons to have size two. At least $14-4=10$ labels belong to simple groups of size at most two. Their mates require groups of excess $f\ge3$ outside $Q$. Each such group has size at least four. At most one fits in the small family of at most seven labels and at most one among the at most seven unassigned labels. To supply ten distinct mates, the two groups must have sizes summing to at least ten. Their mutual $Z_0$ is at least eight. By (1) each has $2(b+1-f)-1\ge8$, so $b\ge7$ at each. A simple group $A$ of size two must occur among the ten labels since there are at most two singletons. Either proposed partner of size at least seven forces $Z_0(A,B)\ge2+e+f\ge5$, contradicting $Z\le a-e\le2$ in the claim. This completes the alternate proof.
