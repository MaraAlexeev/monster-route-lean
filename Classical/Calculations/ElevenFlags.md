# Eleven flags and a Hessian on the ramification curve

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation, 15 December. For independent checking. I use the unmarked genus-twenty section and ordered boundary symbols of [FlagRecursion](FlagRecursion.md), the K3 assumptions in [Middle](Middle.md), and the results of [TwelveFlags](TwelveFlags.md) and [TwelveAudit](TwelveAudit.md). I obtain
$$
 \operatorname{ord}_{R,\mathrm{weighted}}F\ge d+22\qquad(d\ge20).
$$
This first bound clears the incident squares through valence 21. The independent reviewer’s recursion in §6 gives a shorter proof for every valence and, with the forced zeros, weighted order at least 84 at the bouquet. Sections 5 and 7–9 are additional tests for review, independent of that bound. The key new tests concern a leading term involving **equal powers of the two branches** at a marked node. In one case its degree exceeds the degree on the pencil. In another, equality forces a symmetric differential to restrict to the line of Hessians.

## 1. Conventions and previous bounds

Lists at ten or eleven give the weights above two, with all remaining flags of weight two. Every exclusion concerns the corresponding monomial, with any loops, also over further degeneration. Decreasing one edge of a loop decreases both its entries. The following inputs suffice from the preceding notes.

* Total order at ten is at least 25, and at eleven at least 26. At ten and 25 a weight five or more is impossible. At eleven and 26 a weight four or more is impossible, and at eleven and 27 a weight five or more is impossible.
* At ten and at eleven all single raised entries through eleven vanish. At both valences the pairs $(7,3),(6,4),(5,5)$ vanish.
* An exclusion by a first symbol applies even above minimum total weight if all strictly smaller componentwise terms vanish. In particular at eleven a collision of weights $b,b'$ with an ordinary pole of order $t$ requires a term at ten with new weight $b+b'-t$ and all other entries retained. Ordinary order zero requires weight $b+b'$ itself. If the entries are mates on a loop the new edge instead has the additional elliptic requirement of weight at least twelve. The collision order test follows by independent ordered node equations, including when the complementary edges become internal.

All terms below are taken only after their componentwise predecessors have been excluded. This also applies to a forbidden weight on the ten-flag side of a pole test. A higher pole must first be ruled out before interpreting a lesser one.

## 2. Two additional tests at the marked node

Recall the connected ten-flag reduction. After cutting handles in the complement at order two there is a genus-eleven symbol on ten marks of total $24+m$. Moving a mark of weight $c$ on $S$ with the other nine fixed generally gives a net $W$ and its pencil over each non-base point. Write $B$ for the reduced first-jet determinant divisor of class $3H$. At a general point of each component of $B$, the unique singular member at that point has an ordinary node. On the incidence let $u,v$ be the two local parameters of the inserted marked bubble. After division by the irreducible-boundary squares the new exponents $i,j$ on the eleven-flag side give powers $u^{i-2}v^{j-2}$. In particular first-symbol exclusions tell us which terms can occur at the first permitted total degree in $u,v$.

By [TwelveFlags §9](TwelveFlags.md), if the divided section vanishes to order at least $a$ along this lifted nodal curve, a nonzero section results in
$$
 H^0\big(S,\operatorname{Sym}^m\Omega_S^1((c+2m-3a)H)\big).
 \tag{1}
$$
Order along the lifted curve need only be checked at general points of every component. In particular for $m>0$ twist at most one is impossible by §§12,16 there. We use two refinements.

### 2.1 A term of degree greater than the degree on the pencil

At a general singular member in the net let $a_0,b_0$ be local frames of the evaluation kernel, with $a_0$ spanning the kernel of the derivative along $B$. Write the pencil member as $a_0+w b_0$, with $z=0$ a local equation of $B$. The lifted nodal curve is $z=w=0$. In gradient coordinates the two first terms in the transverse directions are
$$
             z\alpha+w\beta,\qquad
 \alpha=(D a_0/z)|_B,\quad \beta=(D b_0)|_B .
$$
They form a basis by simple determinant vanishing. These gradient coordinates are equivalent to $u,v$ to first order. Indeed locally the equation at the variable marked point, in coordinates depending on the member, has the form $xy-t=0$ up to a unit, and its gradient on the member is a unit times $y\,dx+x\,dy$. Thus the two transverse ideals agree.

Suppose the only permitted homogeneous term of degree $a>m$ in the divided section is a multiple of a single monomial $u^r v^{a-r}$. Then the order along the lifted curve is at least $a+1$. Indeed the restriction to the pencil through the fixed marked point has degree $m$ and vanishes to order at least $a$ at the singular member. It vanishes identically there. The pencil tangent has both $u,v$ components nonzero at general points of every component, so the indicated coefficient is zero.

Here is the genericity check for that tangent. Choose $p$ and a member singular there with an ordinary node. In the vector space of sections through $p$ with derivative proportional to a specified branch conormal, the dimension is ten by first-jet separation. It contains the singular member. Nine general points on that member cut this space down to its defining line. Indeed restriction modulo that line is injective by integrality, and the points impose independent conditions successively. Use both branch conormals. The exceptional choices thus have dimension at most $2+8+8=18$ in the singular incidence over the nine points, so contribute at most finitely many points for a general net. The second derivative vector in the displayed basis, $\beta$, is therefore along neither branch conormal in the gradient coordinates.

### 2.2 A quadratic term proportional to $uv$

For $c=5,m=a=2$, suppose the only permitted quadratic term is a multiple of $uv$. Then (1) gives
$$
             T\in H^0(S,\operatorname{Sym}^2\Omega^1_S(3H)).
$$
I claim $T$ must vanish. First, along $B$ it lies generically in the line of the Hessian of the member singular at the marked point. In the coordinates above the quadratic $uv$ is, up to a unit, the inverse Hessian evaluated on $z\alpha+w\beta$ twice. The transfer of §9 sends the fiber monomial $(a_0^*)^{2-j}(b_0^*)^j$ to $(D b_0)^{2-j}(-D a_0)^j$ up to a common unit. Dividing by the determinant squared and restricting to $B$ therefore sends a quadratic
$A z^2+2Czw+Ew^2$ to a multiple of
$$
                  A\beta^2-2C\alpha\beta+E\alpha^2.
$$
For the inverse Hessian in the covector basis $\alpha,\beta$ this adjugate is proportional to the Hessian, as claimed.

This line extends without zeros at **all** points of $B$. The jet map
$$
     W\otimes\mathcal O_S\longrightarrow J^1H
$$
has rank exactly two on $B$. A smaller rank would give a pencil of sections singular at the same $p$ through the nine fixed points. Choosing $p$ and the pencil costs dimension $2+\dim\operatorname{Gr}(2,9)=16$. Its base is finite since every member is integral. This cannot reach the 18-dimensional general tuple. Nor can a member through the tuple have a triple point. By 5-very ampleness this costs six independent conditions at a specified $p$, giving incidence dimension at most $2+5+9=16$. Thus on $B$, including its possible singular points, the kernel $K$ is a line bundle and second jets give a subbundle
$$
                 K\hookrightarrow \operatorname{Sym}^2\Omega^1_S(H)|_B .
$$
The cokernel of this last inclusion is locally free even at rank-one Hessians because the Hessian itself is nonzero. Reducedness of $B$ shows that $T|_B$ is the image of a section of $K(2H)$.

Write $Q$ for the line on $B$ which is the cokernel of the original jet map on $S$, suppressing pushforward. It is a line since locally the matrix reduces to $\operatorname{diag}(1,1,\det)$ up to units. Taking determinants of the rank-two image on $B$ gives $K(2H)\simeq Q(-H)$ up to a constant line. But
$$
 0\to W\otimes\mathcal O_S(-H)\to (J^1H)(-H)\to Q(-H)\to0
$$
gives $H^0(B,Q(-H))=0$. Indeed $H^1(S,-H)=0$ by duality and Kodaira vanishing. In the twisted jet sequence the boundary of $1$ is, up to sign, $c_1(H)\ne0$ in $H^1(\Omega_S^1)$, as is seen by differentiating the transition functions. Also $H^0(\Omega_S^1)=0$. Thus $T$ is divisible by $B$, leaving an untwisted symmetric square, which vanishes. This contradiction proves the test.

## 3. Sum eleven

For the ten-flag applications through total 27 below, the low genera are excluded as in [TwelveFlags §§6,14](TwelveFlags.md). The excess over the squares is at most seven. A bridge is impossible. A genus through nine with more genus than marks has cut at most 23. In genus ten a cut on at most seven marks costs at most 21, and eight leaves the impossible two-mark genus-two cut. For a high component let $e$ be the sum of $m_i+2h_i-2$ on the others, so its number of marks after cutting to genus eleven is $10-e$. The degree on the system through the marks is at most $m-2e$, smaller still for any extra weights outside. Thus $e\le1$, and the heavy mark moved below is on the high component. All the listed ten-flag terms have distinct raised weights except the two fours in the first case, which cannot form a loop by the same degree bound. Handle powers are two by §7 there. If $e=1$, the fiber degree is at most one and the divided nodal order will be at least two, impossible on the fiber through a general point by §14 there. Hence we may use (1).

1. At ten, $(4,4,3)$ has total 25. Retaining a four forbids total 26 at eleven, so at the other four the new pair sums to at least six. Thus $m=1,a=2$, twist zero in (1). This eliminates the term.
2. At ten, $(8,3)$ has total 27. Replacing the eight, the only possible pair summing to at most eight is $(4,4)$. Indeed sums through seven would give total at most 26 and require a four at equality. Sum eight with a five or more is impossible at eleven and 27. Thus $m=3$, and the only permitted divided term of degree four is $u^2v^2$. Section 2.1 gives $a=5$, hence twist $8+6-15=-1$. This eliminates $(8,3)$.
3. At eleven, $(4,4,3)$ has total 27. Vary a four. Double poles against an ordinary flag would require step 1, and those against raised flags would require weight at least five at ten and total 25. Higher poles are impossible. Simple poles against the other four or the three would require $(7,3)$ or $(6,4)$ at ten. Even ordinary order zero against the other four is impossible by step 2. If the fours are mates the elliptic bridge already forces a zero. Eight remaining simple poles and at least one zero cannot supply degree $-8$.
4. At ten, $(7,4)$ now requires node sum at least eight at the seven. Sum six would leave a four at eleven and 26. Sum seven would give a five at 27 or the term of step 3. Thus $m=3,a=4$, twist one.
5. At ten, $(5,4,3)$ has total 26. At the five the pair sums to at least six by the retained four. At equality the new pair $(4,2)$ is excluded by step 3. Only $(3,3)$ remains, giving the pure $uv$ case of §2.2. This eliminates the term.
6. At eleven, $(5,4,3)$ has total 28. At the five a triple pole against an ordinary flag would require step 1, and against a raised flag at least a five at ten and 25. Higher poles are impossible. Double poles against an ordinary flag, a four or a three would require step 5, $(7,3)$ or $(6,4)$ at ten. Simple poles against the four or the three would require steps 2 or 4. The eight remaining positions cannot supply degree $-10$.
7. At ten, $(6,5)$ now requires node sum at least eight at the six. Through sum six the retained five is excluded at eleven and total at most 27. At seven the possibilities give $(5,5)$ or step 6. Thus $m=3,a=4$, twist zero.
8. At eleven, each of $(8,3),(7,4),(6,5)$ has total 29. At the heavier flag a double pole against an ordinary flag gives the same excluded pair at ten. Triple poles give one of $(7,3),(6,4),(5,5)$ at ten. Fourth poles there leave weight at least five at ten and 25 (for $(6,5)$ the retained five suffices). Higher poles are impossible. Against the other raised flag any pole yields one raised entry at most ten or a lower excluded term. In each case the degree requires more than ten simple poles.

For the componentwise check, among ten-flag terms the lower terms of steps 2,4,7 are single entries, the previously excluded pairs, or terms at total at most 25 with a five or higher at equality. The immediate predecessors of step 5 are step 1, $(5,3,3)$ and $(5,4)$ at ten. Among eleven-flag terms the predecessors of step 3 retain a four at total 26, those of step 6 are step 3 or retain a five at 27, and those of step 8 were excluded at total 28. This checks that the collision arguments concern intrinsic symbols.

## 4. The next one-flag term

At ten and $(12)$, the low-genus cases, including the newly possible elliptic bridge, are disposed of by [TwelveAudit §7](TwelveAudit.md). Here is also a counting shortcut. For a high component, with $e$ as in §3, its pencil degree is negative unless it carries the heavy mark, and then is at most $6-2e$. A bridge can only be the twelve and must have genus one on the cut-off component by the separating bounds and $1+2(h-11)\le10$. The other components then include one with genus greater than its number of marks, impossible with just twos. With no bridge and only low genera, a component with more genus than marks needs at least seven attachments through genus nine or six in genus ten, and must carry the twelve. The remaining components carry at most four attachments altogether. The possibilities listed in TwelveAudit §7 are all excluded by those small pencils.

In high genus $e\le3$ and the handle cuts to genus eleven again have exponent two, since increasing the last exponent loses at least $84-2r$ with $r\le5$. At the heavy mark the two new orders sum to at least twelve by §3 and the earlier pair exclusions. This gives divided order eight. When $e\ge1$ the degree through a general marked point is at most four. The jet conditions supply a good singular member as in TwelveFlags §14, impossible by restriction to this fiber. When $e=0$, (1) gives symmetric degree six and twist $12+12-24=0$, also impossible.

At eleven a single twelve would have only simple poles and require 24. Now follow [TwelveFlags §10](TwelveFlags.md), excluding a single weight through $23-d$ successively at $12\le d\le20$. At twenty the previous bound $d+21$ leaves only one three at equality. Excluding it gives the claimed $d+22$ there and at all larger degrees. At the forty-flag bouquet the bound is 62, still short of 81. No genus-twenty equality follows.

## 5. Killing the remaining minimum at eleven

The following further argument is separate from §§1–4. I obtain the improvement to **27 at eleven** and reduce the next ten-flag order to one residual test. The base-point behavior of the Hessian is important here.

Consider $(6,3,3)$ at ten, sum 26. The predecessors at sum 25 are excluded. The heavy mark is a true attachment on the high component by §3. At its node the new pair has sum at least six, and the only possibility at six is $(3,3)$ by the eleven-flag cutoff at 26. Thus the divided order is at least two. A positive $e$ is impossible by the degree-zero test. If a loop has raised weight the degree drops by at least two. When it becomes zero the needed contradiction will use the full ramification divisor. In fact any loop at all makes that term absent. Its eleven-flag list would be $(3^4)$, which has at most simple poles by the minimum at ten. A loop mate requires ordinary order at least $12-2b$ against only nine other simple poles, impossible in degree $-2b$. Without the quadratic term, $a=3$ gives twist $6+4-9=1$ if the degree is two. When the degree is zero, order three on $B$ also contradicts $6<3\cdot3$.

We may therefore assume no loops and a single opposite genus-eleven component. As in §2.2 the pure quadratic term $uv$ gives
$$
 T\in H^0(S,\operatorname{Sym}^2\Omega^1_S(4H)),\qquad
 T|_B=\operatorname{Hess}\cdot\ell,\qquad
 \ell\in H^0(B,K(3H))=H^0(B,Q).
$$
Each such $\ell$ comes from the first jet of a global section of $H$. Indeed $H^1(\mathcal O_S)=0$ lifts it to $H^0(J^1H)$, where the difference from the jet of the projected section is in $H^0(\Omega^1_S(H))=0$. At each of the nine fixed points $q_i$ the image of $W$ in the first jets is exactly the two-dimensional space of derivative components, by the rank check in §2.2. Consequently $\ell$ vanishes identically if it vanishes at these nine points. The lift then vanishes at the nine points as a section of $H$ and hence belongs to $W$.

### The order at a fixed point of the net

For the proposed quadratic term, on the eleven-flag side call one branch $x$ of weight three and let $q_i$ be any other old attachment, of weight $b=2$ or $3$. On the complementary normalization put the marks for $x$ and $q_i$ on a two-mark bubble, with new exit parameter $z$. The first symbol $(3^4)$ has **stable** order at least five in $z$. To see this, take its first nonzero coefficient on that opposite divisor and retain the full central sphere. In the central variable $x$ this coefficient has at most seven simple poles, all at ordinary flags. Any simple pole against a three would give $(5,3,3)$ at ten and total 25. Hence against $q_i$ the ordinary order is at most one by degree $-6$. The central stable order there is at most $3+b+1\le7$. Bubbling the same pair on the center gives an elliptic piece with two exits. Their orders sum to at least twelve by the cubic pencil test of [FlagReview](FlagReview.md). This proves the lower bound five on the opposite exit. Since this bound holds for the full central symbol, it persists through further central bubbles and extraction of the coefficient of the old six. In that extraction the two branch flags have clustered with stable order six, which is the minimum there since the two threes have no mutual pole.

For completeness here is the comparison in local parameters. The member singular at $p=q_i$ is a general one-nodal member through the other eight points, by the count in [NodalNet](NodalNet.md). The curve $B$ there parametrizes singular members with the node moving on the surface. On a normalized branch the fixed $q_i$ tends to one of the two points on the normalization over the moving node. Label that branch $x$. Write the family at the node as $XY=t$ with $q_i=(\delta,0)$ on the nodal members and $\delta\to0$. The local coordinates may be taken analytically by the nondegenerate Hessian. Before $q_i$ reaches the node the inserted moving bubble has parameters $u,v$, with $t=uv$. At the limiting chain with the extra bubble at $q_i$ they become, up to units,
$$
                  u=z u',\qquad v=v',\qquad t=z u'v'.
$$
Here $z$ cuts off the two-mark bubble on the normalization and is $\delta$ up to a unit along the nodal locus. This is the local stabilization map forgetting $q_i$, or follows by using $X/\delta$ as coordinate on the extra bubble. The two ordinary line frames of the K3 incidence for the respective marks agree with stable frames up to units here. At $q_i$ the relative dualizing generator is $dX/X$, which is $d(X/\delta)/(X/\delta)$ on the scaled bubble. At the moving mark it is the same logarithmic generator on its own inserted bubble. The Hodge frame extends by contraction of the rational chain. Equivalently, these statements follow by pulling back the dualizing line under the semistable modifications at the node. For the orders at issue all comparisons are along the marked nodal stratum, so no collision of the two marks in the smooth locus is being used.

Thus the undivided coefficient of $u^3v^3$, read in these frames, has order at least $5-3$ along the normalized branch. Indeed extraction in $u',v'$ multiplies the old coefficient by $z^3$ up to a unit. Lower-degree terms are absent and $(3,3)$ is the only term at the given degree. This is equally the coefficient of $uv$ after division by $t^2$.

The relation to $T$ introduces no new denominator here. With $m=a=2$, the adjugate transfer divided by the determinant squared is exactly the substitution by the inverse derivative away from $B$. Using the volume form to identify tangent and cotangent, the original divided quadratic on the pencil is therefore $T$ evaluated twice on the gradient of its member (using this identification), up to fixed line trivializations. The identity extends over each non-base point. Near the nodal curve, the coefficient of $uv$ on its right is a nonzero unit times the scalar multiplying the Hessian, since the gradient is a unit times $Y\,dX+X\,dY$ and the Hessian remains nondegenerate at $q_i$. This last description uses the moving member as a local generator of $K$, with no choice of a second pencil member. The scalar must tend to zero. This proves $\ell(q_i)=0$ for each $i$.

It follows that $T|_B=0$, and division by $B$ leaves the impossible twist one. This concludes the exclusion of $(6,3,3)$ at ten. At eleven and $(3^4)$ every three now has a zero against every other three, since neither a pole nor ordinary order zero is possible. Seven other simple poles cannot supply degree $-6$ with three zeros. This gives the bound 27 at eleven.

### Immediate consequences

At ten and total 25 a weight four now gives divided order at least two, hence twist zero in (1). **The remaining ten-flag pattern is $(3^5)$**. The argument thus far does not exclude it. At eleven and $(4,3,3,3)$ of total 27, double poles at the four require a four or higher at ten and total 25. Simple poles against a three give $(6,3,3)$ at ten, also excluded. Seven ordinary flags cannot supply degree $-8$. Consequently the only possible list at eleven and 27 is $(3^5)$.

## 6. Propagating the result to every valence

**A much shorter recursion from the independent reviewer supersedes the valence range in §4.** For $d\ge10$ let $C_d$ mean a cutoff such that all squares and all single raised terms through that weight are excluded. The reviewer observed that $C_{10}=10$ alone gives $C_d=d$ for all $10\le d\le40$. Here are the details with the larger seed.

Prove the squares first at each step. A pole would give at most three at $d-1$ or violate the loop-mate bridge. Next prove each single $c$ in order. Any ordinary pole order $t$ requires $c+2-t>C_{d-1}$, hence
$$
                   2c\le(d-1)(c+1-C_{d-1}).
$$
It suffices to use this inequality when the right side is nonnegative, since if no pole is possible the conclusion is immediate. Thus we may take
$$
 C_d=\left\lfloor\frac{(d-1)(C_{d-1}-1)-1}{d-3}\right\rfloor .
$$
In particular $C_{10}=12$ gives at least $d+2$ thereafter. The distinguished entry above two cannot be a loop. At an ordinary loop end the remaining end becomes an ordinary attachment. The componentwise smaller terms are precisely the ones already excluded.

**Keeping forced zeros as well.** Let $S_d$ exclude two heavy entries with sum at most $S_d$. Section 3 gives $S_{10}=11$. Take a pair $x\ge y>2$ of sum $P\le11$, by increasing sum. In the variable $x$ the ordinary pole cap against any of the $d-2$ ordinary entries is $P+1-S_{d-1}$, from fusing the pair with a two and retaining $y$. Against $y$ the cap is $P-1-C_{d-1}$, from fusing the two heavy entries. A negative cap specifies a zero. These follow from the **stable** collision orders, regardless of sign. If the fused entry were only two, the single-entry or square cutoff suffices. A heavy loop with $x=y$ gives the same estimate by applying the preceding-valence exclusion to the bridge itself, even above the universal elliptic order. Thus
$$
 P\le 2x\le(d-2)(P+1-S_{d-1})+P-1-C_{d-1},
$$
which is impossible when $P\le S_{d-1}$ and $C_{d-1}\ge d-1$. This propagates $S_d=11$ throughout.

Consequently the whole rational all-square symbol at the bouquet vanishes already from the reviewer's recursion. In addition no monomial with a single elevated **loop** through weight five survives. At forty flags the weighted order is therefore at least **84**. A pair of loops each raised to three would have cost 84. A vanishing of this particular rational symbol has not proved that the genus-twenty section vanishes.

## 7. A further finite check using the same section in two variables

This section and §8 are an optional strengthening for review. They are independent of the proof of §6. The useful new exclusion at ten will be $(5,5,3)$, total 27. In place of trying to prove vanishing of every cubic differential with twist two, use the compatibility of **two** such differentials.

Fix eight general points on a very general polarized K3 of genus eleven. For any two further points $x,y$ let $A_{xy}$ be the two-dimensional space of members through all ten, on the good locus. Put $V=H^0(S,\operatorname{Sym}^3\Omega^1_S(2H))$. Choose a volume form and write $v_p(D)$ for the vector obtained from the gradient of a member vanishing at $p$ by the alternating identification $\Omega^1\simeq T$. This vector carries one factor of $H_p$. For five general points $x_i$ and five general $y_j$ consider the following linear equations on ten independent elements $A_i,B_j$ of $V$:
$$
 A_i(y_j)\big(v_{y_j}(D)^3\big)=B_j(x_i)\big(v_{x_i}(D)^3\big),
 \qquad D\in A_{x_i y_j}.
 \tag{2}
$$
Choose fixed local frames of $H$ at the ten points. The two sides are values in fifth powers of $H_{y_j}$ and $H_{x_i}$ respectively. More intrinsically the left unknown carries the extra factor $H_{x_i}^5$ and the right one $H_{y_j}^5$. Both sides then belong to the same line.

I obtain **only the zero solution** to (2). The relevance is that for two marks of weight five, $m=3$, and nodal order at least three at both marks, the transfer of §2 divides by exactly the cube of the derivative determinant. It is the inverse-derivative substitution, followed by the alternating identification. For each fixed $x_i$ the resulting element of $V$ in the varying $y$ therefore evaluates back to the original incidence polynomial, and likewise with the roles reversed. The adjunction frames at both marks and the global Hodge and discriminant factors agree on the common incidence. Any constant lines from the fixed points can be trivialized once. Thus the two answers have to agree for every pencil member. A generically nonzero original symbol would give nonzero answers for general choices.

### 7.1 A special polarized surface

Let $Y$ be the blowup of the plane at eight general points, $L$ the plane class, $E_i$ the exceptional curves, and $M=-K_Y=3L-\sum E_i$. Write
$$
       P=6L-2\sum_{i=1}^6 E_i-E_7-E_8=2M+E_7+E_8.
$$
Then $P$ is ample. Indeed $M$ is ample on this degree-one del Pezzo surface, and $P\cdot E_i=1$ for $i=7,8$. Take a double cover $\pi:S\to Y$ branched in a general smooth member $f$ of $|2M|$. The usual degree-one del Pezzo facts used here can also be seen with a pencil of cubics. The pencil through eight general points has a simple ninth base point and no reducible member, as reducible cubics have codimension two. Every curve of zero intersection with $M$ would be contracted by the pencil away from that point, hence a component of a member, impossible. The system $|2M|$ is free away from the ninth point by products of cubics, and free there by restriction to a smooth member of the pencil, where the restricted line has degree two. The restriction is onto since $H^1(M)=0$ by the pencil dimension and Riemann–Roch. Bertini applies.

The covering formulas $K_S=\pi^*(K_Y+M)$ and $\pi_*\mathcal O_S=\mathcal O_Y\oplus\mathcal O_Y(-M)$ give a K3. $H=\pi^*P$ has square 20, hence is primitive by evenness as before. Its sections on the affine plane are sextics through the points with orders $(2^6,1^2)$, and $w$ times cubics through the first six, where $w^2=f$. The volume form on this chart is a constant times $dx\wedge dy/w$.

### 7.2 Exact rank certificate

[eleven_k3.py](eleven_k3.py) uses Python with NumPy and the prime 1009. It uses the following necessary conditions only. Split cubics according to the covering involution. On the étale open they are $G/f$ or $wG/f^2$, respectively, with $G$ a downstairs symmetric cubic. In coordinates $(f,y)$ a term containing $k$ copies of $df$ gains $k$ powers of $w$ after pullback. Thus in the invariant case denominator $f$ suffices, and the terms with $k=0,1$ of $G$ vanish on the branch. In the other case the denominator $f^2$ suffices after extracting $w$, the terms with $k=0,1,2$ vanish, and the term with $k=0$ vanishes twice. In particular $G$ is regular in the downstairs tensor bundle twisted by $2P+2M$ or $2P+3M$, respectively. This is seen along each divisor, hence on the smooth surface.

Back on the plane the two degrees are $d=18,21$ respectively. Use the basis
$$
 x^a y^b\,dx^{3-j-r}dy^j(x\,dy-y\,dx)^r ,
 \qquad 0\le r\le3,\quad 0\le j\le3-r .
$$
For $r=0$ take $a+b\le d-6$, and otherwise $a+b=d-6$. The three displayed linear forms in differentials are regular in $\Omega^1_{\mathbb P^2}(2)$. The list is independent by homogeneous degree and independence of the binary monomials after removing the common power of $x\,dy-y\,dx$. The dimension is $2(d-1)(d-5)$ by the symmetric Euler sequence (the contraction on global polynomials is surjective here, or use the following direct infinity check). On $x=1/t,y=s/t$ a top homogeneous part of degree $d-6+r$ needs at least $r$ angular factors to lose the extra $t$-poles, hence divisibility by $(x\,dy-y\,dx)^r$. Different homogeneous degrees cannot cancel in a given differential component. This gives exactly the same list.

At a blown-up point $(a,b)$ substitute $x=a+t,y=b+st$ and differentiate. Require all coefficients below $t^e$ to vanish, testing $s=0,\ldots,e+2$. Here $e=6,4$ on the first six and last two exceptional divisors, or $7,5$ in the other case. At 180 smooth affine branch points with $f_x\ne0$, test the indicated powers by evaluating $G$ on $(-f_y,f_x)+z(1,0)$. The constant and linear terms in $z$ must vanish, also the quadratic and the $x$-derivative of the constant in the anti-invariant case.

The resulting dimensions of the successive nullspaces are
$$
\begin{array}{c|r|rrrrrrrr|r}
 &\text{plane}&1&2&3&4&5&6&7&8&\text{branch}\\ \hline
 +&442&380&318&256&194&132&70&42&16&3\\
 -&640&556&472&388&304&220&136&92&49&3 .
\end{array}
$$
Keep all six candidate cubics, whether or not every one gives a section. The twelve sections of $H$ leave four through the eight fixed points. For each selected pair the two further evaluations leave a pencil. On a basis $D_0,D_1$ test $D_0+kD_1$ for $0\le k\le3$, with $v=w(-D_y,D_x)$. The script obtains a **100 by 60 matrix of rank 60**. Modular echelon operations use signed 64-bit integers. The largest raw power in the sample table is $1008^6<2^{63}$. The remaining powers are modular. An unreduced elimination entry grows by at most $1009^2$ per pivot through at most 640 pivots, before normalization by at most 1009.

For clarity about specialization, all these are ranks of explicit linear systems. One can impose the preliminary conditions on each of the ten independent copies of the full plane spaces and append (2) directly. The two successive kernel calculations simply perform elimination on this joint system. Full column rank of the joint system persists under lifting. The eight plane points lift generally with the sextic double-point conditions still independent. The sextic coefficients lift in that kernel, the 180 branch points lift with it by $f_x\ne0$, and the eighteen points on the cover lift since $w\ne0$. All choices can be taken general in characteristic zero subject to these incidences, by these smooth local parameters (equivalently by general lifts over the 1009-adic integers and an embedding of the resulting finitely generated field in $\mathbb C$). In particular smoothness of the lifted cover uses Bertini, without needing a smoothness assertion for the chosen reduction. The indicated dimensions of the hyperplane systems persist by maximal evaluation rank. Finally injectivity of (2) on actual global sections is open in the family of polarized K3s with the indicated points. For instance form the degree-zero kernel of evaluation on the ten copies of the bundle of symmetric cubics on the surface, imposing the four linear conditions per pair in their finite-dimensional target. Upper semicontinuity follows from a local finite complex computing cohomology in nonnegative degrees with evaluation appended in degree one. Equivalently, use the closed incidence in the relative projective space of possible nonzero tuples of sections, built by cutting with a sufficiently positive relative divisor. Irreducibility of polarized K3 moduli as in TwelveFlags §16 gives the assertion for a very general surface.

## 8. The sum-twelve test and the next seed

The following is an application using both §§5 and 7. For total 28 at ten the low genera are excluded as in TwelveFlags §14. Here $e\le2$, and a positive $e$ leaves fiber degree at most two, below the nodal orders used below. At total 27 and 26 the earlier reductions apply. In the only new lists with repeated raised entries where the two can form a loop, an extra loop cost lowers the available degree. We give the checks individually.

1. At ten, $(5,3,3,3)$ has total 26. At the five the node sum is at least six by §5, and at six only $(3,3)$ occurs because the only possible eleven-flag list of total 27 has five entries of weight three and all others two. Apply §2.2. If two threes are loop mates the degree instead drops to zero. The order two on $B$ already contradicts $5<6$.
2. At ten, $(7,3,3)$ has total 27. At the seven the node sum is at least eight, since sum seven requires a four at total 27. Thus $m=3,a=4$ give twist one. If the threes are mates the degree drops to one and the twist to $7+2-12<0$.
3. At eleven, $(6,3,3)$ and $(5,3,3,3)$ at 28 now have at most simple poles at the largest mark. Double poles with an ordinary mark give §5 or step 1, and with a three give $(7,3)$ or $(6,3,3)$ at ten. Triple poles would leave a four or higher at ten and total 25. A six needs more than ten simple poles. A five needs all ten but a simple pole against a three gives step 2. These cases with §3 and the previous pair exclusions eliminate every five or higher at eleven and 28.
4. At ten, $(9,3)$ has total 28. At the nine the node sum is at least ten by step 3 and §5, so $m=4,a=6$ give twist $-1$.
5. At ten, $(5,5,3)$ has total 27. The two fives cannot be loop mates by the degree deficit. At either five the retained five gives node sum at least seven by step 3. With one high component and no other components the hypotheses of (2) are exact, $m=a=3$. Ordinary loops cost no additional powers and become additional marks when cutting to eleven. With $e=1$ the fiber degree is at most one and both fives must be on the high component by the degree deficit. Thus the list is excluded.
6. At eleven, $(5,5,3)$ at 29 requires double poles at a five or all ten simple poles. A double against an ordinary gives step 5, a double against the other five or the three gives $(8,3)$ or $(6,5)$ at ten. A triple against an ordinary gives §3 step 5, and higher poles or triples against raised marks are excluded by the lower lists. A simple pole against the other five would give step 4, also impossible. Loop mates cannot have that pole either.
7. At ten, $(8,4)$ and $(7,5)$ at total 28 require node sum at least eight at the largest mark, by §5 and step 3. At eight only $(4,4)$ is possible. Indeed for $(8,4)$ the new total is 28, settled by step 3. For $(7,5)$ it is 29 and the other choices give $(6,5)$ or step 6. Thus $m=a=4$ and the only possible degree-four term is $u^2v^2$. Transfer as in §2.2 sends its leading form to the **square** of the Hessian up to scale by multiplicativity. The twists are respectively four and three. On $B$ the coefficient belongs to $K^2(2H)$ or $K^2(H)$. Both have zero sections since contraction by a constant covector on $W$ and multiplication by a section of $H$ if needed would give a section of $K(2H)$ nonzero on any chosen component where the original was nonzero. Division by $B$ then leaves twist at most one, impossible.
8. At eleven, $(9,3),(8,4),(7,5)$ at total 30 therefore have no double poles against ordinary positions at the higher weight. Triple and higher poles give the earlier excluded pairs or lower terms. Any pole against the other heavy position gives a single weight at most eleven. Ten simple poles cannot supply any of the three degrees.

The componentwise predecessors here can be checked without any assumption about the remaining ten-flag $(3^5)$. At ten, lowering one entry of the lists of total 26 or 27 leaves either a previously excluded pair, a weight at least four at total 25, $(6,3,3)$ at 26 or $(5,4,3)$ at 26. For total 28 all immediate predecessors are excluded pairs or single entries. The same check at eleven uses the cutoff at 27, the five cutoff of step 3 at 28 and the pair exclusions at 29.

At ten, a single thirteen now has $m=7$. The low-genus bounds of §4 are unchanged since a cut through genus nine still requires seven marks and a cut in genus ten still requires six. In the presence of a bridge it must have genus one on the cut-off side, again impossible. For high genus $e\le3$ and a positive $e$ leaves degree at most five. The divided nodal order is at least eight, and at eight only the term $u^4v^4$ remains by step 8. For $e=0$, §2.1 therefore gives order nine along the lifted curve. The twist is $13+14-27=0$, impossible. Thus $C_{10}=13$ is available, and $C_d\ge d+3$ propagates by §6. Section 8 alone does not settle $(6,6)$ at ten or eleven. Section 9 treats the ten-flag term separately. It is **not** needed in the thirteen test.

## 9. The remaining pair via a cubic Wronskian

This is a further proposed improvement to $S_{10}=12$. It uses §5, the cutoff for fives at eleven and 28, and a second exact calculation now in [eleven_k3.py](eleven_k3.py). No part of the earlier arguments uses this section.

### A cubic divisible by the two branch variables

At ten consider $(6,4,3)$, total 27. Its immediate predecessors are $(5,4,3),(6,3,3),(6,4)$, already excluded. Apply the reduction of §3 at the six. With retained four and three the two new powers must sum to at least seven, by the cutoff for fours at eleven and 27. At equality $(5,2)$ is impossible by the cutoff for fives at 28. Thus the divided leading cubic at the marked node is divisible by $uv$. The positive-$e$ case is excluded by degree. In the remaining case $m=a=3$, giving
$$
                 T\in H^0(S,\operatorname{Sym}^3\Omega_S^1(3H)).
$$
The adjugate calculation of §2.2 shows that $T|_B$ is divisible by the Hessian. The degree-three version amounts to substituting the same two covectors for $z,w$ in the homogeneous cubic. Since the Hessian is everywhere nonzero, the factorization extends over $B$ and the coefficient is a section of
$$
          K(2H)\otimes\Omega^1_S|_B = Q(-H)\otimes\Omega^1_S .
$$
This space has dimension at most one. Tensor the twisted jet presentation in §2.2 with $\Omega^1_S$. We have $H^1(\Omega^1_S(-H))=0$ by duality, the volume form and TwelveFlags §12, and $H^0(\Omega^1_S)=0$. Thus the coefficient comes from $H^0(\Omega^1_S\otimes\Omega^1_S)$, spanned by the volume form by vanishing of the untwisted symmetric square.

Here is why a nonzero multiple of this section cannot lift to $T$. Fix an ordered basis of $W$ and a volume form $\omega$. On a coordinate patch choose a holomorphic torsion-free connection $\nabla$ preserving $\omega$, for example the flat connection in volume coordinates. Write $s$ for the row of the three local equations of the net, and form the local cubic in a tangent vector $v$
$$
        R_\nabla(v)=\det(s,ds(v),\nabla^2s(v,v)).
$$
It transforms by the cube of the change of frame of $H$, since the derivative corrections are earlier rows. On $B$ this is the Hessian times the image of the volume form in the coefficient line above, up to a fixed sign. Indeed in a volume basis the matrix of first jets has rows $s,s_1,s_2$. Applying its adjugate to the jet with zero value and derivative $\iota_v\omega$ gives $s\times ds(v)$ up to sign. This implements the determinant identification $Q=K(3H)$ on $B$. Pairing with the last row gives the stated Hessian product. At general points of $B$ this cubic is nonzero since $s$ does not vanish, the jet matrix has rank two and the Hessian is nonzero.

If $T|_B$ is nonzero, rescale $T$ so that its restriction equals $R_\nabla|_B$. Their difference is divisible locally by the jet determinant $J$ measured using $\omega$. For two such connections differing by $C$, one has
$$
           R_{\nabla+C}(v)-R_\nabla(v)
                   =-J\,\omega(v,C(v,v)).
$$
At each point the differences are symmetric bilinear maps $C$ with $\mathrm{tr}\, C(v,-)=0$. The map to cubics on the right after removing $-J$ is an isomorphism. Lowering the output index with $\omega$ makes exactly a fully symmetric tensor, as the trace condition kills the remaining antisymmetric pair in dimension two. Thus locally a unique holomorphic torsion-free volume-preserving connection gives $R_\nabla=T$. Uniqueness away from $B$ glues these local connections everywhere. This is impossible on a K3. Its tangent bundle has second Chern number 24, while the curvature of a holomorphic connection is of type $(2,0)$, giving zero second Chern form by Chern–Weil on a surface. Therefore $T|_B=0$, and removing $B$ leaves an untwisted symmetric cube, impossible.

At eleven, $(6,4,3)$ at 29 now cannot have double poles at the six, since they yield the just excluded ten-flag list or $(8,3),(7,4)$ at ten. Triple poles against ordinary flags give $(5,4,3)$ there, fourth poles give $(4,4,3)$, and higher poles are impossible. Against raised flags higher poles give earlier pairs. Ten simple poles do not suffice.

### A quartic with twist two

On the very general genus-eleven K3 I obtain
$$
                 H^0(S,\operatorname{Sym}^4\Omega_S^1(2H))=0.
$$
Use the same surface and calculation as §7. In degree four both signs require only denominator $f^2$. The invariant numerator thus has degree 24 and exceptional orders eight and six. Its coefficients with zero or one factor of $df$ vanish twice at the branch, and those with two or three vanish once. In the script these are the first four polynomial coefficients in $z$ and the first two coefficients of the $x$-derivative. The derivative tests are valid since the change from $(df,dy)$ to evaluating on the vector pencil is invertible triangular with diagonal units at $f_x\ne0$ and $dy(1,0)=0$. The anti-invariant numerator has degree 21 with orders seven and five and the same branch tests as for cubics. In the plane basis replace three by four and $d-6$ by $d-8$. The successive dimensions are
$$
\begin{array}{c|r|rrrrrrrr|r}
 &\text{plane}&1&2&3&4&5&6&7&8&\text{branch}\\ \hline
 +&935&805&675&545&415&285&155&82&17&0\\
 -&665&565&465&365&265&165&65&18&0&0 .
\end{array}
$$
The maximum pivot count in this second calculation is 935, still safely within the bound of §7 with 935 replacing 640. The same lifting argument proves the vanishing.

At ten, $(6,6)$ has total 28 and cannot be a loop by the degree deficit. At either six the node sum is at least eight. Sums up to six would retain a six through total 28 at eleven. Sum seven would give $(6,5)$ or the just excluded $(6,4,3)$ at 29. The positive-$e$ case is excluded by degree as in §8. Otherwise $m=a=4$ gives precisely the impossible quartic of twist two. This finishes $S_{10}=12$ and hence $S_d\ge12$ at every valence by §6. Thus a single elevated loop through six is excluded at the bouquet. This improvement alone does not raise the total bound 84 in the presence of several elevated loops.
