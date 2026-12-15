# Audit of the genus-eleven net and a two-mark improvement

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December. I use the hypotheses of [TwelveFlags](TwelveFlags.md), including the unmarked section, ordered stack smoothing parameters, the stated K3 geometry and [FlagRecursion](FlagRecursion.md). **The marked-node and ramification argument passes.** I give checks below and propose two additional gains
$$
\operatorname{ord}_{R,\mathrm{weighted}}F\ge
\begin{cases}
d+15& d=10,11,\\
d+16& d\ge12.
\end{cases}
$$
These are lower bounds. At larger valences one should also take the maximum with the stronger estimates in TwelveFlags. The new steps use two different moving marks of the same section, then the differential of the genus-eleven K3 moduli map. They require independent review.

## 1. Checking the marked-node comparison

On an ordered smooth deformation chart a chosen node equation changes by a unit. Thus the weighted lower bounds are monomial ideal containments. At the minimum, the corresponding monomials give separate line summands. A vanishing statement at this minimum extends over **both** factors of the ordered gluing source by density. For example, an eleven-flag estimate still applies with the central sphere split into a ten-flag sphere and a three-flag sphere. Persistence on the complementary factor alone would not suffice here.

At a marked node write $u,v$ for the two new node parameters. The old edge of exponent $c$ can be smoothed, giving a central sphere with eleven flags. If the old weighted total was $s$ and the eleven-flag bound is $L$, every contributing monomial satisfies
$$
\operatorname{ord}_u+\operatorname{ord}_v\ge L-s+c.
$$
On the opposite factor the irreducible boundary has local equation $uv$ up to units, since each branch is nonseparating. Thus division by its square leaves the ideal $(u,v)^{L-s+c-4}$ when the exponent is positive. A loop at the old center contributes both flag weights. Any handle cut wholly in the complement contributes zero to this inequality. Extraction of its two powers commutes with the inequality by independence of the node coordinates. This reasoning uses only an intrinsic first symbol or a componentwise minimal monomial, never a free higher Taylor coefficient.

I checked the geometric points in §§3–4 of TwelveFlags as follows.

* Work over the complement in $S$ of the finite base set. The incidence is a smooth projective-line bundle there. One must remove base points **downstairs**. Their preimages can be divisors. After this removal, the exceptional sets in the threefold have codimension at least two by the stated dimension counts. The nine fixed marks never coincide with the moving point. On the good open the product of the ten cotangent lines with the Hodge and boundary factors has class $(s-24)\xi+c\pi^*H$ when all ten weights sum to $s$. The discriminant line is pulled back from the complete linear system, so the net need not be everywhere transverse to its discriminant.
* At $s=24$ extension over codimension two and constancy on the projective fibers give the section of $cH$ downstairs. It extends over the finite base set by smoothness of $S$. The rank of the first-jet map at the general zero on any component is two, by the dimension-19 singular incidence over a dimension-18 space of ordered points. A positive-dimensional kernel in projective space along a curve would violate that count. Non-base evaluation and the invertible Hessian at an ordinary node imply simple determinant vanishing. This proves reducedness in codimension one on every component, which is what degree comparison requires.
* At such a singular member the smoothing parameter in the net has nonzero differential, by evaluation at the non-base node. The incidence has local coordinates $u,v$ and one further parameter with original smoothing $t=uv$. The universal curve with its added marking inserts the three-point component at $u=v=0$. The line identification on the good locus and its inverse both extend on this smooth neighborhood, so the multiplicity is unchanged by the trivialization. A local section of the projective bundle through the given point transfers an ideal-power bound to the maximal ideal at the underlying surface point. Holding on an open set of each reduced ramification component, it gives the claimed multiplicity in the divisor of the scalar.

For a pole extraction on the central sphere at the minimum $s=d+14$, a pair collision has ordinary order at least $-1$. A genuine simple pole produces weight $b_i+b_j-1$ on the new attachment and total $s-1$ on the remaining sphere. These are **leading** weights by the preceding-valence bound. A loop with one end moved becomes an attachment, and a loop with both ends moved becomes internal. The same count therefore works in the presence of loops. At $d=11,12$ a loop is independently impossible at this minimum. Its mate requires ordinary order at least $12-2b$ by the elliptic bridge, leaving at least twelve simple poles to find among at most ten other positions on a differential of degree $-2b$.

## 2. The ten-flag equality case including loops

Allow $l$ loops and total weight $s=24$ or $25$, considered successively at the first possible order. The genus count and cut calculation of TwelveFlags §6 apply to **arbitrary partitions** here. Only the upper bound $2m_i+s-20$ on the cut was used. For lower genera through nine the bound is at most 21, and for genus ten at most 21 on at most eight marks. For $h_i\ge11$ the genus-eleven degree bound is
$$
 s-24-2\sum_{j\ne i}(m_j+2h_j-2).
$$
The other summands are positive by stability. Thus the complement is connected, of genus $11+l$ with $10-2l$ attachments. Any loop with exponent greater than two would decrease this last upper bound by at least two, impossible. Every heavy flag is a true attachment.

After cutting $l$ handles successively, all their first exponents are two. Indeed a last power $M\ge3$ would lower the degree by at least $84-2l$ from its upper bound $s-24\le1$. This leaves a nonzero section on genus eleven with ten marks of total weight $s$, the new marks of weight two. The leading monomial on the old graph is retained by first fixing the central data and then taking the successive nonzero symbols in the complement. In particular the marked-node comparison of §1 still applies at every **old heavy mark** of this section.

At $s=24$ and $L=25$ it follows first that no weight $c\ge5$ can occur, since $c<3(c-3)$. Thus the argument of TwelveFlags §5 eliminates weight at least four at eleven flags and total 25. We can now sharpen the ten-flag test whenever a weight four remains among the other flags. In that case the lift of total 25 vanishes, so we may take $L=26$ in §1 **at that mark**.

## 3. Two marks of the same section

The following comparison costs no global descent over a product of surfaces. Take ten weights of sum 24, fixing eight marks generally on the same very general K3. Call the two remaining points $p,q$. Suppose moving $p$ with $q$ fixed forces the scalar to vanish on the ramification curve for that net. Suppose also that moving $q$ with $p$ fixed forces vanishing on its ramification curve and that the weight at $q$ is three. I claim this is impossible.

Through the eight points there is a four-dimensional vector space $V$ of sections. For general $p$ there is a unique projective member $D_p$ singular at $p$. Indeed, impose the three independent jet conditions first, then the eight general point conditions successively on the resulting integral linear system. The member has an ordinary node at $p$ and is smooth elsewhere for general data by the singular-incidence count. The family of pairs $(p,q)$ with $q\in D_p$ is irreducible over this open by integrality and flatness of the Cartier curves. It dominates the $q$ surface since infinitely many distinct integral curves occur, each with only finitely many singular points.

For a general such pair, the net through $q$ and the fixed eight has $p$ in its ramification divisor. In particular the **same original section** vanishes for every good member of the pencil through all ten points, by fiberwise constancy. To verify the good locus here, the kernel of evaluation at $p$ in $V$ has dimension three. A general $q\in D_p$ imposes one more condition, since a second section containing $D_p$ would be proportional to its equation. Thus $p$ and $q$ are both non-base points for the two respective moving-point constructions. The pencil contains $D_p$, which has just the one node. Its other independent member is smooth at $p$ by uniqueness of $D_p$ with vanishing jet. Around $D_p$ the pencil therefore has members smooth at all marks, with at worst one node elsewhere, already sufficient for the comparison.

Now keep $p$ fixed. The scalar $f_q$ for the moving $q$ vanishes along $D_p$, by this same incidence and comparison on a good member of the pencil. But $D_p$ is **not** a component of the ramification divisor of the net through $p$ and the eight fixed marks. Restrict two sections completing $D_p$ to a basis of this net to $D_p$. Their ratio is nonconstant, again by integrality and the divisor class. Its derivative along $D_p$ is nonzero generically in characteristic zero. The defining section of $D_p$ contributes a nonzero derivative normal to it. Hence the first jets have full rank at a general point of $D_p$.

The ramification divisor has class $3H$ and is reduced in codimension one. Its sum with $D_p$ has class $4H$, impossible inside the divisor of the nonzero section $f_q$ of $3H$.

Apply the comparison in the following order, to avoid circular use of the next-valence estimate.

1. The pattern $(4,4,2^8)$ is excluded by taking $L=26$ at either four. The scalar has to vanish twice along $3H$.
2. For $(4,3,3,2^7)$ take $p$ of weight four and $q$ of weight three. The original $L=25$ gives ramification vanishing at $p$. At $q$ the four is retained, so $L=26$ gives ramification vanishing there as well. Section 3 excludes this pattern.
3. At eleven and total 25 a weight three is now impossible. A forced simple pole of its differential would produce at least four at ten. This proves $L=26$ unconditionally at eleven.
4. The last ten-flag pattern $(3^4,2^6)$ has ramification vanishing at each three by this new bound. Use two of them in §3.

Thus order 24 is excluded at ten even with loops. Pair recursion gives $d+15$ for every $d\ge10$.

## 4. A differential with one twist

I checked the determinant conversion in TwelveFlags §§8–9. In general let the sum of the ten weights be $24+m$ and the moving weight be $c$. Write $A$ for the rank-two evaluation kernel of the net away from its finite base. The section there lies in $\operatorname{Sym}^m A^*\otimes H^c$. Exterior pairing followed by the derivative gives a generically invertible map of the symmetric-power factors with target $\operatorname{Sym}^m\Omega_S^1\otimes H^{c+2m}$. If the order along the lifted marked node is at least $a$, the image is divisible by the $a$-th power of the jet determinant. Indeed, locally let $z=0$ be the reduced determinant and $w=0$ the kernel direction over it. The coefficient of $w^j$ has at least $a-j$ powers of $z$ when $j\le a$. Exterior pairing sends the corresponding $j$ dual factors to vectors whose derivative vanishes along $z=0$, gaining the other $j$. This proves the net test
$$
 H^0\left(S,\operatorname{Sym}^m\Omega_S^1\otimes H^{c+2m-3a}\right)\ne0 .
$$
This is useful beyond the single heavy position in TwelveFlags.

For a very general genus-eleven K3 one has
$$
                         H^0(S,\Omega_S^1(H))=0.                  \tag{3}
$$
Here is a derivation using the assumed dominance. The space of pairs $(S,D)$ with $D$ smooth in the primitive genus-eleven system has dimension $19+11=30=\dim\mathcal M_{11}$. Its map to curves is therefore generically étale in characteristic zero. Infinitesimal deformations of a smooth pair are $H^1(T_S(-\log D))$ by gluing local trivializations preserving the divisor. The infinitesimal map to deformations of the curve is restriction of tangent vector fields along $D$. For completeness the pair has no infinitesimal automorphisms, and the obstruction space $H^2(T_S(-\log D))$ vanishes. Its dual is $H^0(\Omega^1_S(\log D))$, zero by the residue sequence since $H^0(\Omega^1_S)=0$ and the boundary of the constant residue one is the nonzero class $c_1(D)$. The pair already retains the polarization $\mathcal O_S(D)$.

In the exact sequence
$$
 0\to T_S(-D)\to T_S(-\log D)\to T_D\to0
$$
we have $H^0(T_D)=0$. Thus generic injectivity gives $H^1(T_S(-D))=0$. By Serre duality $H^1(\Omega_S^1(H))=0$, and $H^2$ vanishes by absence of vector fields after multiplying by a section of $H$. Riemann–Roch gives $\chi(\Omega_S^1(H))=4+40-44=0$, proving (3).

At ten flags, total 25, a weight $c\ge5$ is now impossible. Section 2 applies, and $L=26$ gives $a=c-3$. At $m=1$ the test gives $\Omega_S^1((11-2c)H)$, excluded by (3) and multiplication by a section of a nonnegative power of $H$.

By simple-pole extraction this excludes every weight at least four at eleven flags and total 26. In particular a loop cannot intervene. At twelve, total 27, there must be a weight at least three. Its forced pole would give at least four at eleven. This proves $d+16$ for $d\ge12$ by pair recursion.

## 5. The one-flag continuation

The one-flag recursion in TwelveFlags §10 is legitimate even above the minimum total degree. A possible contaminating term must be no larger in **every** incident exponent, since the ordered node equations change by units. When all ordinary edges have exactly their mandatory squares, the only possible lower terms have a smaller distinguished exponent. The successive one-flag exclusions kill these. After collision, treating the two original edges as internal parameters is legitimate. They remain distinct from the new smoothing parameter. For a loop with one endpoint in the collision, its other endpoint still counts once. The remaining vertex is therefore again tested with all other weights two. At eleven flags, for $c\ge6$ ten simple poles are insufficient. At later valences even a simple pole produces an excluded one-flag term at the preceding valence in the stated range.

### A proposed extra step

Assuming the preceding improvements, I get $d+19$ for $d\ge17$. Try the first surviving one-flag term $(9,2^9)$ at ten. Thus $m=3$. The lower-genus alternatives in TwelveFlags §6 remain excluded. Through genus nine the cut order is at most 23. For genus ten with at most seven attachments it is at most 21, and with eight the other genus-two component has cut order at most 11. At high genus the inequality $3-2\sum_{j\ne i}(m_j+2h_j-2)\ge0$ leaves just the connected complement or the exceptional trivalent sphere. Cutting handles again forces each new order to be two, since the upper bound at two is at most three and a higher power loses at least $84-2r$ with $r\le5$.

At the marked node the other nine flags cost 18. Thus the two new orders sum to at least eight. Equality would give a weight at least four at eleven and total 26, excluded by §4. So the section after division vanishes to order at least five.

In the exceptional case the large component has $7-2l$ attachments and genus $12+l$. Its weight after cutting the $1+l$ handles is $9+2(6-2l)+4(1+l)=25$, on nine marks. With the other eight fixed the projective plane through a general moving point always contains a good member singular there, as in TwelveFlags §7. A linear form on that plane cannot vanish to order five at one point without being identically zero. Restriction to the plane preserves the ideal-power lower bound. This contradicts nonvanishing for a general point.

In the connected case the test in §4 gives a nonzero section of $\operatorname{Sym}^3\Omega_S^1$, since $9+6-15=0$. Here is a direct exclusion. Its binary cubic discriminant is constant because the determinant of the cotangent bundle is trivial. If the constant is nonzero, the three distinct factor lines give a finite étale cover of the simply connected K3, so they split into three global lines. Any two split $\Omega_S^1$, impossible for $c_2=24$ and Picard group generated by $H$. Otherwise a nonzero generic cubic has a unique multiple factor line, and its remaining factor line is also defined over the function field, possibly equal to the first. Saturate the two lines as $L,M\subset\Omega_S^1$. These are line bundles on the smooth surface, subbundles away from finitely many points. Both have negative degree since an effective one would give a one-form. The section lies in $L^2M$ away from those points, since the product map of the lines has nonzero fiber even where the two directions coincide. Extension gives a section of a negative line bundle, impossible.

At eleven this extra ten-flag exclusion rules out a pole of order two or higher for the distinguished weight nine. Ten simple poles cannot supply degree $-18$. Thereafter the preceding-valence test excludes distinguished weight $20-d$ successively for $12\le d\le17$, using the smaller one-flag exclusions of TwelveFlags. At seventeen the existing $d+18$ bound leaves only a single weight three at equality, now excluded. Pair recursion propagates the gain.

## 6. Review of the later improvements in TwelveFlags §§12–16

**Conditional pass through $d+21$ for $d\ge19$.** The following checks use irreducibility of the moduli of primitively polarized degree-20 K3 surfaces in addition to the earlier geometric inputs. The argument in §16 removes any need to grant the holonomy calculation in §12.

At eleven flags with nine twos, let the remaining weights be $x\ge y\ge2$. The one-flag cases $y=2$ follow successively from the earlier ten-flag exclusions. For $x+y=8$ the whole symbol is excluded by the weight-four cutoff at eleven and total 26. For $x+y=9$, a pole of order at least two at $x$ would cost at most 25 at ten. At order two the new weight is at least five. At higher orders all weights are excluded at the resulting total. Thus $x\ge6$ is impossible by degree, and $x=5,y=4$ would require a simple pole with the four, giving a single eight at ten. This proves the order-six marked-node estimate needed at $m=3,4$.

At total 26 **at ten**, the cases used for $m=5$ are componentwise minimal. At total 25 any entry at least five is gone, and the two raised weights at 26 sum to ten. Decreasing either by one leaves a weight of at least five. A raised loop with two fives is impossible by the cut deficit. If the exceptional trivalent sphere occurs, it carries only twos and the genus-eleven plane has degree zero. Positive nodal vanishing already suffices there. In the connected case the following sequence checks the dependencies.

* $(7,3)$ at ten requires node sum at least eight. Sum seven would give a weight at least four at eleven and total 26. The resulting differential has symmetric degree two and twist $7+4-12=-1$.
* $(5,3,3)$ at eleven and total 27 has at most simple poles at the five. A pole against either three would give $(7,3)$ at ten. The eight ordinary positions cannot supply the required ten poles. This completes the exclusion of every five or higher at eleven and total 27.
* Thus $(5,5)$ at ten requires node sum at least seven by retention of the second five. Its symmetric square has twist $5+4-9=0$. For $(6,4)$ the retained four rules out sum six at total 26, so sum at least seven gives twist $6+4-9=1$.

The twist-one calculation in TwelveFlags §16 works. The ambient smooth K3 divisor of type $(2,2,2)$ has primitive polarization $(1,1,2)$, since its square is 20 and dividing by two would give the odd square 5. With the conormal of rank one, multiplication of symmetric powers gives exactly the indicated short exact sequence. For the middle ambient summand to have a section one would need $a=b=0$ and $c\le1$, impossible for $j\ge2$. The correction term with twist $H-D$ has two strictly negative entries, so its first cohomology vanishes. With twist $H-2D$ all three are negative, killing the second cohomology. The restriction sequences therefore give the desired vanishing by Künneth. Upper semicontinuity on the irreducible polarized moduli space gives the assertion for each fixed $j$ on a very general surface. This does **not** prove the case $j=1$, for which the differential-of-moduli argument in §4 is still needed.

Consequently at eleven all pairs summing to ten are excluded. A double pole against an ordinary position would retain the forbidden ten-flag pair, and a double against the other raised position would give a single eight. Higher poles have already been excluded. For $(5,5)$ all ten simple poles would be required, including the forbidden fusion to a single nine. If the two fives are loop mates their bridge forbids that pole directly. Every other pair needs more than ten simple poles at the heaviest mark. This gives order seven at the marked node for $m=5$.

For the last cut in §16, the low-genus exceptional counts use $2m_i+9$ and the stated three-mark genus-two pencil. For a large genus, put $e=\sum_{j\ne i}(m_j+2h_j-2)$. The large component must carry the distinguished flag, since without it the degree estimate loses all nine extra powers. Then $0\le e\le2$. When $e\ge1$ the degree of the fiber polynomial is $5-2e\le3$, smaller than seven. The jet conditions leave projective dimension at least $e-1$ and the bad marked singular choices have dimension at most $e-2$ over a general moving point, so one good point supplies a contradiction. When $e=0$ the symmetric degree is five with twist $11+10-21=0$. This finishes the new ten-flag exclusion. The degree argument at eleven and the preceding-valence argument thereafter propagate the bound to nineteen. At valence twenty the total of all squares is 40, strictly less than 41. At the forty-flag bouquet the order is at least 61, rounded up to 62 by parity. This leaves the needed order 81 out of reach.

## 7. The low genera at the next test only

For the next monomial $(12,2^9)$ a bridge becomes numerically possible. If present it must carry the twelve. The opposite component genus $h_i$ is at most 15 by $1+2(h_i-11)\le10$, so the separating bounds force $h_i=1$. Removing this component leaves $\sum(h_j-m_j)>0$ on the others. Each has only twos. A component with $h_j>m_j$ is impossible by the usual pencils through genus nine, the nine-point net at ten, or the high-genus degree estimate with no extra powers.

Without bridges, a low component with $h_i>m_i$ and cut at least 24 must carry the twelve. For $h_i\le9$ this requires $m_i\ge7$. For $h_i=10$ the moving-net threshold requires $m_i\ge6$. All remaining components carry only twos. At eight attachments the other two-attachment genus-two or genus-three cut is impossible. At seven the remaining component has three attachments and genus $12-h_i$ in $\{2,3,4\}$. At six with $h_i=10$ the possibilities for the rest are a four-mark genus-two component, a two-mark genus-three component and a loop, or two two-mark components of positive genera summing to three. The two-mark cases are already excluded. For four marks on the genus-two quadric the independent-evaluation argument still works, since the restriction series on the curve has projective dimension ten. Three marks on a general plane quartic similarly work by its complete degree-sixteen restriction series. Its pencil has degrees $(\lambda,\delta,\psi_i)=(3,27,1)$ by adjunction and the blowup of 16 base points, giving $36+6-54<0$. In genus four the three-mark K3 test applies. This disposes of the low genera **only**. The eleven-flag pairs of sum eleven still require further arguments.
