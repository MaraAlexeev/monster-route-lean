# A nodal member of the genus-eleven net

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument, December 15. For independent checking. Assume the unmarked genus-twenty hypotheses, the geometric inputs and the $d+14$ bound of [FlagRecursion](FlagRecursion.md), including its persistence over further degenerations. I obtain
$$
  \operatorname{ord}_{R,\mathrm{weighted}}F\ge d+15\qquad(d\ge12).
$$
This excludes both $(4,2^{11})$ and $(3,3,2^{10})$ at twelve, as requested in [FlagReview](FlagReview.md). The new input is the **order along a ramification curve** in a genus-eleven K3 net. The eleven-flag bound used to get that order is the old one, so there is no circular induction. The same argument also eliminates the eleven-flag symbols of weight 25 having a flag of weight at least four.

**Subsequent extensions in this note.** Sections 6–10 prove a proposed $d+18$ from sixteen. Sections 12–14 strengthen this to $d+20$ from eighteen, using the two-mark argument of [TwelveAudit](TwelveAudit.md) and additional K3 differential facts. The first five sections alone suffice for both requested twelve-flag cases. Sections 15–16 push to $d+21$ from nineteen by a separate K3 specialization and identify the next open tests.

## 1. Equality at ten flags without loops

Take a loop-free rational vertex of degree ten and a nonzero monomial of total incident order 24. It belongs to the first symbol. Smooth the complement generally to curves of genera $h_i$ with $m_i$ attachments. Bridges cost too much, so $m_i\ge2$, $\sum m_i=10$, $\sum h_i=10+k$ for $k$ components. The first order on the cut around $X_i$ is at most $2m_i+4$ because the other flags each cost at least two.

If all $h_i\le10$, choose a component with $h_i>m_i$. Up to genus nine the K3 pencil excludes this since $2m_i+4\le20<24$. At genus ten we have $k\ge2$, $m_i\le8$ and the [moving net](NodalNet.md) excludes $2m_i+4\le20$. For $h_i\ge11$ the counting identity reads
$$
 m_i+2(h_i-11)=10-\sum_{j\ne i}(m_j+2h_j-2).
$$
Each term subtracted is positive by stability. If $k>1$, the degree on the last genus-eleven pencil in [FlagRecursion](FlagRecursion.md) is at most $2m_i+4+4(h_i-11)-24<0$. This also covers $h_i=11$ directly. Thus $k=1$, $h_1=11$.

Fix the ten central positions generally. Dividing the coefficient on the opposite ordered factor by the two irreducible-boundary zeros gives a nonzero section
$$
 \sigma\ \in\ H^0\!\left(\overline{\mathcal M}_{11,10},
 12\lambda+\sum_{i=1}^{10} b_i\psi_i-2\Delta_{\rm irr}\right),
 \qquad \sum b_i=24.
$$
We retain its origin as a symbol of $F$ throughout.

## 2. What happens at a marked node

Let $c=b_{10}$. In the genus-eleven curve put mark ten on a three-pointed rational bubble inserted at a nonseparating node. Write $u,v$ for its two smoothing parameters towards the normalization. In genus twenty the bubble also carries the old edge of order $c$ to the central sphere. Smooth just this old edge. The central sphere then has **eleven** flags, the other nine original ones and $u,v$.

The old bound 25 there persists when that old edge is put back. In an ordered chart each monomial contributing to our coefficient therefore has
$$
 (24-c)+\operatorname{ord}_u+\operatorname{ord}_v\ge25.
$$
Both new nodes are nonseparating. Division by $u^2v^2$ gives
$$
                    \sigma\in (u,v)^{c-3}                         \tag{1}
$$
when $c\ge3$. This is an ideal-power statement on the stable marked stack, also at special curves. In particular, smoothing the edge of weight $c$ to get a bound does not require a global Taylor coefficient of order $c$ on that edge alone.

## 3. The pencil through a varying tenth point

Use the same very general genus-eleven K3 surface $(S,H)$ as in [Middle](Middle.md), with $H^2=20$, $\operatorname{Pic}S=\mathbb ZH$ and $h^0(H)=12$. By genus-eleven dominance and freedom of the marks we can choose it so that the pullback of $\sigma$ is generically nonzero. Choose nine general distinct points $q_1,\ldots,q_9$ on $S$ and let
$$
 W=H^0(S,H\otimes\mathcal I_{\{q_1,\ldots,q_9\}}),\qquad \dim W=3.
$$
They impose independent conditions by successive choice. Consider the incidence $P$ of $p\in D\in\mathbb P(W)$. Away from the finite base locus in $S$ this is a projective line bundle over $S$ via $\pi(p,D)=p$. The base locus is finite since Picard rank one and primitivity imply that every divisor in $|H|$ is integral. Write $\xi$ for the pullback of the hyperplane class from $\mathbb P(W)$.

Here are details on generality and the small exceptional sets. The incidence of $D\in |H|$ with nine ordered points of $D$ is irreducible by flatness with geometrically integral fibers, and adding a tenth point preserves that fact. Projection to the first nine points dominates $S^9$. Hence generically nonzero pullback stays generically nonzero for a general tuple of nine points. Curves worse than smooth or one-nodal have codimension at least two in $|H|$. Their incidence with nine points has dimension at most $9+9=18$, so there are at most finitely many in the general net. The same estimate holds for a one-nodal member with one of the nine marks at the node. Their inverse images in $P$ have dimension at most one. The moving mark at a node also has dimension at most one in $P$, since the general net contains smooth members. All these exceptions have codimension at least two in the threefold over the non-base open.

On the resulting good open the classes are
$$
 \lambda=12\xi,\quad \Delta_{\rm irr}=84\xi,\quad
 \psi_i=\xi\ (i\le9),\quad \psi_{10}=\xi+\pi^*H .
$$
Indeed adjunction gives the relative dualizing line $H+\xi$ and the Hodge bundle is the quotient of $H^0(S,H)\otimes\mathcal O(1)$ by a trivial line. The discriminant of $|H|$ has degree 84 by the genus-eleven Lefschetz pencil, with a simple zero at a general one-nodal member. Its line pulls back here. These are line-bundle identities, ignoring constant one-dimensional factors. Consequently the line of $\sigma$ becomes
$$
 (144-168+24)\xi+c\pi^*H=c\pi^*H.
$$
Normality extends the section over the discarded codimension-two sets. Constancy on projective line fibers and extension over the finite base locus give a **nonzero** $f\in H^0(S,cH)$, with pullback equal to the extended section.

## 4. Ramification forces too many zeros

On $S$ take the determinant of the first-jet map
$$
 W\otimes\mathcal O_S\longrightarrow J^1 H .
$$
Its divisor $B$ has class $3H$ by the jet sequence and $K_S=0$. It is a genuine divisor, generically reduced on each component. To check this, the incidence of singular members with chosen singular point and nine further marks has dimension $2+8+9=19$, so over nine general points the singular incidence has dimension at most one. Thus the determinant is nonzero, and at the general point of each component of its zero locus the kernel is one-dimensional. A larger kernel along a curve would give dimension at least two. The exceptional bad curves just counted can contribute only finitely many singular points, since all curves are integral. Hence a general $p\in B$ is off the base locus, with a unique member $D$ singular there, an ordinary node away from all $q_i$. To differentiate the determinant, apply the derivative of the jet map to its kernel vector $D$ and pair with a nonzero cokernel covector. Its first-derivative part is nonzero since $p$ is not a base point. The Hessian of $D$ at $p$ is nonsingular, so this derivative is nonzero.

Near this $(p,D)$ the incidence carries the stable ten-pointed family, inserting the bubble when the moving point is the node. This is the universal-curve description of adding one marking. Locally for the unpointed node $xy=t$, the moving point has coordinates $x=u$, $y=v$, $t=uv$, and the two new node parameters at the inserted bubble are $u,v$ up to units. Equivalently the stable family is obtained by the usual small modification of $xy=uv$ at the marked node. The line identification above holds there too, since it and its inverse extend across codimension two on the smooth incidence. Thus (1) applies to $\pi^*f$ at this point.

Choose a local section of the projective line bundle through $(p,D)$. Its pullback of $(u,v)$ is contained in the maximal ideal at $p$. It follows that $f$ has multiplicity at least $c-3$ at every general point of each component of $B$. Consequently
$$
 \operatorname{div} f\ge(c-3)B,\qquad c\ge3(c-3).
$$
For $c\ge5$ this is impossible. This last step uses a whole ramification curve of class $3H$. A single nodal member would not suffice.

## 5. Back to eleven and twelve

At eleven flags and weight 25, or twelve flags and weight 26, pair poles are at most simple by the old recursion. A loop of weight $b$ requires ordinary order at least $12-2b$ at its mate by the elliptic bridge. There are at most ten other simple poles, fewer than the twelve needed for degree $-2b$. Thus neither case has a loop.

In a nonzero first monomial fix all outside data generally and vary a heaviest position on the sphere. Its negative degree forces a simple pole at another flag. Bubbling off this pair gives a leading monomial at the remaining sphere, of one less total weight and with a new flag of weight $b_i+b_j-1\ge b_i+1$. It is still loop-free. This use of a residue is valid over the degenerate complement because the lower bound there is exactly the new total weight. If the corresponding monomial vanished on the general complement its first symbol would vanish here too.

A weight at least four at eleven would now give at least five at ten, excluded above. At twelve a weight at least three gives at least four at eleven. Both partitions at twelve have such a flag, so the minimum is at least 27. The pair recursion gives $d+15$ for all $d\ge12$, including loops in the induction.

## Scope and tests for a referee

The points to stress-test are the use of the old eleven-flag estimate on the **other** edge in (1), the extension of the line identification at a marked node, and the reducedness of the ramification divisor for a net constrained by nine points. The dimension and Hessian checks above address the possibility of a special net. I used no general-position assertion about its behavior at the nine base points. The degree-zero cancellation is specific to weight 24. At weight 25 the symbol can vary linearly in the pencil, and vanishing at one member need no longer give vanishing at the underlying point of the surface. The argument does not exclude the eleven-flag pattern $(3^3,2^8)$ or prove equality of genus-twenty partition functions.

# Further gains by differentiating the net

For separate review. I propose the following stronger unmarked orders.
$$
\begin{array}{c|c}
d & \operatorname{ord}_{R,\mathrm{weighted}} F\ \text{at least}\\ \hline
12,13 & d+15\\
14 & d+16\\
15 & d+17\\
d\ge16 & d+18 .
\end{array}
$$
In particular the incident squares vanish through valence seventeen. The extra work addresses the positive pencil degree and monomials above the minimum total order.

## 6. Ten flags with one distinguished weight, including loops

Call a monomial with one distinguished flag of weight $c>2$ and all others of weight two a one-flag monomial. The distinguished edge cannot be a loop. At ten flags consider
$$
 (6+m,2^9),\qquad m=0,1,2,
$$
successively. A hypothetical first survivor defines an intrinsic symbol. Divide out the squares of all incident edges once each, restrict the other edges to zero, and take the first coefficient on the distinguished edge. Lower such coefficients vanish by the initial bound or previous exclusions. Ordered node equations change by units. All monomials strictly below the chosen one in componentwise order vanish, even over a further degeneration. Smaller total orders with another raised exponent do not matter.

With $l$ loops we have $10-2l$ external attachments and $\sum h_i=10+l+k$. The identity
$$
 m_i+2(h_i-11)=10-\sum_{j\ne i}(m_j+2h_j-2)
$$
is unchanged. The first cut on $X_i$ has order at most $2m_i+4+m$. Again there are no bridges. If all genera are at most ten we have some $h_i>m_i$. Through genus nine its cut order is at most 22, impossible. At genus ten, $k\ge2$, $m_i\le8$. If $m_i\le7$ the moving net excludes order at most 20. If $m_i=8$ the only possibility is $l=0,k=2$, with a genus-two component at two marks. Its cut of order at most ten contradicts the quadric pencil.

For $h_i\ge11$ the genus-eleven degree is at most
$$
  m-2\sum_{j\ne i}(m_j+2h_j-2).
$$
Thus $k>1$ is possible only for $m=2$ with one other component, a trivalent sphere. The large weight must be on the high-genus component, since if it were elsewhere the degree bound would drop by six.

## 7. Reduction to the K3 incidence

If $k=1$ then $h=11+l$ and $m_1=10-2l$. In the exceptional $k=2$ situation the large genus is $12+l$ with $7-2l$ attachments. In both cases cut handles on the large component until its genus is eleven. All first powers are two. Indeed for $r=h-11$ the weight sum $s$ on its original marks satisfies $s+4r\le26$. The last cut power $M$ dominates the others, persists on the last nonseparating divisor and gives degree at most
$$
  144+s+2rM-84M\ \le\ 2-(84-2r)(M-2).
$$
Here $r\le5$. A power greater than two is impossible. This uses the same successive first symbols as [FlagRecursion](FlagRecursion.md). The number of marks after cutting is ten in the main case and nine in the exceptional one. The sum of their weights is $24+m$ or 24 respectively. The newly cut nodes are internal to the complement of the central vertex, so their exponents cost nothing in the eleven-flag estimate. Division by the final nonseparating square is legitimate as in §1.

For precision about the marked-node comparison, the eleven-flag vanishing extends across degenerations of the **central** factor $\overline{\mathcal M}_{0,11}$ as well as of the opposite factors, by vanishing of the lower ordered symbols on the whole gluing source. The other nine flags cost 18 including both ends of each loop. Thus the two new orders must sum to at least seven, giving order at least three after division. This holds also after extracting squares on internal handles. At a general marked node on the K3, the net evaluates nontrivially at the point, so the smoothing $xy=t$ is transverse in the linear system.

For the exceptional nine-mark case, take eight general base points. The pencils of §3 are replaced by projective planes. The class cancellation is identical. Bad curves or a fixed mark at a node have incidence dimension at most $9+8=17$ over the space of eight points of dimension 16. They occupy at most curves in the projective three-space through the fixed points. The moving mark at a node still gives codimension at least two in the fourfold incidence. A section descends to $S$ as before. At a general $p$ some member through the eight points is singular at $p$, by the three linear jet conditions in a four-dimensional vector space. The bad members just counted have only finitely many singular points each, and so miss a general $p$ as singular point. Vanishing at a marked node thus holds above general $p$, contradicting nonvanishing on $S$. This excludes the exceptional graph.

In the main case $m=0$ is impossible by the ramification argument of §4 with $c=6$, since $3\cdot3>6$. We have now excluded $(6,2^9)$ with **any** loops.

## 8. A fourth order at the marked node

At eleven flags and weight 25, a loop is impossible by §5. A flag of weight at least four is also impossible there. Thus when the other nine flags have weight two, the two node exponents cannot sum to seven. Some exponent would be at least four. Consequently the section on the genus-eleven factor in §7 has
$$
                   \sigma\in (u,v)^4.                                      \tag{2}
$$
This improvement does not depend on the case $m=1$ or $m=2$ under consideration. It uses only the weight-24 calculation.

## 9. Turning the pencil section into a differential

Work off the finite base locus of the net through nine points. Write $A=\ker(W\otimes\mathcal O_S\to H)$, a rank-two bundle on this open, and use the convention that $\mathbb P(A)$ parametrizes lines. The line calculation of §3 now gives a nonzero section of $\mathcal O_{\mathbb P(A)}(m)\otimes\pi^*H^{6+m}$. Thus we have
$$
  s\in H^0\big(\operatorname{Sym}^m A^*\otimes H^{6+m}\big).
$$
Ignoring constant determinant lines, the rank-two exterior pairing identifies $A^*$ with $A\otimes H$ since $\det A=H^{-1}$. The first derivatives of sections vanishing at the point define a bundle map $D:A\to\Omega_S^1\otimes H$. This is just restriction of the first-jet map to the evaluation kernel. It is invertible off $B$. Applying the symmetric power after the exterior identification gives a nonzero
$$
 T\in H^0\left(S,\operatorname{Sym}^m\Omega_S^1\otimes H^{6+3m}\right),
$$
where extension over finitely many omitted points follows by normality.

At a general point of the reduced ramification divisor $B$ choose frames $a,b$ of $A$ with $a$ spanning $\ker D$ along $B$. Take a local equation $z$ of $B$ and write the fiber point as $[a+w b]$. Along the section $z=w=0$ the member is singular at its mark. The two node parameters there belong to $(z,w)$ since they vanish on this smooth reduced locus. By (2), if the pencil polynomial in this chart is $\sum_{j=0}^m f_j w^j$, then
$$
                    f_j\in (z)^{\max(4-j,0)}.
$$
The monomial $(a^*)^{m-j}(b^*)^j$ maps under exterior pairing, up to a unit and sign, to $b^{m-j}a^j$. Each $Da$ vanishes at least once on $B$. Thus $T$ vanishes at least four times on every component of $B$, including when $m=1,2$. After division by the fourth power of the determinant in §4 this gives a nonzero section of
$$
                 \operatorname{Sym}^m\Omega_S^1\otimes H^{3m-6}.
$$

For $m=1$ this contradicts $H^0(S,\Omega_S^1)=0$ by multiplying by a nonzero section of $3H$. For $m=2$ use the volume form to identify $\operatorname{Sym}^2\Omega_S^1$ with trace-free endomorphisms of $T_S$. A nonzero such endomorphism has constant determinant. With nonzero determinant it splits $T_S$ into two eigenline bundles with opposite first Chern classes, contradicting $c_2(T_S)=24$ since the Picard group is generated by $H$. Otherwise it is nilpotent. The saturated kernel line $L$ contains its image, so $L^{-1}\to L$ is nonzero off finitely many points. Taking reflexive hulls and extending gives a section of $L^2$. Hence $L$ itself has a nonzero section by Picard rank one with generator $H$. This would give a vector field, also impossible by the volume form. This proves the claimed exclusions at ten successively for $m=1,2$.

## 10. The one-flag recursion

At eleven flags consider $(c,2^{10})$ successively for $c=5,6,7,8$. Values below five already vanish by the old total bound. In varying the distinguished position the only possible poles are against ordinary flags. A leading ordinary pole of order $t\ge2$ would give a monomial at ten with new distinguished weight $c+2-t\le c$. The other nine flags are unchanged. All these possibilities vanish by the old total bound or §§6–9. This includes a collision with one end of a loop, whose remaining end still has weight two. Thus poles are simple at worst. At $c=5$ a simple pole would give weight six at ten, also excluded. At $c\ge6$ ten simple poles do not supply degree $-2c$. This proves all four exclusions.

For each $d\ge12$ through sixteen, argue successively on $c$ with
$$
                           3\le c\le19-d .
$$
The same pole test would require a nonzero one-flag monomial at $d-1$ with new weight at most $c+1\le19-(d-1)$, or one already ruled out by the old bound when that weight is small. Here one must also exclude the all-square term before starting at $c=3$. This follows at each stage by applying the ordinary pair recursion to the full lower bound at $d-1$, as detailed below. No previous rule for the largest individual weight of an arbitrary monomial is assumed.

* At twelve and thirteen the lower bound is $d+15$ by §§1–5. This already excludes their squares. Apply the one-flag test through weights seven and six respectively.
* At fourteen the lower bound $d+15$ leaves just $(3,2^{13})$ at equality. Its exclusion raises the bound to $d+16$. Continue the one-flag test through weight five.
* At fifteen the pair recursion now gives $d+16$, again leaving only $(3,2^{14})$ at equality. Its exclusion gives $d+17$. Continue through weight four.
* At sixteen apply the pair recursion and exclude $(3,2^{15})$ to get $d+18$. The ordinary pair recursion propagates this to all higher degrees.

For the pole test, if a putative fused weight were at most two it would be excluded by the nonseparating or bridge bound, or the previously excluded square. Each one-flag term is intrinsic by the componentwise minimality explained in §6. In particular the leading symbols with two or more raised exponents cannot contaminate this argument. In a completed ordered chart the old edge variables remain separately labelled, so the orders tested on the new edge give exactly the stated lower bounds on the original symbol. This also covers a remaining loop or the conversion of a loop to a single attachment.

## 11. Limit of the differential calculation

For $m=3$ the same conversion yields a cubic differential twisted by $3H$. A further order in (2) would remove that twist. At that next test the pair of new node exponents can be $(4,4)$, and its exclusion has not been proved here. The improved bound at the forty-flag bouquet would still only give 58 against the required 81. All assertions here concern unmarked boundary orders, conditional on the stated geometric inputs.

# Two more orders from the two largest marks

This last proposed extension requires a further check. I obtain $d+19$ at seventeen and $d+20$ for $d\ge18$. The crucial small vanishing is forced by the same genus-eleven dominance already used.

## 12. Two differential facts

On a very general polarized genus-eleven K3,
$$
                        H^0(S,\Omega^1_S(H))=0.                            \tag{3}
$$
Indeed the family of pairs $(S,C)$ with $C\in|H|$ smooth has dimension $19+11=30$, equal to that of $\mathcal M_{11}$. Its dominant map to $\mathcal M_{11}$ is generically étale in characteristic zero. The kernel of its differential is $H^1(T_S(-C))$. To see this, the tangent space to pairs is the first cohomology of the sheaf of vector fields tangent to $C$, by the local gluing description of first-order deformations of a smooth divisor in a smooth surface. Such pairs carry their polarization $\mathcal O(C)$ automatically. Restricting these vector fields to $T_C$ is surjective with kernel $T_S(-C)$, and $H^0(T_C)=0$. Hence $H^1(T_S(-C))=0$, and so $H^1(\Omega^1_S(H))=0$ by duality. Riemann–Roch gives $\chi(\Omega^1_S(H))=H^2-20=0$, proving (3).

I also use $H^0(S,\operatorname{Sym}^j\Omega^1_S)=0$ for $j=3,4$. One standard proof takes a Ricci-flat Kähler metric on the K3 by the Calabi–Yau theorem. The Bochner identity for holomorphic covariant tensors gives parallelism, since the mean curvature on each index is the Ricci endomorphism. The holonomy is $\mathrm{SU}(2)$, with no invariants in these symmetric powers. Indeed it is connected by simple connectivity, lies in $\mathrm{SU}(2)$ by the parallel volume form, and a proper connected closed subgroup would split the complex tangent bundle into lines, impossible by the second Chern class as in §9. One can take the closure of the holonomy group here. This step explicitly uses the Ricci-flat metric theorem.

## 13. Excluding two raised exponents at eleven

First the ten-flag weight-24 monomial $(4,4,2^8)$ vanishes. If the two fours are a loop, the high-genus cut loses four units and has negative degree. In the low-genus cases the exclusions of §6 still apply. If the fours are separate, §7 gives a genus-eleven pencil of degree zero, now with two actual marks of weight four. At the node of one, the other weight four prevents equality 25 at eleven by §5. The two new powers sum to at least $26-20=6$, giving order at least two after division. But $4<2\cdot3$ in §4. The same degree-zero argument at a single weight at least five holds with loops too, since any raised loop lowers the high-genus degree and all the remaining marks of large weight are actual attachments.

Next at ten, $(5,4,2^8)$ and $(6,3,2^8)$ are intrinsic by the preceding weight-24 exclusions. Neither pair of unequal weights can be a loop. At total 25, §6 excludes all but one high-genus component as before. Cut to eleven, fixing all marks except the heavier $c$. Retaining the other raised mark gives the following bounds.
* At $c=5$ the other four prevents equality 25, giving node sum at least $26-(25-5)=6$ and divided order two.
* At $c=6$ the node sum is at least $25-(25-6)=6$. Equality would give weight 25 with all three raised flags of weight three, and so **is not excluded** by the argument so far.

In the first case the pencil degree is one. The differential transfer of §9 gives $\Omega_S^1((5+2-6)H)$, excluded by (3). We will not need to assert vanishing in the second case without an additional input.

Here is the additional input, due to the independent reviewer of this note. At ten with $(4,3,3,2^7)$, the fours and threes must all be actual attachments, as any raised loop loses degree. In the degree-zero genus-eleven problem fix eight points, leaving $p$ of weight four and $q$ of weight three. For general $p$ there is a unique member $D_p$ through the eight and singular at $p$. Indeed after prescribing the first jet, the eight general points impose independent conditions successively. The member is integral and generally one-nodal by the same dimension estimates as §7. For general $q$ on $D_p$, the degree-zero pencil section vanishes by (1) at the mark $p$. The pair is general in the incidence of such $(p,q)$, which dominates the $q$ surface since the integral curves $D_p$ vary. In particular the ten points give the ordinary pencil generically there. To check this last detail, a general $q$ on $D_p$ does not lie in the finite base of the system through the eight and $p$. Also a general $p$ here is off the finite base of the net through the eight and $q$. Indeed for fixed general $q$ the fiber of this incidence is one-dimensional and the base is finite.

With $p$ fixed, the degree-zero section now read as a function of $q$ in $3H$ vanishes along $D_p$, by constancy on the same pencil. At the node of $q$ it also vanishes on the ramification divisor of this net through the eight and $p$, because the retained four forbids equality 25. This reduced divisor already has class $3H$. It does not contain $D_p$. Along $D_p$ the ratio of the two other net members is nonconstant, since a constant ratio would give another section vanishing on $D_p$. Its derivative tangentially is nonzero at a general point in characteristic zero, while the defining section of $D_p$ has nonzero normal derivative. This gives full jet rank. The two forced divisors contradict the class $3H$.

Thus every weight four or more is excluded at ten and total 24. A pole of any weight three at eleven and total 25 would give such a weight, so the bound at eleven is 26. Returning to $(6,3,2^8)$ at ten and total 25, the node sum is now at least seven. The transferred differential is twisted by $(6+2-9)H=-H$, impossible. The same two-mark comparison for $(3^4,2^6)$ at ten and total 24 works once the bound 26 holds at eleven. Both threes force vanishing at their respective marked nodes. Thus the bound at ten also rises to 25 if desired.

At eleven with all but two flags ordinary, consider the following possibilities, by increasing total order and including arbitrary loops.
* For $(5,3,2^9)$ a double pole at the five would leave at ten a weight at least five at total 24, impossible. A simple pole against the three gives $(7,2^9)$, already excluded. The nine other simple poles cannot supply degree $-10$.
* For $(4,4,2^9)$ a double pole at a four gives a forbidden pair of fours or a single six. A simple pole gives $(5,4,2^8)$ or a single seven. A loop of weight four, if present, needs separate treatment below.
* For $(6,3,2^9)$ a double pole at the six gives $(6,3,2^8)$ or a single seven at ten, and a triple would give weight at least five at total 24. Hence the degree $-12$ is impossible.
* For $(5,4,2^9)$ a double pole at the five gives $(5,4,2^8)$ or a single seven. A triple is excluded at total 24. A simple pole against the four gives a single eight. Nine simple poles are insufficient.

Only the pair of fours could be ends of the same loop. In that case their collision requires ordinary order at least four by the elliptic bridge. Each of the nine other possible poles is simple by the weight-24 exclusions at ten, insufficient for degree $-8$. In fact only the case of two separate attachments is needed for the marked-node application. Componentwise lower terms in these tests vanish by the preceding cases or §10, so the symbols used are intrinsic.

## 14. Closing through eighteen

For $(6+m,2^9)$ at ten, now take $m=3,4$ in order. If all genera are at most ten choose $h_i>m_i$. For $h_i\le9$ a cut of at least 24 requires $m_i\ge8$. At eight marks the opposite component must have two attachments and genus three, whose cut is at most twelve, impossible. For $h_i=10$ the moving net forces $m_i\ge7$. At eight marks the two-attachment genus-two side has order at most twelve, impossible. At seven marks we must have no loops and one remaining component of genus two with three attachments. Indeed a loop would leave only one spare attachment. Its cut order is at most fourteen, below sixteen by the three-mark quadric pencil.

For $h_i\ge11$ set $e=\sum_{j\ne i}(m_j+2h_j-2)$. Now $e\le2$ and the distinguished weight must be on $X_i$. Cut to genus eleven at powers two exactly as in §7, with degree bound $4-(84-2r)(M-2)$ and $r\le5$ since $m_i+2r=10-e$. There are $10-e$ marks, and the degree on the linear system through them is $m-2e$. At a marked node of the large weight, the other nine flags are still ordinary. By §§10 and 13 the two new powers sum to at least ten. Indeed both are at least two and all pairs with sum at most nine have been excluded. Thus the divided section vanishes to order at least six.

If $e\ge1$, the linear system through the marks has dimension $1+e$. For a general moving point some member is singular there and ordinary nodal with the other marks smooth. For clarity, through $9-e$ general fixed points the bad members have dimension at most $e$ by the incidence count of §7. Their chosen singular points are finite on each member. Over a general moving point the bad choices thus have dimension at most $e-2$, whereas the linear jet conditions leave a projective space of dimension at least $e-1$. The incidence line of §3 extends just as before. Restrict to the fiber through this moving mark. A polynomial of degree $m-2e\le2$ vanishing to order at least six at the singular member vanishes on the entire fiber. This is impossible.

When $e=0$ the transfer of §9 gives a nonzero section of
$$
                  \operatorname{Sym}^m\Omega^1_S\otimes H^{3m-12}.
$$
For $m=3,4$ this is impossible by §12. Hence the one-flag exclusion at ten now goes through weight ten. At eleven it goes through the same weight by the simple-pole degree test. In §10 replace $19-d$ by $21-d$, propagating through weight three at eighteen. At seventeen and eighteen each newly reached total bound leaves only a single three above the squares, which has just been excluded. Thus
$$
\boxed{\operatorname{ord}_{R,\mathrm{weighted}}F\ge d+20\quad(d\ge18).}
$$
Under the stated geometric inputs this excludes the simultaneous incident squares through nineteen flags. It gives 60 at the bouquet, still short of 81. In particular the argument controls only some boundary symbols. It does not establish the global genus-twenty equality.

## 15. Reduction of the next order to one pair

At $m=5$ we would like divided order seven, so we must also exclude pairs adding to ten at eleven. Here is a partial reduction using [TwelveAudit §4](TwelveAudit.md), which independently gives $d+16$ already for $d\ge12$ and excludes every weight at least four at eleven and total 26. In brief at ten, total 25, $L=26$ gives $a=c-3$ in the test of §9, hence a differential in $\Omega^1_S((11-2c)H)$, impossible for $c\ge5$ by (3). A simple pole at a four or higher then cannot occur at eleven and total 26.

The remaining tests at ten, total 26, use §6 for the small genera. With more than one component, the exceptional trivalent sphere must carry only twos by equality on the high cut. The large component reduces to a plane of degree zero with nine marks, forcing vanishing as soon as the marked-node order is positive. With one component no raised loop occurs in the pairs below. Thus it suffices to consider the genus-eleven net with ten marks.

* At ten with $(7,3,2^8)$, replacing the seven gives new powers adding to at least eight. Equality seven would require a four at eleven and total 26. The divided order four gives a symmetric square twisted by $(7+4-12)H=-H$, impossible.
* At eleven, total 27, $(5,3,3,2^8)$ requires ten simple poles at the five. Any higher pole would leave a weight of at least five at ten, total 25, or at least four at total 24. A simple pole against a three gives the preceding forbidden seven-three pair. Together with §§10 and 13 this excludes every weight at least five at eleven, total 27.
* At ten with $(5,5,2^8)$ the retained five now forces the new powers to sum to at least seven. The divided order three gives an untwisted symmetric square, impossible. At eleven, total 28, the pairs $(7,3)$ and $(5,5)$ cannot have double poles at their largest mark because of the two ten-flag exclusions just obtained. Higher poles are excluded at lower totals. A seven needs more than ten simple poles. A five needs all ten, including against the other five, which would give a single nine at ten. The pair $(8,2)$ was already excluded by §10.

The remaining pair is **$(6,4)$**. At eleven and total 28, a six needs a double pole with an ordinary flag, giving $(6,4,2^8)$ at ten and total 26. Replacing the six here forces node sum at least seven, but the pair $(4,3)$ at equality leaves the unexcluded eleven-flag symbol $(4,4,3,2^8)$ at total 27. The transferred tensor at ten is then in $H^0(S,\operatorname{Sym}^2\Omega_S^1(H))$. This space is the remaining issue in this reduction. The $d+20$ argument does not use it.

## 16. A specialization resolves the remaining pair

The differential space left in §15 **does vanish**. More generally for a very general primitively polarized genus-eleven K3,
$$
 H^0(S,\operatorname{Sym}^j\Omega^1_S(H))=0\qquad(j\ge2).
$$
This step uses the standard irreducibility of the complex moduli of primitively polarized K3 surfaces of fixed degree. By upper semicontinuity for each fixed $j$ it suffices to test one surface. Take a smooth divisor $S$ of class $D=(2,2,2)$ on $Y=(\mathbb P^1)^3$ and $H=(1,1,2)|_S$. This is a K3 by adjunction and the usual restriction sequence. Its ample $H$ has square $4(1+2+2)=20$ and is primitive, since divisibility by two would give a class of odd square five on a K3 and no other divisibility is numerically possible.

Write $H$ also for the ambient line. Taking symmetric powers of the conormal sequence gives
$$
 0\to (\operatorname{Sym}^{j-1}\Omega_Y^1(H-D))|_S
 \to (\operatorname{Sym}^j\Omega_Y^1(H))|_S
 \to \operatorname{Sym}^j\Omega^1_S(H)\to0 .
$$
Here the twists are taken **after** the symmetric power. Ambient summands with twist $H$ have degrees $(1-2a,1-2b,2-2c)$ with $a+b+c=j$. For $j\ge2$ at least one entry is negative, killing degree-zero cohomology. With twist $H-D$ both first entries are negative for every symmetric power, killing degree-one cohomology by Künneth. With twist $H-2D$ all three entries are negative, killing degree-two cohomology. Thus the middle restricted term has no sections and the left restricted term has zero first cohomology, proving the assertion.

This also gives the untwisted vanishings used above by multiplication by a nonzero section of $H$, avoiding the Ricci-flat input. In particular it excludes $(6,4)$ at ten in §15. At eleven the six therefore has at most simple poles against ordinary flags. A double against the four would yield the single eight at ten. Higher poles at any flag are excluded by lower total orders. This disposes of the last pair.

For $(11,2^9)$ at ten, take $m=5$ in §14. The numerical low-genus checks still apply since the cut cost is at most $2m_i+9$. Through genus nine one still needs at least eight marks, and at genus ten at least seven. With eight marks the other two-attachment cut costs at most thirteen, too small in genus two or three. With seven in genus ten the remaining genus-two three-attachment cut costs at most fifteen. For the high component $e\le2$ as before. The node exponents now sum to at least eleven by §§15–16, so the divided order is seven. When $e\ge1$ the fiber degree is at most three, impossible. When $e=0$ the twist of the fifth symmetric differential is $11+10-3\cdot7=0$, also impossible. This gives the one-flag exclusion up to eleven at ten, and then at eleven by degree. Section 10 propagates it through $c=22-d$ to nineteen. The resulting bound is
$$
 \boxed{\operatorname{ord}_{R,\mathrm{weighted}}F\ge d+21\qquad(d\ge19).}
$$
This excludes the incident squares through degree twenty, subject to the stated inputs. At the bouquet it gives 61, effectively 62 by parity. The full genus-twenty statement remains open. For another gain the comparison at eleven now needs the pairs $(8,3),(7,4),(6,5)$ of sum eleven. In addition the low-genus counts at ten must be revisited because a seven-mark genus-nine cut could reach 24. These are open in this note.
