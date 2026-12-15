# A four-pair test at fourteen flags

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, December 15. **Conditional pass** for [FlagRecursion](FlagRecursion.md) and the final section of [GraphCutReview](GraphCutReview.md), with their stated geometry and sewing inputs. I propose one further unit, for independent checking. For the **unmarked** genus-twenty section,
$$
\operatorname{ord}_{R,\mathrm{weighted}} F\ge d+15\qquad(d\ge14).
$$
In particular the simultaneous incident squares vanish also at fourteen flags, including over every further degeneration of the complement.

## Checks on the two arguments

On an ordered chart each smoothing parameter changes by a unit. The positive-weight parameters at the central vertex therefore give intrinsic monomial summands at the minimum. Other parameters can vary freely on the gluing source. Vanishing of each lower symbol there extends by density. When a cluster moves off, an original loop with one end in the cluster now contributes once and with two ends contributes zero. Thus subtracting precisely the flag weights in the cluster is correct. At ten flags the genus identities give $m_i+2(h_i-11)\le10$ for $h_i\ge11$ and the last genus-eleven degree is at most $-1$. In the other case the genus-ten test uses at most eight marks. I find no persistence problem.

For the higher-valent sphere, in the bridgeless case the subgraph through a single component and the exceptional vertex, omitting loops at that vertex, is bridgeless since a simple cycle cannot visit that vertex twice. Deleting it leaves the component connected, and trivalent vertices cannot separate a bridgeless graph. The ordering can indeed end at the exceptional vertex. In the alternative case the displayed numerical margin is nonnegative. For the exceptional genus-ten side with at least seven marks, the other side has genus $g-d-8$, at least two. Three marks on the genus-two quadric pencil work by the stated independent-evaluation argument. One may also use [NodalNet](NodalNet.md) directly on the genus-ten side since at most eight marks occur there. The inward sphere extraction uses only the common rational sewing normalization and actual double-pole coefficients. It retains the higher correlator with the full metric. I have not reverified the underlying sewing or covering theorems.

## Clusters at fourteen

Assume a nonzero incident-square coefficient. Each flag costs at least two. Its rational tensor $A$ in ordinary differential frames has weight two at every position. In a simultaneous collision of any $r$ positions, $2\le r\le5$, the remaining central component has $15-r$ flags. Its bound gives stable order at least
$$
 (15-r)+14-2(14-r)=r+1.
$$
The ordinary pole order is therefore at most $r-1$. This bound applies also to nested Laurent extractions. In the cluster write $z_i=z+t\xi_i$. Clear the within-cluster diagonal denominators before taking coefficients in the $\xi$ differences. Cross denominators are units near the general collision. Each prior simple-pole extraction inside the cluster spends one of the $r-1$ possible pole powers. A fused position has weight the sum of the old weights minus one.

A loop with ends $x,y$ would give ordinary order at least eight at $x=y$ by the elliptic bridge test. The remaining twelve simple poles barely give degree $-4$ in each variable. Thus
$$
 A=C(z)\frac{(x-y)^8}{\prod_{i=1}^{12}(x-z_i)(y-z_i)}.
$$
The three-point cluster $x,z_i,z_j$ precludes a pole of $C$ at $z_i=z_j$. But $C$ has weight one in each $z_i$ and no other possible poles. This is impossible.

With no loops, take simple-pole coefficients on disjoint pairs. After $p$ such extractions there are $p$ fused positions of weight three and $14-2p$ singles of weight two. Poles between any two positions are at most simple, by the cluster bounds up to size four.

* For $p\le3$ a single needs at least four poles, so some two singles have a nonzero residue. We can reach four disjoint pairs.
* Five disjoint pairs are impossible. If a fused position and a single then had a simple pole, their residue would have weight four in the new position. Its poles against each of the seven remaining positions would be at most simple, by the bounds through size five. Degree $-8$ forbids this. Each single would therefore have only the other three singles as possible poles, again impossible.
* After four disjoint pairs, write $x_1,\ldots,x_4$ for the fused positions and $y_1,\ldots,y_6$ for the singles. The singles have no mutual poles and need all four fused poles. The nonzero residue has the precise form
$$
 \frac{C(x;\text{outside data})}{\prod_{a=1}^4\prod_{i=1}^6(x_a-y_i)} .
$$
No constancy of $C$ in the $x_a$ is required. A further bubble joining two singles has stable order exactly four. So does one joining a fused position and a single, since $3+2-1=4$.

## Looking on the other side

Smooth the complement internally to components $X_i$ of genera $h_i$ and attachment counts $m_i$. Let $n_i$ count the singles among these attachments. Fix a single on $X_i$ and vary its **outside** mark on the smooth curve. Use the sphere residue above at general fused positions. Its coefficient is a nonzero quadratic differential there. Here are its ordinary orders at the other marks of $X_i$.

* At another single the order is at least **four**. Bubble the same two singles on the central sphere and on $X_i$. The two bubbles joined by their two original edges give a genus-one piece with two exits. The exits have total order at least twelve. The central exit spends four, leaving eight at the outside exit, or four after passing to ordinary frames.
* At a member $a$ of an extracted pair $(a,b)$ the order is at least **two**. On the central sphere bubble the fused position together with the chosen single. On $X_i$ bubble $a$ and this single. The old pair bubble and the two new bubbles form a triangle of genus one. Its three exits are the new central edge, the original $b$ edge and the new outside edge. The first two spend four and two respectively, leaving six outside, or two in ordinary frames.

For both statements the elliptic total-order test follows from a cubic pencil through two or three prescribed base marks, of degrees $(1,12,1)$ for Hodge, discriminant and each cotangent. The complement of the elliptic piece may be disconnected. Fix its factors generally in the first nonzero ordered symbol. The lower symbols vanish over all further degenerations. The two or three exit parameters are independent, so extracting the stated powers leaves the required outside factor. More explicitly, start with the original fourteen squares, then the four pair exponents three, then the central exponent four. Each is a leading coefficient in succession. The last coefficient is $C$ times a nonzero rational function of central positions alone, so the outside order applies to $C$ itself. No higher Taylor coefficient is promoted to a global section.

For $n_i>0$ the quadratic differential has no poles and has at least
$$
 4(n_i-1)+2(m_i-n_i)=2m_i+2n_i-4
$$
prescribed zeros at general points. Genus zero or one is impossible since $m_i\ge 3$ as checked below. In genus at least two general points impose the stated jet conditions successively up to exhaustion by the Wronskian in characteristic zero. Since $h^0(2K)=3h_i-3$, this forces
$$
 3h_i\ge 2m_i+2n_i.
$$

Finally $\sum h_i=6+k$ and $\sum m_i=14$. Bridges cannot occur. A two-attachment component has positive genus by stability. Genera one through nine are excluded by the usual pencils, ten by one handle reduction to nine, and higher by the genus-eleven reduction since $m_i+2(h_i-11)\le6$. Thus every $m_i\ge3$, $k\le4$, and $h_i\le10$. In fact $h_i\le m_i$. Otherwise in genera up to nine the K3 pencil through at most $h_i-1$ marks excludes total order $2m_i$. Genus ten requires $k=4$, hence $m_i\le5$, so the genus-nine reduction again works.

It follows that $m_i\ge2n_i$ wherever $n_i>0$. These components already use at least twelve of the fourteen attachments, leaving no room for any other component. Summing the jet inequalities gives $3(6+k)\ge 2(14+6)=40$, impossible for $k\le4$. This rules out the fourteen-flag squares. Integrality and the original pair recursion give the displayed bound for every higher degree.

**The same gain at thirteen.** At total 27 there is one weight-three flag and twelve singles. A loop is impossible since the mate requires an ordinary zero of order eight against only eleven possible simple poles. The cluster bound $r-1$ holds through size four. Three disjoint single-pair residues are forced, with the original weight-three position counting as one available pole. A fourth would leave that original position with four fused and four single neighbors. It cannot have a pole with any single, since the resulting weight-four position would have at most seven simple poles by the four-point cluster test. The four fused neighbors alone cannot supply six poles. Thus exactly three pairs give the same four-by-six formula. At collision with the original weight-three outside mark the ordinary order is at least $12-4-5=3$ by the two-exit test. The previous jet inequality therefore still holds. Here $\sum h_i=7+k$, and $m_i+2(h_i-11)\le7$ for high genera. Allow one extra unit on the cut. The same exclusions give $m_i\ge3$, $h_i\le m_i$, using the moving net for genus ten where $k\ge3$ gives $m_i\le7$. Again all components must carry singles, but $3(7+k)<2(13+6)$. This gives $d+15$ already for $d=13$.

**Limit and next test.** This gives 55 at the twenty-loop bouquet, still far below 81. At fifteen flags the fourteen and thirteen bounds give simple pair poles and at most double triple poles. The four-point test falls one short. Try improving the twelve-flag bound at weight patterns $(4,2^{11})$ and $(3,3,2^{10})$ before extending the cluster argument.
