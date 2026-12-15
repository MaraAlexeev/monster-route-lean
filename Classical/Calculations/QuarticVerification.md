# A check of the last genus-three step

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. I checked [QuarticClosure](QuarticClosure.md) following the restriction in [FourRaised §7](FourRaised.md#7-a-restriction-before-the-eighteenth-cut). I also tested the alternative shorter replacement for the flag estimates in that restriction. **Both pass under the stated inputs.** The argument requires general marked quartic and cubic pencils and the ten-mark genus-eleven K3 pencil of [Genus18 §3](../Notes/Genus18.md). It uses the ordered-node and boundary assumptions of [HandleAudit](HandleAudit.md). I have not independently established the underlying K3 dominance theorem.

## 1. Why eight trivalent vertices suffice

Start with a tree component of the auxiliary graph after removing the genus-three vertex. A loop based at that vertex alone is counted as a segment with two external ends. A merger between different pieces joins them by one trivalent vertex and produces a new external edge. Each extra vertex raises the number of ends by one over the initial two for a tree. All cuts kept in the forest have order two. The total first Betti number stays seventeen. It would be incorrect to declare that any merger between ends of the same tree would create an eighteenth independent handle. The proof instead stops when there is no possible order-two merger **between distinct pieces**.

Choose eight connected trivalent vertices. They have $3\cdot8-2\cdot7=10$ external edges. They are distinct, since the subgraph lies in a tree. Every connected unchosen branch of that tree on $r$ vertices meets the chosen part by just one edge. It must have $3r-2(r-1)-1=r+1$ edges to the main component, so the complement is connected. This also works for the tree newly formed at a cross collision of any order $x$. If it has at least eight vertices, start the connected subset at the new vertex. Its outgoing edge of order $x$ is necessarily external to the subset.

At the generic ten-exit cut the complement is now a genus-eleven curve with ten marks. For a first nonzero normal term of total order $b$, fix the rational factor generally and take a nonzero monomial component on that genus-eleven factor. The extra irreducible divisor there still costs two. At a generic point of that divisor one has an independent node parameter and a nonseparating node of the original curve. The coefficient retains its square. Consequently the degree inequality on the K3 pencil is $0\le144+b-168$, or $b\ge24$. This applies to the first nonzero *total* term, giving the ideal of the ten parameters to power 24 throughout the gluing source. In an ordered chart the extra parameters of the two internally degenerated sides are nonzerodivisors modulo that ideal. Dividing by their chosen powers and restricting does not affect the bound. Extracting nine of the exit squares then forces order six at the remaining one. No global choice of higher Taylor coordinates is required.

Thus a forest with a piece of size at least ten is impossible. Any cross between two pieces whose sizes sum to at least eleven has stable order at least six. This proves both needed facts using only the ten-mark pencil. The longer propagation through larger valences is unnecessary for this step.

## 2. The moving-pair checks

In the quartic pencil each moving section contributes $2\cdot5/4$ before collisions because every mark actually moved has weight two. The collision within a pair has degree $1/2$ and the cross between two moving pairs has four contributions of $1/16$. These degrees refer to the normalized ordered cover. Distinct general lines give the required moving positions, and there are at most thirteen fixed marks, within the projective dimension of the complete restriction $|4K|$. At a branch or cross collision the weighted cotangent increment is four. Subtract the corresponding stable order independently. The irreducible term is $27\cdot3=81$ since the genus-three slope test is made before the eighteenth cut.

For the forest one gets the following changes to four times the degree from replacing two fixed marks by one moving pair in a piece of size $d$. The second row of costs applies for every two such moving pairs in that same piece.
$$
\begin{array}{c|rrrrrr}
d&2&3&4&5&6&7,8,9\\ \hline
s_d&12&10&8&6&4&2\\
12-2s_d&-12&-8&-4&0&4&8\\
4-s_d&-8&-6&-4&-2&0&2
\end{array}
$$
The floor $s_d$ for $d=3,\dots,6$ follows from the elliptic cut with $d-1$ exits, of which $d-2$ already have order two. For $d\ge7$ the new attaching edge is nonseparating after gluing, since other ends of the same piece still meet the main component. The higher-genus side cannot interfere with the genus-one test because it enters only via the independent exits. The floor for a cross between different pieces is three by maximality, giving an additional one in this scale. At fourteen mergers the three sizes sum to twenty, so every two sum to at least eleven. This improves the additional one to minus two. For the [specified four moving pairs](forest_lines.py) the scaled degrees in increasing lexicographic order of piece sizes are $308,312,298,298,304,308,314,318$, each below $324$. The recurrences for the earlier values minimize over every allowed allocation by piece, keeping the total number of previously used lines as the state. All future inter-piece costs depend only on that number.

## 3. Interchanging the order-three terms

Let $S$ be the seventeen-square symbol, or the first coefficient after one more cross at order two if such a cross exists. In the second case ignore all marks of its resulting triangle. Every cross between different available original pairs has stable floor at least three on $S$. Consider any family of disjoint pairs of **labelled marks** drawn from these crosses. The family can use both branches of one handle for two different crosses. This distinction is necessary in the final step.

On this ordered pointed gluing source the disjoint crosses are compatible two-mark tail divisors. In local equations $v_1,\ldots,v_k$ they are independent. The quotient
$$
                    S/(v_1^3\cdots v_k^3)
$$
is regular there, and its restriction to the common stratum is intrinsic in the normal line factors. Restriction and division in a subset of these variables leaves the other factors intact. Thus a nonzero simultaneous coefficient implies the same for every subfamily. Conversely a forbidden larger family raises the remaining floor by one after extracting an allowed subfamily. This does not require that an arbitrary nonleading Taylor coefficient be regular. Only the new weight-three marks are produced in this operation. They stay fixed.

A surviving pair used below is formed from the unused mates of exactly one selected cross, with neither original handle used in any other selected cross. If these mates collide there are two rational components linked by both handle edges. Their two further exits have total order at least twelve by the elliptic two-exit argument. These exits are precisely the selected cross and the collision now being tested. Taking the first at order three forces at least nine for the other, independent of any further disjoint coefficient, including the initial square. An intact pair still has floor twelve. Those are the only two types of moved pairs needed.

## 4. Recomputing the last contradictions

Let $s=0,1$ indicate the optional initial order-two cross. Let $k$ count order-three crosses, $p$ the intact pairs moved, $q$ the surviving pairs moved and $h$ the number of interactions charged at floor three. The other interactions used here have floor at least four. The upper degree times four is
$$
               416-8s-4k-12p-6q+h .
$$
This expression must reach 324. There are $34-s-k-2p-2q$ fixed marks. I obtain the following maximal values at the required stages.

| Case | $(s,k,p,q,h)$ | Fixed | Scaled degree |
|---|---|---:|---:|
| Square then two disjoint crosses | $(1,2,11,0,55)$ | 9 | 323 |
| Square then maximal fresh collection | $(1,0,11,0,0)$ | 11 | 276 |
| No square, four crosses on at most six pairs | $(0,4,11,0,55)$ | 8 | 323 |
| Two crosses on three pairs, no fresh extension | $(0,2,11,0,0)$ | 10 | 276 |
| Same, with fresh extension | $(0,3,12,1,66)$ | 5 | 320 |
| Two crosses on four pairs | $(0,2,12,2,67)$ | 4 | 319 |
| No square, maximal fresh collection | $(0,0,11,0,0)$ | 12 | 284 |

In either maximal fresh collection, one cross instead of none reduces the fixed count by one and the scaled degree by four. In the two cases where the contradiction has only a one-unit scaled margin, all interactions have been charged at the weaker floor three.

The floor-four interactions in the last two nontrivial rows have distinct reasons. With two crosses on three pairs and one fresh cross, joining a fresh survivor to any intact mark would give four crosses on at most six pairs. With two crosses on four pairs, joining a survivor to an intact mark would contain the prohibited subfamily of two crosses on three pairs. The first reason uses the bound 323 and the second uses the restriction argument in §3. It is safe to charge the one survivor-to-survivor interaction in the second situation at three, although the same subfamily argument would improve it too.

Finally a nonempty family using each original pair at most once is already forbidden at size two in either branch, so a maximal one has size at most one. In that maximal family all remaining intact crosses have floor four. This proves the claimed contradiction even when the hypothetical eighteenth order is larger than three. It does not itself address a first rise at the nineteenth or twentieth cut.

## 5. Shorter forest proof without a K3 pencil or an enumeration

With the single-mark line test of [QuarticClosure §6](QuarticClosure.md), neither the ten-exit K3 test nor either forest script is necessary. I obtain the following direct replacement for §§1–2. This simplification concerns the genus-three step only.

Take a maximal sequence of order-two mergers between distinct pieces. Let $t$ count these mergers and $r=17-t$ be the number of remaining pieces. There are $17+r$ marks, divided into pieces of sizes $d_i\ge2$ with $\sum d_i=17+r$. The baseline degree before moving any mark is $36+2(17+r)=70+2r$. Each mark is of weight two. All crosses between different pieces have stable floor three by maximality. The same-piece floor is $s_d=\max(2,16-2d)$ by the elliptic argument of §2, using at most five exits. Work throughout with **no upper restriction** on a piece's size. Suppose $t\ge2$.

**Four through thirteen pieces.** Move one pair in every piece, each on its own general line. This fixes $17-r\le13$ marks. The change from fixed cost for the moving pair of a size-$d$ piece is
$$
                   5+\frac{4-s_d}{2}-4
                     =3-\frac{s_d}{2}\le d-5 .
$$
The sum of these changes is at most $17-4r$. Between any two lines the four crosses contribute at most $1/4$. Thus the degree is at most
$$
             87-2r+\frac{r(r-1)}8\le 80\tfrac12 .
$$
The quadratic is convex and both endpoints $r=4,13$ give $80\tfrac12$.

**Fourteen or fifteen pieces.** At most two previously intact pairs have been used up per merger. At $t=2$ at least thirteen are intact. Move twelve of them, fixing eight marks. At $t=3$ at least eleven are intact. Move eleven, fixing nine marks. The respective degrees are bounded by
$$
              100-36+66/4=80\tfrac12,\qquad
              98-33+55/4=78\tfrac34 .
$$

**Three or fewer pieces.** Move $4+r$ marks on separate general lines and fix the other thirteen. A moving mark contributes $2\cdot5/4$ before collisions, changing its fixed cost by $1/2$. Each pair of these marks has normalized collision degree $1/16$. To see that these tests cover, choose a quartic pencil with the specified fixed marks as in §2. A general line through each independently prescribed moving point retains one free parameter. Equivalently, on the chosen smooth quartic, tuples in any proper closed exceptional locus of dimension at most $k-1$ among $k$ positions give dimension at most $2k-1$ after including their line choices. Thus general choices of $k$ lines avoid all exceptional tuples. The full product of degree-four covers can be normalized as for paired lines. A branch of a line with only one mark on it causes no collision correction. At an intersection of two general lines each mark is unramified, and the two independent sheets meet once. This gives the asserted degree. The same fixed-mark pencil, Hodge and discriminant counts still apply.

For $r\le2$ use the universal floor two on all these collisions. The upper degree is at most
$$
                 74+3+2\binom62/16=78\tfrac78 .
$$
For $r=3$, the sizes sum to twenty. Place the seven moving marks in counts $3,2,2$. If the smallest piece has size at least three, put three there. It has size at most six, hence floor at least four. If the smallest has size two, put two there and three on a largest piece. This includes the shape $(2,2,16)$, using two marks on each small piece. In either arrangement sixteen of the twenty-one pairs run between pieces, costing at most $1/16$ each. The five same-piece pairs cost at most $2/16$ each before using the stronger floor in the smallest piece. If it has size at least three, its three moving pairs save at least $6/16$ altogether. If it has size two, its unique moving pair has floor twelve and saves $10/16$. Consequently the upper degree is at most
$$
                  76+\frac72+\frac{16+10-6}{16}
                    =80\tfrac34 .
$$
Here the three marks on one piece are on **three separate lines**, as required for their mutual collision degrees.

Every upper bound is strictly below $27\cdot3=81$. This excludes $t\ge2$ directly. In particular two successive order-two mergers between different pieces cannot occur, because they could always be extended to a maximal sequence of length at most sixteen. The order-three argument in §§3–4 then applies unchanged.
