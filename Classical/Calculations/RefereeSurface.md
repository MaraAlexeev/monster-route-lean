# Review of the genus-ten test and a stronger bound

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical draft for review, 14 December 2026. Work over $\mathbb C$ on the stable-curve stacks. All boundary orders use smoothing parameters.

## Referee verdict on [Middle.md](Middle.md)

I find the proposed bound **28** sound. I found no counterexample. The separate proof below gives **42** without syzygies or a moving-node calculation. Iterating the argument and testing three marked points gives **61**.

* [Flamini–Knutsen–Pacienza–Sernesi, Theorem 5.1 and Remark 5.2](https://arxiv.org/pdf/0707.0157#page=9) supply the required dominance for $(11,1)$ with the surface varying. A free smooth marking preserves dominance. A fixed surface alone could not dominate. One may fix a very general surface after pulling back the proposed nonzero section, then take a general node and mark.
* [Knutsen, Theorem 1.1](https://arxiv.org/pdf/math/0008169#page=2) applies at $H^2=20=4\cdot5$ since every positive $H$-degree exceeds 12. The blowup length-two test is valid, including distinct exceptional points. The discarded unpointed sets stay of codimension at least two after adding a free mark by the fiber dimension bound.
* The relative adjunction, jet determinant and blowup pushforwards have the stated signs. I obtain $\lambda=11\xi-H_p$, $\kappa=55\xi-5H_p$ before marking, and $\psi=\xi+H_q-E$. Thus the test class is $(b-22)\xi+2H_p+b(H_q-E)$. There is no hidden exceptional divisor in the extension on the smooth projective bundle.
* [Aprodu–Farkas, Theorem 1.2](https://arxiv.org/pdf/0911.5310#page=2) covers the canonical section. In particular $N_2$ transfers to the surface using the regular hyperplane equation. At $p+q$ the syzygies generate the kernel since the ideal is the unit ideal there. Differentiation at the two ends kills exactly the unwanted polar contribution. Generation away from $E$ suffices. The two-form argument for integral moving curves works after restricting to a smooth, generically finite parameter space over the image in the linear system. At $b=27$ the required multiplicity is $32>31.5$. At $b=28$ the scalar obstruction ends.

The earlier comparison with [Farkas–Popa, Theorem 1.1(b)](https://arxiv.org/pdf/math/0305112#page=2) correctly rounds $12870/631$ up to 21.

## Independent proof of order at least 42

Write $L_b=12\lambda+b\psi-2\Delta_{\rm irr}$ on $\overline{\mathcal M}_{10,1}$. I claim that every nonzero section has $b\ge42$.

### Vanishing at a marked node

Use [Knudsen’s universal curve identification](https://arxiv.org/pdf/1106.1588#page=2). The singular locus of the fibers of the universal curve over $\overline{\mathcal M}_{10}$ parametrizes a chosen node. Stabilizing the mark inserts a rational bridge with three special points. Take the locus $Z$ of nonseparating chosen nodes. Ordering the two branches gives the cover $\overline{\mathcal M}_{9,2}$ by partial normalization. The chosen node is distinguished even if other nodes occur. Locally the universal curve has equation $xy=t$ and $Z$ has regular ideal $(x,y)$ in its smooth total space. The other deformation parameters are independent. The two branches may be interchanged downstairs. Upstairs the conormal splits into the two cotangent lines $L_1,L_2$, since, on each normalized branch, a local coordinate transforms modulo its square by its differential.

On this ordered cover the marked cotangent line is constant on the rigid bridge. The extra Hodge direction is a trivial quotient by residue at one ordered branch. The pullback of $-\Delta_{\rm irr}$ is $\psi_1+\psi_2-\Delta_{\rm irr}'-D$, where the primed divisor is on the normalization and $D$ is effective. Indeed the chosen smoothing contributes $xy$, giving both conormal factors, and every other nonseparating node contributes its own boundary equation. A separating node of the normalization also contributes if it separates the branches. Multiply the resulting coefficient by the canonical section of $2D$ to drop this extra condition. These identifications extend across further nodes by the same local coordinates.

If a section of $L_b$ has first nonzero normal term of total order $k$, pull it to the ordered cover and choose a nonzero summand of $\operatorname{Sym}^k(L_1\oplus L_2)$. This gives a nonzero section of

$$
12\lambda+(2+i)\psi_1+(2+j)\psi_2-2\Delta_{\rm irr}',\qquad i+j=k .
$$

Taking successive normal terms is valid globally since the conormal quotients are locally free on the smooth stratum. Vanishing generically implies vanishing everywhere there. Branch interchange cannot kill every summand after pullback.

Use a general genus-nine K3 pencil with two labeled base points. [Mukai’s dominance theorem](https://www.kurims.kyoto-u.ac.jp/~mukai/paper/genus_10.pdf#page=3) and [Farkas–Popa, Lemma 2.1](https://arxiv.org/pdf/math/0305112#page=5) give the unpointed coverage and degrees. For pointed coverage, on a general smooth member $C$ a second hyperplane cuts a canonical divisor. Requiring two general points on $C$ leaves a projective space of dimension six by nonhyperellipticity. Thus triples of a smooth member, two distinct marks and a pencil through them form an irreducible family dominating the pointed curves. The Lefschetz open is nonempty by labeling two base points of a general pencil. Both exceptional sections have self-intersection $-1$. The four degrees $(\lambda,\Delta_{\rm irr}',\psi_1,\psi_2)$ are $(10,72,1,1)$. The nonzero restriction forces $120-144+4+k\ge0$. Therefore every section of $L_b$ vanishes in $\mathcal I_Z^{20}$.

### The linear subspace in the genus-ten family

As in the reviewed draft take $X=\operatorname{Bl}_p S$, $M=H-2F$, and $|M|=\mathbb P^8$. This very ample system has $M^2=16$. A general pencil has 16 simple base points. Its blown-up total surface has Euler number $24+1+16=41$, so the total nodal count is $41-2(2-20)=77$. Reducible or nonreduced members impose three extra conditions at $p$ and are avoided. The Hodge degree is $1+10=11$ by the Euler characteristic of the structure sheaf. A marked base point has cotangent degree one.

Fix a general $q\in X$. The system through $q$ is $P=\mathbb P^7$. Its bad members still have codimension at least two, since the incidence over the bad locus in $\mathbb P^8$ has dimension at most $6+1$ and $q$ varies on a surface. A general pencil in $P$ has the degrees above, by labeling one base point of a general pencil and using the irreducible incidence of pencils through a point. By dominance one can arrange that the pullback is nonzero. On the good open the marked family maps to the universal curve **including at a node**. The section therefore extends uniquely to a homogeneous polynomial of degree $b-22$ on $P$.

The locus $B$ of members singular at $q$ is a linear $\mathbb P^5$ by very ampleness. Its general point has a single ordinary node and is integral. Indeed the incidence of a tangent hyperplane and its point of tangency is a projective bundle over $X$. Its open subset of integral one-node sections is nonempty by the pencil count, hence dense and dense on a general fiber. Near the generic point of $B$ the image lies in $Z$ along $B$. Pullback sends $\mathcal I_Z$ into $\mathcal I_B$ there because $B$ is reduced. No transversality hypothesis is needed. Consequently the polynomial vanishes to order at least 20 on $B$. Expanding in the two linear equations of $B$ forces $b-22\ge20$, as claimed.

For every $g\ge20$, the first separating symbol of a $12\lambda$ section vanishing twice on $\Delta_{\rm irr}$ restricts on the ordered genus-ten side to a section of $L_b$ after fixing the other side generally. Any additional branch of the same separating boundary contributes an effective vanishing condition which may be dropped. Ordering handles the equal split without halving the order. Thus $b_{10}\ge42$. Conditional on agreement through genus 19, [Carpi–Codogni, Theorem 8.1 and the argument for Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=46) give equality of the contracted middle coefficients through weight 41 in the common sewing charts. This does not prove equality in genus 20.

## Review of the [iteration](BridgeRecursion.md)

I also find the stronger **order 60** argument valid. Forgetting just the chosen mark retains the universal-curve proof above with every other mark present. A general tuple on a smooth member imposes independent evaluation conditions by its canonical embedding in the hyperplane. Fix the surface and tuple after establishing nonvanishing on the joint incidence. The bad-member dimension estimate then persists on a general fiber, even for the genus-six pencil. In genera seven to nine, after imposing a double point, the free system has positive square and hence full differential rank at a general second point. The remaining general simple points impose independent conditions successively. This gives the required independence for each pair of linear ideals. No independence assertion about three or more pairs is needed.

The genus-seven estimate rounds $25.6$ up to $26$. In genus eight the single-mark estimate gives $2s_8\ge46+b_i$. At genus nine the total after the first bridge is $b_2+4+k_1$, so $2k_1\ge38-b_2$, and likewise with indices reversed. Thus $2(s_9-24)\ge76-s_9$, or $s_9\ge\lceil124/3\rceil=42$. Finally $b-22\ge42-4$, giving $b\ge60$ and conditional agreement through weight 59. This calculation gives a necessary bound only.

## Three double points improve the order to 61

On the genus-eight rank-one K3, let $q_1,q_2,q_3$ be general. Evaluation of $H^0(H)$ on their three first-jet spaces is an isomorphism. Both sides have dimension nine. If the kernel were generically nonzero, the incidence of members singular at all three points would have a component dominating $S^3$. All members are integral by primitivity and Picard rank one. Their singular sets are finite, so the image in $|H|$ would have dimension at least six. Every such curve has geometric genus at most $8-3=5$.

For clarity, the dimension contradiction works even with worse singularities. Pass to a smooth open of the image family and a generically finite cover on which its generic normalization spreads to a smooth family with a map to $S$. At a general parameter, contraction of the pulled-back K3 two-form with local lifts of a base tangent vector defines a regular one-form on the normalized fiber. The local forms agree since the difference of two lifts is vertical. If the form vanishes, the variation is tangent to the image at every smooth image point. Its Hilbert normal section is then zero there and hence zero everywhere because the integral Cartier curve has invertible normal sheaf. The differential to $|H|$ is injective at a general parameter by generic separability. This injects at least six dimensions into at most five, a contradiction.

After imposing the three values, the six remaining derivative coordinates therefore form a basis on the vector space defining the fixed-mark $\mathbb P^5$. For weights $(R,u,v)$ let $k_R,k_u,k_v$ denote the bridge orders at the respective marks, distinguished by position even for equal weights. The three pairs of derivative equations are disjoint coordinate pairs. Every surviving monomial must satisfy

$$
R+u+v-24\ge k_R+k_u+k_v .
$$

Genus seven gives both $s_7\ge26$ and $2s_7\ge44+R$ whenever weight $R$ survives. Applying the former at the first mark and the latter at the others yields

$$
k_R\ge22-u-v,\qquad
k_u\ge18-R/2-v,\qquad
k_v\ge18-R/2-u.
$$

Consequently $2R+3(u+v)\ge82$. At the first genus-nine bridge $R=b_2$ and $u+v=4+k_1$. Interchanging the marks as well gives $3k_1\ge70-2b_2$ and $3k_2\ge70-2b_1$. Hence

$$
3(s_9-24)\ge140-2s_9,\qquad s_9\ge43,\qquad
b-22\ge43-4,\qquad \boxed{b\ge61}.
$$

Thus the genus-ten pointed space vanishes through $b=60$, giving the same separating order **61** and conditional middle agreement through weight **60**.

The numerical tests alone admit equality. Start with $(21,22)$ in genus nine, and choose bridge orders $(9,10)$. In genus eight take $(22,6,7)$ and $(21,6,8)$ respectively, with orders $(9,0,1)$ and $(8,0,2)$. Their six genus-seven descendants, in mark order, can be

$$
(6,7,6,7),\ (22,7,2,2),\ (22,6,2,3),\qquad
(6,8,6,6),\ (21,8,2,2),\ (21,6,2,4).
$$

For each such tuple the orders $\max(0,20-s_7+b_i)$ satisfy every pair bound and yield genus-six totals at least 24. This verifies numerical feasibility only. Existence of a section at 61 remains open here.
