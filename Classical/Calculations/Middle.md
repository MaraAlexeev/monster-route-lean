# A marked point on the normalization of a nodal K3 section

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for independent review, 14 December 2026

## Result

Over the complex numbers let $\Delta_0$ denote the irreducible boundary, $\lambda$ the Hodge determinant and $\psi$ the cotangent line on the stack of stable one-pointed curves. I obtain the following proposed vanishing.

$$
H^0(\overline{\mathcal M}_{10,1},12\lambda+b\psi-2\Delta_0)=0
\qquad(0\le b\le27).
$$

In particular, in **every** genus $g\ge20$, a section of $12\lambda$ vanishing twice on $\Delta_0$ vanishes at least **28** times on the separating divisor $\Delta_{10}$. This improves the specialized order 21 in [the genus-20 test](../Notes/Genus20Test.md), which follows from [Farkas–Popa, Theorem 1.1](https://arxiv.org/pdf/math/0305112#page=2). No hypothesis on other separating orders is needed.

Indeed take the first nonzero separating symbol of order $b$ on the ordered gluing source and fix the complementary pointed component generally. Its restriction to the genus-ten side is a nonzero section of $12\lambda+b\psi$. The nonseparating squares persist since the smoothing parameters are independent, including when both components have genus ten. This would contradict the displayed vanishing for $b\le27$. The order uses the stack smoothing parameter.

For the first difference of two quiet partition functions in genus 20, conditional on agreement through 19, this gives equality of all the contracted $10+10$ pairings through weight 27, as functions of the two pointed curves. In particular the possible discrepancy at weight 21 cannot occur. The conclusion controls one channel. It leaves the irreducible-boundary leading term and unrestricted recognition open.

## A family that sees a general pointed curve

Take a very general primitively polarized K3 surface $(S,H)$, with $H^2=20$ and $\operatorname{Pic}(S)=\mathbb Z H$. For $p\in S$, blow up $p$ and denote the exceptional divisor by $F$. The system $H-2F$ has projective dimension eight, and its general member has genus ten. Varying $S,p$ and the member gives a general genus-ten curve by [Flamini–Knutsen–Pacienza–Sernesi, Theorem 5.1 and Remark 5.2](https://arxiv.org/pdf/0707.0157#page=10). Allowing a free smooth point gives dominance for pointed curves. In particular, given a nonzero section to be tested, we can fix a very general $S$ on which its pullback is generically nonzero. We will fix the projected mark $q$ only after taking this pullback.

Here are checks that the family works in codimension one. The bundle $H$ is 5-very ample by [Knutsen, Theorem 1.1](https://arxiv.org/pdf/math/0008169#page=2). Indeed $20=4\cdot5$ and any nonzero effective class has $H$-degree at least 20, exceeding $2\cdot5+2$. Then $H-2F$ is very ample. Prescribing a length-two scheme upstairs after imposing the double point downstairs requires at most five conditions downstairs. To see this even over the exceptional divisor, the local ideal $\mathfrak m_p^2$ surjects onto the two requested values in the local frame of $-2F$. In blowup coordinates $(u,t)$ with $v=ut$, its elements $u^2,uv,u^3$ give $1,t,u$ after division, separating points and first derivatives there. For distinct supports use the Chinese remainder theorem, using the other chart if necessary. The kernel is an ideal downstairs, since restriction is linear over the downstairs local functions. Its colength is the original three plus two. This proves separation on every length-two scheme.

On a fixed blown-up surface, outside codimension at least two the members are smooth or have a single ordinary node, by the characteristic-zero Lefschetz hyperplane pencil theorem. They are integral there. Any reducible or nonreduced member would contain $F$ by Picard rank one downstairs. That requires multiplicity at least three at $p$, imposing three additional conditions by the same 5-very ampleness. Adding a mark preserves the codimension bounds since the universal divisors have pure dimension one in each fiber. A mark at a node also has codimension two. Thus the map to the stack is defined off a subset of codimension at least two in the total pointed family.

## Three classes, including their dependence on the node

Write $B=\operatorname{Bl}_{\mathrm{diag}}(S_p\times S_q)$, with exceptional divisor $E$ and hyperplane classes $H_p,H_q$. The total pointed family is $\mathbb P_B(\mathcal A)$ in the convention of lines. Here $\mathcal F$ is the rank-nine kernel of evaluation of first jets at $p$ on $H^0(S,H)$, and

$$
0\longrightarrow\mathcal A\longrightarrow\mathcal F
\longrightarrow\mathcal O_B(H_q-2E)\longrightarrow0.
$$

The last arrow evaluates the proper transform at the marked point, hence is surjective by freeness. The bundle $\mathcal A$ has rank eight. Write $\xi=c_1(\mathcal O(1))$. On this projective bundle the three classes extended from the good open set are

$$
\lambda=11\xi-H_p,\qquad
\psi=\xi+H_q-E,\qquad
\Delta_0=77\xi-7H_p.
$$

For the calculation work first over the unpointed $\mathbb P(\mathcal F)$ over $S_p$. On the relative blowup of the integration surface $S_x$ along $x=p$ write $h=H_x$ and $F$ for the exceptional divisor. The relative canonical class is $F$, the curve class is $h-2F+\xi$, and its relative dualizing class is $h-F+\xi$ by adjunction. Restricting the last expression at the marked point gives $\psi$. The adjunction sequence expresses the Hodge bundle as the quotient of $H^0(S,H\otimes\mathcal I_p)\otimes\mathcal O(1)$ by a trivial line, because $h^0(K_{\mathrm{Bl}_p S})=1$, $h^1(K_{\mathrm{Bl}_p S})=0$ and a fixed two-form trivializes the first direct image in degree zero. The kernel of evaluation at $p$ has rank eleven and determinant $-H_p$, giving $\lambda$.

The pushforward of $(h-F+\xi)^2(h-2F+\xi)$ is $55\xi-5H_p$. The coefficient of $\xi$ is $19+2\cdot18$. The constant term is obtained from $h^3-4h^2F+5hF^2-2F^3$. Pushing down the blowup gives zero for $F$, minus the diagonal for $F^2$, and zero for $F^3$ since the diagonal normal bundle has trivial determinant. Mumford's relation $12\lambda=\kappa+\delta$ for the unpointed nodal family now gives the asserted boundary class since there is no separating boundary on the good open set. Pull back to the marked family. These computations in rational Picard determine the line bundles since the projective and blowup bundles here have torsion-free Picard groups. A section extends over the discarded codimension-two set by normality.

The test line bundle is therefore
$$
 (b-22)\xi+2H_p+b(H_q-E).
$$
A negative degree on the projective fibers already rules out $b\le21$. Equivalently a pencil with $p,q$ fixed gives $(\lambda,\psi,\Delta_0)=(11,1,77)$. The remaining improvement comes from varying the node on the **same** surface.

## A first check without syzygies

Fix a general projected mark $q$. The base becomes $T=\operatorname{Bl}_q S$ with moving point $p$. Write $H$ and $E$ on $T$. A nonzero section for $r=b-22\ge0$ supplies
$$
 s\in H^0(T,\operatorname{Sym}^{r}\mathcal A^*\otimes\mathcal O(2H-bE)),\qquad s\ne0.
$$
For $r=0$ this is impossible. Any effective divisor of class $aH$ on $S$ has multiplicity at most $5a$ at a point. Indeed each integral constituent of class $kH$ and multiplicity $m$ satisfies $m(m-1)\le20k^2+2$ by the arithmetic genus of its strict transform. This gives $m\le5k$ with equality possible only for $k=1$.

For $r=1$, $\det\mathcal A^*=3H-2E$ by the jet sequence. The inclusion $\mathcal A\subset H^0(H)\otimes\mathcal O$ embeds $\mathcal A^*$ into a constant space twisted by $3H-2E$ using seventh exterior powers. The resulting entries have class $5H-25E$. By the bound just proved they can only come from five copies of a quintuple-point member of $|H|$ at $q$. At most one exists, by intersection $20<25$. Thus all entries are multiples of one section. A nonzero constant seventh exterior tensor would then lie in $\bigwedge^7\mathcal A_p$ at every general $p$. Contracting it by six fixed covectors to get a nonzero vector would give a fixed nonzero hyperplane section singular at every general point of $S$, impossible. This proves order at least 24 without any syzygy input.

## A sharper test by polar quadrics

The embedding $S\subset\mathbb P^{11}$ is cut out by quadrics whose first syzygies are generated by linear ones (property $N_2$). For precision, a general hyperplane curve is canonical of genus eleven and has Clifford index five by Picard rank one and the Green–Lazarsfeld theorem on Clifford indices of K3 sections. [Aprodu–Farkas, Theorem 1.2 and the introduction](https://arxiv.org/pdf/0911.5310#page=1) give Green's conjecture here. Thus $K_{i,2}=0$ for $i=1,2$. There are no higher nonlinear rows in these positions by canonical duality, and normal generation follows by Max Noether. The section ring of the surface modulo the linear hyperplane equation is the canonical ring since $H^1(S,nH)=0$ for every integer $n$. Reducing the graded resolution by this regular linear element preserves its Betti numbers, proving the stated property for the surface.

Let $I$ be the vector space of quadrics through $S$ and $I_q$ the subspace singular at $q$. For distinct $p,q$ we claim that
$$
 \{Q(p,-):Q\in I_q\}=\mathcal A_{p,q},
$$
using polar bilinear forms and homogeneous lifts. Indeed all polars from $I$ span the hyperplanes through the tangent plane at $p$ by generation of the ideal. Requiring the hyperplane to contain $q$ cuts out the condition $Q(p,q)=0$. This is evaluation at a third point $x=p+q$ of the secant line, up to a scalar. The point is outside $S$ since $H$ separates length-three schemes. Evaluations at $x$ of the linear syzygies span this kernel. This follows by tensoring a presentation of the ideal sheaf by the residue field at $x$, where the ideal is the unit ideal. Each linear syzygy evaluated at $x$ is the sum of its evaluations at $p$ and $q$. Differentiating its polynomial identity at $p$ shows that its coefficient vector there represents a quadric singular at $p$. The same holds at $q$. The former contributes zero polar at $p$, proving the claim.

On $T$ each polar is a vector-valued section of $H$ vanishing at $p=q$, hence gives a section of $\mathcal A(H-E)$. It lands in the subbundle also at the exceptional divisor by density. The claim gives generic generation. Evaluating $s$ on these sections produces at least one nonzero scalar section of
$$
 (2+r)H-(b+r)E=(b-20)H-(2b-22)E .
$$

At a general $q$ the multiplicity bound improves to $9a/2$ for all $a\ge1$. In fact, if an integral constituent of class $kH$ has multiplicity $m>9k/2$, then $m(m-1)\ge(81k^2-1)/4>20k^2-2$. Its geometric genus is therefore at most one. Such curves cannot have their singular point very general on a K3. Here is the dimension argument. A family with the singular point covering the surface would give at least two parameters of distinct integral curves, since each has only finitely many singular points. Pass to a smooth parameter open set and a generically finite cover if needed, normalizing the generic curve and spreading out its smooth normalization and map. Contraction of the K3 two-form with a lifted tangent vector to the base, restricted to the normalized fiber, gives a regular one-form independent of the lift, since two vertical vectors pair to zero. A zero form implies that the first-order variation is tangent along the smooth image, so its normal section there is zero. The corresponding Hilbert tangent vector vanishes since the normal sheaf of the integral Cartier divisor is a line bundle. At a general parameter the differential to the image family is injective in characteristic zero. Two independent parameters would therefore inject into a space of dimension at most one. For each $k$ the incidence in the linear system is of finite type. Taking a very general point avoids the countable union of these exceptional loci. Summing the bounds over components proves the assertion.

For $22\le b\le27$ one has $2b-22>9(b-20)/2$, contradicting the necessary scalar section. This finishes the proposed vanishing.

## Control and next question

At $b=28$ the last test asks for $8H-34E$. It has at least $642-595=47$ sections by Riemann–Roch and the length of the fat point. Improving the scalar multiplicity bound alone cannot exclude it. The actual coefficient must lie in $\operatorname{Sym}^6\mathcal A^*(2H-28E)$. Its scalar entries must simultaneously factor through the polar map at every $p$. Discarding this common factorization is a genuine loss. There is no implied existence of a nonzero modular section at 28.

The [arithmetic check](check_middle.py) verifies the intersection numbers, multiplicities and stopping point. It does not check the geometry.

A possible further test is to choose the polar quadrics singular at three additional general points on $S$. Each such point would force multiplicity at least six in the degree-eight scalar. The four fat points would have total length $595+3\cdot21=658$, larger than 642. Two steps remain open. One must prove that varying the auxiliary points still tests a dense set of hyperplanes in the incidence fibers, and that this specific fat-point system is empty. The dimension count alone proves neither.
