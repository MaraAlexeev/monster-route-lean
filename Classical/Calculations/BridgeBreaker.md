# A Hessian obstruction at a marked node

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research adversarial review, December 14, 2026. Work over the complex numbers on stable-curve stacks with ordered marks. I find the order 61 argument in [RefereeSurface](RefereeSurface.md) valid. The tangent directions of the node give a stronger necessary condition. Applied twice, this proves

$$
H^0(\overline{\mathcal M}_{10,1},12\lambda+b\psi-2\Delta_{\rm irr})=0
\quad (0\le b<74).
$$

The number 74 is a lower bound. The same test can be iterated. I do not claim existence at any endpoint.

## Audit of the preceding argument

* [Knudsen's universal curve description](https://arxiv.org/pdf/1106.1588#page=2) applies after forgetting the chosen mark while retaining every other mark. At the node use $xy=t$. Ordering separates the two conormal lines. The boundary factor $-2\Delta_{\rm irr}$ contributes two copies of each line because $t=xy$, in addition to the first nonzero normal term. The marked cotangent on the three-pointed rational component is trivial. Other retained cotangents are unchanged. The ordered residue quotient of the Hodge bundle is trivial. Additional separating nodes that cease to separate supply effective vanishing which can be dropped. These assertions persist on the ordered source in codimension one by simultaneous smoothing coordinates. Thus a nonzero term with exponents $r,t$ produces weights $2+r,2+t$ on the normalization, as in [BridgeRecursion](BridgeRecursion.md).
* The general K3 curve argument must vary the surface before fixing the tuple. General marks impose independent conditions on the canonical hyperplane curve. The incidence of bad members gains at most one dimension per free mark, preserving codimension at least two upon restriction to a general tuple. The analogous marked-node incidence also has codimension two. On a general pencil through the marks the cotangents have degree one by the exceptional sections. [Farkas–Popa, Lemma 2.1](https://arxiv.org/pdf/math/0305112#page=5) gives the degrees $g+1,6g+18$ of $\lambda,\Delta_{\rm irr}$. A fixed tuple therefore gives polynomial degree $s-24$.
* For genus ten the actual surface system is $|H-2F|$ on the blowup of a genus-eleven K3 at $p$. [Flamini–Knutsen–Pacienza–Sernesi, Theorem 5.1](https://arxiv.org/pdf/0707.0157#page=9) gives dominance. [Knutsen, Theorem 1.1](https://arxiv.org/pdf/math/0008169#page=2) gives 5-very ampleness downstairs. Separation of length two upstairs uses the length-three double point plus at most two further conditions as in [Middle](Middle.md). Multiplicity three at $p$ costs three further conditions and is the only way a member can contain the exceptional curve. The ordinary pencil count is $24+1+16-2(2-20)=77$. The Hodge degree is $11$, so the degree through $q$ is $b-22$. No degree contribution comes from the node already resolved at $p$.
* Three general double points impose nine independent conditions in genus eight. The dimension proof in RefereeSurface is sound. A family of integral curves of geometric genus at most five cannot have six independent tangent directions on the K3, by contraction on the spread of the generic normalization. This also handles singularities worse than nodes. I checked the arithmetic through $3k_i\ge70-2b_j$ in genus nine and $s_9\ge43$.
* For [Carpi–Codogni, Theorem 8.1(2)](https://arxiv.org/pdf/2605.26972#page=47), the common trivialization on the sewing base is crucial. Conditional on agreement through genus 19, the weight-zero nonseparating coefficient cancels and weight one is absent, as in [their Corollary 9.1 proof](https://arxiv.org/pdf/2605.26972#page=48). The separating zero of order 74 then gives equality of the **contracted** coefficients through weight 73 in the common middle chart. This does not identify individual states, prove lower-genus agreement or prove genus-20 equality. On a separating divisor the constant terms are products of lower-genus terms. The shorthand involving $D_{g-1}$ applies directly to the nonseparating divisor.

## Precise Hessian test and Gauss lemma

Fix a mark $i$ and let $k_i$ be the order on the moduli stack at its bridge. Suppose every nonzero monomial in its leading symbol has **both** exponents at least $a_i\ge0$. Write $P$ for the nonzero degree-$d$ polynomial on the fixed linear system through the chosen marks. Let $B_i$ be its codimension-two linear locus of members singular at $q_i$. Choose coordinates $(\eta,z)$ on the vector space of sections, where the two coordinates $\eta$ are the gradient at $q_i$ in a fixed local frame, and $z$ are coordinates on the kernel. Let $M(z)$ be the symmetric Hessian at $q_i$ of the member $(0,z)$. All entries are linear in $z$. Assume the following.

1. A general member of $B_i$ has an ordinary node there, with other marks smooth, and the leading symbol remains nonzero at the general point of this family after choosing the general surface and tuple.
2. The image of $z\mapsto M(z)$ has dimension at least two.

Then the order of $P$ in $\eta$ is exactly $k_i$ and its degree-$k_i$ part $P_i(\eta,z)$ is divisible in the polynomial ring by
$$
Q_i(\eta,z)^{a_i},\qquad Q_i=\eta^{\mathsf T}\operatorname{adj}(M(z))\eta .
$$
Consequently $d\ge k_i+a_i$.

To prove this, work in a small chart of the linear system at a general nodal member. Write $f(w)$ for the varying equation in fixed surface coordinates with marked point $w=0$ and $f(0)=0$. The nearby critical point $c$ is analytic in the parameters by invertibility of the Hessian. To first order transverse to $B_i$ it is $-M^{-1}\eta$. In local Morse coordinates centered at $c$ the curve has equation $xy=-f(c)$, up to a nonzero constant. The two universal-curve coordinates of the marked point are $x(0),y(0)$. Their linear parts in $\eta$ are independent, since the coordinate change at $c$ and $M$ are invertible. Their product to degree two is
$$
-f(c)=\tfrac12\eta^{\mathsf T} M^{-1}\eta+O(\eta^3).
$$
This local nodal model computes the two branch equations up to interchange and units. The stack map extends at the marked node by stabilization. The local trivialization of the section and the polynomial trivialization differ by a unit there, by extension across codimension two. Substituting the two independent linear parts preserves the nonzero leading symbol. Each monomial contains $(xy)^{a_i}$, so $P_i$ is divisible by $Q_i^{a_i}$ over the fraction field of $\mathbb C[z]$. Equivalently this follows by polynomial division at general $z$, since a remainder vanishing on a dense open is zero.

The entries of the adjugate of a two-by-two symmetric matrix are an invertible linear rearrangement of its entries. At least two independent linear forms occur among the coefficients of $Q_i$ in $\eta$, so their greatest common divisor is one. Gauss's lemma gives divisibility in $\mathbb C[z,\eta]$. The quotient has degrees $k_i-2a_i$ in $\eta$ and $d-k_i-a_i$ in $z$. This proves the bound.

**Adding other marks.** Suppose the derivative pairs for $i$ and a set $J$ of other marks are jointly independent. Use the other pairs among the coordinates $z$. Suppose for each $j\in J$ separately that $M$ does not vanish identically on $B_i\cap B_j$. Then
$$
d\ \ge\ k_i+a_i+\sum_{j\in J}k_j .
$$
Indeed extracting the degree-$k_i$ part in $\eta$ preserves membership in each other derivative ideal to power $k_j$. The order of $Q_i$ in each such ideal is zero. Orders add under multiplication since the associated graded ring of a coordinate ideal is a domain. Thus the quotient still has all these orders. Independence adds them in the $z$-degree. No condition on the intersection of **all** the $B_j$ is necessary. Applying this separately to every $i$ allows the maximum Hessian cost. Summing the costs would require another argument.

## Checking the hypotheses on these K3 systems

A useful stronger input than dominance of unmarked normalizations is [Barros, Theorem 1.2 and Corollaries 2.4 and 2.7](https://arxiv.org/pdf/1705.05290#page=8). The normalization with the unordered branch pairs and the extra free marks dominates the corresponding pointed moduli for primitive polarization genus $3\le p\le11$, $p\ne10$, $1\le\delta\le p-2$. General prescribed node and mark positions on the surface occur when $3\delta+\ell\le p$, with $\ell$ the number of simple points. Use $(p,\delta,\ell)=(g,1,n-1)$ for $g=7,8,9$, and $(11,2,0)$ for the genus-ten family. In the latter case forget the two branches of the previously resolved node. The result dominates the bridge locus needed for the symbol. Nonvanishing of the whole symbol is invariant under branch interchange. The general-position incidence is an open in a projective bundle by independence of the conditions, and the normalization dominance holds on its component. Hence after general specialization the first hypothesis holds for each of the finitely many marks. A fixed K3 alone need not give dominance.

For the second hypothesis, first impose only the double point $q_i$ on the original surface. The Hessian rank is at least two. Indeed 3-very ampleness by Knutsen gives a basepoint-free system of quadratics on the exceptional line, since testing one tangent direction after the double point is a colength-four condition. A single quadratic has a zero there. General other simple points impose independent evaluations both on this double system and on its kernel of triple-point sections, up to exhausting either space. This follows successively by choosing the point away from the zero set of a surviving section. Thus the remaining Hessian rank is the minimum of the initial rank and the remaining double-system vector dimension $g-n-1$, at least two for $g=7,8,9$.

For a further prescribed general **double** point the same count with three conditions works in the cases needed here. A subsystem of $|H|$ of vector dimension at least three defines a rational map with two-dimensional image. Otherwise its nondegenerate image curve has degree at least two, and a general hyperplane cuts at least two distinct fibers with curve closures, contradicting integrality of all members on a primitive Picard-rank-one surface. In characteristic zero the map therefore has full differential rank at a general point, so value and both derivatives are independent. Apply this to the double system and its triple kernel, of vector dimensions $p-2$ and at least $p-5$ respectively for $p=8,9,11$. Then impose the remaining simple marks as before. The Hessian rank on the double-double system with the remaining marks is at least two, since its vector dimension is two for $p=8$, four for $p=9$, and six for $p=11$. In genus ten take the other double point to be $p$ of the blowup. This proves the rank for the genus-ten test and the separate nonvanishings for adding the other marks in genera eight and nine.

Thus genus seven allows $d\ge k_i+a_i$ and the old separate pair bounds. In genera eight and nine one obtains $d\ge\sum_i k_i+\max_i a_i$. In genus seven two derivative pairs already exhaust the coordinates, so the latter deduction does not apply.

## A short recurrence yielding 74

In genus seven, for each weight $v$ the one-mark test gives $2s_7\ge44+v$ from the genus-six pencil. In genus eight with weights $(R,u,v)$ insert the bridge at $u$ and keep the weight $v$. The genus-seven total is $R+v+4+k_u$, so
$$
k_u\ge18-R-v/2,\qquad k_v\ge18-R-u/2.
$$
Since $s_8-24\ge k_u+k_v$ this gives
$$
s_8+R\ge40
$$
for **each** weight $R$. Only pairwise independence was used.

Suppose the next lower genus has $s'+w\ge C$ for every individual weight $w$. At the current mark $i$ write $T=s-b_i$ for the sum of the other weights. Every nonzero leading term gives $s'=T+4+k_i$ and the new weights are two plus the two exponents. Thus **each** exponent is at least $C-T-6-k_i$. The Hessian test with $a_i=\max(0,C-T-6-k_i)$ yields
$$
d\ge k_i+a_i\ge C-T-6 .
$$
This is a recurrence without a search over orders or splittings.

In genus nine put $C=40$, $T=R$ the other weight and $d=s_9-24$. This gives $s_9+R\ge58$ for either weight. In genus ten put $C=58$, $T=0$ and $d=b-22$. Thus $b-22\ge52$, or
$$
\boxed{b\ge74}.
$$
The same separating-symbol argument as before yields order at least 74 in every genus at least twenty. This derivation does not need the genus-eight triple-point test.

## Simultaneous normalization as a control

In genus nine the two marked nodes can be imposed together. The first joint symbol of total order $K$ has four new weights summing to $8+K$, on a genus-seven four-pointed curve. The two single-mark orders imply $K\ge k_1+k_2$, and genus seven alone gives $K\ge18$. This last inequality by itself only yields $s_9\ge42$. A separate Hessian factor can be charged for each pair in a fixed bidegree of the joint leading symbol when both pairs have forced inner exponents. Both matrices have rank at least two on the common kernel as above. Their primitive quadratics involve distinct normal variable pairs, hence are coprime. Dominance follows from Barros at $(9,2,0)$. In the joint normal degree only the *sum* of the two costs is charged against $d-K$. This does not automatically add the single-symbol costs for independent leading terms of different orders.
