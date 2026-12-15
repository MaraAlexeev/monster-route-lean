# Recovering the algebra from linear relations among commutators

*AI-generated argument for independent review · 15 December 2026*. The argument needs no marked axis. It does not prove existence of a first symmetry.

Take a positive real algebra satisfying the four mixed laws in [Two Energies, §2](../../Papers/TwoEnergies.md). Let $E$ be its primary space, $n=196883$, and retain only the linear relation space
$$
 K=\ker[\Lambda^2E\longrightarrow\operatorname{End}(B),\quad
 x\wedge y\longmapsto [L_x,L_y]].
$$
Thus the data include all vanishing **sums** of commutators. We do not ask for a prescribed map on outputs.

**Claim 1.** A complex linear isomorphism between two complexified primary spaces taking $K_{\mathbb C}$ to the other relation space is a scalar multiple of a real isometric algebra identification on primaries, extending by fixing the unit. In particular, the complex projective stabilizer is the real table group.

**Claim 2.** For an arbitrary real invertible $g$ on one primary space put
$$
 k=\dim K-\dim(K\cap(\Lambda^2g)K).
$$
If $k\le12$, then $k=0$ and $g$ is a scalar multiple of a table automorphism. In particular let $E=W\oplus N$ be **any** nontrivial direct sum. If the outputs of $W\wedge N$ and those of $\Lambda^2W+\Lambda^2N$ intersect in dimension at most 12, the splitting is automatically orthogonal and gives an actual involution, after choosing the orientation. This removes the metric hypothesis from [GenericReview, §3](../../Calculations/GenericReview.md). It leaves existence of the splitting open.

**Control.** Forget the product but retain the orthogonal projector onto $K^\perp$, its exact rank and the sum of the squared output norms for **each** fixed unit input. In every neighborhood of the given projector there are projectors with these same properties, with no nontrivial projective orthogonal symmetry and no commuting pair of independent primary inputs. In fact every nonzero relation then has skew rank at least 110. Thus topology of this space of projectors and the row trace cannot by themselves supply the desired first degeneracy.

## 1. Variation in symmetric directions

Use the ordinary orthonormal exterior basis $e_i\wedge e_j$, $i<j$. Write $Q$ for the orthogonal projector onto $K^\perp$ and $R=282 Q$. The four trace laws give
$$
 R_{ij,kl}=(e_i e_k,e_j e_l)-(e_i e_l,e_j e_k),\quad
 \sum_j R_{ij,kj}=61008\delta_{ik},\quad b=\operatorname{rank}Q=21296876 .
$$
These are the skew identity and the scalar row in [GapOperator](../../Calculations/GapOperator.md). Denote the middle contraction by $\operatorname{Ric}(R)$. Its value means that $\operatorname{tr}(Q\rho(C))=(61008/282)\operatorname{tr}C$, where $\rho(C)$ acts by $C$ on each exterior slot, added. Norms without subscripts are Frobenius.

For every real traceless symmetric $C$ I get
$$
 \|D(C)\|^2\ge (413540/2209)\|C\|^2>187\|C\|^2\quad(C\ne0),\qquad
 D(C)=(I-Q)\rho(C)Q. \tag{1}
$$

To check this, diagonalize $C$ with diagonal $c_i$. Write $F_x$ for the primary slice, $M(xx^t)=x*x$ for primary multiplication and $J(H)=\sum_i F_{e_i}H F_{e_i}$. Write $G$ for the symmetric rearrangement of $R$ from GapOperator. Then
$$
 282\operatorname{tr}(Q\rho(C)^2)=61008\|C\|^2+(C,G(C)).
$$
For the subtracted compression,
$$
 282^2\operatorname{tr}(Q\rho(C)Q\rho(C))=\sum_{i,k} c_i c_k\sum_{j,l}R_{ij,kl}^2.
$$
Indeed expanding $(c_i+c_j)(c_k+c_l)$ supplies the four orderings of the two pairs. Put $x=e_i,y=e_k$, $t=(x,y)$, $u=\|xy\|^2$, $v=(x^2,y^2)$. The inner sum equals $\|L_{xy}-L_yL_x\|^2$. The full scalar direction contributes no rows or columns to this difference. Its three terms are
$$
 (4620u+20336t^2)-2(900u+1240t^2)+(166v+50u+52+104t^2).
$$
Consequently on the traceless part the subtracted numerator is
$$
 2870(C,(J+I/3)C)+166\|M(C)\|^2+17960\|C\|^2.
$$
Here the $I/3$ restores the scalar component of each product. With the simultaneous eigenvalues of GapOperator the resulting quotients $\|D(C)\|^2/\|C\|^2$ are

| $J$ | $M^*M$ | $G$ | quotient |
|---|---|---|---|
| $899$ | $13858/3$ | $3720$ | $413540/2209$ |
| $155/3$ | $0$ | $-52$ | $4255598/19881$ |
| $-7/3$ | $0$ | $2$ | $91450/423$ |

For real skew $A$, [GenericReview, §4](../../Calculations/GenericReview.md) gives $\|D(A)\|^2\ge(400882196/3713329)\|A\|^2>107\|A\|^2$ for $A\ne0$. The symmetric and skew variations are orthogonal. In the compressed product this follows by transpose, and in the uncompressed product the only term is proportional to $\operatorname{tr}(Q\rho([C,A]))=0$. Hence the bound with 107 works for all real trace-free matrices, and also for their complexifications by splitting into real and imaginary parts. Transposing or taking adjoints gives the same lower bound for the reverse block.

## 2. Recovering the metric

Use Hermitian orthogonal projections after complexification. Write $g=U\exp H$ by polar decomposition, removing an overall positive scalar so $\operatorname{tr}H=0$. Put $X=\rho(H)$ and let $P_t$ project onto $\exp(tX)K_{\mathbb C}$. Directly differentiating the graph of the moving subspace gives
$$
 P'_t=(I-P_t)XP_t+P_tX(I-P_t),\qquad
 f(t)=\operatorname{tr}(XP_t),\qquad f'(t)=2\|(I-P_t)XP_t\|^2.
$$
The initial trace is zero by the Ricci identity. So is the final trace if $g$ identifies the two kernels, since the other kernel satisfies the same identity after unitary conjugation. By (1) and its extensions $f'(0)>0$ unless $H=0$. This proves that $g$ is scalar times unitary.

The unitary $U$ now identifies the two projectors. Take the first pair of indices of $R$ as its row index. On complex matrices use the rearrangement
$$
 \mathcal T_R(Y)_{ij}=\sum_{k,l}R_{ik,jl}Y_{lk}.
$$
The reversed indices are important. With $R'=(\Lambda^2 U)R(\Lambda^2 U)^*$ one has
$$
 R'_{ik,jl}=\sum_{p,q,r,s}U_{ip}U_{kq}R_{pq,rs}\overline{U_{jr}U_{ls}},
 \qquad
 \mathcal T_{R'}(UYU^*)=U\mathcal T_R(Y)U^* .
$$
Indeed the sums over $k,l$ contract to $Y_{sq}$. At both real endpoints this is the rearrangement of [StateCheck, §7](../../Calculations/StateCheck.md) precomposed with transpose. Its symmetric eigenvalues are unchanged and the skew eigenvalues are $0,-282$. The eigenspace at 3720 is thus precisely the complexified primary slice space.

Therefore $UF_xU^*$ is symmetric for each real $x$. Transposing shows that $U^tU$ commutes with every $F_x$. Its image by $J$ is then $(13858/3)U^tU$, so it is scalar by the symmetric spectrum above. After a phase change $U$ is both unitary and orthogonal, hence real. The last step of StateCheck §7 recovers the cubic up to sign from the slice space. Change the global sign on primaries if necessary. This proves Claim 1.

## 3. Keeping twelve dimensions of error

Here $g$ is real. Use the preceding polar decomposition and write $Y$ for the projector onto $(\Lambda^2 U)^{-1}K$. Thus $f(0)=\operatorname{tr}(XY)=0$, $P_0=I-Q$, and $P_1-Y$ has at most $2k$ nonzero eigenvalues, each of absolute value at most one. Set $h=\|H\|$.

Let $B_t=(I-P_t)XP_t$. Differentiation in orthonormal coordinates rotating with the subspace and with no internal rotations gives the off-diagonal derivative $X_{22}B_t-B_t X_{11}$, with diagonal blocks in the moving decomposition. The spectral spread of $X$ is at most $2h$ by taking the two highest eigenvalues of $H$ less the two lowest. Thus $(\|B_t\|^2)'\ge-4h\|B_t\|^2$. By (1) we obtain $f'(t)\ge374h^2 e^{-4ht}$.

For the Euclidean squared distance $D(t)=\frac12\|P_t-Y\|^2$ we have $D(1)\le k$. We will use the endpoint estimate $f(1)\le h\sqrt{2k(k+1)}$. To see it, for any positive contraction $Z$ of trace $s$ on the exterior square, diagonalize $H$ and denote by $z_{ij}$ the diagonal of $Z$ on unordered pairs. Its vertex sums $r_i=\sum_{j\ne i}z_{ij}$ satisfy
$$
 \sum_i r_i^2\le s^2+\sum_{i<j}z_{ij}^2\le s^2+s.
$$
Two distinct edges have at most one common endpoint. For a difference of two such contractions of the same trace, the two nonnegative row vectors have squared distance at most $2s(s+1)$. Apply this to the positive and negative parts of $P_1-Y$ and pair with the diagonal of $H$. Comparing this upper bound with the integral of the lower bound on $f'$ gives, for $h>0$,
$$
 1-e^{-4h}\le 2\sqrt{312}/187,\qquad h<0.053.
$$

Differentiating the distance and writing $Z=(P_t-Y)^2$ gives
$$
 D'= f(t)+\operatorname{tr}\bigl(X((I-P_t)Z(I-P_t)-P_t ZP_t)\bigr).
$$
Indeed the diagonal blocks of $P_t-Y$ are $P_t ZP_t$ and $-(I-P_t)Z(I-P_t)$. Both contractions have trace $D$. The spectral spread and $f(t)\ge0$ give $D'\ge -2h D$, hence $D(t)\le 12e^{2h}<13.36$. The sharper row bound gives
$$
 D(0)\le 12 + h\sqrt{2\cdot13.36\cdot14.36} -187 e^{-4h}h^2
 <12.64 .
$$
The last estimate maximizes the quadratic with $187e^{-4h}>151$. The case $h=0$ is immediate.

Now $D(0)=\|(I-Q)(\Lambda^2 U)Q\|^2$. Choose the sign of $U$ giving the smaller cubic displacement $t$ so that $t^2\le 2An$ with $A=13858/3$. The continuous bound of [GenericReview, §3](../../Calculations/GenericReview.md), which holds for every orthogonal map by StateCheck, gives
$$
 D(0)\ge \frac{228231289}{7336089}\frac{t^2}{A}
 \left(1-\frac{t^2}{4An}\right).
$$
This increases in $t^2$ on the chosen interval and exceeds 12.92 at $t^2=251472/131$. Thus [FirstOrbit](../../Notes/FirstOrbit.md) puts the chosen $U$ at Frobenius distance below $0.625$ from a genuine automorphism. Also $\|\exp H-I\|\le h e^h<0.056$.

After left composition by the inverse automorphism, and multiplication by a scalar and sign, the tested map is within $0.681$ of $I$. Divide once more by its mean diagonal entry, which differs from 1 by at most $0.681/\sqrt n$. This leaves $I+V$ with $\operatorname{tr}V=0$, $\|V\|<0.7$. None of these operations changes $k$. The block $Q(\Lambda^2(I+V))(I-Q)$ has rank $k$. Its two terms are the blocks of $\rho(V)$ and $\Lambda^2 V$. By the singular values of $V$,
$$
 \|\Lambda^2 V\|\le\|V\|^2/\sqrt2,\qquad
 \|\Lambda^2V\|_{\rm op}\le\|V\|^2/2.
$$
Hence if $V\ne0$ the squared ratio of Frobenius to operator norm of the block is at least
$$
 \left(\frac{\sqrt{107}-0.7/\sqrt2}{2+0.35}\right)^2>17.
$$
Its rank would exceed 12, a contradiction. Thus $V=0$.

For the direct sum take $g=+I$ on $W$ and $-I$ on $N$. The $\pm1$ eigenspaces of $\Lambda^2 g$ are the same-side and mixed inputs. A relation between their images is carried by $\Lambda^2g$ to a vector whose output is twice the common output up to sign. This identifies the dimension of the intersection with $k$. Since $g^2=I$, its scalar relative to an orthogonal automorphism must have modulus one. The eigenspaces are therefore orthogonal. This proves Claim 2.

## 4. Why rank, balance and positivity do not force a first pair

Let $m=\binom n2$ and vary the rank-$b$ orthogonal projector $Q$ on $\mathbb R^m$ with $\operatorname{Ric}(282Q)=61008I$. These equations have a smooth common level near the given projector, with codimension $n(n+1)/2-1$. Indeed a tangent of the unrestricted Grassmannian is a rectangular block $A:\operatorname{im}Q\to\ker Q$ and its transpose. The adjoint derivative of the traceless Ricci constraint is, up to a common factor, precisely $C\mapsto D(C)$. By (1) it is injective. In this neighborhood no nonzero such normal can have rank one, since $\|\rho(C)\|_{\rm op}\le\sqrt2\|C\|$ and the lower bound persists with a little slack.

Fix a unit bivector $z\in\ker Q$. At this incidence the derivative of the condition $Qz=0$ in the balanced level is onto $\operatorname{im}Q$. Otherwise a nonzero dual witness $w\in\operatorname{im}Q$ makes the rank-one matrix $zw^t$ normal to the level, impossible. Thus each incidence with a smooth family of bivectors imposes $b$ independent conditions before varying the bivector. A real unit skew matrix of rank $r$ varies in dimension
$$
 r(2n-r-1)/2-1
$$
by choosing its support and a nonsingular form there. Through rank 108 this is at most 21,257,477, strictly below $b$. Each projected incidence is therefore null in the balanced level. For $z\in\operatorname{im}Q$ interchange the two blocks. The cost is now $m-b$, which exceeds the dimension of the unit rank strata through rank 190,356 since $\binom{6527}{2}=21297601>b$. Thus one can simultaneously keep every nonzero relation of rank at least 110 and every nonzero output form of rank at least 190,358.

To exclude symmetries, fix an orthogonal $g\ne\pm I$. In its complex eigenbasis let the distinct eigenvalues on $\Lambda^2 E$ have multiplicities $m_i$. Each $m_i\le m-(n-2)$, since for two unequal eigenvalues of $g$, multiplying each by any third eigenvalue gives two unequal products. A preserved $b$-plane with parts of dimensions $b_i$ has codimension at least
$$
 \sum_i b_i(m-m_i-b+b_i)
$$
in the real Grassmannian. Indeed real eigenspaces contribute $b_i(m_i-b_i)$ parameters and a conjugate pair has twice that many real parameters. Write $l=m-\max m_i$. For $l\ge m/3$ the codimension is at least $b(m/3-b)$. For $l<m/3$, with $d$ the dimension in the largest block, it is at least $bl+(b-d)(m-2l-2d)\ge b(n-2)$. Both bounds exceed $\dim O(n)+n(n+1)/2$. Allowing the orthogonal map to vary still leaves a null set in the balanced level. This dimension argument can be carried out on each eigenvalue multiplicity stratum, using orthogonal eigenbasis coordinates and the appropriate Grassmannians.

For the perturbed projectors $Q'$ use the alternating output $\sqrt{282}Q'(x\wedge y)$. The exact squared row sum remains 61,008 on every unit vector. Its row Gram on $x^\perp$ is positive definite everywhere, with a uniform positive minimum for each fixed $Q'$ by compactness. This holds even if $Q'$ is arbitrarily close to a genuine example with maximal kernel. The construction does **not** preserve the full curvature identity $R_{ij,kl}=(e_i e_k,e_j e_l)-(e_i e_l,e_j e_k)$ or impose its first Bianchi symmetry. In particular it supplies no competing algebra. It rules out a proof using only orthogonal projection, rank, positivity and the fixed row sum.

[Exact checks of the numerical bounds](relations.py)

## 5. Check against the strict maximizing control

In [Three/Control, §2](../../Calculations/Three/Control.md), each summand $U_i$ permits every invertible linear transformation acting there and fixing the other summands and the stress plane as a symmetry of the **kernel of commutators**, although general such transformations destroy the metric. In fact the curvature Gram from that note is strictly positive on all wedges within and between the $U_i$ and on the wedges of the primary stress line with $U_i$ for $i>0$. Its only primary kernel is the wedge of that line with $U_0$. To verify it is also the commutator kernel, observe that the curvature pairing against $a\wedge b$ is $(a,[L_x,L_y]b)$ on every input $x\wedge y$. This support statement is independent of any trace identity.

Thus even Claim 1 would fail for that control. For example choose a two-dimensional part of $U_1$ and act on it by the oblique involution with rows $(1,1),(0,-1)$. The commutator overlap is zero, the eigenspaces are not perpendicular and the involution is not an isometry. A useful distinguishing step is already the large symmetric variation bound (1). The control permits a traceless symmetric variation on $U_1$ preserving its relation space exactly.

**What is still missing.** The positive result lets one search over ordinary linear, even complex projective, identifications of all commutator relations. The negative result puts the first obstruction to a purely topological search at the coupling to the actual product. Neither provides an unidentified table with a nontrivial such map or a charge-half axis.

[Research plan and checks](README.md) · [Licenses and reuse](../../../LICENSING.md)
