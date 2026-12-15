# From the Potts spectrum to three commuting rotations

*Classical proof proposal · 15 December 2026 · AI-generated draft for independent review*

## Abstract

In a real algebra satisfying four trace identities, we start with one stress whose interior energy levels belong to the three-state Potts spectrum. We derive a complex structure on the space of energy $2/3$, construct a cubic on 783 complex coordinates and recover charge-half axes. The construction produces at least 4,861,405,836 distinct axes, including a perpendicular pair. Three independent commuting automorphisms of order three act on the entire algebra. After normalization the starting stress is a strict local maximum of the cubic $x\mapsto(x^2,x)$ on the unit sphere. The constructed axes attain a larger value, which excludes precisely three interior energies at a global maximum.

## The theorem and its consequence

**Theorem.** Assume the positive real commutative algebra and four ordered mixed traces of [Two Energies, §§1–2](TwoEnergies.md). Write $j$ for the unit. A proper stress $e$ satisfies $e^2=2e$ with $e\notin\{0,2j\}$. Its charge is $2(e,e)$, and an axis is a stress of charge $1/2$. Interior energies are the eigenvalues of multiplication by $e$ strictly between zero and two. Suppose the interior spectrum of a proper stress $e$ is contained in $\{1/15,2/5,2/3\}$. Then $e$ has charge $4/5$, and the algebra contains at least 4,861,405,836 charge-half axes, including two perpendicular axes. Its orthogonal automorphism group contains $(\mathbb Z/3\mathbb Z)^3$. In particular this stress cannot come from a global maximum of the cubic.

**Corollary.** Under the four trace laws, the following statements are equivalent.

1. The maximum $M$ of $(x^2,x)$ on the unit sphere equals four.
2. Some nonzero stress distinct from twice the unit has a one-dimensional energy-two space and at most three distinct interior energies.
3. Some split has exactly two interior energies.

In particular a global maximizer has either exactly two interior energies, or at least four. In the second case no stress as in item 2 exists anywhere in the algebra.

*Proof.* [Two interior energies, Corollary 8](TwoEnergies.md) proves the equivalence of 1 and 3. At $M=4$ the maximizing stress is an axis and satisfies 2. If the stress in 2 has three interior energies, [the arithmetic classification](ThreeEnergies.md) gives exactly the Potts spectrum. The present theorem then supplies an axis, giving 1. Otherwise the lower bound of two in the companion paper gives 3. At any positive local maximum the energy-two space is a line by the Hessian test. A three-level maximum would have value $\sqrt{10}$ by the arithmetic classification and would therefore be strictly below four. $\square$

The open question is **existence** in item 2. A counterexample would need at least four interior energies at every positive local maximum, even those far below the global one. The [control examples](../Calculations/Three/Control.md) explain why local maximality and the scalar traces of a single split cannot settle this question.

## Outline of the argument

The spaces of energy $2/5$ and $2/3$ have dimensions 8,671 and 1,566. We first use the products on the latter space to build skew operators. If one particular eigenspace were absent, a different space would have dimension $4908627/8$. Integrality forces the missing operator to exist. We show that its square is a negative scalar, so after rescaling it acts as multiplication by $i$. This accounts for the passage from 1,566 real coordinates to 783 complex coordinates. The cubic on them supplies the axes. Sections 7 and 8 use these axes to obtain the count and the group action.

The argument uses the identities of [the commutator calculation, §§1–3](../Calculations/GlobalSeven.md) and the [root reconstruction theorem](../AxisMoments/RootExtraction.md). Neither an ambient vertex algebra nor an order-three symmetry is assumed. The key is the multiplicity of the eigenvalue six on a space of skew operators. Its existence follows from integrality of the dimension of a different space. Its uniqueness and its complex structure follow from the full multiplication.

## 1. The largest interior level

Write $j$ for the unit, $f=2j-e$, $C=B_0(e)$, and
$$
 a=1/15,\quad b=2/5,\quad h=2/3,\quad
 A=B_a(e),\quad D=B_b(e),\quad H=B_h(e).
$$
First, write $c=2(e,e)$. Apply the first five moments in Two Energies §3 to the annihilating polynomial of the spectrum. This gives
$$
 0=\operatorname{tr}\big[L_e(L_e-2I)(L_e-aI)(L_e-bI)(L_e-hI)\big]
 =\frac{c(c-24)(5c-4)(105c^2-784c+2652)}{1200}.
$$
The quadratic has negative discriminant and $0<c<24$, so $c=4/5$. The ordinary traces of $L_e$ through degree four now give dimensions
$$
 (\dim C,\dim A,\dim D,\dim H,\dim B_2)=(57478,129168,8671,1566,1).
$$
Put $n=1566$. Thus $B_2=\mathbb R e$. Each $z\in C$ has $[L_z,L_e]=0$ by Norton equality, so $L_z$ preserves all levels and $C$ is a subalgebra.

Take any real unit $x\in H$. Count squared entries of $L_x$ in each block, including the transpose block for distinct energies. The complete list is
$$
\begin{array}{c|rrrrrrrr}
 &0h&2h&aa&ab&ah&bb&bh&hh\\ \hline
 &5288/9&20/9&16744/9&19136/9&0&0&0&392/9.
\end{array}
$$
The endpoint actions exclude the other blocks. Each pair $i,k$ contributes its mass times
$$
 \left(1,\frac{i+k}{2},\frac{i^2+k^2}{2},ik,
 \frac{i^3+k^3}{2},\frac{ik(i+k)}2,(i-k)^4,ik(i-k)^2\right).
$$
The first six totals are the mixed traces through five of the commutator calculation §5, and the last two are its equation (5). The eight columns have full rank. The [exact check](../Calculations/Three/potts_check.py) gives the totals and elimination. In particular
$$
 HH\subset C+\mathbb R e+H,\qquad H(A+D)\subset A+D,\qquad HD\subset A.
$$

For $z\in C+\mathbb R e$ put $R_z=L_z|_H$, and for $x\in H$ let $U_x$ be the compression of $L_x$ to $H$. All basis sums below use orthonormal bases. The row gives
$$
 \sum_{z\in C+\mathbb R e}R_z^2=\sigma I,\qquad
 \sum_{x\in H}U_x^2=\delta I,\qquad
 \sigma=2654/9,\quad\delta=392/9.                         \tag{1}
$$
Put $C'=C\ominus\mathbb R f$. Then
$$
 \operatorname{tr} R_z=0,\quad \operatorname{tr}R_z^2=8\|z\|^2
 \quad(z\in C'),\qquad
 \operatorname{tr}U_x=0,\quad \|U_x\|_{\mathrm{HS}}^2=\delta\|x\|^2.
$$
For the first traces apply Vandermonde to $\operatorname{tr}(L_e^iL_y)$ for $0\le i\le3$, $y\in C'+H$. The energy-two component vanishes and the mixed laws give zero by orthogonality. Likewise $\operatorname{tr}(L_e^i L_z^2)$ is independent of unit $z\in C'$ through $i=3$ by the repeated fifth trace, and its component on $\mathbb R e$ vanishes. Thus $\|R_z\|^2_{\mathrm{HS}}$ is constant there. Summing using (1) gives the value eight since
$$
 b_0=\tfrac53 e+\tfrac{10}{87}f,\qquad
 \|b_0\|^2=110/87,\qquad n(\sigma-\|b_0\|^2)=8\cdot57477 .
$$
Here $b_0$ is the projection of $x^2$ to the stress lines for each unit $x\in H$. In particular $\sum_{x\in H}x^2=nb_0$.

## 2. Three possible skew energies

Use the real Hilbert–Schmidt space $\mathcal L$ spanned by commutators, with
$$
 W_{xy}=[L_x,L_y]/\sqrt{564},\qquad S=T_e .
$$
Recall from the commutator calculation that
$$
 \langle W_{xy},Z\rangle=-\sqrt{564}(Zx,y),\qquad
 \langle W_{xy},W_{uv}\rangle=(xu,yv)-(xv,yu).
$$
For explicit normalization, with $\Pi$ the orthogonal projection to $\mathcal L$, set
$$
 T_x Z=\tfrac{141}{26}\Pi(L_x Z+Z L_x)-\tfrac{102}{13}\tfrac{(x,j)}{3}Z .
$$
The maps $T_x$ are self-adjoint, $T_{2j}=6I$, $0\le S\le6I$, and
$$
 T_x W_{yz}+T_y W_{xz}=2 W_{xy,z}+W_{x,yz}+W_{y,xz}.       \tag{2}
$$
Commas separate arguments when one is a product. If $Ze=0$ and $\|Z\|=1$, the squared entries of $Z$ in an energy basis are a probability distribution on ordered energies $i,k$. Write $[p]=\langle p(S)Z,Z\rangle$, $t=1/15$. By the definition of $S$ and the commutator calculation (4),
$$
 \mathbb E i=[m],\quad \mathbb E(i-k)^2=[d],\quad
 \mathbb E i^2=[g+d/2],                                    \tag{3}
$$
where
$$
 m(s)=\frac{26s+204t}{282},\quad d(s)=\frac{9s(6-s)}{564},
 \quad g(s)=\frac{7s^2+(72t-10)s+24t+288t^2}{564}.
$$

Let $\mathcal V_0$ be the span of $W_{zw}$ for $z,w\in C$. Let $\mathcal V$ be the span of
$$
 W_{zx}+\frac{W_{e,zx}}{2-h},\qquad z\in C,\quad x\in H .
$$
Both spaces kill $e$. Their $S$-eigenvalues are respectively $0$ and $2h$. Indeed $W_{ez}=0$, so (2) gives the first assertion. Applied to $e,z,x$ and $z,x,e$, it gives
$$
 S W_{zx}=2hW_{zx}-W_{e,zx},\qquad S W_{e,y}=(2+h)W_{e,y}
 \quad(y\in H).
$$
Direct evaluation at $e$ gives the correction defining $\mathcal V$.

**Claim.** Every $W_{xy}$ with $x,y\in H$ belongs to
$$
 \mathcal V_0\oplus\mathcal V\oplus\mathcal V_6,\qquad
 \mathcal V_6=\ker(S-6I).                                  \tag{4}
$$
Subtract its orthogonal projections onto the first two spaces. The residual $Z$ kills $e$, as $W_{xy}$ does. Before projection the possible blocks are $CC,CH,HH,AA,AD,DD$ by §1 and skewness. The projections preserve this support. Orthogonality to $\mathcal V_0,\mathcal V$ removes $CC,CH$ by the pairing formula. Normalize a nonzero residual.

In (3) let the squared masses be $u,v,w,r$ on $AA,AD,DD,HH$, counting $AD$ in one order. These four numbers are determined by
$$
 \begin{aligned}
 u+2v+w+r&=1,\\
 a(u+v)+b(w+v)+hr&=[m],\\
 a^2(u+v)+b^2(w+v)+h^2r&=[g+d/2],\\
 2(a-b)^2 v&=[d].
 \end{aligned}
$$
Elimination gives
$$
 w=\left[\frac{(s-6)(33s+40)}{1504}\right]\le0 .
$$
Since $w\ge0$, the spectral support of $Z$ is at six. This proves (4).

Every unit $Z\in\mathcal V_6$ commutes with $L_e$ and kills $e$ by the commutator calculation (4) and its description of $\operatorname{im}W_e$. Its $CC$ block is zero by orthogonality to $\mathcal V_0$. Thus the same four equations apply and give
$$
 \|Z_{HH}\|^2_{\mathrm{HS}}=\eta=377/423,\qquad
 \|Z_{AA}\|^2_{\mathrm{HS}}=1-\eta,
$$
all other blocks being zero. For a unit $Z\in\mathcal V$, the $DD$ block is zero directly from its generators. The only blocks are $AA,AD,HH,CH$. In the four equations above put $w=0$, add $2l,hl,h^2l,2h^2 l$ respectively to the left sides for the one-order $CH$ mass $l$, and set $s=2h$. This gives
$$
 (u,v,r,l)=(572/1269,91/423,4/1269,49/846).                 \tag{5}
$$

## 3. The dimension obstruction

For real $x,y\in H$ put $G=(x^2,y^2)-\|xy\|^2$. The transport law (2) implies
$$
 \langle S W_{xy},W_{xy}\rangle
   =4h G-(e x^2,y^2)+(e(xy),xy).                           \tag{6}
$$
Indeed $S W_{xy}=3h W_{xy}+W_{e,xy}-T_xW_{ey}$. The middle term is orthogonal to $W_{xy}$. Move $T_x$ to the other side and use $T_xW_{xy}=W_{x^2,y}+W_{x,xy}$.

Sum (6) over all ordered pairs of basis vectors of $H$. The sum of $\|xy\|^2$ is $n(\sigma+\delta)$ by (1). The sum of $(x^2,y^2)$ is $n^2\|b_0\|^2=1980n$. The energy-two part of the square of a unit vector in $H$ has squared norm $\alpha=10/9$. Thus the result is
$$
 n\big(4h(1980-\sigma-\delta)-2\alpha(n-1)+h\delta\big)=1454408 .
$$
Choose an orthonormal eigenbasis of $S$ adapted to the three subspaces in (4). The span $\mathcal V$ need not exhaust the $2h$-eigenspace. By (4) it captures every contribution at that eigenvalue. Each basis vector $Z$ at eigenvalue $s$ contributes $564s\|Z_{HH}\|^2_{\mathrm{HS}}$ to the sum. By (4) and (5),
$$
 1454408=564\left(2h\cdot\frac4{1269}\dim\mathcal V
                    +6\eta\dim\mathcal V_6\right).
$$
If $\mathcal V_6=0$ this would give $\dim\mathcal V=4908627/8$. Therefore $\mathcal V_6\ne0$.

## 4. A forced complex structure

Take $Z\in\mathcal V_6$. We first prove $[L_z,Z]=0$ for every $z\in C$. Equation (3) of the commutator calculation gives
$$
 27\langle T_{y^2}Z,Z\rangle
 =564\|[L_y,Z]\|^2+9\|T_y Z\|^2-99\|W_y^*Z\|^2 ,
$$
where $W_y$ sends $x$ to $W_{yx}$. All three terms on the right vanish at $y=f$ since $T_f=6I-S$, $Zf=0$ and $[L_f,Z]=0$. Polarizing with $z\in C$ and using $fz=2z$ gives $\langle T_z Z,Z\rangle=0$ for every $z\in C$, hence also with $z^2$ in its place. Apply the displayed equation at $y=z$ using $Zz=0$. This proves the commutation.

Let $J=Z_{HH}$. On matrices on $H$ set
$$
 \Gamma(B)=\sum_{z\in C+\mathbb R e} R_z B R_z+\sum_{x\in H} U_x B U_x .
$$
By the support rules this is the $HH$ block of $\sum_i L_i B L_i$ for $B$ extended by zero and $i$ running over a full orthonormal basis. On skew matrices the latter sum is $282\Pi B$, with $\Pi$ the projection onto $\mathcal L$, by the skew projector identity. Explicitly, taking $B=xy^t-yx^t$ gives $[L_x,L_y]$ by invariance, which is $282\Pi B$ by the skew pairing.

The zero extension of $J$ is orthogonal to $\mathcal V_0$ and $\mathcal V$. Their $HH$ blocks are spanned by commutators $[R_z,R_w]$ and $[R_z,U_x]$ respectively, and $J$ commutes with $R_z$. By (4), its projection onto $\mathcal L$ belongs to $\mathcal V_6$ since skew matrices on $H$ are spanned by elementary wedges. By polarization of $\|Z_{HH}\|^2=\eta\|Z\|^2$, that projection equals $\eta Z$. Consequently
$$
 \Gamma(J)=282\eta J=(\sigma-\delta)J,\qquad
 \sum_{x\in H}U_x J U_x=-\delta J .
$$
Expanding $\sum_x\|U_xJ+JU_x\|^2$ with (1) gives zero. Thus $J$ anticommutes with every $U_x$.

Every symmetric matrix commuting with all $R_z,U_x$ is scalar. Indeed subtract its scalar part and call the result $B$. Then $\Gamma(B)=(\sigma+\delta)B$. On $P=j^\perp$ put $F_y=L_y|_P$ with orthogonal compression and $\mathcal K(B)=\sum_{i\in P}F_i B F_i$. The extension of $B$ is traceless on $P$, and the scalar contribution to $\Gamma$ is $B/3$. By the symmetric projector identity of [Two Energies, §9](TwoEnergies.md), $\mathcal K$ has eigenvalue $899$ on slices $F_y$ and at most $155/3$ on the traceless slice complement. The squared norm of the slice projection is at most
$$
 \frac{8+\delta}{13858/3}\|B\|^2 .
$$
Indeed the slice metric is $(13858/3)I$. Only $C'$ and $H$ contribute to the coefficient sum by tracelessness and the support rules. Their compression maps have squared operator norms $8,\delta$ by §1. Hence
$$
 (\sigma+\delta)\|B\|^2=\langle B,\Gamma(B)\rangle
 \le \left(52+(899-155/3)\frac{8+\delta}{13858/3}\right)\|B\|^2
 \le 62\|B\|^2 .
$$
This forces $B=0$.

Apply the conclusion to $J^2$. Thus for unit $Z$, $J^2=-(\eta/n) I$. Two orthogonal choices of $Z$ would give anticommuting $J_1,J_2$ by polarization. Their product would be a nonzero skew matrix commuting with all $R_z,U_x$, hence a $\Gamma$-eigenvector at $\sigma+\delta>282$. This contradicts the skew projector bound. We have proved
$$
 \dim\mathcal V_6=1,\qquad \dim\mathcal V=612306 .
$$
Rescale $J$ by $\sqrt{n/\eta}$ to obtain an orthogonal complex structure $I_0$ on $H$.

## 5. The four-slot identity

Complexify bilinearly and let $E$ be the $+i$ eigenspace of $I_0$ on $H_{\mathbb C}$. Its complex dimension is $783$. Write $\langle x,y\rangle=(x,\bar y)$ for the Hermitian form, linear in $x$. Use the Hermitian norm $\|x\|^2=(x,\bar x)$. Both $E$ and $\bar E$ are isotropic for the bilinear form. Commutation of $R_z$ and anticommutation of $U_x$ with $I_0$ give
$$
 EE\subset\bar E,\qquad E\bar E\subset C_{\mathbb C}+\mathbb C e .
$$
Indeed the $H$ component of a product is symmetric in the arguments and belongs to the opposite eigenspace from either. Similarly, the $HH$ blocks from $\mathcal V_0,\mathcal V_6$ commute with $I_0$, while those from $\mathcal V$ anticommute. By (4), $W_{xy}$ lies in the complexification of $\mathcal V$ for $x,y\in E$, and $W_{x\bar y}$ lies in the sum of the other two complexified spaces.

For unit $x,y\in E$ write
$$
 A_0=(x\bar x,y\bar y),\quad B_0=\|x\bar y\|^2,\quad
 G_0=\|xy\|^2,\quad J_0=|(x,\bar y)|^2,\qquad \gamma=6\cdot564\eta/n=52/27 .
$$
The one-dimensional eigenspace at six and the skew pairing imply
$$
 \langle SW_{x\bar x},W_{y\bar y}\rangle=-\gamma ,
$$
using the bilinear extension, since $(Zx,\bar x)=i\sqrt{\eta/n}$ for the chosen generator.

Use bilinear pairings in the next calculation. The expression
$$
 F(x,y;u,v)=\langle(S-4hI)W_{xy},W_{uv}\rangle
           +(e(xu),yv)-(e(xv),yu)
$$
is alternating in all four slots. It changes sign within each pair, is symmetric between pairs, and vanishes at $(x,y;x,y)$ by (6). Polarization gives vanishing whenever two slots coincide. Evaluate $F(x,\bar x;x,\bar x)=0$ to get
$$
 3h\|xx\|^2=4h\|x\bar x\|^2-(2\alpha+\gamma)\|x\|^4
$$
for all $x\in E$, by homogeneity. Taking the coefficient of $|s|^2$ at $x+sy$ gives
$$
 3h G_0=2h(A_0+B_0)-(2\alpha+\gamma)(1+J_0)/2.
$$
Next use $F(x,y;\bar x,\bar y)=-F(x,\bar x;y,\bar y)$. The two sides are respectively
$$
 -2h(A_0-B_0)+2\alpha(1-J_0),\qquad
 \gamma+4h(G_0-B_0)-hG_0+2\alpha J_0.
$$
Solving yields
$$
 A_0-B_0=\tfrac89(1-J_0),\qquad
 \tfrac94 G_0=3 A_0-J_0-\tfrac{11}3.                    \tag{7}
$$

## 6. From the complex cubic to an axis

On $E$ define $x\ast y=\tfrac32\overline{xy}$ and use the symmetric complex cubic tensor $T(x,y,z)=\tfrac32(xy,z)$. Write $\mathcal B=b^\dagger b$ for the Gram operator on Hermitian matrices of the map $b(xx^\dagger)=x\bar x$. It has eigenvalues $990,4,0$. Indeed $b(I)=783b_0$ by §1 and complex conjugation. The adjoint on $C'$ gives the actions $R_z|_E$, whose Hilbert–Schmidt metric is four by halving the real trace in §1. These are traceless and the only other image of $b^\dagger$ is the scalar line.

In orthonormal coordinates set
$$
 \mathcal K_T(X)_{ij}=\sum_{a,k,l}\overline{T_{ail}} T_{ajk} X_{kl},
 \qquad \mathcal J(X)=\operatorname{tr}(X)I .
$$
Pairing the value at $xx^\dagger$ with $yy^\dagger$ gives $\|x\ast y\|^2$. Thus (7) and spanning by rank-one matrices give $\mathcal K_T=3\mathcal B-\mathrm{Id}-(11/3)\mathcal J$ on Hermitian matrices, then by complex linearity on all matrices. Its eigenvalue on scalars is $98$, and its remaining eigenvalues are $11,-1$. In particular
$$
 \mathcal K_T(I)=98I,\qquad
 \mathcal K_T^2=10\mathcal K_T+11\,\mathrm{Id}+11\mathcal J .
$$
These are exactly the hypotheses of [the root reconstruction theorem](../AxisMoments/RootExtraction.md). Take one of its roots $r$ with $\|r\|=3$ and $r\ast r=10r$. Then $x=r/3$ has $x\ast x=(10/3)x$.

The final estimate of [the earlier axis construction](../AxisMoments/PottsRoots.md) can be obtained directly from Norton. Put
$$
 d=x\bar x-\tfrac53 e\in C,\quad \lambda=\|d\|^2=\tfrac49+\tfrac13\|x\ast x\|^2=112/27 ,
$$
where (7) gives the norm. Apply Norton to $d+se$ and the real and imaginary parts of $x$, and add. For $Q(y)=(y^2,y)$ this gives
$$
 Q(d)+2hs^2\ \ge\ \|(d+se)x\|^2\ \ge\ (\lambda+hs)^2 .
$$
At $s=\lambda/(2-h)$ this gives $Q(d)\ge3\lambda^2/2$. Finally set
$$
 q=\tfrac5{32}e+\tfrac9{64}d+\tfrac9{32}(x+\bar x).
$$
Write the three coefficients as $u,v,w$. The support rules give
$$
 \|q\|^2=\tfrac25 u^2+v^2\lambda+2w^2=\tfrac14,\qquad
 Q(q)\ge\tfrac45u^3+\tfrac32v^3\lambda^2+6w^2(uh+v\lambda)
               +\tfrac43w^3\cdot\tfrac{10}3=\tfrac12.
$$
Thus the unit vector $2q$ attains the universal ceiling four of Two Energies §3. Therefore $q$ is a charge-half axis. Its split has exactly two interior energies by Proposition 3 there. $\square$


## 7. How many axes, and can two be perpendicular?

The construction gives **at least 920,808 distinct axes**. Indeed the root theorem gives 306,936 rays of three roots each. Projection of $q$ to $E$ recovers $9x/32$, so the construction is injective. Multiplying $E$ by a primitive cube root of unity and $\bar E$ by its conjugate preserves the product on $C+\mathbb R e+H$ and cycles the axes in triples. Section 8 proves that this rotation extends to the whole algebra.

We show that the whole algebra contains two perpendicular axes. The argument adapts [the Potts calculation](../AxisMoments/PottsRotations.md) to the four trace laws. The essential point is to prove that the signs fix the required axes using only multiplication.

By the [root pairing calculation](../AxisMoments/RootLaw.md#pairs-of-rays), inner products between distinct root rays are zero or cube roots of unity. The fourth moment in [Root extraction](../AxisMoments/RootExtraction.md) gives $\sum_s ss^\dagger=3528I$, one representative per ray. Thus a root $r$ has $3528\cdot9-81=31671$ neighbors on other rays. Rephase each neighbor $s$ to have $\langle r,s\rangle=1$. All are fixed by the antiunitary reflection $\rho_r(z)=r\ast z-\langle r,z\rangle r$. Their mutual pairings are real. Since they cannot all be orthogonal, we have three roots $3x,3y,3z$ with all pairings one. Write $X,Y,Z$ for the corresponding axes and $\tau_X,\tau_Y,\tau_Z$ for the signs negating the respective $1/16$-spaces.

**Each sign fixes the other two axes.** First $\tau_X$ fixes $e$. Indeed $(e,X)=1/16$, $(L_Xe,e)=1/8$, $\|L_Xe\|^2=7/64$. The operator $L_X(1/2-L_X)$ acts as $-3$ on $X$, as $7/256$ on the negative space, and vanishes elsewhere. The projection of $e$ onto the line of $X$ has squared norm $1/64$. These values force zero negative component. Hence $\tau_X$ preserves each energy space for $e$.

Identify $H$ with $E$ as real spaces by $v\mapsto v+\bar v$. The real form pulls back to $2\operatorname{Re}\langle\cdot,\cdot\rangle$. With $A_x v=x\ast v$, the root identity gives $A_x^2=I/9+11xx^\dagger$. By (7) the action of $d$ on $E$ is
$$
 R_d=I/9+xx^\dagger/3+A_x^2/3=4I/27+4xx^\dagger .
$$
Here one tests on $v$ by pairing $d$ with $v\bar v$. Thus the compression of $L_X$ to $H$ acts on $x$ by $21/16$, on $ix$ by $1/16$, and on $x^\perp$ in $E$ by $I/8+3A_x/16$. Its $1/16$-space is precisely the negative space of $\rho_{3x}$, since $3A_x=\rho_{3x}$ on $x^\perp$. The negative space of $\tau_X$ in $H$ lies in this compression eigenspace. Since $\rho_{3x}(y)=y$, the vector $y+\bar y$ is fixed by $\tau_X$. So is the $C$ component of its square, which equals $2d_y$ for $d_y=y\bar y-5e/3$. This proves $\tau_X Y=Y$ and gives the same assertion for every pair.

**A perpendicular pair.** We have $(X,Y)=1/32$ and $(e,XY)=1/32$. In detail, $3x\ast 3y=3x+3y$ gives $\|x\ast y\|^2=20/81$, so (7) yields $(d_x,d_y)=16/81$. Substitute in the formula for the axes and pair $eX$ with $Y$.

On the algebra fixed by $\tau_X$, the [second sign](TwoEnergies.md) is $\sigma_X v=v-4Xv+32(X,v)X$. Consequently
$$
 P=\sigma_X Y=X+Y-4XY=\sigma_Y X
$$
is an axis with $(e,P)=0$. Positivity of $L_e$ and $(eP,P)=2(e,P)$ give $P\in C$. Since $X(Y-P)=(Y-P)/2$ and $Y(X-P)=(X-P)/2$, subtraction gives $P(X-Y)=(X-Y)/2$. Projecting to $E$ shows that $x-y$ has energy $1/2$ under $R_P$.

The only possible energies of $R_P$ are $0,1/16,1/2$, since $P\perp H$. By §1 and $(P,f)=1/4$,
$$
 \operatorname{tr}_E R_P=783\cdot\tfrac{10}{87}\cdot\tfrac14=\tfrac{45}2,\qquad
 \operatorname{tr}_E R_P^2=4(\tfrac14-\tfrac5{928})+
 783(\tfrac{10}{87})^2/16=\tfrac{13}8 .
$$
The multiplicities are $430,352,1$ respectively. The construction of $P$ and the calculation of its simple half-energy line work for any two neighboring rays with pairing normalized to one. We now use the third ray. As $z\perp x-y$, this gives
$$
 0\le b=(P,Z)=\tfrac9{64}\langle R_Pz,z\rangle\le9/1024 .
$$

Finally $\tau_Z$ fixes $X,Y$, hence $P$. Thus $\sigma_Z P$ is another axis and
$$
 (P,\sigma_Z P)=1/4-8b+32b^2>1/12 .
$$
Distinct axes $U,V$ have overlap $a_0\le1/12$. Indeed $2a_0=(L_U V,V)\le 6a_0^2+1/8$ by separating the line of $U$, and $a_0<1/4$ by strict Cauchy–Schwarz. Therefore $\sigma_Z P=P$. The displayed equality forces $b=0$ in the indicated range. The axes $P,Z$ are perpendicular. $\square$

**Counting the additional axes.** Each unordered neighboring pair of root rays gives an axis $P\in C$ by the preceding construction. Either order gives the same axis. The representatives $r,s$ normalized by $\langle r,s\rangle=1$ are unique up to a common cube root of unity. This change applies the rotation of the closed subalgebra simultaneously to $X,Y$, hence fixes $P\in C$.

![A pair of roots of norm three has difference of norm four. Absolute pairing with that difference is eight for either endpoint and at most two for any other ray.](figures/root-edge.svg)

The axis determines the pair. Its unique complex half-energy line on $E$ is $\mathbb C(r-s)$. Choose a vector of norm four on that line. Since $\|r-s\|=4$, its absolute pairing with a root is eight on the two original rays and at most two on every other ray. Thus all edges give distinct axes. There are
$$
 \frac{306936\cdot31671}{2}=4860485028
$$
such axes in $C$. The original 920,808 axes pair to $1/16$ with $e$, so the families are disjoint. Their combined size is **4,861,405,836**. This is a lower bound on the number of axes in the given algebra.

## 8. Three independent rotations on the whole algebra

Write $\tau_r$ for the sign attached to the axis from a root $r=3x$.

**First, the restriction of $\tau_r$ to $H$ is precisely $\rho_r$.** We proved in §7 that $\tau_r$ fixes $e$. It therefore acts by a sign on $\mathcal V_6$, since conjugation preserves commutators, their inner products and $T_e$. Hence on $H$ it commutes or anticommutes with $I_0$. It fixes $x+\bar x$ by projection of its own axis. It negates $i(x-\bar x)$, since the latter is an actual $1/16$-eigenvector of $L_X$. The compression calculation in §7 suffices here because $(x+\bar x)(x-\bar x)=x^2-\bar x^2$ lies in $H_{\mathbb C}$. Thus $\tau_r$ anticommutes with $I_0$, so its two real eigenspaces have equal dimension. By the inclusion in §7 its negative space equals that of $\rho_r$, proving the assertion.

**Next, restriction to $H$ is faithful on the stabilizer of $e$ among orthogonal algebra automorphisms.** Suppose such an automorphism fixes $H$ pointwise. It fixes $C$ by the injectivity of $z\mapsto R_z$ on $C'$ and preservation of $f$. Its action on $D$ commutes with all the actions of $C$.

We give the details that rule out an undetected action on $D$. For each unit vector in $D$, the [same eight equations](../Calculations/Three/potts_check.py) as in §1 give the following squared masses, counting both orientations.
$$
\begin{array}{c|rrrrrrrr}
 &0b&2b&aa&ab&ah&bb&bh&hh\\ \hline
 &6896/5&4/5&2856&0&384&0&0&0
\end{array}
$$
In particular $DD\subset C+\mathbb R e$. Repeat the compression argument of §4 with $D$ in place of $H$. Only $C+\mathbb R e$ acts in the diagonal block. The sum of the squares of those actions is $690I$ by the first two entries. The squared norm along the two stress lines of the square of a unit vector in $D$ is $18/29$. The Vandermonde argument of §1 gives the constant squared slice norm on unit vectors of $C'$ as $(690-18/29)\cdot8671/57477=104$. A matrix commuting with all these actions has eigenvalue 690 under the compressed sum $B\mapsto\sum_i L_i B L_i$. Its skew part must vanish by the upper bound 282. Its traceless symmetric part must vanish by the bound
$$
 52+(899-155/3)\frac{104}{13858/3}=\frac{924}{13}<690 .
$$
Thus the automorphism acts by a single sign on $D$. [The same eight equations at energy $a$](../Calculations/Three/Blocks.md) determine the masses for unit vectors in $A$. The products $HD$ span $A$, since they lie in $A$ and the $D,H$ block mass in one order for each unit vector in $A$ is $116/9$. The sign on $A$ is the same. The $aa$ mass for that vector is $13328/9$, so some triple in $A$ has nonzero cubic coefficient. This forces the positive sign and proves faithfulness.

For a primitive cube root $\zeta$ the formula for $\rho_r$ gives $\rho_{\zeta r}=\bar\zeta\rho_r$. Hence $g=\tau_r\tau_{\zeta r}$ acts on $E$ by $\zeta$ and has order three on the entire algebra by faithfulness. It fixes $C$ since its action on $H$ commutes with all $R_z$ and the action of $C$ there is faithful. The same scalar argument on $D$ gives the identity because $g$ has odd order. The products $HD$ span $A$, so $I+g+g^2$ vanishes on $A$ as on $H$. The fixed dimension is $66150$, the two remaining multiplicities are $65367$ each, and the trace is $783$.

**Two further rotations.** Choose perpendicular root rays $r,s$, possible by the neighbor count. The [fourth moment](../AxisMoments/RootLaw.md#the-fourth-moment-of-the-known-family), valid for the recovered roots by [root extraction](../AxisMoments/RootExtraction.md), gives
$$
 \sum_t|\langle r,t\rangle|^2|\langle s,t\rangle|^2
 =36(81+0+\|r\ast s\|^2)=3240.
$$
Here $r\ast s$ is another root. The sum counts common neighbors. Normalize each representative to pair to one with $r$. At least 1,080 have the same pairing with $s$. They are fixed by $\rho_r$, so their pairings are real. If none were perpendicular their Gram matrix would have diagonal nine and off-diagonal one, of rank at least 1,080 in 783 dimensions. Choose a perpendicular pair $u,v$ from this set. Rephase $s$ so that all four cross pairings are one.

The product $\tau_r\tau_s$ cycles the rays of $r,s,r\ast s$ and has order three. Indeed the two reflections exchange the opposite two roots of this triple. Each reflection conjugates another to the reflection at the image root, by preservation of the product and antiunitarity. Thus $\rho_r\rho_s\rho_r=\rho_{r\ast s}=\rho_s\rho_r\rho_s$. Each reflection from the first pair fixes both roots of the second pair, so the two products commute. Both products are complex linear on $H$ in the identification with $E$ and commute there with $g$. Faithfulness gives the same identities on the entire algebra. The two products move different triples of rays and fix the other pair, while $g$ fixes every ray. Therefore
$$
 \langle g,\tau_r\tau_s,\tau_u\tau_v\rangle\cong(\mathbb Z/3\mathbb Z)^3 .
$$
This is the counting step of [the earlier rotation argument](../AxisMoments/PottsRotations.md), now applied directly to the real algebra. $\square$

## Dependencies and verification

The theorem assumes the stated spectral restriction. The proof of the theorem uses [the repeated fifth identity](../Reconstruction/Foundations.md), [the commutator identities](../Calculations/GlobalSeven.md) and [the complex root theorem](../AxisMoments/RootExtraction.md). The corollary also uses [the seventh trace](../Tests/Traces/Seventh.md). The hypothesis of a vertex operator algebra in [the earlier argument](../AxisMoments/PottsCubic.md) is absent here. The conclusion concerns the algebra and does not identify its full symmetry group.

Run the [rational checks](../Calculations/Three/potts_check.py), [root contractions](../AxisMoments/root_graphs.py) and [root counts](../AxisMoments/root_counts.py) with standard Python and assertions enabled. See [the contraction results](../Calculations/Three/root-check.txt) and [independent review notes](../Calculations/Three/Review.md). Human review of the deductions from these calculations remains open.
