# The action of weight two on primary states of weights three and four

*Classical research article · 15 December 2026 · AI-generated draft for independent review*

## Abstract

For a strongly rational holomorphic vertex operator algebra of central charge 24 with $V_1=0$ and a positive invariant real form, we study how multiplication on $V_2$ determines the action of its zero modes after projection to the primary spaces in the next two grades. We represent weight-three primaries by skew matrices and weight-four primaries by symmetric matrices on the weight-two primary space. In both representations we apply the compressed multiplication operator of a weight-two primary to each index in turn, add the results and project back. The constants are $141/52$ and $3$, respectively. In weight three the argument also determines the full operator, including its interaction with derivatives. The discrepancy between the proposed and actual weight-three operators defines an alternating five-form. A trace calculation and positivity force the discrepancy to vanish. We specify the character, trace and positivity hypotheses used in the calculation.

## 1. Statement

Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type, with central charge $24$, $V_1=0$ and a positive invariant real form. Work on this form, with vacuum $\mathbf1$ of norm one. Write $Y(a,z)=\sum_n a_n z^{-n-1}$, $L(n)=\omega_{n+1}$ and $D=L(-1)$. For a homogeneous vector $a$, its zero mode $o(a)=a_{\mathrm{wt}(a)-1}$ preserves each grade.

On $B=V_2$ put

$$
 xy=x_1y,\qquad L_x y=xy,\qquad j=\omega/2,\qquad P=B\ominus\mathbb R j.
$$

Here $L_x$ denotes multiplication and $L(n)$ denotes a Virasoro operator. The algebra $B$ is commutative with unit $j$ and $\|j\|^2=3$. The form $(xy,z)$ is symmetric in the three variables. Let $P_n$ denote the vectors of weight $n$ killed by all $L(k)$ for $k>0$, so $P=P_2$. For $x\in P$ let $F_x$ be the orthogonal compression of $L_x$ to $P$.

Fix an orthonormal basis $(e_i)$ of $P$. Equip matrices on $P$ with the Hilbert–Schmidt inner product and put

$$
 \mathcal K(H)=\sum_i F_{e_i} H F_{e_i}.
$$

This operator is independent of the basis. Define the following two spaces, with orthogonal projections $\Pi_3,\Pi_4$, respectively.

$$
 \begin{aligned}
 \mathcal L&=\operatorname{span}\{[L_a,L_b]:a,b\in B\},\\
 G&=\{H=H^t:H\perp I,\ H\perp F_a\ (a\in P),\quad
                \mathcal K(H)=\tfrac{155}3 H\}.
 \end{aligned}
$$

Every commutator kills $j$ by commutativity. Thus $\mathcal L$ acts on $P$ by skew matrices. When acting on $B$ we extend a matrix on $P$ by zero on $j$.

**Theorem 1.** Under the inputs of §2 there are isometries $\mathcal L\simeq P_3$ and $G\simeq P_4$ independent of $x$. Write $\pi_n$ for orthogonal projection onto $P_n$ inside $V_n$. For every $x\in P$, the following formulas hold under these identifications.

$$
 \begin{aligned}
 \pi_3 o(x)|_{P_3} &: H\longmapsto
            \tfrac{141}{52}\Pi_3(F_xH+HF_x),\\
 \pi_4 o(x)|_{P_4} &: H\longmapsto
            3\Pi_4(F_xH+HF_x).
 \end{aligned} \tag{1}
$$

For the scalar input $j$ the operators are $3I/2$ and $2I$. These prescriptions determine the two compressions for all $x\in B$ by linearity.

![On a pair of primary vectors a multiplication matrix acts once on each index. The skew and symmetric parts project to different primary spaces, with different scale factors.](figures/primary-actions.svg)

*Figure 1.* With $X=F_x$, the diagram shows the contribution of a single elementary tensor $u\otimes v$. Sum over a decomposition of a skew or symmetric matrix before projecting.

There are two distinct projections in (1). On the state side, $\pi_n$ takes the primary component of a vector in $V_n$. On the matrix side, $\Pi_n$ keeps only the matrices representing such states. Both matter. Even an input of weight two that is primary can send a primary state to a vector with a nonzero derivative component.

**Theorem 2.** Put $W_a b=[L_a,L_b]/\sqrt{564}$ and define $T_x$ to be twice the first operator in (1), including the scalar convention $T_j=3I$. Under the isometry $V_3\simeq B\oplus\mathcal L$ specified in §3,

$$
      2o(x)|_{V_3}=\begin{pmatrix}3L_x&W_x^*\\ W_x&T_x\end{pmatrix}
          \quad (x\in B).                                      \tag{2}
$$

The common feature of the formulas is easiest to see on a matrix $uv^t$. The sum $F_xuv^t+uv^tF_x$ represents $(F_xu)\otimes v+u\otimes(F_xv)$. The proof must show that the physical operation, computed by composing fields, has exactly these matrix coefficients after the indicated projection and rescaling.

## 2. Inputs and dimensions

We make the physical inputs explicit. The character through weight four gives

$$
 \dim B=m=196884,\qquad \dim V_3=\ell=21493760,\qquad
 \dim V_4=864299970.
$$

We use $\operatorname{tr}_{V_i}o(a)=0$ for $i=2,3$ and all primaries of weights two through four. These data follow from the usual character $j(\tau)-744$ and [Zhu's one-point modularity theorem](https://doi.org/10.1090/S0894-0347-96-00182-8) in the stated setting. For a positive-weight primary the pole and constant coefficient vanish by the vacuum condition and $V_1=0$. The resulting scalar cusp form has weight at most four and therefore vanishes. Here $j(\tau)$ denotes the modular invariant.

Removing the vacuum descendants and the descendants of primaries gives

$$
 \dim P_3=\ell-m=21296876,\qquad
 \dim P_4=\dim V_4-2m-\dim P_3=842609326.
$$

In weight four there are two vacuum descendants, two descendants per weight-two primary, and one derivative per weight-three primary. The low-weight [Virasoro decomposition](../Notes/Orbifold-next.md#the-span-through-weight-four) gives these counts.

On the algebraic side we use the four [mixed trace identities](../Reconstruction/Recovery.md#trace-rules-used) in primary coordinates. The proof uses their consequences in [the pair-rank calculation](../AxisMoments/RankIdentity.md) and [the fifth trace modulo alternation](../AxisMoments/FifthFromRanks.md). We give the relevant formulas explicitly. They are the project results on which this article depends. For the connection to the classical trace identities see [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16).

With $d=m-1$, $A=13858/3$ and $b=899$, one has

$$
 \begin{aligned}
 \operatorname{tr} F_x&=0,&
 \operatorname{tr}(F_x F_y)&=A(x,y),\\
 \mathcal K(I)&=A I,& \mathcal K(F_x)&=bF_x.
 \end{aligned}
$$

On the skew square, $\mathcal K+I/3=282\Pi_3$. On the symmetric subspace orthogonal to $I$ and all $F_a$, we have $\mathcal K+7I/3=54\Pi_4$. The ranks of the two projections are $\dim P_3$ and $\dim P_4$. These equalities are the part of the argument where the state counts matter. If a pair construction left even one extra primary direction, the matrix calculations on pairs would no longer describe the entire primary space.

For five weight-two primaries $x_i\in P$ let $g_{ij}=(x_i,x_j)$, $f_{ijk}=(x_i x_j,x_k)$ and

$$
 [ij\mid k\mid lm]=((x_i x_j)x_k,x_l x_m),
$$

using the full product, including scalar intermediates. Modulo a form alternating in all five inputs, the fifth trace on $B$ is

$$
 \begin{aligned}
 \operatorname{tr}(L_{x_1}\cdots L_{x_5})
 &\equiv \sum_{\mathrm{cyc}}\left(30[12\mid3\mid45]
       +4[14\mid3\mid25]-22[15\mid3\mid24]\right)\\
 &\quad+8\sum_{i<j}g_{ij}f_{klm},                              \tag{3}
 \end{aligned}
$$

where the cyclic sum runs over the five rotations and $k,l,m$ are the three unused indices in each term of the second sum. To pass from primary to full products, write the matrix of $L_x$ in $\mathbb R j\oplus P$ using $j/\sqrt3$. Its scalar entry is zero and its off-diagonal column is $x/\sqrt3$. In the fifth trace one visit to the scalar line adds $1/3$ to the first primary tree coefficient, and two visits add $1/9$ to the adjacent metric coefficient. Expanding the full trees in (3) then gives the same expression. No coefficient for the alternating form is assumed.

## 3. The pair spaces and their maps to states

For $a,b\in B$ define

$$
 w(a,b)=a_0 b-\tfrac12 D(ab).
$$

Skew symmetry gives $w(a,b)=-w(b,a)$. As $L(1)a_0 b=2ab$ and $L(1)D|_B=4I$, $w(a,b)$ is orthogonal to $DB$, hence is primary. For $a,b,c,d'\in B$ the [mode commutator calculation](../AxisMoments/BabySquare.md#the-square-rule) gives

$$
 (w(a,b),w(c,d'))=(ac,bd')-(ad',bc).                          \tag{4}
$$

On primaries, using $a\wedge b=(ab^t-ba^t)/\sqrt2$,

$$
 W_a b=\sqrt{282}\,\Pi_3(a\wedge b).
$$

Indeed $[L_a,L_b]=(\mathcal K+I/3)(ab^t-ba^t)$ on $P$, with $ab^t$ an outer product. Thus $W$ has the Gram matrix (4). Both $W$ and $w$ vanish if one entry is $j$. By the rank in §2 there is a surjective isometry $\mathcal L\to P_3$ sending $W_a b$ to $w(a,b)$. The other summand in (2) is $B\to DB$, $y\mapsto Dy/2$.

For $H\in G$ put

$$
 \Phi(H)=\sum_{a,b}H_{ab}\, a_{-1} b,
$$

where letter indices in sums range over an orthonormal basis of $P$. We use three contractions

$$
 \sum_{a,b}H_{ab}\,ab=0,\qquad
 \sum_{a,b}H_{ab} L_a L_b=52H,\qquad
 (u_{-1}v,\Phi(H))=54(u,Hv)\quad(u,v\in B).                   \tag{5}
$$

The first follows from $H\perp I,F_a$. On $P$ the second is $\mathcal K(H)+H/3$, with the extra $1/3$ from the scalar line. Its scalar row and column vanish by the first identity. For the third use the weight-four mode pairing

$$
 (u_{-1}v,a_{-1}b)
 =(uv,ab)-(ub,va)+2(ua,vb)+(u,a)(v,b)+(u,b)(v,a).
$$

The product term vanishes after contraction. The next two terms give $52(u,Hv)$ and the metric terms add $2(u,Hv)$. In particular this holds when $u$ or $v$ has a scalar component.

Applying $L(1),L(2),L(4)$ to $\Phi(H)$ gives, respectively, $\tfrac32 D\sum H_{ab} ab$, $4\sum H_{ab}ab$ and $6\operatorname{tr}(H)\mathbf1$. All vanish. The remaining positive modes vanish by grading and $V_1=0$. Thus (5) and the rank in §2 make $\Phi/\sqrt{54}$ an isometry from $G$ onto $P_4$.

## 4. Weight three and the alternating ambiguity

Since $x_1 Dy=D(xy)+x_0 y$, the formula

$$
 2 x_1(Dy/2)=3D(xy)/2+w(x,y)
$$

proves the first column of (2). Self-adjointness gives the first row. Call the actual lower right block of $2x_1$ in this basis $T'_x$. From $x_0 x=D(x^2)/2$ and $[x_1,x_0]=(x^2)_0/2$ we obtain

$$
 T'_x W_x y=W_{x^2}y+W_x(xy).                                 \tag{6}
$$

Indeed, apply $2x_1$ to $x_0y-D(xy)/2$ and project away derivatives.

The proposed operator $T_x$ satisfies (6) as well. Here is the algebraic check. Write $C(a,b)=[L_a,L_b]$ and $\Gamma(a,b;c,d')=(ac,bd')-(ad',bc)$. For primary inputs, testing $L_x C(x,y)+C(x,y)L_x$ against $C(a,b)$ gives

$$
 \begin{aligned}
 -2\operatorname{tr}(L_x^2 L_y[L_a,L_b])
 &=104\big(\Gamma(x^2,y;a,b)+\Gamma(x,xy;a,b)\big).
 \end{aligned}
$$

This is (3) on $x,x,y,a,b$ minus the order with $a,b$ interchanged, multiplied by $-2$. The repeated $x$ removes the alternating ambiguity. Since $(C(u,v),C(a,b))_{\mathrm{HS}}=564\Gamma(u,v;a,b)$ and $104/564=26/141$, projection gives (6) with $T_x$. Adding $t j$ to $x$ contributes $3tW_x y$ on both sides, while $y=j$ gives zero.

Set $Z_x=T'_x-T_x$. The tensor

$$
 (Z_a W_b c,W_d f)
$$

is skew in $b,c$ and in $d,f$. Polarizing $Z_a W_a=0$ gives skewness in $a,b$. Self-adjointness interchanges the pairs and gives skewness in $a,d$ as well. These four transpositions generate all permutations. Thus the discrepancy is an alternating five-form.

**Lemma 3.** For every primary $x$, $(Z_x,T_x)_{\mathrm{HS}}=0$.

**Proof.** Extend $Z_x$ by zero to the whole skew square. Its matrix elements on wedges are the alternating tensor just obtained, divided by $282$. The operator $F_x\otimes I+I\otimes F_x$ changes one of the two wedge factors at a time. Each term in the trace against $Z_x$ therefore repeats a basis vector in the five-form, and vanishes. Compression preserves this pairing since $Z_x=\Pi_3 Z_x\Pi_3$. $\square$

It remains to compute the two norms. Their equality will force $Z_x=0$ by the positivity of the real form.

## 5. Two evaluations of a squared norm

### 5.1. The trace on states

Let $x\in P$ be a real unit vector, and let $\operatorname{tr}_i$ mean trace on $V_i$. The projection of $x_{-1}x$ onto the vacuum descendants of weight four is

$$
 \tfrac{3}{71}L(-4)\mathbf1+\tfrac{11}{852}L(-2)^2\mathbf1.
$$

The Virasoro relations give the Gram matrix $\left(\begin{smallmatrix}120&72\\72&384\end{smallmatrix}\right)$ and the pairing vector $(6,8)^t$ in that order. The orthogonal remainder has zero trace of its zero mode on $V_3$. This follows from the primary trace hypothesis and the translation identity $o(Da)=-\mathrm{wt}(a)o(a)$, except for descendants $L(-2)a$ of weight-two primaries. For these, the normal product with $\omega$ gives

$$
 \operatorname{tr}_3 o(L(-2)a)=5\operatorname{tr}_3 a_1+4\operatorname{tr}_2 a_1=0.
$$

In detail, the terms $a_2D,a_1 L(0),a_0 L(1)$ have traces $2\operatorname{tr}_3 a_1+2\operatorname{tr}_2 a_1$, $3\operatorname{tr}_3 a_1$, $2\operatorname{tr}_2 a_1$. Terms through the vacuum vanish by primarity.

The two vacuum descendants have zero modes $3L(0)$ and $L(0)^2+2L(0)+2\sum_{r>0}L(-r)L(r)$. Thus

$$
 \operatorname{tr}_3 o(x_{-1}x)=
 \tfrac{3}{71}(9\ell)+\tfrac{11}{852}(15\ell+8m+96)
 =12356544 .
$$

Alternatively, normal ordering gives

$$
 o(x_{-1}x)=\sum_{i\ge0}x_{-1-i}x_{3+i}+\sum_{i\ge0}x_{2-i}x_i .
$$

Use $[x_2,x_0]=(x^2)_1$, $x_2 B=0$, and the two terms $x_{-2}x_4$ through the vacuum, each of trace $\|Dx\|^2=4$. Since the scalar component of $x^2$ is $j/3$, the second evaluation gives

$$
 \operatorname{tr}_3 x_1^2=12356544-\ell/2-2m/3-8=1478400 .
$$

By the second trace and (4),

$$
 \|L_x\|_{\mathrm{HS}}^2=4620,\qquad
 \|W_x\|_{\mathrm{HS}}^2=\operatorname{tr}_2(L_{x^2}-L_x^2)=61008.
$$

The already determined blocks of (2) therefore leave

$$
 \|T'_x\|_{\mathrm{HS}}^2=4\cdot1478400-9\cdot4620-2\cdot61008=5750004 . \tag{7}
$$

### 5.2. The trace on matrices

Set $X=F_x$ and $\mathcal H=X\otimes I+I\otimes X$. Let $\operatorname{tr}_-$ denote the trace with the skew projector inserted. By the projector in §2 and $282\cdot26/141=52$,

$$
 52^2\|T_x\|_{\mathrm{HS}}^2
 =\operatorname{tr}_-\big((\mathcal K+I/3)\mathcal H
                          (\mathcal K+I/3)\mathcal H\big).
$$

Using $2\operatorname{tr}_-(U\otimes V)=\operatorname{tr}U\operatorname{tr}V-\operatorname{tr}(UV)$ gives

$$
 \begin{aligned}
 \operatorname{tr}_-\mathcal H^2&=(d-2)A,\\
 \operatorname{tr}_-\mathcal K\mathcal H^2&=-Ab,\\
 \operatorname{tr}_-\mathcal K\mathcal H\mathcal K\mathcal H&=A^2 b-Ab^2.
 \end{aligned}
$$

For the middle line the ordinary and flipped traces after halving are $A^2$ and $A^2+Ab$. In the last line the ordinary half-trace is $A^2b+Ab^2$. The subtraction from the flip consists of the sums, for $F_i=F_{e_i}$,

$$
 \sum_{i,k}\operatorname{tr}(F_i X F_k X F_i F_k),\qquad
 \sum_{i,k}\operatorname{tr}(F_i X F_k F_i F_k X).
$$

Each equals $Ab^2$ by cyclicity and $\mathcal K(F_k)=bF_k$. Thus

$$
 \|T_x\|_{\mathrm{HS}}^2
 =\frac{A}{52^2}\left(b(A-b)-\frac{2b}{3}+\frac{d-2}{9}\right)=5750004.
$$

By Lemma 3 and (7), $\|Z_x\|^2_{\mathrm{HS}}=0$. This proves (2) and the first line of (1) on primaries. The scalar input follows from $2j_1=L(0)$.

### 5.3. The alternating term

The vanishing of the discrepancy does **not** set the alternating fifth trace to zero. Let $\operatorname{Alt}$ denote signed averaging over all $5!$ permutations of the inputs $(x,y,z,u,v)$ and put

$$
 \mathcal A=\operatorname{Alt}(\mathbf1,x_3 y_2 z_1 u_0 v_{-1}\mathbf1).
$$

Alternate the pairing $(T_x W_y z,W_u v)$. On the state side all derivative corrections involve a symmetric pair. Moving $u_0$ to its adjoint $u_2$ gives the odd order $(v,u,x,y,z)$, hence the result is $-2\mathcal A$. On the matrix side the skew transpose contributes a minus sign and the eight terms contribute equally after alternation. The result is $-8\cdot141/(26\cdot564)$ times the alternating trace. Therefore

$$
 \operatorname{Alt}\operatorname{tr}(L_xL_yL_zL_uL_v)=26\mathcal A.
$$

This derives the coefficient in the normalization of [the sphere calculation](../Notes/Sphere.md#3-results) by an independent method, without using its value in the proof of (2).

## 6. Weight four by a symmetric contraction

Let $H,K\in G$. The input $x$ lies in $P$. In this section $W_{bc}$ means $W$ evaluated at the product $bc$ in $B$. The coefficient of $o(x)$ between the states represented by $H$ and $K$ reduces to two scalars

$$
 U=\operatorname{tr}(HKL_x),\qquad
 J=\sum_{a,b,c,d} H_{ab} K_{cd}\,(x,(bc)(ad)).
$$

**Lemma 4.** In the identification $P_3\simeq\mathcal L$ one has

$$
 b_2\Phi(K)=2\sum_{c,d} K_{cd} W_{bc}d
 \quad (b\in P).                                                \tag{8}
$$

**Proof.** The vector on the left belongs to $P_3$ since $[L(1),b_2]=0$ and $\Phi(K)$ is primary. Commute $b_2$ through $c_{-1}$. The commutator is $(b_0c)_1+2(bc)_0$. The derivative term in $b_0c$ contributes $-(bc)_0/2$, while skew symmetry identifies the primary part of $w(b,c)_1d$ with that of $d_1 w(b,c)$. By (2) this gives

$$
 b_2\Phi(K)=\tfrac12\sum_{c,d} K_{cd}(T_d W_b c+3W_{bc}d).
$$

Polarizing (6) gives

$$
 T_d W_b c+T_b W_d c=2W_{bd}c+W_b(dc)+W_d(bc).
$$

After summation against $K_{cd}$, the second term on the left vanishes by symmetry and the middle term on the right by (5). Since $W_d(bc)=-W_{bc}d$, the result follows. $\square$

**Proof of the second formula in (1).** Expand

$$
 x_1 a_{-1}b =a_{-1}(xb)+(xa)_{-1}b+(x_0 a)_0 b .
$$

Pair against $\Phi(K)$ and sum with $H_{ab}$. The first two terms contribute $54U$ each by (5). In the third the derivative contributes zero. Skew symmetry modulo derivatives, (8) and (4) give

$$
 \begin{aligned}
 -\sum_{a,b}H_{ab}(W_x a,b_2\Phi(K))
 &=-2J+2\sum_{a,b,c,d} H_{ab}K_{cd}(xd,a(bc))\\
 &=-2J+104U.
 \end{aligned}
$$

Thus the full pairing is $212U-2J$.

To evaluate $J$, contract the trace of $L_xL_aL_bL_cL_d$ with $H_{ab}K_{cd}$. By (5) the result is $52^2U$. In (3) the alternating term is killed by symmetry. Only the four metrics joining one index of $H$ to one of $K$ survive, giving $32U$. A tree with an end pair $ab$ or $cd$ vanishes. The remaining trees are as follows.

| Central input | Coefficients for that input | Value per tree |
|:--|:--|:--|
| $x$ | $4,-22$ | $J$ |
| $a$ or $d$ | $30,4$ | $52U$ |
| $b$ or $c$ | $4,-22$ | $52U$ |

For the last two rows use $\sum H_{ab}a(bd)=52Hd$ or its counterpart for $K$. Thus

$$
 52^2U=32U+2\cdot52(34-18)U-18J,\qquad J=-56U.
$$

Dividing the original pairing by the Gram factor $54$ yields

$$
 \frac{(x_1\Phi(H),\Phi(K))}{54}
 =6U=3(F_xH+HF_x,K)_{\mathrm{HS}}.
$$

This proves the second formula. $\square$

## 7. An energy test and its scope

Suppose $e^2=2e$. The corresponding Virasoro vectors $e$ and $\omega-e$ give commuting stress tensors. Set $c_e=2(e,e)$ and $t=c_e/12$, so that $x=e-tj$ lies in $P$. For the following application we use positive energy for both Virasoro actions, in particular $0\le e_1\le4I$ on $V_4$.

In weight three, the space primary for both actions is $\ker W_e^*$ inside $\mathcal L$. Indeed the images $e_0B$ and $(\omega-e)_0B$ together span $DB+w(e,B)$. Their common orthogonal complement is killed by both first positive modes. The second positive modes vanish by $V_1=0$, and the higher ones then vanish by the Virasoro relations. On this common primary space (2) gives the actual $e$-energy as $T_e/2$. Thus the energy moments on this space are the traces of powers of $T_e/2$ restricted to $\ker W_e^*$.

In weight four, let $A_e$ be the compression in (1) extended by the scalar term $2tI$. For $\|H\|_{\mathrm{HS}}=1$ in $G$ we have

$$
 0\le (H,A_eH)_{\mathrm{HS}}=6\operatorname{tr}(H^2 L_e)-4t\le4.
$$

Consequently

$$
 \frac{2t}{3}\ \le\ \operatorname{tr}(H^2L_e)\
       \le\ \frac{2+2t}{3}.
$$

For $0<c_e<24$ no such matrix can be supported entirely on the zero-energy or the energy-two eigenspace in $B$.

These formulas give specific matrix elements in an existing theory. They do not furnish the vertex operations on an arbitrary positive real algebra, nor do they force the existence of a proper stress with any specified spectrum. The relevant distinction for reconstruction is between identifying an operator from the multiplication and proving that its spectrum has a required property.

## References and verification

1. Y. Zhu, [*Modular invariance of characters of vertex operator algebras*](https://doi.org/10.1090/S0894-0347-96-00182-8). The character and primary trace inputs are isolated in §2.
2. A. Matsuo, [*Norton's trace formulae for the Griess algebra of a vertex operator algebra with larger symmetry*](https://arxiv.org/abs/math/0007169), especially (2.2), Corollary 4.1 and Remark 4.3. Our convention for the alternating form is fixed explicitly in §5.3.
3. [Two dimension bounds](../AxisMoments/RankIdentity.md) and [the fifth trace modulo alternation](../AxisMoments/FifthFromRanks.md). These project papers supply the algebraic input. Their exact checks are [the rank calculation](../AxisMoments/rank_identity.py) and [the fifth contraction](../AxisMoments/fifth_from_ranks.py).
4. [Verification of the mode computations and trace contractions](../Calculations/PhysicalAudit.md), §§2–7. The additional formulas for the full weight-four matrix, including descendants, in §§8–10 are separate proposals for further review. The conclusion here in weight four concerns the primary compression.

[Licenses and reuse](../../LICENSING.md)
