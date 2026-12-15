# A forbidden square and the actions in grades three and four

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. **[FirstHigh](FirstHigh.md) and [PhysicalAction](PhysicalAction.md) both pass under their respective VOA hypotheses.** The first rules out the displayed [$n=17$ control](ZeroReview.md#a-control-at-the-boundary) by its one state with $k=20$. The second gives the entire weight-three zero-mode matrix from the weight-two algebra. Its norm argument is independent of the five-point residue calculation. The further weight-four formulas for the primary compression also check out. I give a short direct calculation of the weight-three norm and a separate contraction check in weight four.

## 1. The first high label

I take the real Ising and tricritical setup, maximum on $Y$, and resulting formulas and support in [TriAudit](TriAudit.md), [CoupledRows](CoupledRows.md) and [ThresholdReview](ThresholdReview.md) as inputs. In particular the argument is in the failed-recognition branch with the discrete index and pruned transverse labels. The contradiction uses the unitary minimal-model list and fusion as well as the stationary square identity. Merely requiring the numerical rows in ZeroReview would not justify these steps.

Put $j=n+1$. On $A_{n+3}$ the smaller-root stress $R$ has energy
$$
\beta t=\frac{n+4}{4(n+1)}=\frac{(j+2)^2-1}{4j(j+1)}.
$$
This is $(2,1)$. Its square permits $(1,1)$ and $(3,1)$, with highest energies $0$ and $1+2/j$. At ambient weight two a descendant at level one would come from $V_1=0$. A level-two descendant can only be over the actual vacuum. Thus $b=u^2-2e$ has the three claimed possible energies. Here $pu=0$ implies $p u^2=0$ by vanishing $p$-translation, and the Ising square rule puts $b$ in $C$.

For a transverse label $a$, the bounds $-(5n+6)/7\le a\le n-2$ give $3\le j-a<2j+3$. The number $2j+3$ corresponds to $(3,1)$. The energy on $w$ is also at most $3/2$, since $ew=w/2$ and $\omega-e-R$ is a complementary stress. The modes of $s$ preserve $R$-energy. Thus $c(s,w)$ is orthogonal to $b$, including when that product vanishes. The $m_w$ term is orthogonal to $b$ by its $p$-energy $3/5$. Since $A_b$ preserves the $p$-energy on $X$, this proves $A_b y\in\mathbb R y$. The known expression for $c_y$ now gives $A_{b_0}y=0$ after subtracting $\lambda r$, with $\lambda=2t/c$.

The identity $a m_y=m_{A_a y}$ for $a\in C\cap\ker L_p$ is recorded in [MarkedCheck](MarkedCheck.md). Here is a direct mode check. Put $h=e+p$, $g=\omega-h$. We have $ha=gv=0$, $ga=2a$, $hv=2v$. Thus the modes of $a$ preserve $h$-energy, and those of $v$ preserve $g$-energy. For $i\ge0$, $a_i v$ has $h$-energy two. By skew symmetry it is a sum of translates of $v_{i+k}a$, each of which starts at $g$-energy two. Translation $D=L^g_{-1}+L^h_{-1}$ only raises or preserves the $g$-energy. This would require total energy at least four, whereas $a_i v$ has weight at most three. Hence $[a_1,v_1]=0$, giving the identity on $y$.

Consequently $R b_0=\beta r b_0$. The subtraction really is the orthogonal projection away from $\langle p,r,m_y\rangle$, since $b$ is in the $p$-vacuum and each removed direction other than $r$ has positive $p$-energy. That space is $R$-invariant by the displayed products in CoupledRows. Self-adjointness therefore retains the same spectral restriction on $b_0$. Comparing the two norms as in FirstHigh gives $rb_0=0$ since $2\beta<1<1+2/j$. No simultaneous diagonalization of $R$ and $r$ is required.

Now $[L_b,L_r]=0$ by the zero $r$-energy of $b_0$. For each $u$ on this sphere, $A_bu$ remains in the same $A_{n+3}$. Hence a maximum restricted to that sphere is stationary on the full unit sphere in $X$. Pairing $b^2=(4/3)\|b\|^2 b$ with $r$ gives $(4/3)\|b\|^2=2\lambda$ since $(b,r)=t>0$. In particular $b_0/\lambda$ squares to twice itself and has the following charges, recomputed over the rationals.

| $n$ | $t$ | $\lambda$ | $c'=3/\lambda-c$ | $6/(1-c')$ |
|---|---|---|---|---|
| 13 | $17/16$ | $5/4$ | $7/10$ | $20$ |
| 17 | $63/64$ | $95/84$ | $693/760$ | $4560/67$ |
| 18 | $33/34$ | $10/9$ | $81/85$ | $255/2$ |
| 19 | $23/24$ | $35/32$ | $104/105$ | $630$ |

The last column must be $m(m+1)$ when $0<c'<1$. The entries at 17 and 18 are nonintegral and $600<630<650$ lies between consecutive products. The row at 13 is a consistency check. The argument excludes every positive multiplicity of $A_{n+3}$ at 17 through 19. It leaves open other supports, in particular those at 17 with $P_{20}=0$.

## 2. Identification and the alternating ambiguity

Use the hypotheses in PhysicalAction including positivity on the compact real form, $\|\mathbf1\|=1$, and the usual character through grade four. Let $Q=V_3\ominus DB$ and let $\pi_Q$ be its projection. On $B$, $D^*D=4I$ and $L_1 x_0y=2xy$. Thus $y\mapsto Dy/2$ is an isometry, and $w(x,y)=\pi_Qx_0y$. The commutator in [BabySquare](../AxisMoments/BabySquare.md#the-square-rule) gives the stated Gram on $w$. No Ising vector enters that mode calculation. On skew matrices the Hilbert–Schmidt metric gives
$$
 W_x y=\sqrt{282}\,\Pi(x\wedge y),\qquad
 x\wedge y=(xy^t-yx^t)/\sqrt2.
$$
In particular these two sets have the same Gram. Their rank $21\,296\,876$ fills $Q$. The unit $j=\omega/2$ gives $w(j,y)=0$. The map $W_x y\mapsto w(x,y)$ is fixed once for all inputs.

Acting on the first summand gives $2x_1(Dy/2)=3D(xy)/2+w(x,y)$, and the upper right block follows by adjunction. For the physical lower block,
$$
 2\pi_Q x_1 w(x,y)
 =2w(x,xy)+w(x^2,y)-w(x,xy).
$$
Indeed $[x_1,x_0]=(x_0x)_1+(x^2)_0=(x^2)_0/2$. The abstract transport satisfies the same repeated-input formula. The extension from a primary $x$ to $x+t j$ contributes $3t W_x y$ to both sides.

For their difference $Z_a$, the tensor $(Z_a W_b c,W_d f)$ changes sign under $(b,c),(d,f),(a,b)$ and, by self-adjointness and pair exchange, $(a,d)$. Hence it is a five-form. For a primary $a$ extend $Z_a$ by zero on $\mathcal L^\perp$ in $\wedge^2 P$. Its matrix elements are the five-form divided by $282$. In a wedge basis the anticommutator with $F_a$ changes only one slot. Every trace term against the extended $Z_a$ therefore repeats a basis vector. This proves $\langle Z_a,T_a\rangle_{\rm HS}=0$ with no assumption about the value of any alternating fifth trace.

## 3. The physical trace

For a unit primary $x$ I obtain Gram matrix $\left(\begin{smallmatrix}120&72\\72&384\end{smallmatrix}\right)$ and pairing vector $(6,8)^t$ for the vacuum projection of $x_{-1}x$, hence coefficients $3/71,11/852$. For clarity, write $\operatorname{tr}_i$ for the trace on $V_i$. Zero modes of translates are scalar multiples of the original zero modes. For a primary $a$ of weight two the normal product gives
$$
\begin{aligned}
 \operatorname{tr}_2 o(L_{-2}a)&=4\operatorname{tr}_2 a_1,\\
 \operatorname{tr}_3 o(L_{-2}a)&=5\operatorname{tr}_3 a_1+4\operatorname{tr}_2 a_1.
\end{aligned}
$$
For example, on grade three the terms $a_2 L_{-1},a_1L_0,a_0 L_1$ have traces $2\operatorname{tr}_3a_1+2\operatorname{tr}_2a_1$, $3\operatorname{tr}_3a_1$, $2\operatorname{tr}_2a_1$. The terms through the vacuum vanish by primarity and those through grade one vanish by hypothesis. This checks the needed descendant vanishing using the stated low primary traces.

With $m=196884$, $\ell=21493760$, I obtain

| State | Trace of zero mode on $V_2$ | Trace of zero mode on $V_3$ |
|---|---|---|
| $L_{-4}\mathbf1$ | $6m$ | $9\ell$ |
| $L_{-2}^2\mathbf1$ | $8m+24$ | $15\ell+8m+96$ |
| $x_{-1}x$ | $70\,250$ | $12\,356\,544$ |

In normal order $[x_2,x_0]=(x^2)_1$. On $V_3$ the $x_0x_2$ trace is the $V_2$ trace of $x_2x_0$, namely $m/3$. The two terms $x_{-2}x_4$ each contribute four and both $x_{-1}x_3$ vanish. On $V_2$ the latter pair instead contributes two in total. Thus
$$
\begin{aligned}
\operatorname{tr}_2 x_1^2&=70250-m/3-2=4620,\\
\operatorname{tr}_3 x_1^2&=12356544-\ell/2-2m/3-8=1478400.
\end{aligned}
$$
The Gram gives $\|W_x\|^2_{\rm HS}=m/3-4620=61008$. Subtracting the two rectangular blocks and the derivative block gives $4\cdot1478400-2\cdot61008-9\cdot4620=5750004$ for the squared norm of the physical lower block.

## 4. The abstract norm by hand

Here is a separate verification of the sole transport moment needed from [GlobalSeven](GlobalSeven.md). Put
$$
 d=196883,\quad A=13858/3,\quad b=899,\quad
 X=F_x,\quad H=X\otimes I+I\otimes X,\quad K=\sum_i F_i\otimes F_i,
$$
where $F_i=F_{e_i}$ in a primary orthonormal basis. The first three mixed trace laws and symmetry of the cubic give
$$
 \sum_i F_i^2=A I,\qquad \sum_i F_i X F_i=b X,\qquad
 \operatorname{tr}(X^2)=A.
$$
For the middle identity each matrix element between $y,z$ is $\operatorname{tr}(F_y X F_z)$. On the skew square $\Pi=(K+I/3)/282$. Hence
$$
 52^2\|T_x\|^2_{\rm HS}=\operatorname{tr}_-\big((K+I/3)H(K+I/3)H\big).
$$
Here $\operatorname{tr}_-(U\otimes V)=(\operatorname{tr}U\operatorname{tr}V-\operatorname{tr}(UV))/2$ denotes trace with the skew projector inserted. Expanding gives
$$
 \operatorname{tr}_-H^2=(d-2)A,\qquad
 \operatorname{tr}_-KH^2=-Ab,\qquad
 \operatorname{tr}_-KHKH=A^2b-Ab^2 .
$$
In the second equality the ordinary trace contributes $A^2$ after halving and the flip trace contributes $A^2+Ab$. In the third, the ordinary trace contributes $A^2b+Ab^2$. The two subtractions after combining equal terms are
$$
 \sum_{i,k}\operatorname{tr}(F_i X F_k X F_i F_k),\qquad
 \sum_{i,k}\operatorname{tr}(F_i X F_k F_i F_k X).
$$
Each is $Ab^2$ by cyclicity and $\sum_i F_i F_k F_i=bF_k$. The result is
$$
\frac{A}{52^2}\left(b(A-b)-\frac{2b}{3}+\frac{d-2}{9}\right)=5750004 .
$$
I also checked the exact rational values against the direct two-letter calculation in [global_seven.py](global_seven.py). The two squared norms agree, so the orthogonal difference has norm zero. The positive metric is essential here. The scalar extension works since $2j_1=L_0$ is $3I$ on $V_3$.

For a stress $e$, set $f=\omega-e$. The two translation images $e_0 B,f_0 B$ together span $DB+w(e,B)$ by addition and projection. Their common orthogonal complement corresponds to $\ker W_e^*$ in $\mathcal L$. Its vectors are killed by $L_1^e,L_1^f$ and also by both second positive modes since $V_1=0$. The third vanish by the Virasoro commutator or orthogonality to $De,Df$. Higher modes vanish by grading. The $T_e/2$ interpretation applies to this joint primary space. The entire lower block is a compression and the off-diagonal terms matter away from this kernel.

## 5. Dependency check and comparison with Sphere

The hypotheses can be kept low. The vanishing first trace and the grade-two calculation in §3 give $\operatorname{tr}F_x=0$ and $\operatorname{tr}F_x^2=4620-2/3$ for unit primary $x$. The correction is from the two off-diagonal scalar entries. Polarize and apply [RankIdentity](../AxisMoments/RankIdentity.md) using the character dimensions through grade four and its two mode Gram bounds. This gives the next two mixed laws and the commutator rank. [FifthFromRanks](../AxisMoments/FifthFromRanks.md) then gives the repeated fifth law used in [SelectionPI](SelectionPI.md). None of these steps uses the alternating trace multiplier, the action on $Q$ being determined, or a physical interpretation of the moments in GlobalSeven.

[Sphere](../Notes/Sphere.md) already determines the alternating coefficient $26$ and the five-point function. [Orbifold-next](../Notes/Orbifold-next.md#weight-three) identifies $w(x,y)_2|_B=[L_x,L_y]$ and spanning in grade three. Together with the transport identity they also give a second proof of the block formula, since the only possible difference is already alternating. The explicit compression and its proof by positive norm comparison are the additions here. I found no such block formula in those earlier notes.

For the sign check let $\mathcal A$ denote normalized alternation of the vacuum coefficient with modes $(3,2,1,0,-1)$ in input order $x,y,z,u,v$. In the physical pairing derivative corrections have a symmetric pair, and the surviving word is $v_3u_2x_1y_0z$. Its permutation has seven inversions. Thus the doubled action gives $-2\mathcal A$. The abstract pairing has a minus sign from the skew transpose and gives
$$
 -\frac{8\cdot141}{26\cdot564}\operatorname{Alt}\operatorname{tr}(L_xL_yL_zL_uL_v)
 =-\frac1{13}\operatorname{Alt}\operatorname{tr}(L_xL_yL_zL_uL_v).
$$
This proves the multiplier $26$ independently by the norm route. Conversely, taking that multiplier from Sphere suffices to kill the five-form without the norm calculation. These are alternative arguments for the same equality. Neither gives a VOA realization of an arbitrary positive algebra.

## 6. Weight-four modes

I checked the extension in [FourthAction](FourthAction.md). I use $V,V_0$ below for its $J,V$ respectively.

Use $G$ for the upper channel of symmetric primary tensors in the kernel of multiplication. Write $H,K\in G$ and extend their matrices by zero on $j$. In this section $K$ is an input tensor. The operator on symmetric tensors is
$$
 K_B(H)=\sum_{a,b}H_{ab}L_aL_b=52H,\qquad
 \Phi(H)=\sum_{a,b}H_{ab}a_{-1}b.
$$
The indices run through an orthonormal basis of $P$. The [weight-four Gram calculation](../Notes/Orbifold-next.md#weight-four) gives
$$
 (a_{-1}b,\Phi(K))=54(a,K b)
$$
even for $a,b\in B$. In fact the product term against $\sum K_{cd}cd$ vanishes, the two crossed terms combine to $(a,K_B(K)b)$, and the two metric terms give $2(a,Kb)$. This extension to $B$ is needed when an input has the form $xa$.

First, $b_2\Phi(K)$ is in $Q$, since $[L_1,b_2]=0$ and $\Phi(K)$ is primary. Commuting $b_2$ past $c_{-1}$ gives $(b_0c)_1+2(bc)_0$. The derivative in $b_0c$ subtracts $(bc)_0/2$, and $\pi_Q w(b,c)_1 d=\pi_Q d_1 w(b,c)$ by skew symmetry. Thus under the weight-three isometry
$$
 b_2\Phi(K)=\tfrac12\sum_{c,d}K_{cd}\big(T_d W_b c+3 W_{bc}d\big).
$$
Polarized transport reads
$$
 T_d W_b c+T_b W_d c=2 W_{bd}c+W_b(dc)+W_d(bc).
$$
After contraction against $K$, the second term on the left vanishes by symmetry, the middle on the right by the product kernel, and the two remaining terms on the right combine by skewness. Hence
$$
 b_2\Phi(K)=2\sum_{c,d} K_{cd}W_{bc}d.
$$

Now put
$$
 U=\operatorname{tr}(HKL_x),\qquad V=\sum_{a,b,c,d}H_{ab}K_{cd}(x,(bc)(ad)).
$$
Expanding $x_1a_{-1}b$ gives $a_{-1}(xb)+(xa)_{-1}b+(x_0a)_0 b$. The first two terms each give $54U$ in the pairing. In the third term the derivative in $x_0a$ contributes zero. Skew symmetry against the primary $\Phi(K)$ gives $-(w(x,a),b_2\Phi(K))$. Its contraction is
$$
 -2V+2\sum_{a,b,c,d} H_{ab}K_{cd}(xd,a(bc))=-2V+104U,
$$
since $\sum_{a,b}H_{ab}a(bc)=52Hc$. This proves $(x_1\Phi(H),\Phi(K))=212U-2V$.

## 7. The coefficient in the primary compression

**Direct proof without a graph computation.** Take primary $x$ and contract
$$
 \sum_{a,b,c,d} H_{ab}K_{cd}\operatorname{tr}(L_xL_aL_bL_cL_d).
$$
The left side is $52^2 U$ by the two adjacent eigenvalue contractions. Use the [full fifth formula](../Notes/Sphere.md#3-results) modulo alternation. It is enough to have the [repeated fifth law](../AxisMoments/FifthFromRanks.md) converted to full products, since $H$ is symmetric. In full-product coordinates the three tree coefficients in cyclic order are $30,4,-22$ for $[12|3|45],[14|3|25],[15|3|24]$ respectively. The ten metric times cubic coefficients are all $8$.

Only the four metrics joining one index of $H$ to one of $K$ survive, giving $32U$. A tree vanishes if either end is $ab$ or $cd$. For central $x$ the two surviving trees give the same $V$. For central $a$, every surviving tree reduces to $52U$ by $\sum H_{ab}a(bd)=52Hd$, and likewise for the other three centers. The complete list is

| Center | Surviving coefficients | Value per surviving tree |
|---|---|---|
| $x$ | $4,-22$ | $V$ |
| $a,d$ | $30,4$ | $52U$ |
| $b,c$ | $4,-22$ | $52U$ |

Consequently
$$
 52^2U=32U+2\cdot52(34-18)U-18V,
 \qquad \boxed{V=-56U}.
$$
This identity involves only the table and its trace consequences. No alternating coefficient or extra modular trace is needed.

**Independent arithmetic check.**

I checked the projector and contractions of [fourth_action.py](fourth_action.py) and also ran its three sums with the separate cycle reducer in [independent_hexagon.py](../AxisMoments/independent_hexagon.py) in place of the default reducer. Here are details for reproducing the calculation. Use $D_i=\sqrt3 F_i$, $\mathcal K=\sum_i D_i\otimes D_i$. The eigenvalues on the product kernel are $155,-7$, and the eigenvalues on $I_P$ and the slice space are $13858,2697$. Thus the projector on $G$ is
$$
 \Pi_G=\frac{(\mathcal K+7I)\operatorname{Sym}}{162}
 -\frac{13865}{162d}|I_P\rangle\langle I_P|
 -\frac{2704}{162\cdot13858}\sum_i |D_i\rangle\langle D_i|.
$$
The symmetrizer averages the two orders. For primary $x$, let $V_0$ use only primary intermediate products. Its contraction is a three-vertex tree with pairs $bc,ad$ and central leaf $x$, while $U$ has one cubic vertex and one metric. The powers of $3$ removed after contraction are respectively $1,2,3$ for the three pairings $UU,UV_0,V_0V_0$. With each of $H,K$ summed over an orthonormal basis of $G$, and $x$ averaged over a primary orthonormal basis, both reductions give
$$
 \frac{1076279204}{369},\qquad
 -\frac{182967464680}{1107},\qquad
 \frac{31104468995600}{3321}.
$$
This is an average over the basis of $x$. Its use only requires vanishing of a sum of squares. The last two values are the first multiplied by $-170/3$ and $(-170/3)^2$. Thus $V_0=-(170/3)U$ for all inputs by positivity and trilinearity. Restoring the scalar in either intermediate product adds $U/3$ each, since $\omega/\sqrt{12}$ acts by $1/\sqrt3$. Both scalar intermediates together give zero for primary $x$. Consequently $V=-56U$.

The matrix coefficient is now $324U$. Dividing by the Gram factor $54$ gives $6U$, exactly the pairing of $3\Pi_G(F_xH+HF_x)$ with $K$. This is the compression on weight-four primaries for primary $x$. At $x=j$ the full contraction instead gives $V=52U$, hence $108U$ before division and the required $j_1=2I$ afterwards. This scalar test also checks the sign on the zero product. The compression by itself does not describe the action on all descendants.

## 8. Extension to the full weight-four matrix

The descendants can be supplied by Virasoro commutators. The following is an additional calculation for review. Identify $Q$ with the skew commutator space via §2. Take the four orthogonal coordinate maps
$$
 R(a)=D^2a,\qquad S(z)=Dz,\qquad
 C(a)=L_{-2}a-\frac3{10}D^2a,\qquad \Phi(H),
 \quad a\in B,\ z\in Q,\ H\in G .
$$
Both copies of $B$ include the stress line. The Gram of the combined map is
$$
 \operatorname{diag}(40I,6I,M,54I),\qquad
 M=\frac{82}{5}I+\omega\omega^t.
$$
Indeed $L_1 D^2a=10Da$, $L_2D^2a=12a$, $L_1C(a)=0$, $L_2 C(a)=Ma$. The extra rank-one term comes from $L_{-2}L_2a=(a,\omega)\omega$. The four dimensions add to $864\,299\,970$.

For primary $x$ put $A_x H=3\Pi_G(F_x H+H F_x)$, $N_x H=Hx$, and
$$
 B_xH=x_2\Phi(H)=\sqrt{564}\,\Pi_3[L_x,H].
$$
Here $\Pi_3$ projects skew matrices in $B$ to $\mathcal L$ and ignores the scalar row and column. The last identity follows from §6 since $\sum H_{ab}((xa)b^t-b(xa)^t)=[L_x,H]$, where in this outer-product notation $xa$ denotes the product in $B$.

The matrix of **pairings** with $x_1$, before normalizing these maps, is
$$
\begin{pmatrix}
 80L_x &12W_x^*&0&0\\
 12W_x&4T_x&(12/5)W_x&B_x\\
 0&(12/5)W_x^*&(104/5)L_x+2(x\omega^t+\omega x^t)&108N_x\\
 0&B_x^*&108N_x^*&54A_x
\end{pmatrix}.
$$
To get an orthonormal operator matrix multiply on both sides by the inverse square root of the Gram. Add $2t I$ in those normalized coordinates for $x+t j$.

For verification use $[L_m,x_i]=(m+1-i)x_{m+i}$ and
$$
\begin{aligned}
 x_1D^2 a &=2D^2(xa)+2D w(x,a),\\
 L_1x_1Dz &= D x_2z+8x_1 z,\\
 x_2 C(a)&=(12/5)w(x,a),\\
 x_3 C(a)&=(11/5)xa+(x,a)\omega .
\end{aligned}
$$
The first line gives the whole first column. Project the second line to $Q$ and use §2 for the $S,S$ block. The third line gives $S^*x_1 C$ and $L_1^2 x_1 C=0$. Thus $C^*x_1 C=L_2 x_1 C=2x_3 C+L_x M$, giving its displayed diagonal block. For the last column $L_1 x_1\Phi=x_2\Phi\in Q$, so $L_1^2 x_1\Phi=0$ and $C^*x_1\Phi=L_2x_1\Phi=2x_3\Phi=108N_x$ by the weight-four Gram. The last diagonal block is §7.

## 9. A stronger positive-energy test

For $e$ a stress let $t=c/12$, $x=e-tj$ and $A_e=A_x+2tI$. On a unit $H\in G$, $(H,A_eH)=6\operatorname{tr}(H^2 L_e)-4t$. The bound $0\le e_1\le4I$ gives exactly [FourthAction §4](FourthAction.md#4-a-test-with-positive-energies).

The last column in §8 gives more. Put $\mathcal J=\Phi/\sqrt{54}$. Since $Hx\perp\omega$, $M^{-1}Hx=(5/82)Hx$. Thus
$$
 e_1\mathcal J(H)-\mathcal J(A_e H)
 =\frac{1}{\sqrt{54}}\left(\frac16 D B_xH+\frac{270}{41} C(Hx)\right).
$$
Taking the squared norm and using $e_1^2\le4e_1$ gives, for arbitrary $H\in G$,
$$
 \boxed{\quad
 \frac{47}{27}\|\Pi_3[L_e,H]\|^2_{\rm HS}
 +\frac{540}{41}\|He\|^2
 \le 4(H,A_eH)-\|A_eH\|^2 .
 \quad}
$$
For example, an eigenvector of $A_e$ at either endpoint must kill $e$ and have vanishing projected commutator. This condition uses the actual modes of a positive VOA. Whether it strengthens any existing exclusion remains open.

## 10. A check on all the blocks together

For this check alone, take the same low primary trace vanishing also on grade four, which follows from the same modularity argument. Put $n=\dim V_4=864299970$, $m=\dim V_2$, $\ell=\dim V_3$. On unit primary $x$, the vacuum projection of §3 gives
$$
 \operatorname{tr}_4 o(x_{-1}x)
 =\frac3{71}(12n)+\frac{11}{852}(24n+12\ell+48m+264)=709499898.
$$
Indeed $\operatorname{tr}_4 L_{-j} L_j$ for $j=1,2,3,4$ is respectively $6\ell+4m,20m+12,0,120$ by cyclicity through the lower grades. In the nonvacuum descendants the $L_{-2}a$ trace still vanishes. Commuting the single Virasoro mode through the normal product reduces it to traces of $a_1$ on lower or equal grades and vacuum pairings against $a$. For the second evaluation, $x_2x_0+x_0x_2$ has trace $2n/3+\ell+2m/3$. Each $x_{-1}x_3$ has trace $5m/3+1$ by commuting $x_3$ and $x_{-1}$ on $V_2$, while each $x_{-3}x_5$ contributes $\|D^2x/2\|^2=10$. The remaining terms outside $x_1^2$ factor through grade one. Hence
$$
 \operatorname{tr}_4 x_1^2=709499898-(2n/3+\ell+4m+22)=111018600 .
$$

For the matrix check fix a unit $H\in G$. Summing over an orthonormal basis of $x$ in $P$ gives
$$
 \sum_x\|B_xH\|^2=122688 .
$$
To see this, divide the sum by four and apply the $W$ Gram to obtain the two contractions against $H_{ab}H_{cd}$ of
$$
 \sum_x((xa)(xc),bd),\qquad \sum_x((xa)d,b(xc)).
$$
The first is the full third trace of $L_a L_{bd} L_c$ with the scalar basis vector removed. Its contracted value is $(900-1/3)52+1240$, using $bd$'s stress component. The second is the full fourth trace of $L_a L_d L_b L_c$ with the scalar basis vector removed. Its contracted value is $(332-1/3)52+104$. The difference is $30672$, as required.

Finally average the squared norm of the normalized matrix of §8 over the same basis of $x$. Put $\rho=\dim G/d$. The diagonal blocks $R,S,C,\Phi$ contribute respectively
$$
 4\cdot4620,\qquad \frac49\cdot5750004,\qquad
 \left(\frac{52}{41}\right)^2\frac{13858}3+
 \frac{2(104/5+12)^2}{3(82/5)(142/5)},\qquad
 36\cdot\frac{1076279204}{369}.
$$
The two orders together for each rectangular block $SR,SC,C\Phi,S\Phi$ contribute
$$
 \frac{2\cdot12^2}{40\cdot6}\,61008,\qquad
 \frac{2(12/5)^2}{6(82/5)}\,61008,\qquad
 \frac{1080}{41}\rho,\qquad
 \frac{2\cdot122688}{324}\rho .
$$
I summed these eight numbers with exact rational arithmetic and got $111018600$, agreeing with the mode trace. This scalar check is independent of the derivation of the blocks. It would not, by itself, check the signs of the rectangular entries.
