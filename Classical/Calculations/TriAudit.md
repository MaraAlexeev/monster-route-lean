# Reversing the tricritical construction and a stronger one-line test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review of [Tricritical](Tricritical.md), 15 December. I find the proposed reversal correct under its stated VOA hypotheses. The norm argument admits a shorter check with a single commutator. I also obtain the following **conditional strengthening** of [PeakPairs](PeakPairs.md), subject to the earlier project arguments cited below, especially the fifth trace in [MarkedCheck](MarkedCheck.md).

**Given one real stress of charge $7/10$, form the 1,938-dimensional cubic of §3. Any unit vector of absolute cubic value strictly greater than $2/\sqrt3$ suffices for Moonshine, hence for a perpendicular Ising pair.** The earlier threshold was $17\sqrt{10}/45$. I have no proof that the extra inequality is automatic. The improvement comes from the Kac labels of a complementary stress at a stationary point and a parity forced by the original pair of signs.

## 1. The norm calculation

Use the notation of Tricritical. Substituting $c=7/10$ into the five moments of [TwoEnergies](TwoEnergies.md) gives the stated six multiplicities. For clarity, the six sums of powers on $p^\perp$ are obtained by weighting the row
$$
(51054,91392,47634,4864,1938,1)
$$
at $(0,3/80,1/10,7/16,3/5,3/2)$. The zeroth sum is 196883. In comparing with $L$ one restores the complementary line at zero, and no other term. The distinct nodes make the solution unique. Every eigenvector here is highest by grading, missing weight one and orthogonality. The tricritical simple current is the label $(3,1)$ in the $m=4$ convention. Its self-product has just the vacuum channel. For why fusion applies to this restriction, see [TriangleSpectra](../AxisMoments/TriangleSpectra.md#virasoro-fusion-on-the-transverse-space).

For a unit $x$ on the last line put $u=x^2=P+b$, $P=2hp/c$. Thus $P$ has energy two and $b$ energy zero. Write $A=\|P\|^2=45/7$, $B=\|b\|^2$, $N=A+B$. The two next vectors are $w=x_0x=Tu/2$ and $z=x_{-1}x$. Zero $p$-translation of $b$ and zero complementary translation of $p$ give $w$ the two orthogonal parts $TP/2,Tb/2$ with energies three and zero and squared lengths $A,B$. Here $T^*T=4$ on ambient weight two. Also
$$
[x_3,x_{-1}]=2u_1+I,\qquad \|z\|^2=2N+2 .
$$
One of the two units in this norm comes from the commutator, the other from $x_3x=\mathbf1$.

I get the same even polynomial as the draft. The two mode sums have terms $\binom{1+k}j(x_jDx)_{3-j}$ and $h\binom{1+k}j(x_jx)_{2-j}$, ending at four and three. The leading coefficient is $2h/24$ by $x_4^*\mathbf1=Tx$ and $(Tx,Dx)=2h$. Taking the indicated difference on an even quartic multiplies this coefficient by 12. The three evaluations, including the $-h$ from $z_{-2}$, give $M=4h(N+1)$.

**Shorter independent derivation.** Use $L_i=L_i^p$, $D=L_{-1}$ and $H=L_0$. The primary commutators give
$$
 (H-2h)z=(Dx)_0x=[D,x_0]x,\qquad L_1z=Hw.
$$
Pair the first identity with $z$. The term $(z,Dw)$ is $(Hw,w)=3A$. The other term is
$$
 (z,x_0Dx)=(x,[x_3,x_0]Dx)
 =\tfrac32(x,u_2Dx)=3A .
$$
Indeed $x_3Dx=0$ by missing weight one. The commutator is $\tfrac32u_2$ by skew symmetry. The $b$ part of $u_2$ commutes with $D$ and kills $x$, and $P_2Dx=(2h/c)2h x=2A x$. Hence $(z,Hz)=2h\|z\|^2$, as needed.

The vacuum channel at ambient grade four has only energies $0,2,4$. A level-three output would need ambient grade one at the top, and level one over a vacuum top vanishes. Directly $L_jz=(H+(j-1)h)x_{j-1}x$ for $j>0$. In particular $L_2z=(H+h)u$ and $L_4z=3h\mathbf1$. The zero-energy component of $L_2z$ is $hb$, so the energy-two component of $z$ is $(2h/c)L_{-2}b$ of squared norm $AB$. The two level-four vectors over the actual vacuum have Gram entries $5c,3c,c(8+c)/2$ and pairings $3h,h(2+h)$ as stated. The determinant is $c^2(22+5c)/2>0$ and the squared projection is $66/7$. Thus
$$
 (2A-4h)B=4h(A+1)-264/7=48/7,
$$
giving $B=1$.

## 2. Equality, parity and inverse

On $C=\ker H\cap V_2$, the products remain in $C$ by zero translation. Thus $(b,v^2)=(x^2,v^2)\ge\|xv\|^2$. For $j'=(\omega-p)/2$ we have $(b,j')=(2-h)/2=1/4$. Cauchy–Schwarz with $b,j'$ for this semidefinite form forces $(b^2,b)\ge4$. The cubic upper bound gives equality and stationarity on the **full** unit sphere gives $b^2=4b$. Hence $e=b/2$ is Ising. The one-dimensionality of the $3/2$ eigenspace and $(x,bx)=1$ give $ex=x/2$.

The ambient simple-current switch is valid also on descendants. The remaining stress $\omega-e-p$ kills $x$ in energies and translation, so its zero-energy operator commutes with every $x_i$. The two small weights change modulo one by a half on switched labels, by zero on fixed labels. Every nonzero simultaneous state has a nonzero $x$ coefficient by weak associativity and $x_3x=\mathbf1$. Total weight changes integrally. The two parity rules therefore agree everywhere.

The inverse also works directly via [BabyMoments](../AxisMoments/BabyMoments.md), equation (3). For $c_s=s^2-2e$ on a unit Ising half-energy vector $s$ of peak value $\lambda=45/7$, stationarity gives $c_s s=\lambda s$ and $c_s^2=(4\lambda/3)c_s$. Then $p=7c_s/30$ has charge $7/10$ and $ps=3s/2$. The moment count recovers exactly this line, and subtracting $30p/7$ recovers $2e$. There is no uniqueness claim about other Ising vectors perpendicular to $p$.

## 3. The complementary stress

Now write $v=x$, $X=\ker(L_e-1/2)$ on weight two, and $Y=\ker(L_p-1/10)\cap X$. Use the one-line version of [PeakPairs](PeakPairs.md#one-peak-line-already-suffices-to-set-up-the-test). Put $c(i,j)=ij-2(i,j)e$, $c_i=c(i,i)$ on $X$, $\mu=3/7$, $m_i=c(v,i)$ on $Y$. Define the symmetric cubic by
$$
 (T_i j,k)=\mu^{-1}(m_i,c(j,k)),\qquad b(i)=(i,T_i i).
$$
Here $T_i$ denotes a symmetric matrix. By [BabyMoments](../AxisMoments/BabyMoments.md#the-ceiling-and-the-angles), $\dim Y=1938$ and $\mathbb Rv+Y$ is the fixed part on $X$ of $\tau_{(e+5p+\sqrt7v)/8}$. This involution and $\tau_e$ generate a Klein four $K$ fixing $e,v,p$ and $Y$ pointwise.

Maximize $b$ at a unit $y$, so $T_y y=B y$ with $B>2/\sqrt3$ under the new test. In this section $B$ is the cubic value. Write $D=4+15B^2$. I use the following facts from PeakPairs. They can be checked by polarizing $\|c_y\|^2=3/7+(27/14)\|T_y y\|^2$ on the unit sphere of $Y$, and applying the stationary square identity.
* With $c_y=(2/7)p+B m_y+d$, the stress $r=14d/D$ is perpendicular to $e,p$, has charge $196/(5D)$ and acts by $7/5$ on $y$ and zero on $v$. Indeed the stationary combination $y-Bv/2$ gives the stress $p+r$. The $v$ coefficient in its action is supplied by $p$, since $(d,v^2)=0$ and $d$ commutes with the $p$-action.
* For $w\perp y$ in $Y$ with $T_yw=z w$,
$$
 rw=h_z w,\qquad h_z=(18z^2+3Bz+8/5)/D .
$$
* At a positive root of $6t^2-9Bt/2+1=0$ the unit vector $s=(tv+y)/\sqrt{1+t^2}$ is stationary for the Ising quartic on $X$, with
$$
 F=3+\frac{2(6t^2-1)^2}{21t^2(1+t^2)},\quad
 c_s w=\frac{1+3t^2+9z^2+(6t+9B/2)z}{7(1+t^2)}w.
$$
For the last two formulas, the transverse action of $c_y$ compressed to $Y$ is $(1/7)I+(9/14)(2T_y^2+B T_y)$. No $v$ component occurs on $w$ by the cubic stationary equation, and $K$ excludes the rest of $X$.

**New step.** The stress $p+r$ has energy $3/2$ on both $v,y$. Thus $e+p+r$ has energy two on $s,e$ and also $c_s$, since its energy-two space is a subalgebra. By stationarity $f=3c_s/(2F)$ is a stress of charge $9/(2F)$ with $ef=0$. Consequently
$$
 R=p+r-f
$$
is itself a stress, fixed by $K$, with $eR=0$.

Take the smaller positive root $t$, so $t^2<1/6$, and set
$$
 n=3(1+8t^2)/(1-6t^2),\qquad L=\sqrt{6(n-3)(n+4)}.
$$
Then $t=(n-3)/L$, $B=(8n+4)/(3L)$ and $D=392(n-1)(n+2)/(3L^2)$. Substitution gives
$$
 F=3(n^2-1)/(n^2-9),\qquad
 2(R,R)=7/10+196/(5D)-9/(2F)=1-6/((n+1)(n+2)).
$$
The unitary central charge list forces integral $n>3$. The peak ceiling $F\le45/7$ gives $n\ge4$. Since $B^2=32/27+392/[27(n-3)(n+4)]$, the strict test leaves $4\le n\le9$.

For every transverse eigenvalue define
$$
 q=(3Lz+3n-2)/7 .
$$
On $w$ the $f$ energy is $(q^2-1)/(2(n-1)(n+1))$. Subtract it from $1/10+h_z$ to get the $R$ energy
$$
 \frac{(q-n-1)^2-1}{4(n+1)(n+2)} .
$$
As $w$ is perpendicular to $R$ it is highest, hence $q$ is integral. If desired, the larger stationary root $(n+4)/L$ gives the other residual charge $1-6/((n-1)n)$ and Kac number $|q-n+1|$. Its parity is the **same**.

## 4. The parity and two short contradictions

Assume there is no Moonshine identification. The [three involutions argument](../Notes/Three-involutions.md) excludes any elementary abelian group of rank three. The minimal-model parity of $R$ commutes with $K$ by naturality and therefore lies in $K$, including the identity. Its sign on every $w$ must be positive. Since that sign is $(-1)^{|q-n-1|-1}$, we get
$$
 q\equiv n\pmod2 .
$$

For $n=4$, $F=45/7$ and $(v,s)=1/7$, giving the perpendicular pair by the angle table in BabyMoments. For $5\le n\le7$, the stationary-value test in [FourPeaks](../AxisMoments/FourPeaks.md) applies since $189/55<F<45/7$. These cases are already handled in PeakPairs.

For $n=8,9$ use $-B\le z\le B/2$ by the cubic maximum, so $(-5n-6)/7\le q\le n$. The lower bound follows by averaging at $-y/2\pm\sqrt3 w/2$ for unit $w$. The value $q=0$ makes the $f$ energy negative, $q=-1$ gives the forbidden Kac number $n+2$ for $R$. Keep the upper endpoint $q=n$.

Write $N_j$ for multiplicity of $q=j$. Use [MarkedCheck](MarkedCheck.md), including its equation (1), as an input. For reproducibility, put $u=8n+4$ and $l=L^2$. The moments of $3L T_y$ on the **whole** $Y$, starting in degree zero, are
$$
 (1938,0,780l,-132lu,468l^2+132lu^2,-45lu^3-160u l^2).
$$
Subtract $u^i$ in degree $i$ for the line $y$, shift by $3n-2$ and divide the variable by seven to get the moments of $q$. The results are

| $n$ | possible labels | transverse moments, degrees zero through five |
|---|---|---|
| 8 | $-6,-4,-2,2,4,6,8$ | $1937,6078,24708,102648,499728,2539488$ |
| 9 | $-7,-5,-3,1,3,5,7,9$ | $1937,6907,31961,151411,837857,4856107$ |

For $n=8$ evaluate the polynomial with simple roots $-4,-2,2,4,6$ and normalized to one at $-6$. This gives $N_{-6}=-64/5+3N_8/4$, impossible modulo five. For $n=9$ use roots $-3,1,3,5,7$ and normalize to one at $-5$. This gives
$$
 N_{-5}=-7/3-14N_{-7}/3+2N_9/5 .
$$
Thus $N_{-7}$ is nonzero by reduction modulo three after clearing denominators.

## 5. A forbidden row at $n=9$

Use both residual stresses independently. Index them by $j=8,10$ according to central charge $1-6/[j(j+1)]$. Their roots are $t_j=(n+4)/L,(n-3)/L$ respectively. The Kac number on transverse label $a$ is $|a-j|$ by §3. When $a=9,j=8$ use the vacuum label. For all remaining positive $a$ a representative is $(j-a,j-a)$, and for negative $a$ use $(-a,-a-1)$.

Suppose transverse unit eigenvectors $i_1,i_2,i_3$ with labels $a,b,c$ have $(i_3,T_{i_1}i_2)\ne0$. For each $j$ the triple of Kac labels must be allowed by fusion **unless $a+b+c=j-1$**. Indeed, put $s'=t_jv+y$. The corresponding residual stress kills $s'$ in energy and translation. Its modes therefore commute with the modes of $s'$, so $c(s',i_1)=s'i_1$ has the same small Virasoro action as its input where nonzero. By symmetry of the four slots and polarization on $Y$,
$$
 (c(s',i_1),c(i_2,i_3))=
 \left(\mu t_j+\tfrac9{14}(z_a+z_b+z_c)\right)(i_3,T_{i_1}i_2),
 \qquad z_a=\frac{7a-3n+2}{3L}.
$$
The coefficient vanishes exactly at the stated exception. This pairing tests the ambient multiplication of $i_2,i_3$, since $s'i_1$ is perpendicular to $e$.

Set $a=-7$. The following is the entire small fusion check for unequal $b<c$. At $j=8$ the surviving pairs including the exception are
$$
 (-7,7),\ (-7,9),\ (-5,5),\ (-3,3),\ (5,9).
$$
The last fails at $j=10$. To reproduce the filter use the eight labels above and keep the exceptional sum or a triple passing the following test, allowing reflection $(r,s)\mapsto(j-r,j+1-s)$ on the first label. The three $r$ entries have odd sum strictly less than $2j$ and each less than half that sum. Apply the same rule to the $s$ entries with $j+1$. This is the [minimal fusion rule](../AxisMoments/TriangleSpectra.md#virasoro-fusion-on-the-transverse-space).

Hence every unequal pair contributing to this row has $b+c=0$ or $2$. On these pairs,
$$
 \frac{h_{z_b}-h_{z_c}}{z_b-z_c}
 =\frac{18(z_b+z_c)+3B}{D}
=\frac BD\left(\frac{18(7(b+c)-50)}{76}+3\right)<0 .
$$
Equal pairs contribute zero to both differences. Therefore the mixed difference sum $K_z$ of [MarkedCheck](MarkedCheck.md#six-equations-on-every-transverse-row) is nonpositive at $z=z_{-7}$, since every summand is a squared matrix entry times $(h_{z_b}-h_{z_c})(z_b-z_c)$. Yet substitution of $B^2=76^2/(54\cdot6\cdot13)$ and $z/B=-74/76$ gives
$$
 K_z/B=18130/24453>0 .
$$
This excludes the required row and finishes the improved strict test.

**Limit.** At equality $n=10$ is possible from the scalar bound. The argument uses neither existence of another commuting tricritical stress nor a realized reference moment. It still requires the extra cubic hypothesis, the quoted earlier VOA calculations and independent scrutiny of this extension. The lower formal example $B=1$ does not reach the two positive roots used here.
