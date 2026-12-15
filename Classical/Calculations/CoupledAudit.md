# Independent review of the coupled rows

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review, 15 December 2026. **The exclusion of indices 14 and 15 passes under the assumptions of [CoupledRows](CoupledRows.md).** I checked the two new sets of equations and their common variables, then independently recomputed the five certificate evaluations in [coupled_rows.py](coupled_rows.py). I used the full quartic symmetry, expanded traces and commutator law from [BabyMoments](../AxisMoments/BabyMoments.md), [BabySquare](../AxisMoments/BabySquare.md) and [the expanded trace calculation](FourB.md). I take the earlier recognition implications, the one-peak reduction, the prior six transverse equations and the five traces as inputs. The test still requires a real tricritical stress and a sufficiently large cubic value.

## Common labels and support

Use the notation of CoupledRows. Write $Q=\omega-e-p-r$ for the complementary stress, $f=\omega-e$, and $m=m_y$. The two residuals have the form $R_j=\alpha p+\beta r+\gamma m$. Since $A_m$ kills $A$, the two restrictions to $A$ are $\beta A_r$. Substituting the two roots gives

$$
\beta_{n-1}=\frac{n+2}{3n},\qquad
\beta_{n+1}=\frac{n-1}{3(n+1)}.
$$

Thus $1+4j(j+1)\beta_j t_k=k^2$ for both $j$. Each vector in $A$ of energy $t_k$ is orthogonal to each $R_j$ since $R_j\in C$. It is highest by grading and missing weight one. Positivity for $Q$ gives $t_k\le3/2$. The parity sign of either $R_j$ centralizes the Klein four, hence lies in it under the rank-three obstruction. On $A$ one generator acts trivially and the other by $-1$, so the parity is constant. This step needs no second tricritical stress. The trace sums in [Index14](Index14.md) follow by inserting $10A_p$ in the traces with $A_r,A_r^2$. They give $119c,7c(1+c)$ on $Y$, since $A_r v=0$. Subtraction from the full traces gives the first two positive moments of $t_k$. In degree three one must subtract both $g^3$ and the transverse sum from the full third moment, as in the checker.

The repeated use of zero energy is justified for these stress actions. If the stress kills a weight-two vector, positivity and highest weight imply zero translation in that stress, and the mode commutator then vanishes. In particular $Q$ kills $v,y$. For $s=(tv+y)/\sqrt{1+t^2}$ the residual $R_j$ kills $s$. Hence $s_{(1)}w=c(s,w)$ is either zero or an $R_j$-highest vector with the same label as $w$. Testing against $u_{(1)}u'$ gives $q_{wuu'}/\sqrt{1+t^2}$, because $m_w$ kills $A$. There is **no exceptional sum** in the mixed fusion test. The two exceptions for the original cubic triples must still be retained separately.

For $u\in A_k$ of norm one, full quartic symmetry gives $\|c(y,u)\|^2=d t_k$. This removes $k=1$ and, by transposition, $l=1$ from the mixed masses only. $P_1$ remains a variable for odd parity. The same symmetry gives both formulas for $q$ with no scale factor. Each mass with $k\ne l$ counts once in each of the two distinct $A$ rows, twice in the $Y$ row. When $k=l$ that mass already includes every ordered pair within the block, so its coefficient is one in each sum.

## The six equations for a unit input in $A$

Let $t_k>0$, $b=c(y,u)/\sqrt{d t_k}$, $H=t_k+2/5$ and $M=3B/14$. The $p$-energy of $b$ is $1/10$, inherited from $y$ since $u$ has zero $p$-energy. Its $Q$-energy is $3/2-t_k$, inherited from $u$. Since $b\in C$, subtraction gives $rb=Hb$. Also $\|c(v,u)\|^2=(A_{c_v}u,u)=0$ and $v\perp u$, so $vu=0$. Thus $R_j b=\beta t_k b$. Substitution in the expansion of $R_j$ gives $mb=Mb$. I checked $-(\alpha/10+2\beta/5)/\gamma=3B/14$ for both roots at both indices. In each case $\gamma\ne0$. An independent route solves the two residual equations for $rb,mb$ simultaneously. The ratios $\sqrt Z\gamma/\beta$, in order $j=n+1,n-1$, are $(-3564/13,-891/4)$ at 14 and $(-2052/7,-4104/17)$ at 15, so that system is nonsingular.

Tricritical fusion leaves just $Y\leftrightarrow A$ in $A_b$. In particular $A_bv=0$. In the joint eigenbases write $F_{iu'}=(i,A_bu')$ and sum over the single rectangular block. For $i\in Y$ put $z=z_i,h=h_i$, including $z_y=B,h_y=g$, and $t'=t_l$ for $u'\in A_l$. The three traces with $A_b^2$ alone and with $A_m,A_r$ give

$$
2\sum F_{iu'}^2=38,\qquad
\mu\sum z F_{iu'}^2=5M,\qquad
\sum(h+t')F_{iu'}^2=5H+2c .
$$

Indeed $(f,b)=0$ and $(f,r)=c/2$. The first trace counts both blocks. The second sees only $Y$ because $A_m$ kills $A$.

For the commutators with $A_b$, their entries on $Y\times A$ are $(h-t')F_{iu'}$ and $\mu z F_{iu'}$ for $A_r,A_m$ respectively. Only the latter has the additional $v\times A$ row, equal to $\mu F_{yu'}$. The opposite blocks are the negative transposes. Consequently the half squared norms and half inner product are

$$
\begin{aligned}
\sum(h-t')^2 F_{iu'}^2 &= H(2-H),\\
\mu^2\sum(z^2+\mathbf1_{i=y})F_{iu'}^2
  &=\mu(12/70+dH-BM)-M^2,\\
\mu\sum z(h-t')F_{iu'}^2 &=(g-H)M .
\end{aligned}
$$

On the algebra side these are $(r^2,b^2)-\|rb\|^2$, $(m^2,b^2)-\|mb\|^2$, $(rm,b^2)-(rb,mb)$. Here $m^2=\mu(12p/7+dr-Bm)$ by the three components in [MarkedCheck](MarkedCheck.md), and $rm=gm$. This checks the sign of the mixed term and the extra unit in the square.

Finally $F_{yu'}=\sqrt{dt_k}(u,u')$. In the unnormalized equations for the $J$'s the deleted row contributes $P_k(dt_k)^2$ times the test values at $(B,g,t_k)$. The script first subtracts $dt_k$ times the test values and then multiplies by $P_kdt_k$, giving exactly that square. A row of multiplicity zero contributes zero identically.

## The three equations for a unit transverse input

Set $b_w=c(y,w)-z_a m_w$. The $p$ component along the stress vanishes by orthogonality. The full $3/5$ component is removed since $(c(y,w),m_i)=\mu z_a(w,i)$ and $i\mapsto m_i$ has squared scale $\mu$. This leaves $p b_w=0$. Both terms of $b_w$ inherit the $Q$-energy $7/5-h_a$ from $w$, giving $r b_w=(h_a+3/5)b_w$. Orthogonality to $f$ follows from $y\perp w$, $v\perp w$ and $A_f=3I/2$.

The operator $A_{b_w}$ preserves $Y,A$ and kills the simple $v$ line since $(b_w,c_v)=0$. There is a direct check of the entire column through $y$,

$$
A_{b_w} y=A_{c_y}w-z_a A_{m_w}y
 =\left(\frac1{35}+\mu B z_a+d h_a-\mu z_a^2\right)w
 =\eta_a w .
$$

The scalar is also $\|b_w\|^2$. For transverse $i,j$ the three contractions of the cubic in the quartic polarization give $9(z_a+z_b+z_c)/14$ times $(i,T_wj)$. Subtracting $\mu z_a(i,T_wj)$ gives precisely the factor $3(z_a+3z_b+3z_c)/14$. The $A\times A$ entries are $q_{wuu'}$ since $A_{m_w}$ kills $A$.

The full norm is $38\eta_a$. Inserting $10A_p$ gives $14\eta_a$ on $Y$, leaving $24\eta_a$ on $A$. For $\phi(s,t)=(s+t)/2,(s-t)^2$, the full sums use the triple trace and **full** squared commutator, respectively. They equal $\eta_a(5H_a+2c),2\eta_a H_a(2-H_a)$. The two entries through $y$ contribute $2\eta_a^2\phi(g,h_a)$ for each $w$. In the remaining transverse sum, each distinct ordered permutation $(a,b,c)$ contributes

$$
 X_{abc}\frac{9(W_a+3W_b+3W_c)^2}{196Z}\,\phi(h_b,h_c),
 \qquad W_a=\sqrt Z\,z_a.
$$

Thus the factor two belongs precisely where $b\ne c$ for a fixed $a$. No division by $\eta_a$ is needed.

## Independent arithmetic

I ran the supplied verifier with assertions enabled. Separately, I read just its five integer vectors as literals and reconstructed the dual coefficients in rational arithmetic. I enumerated every Kac representative $(r,s)$ satisfying $1\le r<j,\ 1\le s\le j,\ |(j+1)r-js|=k$. For every triple I tried all combinations of representatives against the two step-two fusion lists. I kept the old sum exception only for cubic triples. In place of row pruning, the single label $a=n$ has no unequal pair surviving both tests, whereas its required squared-difference sum is strictly positive. This leaves the lists

| $n$ | Transverse labels | Even $k$ | Odd $k$ |
|---|---|---|---|
| 14 | $-10,-8,-6,-4,-2,2,4,6,8,10,12$ | $2,4,6,8,10,12,18,20$ | $1,3,5,7,9,11,17,19$ |
| 15 | $-11,-9,-7,-5,-3,1,3,5,7,9,11,13$ | $2,4,6,8,10,12,18,20$ | $1,3,5,7,9,11,13,19,21$ |

For the original six coordinates I used the moments of [MarkedCheck](MarkedCheck.md) with the change of variables in [ThresholdRowsAudit](ThresholdRowsAudit.md). For the new coordinates I evaluated the contributions above on each distinct permutation of a cubic triple and each distinct ordering of the two $A$ labels of a mixed triple. The two slack equations are $P_{13}+s=43$ and $-P_{13}+s=-44$, $s\ge0$. They cover every integer $P_{13}$. I compared all 1,390 resulting coefficients and all five targets to the matrix products in the supplied implementation. Every value agreed.

| Case | $X,J$ counts | Position of least coefficient | $\min A^t\lambda$ | $b^t\lambda$ |
|---|---|---|---:|---:|
| 14 even | 108, 123 | $X_{6,6,6}$ | $1657185401/154440$ | $-98892798099749/5624320$ |
| 14 odd | 108, 106 | $X_{6,6,6}$ | $3766920629/308880$ | $-337773646529499/28121600$ |
| 15 even | 138, 131 | $X_{7,7,7}$ | $2327394/133$ | $-6298903843392469/30092125$ |
| 15 odd, $P_{13}\le43$ | 138, 149 | $P_1$ | $4113$ | $-775604776002617/30092125$ |
| 15 odd, $P_{13}\ge44$ | 138, 149 | $X_{7,7,7}$ | $153797584/11305$ | $-13761889899601049/210644875$ |

Every case contradicts nonnegativity. The value at $n=16$ is $32/27+392/(27\cdot13\cdot20)=242/195$. The sequence decreases strictly, so the claimed strict bound follows given [the exclusion through thirteen](Exit13.md). Equality at sixteen and the lower regime remain open in this calculation.
