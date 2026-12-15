# A coupling between the 1,938 and 2,432 states

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. Assume [the one-peak setting](TriAudit.md), [the row identities](MarkedCheck.md) and the recognition and fusion inputs of [Exit13](Exit13.md). In particular we have a real tricritical stress $p$, its Ising partner $e$, and a unit peak $v$ in the half-energy space $X$ for $e$. Denote the maximum of the cubic on $Y$ by $B$.

**Proposed strengthening. A unit vector with absolute cubic value squared above $242/195$ suffices for Moonshine under these assumptions.** Neither the tricritical stress nor the required value has been forced. Index fourteen, where two matrix inequalities and the previous rows [admitted formal solutions](Index14.md), is excluded even with real multiplicities. At fifteen the last exclusion uses integrality of a single multiplicity. The [exact certificates](coupled_rows.py) use only the standard library.

## 1. Variables and the common product

Argue under failure of recognition. Above $B^2=32/27$ the two auxiliary stresses give
$$
 B^2=\frac{32}{27}+\frac{392}{27(n-3)(n+4)}.
$$
Earlier arguments eliminate $n\le13$. It remains to exclude $14,15$ for the stated improvement. Keep the system of [ThresholdRows](ThresholdRows.md) for the cubic triple masses $X_{abc}$ and transverse dimensions $N_a$. In particular $z_a=(7a-3n+2)/\sqrt Z$, $Z=54(n-3)(n+4)$, $B=(8n+4)/\sqrt Z$. Use
$$
 D=4+15B^2,\quad d=D/14,\quad c=196/(5D),\quad
 g=7/5,\quad \mu=3/7,\quad h_a=(18z_a^2+3Bz_a+8/5)/D.
$$

For $a$ in $C=\ker L_e$ write $A_a=L_a|_X$. Let $c(u,v)$ mean the $C$-part of a product in $X$, $c_y=c(y,y)$, $m_w=c(v,w)$. By [the one-mark calculation](TriAudit.md),
$$
 X=\mathbb R v+Y+A,\quad Y=\mathbb R y+\sum_a E_a,\qquad
 c_y=\tfrac27 p+B m_y+d r.
$$
Here $y$ is a maximizing unit vector. The $p$-energies on $v,Y,A$ are respectively $3/2,1/10,0$. The stress $r$ of charge $c$ kills $v$ and acts on $y,E_a$ by $g,h_a$. By [Index14](Index14.md) on $A$ we have $r$-energies
$$
       t_k=3(k^2-1)/(4(n-1)(n+2)),
$$
of multiplicity $P_k$, where $k$ has the same parity on this entire space, occurs in the two Kac tables of indices $j=n\pm1$, and $t_k\le3/2$. Keep its first four sums
$$
 \sum_k P_k (1,t_k,t_k^2,t_k^3)=
 (2432,160c,12c+10c^2,5c+3c^2+c^3-g^3-\sum_a N_a h_a^3).
$$

The link is a **single** number with two descriptions. For unit basis vectors $w\in E_a$ and $u,u'$ of labels $k,l$ in $A$ put
$$
 q_{wuu'}=(c(y,w),c(u,u'))=(c(y,u),c(w,u')).
$$
The equality is the full symmetry of the quartic. Let $J_{akl}$ sum its squares over the indicated orthonormal bases. Thus $J_{akl}=J_{alk}$.

If $k=1$, then $\|c(y,u)\|^2=(A_{c_y}u,u)=d t_k=0$, so omit these columns and also $l=1$. For each $j$ take the corresponding stationary vector $s=(tv+y)/\sqrt{1+t^2}$ of TriAudit and its residual stress $R_j$. Since $s$ has zero energy, its modes commute with $R_j$. Hence $c(s,w)$ has the $R_j$ energy of $w$, with Kac number $|j-a|$. The result is still highest by grading and $R_js=0$. Here $w\perp s$, so the actual product equals its $C$ projection. Testing it on $u,u'$ returns $q_{wuu'}/\sqrt{1+t^2}$ since $m_w$ kills $A$. Thus **both** triples $(|j-a|,k,l)$ must fuse whenever this number is nonzero.

## 2. Six identities with the first input in $A$

Take $k>1$ occupied and fix a unit $u$ in its space. Let
$$
   b=\frac{c(y,u)}{\sqrt{d t_k}},\qquad
   H=t_k+2/5,\qquad M=3B/14 .
$$
Then $b$ is unit and $p b=b/10$, $r b=H b$, $m_y b=M b$. The first equation uses the zero $p$-energy of $u$. The complementary stress $\omega-e-p-r$ kills $y$, so the complementary energy of the product is that of $u$, namely $3/2-t_k$. This proves the second. For the third, $b$ is proportional to $c(s,u)$ since $vu=0$. It has the $R_j$ energy of $u$. Expand
$$
 R_j=\alpha p+\beta r+\gamma m_y,\quad
 (\alpha,\beta,\gamma)=(1,1,0)-\frac{3}{2F(1+t^2)}
 \left(\tfrac{2+30t^2}{7},d,B+2t\right).
$$
This gives $M=-(\alpha/10+2\beta/5)/\gamma$ as stated.

By tricritical fusion $A_b$ has only the two mutually transposed $Y,A$ blocks. Indeed energy $1/10$ times itself allows $0,3/5$, and times $3/2$ allows only $3/5$. For an orthonormal basis vector $i$ in $Y$ and $u'$ of label $l$ in $A$, weight the pair by $(i,A_b u')^2$. Write $(z,h)$ for the $T_y,r$ eigenvalues on $i$, including $(B,g)$ on $y$, and use $t'=t_l$. Then the sums in this measure satisfy
$$
\begin{array}{c|c}
 1 & 19\\
 z&5M/\mu\\
 h+t' & 5H+2c\\
 (h-t')^2&H(2-H)\\
 z^2+\mathbf1_{i=y}&
 (\mu(12/70+d H-BM)-M^2)/\mu^2\\
 z(h-t')&(g-H)M/\mu
\end{array}
$$

Use the [expanded traces](FourB.md#trace-inputs-and-dimensions) on $A_b^2$ and with an insertion of $A_{m_y},A_r$, respectively. For the remaining three equations use the commutator pairing of [MarkedCheck](MarkedCheck.md) on $[A_r,A_b],[A_{m_y},A_b]$. The two blocks give the factor two on both sides. The extra term on $y$ occurs because $A_{m_y}y=\mu(v+By)$ and $A_{m_y}$ kills $A$. In the fifth line use
$$
 m_y^2=\mu\big(\tfrac{12}7p+d r-Bm_y\big)
$$
from MarkedCheck. In the last one use $r m_y=g m_y$.

The pairing through $i=y$ gives $(y,A_b u')=\sqrt{d t_k}(u,u')$ by quartic symmetry. Delete this contribution, multiply the six resulting equations by $P_k d t_k$ and use the masses $J_{akl}$ for the remaining sums. The script clears the single square root by scaling $z,B,M$ by $\sqrt Z$ and scaling the indicator by $Z$ in the square equation.

## 3. Three identities with the first input in $Y$

For unit $w\in E_a$ let
$$
  b_w=c(y,w)-z_a m_w,\qquad
  \eta_a=\|b_w\|^2=\tfrac17+\tfrac67z_a^2+\tfrac9{14}Bz_a,\qquad
  H_a=h_a+3/5 .
$$
The $3/5$ part of $c(y,w)$ is $z_a m_w$ by the $A_{m_i}$ formula. Thus $p b_w=0$. The norm follows by subtracting $\mu z_a^2$ from $(A_{c_y}w,w)$. The stress $\omega-e-p-r$ kills $v,y$, hence $b_w$ has the complementary energy of $w$. Therefore $r b_w=H_a b_w$. Also $b_w$ is perpendicular to $\omega$ by $y\perp w$.

The operator $A_{b_w}$ vanishes on $v$ and preserves $Y,A$. Weight ordered pairs of basis vectors of $Y+A$ by its squared entries. For $r$ energies $s,t$ the three sums of $1,(s+t)/2,(s-t)^2$ respectively are
$$
 \eta_a\left(38,\,5H_a+2c,\,2H_a(2-H_a)\right)
$$
by the same trace and commutator formulas. On $Y$ the column through $y$ is $\eta_a w$ by symmetry and polarization of the norm. The $y,y$ entry is zero since $y$ is stationary for the cubic and $c_y$ has the stated expression. For transverse $i\in E_b,j\in E_c$ the entry is
$$
    (i,A_{b_w}j)=\frac3{14}(z_a+3z_b+3z_c)(i,T_w j).
$$
Indeed polarize the quartic on $Y$ as in [ThirteenPI](ThirteenPI.md), obtaining $(9/14)(z_a+z_b+z_c)$ before subtracting the $m_w$ term.

Sum over $w\in E_a$ in an orthonormal basis and subtract the displayed $Y$ contributions. The remaining $A$ entries are exactly the first description of $q_{wuu'}$. For the norm one can directly use $\sum_{k,l} J_{akl}=24N_a\eta_a$ by subtracting the $Y$ trace $14\eta_a$ in ThirteenPI. The other two equations couple the $X$ and $J$ variables.

## 4. Finite conclusion

The [checker](coupled_rows.py) builds $A x=b$ with nonnegative variables ordered as $X,N,J,P$. For each case it gives an integer vector $\lambda$ with every entry of $A^t\lambda$ positive and $b^t\lambda$ negative, a contradiction. For the odd case at fifteen, split on $P_{13}\le43$ or $P_{13}\ge44$ and include one nonnegative slack variable. This is a label on $A$, distinct from the label of the cubic row.

| $n$ | parity of $k$ | equations | variables |
|---|---|---:|---:|
|14|even|157|250|
|14|odd|151|233|
|15|even|166|289|
|15|odd, either branch|167|309|

Solvers were used to find the vectors. Only exact arithmetic is used to verify them. Thus any surviving discrete index is at least 16, yielding the proposed strict bound. This argument only operates where the two residual stresses exist. It does not eliminate the low regime, where even the discretization may fail.
