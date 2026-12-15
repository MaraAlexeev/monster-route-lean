# A fifth trace for the cubic after a 2A pair

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation, December 15, 2026. **Assume the real VOA hypotheses, one Ising vector and one peak line** of [PeakPairs](PeakPairs.md). I use the full 1,938-dimensional space in its last section. The reference count below also uses its two marked lines and the reference moment. I take the local VOA identities as inputs, in particular [BabySquare](../AxisMoments/BabySquare.md). No new argument for existence of a first pair follows.

**Result.** The six-block control fails a necessary fifth trace. A different seven-block formal spectrum with the same value $B=1$ passes this trace and admits nonnegative rational sums of squared entries satisfying all six block equations tested here. Existence of actual matrices with these sums is open. The derivation and the [exact check](marked_check.py) are for review.

## Check on the earlier calculation

I get the same reference zero, 69,615 neighboring lines, and 3,968,055 neighbors after dropping the second mark. In [BabyMoments](../AxisMoments/BabyMoments.md) the angular variable is unsquared. Squaring it for PeakPairs gives the stated five rows. In the sixth moment the cubic gradient at $av+bz$ starts with $a^3\lambda v+3a^2b\rho z+3ab^2 A_{c_z}v$, giving $9\rho^2+6\lambda\rho$ in the squared norm. The joint trace on the second support splits into $357+480$. The subtraction in the $DA$ count then works because $E$ pairs only with $A$ and $D$ pairs only with $A,B$. The orientation reversal uses the same contractions. I reran [peak_pairs.py](peak_pairs.py). These counts rely on realizing the sixth moment in the reference.

For the one-mark calculation the $3/5$ space is exhausted by $m(Y)$ as in [the 4B note](FourB.md), now with all $1,938$ directions. The remaining zero-energy part of $C$ preserves $Y$, kills $v$ and is orthogonal on $Y$ to every $T_w$ by the full second trace. Thus the polarization yielding the cubic trace still works. The smaller angular root at $t^2=5/72$ gives $B^2=578/405$ and $F=189/55$. The high-value implication remains conditional on the cited recognition arguments. I found no arithmetic error in the one-mark test. The six-block example was correctly presented there as testing only the displayed one-direction conditions.

## Six equations on every transverse row

Write $v=v_1$, $Y=\widetilde Y$, $m_w=c(v,w)$, $\mu=3/7$. Let $y$ be a unit stationary direction of the cubic, $T_y y=B y$. Use **actual** transverse eigenvalues $z$, of multiplicity $n_z$, without dividing by $B$. Put
$$
 D=4+15B^2,\quad c=196/(5D),\quad
 g=7/5,\quad h_z=(18z^2+3Bz+8/5)/D,\quad p_z=1+z(B-z).
$$
Here $c$ is the individual charge of the complementary stress $r$, whose energies on $v,y,E_z$ are $0,g,h_z$. The original four traces of $T_y$, including the line $y$, are
$$
 0,\quad 260/3,\quad -44B/3,\quad 52/9+(44/3)B^2.
$$
The fourth follows by substituting these energies in the mixed third trace with $f_1,r,r$. The correction for $y$ in PeakPairs adds four to its numerator, as required.

In transverse orthonormal eigenbases put
$$
 X_{zst}=\sum_{w\in E_z,\ i\in E_s,\ j\in E_t}(i,T_wj)^2,
 \qquad [P]_z=\frac1{n_z}\sum_{s,t} X_{zst} P(s,t).
$$
The indices inside the first sum run over basis vectors only. $X$ is symmetric in all three spectral labels. The second sum uses ordered pairs, including when $s=t$. Write $h=h_z$, $p=p_z$ within each row. Then
$$
\begin{aligned}
 [1]_z&=260/3-2z^2,\\
 M_z=[s]_z&=-44z/3-Bz^2-z^3,\\
 H_z=[h_s]_z&=(5h+2c)/\mu-h-z^2(g+h),\\
 L_z=[(s-t)^2]_z&=2/\mu^2-2p^2,\\
 J_z=[(h_s-h_t)^2]_z&=2h(2-h)/\mu-2h^2-2z^2(g-h)^2,\\
 K_z=[(h_s-h_t)(s-t)]_z&=-2(g-h)z/\mu-2(g-h)zp .
\end{aligned} \tag{1}
$$

Here is the calculation. On $\mathbb Rv+Y$,
$$
 A_{m_w}=\mu\begin{pmatrix}0&w^t\\ w&T_w\end{pmatrix}.
$$
It is zero on the other summand by fusion. For $d$ in the $f_1$-vacuum part of $C$, $d m_w=m_{A_dw}$ by the differentiated square identity in the last section of the 4B note. Indeed $df_1=0$, $A_dv=0$ and the $3/5$-space is exhausted, so this argument uses only one mark. In particular $r m_w=h m_w$ for $w\in E_z$.

Take unit $w\in E_z$. The first two rows follow by removing the two entries $y,w$ and $w,y$ from $T_w$ in $\operatorname{tr}T_w^2$ and $\operatorname{tr}T_yT_w^2$. In the latter use polarization of the cubic trace. For the third row use $\operatorname{tr} A_r A_{m_w}^2=\mu(5h+2c)$ and subtract both the $v,w$ and $y,w$ pairs. The mixed product needed below is
$$
 (m_y,m_w^2)=\tfrac15\operatorname{tr}A_{m_y} A_{m_w}^2
 =\tfrac15\mu^3(3-44/3)z=-\mu^2 z.
$$

For the remaining rows use the BabySquare commutator form
$$
 \langle[A_a,A_b],[A_d,A_e]\rangle_F
 =2\big((ad,be)-(ae,bd)\big).
$$
For $a=m_y$, $b=m_w$ the squared norm is $2\mu^2$. In detail the $f_1$ component of $m_i m_j$ is $(12/7)\mu(i,j)f_1$, its vacuum component is $\mu$ times that of $c(i,j)$ by the preceding $d m_w$ formula, and its $3/5$ component is $-\mu m_{T_i j}$ by the polarized mixed product. Fusion gives no other component. In $(m_y^2,m_w^2)-\|m_y m_w\|^2$ the vacuum and $3/5$ terms together give $-\mu^2/35$ by full symmetry of $U$ and the $f_1$ component $(2/7)(i,j) f_1$ of $c(i,j)$. The $f_1$ terms give $36\mu^2/35$.

The commutator $[A_{m_y},A_{m_w}]$ kills $v$, has $y,w$ entry $\mu^2 p$, and transverse entries $\mu^2(s-t)(i,T_wj)$. For $[A_r,A_{m_w}]$ the squared norm is $2\mu h(2-h)$ and its pairing with the first commutator is $-2\mu^2(g-h)z$. Its $v,w$ and $y,w$ entries are $-\mu h$ and $\mu(g-h)z$. Its transverse entries are $\mu(h_s-h_t)(i,T_wj)$. Subtracting the indicated entries **and their transposes** gives $L,J,K$ in (1).

## A short elimination

Symmetry of $X$ implies
$$
 \sum_z n_z\left(\tfrac12(zJ_z-h_z K_z)-h_z^2 M_z+h_z z H_z\right)=0.
$$
Indeed expanding the first term gives sums of $z h_s^2-z h_sh_t$ and the second gives $-h_z h_s s+h_z h_s t$. The products with three distinct slots cancel after relabeling, and the remaining two terms cancel against the marginals. This uses only four of the six equations.

Insert (1), sum powers of $z$ via $\operatorname{tr}T_y^j-B^j$, and use the four previous traces. The left side is
$$
 \frac{224}{3D^2}\left(405B^3+160B+81\operatorname{tr} T_y^5\right).
$$
Consequently every such stationary direction satisfies
$$
 \boxed{\operatorname{tr}T_y^5=-5B(81B^2+32)/81.}
$$
At $B=1$ the proposed six-block spectrum gives $-1975/162$ whereas the identity requires $-565/81$. This excludes that spectrum even before imposing nonnegativity.

## Two controls and a remaining test

At $B=\sqrt3$ label the three transverse spaces by $a,b,d$ with $z/B=-2/3,-1/12,1/9$, respectively. Equation (1) has rank ten on ten unordered triples. Its only nonzero entries, each stated for one ordering, are $X_{add}=1848$, $X_{bbd}=44352$, $X_{ddd}=29106$. The fifth trace is $-1375\sqrt3/81$.

At $B=1$ use instead

| $6z$ | $-4$ | $-2$ | $-1$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $n_z$ | 71 | 88 | 386 | 687 | 620 | 35 | 50 |

All five traces and the one-real-root stress bounds hold. Set $X_{1/2,1/2,1/2}=0$ as required at a maximum by the third variation. On the remaining 83 variables (1) has rank 34 and an exact rational solution with smallest entry $323/50000$. Run `python3 -B marked_check.py` from this directory. Its free coordinates came from numerical projection. It recovers the pivot coordinates and verifies every equation over the rationals. It also checks the fifth-trace elimination by exact polynomial interpolation. These masses contain no information about signs or individual tensor entries.

**Next test.** For a unit $w$ in $E=E_{B/2}$ and $a\perp y,E$, expand the normalized cubic at $y+t w+t^2a$. The fourth coefficient is
$$
 3(T_w w,a)-\tfrac32(a,(BI-2T_y)a)-3B/8.
$$
Maximizing over $a$ proves
$$
 \sum_{s<B/2}\frac{\|P_s T_w w\|^2}{B-2s}\le B/4 .
$$
For $d=\dim E$, spherical averaging puts $2X_{sEE}+\|\sum_{i\in E}P_s T_i i\|^2$ in the numerator divided by $d(d+2)$. Dropping the trace-vector term gives $168312171/728000000<1/4$ on the witness above. The full inequality **for every $w$** still needs to be tested. One concrete refinement is to keep the Gram matrices of $\operatorname{Sym}^2 E\to E_s$ with ranks bounded by $n_s$, and impose the matrix forms of (1) by polarizing in $w$. The scalar masses alone do not settle this or force the recognition threshold.
