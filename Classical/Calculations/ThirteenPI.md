# What the 833 directions at thirteen would give

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for review, 15 December. Assume the one-peak inputs of [TriAudit](TriAudit.md), [MarkedCheck](MarkedCheck.md) and [PeakPairs](PeakPairs.md). Take the new exact dual certificate in [threshold_rows.py](threshold_rows.py) as an input. It forces the [listed aggregate solution](ThresholdRows.md) at thirteen, leaving actual tensor realization open. Put
$$
 W=E_1\oplus E_7,\qquad W^\perp=\mathbb R y\oplus E_{-5}\oplus E_5\oplus E_{11}
 \quad\text{in }Y.
$$
Every listed triple has zero or two slots in $W$. The same holds for triples through $y$ since $T_y$ is diagonal. Thus an actual realization would grade the cubic by a sign with **833 odd directions**. The sign is initially defined only on $Y$.

**Claim.** Any nontrivial orthogonal involution preserving this cubic has at least 833 odd directions. At equality it recovers a second real stress $d$ of charge $7/10$, annihilating the entire original 2A triple. This conclusion uses only the grading and dimension, independently of the values of the eleven positive masses.

## The bound

Write $f=\omega-e$, $g=f-p$, $D=\ker L_p\cap\ker L_e$ in weight two and $R(a)=A_a|_Y$ for $a\in D$. Such $a$ kills $v$ since it preserves the unique $p$-energy $3/2$ line and $(a,v^2)=0$. In the [expanded traces](FourB.md#trace-inputs-and-dimensions), insert $10A_p$ to project onto $Y$ away from $v$. This gives
$$
 \operatorname{tr}R(a)=238(g,a),\qquad
 \operatorname{tr}R(a)R(b)=14(a,b)+28(g,a)(g,b).
$$
In particular $R$ is injective and $R(g)=7I/5$.

On symmetric matrices use $F(A)=\sum_i T_i A T_i$, $H(A)=\sum_i(T_i,A)T_i$ in an orthonormal basis of $Y$, and $J(A)=\operatorname{tr}(A)I$. The compressed quartic has two descriptions
$$
 U_Y=(J+2I)/7+(9/14)(H+2F)
     =RR^*+\mu H+J/35,\qquad \mu=3/7 .
$$
The first is polarization. In the second, $p$-fusion of two $1/10$ tops leaves only $D$, the line $p$ and the $3/5$ space $m(Y)$. The last two contributions follow from $A_p|_Y=I/10$ and $A_{m_i}|_Y=\mu T_i$. The image of $R$ is orthogonal to the $T_i$ by the full second trace. Since $H$ is $260/3$ times the projection onto their span, $F$ has the following actions.

| Subspace | Eigenvalue |
|---|---:|
| Scalars | $260/3$ |
| $R(D\cap g^\perp)$ | $32/3$ |
| Span of the $T_i$ | $-44/3$ |
| Orthogonal remainder | $-2/9$ |

For **any** rank $w$ projector $P$ let $A,C$ denote squared cubic masses with respectively three odd slots and one specified odd slot, taking the image of $P$ as odd. Counting the other two slots gives $2(P,F(P))=(260/3)w+A-C$. Subtract the scalar part of $P$ and apply the top traceless eigenvalue. Then
$$
 C-A\ \ge\ \frac{152w(833-w)}{1938}.
$$
For a grading $A=C=0$. Equality at $w=833$ implies $P/10=R(d)$ for a unique $d\in D$. The two traces above give $(g,d)=(d,d)=7/20$.

## Why the recovered vector really is a stress

For a unit $i\in Y$, the commutator law and $a m_i=m_{R(a)i}$ for $a\in D$ from [MarkedCheck](MarkedCheck.md) give
$$
 \|[A_d,A_{m_i}]\|_F^2
 =2\mu\big((R(d^2)i,i)-\|R(d)i\|^2\big).
$$
Here $D$ is closed by zero energy. On $\mathbb Rv+Y$ declare $v$ even. The block formula for $A_{m_i}$ preserves parity for even $i$ and reverses it for odd $i$. It vanishes off that space. Thus the left side is zero for even $i$ and $\|A_{m_i}\|_F^2/100=38\mu/100$ for odd $i$. Polarization, including the zero cross term, gives $R(d^2)=P/5=2R(d)$. Injectivity proves $d^2=2d$.

Under failure of recognition, the distinguished Ising partner of $d$ from [Tricritical](Tricritical.md) is one of the original three axes. Indeed $d$ kills $e,p,v$, so each original axis fixes $d$ by its sign. The partner sign commutes with their Klein four, hence belongs to it by the rank-three obstruction. Use uniqueness of the real axis for its sign as in [FourPeaks](../AxisMoments/FourPeaks.md). At that partner the old triple and $d$ supply two distinct peak lines. The partner need not have been singled out as the initial $e$. A second peak by itself leaves the 4B case open.

## What to test next

At thirteen $d$ kills $y$, hence also the products constructing both residual stresses. The next problem is their simultaneous restriction with $d$. On the 833-dimensional odd space the two $T_y$ eigenvalues have multiplicities $238,595$. The $d$-energy there is exactly $1/10$. Assuming a second peak **at the initial axis** without checking its partner would skip a case.

For larger indices there is a small additional test. Adjoin the line $y$ to the blocks. For arbitrary real block weights $t_a$, let $Z_{abc}$ be the full ordered masses, restoring $Z_{yaa}=N_a z_a^2$ with permutations and $Z_{yyy}=B^2$. Write $N_y=1,z_y=B$. The spectrum above gives
$$
 \sum_{abc} Z_{abc}t_at_b
 \ \le\ \frac{32}{3}\sum_a N_at_a^2+
 \frac{76}{1938}\Big(\sum_a N_at_a\Big)^2-
 \frac{19}{65}\Big(\sum_a N_a z_a t_a\Big)^2 .
$$
This retains just the known $T_y$ component in the negative eigenspace. For the grading at thirteen the indicator of $W$ saturates it since $238z_1+595z_7=0$.
