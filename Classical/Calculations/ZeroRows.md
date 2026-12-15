# Two zero contractions give a 10/9 test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for review, 15 December. Work under the assumptions of [Exit13](Exit13.md) and [ThresholdRows](ThresholdRows.md). **After a real tricritical stress, any unit vector in the resulting 1,938-space with absolute cubic value strictly above $10/9$ suffices for Moonshine.** This is a sufficient test. Existence of the starting stress and of a large enough cubic value remain open.

The [coupling proof](CoupledRows.md) for indices 14 and 15 suggested a shorter proof, which also removes 16. Here no additional labels on the 2,432 states are required. Two multiplications from different energy spaces have trace pairing zero even after weighting the matrix entries by the sum of their energies or by the squared difference.

## The two rows

Assume failure of recognition. Use a maximizing unit $y\in Y$, the cubic value $B$, and the notation of [MarkedCheck](MarkedCheck.md). Fix transverse unit $w$ with $T_y w=z_a w$. Thus $z_a$ is the actual eigenvalue, with $a$ the integer label. Set
$$
 b=c(y,w)-z_a m_w,\quad
 \eta=\tfrac17+\tfrac67z_a^2+\tfrac9{14}Bz_a,\quad
 \theta_{aij}=\tfrac3{14}(z_a+3z_i+3z_j).
$$
Here $c$ means the $e$-vacuum product, $m_w=c(v,w)$. The two elements $b,m_w$ have $p$-energies $0,3/5$. Indeed $1/10$ times itself allows only these, and the $3/5$ block is exhausted by $m(Y)$ with squared scale $\mu=3/7$. The coefficient follows by pairing with $m_i$. Hence $b$ is orthogonal to $m_w$.

Write $A$ for the multiplication action on the Ising half space $X$. The stress $r$ kills $p$, and $r m_w=h_a m_w$, with $h_a=(18z_a^2+3Bz_a+8/5)/(4+15B^2)$, $g=7/5$. Thus
$$
 \operatorname{tr}(A_r A_b A_{m_w})=0,\qquad
 \langle [A_r,A_b],[A_r,A_{m_w}]\rangle_F=0 .
$$
The first follows from the [expanded cubic trace](FourB.md#trace-inputs-and-dimensions). Each term pairs a $p$-energy-zero vector with a $3/5$ vector. The second is twice $(r^2,bm_w)-(r m_w,br)$ by [the commutator formula](MarkedCheck.md), again zero.

The operator $A_b$ preserves the $p$-energy spaces and kills $v$. The operator $A_{m_w}$ vanishes on the 2,432 states. On $Y$ its compression is $\mu T_w$. The $y$ column of $A_b$ is $\eta w$, and on transverse basis vectors $u_i,u_j$ of labels $i,j$,
$$
             (u_i,A_bu_j)=\theta_{aij}(u_i,T_wu_j).
$$
For these formulas use [CoupledRows §3](CoupledRows.md) or polarize
$\|c(x,x)\|^2=(3/7)\|x\|^4+(27/14)\|T_x x\|^2$ on $Y$. In particular the $y$ column before subtraction is $(1/7+(9/14)(2z_a^2+Bz_a))w$ on $Y$, while subtraction removes $\mu z_a^2 w$.

Expand the two vanishing contractions in an eigenbasis of $A_r$. Sum over $w$ in an orthonormal basis of $E_a$, divide by $\mu$ and double the trace equation to symmetrize it. For $L(s,t)=s+t$ and $L(s,t)=(s-t)^2$ we obtain
$$
 \boxed{\sum_{i,j} \theta_{aij} L(h_i,h_j) X_{aij}
               +2 N_a z_a\eta L(g,h_a)=0.}
$$
The sum is on ordered transverse labels only. The last term restores the entries $y,w$ and $w,y$.

## Short finite conclusion

Retain the six row equations, two fusion filters and five traces of ThresholdRows. Add the first displayed row at 14 and 15 and both at 16, multiplying by $\sqrt Z$. At 15 branch on $N_{-7}\le29$ or $N_{-7}\ge30$. The [rational checker](zero_rows.py) contains four integer combinations of the equations with strictly positive coefficients on all variables and negative right side, which is impossible. The only earlier index surviving ThresholdRows was 13, excluded in Exit13 by the separate sign argument.

Under the stated strict inequality the discrete reduction applies. For $n=17$ the next possible squared maximum is
$$
     \frac{32}{27}+\frac{392}{27\cdot14\cdot21}=\frac{100}{81}.
$$
The function decreases for larger indices. This proves the proposed threshold, leaving equality open. The extra rows have used no parity on the additional 2,432 states. The original six-row technique at [Index14](Index14.md) admitted examples even with integral dimensions and two matrix bounds. Thus the new contractions add information.
