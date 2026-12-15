# What the first new consistency test actually checks

*AI-generated classical calculation · 15 December 2026 · For independent review*

Start with an abstract positive real table satisfying the [four trace laws](../../Papers/Capacity.md), with dimension 196,884, invariant metric and unit $\omega/2$ of squared norm three. At weight four the [reconstruction test](../../Papers/Recursion.md) appears to ask three questions. Is the form positive semidefinite? Do the proposed generators span? Is the prescribed action symmetric?

**Result.** The symmetry test in grade four follows from the grade-three action and the mixed commutator formulas alone. This calculation is independent of the diagram count in [the proof through weight five](../../Papers/ThroughFive.md). The latter also establishes positivity and spanning.

## 1. The inputs and a lower-weight identity

Use physical modes $a[m]=a_{1+m}$ as in the reconstruction paper. Put $a_-=a[-1]$, $a_+=a[1]$, $T=\omega[-1]$, $R=\omega[1]$, $A=a[0]$, $B_0=b[0]$. Write $P$ for weight-two primaries and $U$ for the orthogonal complement of $TB$ in grade three. Use $d=196883$, $\ell=21296876$, $g=842609326$ for the dimensions of $P,U$ and the symmetric matrix block $G$ in [the Jacobi paper](../../Papers/Jacobi.md). All identities below take place on the formal grades after quotient by the radical of each Gram matrix. Weight four may still be indefinite.

The third Gram matrix splits into $TB$ and $U$ by the pair calculation in [the action paper, §§2–4](../../Papers/PhysicalAction.md). In particular $b\mapsto Tb/2$ and $X(a,b)\mapsto W_a b=[L_a,L_b]/\sqrt{564}$ give the isometries with $B$ and the skew space $\mathcal L$. Here $X(a,b)=a_- b-T(ab)/2$. These assertions only need the four laws and the formula for the third Gram matrix. They give positivity in grade three.

On $V_3=B\oplus U$ take the prescribed action $2A=\left(\begin{smallmatrix}3L_a&W_a^*\\ W_a&T_a\end{smallmatrix}\right)$. Here and below $T_a$ is the matrix in the action paper, distinct from translation $T$. In particular for $a\in P$ it is $141/26$ times the compression of $D\mapsto F_aD+DF_a$ to $\mathcal L$. For the unit $j=\omega/2$ take $T_j=3I$. We need

$$
 [A,b_-]+[B_0,a_-]=(ab)_-\quad\text{on }B. \tag{1}
$$

For $b=a$ the two blocks of $2[A,a_-]$ are $L_a^2+W_a^*W_a$ and $T_aW_a-W_aL_a$. The first equals $L_{a^2}$ by the weight-three Gram formula. The second equals $W_{a^2}$ by the **algebraic verification** of (6) in the action paper. That calculation uses the [fifth trace modulo alternation](../../AxisMoments/FifthFromRanks.md) with a repeated entry. Polarize to obtain (1). Invoking the full reconstruction theorem here would be circular.

## 2. The symmetry calculation

Let $S,R_a$ be the two maps of [the reconstruction paper, §4](../../Papers/Recursion.md). Denote $Y(b,c)=b[-2]c$, and on pairs put

$$
\begin{aligned}
 H(b,c;d,e)&=(b_-c,d_-e)=(bc,de)+(bd,ce)-(be,cd),\\
 G_4(b,c;d,e)&=(Y(b,c),Y(d,e))\\
 &=H(b,c;d,e)+(b,d)(c,e)+(b,e)(c,d)+(bd,ce),\\
 J_a(b,c;d,e)&=(A b_-c,d_-e).
\end{aligned}
$$

All four labels are in $B$. The two Gram formulas are the mixed commutator rule at $(1,-1)$ and $(2,-2)$. On $Tu,Tv$ the symmetry defect in (4) of the reconstruction paper is

$$
 (u,([A,RT]+a_+T-Ra_-)v)=0
$$

by $RT=TR+6I$ on $V_3$, $[A,T]=a_-$ on $B$, and the mixed relations. On $Tu,Y(b,c)$ it is

$$
 2(u,([A,b_-]+[B_0,a_-]-(ab)_-)c)=0.
$$

Indeed $R Y(b,c)=3b_-c$, $a_+Y(b,c)=([A,b_-]+(ab)_-)c$ and $R[a_-,b_-]c=2([A,b_-]+[a_-,B_0])c$.

For the two remaining pair generators put $[ab|d|ce]=((ab)d,ce)$ and $(abc)=(ab,c)$. Write $R_a(b,c)$ for the value on the tensor $b\otimes c$. Applying $d[2]$ to it gives, after pairing with $e$,

$$
\begin{aligned}
 (R_a(b,c),Y(d,e))={}&G_4(b,ac;d,e)+G_4(ab,c;d,e)\\
 &+J_a(b,c;d,e)-J_b(a,c;d,e)\\
 &-H(b,c;d,ae)+H(b,c;ad,e)\\
 &+H(a,c;d,be)-H(a,c;bd,e).
\end{aligned}
$$

Here $[d[2],a_-]=[d[1],A]+(da)[1]$. Use (1) to substitute

$$
 J_b(a,c;d,e)=H(b,ac;d,e)+H(a,bc;d,e)+H(ab,c;d,e)-J_a(b,c;d,e).
$$

Expanding gives $2J_a(b,c;d,e)$ plus

$$
\begin{aligned}
 &(abd)(c,e)+(abe)(c,d)+(acd)(b,e)+(ace)(b,d)\\
 &+[ab|d|ce]+[ad|b|ce]+[cd|b|ae]+[ac|d|be]\\
 &-[bc|a|de]-[cd|a|be]-[ce|a|bd].
\end{aligned}
$$

This is unchanged by $(b,c)\leftrightarrow(d,e)$, proving the symmetry. An [independent check](fourth.py) goes directly through the fifth trace in all 32 assignments of the five labels to the scalar and primary summands.
