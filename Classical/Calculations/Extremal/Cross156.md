# The missing cross contraction at weight five

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

This note assumes the positive real four-trace table of [Capacity §4](../../Papers/Capacity.md). It uses the graph reduction in [FifthFromRanks](../../AxisMoments/FifthFromRanks.md). For the proof using this identity see [the paper through weight five](../../Papers/ThroughFive.md).

## 1. A three-vertex tree reduces on the mixed pair

Let $B=\mathbb R\omega\oplus P$, $d=\dim P=196883$, $L_x y=xy$ in $B$, and $F_x y$ the primary product. Thus $ab=F_a b+(a,b)\omega/6$ for $a,b\in P$ and $\omega a=2a$. Use real ordered matrix entries and the Hilbert–Schmidt metric. On skew matrices let $Q$ be projection onto $\mathcal L$, the $845/3$ block of $K_0(H)=\sum_i F_{e_i}H F_{e_i}$. Let $N$ be the complementary skew block at $-1/3$. Thus $Q=(K_0+I/3)\operatorname{Alt}/282$, where $\operatorname{Alt}(H)=(H-H^t)/2$.

For skew matrices $H,K$ and $x\in P$ define, with $a,b,c,d'$ ranging over an orthonormal primary basis,

$$
\begin{aligned}
 A_x(H,K)&=\sum H_{ab}K_{cd'}(xa,c)(b,d'),\\
 J_x(H,K)&=\sum H_{ab}K_{cd'}(x(ac),bd'),\\
 J_{0,x}(H,K)&=\sum H_{ab}K_{cd'}(F_x F_a c,F_b d').
\end{aligned}
$$

Here $J$ uses the full products. Both scalar intermediate terms give $A/3$ by simultaneous reversal of the two skew pairs, and the double-scalar term vanishes. Hence $J=J_0+2A/3$. All three tensors are symmetric in $H,K$.

**Claim.** On $N\times\mathcal L$ one has $J=156 A$. On $N\times N$ the two tensors are linearly independent.

The Gram of $A,J_0$, summed over orthonormal bases of $P,N,\mathcal L$ and divided by $d$, is

$$
 \begin{pmatrix}
 1432709330/6627&667642547780/19881\\
 667642547780/19881&311121427265480/59643
 \end{pmatrix}.
$$

Its determinant is zero and the ratio of the off-diagonal to the upper left is $466/3$. Thus $\|J-156A\|^2=0$. When the second skew slot ranges over $N$ instead, the determinant is $19345872497530932072720/2209>0$.

**Certificate.** Run `python3 -B cross156.py` from this directory. The [script](cross156.py) imports the local [graph evaluator](../../AxisMoments/higher_graphs.py) and its local dependency [independent_hexagon](../../AxisMoments/independent_hexagon.py). The graph evaluator uses $C_{ijk}=\sqrt3(F_{e_i})_{jk}$ at a degree-three vertex and contraction at degree two. For summation over the second skew slot use

$$
1692 Q_{ab,cd'}=\delta_{ac}\delta_{bd'}-\delta_{ad'}\delta_{bc}
 +\sum_u(C_{acu}C_{bd'u}-C_{ad'u}C_{bcu}).
$$

For the first skew slot use $\operatorname{Alt}-Q$, and similarly for the second in the control. No additional factor of two is present. The $A$ tree has one cubic on $a,c,x$ and an edge $b,d'$. The $J_0$ tree has forks $a,c$ and $b,d'$ joined through the middle cubic with external input $x$. Join the two $x$ legs directly. For an entry containing $j$ copies of $J_0$, divide the result by $d\,3^{1+j}$ because the two trees together have $2+2j$ unscaled vertices. Projector weights already include the change of scale.

The program counts the degrees before evaluation. For the three entries on $N\times\mathcal L$, the counts at 2, 4, 6, 8, 10 cubic vertices are respectively 8, 20, 24, 16, 4. No graph exceeds ten vertices. The evaluator uses no installed special value. The fifth trace modulo alternation permits a transposition of two pentagon attachments at the cost of changing sign and adding shorter terms. Together with the four short trace rules this suffices for all closed graphs through twelve vertices by the last paragraph of FifthFromRanks.
