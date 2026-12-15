# Two moves from thirteen points

**1. Draw the plane.** Use indices modulo 13. Put $P_r$ on $L_s$ if $r+s\in D=\{0,1,3,9\}$. Omit $P_0,L_0$ to get 24 positions. Write $I=D-\{0\}$, and let $J_i$ be the retained lines through $P_i$. Use twelve binary rows

$$
 b_i=\begin{cases}
 \{P_j:j\in I-\{i\}\}\cup J_i\cup J_0&i\in I,\\
 \{P_j:j\in I\cup\{i\}\}\cup J_i&i\notin D.
 \end{cases}
$$

Identify a bit string $d$ with the sum of its rows. Write $\Omega$ for the all-ones codeword, $P(d)=|d|/4\bmod2$, $[E]_i=|E\cap b_i|\bmod2$, and $\theta(d)=\sum_{i<j}d_i d_j[b_i\cap b_j]$ using row coefficients in this last sum.

**2. Rotate the bits.** On the basis $e_d$ of 4,096 strings let $T_i$ flip bit $i$ and $Z_i$ negate if bit $i$ is set. Subscripts that are bit strings specify products over their set bits. Act on the right. Put $p_0=1,\ s_0=\prod_{i=1}^{12}s_i$. For $i\in I$ use $(p_i,s_i)=(T_i,Z_i)$. On each retained line through $P_0$ with remaining points $i,j,k$ use $(p_i,s_i)=(Z_i,T_i Z_jZ_k)$ cyclically. Define

$$
 \phi(p_i)=p_{12}p_{i-1},\quad\phi(s_i)=s_{i-1},\qquad q(d,E)=T_d Z_{\theta(d)+[E]}.
$$

**3. Make a signed basis.** Each symbol has a bit operator and a line in 24 dimensions. The $u_i$ are unit coordinates and $d(i)$ is the indicator of position $i$. Take one representative of each complementary pair where indicated.

| Symbol | Operator | Line vector |
|---|---|---|
| $B_{ij},C_{ij}$ for $i<j$ | $q(0,\{i,j\}),q(\Omega,\{i,j\})$ | $4(u_i-u_j),4(u_i+u_j)$ |
| $D_{d,E}$, $\lvert d\rvert=8$ | $q(d+\tfrac{\lvert E\rvert}{2}\Omega,E)$ | $2\sum_{i\in d}(-1)^{1_{i\in E}}u_i$ |
| $W_{d,i}$, $d\bmod\Omega$ | $q(d+(P(d)+d(i))\Omega,\{i\})$ | $\sum_j(-1)^{d(j)}(1-4\delta_{ij})u_j$ |

In the middle row take even subsets $E\subset d$ up to complement in $d$. Permute the 98,280 symbols with the sign of the operator image under $\phi$, giving $L$. Let $R$ be the orthogonal map permuting their lines accordingly, and $S$ the orthogonal map satisfying $aS=S\phi(a)$ for all bit operators $a$. Choose signs so $R^{13}=S^{13}=1$.

**4. Act modulo three.** Use symmetric matrices with elementary basis $A_{ij}$ (both entries off the diagonal), the symbols above and the tensor basis $M_{d,i},N_{d,i}=(e_d\pm e_{d+\Omega})\otimes u_i$, respectively. Reduce the dyadic entries modulo three. The first move is

$$
 U=\operatorname{Sym}^2 R\ \oplus\ L\ \oplus\ (S\otimes R).
$$

The second move $X$ fixes $A_{ii}$, cycles the following triples and acts on each eight-set by the sum over the same even subsets modulo complement.

$$
 (A_{ij},B_{ij}+C_{ij},B_{ij}-C_{ij}),\qquad
 (W_{d,i},(-1)^{P(d)}M_{d,i},(-1)^{d(i)}N_{d,i})
$$
$$
 D_{d,E}X=\frac{(-1)^{|E|/2}}8\sum_F(-1)^{|E\cap F|}D_{d,F}.
$$

**Check.** Starting at $A_{P_1,L_{12}}$, the first return under $UX$ takes 70 steps. The dimension is $300+98\,280+4\,096\cdot24=196\,884$. This sheet specifies the moves. The existence of the lifts and identification of the group are proved separately.
