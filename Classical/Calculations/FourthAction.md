# The same description on the symmetric pairs

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for review, December 15. Use the hypotheses of [PhysicalAction](PhysicalAction.md), the four mixed primary trace laws and [RankIdentity](../AxisMoments/RankIdentity.md). At weights three and four there are large spaces of primary vectors represented, respectively, by skew and symmetric matrices on the primary weight-two space $P$. In both cases a weight-two primary acts, after projection, by **compressing the sum of its two actions on the matrix indices**. The factors differ.

Write $P_i$ for the weight-$i$ primary space, $P=P_2$, $F_x$ for primary multiplication on $P$, $L_x$ for full multiplication on $V_2$, and $o(x)=x_{(1)}$. Denote by $\Pi_3,\Pi_4$ the projections on matrix spaces specified below. For real $x\in P$ the compressions of $o(x)$ are
$$
 \begin{array}{c|c|l}
 &\text{dimension}&\text{action on the matrix }H\\ \hline
 P_3&21,296,876&\frac{141}{52}\Pi_3(F_x H+H F_x)\\
 P_4&842,609,326&3\Pi_4(F_x H+H F_x).
 \end{array}
$$
For the scalar input $j=\omega/2$ the actions are $3I/2,2I$, respectively. The first line is proved in [PhysicalAction](PhysicalAction.md), with $\Pi_3$ the projection onto the commutator span. The second is proved here. These are **compressions**. The operators need not preserve the spaces before projection.

## 1. The symmetric space

Use an orthonormal basis of $P$ and let $a,b,c,d$ also denote its vectors. Take $G$ the symmetric matrices perpendicular to $I$ and all $F_z$ on which $\sum_a F_a H F_a=(155/3)H$, and let $\Pi_4$ project to $G$. Extend the matrices by zero on $j$. Use mode indices without parentheses. For $H,K\in G$ put
$$
       \Phi(H)=\sum H_{ab} a_{-1} b .
$$
By RankIdentity, $\Phi/\sqrt{54}$ is an isometry onto $P_4$. The full multiplication identities are
$$
 \sum H_{ab} ab=0,\quad \sum H_{ab}a(bc)=52 Hc,\quad
       (u_{-1}v,\Phi(H))=54 (u,Hv)\quad (u,v\in V_2).
$$
The second equation is the eigenvalue $155/3$ plus $1/3$ from the scalar intermediates, with no scalar output since $H\perp F_z$. The last follows by pairing the full mode Gram in RankIdentity with $H$.

## 2. Passing through weight three

As in PhysicalAction identify $W_b c$ with the primary part of $b_0 c$. For $b\in P$ one has
$$
                   b_2\Phi(K)=2\sum K_{cd} W_{bc} d.                 \tag{1}
$$
Indeed $b_2\Phi(K)$ is primary by the positive Virasoro commutators and grading. The $L_1$ commutator vanishes, $V_1=0$ and $b_5\Phi(K)=0$ by orthogonality to the derivatives of $b$.

Commute $b_2$ through $c_{-1}$ and project. The commutator is $(b_0 c)_1+2(bc)_0$. In $b_0 c$ the derivative correction contributes $-(bc)_0/2$, while $(W_b c)_1d$ agrees with $d_1 W_b c$ modulo derivatives by skew symmetry. This gives
$$
 b_2\Phi(K)=\tfrac12\sum K_{cd}\big(T_d W_b c+3W_{bc}d\big).
$$
Polarizing transport gives $T_d W_b c+T_b W_d c=2W_{bd}c+W_b(dc)+W_d(bc)$. Sum with $K_{cd}$ using symmetry, $\sum K_{cd}dc=0$, and $W_d(bc)=-W_{bc}d$. This proves (1).

## 3. The remaining contraction

Write
$$
 U=\operatorname{tr}(H K L_x),\qquad
 J=\sum H_{ab}K_{cd}\,(x,(bc)(ad)).
$$
Apply $x_1$ to $a_{-1}b$. The terms $(xa)_{-1}b$ and $a_{-1}(xb)$ together give $108U$ on pairing with $\Phi(K)$ and summing. The other term $(x_0a)_0 b$ contributes
$$
 -\sum H_{ab}(W_x a,b_2\Phi(K))
 =-2\sum H_{ab}K_{cd}\big((x(bc),ad)-(xd,a(bc))\big)
 =-2J+104U
$$
by skew symmetry modulo derivatives, (1) and §1. Hence the answer before normalizing is $212U-2J$.

For primary $x$ one has the table-only identity $J=-56U$. Here is a short finite certificate. Put $V=J-2U/3$ to allow only primary intermediates in $bc,ad$. Sum the Gram of $U,V$ over orthonormal bases of $P,G,G$ and divide by $\dim P$. The [exact contraction check](fourth_action.py) gives
$$
       \frac{1076279204}{369}
       \begin{pmatrix}1&-170/3\\ -170/3&(170/3)^2\end{pmatrix}.
$$
Thus $V+(170/3)U$ has squared norm zero, as required. To reproduce the sum, each of the two matrix slots contributes the projector
$$
 \Pi_4=\tfrac1{162}\left[
  (\mathcal K+7I)\operatorname{Sym}
   -\tfrac{13865}{196883}|I\rangle\langle I|
   -\tfrac{2704}{13858}\sum_a|D_a\rangle\langle D_a|\right],
 \quad D_a=\sqrt3 F_a,\quad\mathcal K(H)=\sum_a D_a H D_a.
$$
This formula follows by evaluating on the four symmetric summands from RankIdentity. Each entry requires 36 closed contractions with at most fourteen cubic vertices, reduced by the same short-cycle method as in GlobalSeven. The other slot pairs the two copies of $x$ directly. Hence
$$
  \tfrac1{54}(x_1\Phi(H),\Phi(K))
        =6U=3(F_x H+H F_x,K).
$$
This proves the second line. For comparison at $x=j$ one has $J=52U$, giving the required scalar two.

## 4. A test with positive energies

For a stress $e$ of charge $c$, set $t=c/12$. Since $e-tj$ is primary and $0\le e_1|_{V_4}\le4I$, each unit Frobenius matrix $H\in G$ satisfies
$$
       \frac{2t}{3}\le\operatorname{tr}(H^2 L_e)\le\frac{2+2t}{3}.
$$
Indeed the physical expectation is $6\operatorname{tr}(H^2 L_e)-4t$. For a proper nonzero stress this rules out $H\in G$ supported entirely on its zero-energy or two-energy spaces. Whether the bound adds a useful obstruction to the general existence problem is open. The two primary compressions do not reconstruct a VOA on an arbitrary multiplication table.


**Independent check.** [PhysicalAudit](PhysicalAudit.md) checks both primary compressions and derives further restrictions by retaining the contributions from descendants.
