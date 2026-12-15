# The exact sign change obtained by triality

*AI-generated calculation, 15 December 2026. Conventions are those of [the flag construction](FromFlag.md) and [the frame bound](Frames.md). Right actions are used throughout.*

Let $e$ be **one of the twelve flag rows**. Thus $P(e)=0$ and $\theta(e)=0$. For any codeword $a$ put
$$
 f(a)=\theta(a)(e)=|a\cap e|/2\bmod2,\qquad \lambda_a=[a\cap e].
$$
The equality for $f$ follows by expanding $P(a+e)=(\theta(a)+[a\cap e])(a+e)$ and using $|a\cap e|$ even. In particular
$$
 P(a+e)=P(a)+f(a),\qquad
 f(a+d)=f(a)+f(d)+\lambda_a(d).
$$
Both $e$ and $\Omega$ are periods of $f$, and $\lambda_a(e)=\lambda_a(\Omega)=\lambda_a(a)=0$.

Write $q(a,b)=T_a Z_b$ on the spin space, with $u_d q(a,b)=(-1)^{b(d+a)}u_{d+a}$. Denote the full Pauli action by $\widehat q$. It acts trivially on the symmetric block, by conjugation on the signed short representatives and by $q\otimes I$ on the tensor. The claim is that
$$
 Y_e=X^{-1}\widehat{T_e}X
$$
is a coherent local matrix, with coordinate action $R_e$ multiplying coordinate $i$ by $(-1)^{e_i}$. On binary labels its action is
$$
 (a,b)\mapsto (a+p e+t\Omega,\ b+\lambda_a),\qquad
 p=b(\Omega),\quad t=b(e).
$$
Its action on the **signed** representative has an additional sign $(-1)^{f(a)+pt}$.

## The spin lift

Define $F$ in right-action notation by $u_d F=(-1)^{f(d)}u_d$, and set
$$
 D=\frac{I+T_\Omega+T_e-T_\Omega T_e}{2},\qquad S=FD.
$$
All fractions are legitimate in characteristic three. On the positive $T_\Omega$ space $D$ is the identity, and on the negative space it is $T_e$. The two involutions $F,D$ commute by the periods of $f$.

Conjugating $q(a,b)$ by $F$ adds the phase $f(d)+f(d+a)=f(a)+\lambda_a(d)$ on input $u_d$. Thus
$$
 q(a,b)^F=(-1)^{f(a)}q(a,b+\lambda_a).
$$
On a simultaneous eigenspace where $T_\Omega,T_e$ have eigenvalues $(-1)^j,(-1)^k$, the operator $D$ multiplies by $(-1)^{jk}$. The phase $Z_b$ changes the indices to $j+p,k+t$. Hence the two occurrences of $D$ in $D Z_b D$ give exponent $jt+kp+pt$. Since $D$ commutes with translations,
$$
 q(a,b)^D=(-1)^{pt} q(a+p e+t\Omega,b).
$$
Adding $\lambda_a$ changes neither $p$ nor $t$. This gives the claimed signed conjugation formula for $S$.

## Direct verification on all three blocks

The triality rules, with the short labels in their positive representatives, are
$$
 A_{ij}\longmapsto B_{ij}+C_{ij}\longmapsto B_{ij}-C_{ij}\longmapsto A_{ij},\qquad
 W_{d,i}\longmapsto (-1)^{P(d)}M_{d,i}\longmapsto (-1)^{d_i}N_{d,i}\longmapsto W_{d,i}.
$$
Here $M_{d,i}=(u_d+u_{d+\Omega})\otimes u_i$ and $N_{d,i}=(u_d-u_{d+\Omega})\otimes u_i$. For these formulas one may use any $d$, since $M$ is unchanged and $N$ negated upon replacing $d$ by $d+\Omega$. On the middle block $\widehat{T_e}$ acts on label $(a,b)$ by $(-1)^{b(e)}$.

**Pairs.** The action of $\widehat{T_e}$ fixes $A_{ij}$ and multiplies both $B_{ij},C_{ij}$ by $\eta=(-1)^{e_i+e_j}$. Thus $Y_e$ fixes $B+C$, acts by $\eta$ on $B-C$ and on $A_{ij}$, and fixes every diagonal coordinate. This is the symmetric square of $R_e$ on the symmetric block, and swaps the pair labels exactly when $e_i\ne e_j$, with no sign. This agrees with conjugation by $S$.

**Singletons and tensor.** Substitution in the three-cycle gives
$$
\begin{aligned}
 W_{d,i}Y_e&=(-1)^{e_i}W_{d+e,i},\\
 M_{d,i}Y_e&=(-1)^{f(d)+e_i}M_{d,i},\\
 N_{d,i}Y_e&=(-1)^{f(d)+e_i}N_{d+e,i}.
\end{aligned}
$$
Indeed $X^{-1}$ takes $W$ to signed $N$ and $N$ to signed $M$, both translated by $e$, whereas $M$ goes to signed $W$ on which the Pauli sign is $(-1)^{f(d)+e_i}$. In the $N$ row the additional exponent is $P(d)+P(d+e)=f(d)$. The tensor rows are precisely $S\otimes R_e$. For a singleton label, $p=1$, $t=f(d)+e_i$ and $\theta(d+e)=\theta(d)+[d\cap e]$. Thus the singleton row agrees with the signed conjugation formula.

**Octads.** Fix an octad $d$ and let $A=d\cap e$. The triality block is $JH$, with $J$ diagonal of signs $(-1)^{|E|/2}$ and $H$ the involutory Fourier matrix with entries $(-1)^{|E\cap F|}/8$ on even subsets modulo complement. Here $\widehat{T_e}$ acts diagonally by $(-1)^{f(d)+|E\cap A|}$. The two copies of $J$ cancel in the conjugate. Fourier conjugation converts the character to translation by $A$. Thus
$$
 D_{d,E}Y_e=(-1)^{f(d)}D_{d,E+A}.
$$
For the corresponding Pauli label $p=0$, $t=f(d)+|E\cap A|\bmod 2$, and $|E+A|/2=|E|/2+t\bmod2$. Its new phase is $\theta(d)+[E+A]$. This also agrees exactly with the signed conjugation formula.

Finally the Euclidean lines attached to all three families transform under $R_e$ as shown by the label permutations. For pairs this follows from the signs of the two endpoints, for octads from flipping the signs on $d\cap e$, and for singleton lines from replacing $d$ by $d+e$. All three blocks now agree, so $Y_e$ normalizes the full Pauli group with the stated action. The twelve basis rows realize all eleven independent sign changes modulo $\Omega$. No lift formula for arbitrary $e$ is needed.

[The independent computation](sign_lift.py) checks the predicted destination and sign for all $12\cdot98\,280$ middle-block entries. It multiplies the 64-dimensional octad matrices and uses the displayed permutation cycles on the paired and singleton labels. This supplements the algebraic calculation of the spin lift.
