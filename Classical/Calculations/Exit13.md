# The extra line rules out equality

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, 15 December. Assume [ThresholdRows](ThresholdRows.md), [the grading lift](ThirteenPI.md) and [the remaining rows](OtherRows.md). Write $C_a$ for multiplication on $X$ by $c_a=a^2-2(a,a)e$. The four-linear polarization of $(c_a,c_a)$ is fully symmetric by [BabyMoments](../AxisMoments/BabyMoments.md).

**A square of the cubic value larger than $3364/2673$ now suffices to give Moonshine, conditional on the previous inputs.** In particular the old equality $108/85$ is excluded under failure of recognition. This still requires the initial charge-$7/10$ stress and a sufficiently large cubic value on the resulting 1,938-dimensional unit sphere.

## A three-dimensional calculation

At $n=13$, choose the center as in [OtherRows](OtherRows.md). The unit vectors $v,y,x$ are orthogonal as their $p$ energies are $3/2,1/10,0$. The high-dimensional step has supplied the following squares:
$$
 c_v=\tfrac{30}7p,\qquad
 c_y=\tfrac27p+B m_y+\tfrac{D}{14}r,\qquad
 c_x=\tfrac54(d+r).
$$
Here $B^2=108/85$, $D=392/17$, $\mu=3/7$ and $m_y=c(v,y)$. The stress $d$ kills $v,y$ and acts on $x$ by $7/16$. The $r$ energies are $0,7/5,17/16$, and multiplication by $m_y$ sends $v,y,x$ to $\mu y,\mu(v+By),0$ by [MarkedCheck](MarkedCheck.md). Thus
$$
\begin{array}{c|ccc}
 &v&y&x\\\hline
 C_v&(45/7)v&\mu y&0\\
 C_y&\mu(v+By)&\mu Bv+(1713/595)y&(7/4)x\\
 C_x&0&(7/4)y&(15/8)x
\end{array}
$$
By full symmetry the trilinear map $(a,b,w)\mapsto c(a,b)w$ is symmetric, where the right-hand side means multiplication of the vector $c(a,b)$ by the third input. Its only term with three distinct basis vectors is zero since $m_y x=0$. Consequently the full gradient belongs to this three-space at every point of it.

For $s=t v+y+u x$ with $tu\ne0$, the three components of $C_s s$ divided respectively by $t,1,u$ are
$$
 \tfrac{45}7 t^2+3\mu+\mu B/t,\qquad
 3\mu(t^2+tB)+\tfrac{1713}{595}+\tfrac{21}4 u^2,\qquad
 \tfrac{21}4+\tfrac{15}8u^2.
$$
Choosing $t=B/12$ and $u^2=56/85$ makes all three equal to $441/68$. Since $\|s\|^2=567/340$, the normalized stationary value on the **entire** Ising half-energy space is
$$
            \frac{441/68}{567/340}=\frac{35}9 .
$$

This value lies strictly between $189/55$ and $45/7$. More explicitly, the associated stress has charge $9/(2\cdot35/9)=81/70$ and the construction in [FourPeaks](../AxisMoments/FourPeaks.md) at minimal index five gives perpendicular stresses of charges $4/5$ and $6/7$. Either suffices by [TwoCharges](../AxisMoments/TwoCharges.md) and its recognition inputs. This contradicts failure of recognition. The next possible square $32/27+392/(27\cdot11\cdot18)=3364/2673$ occurs at index fourteen.

## What made the difference

The five multiplicities and eleven nonzero masses at thirteen give exactly consistent totals. The **zero** masses, together with the extremal dimension of the sign they define, give another stress. Its joint spectrum with the old ones supplies one new line outside the 1,938-dimensional space. Varying along that line is what makes the stationary value $35/9$ accessible. Merely checking more equations on the original maximizing direction could miss this possibility. The [two independent](OtherRowsAudit.md) [adversarial checks](Exit13Review.md) also give short hand calculations for the 52-state step.
