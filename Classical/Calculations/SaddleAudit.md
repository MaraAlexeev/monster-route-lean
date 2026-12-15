# Independent check of the two saddle spectra

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review of [SaddleSpectra](SaddleSpectra.md), 15 December 2026. **Pass** under the stated classical hypotheses and cited inputs. The five and nine possibilities concern the trace-4372 branch. The two-stress calculation works. There is a further consequence for **both mixed labels** using the project's quartic identity. In either mixed case one gets Moonshine or a peak line for the same Ising vector, hence a commuting charge-$7/10$ stress. A single peak leaves recognition open.

## Arithmetic

I ran [the script](saddle_spectra.py) and independently rebuilt the two cusp systems in memory. Through grade six the intrinsic coefficients are just
$$
 P_l-P_{l-rs}-P_{l-(m-r)(m+1-s)}
$$
with $P_l$ the partition numbers, zero for negative indices. The next positive shift is $m(m+1)-k\ge15$. I used the shift $(m-2r)(m+1-2s)/4$, generated the inverse eta powers by their logarithmic derivative, eliminated in a different order, and tested the surviving solutions against every rebuilt row. The 147 and 355 residue rows at cutoffs four and six give the same complete grade-two multiplicities as the script, including the zeros. Column counts including the vacuum are $70,112$ for $m=7$ and $91,147$ for $m=8$.

For the ground choices in table order, $A$ is $4,1,3$ and $5,2,5$ respectively. The other initial choice for $m=8$ is $(3,29)$ with $j=11$. It gives $A=1$, so only $w=0,1$ with the other parameters zero can survive the first bound. Already at cutoff four these give $x_{2,7}=-7171,-4511$ respectively. The grade-two count $196883$ includes the complementary stress and omits $p$. The missing line adds one to the signed trace. The second-cusp cutoff does retain all relevant original grades, including an odd half-step at the upper end.

## Why the fermion calculation works

Use the super extension $U\oplus F=K\otimes I$ and the reality argument in [TwoCharges](../AxisMoments/TwoCharges.md). The exchange of the two integral modules is unnecessary here. For $m=7,8$ the integral shifts belong to **negative** parity, unlike $m=5,6$. The inserted trace still gives $d=Jb$. One should not import the conclusion about eliminating negative labels. The one-dimensional bottom is $1_K\otimes\psi$. The $b$ mode of index one kills it by creation on $K$, and $z$ changes $I$-parity, so $p_1\psi=a\psi/2$.

For the potentially delicate restriction of $\psi_{-2}\psi$, use rationality of $\operatorname{Vir}(p)$ on each fractional ambient grading separately. The bottom is highest by grading. For three copies with complementary energies $d_1,d_2,d_3$, multiply the projected field by $x^{d_1+d_2-d_3}$ as in [TriangleSpectra](../AxisMoments/TriangleSpectra.md#virasoro-fusion-on-the-transverse-space). Jacobi with the even minimal model is unchanged and the $L^p_0$ commutator supplies the derivative law. This works on the super extension without a positive form on $F$. At output weight two every nontrivial descendant except $p$ would require an impossible top at weight one or another vacuum. Thus the two stated self-fusions give exactly the asserted support bound.

Put $N=a(1-a)$, $D=4a^2+N$, $B=a+1/2$, $\lambda=1-a/2$. Direct multiplication gives
$$
 He=2ae+z/2,\qquad Hz=z+2Ne+w,\qquad H^2e=De+Bz+w/2.
$$
In particular the zero component for $e$ really is $w/2$. The projection of $e$ onto $p$ is $ap/(2c)$. Comparing with the quadratic formula in the draft gives $d=3/7,5/9$ respectively and $\lambda/d=3/2$ in both cases. Hence $(e+r)p=2p$ and $q=e+r-p$ has $pq=0$, $q^2=2q$. Both charge pairs agree with the table. For $j=1$, $N=0$ forces $z=0$ by positivity in $U$.

## Additional mixed-label test

Assume $j=5$ at $m=7$ or $j=3$ at $m=8$. Write $W=\|w\|^2$ and $u=W/N^2$, the Ising quartic on $z/\sqrt N$. Apply [BabyMoments, equation (3)](../AxisMoments/BabyMoments.md#a-consequence-for-every-square) to $z$. It gives
$$
 (b,w^2)=\tfrac43(bz,wz)=\tfrac43\lambda W.
$$
Thus the first six moments $M_i=(e,H^i e)$ have only one unknown. The last is obtained by multiplying $H^2 e$ by $p$ and pairing back with $H^2 e$.
$$
\begin{aligned}
 M_0&=1/4,\quad M_1=a/2,\quad M_2=a^2+N/4,\quad M_3=2a^3+aN+N/4,\\
 M_4&=D^2/4+B^2N+W/4,\\
 M_5&=aD^2/2+DBN+B^2N+(B+\lambda/3)W.
\end{aligned}
$$
For a set of labels $S$ put $Q_S(t)=\prod_{k\in S}(t-h_k)$ and $R_S=(e,Q_S(H)e)-a^2Q_S(2)/(8c)$. This removes precisely the squared mass on $p$.

* At $m=7$ self-fusion of $(2,3)$ allows just $S=\{1,3,11,13,17\}$ off $p$ at this grade. Substitution gives $0=R_S=(43923/4302592)(u-1713/484)$. Solving the first five moments gives squared masses $31/840,3/50,1/10,1/25,1/150$ in the stated order.
* At $m=8$ self-fusion of $(3,3)$ allows labels $1,3,5,13,15,19,21$. For $S=\{1,5,13,15,19\}$ the polynomial is nonnegative on the entire list. Thus $R_S=(25721/45349632)(u-24465/6052)\ge0$. When label 19 is absent, replace 19 by 21 in $S$. This gives $R_S=(17051/45349632)(u-21315/4012)\ge0$.

All three bounds exceed $189/55$. Maximize the quartic on the full Ising half-energy sphere and apply [FourPeaks, test 1](../AxisMoments/FourPeaks.md). Unless recognition already follows, that maximum is $45/7$, giving the stated peak and charge-$7/10$ stress. In the last case the bound even exceeds $26/5$, putting $z/\sqrt N$ within $\pi/4$ of a peak line under the same nonrecognition assumption. Nothing here forces $z/\sqrt N$ itself to be stationary.
