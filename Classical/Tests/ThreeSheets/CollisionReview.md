# Can the first odd response vanish by local physics?

**Verdict.** The local chiral calculation permits the inverse square root. There are actual scalar controls in Moonshine, including one with primary probes whose lower amplitude vanishes identically on a family of connected three-sheeted covers. These rule out a cancellation deduced solely from local sewing, the missing weight-one states, tangency and exchange symmetry. They use additional insertions. Whether the particular closed vacuum difference, or the single-primary section, annihilates the odd state remains open.

## The local calculation

Work at fixed ordinary center $z$, with cuts, sheet labels and an identity-channel normalization. The two new branch values are $z\pm2\sqrt q$, so their separation $\delta$ satisfies $\delta^2=16q$. Strip the leading chiral two-point factor $\delta^{-2h}$, $h=c/16$. The twist and dual twist exchanging copies $i,j$ then give
$$
1+\frac{\delta^2}{16}(T_i+T_j)(z)+O(\delta^3).
$$
Indeed their active stress tensor has central charge $2c$, giving coefficient $2h/(2c)$. Single-copy weight-two primaries have zero one-point function on the two-branch sphere, and $V_1=0$ excludes products of currents. The spectator is the identity. See [Chen–Zhang, §§2–3](https://arxiv.org/pdf/1309.5453#page=10) for the replicated Ward calculation and [Gui, Theorems A–B](https://arxiv.org/pdf/2111.04662#page=8) for the cover and sewing correspondence. Only the coefficient through $\delta^2$ is used.

Place the old branch at zero, $x^2=z$. Subtract the channels $(+,3)$ and $(-,3)$. The $q$ coefficient becomes
$$
T_+(z)-T_-(z)=\frac{T(\sqrt z)-T(-\sqrt z)}{4z}.
$$
The two Schwartzians coincide. When the sheet trace vanishes, the joined-pair response is minus the omitted-sheet coefficient in this Ward convention. Reversing the contrast reverses the sign. Acting on the cover vacuum gives
$$
\frac{1}{2\sqrt z}L_{-3}\mathbf1+O(\sqrt z).
$$
Here $L_{-1}\mathbf1=0$ removes the lower odd mode. Nothing in $V_1=0$ kills $L_{-3}\mathbf1$. Compare the [Barron–Dong–Mason cycle construction](https://arxiv.org/pdf/math/9803118#page=15). The exterior functional $\langle0|L_3$ pairs to $c/\sqrt z$ since $[L_3,L_{-3}]=6L_0+2c$, while $\langle0|$ pairs to zero. Non-nullity cannot determine a closed-surface matrix element.

## Checks on the proposed stress probe

For $f=N/D=t(t^2-5)/(t^2-1)$, $P=t^4+2t^2+5$, the proposed $B$ passes. Use $T(\infty)=\lim_{t\to\infty}t^4T(t)$ and derivatives in the global cover chart. At $c=24$ the two-point function gives
$$
Q(t)=3-6\big((t-1)^{-4}+(t+1)^{-4}\big)
       +8\big((t-1)^{-5}-(t+1)^{-5}\big).
$$
Writing $y=t^2$, multiplication by $D^5$ gives $P(3y^3-21y^2+45y+5)$, exactly the proposed expression. The cubic reduces modulo $P$ to $28(3y+5)$, so the four simple zeros of $f'=P/D^2$ are simple zeros of $Q$. At the roots of $N-zD$, $Q/f'^2=(5+tz+2z^2)/(N-zD)'$. The sum vanishes by polynomial interpolation. The odd coefficient is nonzero at all four branch values.

One caveat matters. $\langle B\rangle=0$ kills the Schwarzian of the **measured** tensor. The probe itself is a combination of descendants of different weights. To insert it at the target mark use the full change from each chosen cover coordinate to $1/f$, including scalar and derivative corrections, then hold those local data fixed under sewing. Reusing the numerical coefficients in arbitrary target frames is unjustified.

## A second control with primary fields only

Use fourteen of the [48 commuting Ising factors in Moonshine](https://arxiv.org/abs/q-alg/9707008). Let $E_i$ for $1\le i\le7$ be normalized differences of the stress tensors in disjoint pairs. Each is a weight-two primary for the total Virasoro algebra. The central terms cancel and their two-point functions are $(s-t)^{-4}$. Products from disjoint factors at the same point are primary and their sphere amplitudes factor.

Take a simply branched rational function $f=A/B$ of degree three. Write $a_1,a_2,a_3$ for the simple zeros, $a_4,a_5,a_6$ for the simple poles, and $k,l$ for two distinct lifts of a third ordinary value. Choose a sphere chart making all these points finite. Insert $E_i$ at $a_i$, put $U=E_1E_2E_3$, $W=E_4E_5E_6$, and insert $U\otimes W-W\otimes U$ at $(k,l)$. With monic $A,B$ the amplitude is
$$
G=A(k)^{-4}B(l)^{-4}-A(l)^{-4}B(k)^{-4}=0
$$
throughout this family because $f(k)=f(l)$. A constant rescaling of $f$ is harmless. Let $H$ be either common term. The [sphere Ward identity](https://arxiv.org/pdf/hep-th/9108028#page=14) gives the actual stress correlator
$$
Q_{kl}(t)=4H\,\frac{f'(t)}{f(t)}
           \left(\frac1{t-l}-\frac1{t-k}\right).
$$
Indeed the double poles multiply $G=0$, and the simple-pole residues are the eight partial derivatives of $G$. This has a simple zero at each ramification point. Its trace is a quadratic differential on the target with at most simple poles at the three marked values, hence zero. This supplies a scalar response with the required tangency and all four odd singularities.

**Even the external probes can be symmetrized.** At the three target marks independently symmetrize the tensors
$$
(E_1E_7,E_2,E_3),\quad(E_4,E_5,E_6),\quad
(UE_7,W,1)-(WE_7,U,1).
$$
Parentheses denote tensor slots. For each assignment the extra pair multiplies the vanishing $G$. Summing assignments in target frames gives, up to a common nonzero factor, the stress coefficient
$$
\frac{f'(t)}{f(t)}
\sum_{k<l} C_{kl}(b_k-b_l)
\left(\frac1{t-l}-\frac1{t-k}\right),\quad
b_k=\sum_{i=1}^3\frac{1}{f'(a_i)^2 f'(k)^2(a_i-k)^4},
\quad C_{kl}=\frac{H_{kl}}{(f'(k)f'(l))^6}.
$$
The sum uses all three lifts at the third mark. The extra two-point function gives $b_k$ and exchanging $k,l$ gives the subtraction. $H_{kl}$ is the preceding common term. For three real fibers $C_{kl}>0$. The residues of the sum in parentheses cannot all vanish unless the $b_k$ are constant, by taking the residue at a maximum. For example take $f=t(t^2-3)/(1-t^2/10)$, moving infinity by a real change of chart. Approach a simple critical value from the side with three real lifts. Two $b_k$ diverge and the third stays bounded. The rational sum has three possible simple poles and decays as $t^{-2}$, so at most one critical zero of $f'$ gains extra multiplicity. This still leaves a **resolved** choice of colliding pair.

## Limits and scope

* Extract the linear coefficient for $|\delta|\ll|z|$ before moving $z$ to zero. At fixed $q$ a branch can meet the old branch and change channel. Even the scalar $q/\sqrt z$ is small along $q=o(z^2)$ and has unbounded first coefficient.
* For a lower scalar $G$ and first response $G_q$, a unit $u(z,q)$ contributes $u_q(z,0)G$ as well as $u(z,0)G_q$. At a zero the former disappears, provided a vacuum comparison uses common units through first order. Divide by the latter frame factor at each ordinary $z$. A change such as $q=z^2q'$ can hide a pole and changes the test.
* Summing the two choices projects away their odd part. Simultaneous relabeling of an entire marked cover transports the chosen pair. It does not identify the two choices with the rest of the data fixed. Local symmetry of the external probes in the example does not symmetrize the measured contrast. A full orbifold sum or an absolute square is a different observable.

The remaining requirement is a global constraint on the exterior vacuum functional evaluated on the fractional descendant, with the correct common normalization. Equality of lower values gives no such matrix element by itself.
