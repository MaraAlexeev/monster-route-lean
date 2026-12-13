# A resonance test with one current

[Overview](../PhysicalSelection.md) · [Thermal comparison](ThermalSign.md) · [Earlier supersymmetry argument](WhyTwentyFour.md)

**Theoretical proposal for review · 12 December 2026.** The finite-size calculation is classical mathematics about a chiral model. A physical implementation would need additional assumptions. No experiment on a physical sample has been made here.

## What to look for

A weak probe can exchange an excitation with a system when the two energies agree. Suppose the conversion remains visible compared with the level spacing as the system grows. Can the two energies stay matched when the propagation speed of just one current is changed and the rest of the system compensates?

Under the hypotheses below this happens precisely for the Leech source and Moonshine orbifold. The test uses no prior choice of the number of currents, no measurement of the ground-state multiplicity and no assumption that an independent factor is absent. The compensation and the kind of probe matter.

## The two conditions

Start with the bosonic theories $V,W$ and involution $g$ in [FirstTwist](FirstTwist.md#the-problem). In particular $V_1\ne0$, $W_1=0$. Let $U=V^g$. Alongside these bosonic theories there is a spin theory with even states $U$ and odd states the half-integral part of $V(g)$. This is the third extension of the common algebra in [Höhn and Möller, §3.3](https://arxiv.org/pdf/2303.17190#page=18). For the physical reading assume this spin theory is available as a unitary chiral edge and allows the stated local coupling.

Choose a normalized Hermitian current $a$ of the original source. Its square gives a common stress $T_a={:aa:}/2$ of central charge one, although $a$ itself was removed. Let $T$ denote the total stress, with central charge $c$.

1. Couple a same-direction, free Majorana probe $\psi$ to a normalized real lowest odd field $X$ by a spatially uniform perturbation proportional to $i\psi X$. At matched velocities require the first-order conversion amplitude, measured in level spacings per unit bare coupling, to stay nonzero as circumference grows.
2. Change the system Hamiltonian by a small multiple of the zero mode of $A_a=T_a-T/c$, leaving the probe alone. Require the **uncoupled resonance** to remain centered at the same energy relative to the vacuum, without retuning the probe.

The second condition fixes a particular perturbation independent of the sign information. The two commuting energy parts have velocities $1+\epsilon(1-1/c)$ and $1-\epsilon/c$. Their central-charge-weighted sum stays $c$. Hence their vacuum Casimir term is unchanged. The first derivative of $1/v_a+(c-1)/v_{\mathrm{rest}}$ vanishes at $\epsilon=0$ as well. This combination governs the leading heat capacity in the conformal regime. One can simply define the perturbation by keeping the vacuum shift fixed. An uncompensated velocity change would detune even Leech.

## Derivation

Let $s$ be the weight of $X$. On a circle of circumference $\ell$ in the antiperiodic sector compare $\psi_{-s}|0\rangle$ with the state $|X\rangle$. They have the same energy and momentum before the change of velocities. The zero spatial Fourier mode of the coupling connects them by the Majorana contraction and the state-field correspondence. The lowest odd state is primary for the total stress. Integrating the product field multiplies the scale $\ell^{-s-1/2}$ by $\ell$. Dividing by the level spacing proportional to $1/\ell$ gives the dependence

$$
\ell^{3/2-s}.
$$

The argument uses first-order finite-size scaling. See [Read on perturbations of chiral edges](https://arxiv.org/pdf/0711.0543#page=5) for the distinction between power counting and exact marginality. A point coupling would have different scaling.

Every twisted state has weight at least $3/2$ by the [half-mode argument](FirstTwist.md#proof). Thus the first condition forces $s=3/2$, which is also the full twisted ground weight.

Now every original current has half-integer modes. On a twisted ground state the current stress has energy exactly $1/16$ in each normalized direction. To see the constant directly, write $L_n^a$ for its Virasoro modes. On a ground vector $v$,

$$
L_{-1}^av=\tfrac12 a_{-1/2}^2v,\qquad
L_1^av=0,\qquad [L_1^a,a_{-1/2}]=\tfrac12 a_{1/2}.
$$

Since $[a_{1/2},a_{-1/2}]=1/2$, applying $L_1^a$ to the first equation yields $2L_0^av=v/8$. Compare [Dolan, Goddard and Montague, §5.3](https://arxiv.org/pdf/hep-th/9410029#page=33).

In units of the original level spacing the detuning per unit perturbation is therefore

$$
d=\frac1{16}-\frac{3}{2c}.
$$

The same formula holds on every ground polarization. There is no unknown matrix element. Zero detuning forces $c=24$. The original currents commute since their brackets would have survived. The [small-charge theorem of Dong and Mason](https://arxiv.org/pdf/math/0203005#page=3) gives the Leech theory. Reversing its currents gives inversion up to conjugacy and its orbifold is Moonshine. Conversely the Leech twist begins at $3/2$ and has zero detuning for every $a$.

## What can break the prediction?

For the [coupled example](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) and for Leech with an untouched Moonshine factor, $c=48$. Both have $s=3/2$ yet $d=1/32$. Thus either extra sector can be detected without counting all its states.

At weight $3/2$ the probe excitation and the chosen $X$ form a two-state block for the ideal zero-mode Hamiltonian. Indeed the even target has no weight-one state and the probe has a single state at $3/2$. Only the chosen direction in the odd multiplet couples. After subtracting the common energy and absorbing normalization in $\lambda$ the matrix and the maximum transition probability are

$$
\begin{pmatrix}0&\overline{\lambda}\\ \lambda&\epsilon d\end{pmatrix},
\qquad
P_{\max}=\frac{4|\lambda|^2}{4|\lambda|^2+\epsilon^2d^2}.
$$

At a small fixed nonzero $\epsilon$, the peak survives arbitrarily weak coupling only for $d=0$ if one can wait for a full oscillation. At fixed coupling the derivative of this probability at zero perturbation vanishes in both examples. Measuring just that derivative would give a false positive. Measure the uncoupled detuning or use multiple small couplings at fixed detuning control.

The perturbation tests a particular direction in the stress space. It makes no claim of protection against arbitrary changes of the apparatus, dissipation, other relevant couplings or finite measurement bandwidth. If a physical system only gives access to the projected bosonic theory, this probe is unavailable.

## A stronger symmetry interpretation

One can require the **average** twisted ground energy to be stationary under every common weight-two density orthogonal to $T$. This is a conformal 2-design test on the lowest multiplet because $U_1=0$. See [Höhn, Theorem 2.4](https://arxiv.org/pdf/math/0701626#page=7). The preceding $A_a$ already suffices for necessity when the probe is visible.

For Leech, traceless oscillator quadratics have zero ground action by polarization of the single-direction calculation. The remaining weight-two states of the inversion-fixed algebra are momentum waves on pairs $\pm\alpha$ of squared length four. For each such pair choose $b$ in Leech with $(b,\alpha)$ odd. This is possible by unimodularity since $\alpha$ cannot be twice a lattice vector. The lattice character $(-1)^{(b,p)}$ on momentum $p$ commutes with inversion and negates the wave. It acts by conjugation on the unique twisted module, so that wave has zero trace on the lowest space. This proves stationarity of the average. Individual energies can still split under these more general changes.

The stronger condition concerns a multiplet average. The older [supersymmetry proof](WhyTwentyFour.md) requires an actual supercurrent whose square recovers the full stress. Neither condition follows from the definition of an orbifold.
