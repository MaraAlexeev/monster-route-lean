# How much of a symmetry can a hot system reveal?

[Physical question](../PhysicalSelection.md) · [Twisted spectrum bound](FirstTwist.md) · [Coupled example](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) · [Calculation](thermal_sign.py)

**Classical proposal for review · 12 December 2026.** AI-generated. The comparison below is a mathematical result for a specified measurement and resource convention. It does not establish a law that selects a theory in nature.

## One question in place of three rankings

Use the setting of [the first current-free twist](FirstTwist.md). The source is a strongly rational, unitary, holomorphic bosonic theory with currents. A type-zero involution $g$ has a positive twisted ground weight and gives a current-free orbifold. We allow independent tensor factors.

At a common dimensionless inverse temperature $t$, take one independent Gibbs preparation. Determine whether all the current charges vanish. If they do, measure the sign of $g$. Otherwise record a blank. **How much evidence against equal odds do we obtain per unit of entropy of the complete source?**

The high-temperature answer singles out Leech inversion, with Moonshine as its orbifold. The choice of experiment and the cost assigned to a preparation matter. The same comparison can reverse under a change of resources.

## Why ignore the charged states?

Write $\rho_t$ for the normalized Gibbs state with weight $\exp[-2\pi t(L_0-c/24)]$, and $P_0$ for projection to zero total charge vector. A nonzero charge $Q$ and its opposite are interchanged by $g$. On their sum the two signs are equally frequent at each energy. Thus

$$
\mu=\operatorname{Tr}(\rho_tg)=\operatorname{Tr}(\rho_tP_0g),\qquad
p=\operatorname{Tr}(\rho_tP_0).
$$

The projection commutes with $g$. No simultaneous measurement of a particular nonzero charge and its sign is being assumed.

The observable $X=P_0g$ has a useful optimality property. Average $aga^{-1}$ over the compact current torus with normalized Haar measure. The average is $X$ since nonzero charge blocks acquire nonconstant characters. This is an example of [symmetry averaging in quantum estimation, Tsang, §5.3](https://arxiv.org/pdf/2212.13162#page=9).

In fact consider any single-copy measurement with a bounded real score unbiased for the mean of $g$ on **all torus-invariant states**. Write $A,B$ for its first and second moment operators. Then $B\ge A^2$ by positivity of measurement variance in its projection dilation. Its torus average satisfies $\bar A=X$ by unbiasedness. Since $\overline{A^2}\ge\bar A^2$, its second moment on any invariant state is at least that of $X$. Direct measurement of $X$ attains the bound, giving variance $p-\mu^2$. Randomly selecting an ordinary conjugate sign would leave the second moment at one. This proof makes no claim of optimality for an estimator that already knows the thermal partition function.

## What is measured

The three outcome probabilities are $1-p,(p+\mu)/2,(p-\mu)/2$. The closest distribution with equal sign probabilities, measured by relative entropy from these data, has the same blank rate. Indeed the chain rule separates the relative entropy of the blank indicator and the conditional sign. Set $b=\mu/p$. The evidence per preparation in nats is

$$
K=\frac p2\big[(1+b)\log(1+b)+(1-b)\log(1-b)\big].
$$

Equivalently, an independent fair bit flips or preserves the reported sign while leaving blanks alone. Then $K$ is the mutual information between this bit and the output. This is a classical readout model.

We count full-source entropy $S=-\operatorname{Tr}(\rho_t\log\rho_t)$ as the resource and compare $K/S$. For instance $S$ measures the entanglement across a purification of the whole thermal state. See [Bennett, Bernstein, Popescu and Schumacher](https://arxiv.org/abs/quant-ph/9511030). This convention charges an unused thermal sector for its contribution to the full state. It is an extra assumption. A device that only stores the three outcomes need not process the full entropy. The ratio is a resource comparison and can exceed one.

## Proof of the asymptotic selection

Let $r$ be the number of currents, $h$ the full twisted ground energy, $N$ its multiplicity, $L$ the associated lattice, $D=L^*/L$, and $C$ the commutant of all currents. The [associated lattice decomposition](https://arxiv.org/pdf/2408.07117#page=44) gives the neutral trace $\eta(it)^{-r}\operatorname{ch}_C(it)$. The modular inversion and positivity arguments in [FirstTwist](FirstTwist.md#proof) then give, as $t\downarrow0$,

$$
p\sim\frac{t^{r/2}}{\sqrt{|D|}},\qquad
\mu\sim N e^{-2\pi h/t},\qquad S\sim\frac{\pi c}{6t}.
$$

Indeed, the vacuum entry in the modular row of $C$ is $1/\sqrt{|D|}$ and the remaining modules have positive lowest weights. The eta factor contributes $t^{r/2}$. The ordinary holomorphic partition function has $\log Z(it)\sim\pi c/(12t)$ with exponentially small corrections, so $S=(1-t\partial_t)\log Z(it)$ has the stated leading term. Inverting the trace with the sign inserted gives the full twisted trace by [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142#page=13).

Since $b\to0$, $K\sim\mu^2/(2p)$. Hence

$$
\frac KS\sim
\frac{3N^2\sqrt{|D|}}{\pi c}\,
t^{1-r/2}\exp(-4\pi h/t).
$$

Compare each fixed candidate with Leech inversion at the same $t$. The following bounds were derived independently of the measurement in [FirstTwist](FirstTwist.md).

1. $h\ge3/2$. Any larger value loses exponentially.
2. $r\le16h$. At the first energy, any rank below 24 loses by a power of $t$.
3. At both limits $N\le4096/\sqrt{|D|}$. The coefficient relative to Leech is therefore at most

$$
\frac{24}{c\sqrt{|D|}}\le1 .
$$

The last inequality uses $c\ge r=24$ by unitarity of the complementary stress. Equality requires $c=24$ and $|D|=1$. The nonzero currents are abelian, so the [Dong–Mason small-charge theorem](https://arxiv.org/pdf/math/0203005#page=3) gives the Leech theory and the sign is conjugate to inversion. This construction attains the bound. **No tensor indecomposability assumption is needed with this cost.** The comparison is pairwise for sufficiently small $t$. We have no uniform temperature cutoff over all theories.

Replacing $S$ by heat capacity or mean excitation energy at the same $t$ gives the same winner because their leading costs are proportional to $c$ times functions of $t$ common to the comparison. Repeating the experiment at the same total mean energy instead of the same temperature is a different problem.

## An adversarial calculation

![Ratio of sign information in a coupled example to the Leech value, before and after charging for the whole source](thermal_sign.svg)

The [coupled charge-48 example](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) has $h=3/2,r=24,N=2048,|D|=4$. Its high-temperature information relative to Leech is $1/2$ per preparation and $1/4$ per unit of entropy. Appending an untouched Moonshine factor to Leech gives ratios one and $1/2$. In these three cases the sign acts trivially on the commutant, so

$$
b=\frac{\mu}{p}=\left(\frac{\eta(it)^2}{\eta(2it)}\right)^{24}
$$

is identical at **every** temperature. If one can request only neutral states for free, the conditional sign test cannot distinguish the examples. At fixed high mean cylinder energy $E$ one has $t\sim\sqrt{c/(24E)}$. The larger $c$ of the coupled example gives it a less suppressed exponential. It wins under that convention.

Even at a common $t$, the **per-preparation** ranking changes at $t\approx1.030399315626$. This is a warning about the regime, independent of the choice to charge for entropy. Below are details for reproducing the crossing.

Let $q=e^{-2\pi t}$, $J=j(it)-744$ and $f=(\eta(it)/\eta(2it))^{24}$. The Leech and coupled characters are

$$
Z_\Lambda=J+24,\qquad Z_{\mathrm{coupled}}=J(J+24)-184320.
$$

Here is the second constant independently. The index-two sublattice retains $196560-2\cdot47104=102352$ norm-four vectors by the [Leech inner-product counts](https://people.math.harvard.edu/~elkies/M272.19/nov04.pdf#page=1). Both nonzero isotropic cosets have minimum squared length at least four. For the shifted one use $\|\nu+\lambda/2\|^2=(\|\nu\|^2+\|\nu+\lambda\|^2)/2-1\ge3$ and evenness. The anisotropic coset has precisely $\pm\lambda/2$ at norm one by the same identity. Each contributes 4096 states with its partner. The charged weight-two count is $110544$. Add $324$ neutral oscillators and $98580$ states of $V_\Lambda^+$, giving $209448$. Matching the first three coefficients of the holomorphic modular function at charge 48 fixes the displayed polynomial in $J$.

The commutant character in the coupled theory is $(J+24+f)/2$. Since the bias agrees, the exact ratio of $K$ values is

$$
R=\frac{(J+24)(J+24+f)}{2[J(J+24)-184320]} .
$$

Use $j=(f+256)^3/f^2$. One verification is to compare the poles of these modular functions for $\Gamma_0(2)$ at infinity and zero. At infinity $f=q^{-1}-24+O(q)$ gives matching principal and constant terms. At zero substitute $f(-1/\tau)=4096/f(\tau/2)$. The half-pole cancels with the $-24$ term and the leading coefficient is one. There are no other poles. Now put $u=196608/f+16777216/f^2$. The denominator of $R$ minus its numerator is $(f+48+u)u-368640$. It strictly decreases from positive infinity to $-172032$ as $f$ runs from zero to infinity. The product $f=q^{-1}\prod_{n\ge1}(1+q^n)^{-24}$ increases with $t$, proving exactly one crossing.

| Inverse temperature $t$ | Coupled / Leech per preparation | Coupled / Leech per unit entropy |
|---:|---:|---:|
| 0.5 | 0.500057 | 0.250023 |
| 1.0 | 0.948645 | 0.482332 |
| 1.1 | 1.036190 | 0.684101 |
| 1.5 | 1.000551 | 0.957038 |

The absolute signal becomes very small at high temperature. At $t=0.2$ even Leech gives only about $2.4\times10^{-26}$ nats per preparation. The limiting comparison is useful mathematically. It is a poor direct laboratory target there.

Run the [standard-library calculation](thermal_sign.py) with Python 3.10 or later from the repository root. Add the optional chart flag to regenerate the figure.

~~~sh
python3 -B Classical/Notes/thermal_sign.py --chart
~~~
