# Which physical requirements distinguish the examples?

[Guide](../PhysicalSelection.md) · [The twisted spectrum](FirstTwist.md) · [A thermal test](ThermalSign.md) · [A resonance test](OneCurrentProbe.md)

**AI-generated literature and argument review · 12 December 2026.** These are conditional arguments. The physical assumptions are deliberately separated from the mathematical consequences.

## A critical string sets the size independently

Consider a critical heterotic string in two flat spacetime dimensions, with a factorized internal conformal theory. On its bosonic side, cancelling the worldsheet conformal anomaly requires matter central charge 26. The two spacetime coordinates use two units. This leaves **24** for the internal bosonic theory. See [Tong on the ghost contribution](https://arxiv.org/pdf/0908.0333#page=124) and [Harrison, Paquette, Persson and Volpato, §3.3](https://arxiv.org/pdf/2107.03507#page=13) for this heterotic setting.

Suppose that internal theory is holomorphic, has a current and admits an order-two projection with the ordinary cyclic completion that removes all currents. All initial currents must reverse. Their brackets would survive, so they commute. At charge 24 this forces the Leech lattice theory by [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3). The involution is conjugate to inversion. The completion is the Frenkel–Lepowsky–Meurman Moonshine theory. [Paquette, Persson and Volpato, §2.1](https://arxiv.org/pdf/1601.05412#page=9) describe this internal construction explicitly. Its twisted ground energy and multiplicity are $3/2$ and $2^{12}$.

Here the three counts are consequences of a critical worldsheet and a prescribed change in massless content. No separate maximization is needed. The worldsheet anomaly equation alone allows many choices of internal theory. Criticality does not demand holomorphic factorization or the removal of all currents.

## The extra check that changes the interpretation

In the family with a chiral Conway right sector, the right Ramond index $I$ is $+24$ or $-24$. Let $r$ be the number of left currents. The uncorrected vacuum winding $w_0$ and vacuum momentum $m_0$ in the circle calculation obey

$$
w_0=\frac{I}{24}(r-24),\qquad m_0=\frac{I}{24}r .
$$

These are [Harrison et al., Table 3](https://arxiv.org/pdf/2107.03507#page=30) and [Appendix A.2, equations (A.12) and (A.14)](https://arxiv.org/pdf/2107.03507#page=63). The first formula comes from the constant term of the product of $E_2=1-24q+\cdots$ with $J+r=q^{-1}+r+\cdots$. The resulting net source for the two-form field is called the tadpole.

| Internal theory | Left currents | Absolute winding source | Absolute vacuum momentum |
|---|---:|---:|---:|
| Leech | 24 | 0 | 24 |
| Moonshine | 0 | 24 | 0 |

If one requires no compensating strings at the **start**, the formula forces 24 currents. At this dimension the Killing form vanishes by [Dong and Mason, Corollary 2.3 and Case 3](https://arxiv.org/pdf/math/0203005#page=7). The current Lie algebra is reductive, so it is abelian. This selects Leech even before requesting a projection.

Gauging charge conjugation removes the currents and gives Moonshine. With the same right sector the new background needs 24 appropriately oriented spacetime-filling strings to cancel its winding source. Demanding zero winding source at both ends excludes this example. Other right sectors in Table 3 have zero index and do not distinguish the two theories this way. These numbers refer to the specified background. The exchange of two absolute values by itself establishes no duality.

## A test using the response to flux

For a general source as in [FirstTwist](FirstTwist.md), independent of a string embedding, write $L$ for the associated lattice and $D=L^*/L$. Normalize currents to unit pairing. The [holomorphic decomposition](https://arxiv.org/pdf/2408.07117#page=44) contains every momentum $Q\in L^*$ paired with a neutral module $C_{[Q]}$. The lowest energy at this charge is

$$
h_{\min}(Q)=\tfrac12\|Q\|^2+h(C_{[Q]}).
$$

Thus every charge is present. The lower bound from current energy is attained exactly on $L$ because all nontrivial neutral modules start at positive energy.

For the faithful current torus, integral flux cycles are dual to the actual charges and form $L$. Spectral flow from the vacuum reaches precisely that sublattice. In integral charge coordinates the pumped charges are $Km$ for integer $m$, with $K$ the current Gram matrix. See [Montero, Shiu and Soler, §5.2](https://arxiv.org/pdf/1606.08438#page=20). The quotient by the reachable charges is $D$. This concerns the spectral-flow operation. It is not a claim about adiabatic evolution through unspecified level crossings.

One can also detect the quotient at **any finite temperature**. Let $Z_Q$ be the partition function resolved by charge and $\beta=2\pi t>0$. Fock oscillators cancel in the ratio,

$$
e^{\beta\|Q\|^2/2}\frac{Z_Q}{Z_0}
=\frac{\operatorname{ch}_{C_{[Q]}}(it)}{\operatorname{ch}_C(it)}\le1.
$$

The modular matrix for this pointed neutral theory has rows given by the characters of the finite group $D$ times a common positive constant. This follows from the nondegenerate quadratic form on its simple currents, as in [EMS, Theorem 3.4 and Proposition 3.5](https://arxiv.org/pdf/1507.08142#page=7). After inversion every character value $\operatorname{ch}_{C_b}(i/t)$ is strictly positive. A nontrivial row has at least two distinct phases, so the triangle inequality is strict. Equality holds precisely for $[Q]=0$.

For the [coupled example](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled), the quotient has four elements. At $Q=\lambda/2$ the current energy is $1/2$ but the neutral contribution is $3/2$. The first charged state therefore occurs at energy two. It is present yet cannot be obtained by vacuum spectral flow. This is the distinction between the existence of all charges and reaching all of them by flux insertion.

If the first twisted energy is $3/2$, requiring all charges to be reachable forces $D=0$, so $L$ is even unimodular and rootless. Its rank is at least 24. The [twist bound](FirstTwist.md#proof) gives rank at most 24, forcing a Leech factor. An untouched factor still passes. Charge completeness or the absence of global symmetries in quantum gravity cannot simply be substituted for the stronger reachability requirement. Compare [Harlow and Ooguri](https://arxiv.org/abs/1810.05338).

## What supersymmetry supplies

There is already a [supersymmetry argument in this project](WhyTwentyFour.md). In its spin theory a full supercharge pairs Ramond states of opposite parity at every weight except $c/24$. The current counts of the two bosonic theories differ at weight one, so $c=24$. The two charge-48 examples fail this requirement. A supercurrent in one factor may square to the energy of only that factor. [Moore and Singh, Theorem 5.4](https://arxiv.org/pdf/2309.02382#page=43) construct a supercurrent in the spin theory adjoining Leech and Moonshine.

Asking only that the unnormalized difference of the two bosonic characters stay bounded as $q\to0$ also excludes the examples. Its leading term is $r q^{1-c/24}$, so boundedness amounts to $c\le24$ here. An uncancelled pole in this chiral expression does not establish a physical spacetime tachyon. That inference would require a complete string spectrum, level matching and the appropriate projections.
