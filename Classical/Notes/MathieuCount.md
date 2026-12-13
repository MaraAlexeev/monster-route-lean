# A Mathieu eta product in the string count

[Literature survey](../ResearchConnections.md) · [Free string calculation](NeutralCount.md) · [Arithmetic check](literature_checks.py)

**Product identity for review · 12 December 2026.** One part of the Monster string index can be written using functions that occur in Mathieu moonshine. There is an elementary reason for the equality. It works even for an example that cannot be a symmetry of the proposed kind in a K3 theory.

## A permutation and its negative

Take $p=3,5,7,11$ or $23$ and $a=24/(p+1)$. The Mathieu group $M_{24}$ contains a permutation $f$ with $a$ fixed points and $a$ cycles of length $p$. [Cheng and Duncan, Table 1](https://arxiv.org/pdf/1201.4140#page=2) list these permutations and their eta products. The [Golay construction of the Leech lattice](https://arxiv.org/pdf/2102.08163#page=2) realizes them as isometries.

Negate the permutation on the 24 Leech coordinates. Then $t=-f$ has order $n=2p$. On an odd cycle of length $d$ its eigenvalues have angles $x_j=(2j+1)/(2d)$ in turns, for $0\le j<d$. None is fixed. The cycle's contribution to the [twisted weight](WindingGap.md#the-short-argument) is

$$
\frac14\sum_j x_j(1-x_j)=\frac{d}{24}+\frac{1}{48d}.
$$

Summing gives $h_t=1+a(1+1/p)/48=1+1/(2p)$. Thus the twist is of type zero and meets [Carnahan's criterion for a Moonshine orbifold](https://arxiv.org/pdf/1707.02954#page=10). Each $p$-cycle contributes once at every odd phase label modulo $2p$. Each fixed point contributes at label $p$. Consequently

$$
c_{k\bmod 2p}=a\,\mathbf 1_{k\ \mathrm{odd}}+
a\,\mathbf 1_{k\equiv p\pmod{2p}} .
$$

## Why the argument doubles

Let $x=e^{2\pi i\tau}$ and $\eta_f(\tau)=\eta(\tau)^a\eta(p\tau)^a$, where $\eta$ is the Dedekind eta function. In the Moonshine presentation take the signed, zero-momentum part of the [free index](NeutralCount.md#which-models-and-which-charges), retaining the winding variable and vacuum. It is

$$
x^{-24}\prod_{k\ge1}(1-x^k)^{24c_{k\bmod 2p}}
=\left(\frac{\eta_f(\tau)}{\eta_f(2\tau)}\right)^{24}.
$$

Indeed, division by the doubled product removes all even factors and all even multiples of $p$. The leading power in the ratio is $x^{-a(1+p)/24}=x^{-1}$. The 24th power accounts for the right-sector multiplicity. The neutral coefficient $D_-$ is the constant term. Every contributing winding is odd, so the unsigned count is the same.

[Cheng and Duncan, §5](https://arxiv.org/pdf/1201.4140#page=19) discuss reciprocals of Mathieu eta products in half-BPS counting, including the scope of the proposed interpretation. The ratio above follows directly from oscillator degrees. It is a specialization of the free product of [Paquette, Persson and Volpato, equation (5.49)](https://arxiv.org/pdf/1601.05412#page=37). The calculation alone gives no identification of interacting theories or even of the two spaces of states.

## A test that can fail

A K3 sigma-model symmetry preserving the full $\mathcal N=(4,4)$ algebra and spectral flow must fix a four-dimensional subspace of the 24 Ramond ground states pointwise. See [Gaberdiel, Hohenegger and Volpato, §2](https://arxiv.org/pdf/1106.4315#page=7). The permutation $f$ fixes a space of dimension $2a$. For $p=23$ this is just two. So even the **unnegated** eigenvalue pattern at 23 is impossible for such a symmetry. The negated action fixes no direction at any of the five primes.

Can the comparison at $p=3$ or $5$ be made sensitive to how states transform? Specify a second symmetry $y$ commuting with $f$ and independent of it, and require it to act on both sides of a proposed physical comparison. In the oscillator model the corresponding factors on the left are

$$
\det(1-x^k y\mid E_k)^{24},
$$

where $E_k$ is the $t$-eigenspace at label $k$ and $y$ acts trivially on the right sector. Check the vacuum phase separately. Compute the first few traces on the K3 side from actual states, including the action on the four distinguished ground states. A match derived just by permuting the same 24 coordinates would give the same arithmetic again. The test requires an independently defined action in the second theory.
