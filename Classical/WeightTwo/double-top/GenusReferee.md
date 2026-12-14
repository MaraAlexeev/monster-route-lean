# Independent review of the genus-14 test

**Verdict.** The argument in [Free.md](../free-points/Free.md) passes for the 71 specified holomorphic theories at central charge 24. I found no mathematical gap in the graph extraction or rank argument. The passage to sections uses a theorem of Carpi and Codogni. I checked its statement and applicability here, without attempting to referee their underlying analytic sewing theorem. The rank conclusion for the formal series is independent of that analytic input.

## Normalization and geometry

Let $B(a,b)\mathbf1=a_{(1)}b$ on currents. [Carpi and Codogni, equations (14)–(17)](https://arxiv.org/pdf/2605.26972#page=12) normalize the vacuum pairing to $+1$. Every weight-one vector is quasiprimary in the self-dual CFT setting. Their sewn bilinear form on $V_1$ is therefore **$-B$**, and each active pair contributes one minus relative to $B^{-1}$. [Van Ekeren, Lam, Möller and Shimakura, §2](https://arxiv.org/pdf/2005.12248#page=4) use the opposite vacuum normalization, with $B=k(\ ,\ )$ on a simple factor when long roots have squared length two. These conventions agree after the stated sign correction. No theory-dependent rescaling survives.

[Definitions 3.1–3.2, Theorem 3.5 and Remark 3.7](https://arxiv.org/pdf/2605.26972#page=17) give precisely the paired insertion, permutation of the rational correlator and rationality of each fixed sewing coefficient. [Section 4.5.1](https://arxiv.org/pdf/2605.26972#page=25) uses an open set of all $2g$ endpoints times small parameter disks. There is no need for the map to moduli to be injective. Choose endpoints in the radial ordering before shrinking the open set. [Theorem 8.1(2)](https://arxiv.org/pdf/2605.26972#page=47) quantifies a single trivialization for all the holomorphic theories of the fixed central charge. A relation on sections pulls back in that frame, hence yields identical vanishing of every rational coefficient on an open set. This suffices for all subsequent collisions. It avoids taking collisions of the infinite sum or computing first derivatives of an arbitrary chart transition.

## Graph extraction

The simple-pole operation takes the Laurent coefficient in $t=z-w$ with $w$ and every spectator held fixed. The current OPE gives precisely $[a,b]$ at $w$. The double pole gives the scalar $B(a,b)$ times the identity. Terms regular in $t$ make no contribution. Permutation symmetry permits bringing siblings together even when their original ordering was interleaved. Because each step is performed on the resulting rational function, one does not assume that intersecting residues commute.

Cut the non-tree edges, place pairs on the resulting leaves, root at an internal edge, and reduce from the leaves inwards. Each trivalent vertex is met once and the last edge joins the last two currents by the double pole. Cyclic invariance of $B([a,b],c)$ permits the order of the two children to be chosen to implement a prescribed vertex orientation. On a prism, orient each rail cyclically in the same direction and use the order (rung, incoming rail, outgoing rail) at every vertex. Each rail then computes the trace of the same ordered word of adjoint operators, with dual letters on the two rails. A rung contributes $1/k$ and there are $m$ rungs. The trace is on the full tensor square. There is no extra factor of the dimension or of two. This also follows from [Gaberdiel and Volpato, equations (5.25)–(5.31)](https://arxiv.org/pdf/0903.4107#page=27). With these orders, multiplying the extracted coefficient by $(-1)^{m+1}$ corrects the inverse-pairing sign on an $m$-prism.

For disjoint graphs the last double pole of one component leaves all other fields unchanged. Its pairing sums are independent of theirs. The component therefore contributes its scalar times the remaining correlation function. Iteration gives the product on each theory and costs the sum of the handle counts. Applied to a formal linear combination this construction remains linear, since only coefficient extractions and fixed signs were used. No multiplicativity of a linear combination is needed.

## Independent numerical certificate

[genus_weyl.py](genus_weyl.py) runs without the claimant's programs or input files. Its optional argument compares the independently computed data against the supplied files. Run from the project root with Python 3.9 or newer.

    python3 Classical/WeightTwo/double-top/genus_weyl.py Classical/WeightTwo/free-points

I encoded only the Lie types and multiplicities in Schellekens order from [van Ekeren et al., Table 2, pp. 22–23](https://arxiv.org/pdf/2005.12248#page=22). For each of the 43 simple types the script starts with its Dynkin diagram and generates the roots by reflections. It obtains $d$ by counting roots and adding ranks, $h^\vee$ from the highest-root Casimir divided by two, and $k=24h^\vee/(d-24)$ from [the dimension identity](https://arxiv.org/pdf/2005.12248#page=6). The abelian entry has dimension 24 by definition. All 70 identifiers, dimensions, factors, multiplicities and levels match, including the $E_{7,3}$ in number 45.

Writing $\theta$ for the highest root, the calculation decomposes the adjoint square by expanding the Weyl numerator at $\theta+\rho$ against the adjoint weight multiset. For each weight $\beta$ move $\theta+\rho+\beta$ to the dominant chamber with reflection sign, discard singular terms, and subtract $\rho$. This is the signed tensor-product formula obtained from the Weyl character formula by Weyl invariance of the multiset. Apply the Weyl dimension formula to every remaining highest weight $\mu$. Each copy contributes its dimension times
$$
\left(\frac{(\mu,\mu+2\rho)/2-(\theta,\theta+2\rho)}{k}\right)^m.
$$
This computes the moments without importing split-Casimir spectra, Vogel parameters or multiplicity formulas.

Exact fraction-free reduction and two prime-field reductions all give the following ranks for costs 1 through 14.

    1 2 3 4 6 8 11 15 20 27 35 45 57 70

All 4,900 selected entries agree exactly. In the supplied row order the determinant is $60\,474\bmod 65\,537$ and $742\,906\,609\bmod 1\,000\,000\,007$. Either suffices. The signed cube result, $d+p_7$ separation, the proposed detector and the cost-13 control all pass independently.

## Scope

The 70 nonconstant tests in the selected matrix vanish on the zero-current column. The constant vacuum row completes the rank to 71. Padding by vacuum pairs preserves every measurement. The bound is sufficient for the fixed list and the control restricts minimality to the indicated monomials. A second zero-current theory would escape this entire current test family. Showing that its partition functions differ somewhere would require another argument.
