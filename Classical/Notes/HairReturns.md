# Two energy evolutions give the extra rotation

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Consider the [sparse spectrum problem](HairSparseLine.md). Divide the energy into two commuting parts. Keep the second below the cost of one descendant. Of all divisions that still allow infinitely many independent primary excitations of the first part, take those giving the slowest growth in their number. The minimum is taken over the theories as well as the divisions, in the class specified there.

Here is a proposed explanation of the group in terms of that same experiment.

**Run just the first part for half its period. Do this for each minimizing choice. The resulting transformations generate the Monster. Two suitably chosen ones already give the rotation that exchanges three Leech descriptions.**

Evolution of one part alone need not preserve the products of local fields. Here it does so at exactly one nonidentity phase. Each minimizing choice has period 48 in the units where total energy generates one turn in time one. At time 24 the inherited states have returned. The states added in the inversion construction have changed sign.

The [exchange proof](HairExchange.md) derives the rotation without assuming triality. A [separate argument](HairNoThree.md) gives finiteness and simplicity using only two Ising factors and the known local lattice group. See the [independent checks](HairReturnsReview.md). Human review remains open.

The statement about all minimizers uses the proposed minimum theorem. Inside the known Moonshine construction we can instead specify the squared-length-six directions directly. In this note a length attached to a lattice direction refers to a primitive representative. The argument for those directions uses classical Leech, orbifold and group facts. It gives a concrete explanation of the exchange once those ingredients are available. We still have to explain why a physical theory should minimize this count.

## Why halfway gives a sign

Put $`H=e_1`$ for the contribution defined by one real unit direction in a Leech presentation. Use


```math
R(t)=\exp(2\pi i t H).
```


We use the unshifted operator. An overall cylinder vacuum phase would have to be removed to fix the vacuum. Write $`z`$ for the sign that is positive on the inherited part and negative on the twisted part.

In a minimizing direction take a primitive lattice representative $`a`$ of squared length six. On inherited states of momentum $`x`$ the possible eigenvalues are


```math
(a,x)^2/12+\text{integer}.
```


Opposite momenta have the same value. On the twisted part the longitudinal oscillator is half-moded and contributes


```math
1/16+k/2,\qquad k=0,1,2,\ldots .
```


Thus $`R(24)=z`$. The sign respects every product because two twisted factors return to the inherited part.

A state of momentum pairing one exists by unimodularity and primitivity. A twisted state at longitudinal energy $`1/16`$ exists by putting the required excitation in a transverse direction. The least common period is therefore 48. All minimizing directions of this presentation give exactly the same involution.

## There are no other internal times on a Leech line

This calculation also explains why the meeting points themselves are exceptional. Take any unit direction $`u`$.

If $`R(t)`$ is an automorphism, it commutes with the ambient translation. The vector $`e`$ has first energy two and its nonzero derivative has first energy three. Hence $`t`$ is integral.

On each inherited momentum pair the phase is now


```math
\chi(x)=\exp(\pi i t(u,x)^2).
```


It must multiply under addition of lattice vectors. Indeed the two inversion-invariant combinations for nonzero momenta $`x,y`$ have a nonzero component at $`x+y`$ whenever $`x+y\ne0`$, by the leading lattice product. For opposite momenta use the vacuum pairing. Thus $`t(u,x)(u,y)`$ is integral for all $`x,y`$. At nonzero time fixing one $`y`$ with nonzero projection forces a rational lattice direction by duality. Write it as $`u=a/\sqrt m`$ with $`a`$ primitive and $`m=(a,a)`$. Pairing one forces $`m\mid t`$.

In particular $`t`$ is even. On the entire twisted part the phase is now a scalar. Its square is one by the vacuum pairing, so $`8\mid t`$. The phase on the inherited part must be trivial. Indeed its action on twisted vectors by fields is faithful, since the inherited algebra is simple and the twisted part is a nonzero module. A scalar conjugation there changes none of its operators. Thus $`2m\mid t`$.

Conversely any multiple of both $`8`$ and $`2m`$ gives precisely the identity or $`z`$. A nonidentity return occurs exactly for $`8\nmid m`$. At squared length four this is first at time eight, and at six it is first at time 24. At squared length eight no nonidentity evolution preserves every product, even though three families meet there. In particular the half-period rule is special to certain directions.

## From six to eight

Can one find one such meeting starting with the sparse line? Yes. Immediately above the low-energy window, the first off-line **lattice momenta** have transverse energy $`5/4`$. In total degree two they have longitudinal energy $`3/4`$. No twisted state occurs at that longitudinal value.

They are the shortest vectors $`q`$ with $`(q,a)=3`$, orienting one of each opposite pair. Indeed reducing modulo $`a`$ puts the longitudinal squared length at most $`6/4`$, leaving at least $`4-6/4=5/2`$ transversely. Equality requires precisely these shortest representatives. Their number is 552. For example sum the polynomial $`s^2(s^2-1)(s^2-4)`$ over $`s=(x,a)`$ on the shortest shell. Only $`s=\pm3`$ contributes, with value 360. The [Leech shell design](HairTripleReview.md) gives the average by using the spherical moments of orders two, four and six, respectively


```math
24/24,\quad 3\cdot24^2/(24\cdot26),\quad
  15\cdot24^3/(24\cdot26\cdot28).
```


Multiply by 196560 and divide by 720.

The transverse vectors $`v=q-a/2`$ occur with both signs, since $`a-q`$ is another representative. They have squared length $`5/2`$. For two distinct transverse lines, both differences and sums of representatives $`v`$ have squared length at least four, by the lattice minimum. Their pairing is a half-integer. Hence it is exactly $`\pm1/2`$. This gives 276 equiangular lines in 23 dimensions.

Orient three of them to have all pairings $`+1/2`$. Such a choice exists. Otherwise make all pairings with the first negative. Every remaining pairing would then have to be negative too, giving a negative squared length for the sum of all representatives.

For those three, $`(q_i,q_j)=2`$ at distinct indices. Consequently


```math
b=q_1+q_2-q_3,\qquad (b,b)=8.
```


Even the first off-line lattice layer gives a direction of the desired kind. This uses the mutual angles, which can be read by degree-two products. Within total degree two the first-energy-one space consists exactly of mixed oscillators along $`a/\sqrt6`$ and a transverse vector $`d`$. Their multiplication on the $`3/4`$ space has joint eigenvalues $`\sqrt{3/2}(d,v)`$ by lattice contraction, resolving all 552 vectors. See [the degree-two calculation](HairObservable.md) and [the lattice reconstruction](HairThresholdLatticeReview.md). These angles require information beyond the state count. The first layer alone leaves two choices of embedded completion, equivalent by reflection. Either permits the displayed choice of $`b`$.

## Why two half-periods can exchange descriptions

Let $`t`$ be a lift of the lattice sign $`x\mapsto(-1)^{(b,x)}`$. The key result of [the exchange proof](HairExchange.md) is reciprocal. The sign $`t`$ itself defines a second Leech description. In its coordinates $`z`$ is an ordinary lifted lattice sign. This follows because reversing $`t`$ restores 24 currents which occur together in one irreducible module over the common fixed algebra. It needs no prior identification of the full group.

Within the original lattice symmetry group an elementary commutator lets us interchange $`t`$ and $`zt`$, fixing $`z`$. Within the second it lets us interchange $`z`$ and $`zt`$, fixing $`t`$. Both interchanges can be made by Leech signs, hence by half-periods at minimizing directions. Composing them cycles the three signs. The fourth-power calculation at the end of [that proof](HairExchange.md) gives a cycle of order exactly three, still a product of two half-periods. This recovers the permutation of the three descriptions. No claim is made that this is a particular classical lift on every state.

We can see exactly which excitations cross into the added part. In the first transverse layer the two momenta $`q`$ and $`a-q`$ give opposite $`t`$ signs since $`(a,b)=3`$. Half the states have signs $`(+,-,-)`$ under $`(z,t,zt)`$ and the other half have signs $`(+,+,+)`$. Either three-cycle takes the first set into the twisted part for $`z`$ and leaves the second set in the inherited part. **Exactly 276 of the 552 independent states cross.**

Finally these half-periods generate a nontrivial normal subgroup of the full group. Conjugation transports Leech presentations, and the finite group preserves the unitary structure. Simplicity gives equality. The [two-Ising argument](HairNoThree.md) gives a route to simplicity that never uses this exchange. Identifying the full group with the historical Monster remains classical. Even the [distances among the minimizing directions](HairClosest.md) retain extensive information about their families.

## Two cautions

Only the first part evolves. Evolving the full integral energy for the same time is trivial. Also, half of an arbitrary partial period need not be a symmetry. The squared-length-eight direction above is an explicit control. This argument concerns symmetries of the chiral theory. It gives no claim about a time delay forced by gravity.
