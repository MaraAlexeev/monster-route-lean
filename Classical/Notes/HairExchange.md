# Why one sign leads to two more

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Here is a way of deriving an extra symmetry of Moonshine without assuming that a change of Leech presentation is already a symmetry. It also explains why two of the [half-period evolutions](HairReturns.md) suffice to make an actual rotation of order three.

**The idea.** The lattice construction gives one sign $`z`$ and many ordinary momentum signs. Choose a momentum sign $`t`$ associated with a frame. Adding the missing states for $`t`$ restores 24 currents. They all belong to one irreducible piece, so $`z`$ acts on them all alike. That makes $`z`$ an ordinary momentum sign in the new description too. It is now possible to interchange the signs in both directions.

This private proof uses the FLM construction, standard cyclic orbifold theory, the low-charge identification of the Leech theory and the classification of modules for an inversion-fixed lattice algebra. It does not use the FLM change of presentation or simplicity of the Monster to obtain the exchange.

## 1. The ordinary lattice symmetries

Start with the holomorphic Moonshine theory $`W`$, constructed from the Leech lattice $`\Lambda`$ by inversion. Use its decomposition into the inherited part $`V_\Lambda^+`$ and the integral part of the inversion twist. Write $`z`$ for the sign positive on the first and negative on the second.

We use only the familiar lattice subgroup initially. Write $`Q_z`$ for the group lifting the characters $`x\mapsto(-1)^{(b,x)}`$ of the momenta. Its kernel on the inherited part is $`\langle z\rangle`$. The square of a lift is $`z^{(b,b)/2}`$, and two lifts over $`b,c`$ have commutator $`z^{(b,c)}`$. This is the extraspecial group of the FLM twisted construction. On the twisted ground factors the operators are the central extension of the binary lattice, with the central element acting by minus one. They are trivial on the half-oscillator factors. These are classical inputs about the original construction. See [the lattice group and its notation](https://arxiv.org/pdf/2508.01037#page=4) and [Carnahan, Theorem 4.4 and Lemma 4.5](https://arxiv.org/pdf/2206.15391#page=17).

The group $`Q_z`$ is normal in the centralizer of $`z`$. One way to see the part of this fact we need is to lift a centralizing automorphism to the inverse extension $`V_\Lambda`$. It preserves the missing integral simple current, for it transports the unique $`z`$-twisted module to itself and preserves weights. An intertwiner on the missing piece lifts after one scalar adjustment, since its square product belongs to a one-dimensional fusion space. The lift normalizes lattice characters since it preserves the space of currents and permutes momentum spaces. Restriction and the two-element kernel give the assertion. The kernel follows by irreducibility of the odd piece over the fixed algebra and its nonzero square product.

Choose $`b`$ of squared length eight. The [elementary frame count](LeechReason.md) shows that its class modulo $`2\Lambda`$ contains exactly 48 vectors of this length in 24 opposite pairs, perpendicular across pairs. There is no shorter vector in the class. Either lift $`t`$ over $`b`$ is an involution commuting with $`z`$.

## 2. Reversing the new sign gives Leech

Take the trace of $`t`$ with the usual shifted grading. Its contribution on the twisted part vanishes in every degree. A lift pairing oddly with $`b`$ conjugates $`t`$ to $`zt`$, which acts oppositely there. On the inherited part insert the projector onto inversion invariants. The answer is half the sum of two traces in the full lattice theory, one for the momentum character, the other for inversion times that character. The second inserted automorphism is conjugate to inversion by a square root character.

Under modular inversion these traces become the shifted lattice character for $`\Lambda+b/2`$ and the inversion-twisted character. The first statement is Poisson summation with the oscillator denominator. For the second the oscillator trace is $`(\eta(\tau)/\eta(2\tau))^{24}`$ and inversion gives the half-oscillator character with ground multiplicity $`2^{12}`$. The two lowest **weights** are respectively one and $`3/2`$. Thus the transformed trace begins with a nonzero constant.

By [twisted modularity](https://arxiv.org/abs/q-alg/9703016) it is proportional to the unique $`t`$-twisted character of $`W`$. Consequently the bottom weight is one. This gives positivity and type zero. No choice of multiplier matters. By [cyclic orbifold and reversal](https://arxiv.org/pdf/1507.08142#page=21), adding the integral part of that twist to $`W^t`$ gives a holomorphic theory. All its currents are new because $`W_1=0`$. Their bracket is fixed, hence zero. [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3) identify this theory with the Leech lattice theory. In particular it has exactly 24 currents.

The dual sign negates the currents, so it lifts lattice inversion. All such lifts are conjugate by characters. Reversing again gives a Leech presentation with defining sign $`t`$. The proof works for every frame lift in every such presentation.

One may take the change of presentation unitary. For a complex isomorphism $`g`$ between the two copies carrying one sign to the other, the adjoint is an isomorphism back by invariance of the normalized bilinear forms and conjugation by the two real structures. The positive square root of $`g^*g`$ preserves products, as is seen on eigenvectors grade by grade, and commutes with the source sign. The unitary part of $`g`$ suffices.

## 3. The key point is that the old sign is ordinary in the new description

Set


```math
L=\{x\in\Lambda:(b,x)\equiv0\pmod2\},\qquad U=V_L^+.
```


This algebra is fixed pointwise by both signs. Lift $`z`$ to the new lattice theory as in §1, this time using the $`t`$-twisted module.

The 24 new currents transform together under the modes of $`U`$, in the following precise sense. Restriction decomposes into irreducibles by fixed-algebra regularity, applied to the positive definite lattice algebra and inversion. See [Carnahan and Miyamoto](https://arxiv.org/abs/1603.05645). Each irreducible $`U`$-module with states of weight one has **exactly 24** of them.

To check the count use [the list of modules, Theorem 3.4](https://arxiv.org/pdf/math/0310425#page=17). The twisted modules start no lower than $`3/2`$. For the untwisted modules, $`L^*=\Lambda\cup(b/2+\Lambda)`$ since $`L`$ has index two. The zero coset gives the ordinary 24 currents, all in $`V_L^-`$. The only possible nonzero momenta at weight one have squared length two. Doubling gives one of the 48 frame vectors. Their halves all belong to the same coset $`b/2+L`$, since their differences from $`b/2`$ pair evenly with $`b`$ by orthogonality. This coset splits into two inversion halves, each with 24 bottom states. Fractional bottom weights cannot reach one by integer oscillator steps. This proves the count.

Exactly one copy of one irreducible module therefore carries all the new currents. Since the lift fixes $`U`$ pointwise, Schur's lemma makes it scalar there. Its scalar on currents is $`+1`$ or $`-1`$ by the invariant pairing. Multiply by the dual inversion if necessary to fix them all. This does not change the restriction to $`W^t`$.

An automorphism fixing all currents of a lattice theory acts by a lattice character, by its action on the one-dimensional momentum tops and their nonzero products. Its square here is trivial. Indeed its square fixes the inversion-invariant combinations of every opposite momentum pair, so the squared character is trivial. Consequently $`z`$ acts on $`W^t`$ by a binary lattice character. The character is nontrivial since the pointwise kernel is $`\langle t\rangle`$. By the same kernel argument,


```math
z\in Q_t .
```

## 4. Two interchanges

Put $`K=\langle z,t\rangle`$. In the original description choose a frame lift $`v`$ pairing oddly with the label of $`t`$. In the new description choose a frame lift $`w`$ pairing oddly with the nonzero label of $`z`$. This is always possible. In the nondegenerate binary quadratic space the squared-length-eight classes are the nonzero singular classes other than the 98280 shortest classes. For any nonzero binary vector, choose a hyperbolic pair of singular vectors pairing to one inside its perpendicular space. On each four-element translate of their plane the quadratic function has nonzero mixed term, so takes both values. Thus at least $`2^{21}`$ vectors pairing oddly with the specified vector are singular. Such a hyperbolic pair exists since the perpendicular space has alternating rank at least 22. For instance in a nondegenerate four-dimensional subspace one finds a nonzero singular vector by taking an orthogonal sum if necessary, pairs it to one, and adjusts the partner by that vector to make it singular too.

Both $`v`$ and $`w`$ are themselves Leech signs by §2. Conjugation by $`v`$ fixes $`z`$ and exchanges $`t,zt`$. Conjugation by $`w`$ fixes $`t`$ and exchanges $`z,zt`$. In particular $`w`$ already mixes the original summands. If a vector is $`z`$-even and $`t`$-odd, then $`w`$ takes it to a $`z`$-odd vector. **The exchange is forced by the commutator pairing in two lattice descriptions.**

Their product $`h=wv`$ cycles the three signs. Its cube centralizes both $`z`$ and $`t`$. Since $`v`$ inverts $`h`$, the commutator of $`h^3`$ with $`v`$ gives $`h^6\in Q_z`$ by normality. Likewise $`h^6\in Q_t`$. Squaring once more lands in both centers, whose intersection is trivial. Thus $`h^{12}=1`$ and $`h^4`$ has order exactly three, with the original cyclic action. Moreover


```math
h^4=(h^2 w h^{-2})w .
```


Both factors are Leech signs. Each is halfway through the evolution of a squared-length-six energy in its own presentation by [the period calculation](HairReturns.md). This proves the exchange and gives order three without assuming a triality automorphism.

The [independent check](HairReturnsReview.md) gives details and an alternative. The [reciprocity review](HairReciprocalReview.md) checks the one-trace argument and explains the additional steps to identify the shared frame. Section 3 here needs only an ordinary nonzero character on the other side. No particular identification of its frame is necessary.

## What has been gained?

This replaces the step of recognizing and lifting a particular rotation. It does not replace the construction of Moonshine, the classical identification of the full group, or the explanation needed for the sparse-spectrum hypothesis. A [separate proof of finiteness and simplicity](HairNoThree.md) avoids any three-cycle. Neither a claim of novelty nor a human verdict is intended.

A tempting shortcut to §3 fails. In the modular transform in §2, the shifted lattice and the inversion twist have overlapping integral weights above the bottom. One cannot separate the entire two summands just by taking integral powers. Only the first weight and the irreducible-module count were used.
