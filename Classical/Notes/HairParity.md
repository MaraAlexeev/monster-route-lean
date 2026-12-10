# Can parity force the half-turn sign?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private.** Ordinary unoriented sewing does not give an independent selection rule. There is a geometric obstruction even to rescuing reflection positivity by changing the cut.

## The missing cut

Take the perforated annulus of [the half-turn test](HairHalfTurn.md). Exchange the two halves of its modified double. The reflection fixes the ordinary seams pointwise. On the turned seam it slides every point halfway round. Its quotient identifies antipodes on one boundary of the original preparation, giving a Möbius band with holes. Removing the entire fixed set still leaves a path between the halves through the turned seam.

An ordinary conformal norm double has a separating reflection. **Generically no such reflection exists here, in any channel.** For $`g\ge3`$ the locus of curves with extra holomorphic automorphisms is proper and closed (see [Poonen, introduction](https://math.mit.edu/~poonen/papers/curveaut.pdf)). It cannot contain an open box in the [maximal totally real family](HairZeroReview.md). Off that locus any second antiholomorphic symmetry would give a nonidentity holomorphic automorphism by composition. Thus if displaced roots ever give a strictly negative interval, that open sign condition survives on examples admitting no alternative reflection cut.

The quotient has one crosscap. In a theory admitting unoriented sewing, a state propagated between two identical reflected crosscaps can give a norm. One crosscap against other boundary data gives no such general sign. The original observable lives on the oriented double. Merely identifying its quotient does not equate the observable to a squared quotient amplitude. See [Brunner and Hori](https://arxiv.org/abs/hep-th/0208141) on parity and crosscaps and [Maloney and Ross](https://arxiv.org/abs/1603.04426) on nonorientable AdS boundaries.

## What gauging would require

Spatial parity $`P`$ sends $`J`$ to $`-J`$. It preserves each eigenspace of $`R=e^{i\pi J}`$. Even a parity projection allows odd spin. For example, in a diagonal theory a spin-three derivative of the stress tensor plus its parity image survives and has $`R=-1`$. This illustrates the operator distinction only. The test restricts to preparations without insertions. Declaring $`R`$ itself gauge and trivial on the measured states would predict expectation one, already excluded by the common annulus zero.

Suppose instead that bulk orientation reversal must act internally as a genuine spatial parity on the full local product $`A\otimes\bar B`$. It exchanges the complete $`(h,0)`$ and $`(0,h)`$ fields and transports their operator products. The unique weight-zero states identify those algebras with $`A`$ and the right copy of $`B`$. Thus parity itself identifies the chiral algebras after undoing the right-copy convention (unitary real structures handle conjugation). Requiring this for every candidate paired with Moonshine would already entail the desired identification. Requiring it separately on diagonal completions leaves the sign a square for each one.

Allowing orientation reversal to exchange two different completions also fails to improve the sign. Both orderings give the same $`s_A s_B`$, so averaging them preserves even a negative value. The direct sum with exchange illustrates the arithmetic but has two vacua.

**First unsupported step.** A parity-invariant bulk action would have to admit each independently mixed boundary condition and enforce parity *within that fixed theory*. Invariance of the equations allows parity to transport boundary conditions. It does not establish this stronger assertion. Even on a single diagonal theory the lone reflection supplies at most a reality condition on a chiral line. An antilinear involution of a complex line always fixes a nonzero real line, so it cannot by itself pin the [cancellation graph](HairScan.md). A separate dynamical prediction for that graph or a new positivity theorem for oriented amplitudes remains possible.
