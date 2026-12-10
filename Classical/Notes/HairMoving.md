# A continuously adjustable energy in a theory with finite symmetry

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Consider a simple question about energy. Can we divide the total energy into two independent parts, then continuously change the division, even though the system has only finitely many symmetries?

For a particle in a plane this distinction is easy to see. Resolve its kinetic energy along a pair of perpendicular axes. Turn the axes a little and both contributions change, with their sum unchanged. This calculation works even if the particle moves in a crystal with very few rotational symmetries. A rotation that preserves the kinetic energy can fail to preserve the interactions.

In the quantum problem below we specify **no axes at all**. We ask only that there be a continuous choice of one part of the energy. How small can that part be?

**Our proposed answer is that in the smallest complete chiral theories with finite symmetry, one unit of central charge is the minimum for a continuously adjustable part. Moonshine attains the minimum. Any theory attaining it is Moonshine.** Its full symmetry group is the Monster.

This is a private classical argument for expert review. An [independent model review](HairArcAudit.md) found no gap assuming the cited results. The cited classification and orbifold results are substantial. The short question should not suggest an elementary proof of the existence or simplicity of the group.

## The precise question

A local stress tensor specifies the energy operators in a chiral conformal theory. Central charge measures the size of its contribution. Two commuting stress tensors add, and their charges add. Their state spaces need not be independent tensor factors. Here independence means that the two sets of energy operators commute. We require an actual stress tensor for each part. Simply multiplying the full stress by a fraction fails its multiplication rule.

Work with nontrivial strongly rational holomorphic unitary vertex operator algebras. In particular the only irreducible ordinary representation is the vacuum representation. Require no currents, meaning no weight-one states. In this setting [Han's recent theorem](https://arxiv.org/pdf/2611.28814v1#page=1) makes this equivalent to finite automorphism group. The argument can take absence of currents directly, without that preprint.

First minimize the central charge of the whole theory. It is 24 by [Dong and Mason](https://arxiv.org/pdf/math/0203005#page=3) and the existence of the Frenkel–Lepowsky–Meurman example. Now minimize the positive central charge of a local stress tensor that can vary continuously inside the theory.

Equivalently, in the real weight-two algebra use the product $`ab=a_1b`$ and the invariant form normalized at the vacuum. Reality means invariance under the unitary conjugation. At charge 24 the following is our proposed test.

> If there are infinitely many real solutions of
> 

```math
>                     ee=2e,\qquad (e,e)=1/2 ,
>
```


> the full symmetry group is the Monster.

These equations involve just multiplication and length, with no prescribed relations between distinct solutions. The global hypotheses on the chiral theory are essential to the proof. We make no assertion for arbitrary algebras with an inner product.

## Why one is the first possible value

In the absence of currents the equation $`ee=2e`$ is enough to give a local stress tensor. Its charge is $`2(e,e)`$. Indeed the missing singular products follow by weight and skew symmetry. The complementary vector $`f=\omega-e`$ is another stress tensor commuting with $`e`$, where $`\omega`$ is the total stress tensor. These are the standard weight-two identities, also detailed in [the frame argument](HairFrame.md).

If the solutions accumulate, take a limiting direction $`v`$ of unit secants at an accumulation point $`e`$. Fixed length makes the solution set compact. Expanding the multiplication equation to first order gives


```math
e_1v=v.
```


Thus $`v`$ has energy one for $`e`$, and likewise energy one for its complement. It is highest weight for both. The lowering operators kill it by absence of weight one and by positivity of the separate energies. The latter follows by taking a negative eigenvector in the lowest possible total grade and computing the squared norm after applying the corresponding translation.

A unitary Virasoro theory of charge below one cannot have such a highest vector. This follows immediately from the [unitary discrete series](https://arxiv.org/abs/1012.6003), with the short arithmetic in [§2 here](HairFrame.md). So the continuously adjustable part costs at least one unit. Isolated stress tensors may be smaller. The charge is itself constant along a smooth path. Differentiating gives $`e_1\dot e=\dot e`$. Pairing with $`e`$ and using $`e_1e=2e`$ gives $`(e,\dot e)=0`$.

In Moonshine the bound is attained. In the Leech construction, the states describing individual free currents are removed by simultaneous inversion. Their **squares** survive. For every unit direction $`h`$ the local free stress $`h(-1)^2\mathbf1/2`$ survives and has charge one. Turning $`h`$ changes the square continuously. The difficult direction is to deduce this free structure from the existence of some variation, without presupposing the Leech construction.

## Why motion forces the even products of one free current

At equality the multiplication detects more than the tangent vector. There is a precise calculation in [One moving stress tensor](HairSingleFlex.md). Its two main ideas are these.

* Follow the equation $`ee=2e`$ beyond first order. For a normalized direction of motion $`v`$, one obtains $`v_1v=2e+b`$, with $`b`$ entirely in the complementary theory, and $`(b,b)=2`$. This also works at singular accumulation points, using real algebraic curve selection. The third-order condition matters. The [local counterexample](HairSingleFlex.md) satisfies the first two orders and fails the third.
* Compare the different orders of multiplying four copies of $`v`$. At charge one the possible intermediate highest weights in the first component are only $`0,1,4`$. Separate its coordinate from the complementary coordinate by differentiating with its own translation. The resulting rational function has a particularly simple pole comparison. If the weight-four primary were absent from the first component alone, it would give $`(b,b)=2/3`$.

Here primary means a state killed by all energy-lowering Virasoro operators. Thus a weight-four primary has to be present with zero complementary energy. The proof even computes the squared norm of its specified projection as $`2/3`$.

Now use [Carpi, Gaudio and Giorgetti's discrete extension theorem](https://arxiv.org/pdf/2609.00347#page=35). The algebra generated by this primary and $`e`$ can be realized as the invariants of a compact group of ordinary three-dimensional rotations in a rank-one lattice theory. In that realization the new primary corresponds to an invariant real traceless symmetric matrix. Such a nonzero matrix has a distinguished eigenline preserved by the group. Along that line the even products of a free current are invariant. They all belong to our original theory. The current itself cannot belong, since weight one is empty.

This use of charge-one theory is local. It requires no rationality assumption on the complementary stress tensor's representation theory.

## Why one missing current leads to the Leech lattice

[The torus calculation](HairOneAxis.md) is the second part of the proof. We can insert two copies of the missing current close together by using their even product. Moving one insertion around a torus can introduce a minus sign. The torus has two independent circuits, so there are four sign patterns.

The key is that the two circuits can be interchanged. The coefficient at a collision measures the trace without the two insertions. Reading these coefficients at the four translated collisions separates the four traces. Interchanging the circuits exchanges two of them. A nonzero contribution from the vacuum forces a nonzero contribution from the sector with half-integer oscillator frequencies.

The known multiplication rules permit changing the sign of this last kind of state. Interchanging the circuits again, now with that symmetry inserted, gives the spectrum twisted by the symmetry. Here is the entire change in oscillator counting.

| Original contribution | Contribution to the twisted spectrum |
|---|---|
| Even ordinary oscillators at zero momentum | Odd ordinary oscillators |
| Odd ordinary oscillators at zero momentum | Even ordinary oscillators |
| Nonzero momentum | Unchanged |
| Even half-integer oscillators | Odd half-integer oscillators |
| Odd half-integer oscillators | Even half-integer oscillators |

In particular, the original vacuum gives a state of energy one. No other contribution can fall below one. This establishes the conditions for the [cyclic orbifold construction](https://arxiv.org/pdf/1507.08142) with this sign.

This calculation identifies the energies and their multiplicities. It does not identify individual vectors across the two theories. Keep the fixed states and add the integral part of the twisted spectrum. The resulting complete theory now has currents. They must all commute. Indeed, every current is newly added, and the bracket of two newly added currents would have to be a current in the fixed part. There are none there.

At charge 24 that property characterizes the Leech lattice theory by Dong and Mason. The reverse sign negates every current and hence is lattice inversion up to a change of coordinates. Reversing the construction therefore gives Moonshine. Its full group is the Monster by the [classical identification](https://arxiv.org/pdf/2508.01037#page=25).

## What the possible divisions look like

We can go further. In Moonshine consider only the charge-one stress tensors that can move. The proposed [description of their geometry](HairAxisGeometry.md) is particularly simple.

* Start with all the lines through the origin in a 24-dimensional Euclidean space. Opposite directions give the same energy contribution. Mathematicians call this space of lines real projective 23-space.
* There are many copies of this space, one for each conjugate of the defining sign symmetry.
* Most points belong to just one copy. At the directions of Leech vectors of squared length eight, exactly **three** copies meet. Their tangent spaces are mutually perpendicular.
* Whenever two copies meet, they share exactly **24 points**. In either copy these correspond to a complete set of perpendicular axes. The same third copy passes through all 24 points.

This gives a concrete interpretation of triality. At such a point there are three different families in which one can vary the same energy contribution. An order-three symmetry cycles those families. The [short check of the intersections](HairSheetReview.md) and the [distance calculation](HairDistances.md) give details. These further claims are separate from the argument identifying Moonshine.

## Where do the extra symmetries come from?

The continuous freedom in choosing a local stress tensor is compatible with very few symmetries of the full multiplication. Why, then, are there so many?

In the Leech construction one first separates the states inherited from the lattice from the new states. An explicit transformation preserving multiplication takes some inherited states into the new part. It comes from the same rotation applied in 24 perpendicular directions in a related lattice construction. [See that transformation](WhyNow.md) and [why the products agree](LeechReason.md). Counting only transformations that preserve the original separation would miss most of the group.

There is also a precise analogue of a regular solid. Once Moonshine is identified, retain only the possible charge-one stress tensors and the distances between them. **Their full distance-preserving symmetry group is exactly the Monster.** In fact keep only the finitely many points where the movable families meet. Take their convex hull. This gives a polytope whose full Euclidean symmetry group is the Monster. Its vertices can be specified without naming the group. The [distance proof](HairDistances.md) uses classical representation theory, including the known identification of the group, and works even for a single orbit of such points.

The most economical description uses **only which families meet**. Give each family a symbol. Two copies of a symbol cancel. Whenever three families meet, their three symbols cancel together. These rules give the entire Monster, by a theorem of Ivanov, Pasechnik and Shpectorov applied to the proposed meeting pattern. [Read the argument from triples](HairTriangles.md). The difficult information lies in which triples occur.

## What has changed

The earlier [directional argument](HairFrame.md) asked for consistent energy assignments along every line in a whole 24-dimensional space. The present argument needs just a non-isolated charge-one contribution. It also dispenses with the optimization in [the one-bit proof](HairSign.md) over how much of a second theory can be retained.

The remaining choice is to ask for an adjustable contribution of the smallest possible size. It is an independently definable question about local energy. We do not know whether pure gravity demands it, or whether every current-free theory at charge 24 automatically has it. Human verification and priority remain open. In particular the discrete extension step uses a 2026 preprint. The separate geometry argument should also be checked independently.

[Check the local four-point argument](HairSingleFlex.md) · [Check the torus argument](HairOneAxis.md) · [Read the torus review](HairPoleReview.md) · [Read the independent combined review](HairArcAudit.md)
