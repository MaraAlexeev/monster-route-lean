# Two ways to reach Moonshine, and the symmetry between them

**12 December 2026 · Classical arguments for review**

[Proof of the energy criterion](Notes/WindingGap.md) · [Proof of the symmetry argument](Notes/TwoDescriptions.md) · [Checks](Notes/shifted_circle.py) · [Earlier physical tests](PhysicalSelection.md)

Why does the Monster have symmetries that are so hard to see in its construction? A useful place to start is with two different ways of constructing **the same theory**. A simple rotation in one description can mix states that have entirely different origins in the other.

The physics gives a way to find both descriptions.

## A question about one string

Imagine a string wrapped around a circle. Make the circle smaller. Usually this makes wrapping cheaper. But a trip around the circle can also change the internal state of the string. To return consistently, the string may need momentum, and maintaining momentum on a small circle costs energy.

**Can every wrapped string in a specified class stay above a fixed positive energy, however large or small the circle becomes?**

Take the protected single-string states called BPS states, in the free, factorized models specified in [the calculation](Notes/WindingGap.md#the-spectrum-being-tested). A turn around the circle applies a symmetry of finite order $n$. We assume central charge 24 and the usual positive, anomaly-free cyclic orbifold conditions. We specify neither the starting lattice nor the final symmetry group.

In this family the answer is **yes exactly when the large-circle theory is Leech and the small-circle theory is Moonshine**. The minimum energy is then $\sqrt{2/n}$ in the chosen units. Inversion, the order-two symmetry, gives the largest possible minimum. Order three also works.

## Why the number 24 appears

A current is a weight-one state, usually associated with a continuous symmetry. If there is a current at the small-circle end, some wrapped states become arbitrarily light there. So assume that end has no currents.

[The calculation](Notes/WindingGap.md#the-identity-at-arbitrary-order) then reduces to one equation.

$$
\frac{\text{number of original currents}}{24}
+\sum_{\text{crossings}} \text{winding}\times\text{internal multiplicity}=1.
$$

A crossing occurs when momentum and winding cancel at a finite radius. We count each pair of opposite charges once, using positive winding. The sum is a nonnegative integer.

* **No crossing** forces 24 original currents. At central charge 24 that identifies the Leech lattice theory by a theorem of Dong and Mason. The same calculation fixes the first twisted energy, and Carnahan's orbifold theorem identifies Moonshine at the other end.
* **A crossing** forces zero original currents. There is exactly one crossing, with winding one and multiplicity one. Reading the equation from the other end fixes the momentum label to $-1$. The extra current there gives a reflection identifying the two endpoint theories.

This second conclusion works directly for composite orders as well as primes. It shortens [one step of the earlier paper](../PaperProof.md#6-prime-moves-between-quiet-theories).

## Where the extra symmetries come from

Start with the Leech lattice. Choose inversion and a rotation of order three with no fixed direction. Each gives Moonshine. Their product, of order six, has a different behavior.

![The inversion and order-three branches stay above zero. The order-six branch touches zero at the self-dual radius.](Notes/winding.svg)

*Each curve follows one specific winding-one mode. The horizontal coordinate is the radius multiplied by $\sqrt n$. The momentum labels are integers in the covering-circle convention. [Rebuild the plot](Notes/winding_figure.py).*

The order-six circle has Leech at both ends. At its special radius, a state of internal weight $5/6$ receives another $1/6$ from the circle. Together these give a weight-one current. The resulting reflection exchanges the **two intermediate constructions** of Moonshine.

In the inversion construction, some states come from the lattice and others have to be added. Let $s$ be a state of the first kind and $t$ a state of the second, chosen as in [the explicit calculation](Notes/TwoDescriptions.md#a-rotation-on-two-explicit-states). In the order-three construction a simple change of phase acts on them as a rotation,

$$
s\longmapsto -\tfrac12 s+\tfrac{\sqrt3}{2}t.
$$

This explains why the rotation preserves all the multiplication laws. In the second construction it comes from a symmetry of the lattice theory that extends to the whole orbifold. In the first construction it mixes the two kinds of states.

The [group argument](Notes/TwoDescriptions.md#a-short-simplicity-argument) uses two such rotations and the known symmetries preserving the division to prove simplicity. Established group theory identifies the Monster. With one additional result on the order-three symmetries, **one** such rotation together with the symmetries preserving the division generates the whole group.

## What the physics does and does not explain

Ordinary momentum–winding exchange alone fails. The two ordinary circles have different numbers of light states. The shift and internal twist are essential. Nor is the gap a requirement of T-duality. In fact, requiring it in both directions is impossible. The wrapped states in one description are momentum states in the other.

The next physical question is what could distinguish the two directions before a theory is selected. One test would be to follow the charge constraints of the [compensating strings](Notes/PhysicalControls.md#the-extra-check-that-changes-the-interpretation) through the shifted compactification and check whether a low-energy sector isolated from wrapped strings is required or even survives. The free spectrum alone cannot decide this. The [neutral string count](Notes/NeutralCount.md) tests both charge constraints together and explains why that comparison still leaves the direction open.

These are AI-generated arguments for human review. The constructions, reflection and major classification inputs have precedents cited in the proofs. The proposed synthesis and the [358 finite checks](Notes/WindingGap.md#how-to-reproduce-the-checks) are separate from the earlier formal verification. No claim is made that nature selects this background or that every currentless theory is Moonshine.
