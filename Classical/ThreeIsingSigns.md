# What is the least energy needed to remove all currents?

[Follow-up · A physical reason for the three numbers, and the limits of that argument](PhysicalSelection.md)

**12 December 2026 · Classical research proposal for review.** AI-generated. [Shortest proof](Notes/FirstTwist.md) · [Sharp counterexample](Notes/TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) · [Three signs](Notes/ThreeSignProof.md) · [Geometry](Notes/EightDirections.md) · [Icosahedron](Notes/IcosahedronTest.md) · [Checks](Notes/three_signs.py)

**Can a simple change of boundary condition remove every continuous symmetry?** When two constructions do that at the same energy, how many independent currents can they remove, and how many states can share the lowest energy?

In a particular class of quantum theories, we find a sharp answer. The construction that succeeds at the lowest energy, removes the most currents at that energy, and retains the most ground states at those two limits gives Moonshine. Its symmetry group is the Monster. We require a source that cannot split into independent holomorphic theories. The [precise hypotheses and proof](Notes/FirstTwist.md) matter.

## The short argument

A current is a state of energy one that generates a continuous symmetry. Start with at least one current. Change the boundary condition by a symmetry of order two. The new theory keeps the original states fixed by that symmetry and adds the integer-energy states from the new boundary condition, called the twist. Mathematicians call this construction an orbifold.

Every original current must change sign. The difficulty is that new currents can appear. In the theories considered here, the positive twisted energies come in half steps. Energy one immediately gives a current. A ground state at one half would also produce a current because an original current now has an oscillator that raises energy by exactly one half. That leaves three halves as the first possibility.

| Question, in order | Sharp answer |
|---|---:|
| How low can the twisted ground energy be? | $3/2$ |
| At that energy, how many currents can be removed? | 24 |
| At both limits, how many twisted states can have the lowest energy? | 4,096 |

Energy here means conformal weight in the twisted theory. It does not measure the work done in a laboratory. The key step is to count the same states with space and time exchanged. The currents give a known factor in the count. Any additional sector contributes a sum of positive and negative signs. That sum cannot exceed the count obtained by replacing all the signs by plus. The rate of growth gives the bound of 24. The leading coefficient gives 4,096 and [detects an extra sector coupled to the currents](#what-the-ground-states-count).

The Leech lattice construction attains all three limits. Once the first two limits are reached, the same conclusion follows from **any count above 2,048**. We make no assumption about the central charge or a lattice at the start. This explains what selects the Monster within this problem. An independent reason for physics to prefer this optimization is still missing.

## Why three Ising signs?

The original route into the problem was to study one of the simplest elementary symmetries. The shorter argument above lets us deduce these symmetries at the end.

An Ising model supplies an elementary sign change. Its spin states get a minus sign. The other states keep a plus sign. Use one combined sign from several independent Ising models, where independence means their Virasoro algebras commute.

| Number of signs | What happens when every original current changes sign |
|---|---|
| One | The spin sector still contributes the original current count after the twist. |
| Two | The vacuum gives a new state at energy one. That single state suffices for failure. |
| Three | The vacuum gives a state at energy $3/2$. This time success is possible. |

The reason can be expressed in one inequality. In the [precise setting of the proof](Notes/ThreeSignProof.md#statement), let $h$ be the lowest twisted energy and $k$ the number of signs. Success requires

$$
\frac32\le h\le \frac{k}{2}.
$$

The first inequality was proved above. For the second, each Ising vacuum becomes a state of energy one half when the spatial and temporal boundary conditions are interchanged. The original vacuum therefore supplies an actual state at $k/2$.

At three, whether an unwanted current appears can be checked using just weights one and two in the original theory. The [finite test](Notes/ThreeSignProof.md#3-a-finite-test-at-three) gives the exact multiplicities to examine.

## Why eight, and why the Monster?

Each reversed current has Ising energy $1/16$. The sum of the Ising energies on an orthonormal eigenbasis of currents is at most $1/2$. Thus a single sign can reverse at most **eight** current directions.

Now ask that **the original currents account for the entire stress tensor**, the operator that specifies energy. All the currents must commute, because the bracket of two reversed currents would survive. Under the mathematical hypotheses in the [proof](Notes/ThreeSignProof.md#5-when-the-minimum-determines-the-monster), this gives a lattice theory. The lattice must be even and unimodular, and a vector of squared length two would give extra noncommuting currents. The first possible dimension is 24, where the lattice is uniquely the Leech lattice.

Three signs can cover at most 24 directions. The first allowed lattice needs at least 24. Equality forces the three reversed spaces to be perpendicular even if we allow arbitrary Ising factors in this second argument. The [multiplication calculation](Notes/EightDirections.md) forces exactly 240 momenta in each space, the geometry of the eight-dimensional $E_8$ roots. The Leech lattice admits precisely this kind of construction.

The combined sign reverses the lattice. Its orbifold is Moonshine. To understand the size of its symmetry group, the next step is [why extra symmetries exchange states from different parts of the construction](Notes/ThreePieces.md). Three signs suffice to specify the operation. Generating the Monster is a different group-theoretic question.

## What the icosahedron contributes

The icosahedron gives an independent way to reach the same eight-dimensional geometry. Its lifted rotations have nine irreducible representations. Coupling each to a two-dimensional spinor gives the edges below. The same numbers occur in the products of two Monster involutions of class 2A.

![The binary icosahedral dimensions, Monster classes and Ising overlaps on the extended E8 tree](Notes/extended_eight.svg)

The [comparison](Notes/IcosahedronTest.md) reproduces all nine overlaps, reconstructs the tree under two explicit rules and exhibits a failed attempt to realize adjacent nodes simultaneously. It also predicts transition probabilities for a qubit coupled to a particular set of charges in the known Monster. The three-sign argument works independently of this diagram.

## What the ground states count

Can we drop the requirement that the currents account for all the energy? Count the states at the lowest twisted energy, before taking the integral part of the orbifold. For 24 currents reversed by three Ising signs the [ground-state calculation](Notes/TwistedGroundCount.md) gives a geometric meaning to that count. **It equals the number of allowed ways to join the three eight-dimensional lattices.** Each way is a coset of the sum of the three pieces.

| Source | Currents | First twisted energy | States at that energy |
|---|---:|---:|---:|
| Leech theory | 24 | $3/2$ | 4,096 |
| Leech theory with an untouched copy of Moonshine | 24 | $3/2$ | 4,096 |
| [A coupled theory of central charge 48](Notes/TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) | 24 | $3/2$ | 2,048 |

The middle example gives two copies of Moonshine after the operation. The third example goes further. Its extra sector cannot be removed by separating independent theories. It obeys the three-sign test and has no currents after the operation.

For the three-sign construction, the number of ways to join the pieces is a power of two, at most 4,096. **Any count above 2,048 forces the Leech theory up to an independent tensor factor.** If the source cannot split into independent holomorphic theories, that forces Moonshine as the result. The third example makes the threshold sharp.

These are mathematical selection criteria. We have no general law of physics requiring the counts to be maximal or every theory without currents to arise this way.

## Next research plan

1. **Find an independent reason for the last optimization.** At the minimum energy and maximal current count, compare the Leech theory and the coupled example. They agree on the first two observables. Does a requirement on how the charged fields can be measured or reconstructed distinguish them without referring to the ground count itself? Reject any proposed condition that also holds for the coupled example.
2. **Try to beat three.** Keep a nonzero current space and allow additional energy, but drop independence of the Ising stresses. A two-sign candidate must have at most 16 currents, a product acting as inversion on them, and no twisted state below $3/2$. Test whether the product can meet these bounds when its two Virasoro algebras fail to commute. The character permutation proof cannot be used in this case.
3. **Look for a physical origin of the diagram.** Construct a coupling intrinsic to pairs of class 2A, or prove that the desired coupling violates a fusion rule. The proposed charge experiment uses a different involution class. Recovering an identical numerical graph will only be persuasive if the states and the operation can be identified independently.

The first question has priority because the coupled example passes both the energy and current tests.

## Reproduce the finite checks

Run from the repository root with Python 3.9 or later and no extra packages.

~~~sh
python3 -B Classical/Notes/three_signs.py
~~~

The script checks all 27 Ising label triples, the glue classes for two, three and four blocks, the 240 roots and their moments, the nine overlaps and power maps, all 34,560 decreasing trees, and the spinor tensor products using exact arithmetic. These computations check the finite steps only. The general arguments need independent human review.
