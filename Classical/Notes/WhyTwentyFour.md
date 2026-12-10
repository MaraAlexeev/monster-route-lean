# Why 24? A second explanation from physics

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[The three-block construction](ThreeBlocks.md) · Detailed argument (additional notebook, ExplanationReview.md) · Independent check (additional notebook, PhysicsCheck.md)

There is a way to predict the number 24 without mentioning a code, a lattice or a group. It starts with a question about supersymmetry.

## Can one choice remove every continuous symmetry?

In certain two-dimensional theories with fermions, there are two standard ways of constructing a bosonic theory. Both keep the same collection of ordinary states. From another collection, called the Ramond sector, one construction keeps the even states and the other keeps the odd ones. Both choices give consistent products under the hypotheses below.

Can the first result have continuous internal symmetries while the second has only finitely many?

In this setting the states responsible for continuous symmetries have energy one. So the two choices would have to give different numbers of states at energy one.

Here is the whole numerical argument. Supersymmetry gives an operator $`Q`$ that interchanges even and odd Ramond states at the same energy $`E`$. Applying it twice multiplies the state by


```math
E-\frac{c}{24},
```


where $`c`$ is the central charge. We use energy to mean conformal weight $`L_0`$. The subtraction is the usual shift in passing to a cylinder.

Whenever that number is nonzero, we can undo $`Q`$ by applying it again and dividing by the number. So the even and odd spaces have exactly the same dimension at that energy. The only possible discrepancy is at $`E=c/24`$.

We need the discrepancy at $`E=1`$. Therefore **$`c=24`$**.

The same calculation predicts that changing the choice will leave the number of states at **every other energy** exactly unchanged.

## Does this actually happen?

Yes. The two outcomes are the Leech lattice theory and Moonshine. The former has 24 states at energy one. Moonshine has none. At energy two both have 196,884 independent states. The two spaces have different multiplication.

There is a reason to look for a lattice here. All the energy-one states of the first theory must come from the part omitted by the second choice. The product of two states in that part takes values in the shared part. In particular their Lie bracket would have to be a shared state of energy one. There are no such states. Thus the infinitesimal symmetries commute.

At central charge 24 the [small-charge classification of Dong and Mason](https://arxiv.org/abs/math/0203005) identifies the complete theory with nonzero commuting currents as the Leech lattice theory. Reversing those currents gives lattice inversion up to conjugacy. The common part is its invariant algebra. Completing it the other way gives Moonshine.

Actually constructing the supersymmetry matters here. The idea is due to [Dixon, Ginsparg and Harvey](https://doi.org/10.1007/BF01217740). [Moore and Singh](https://arxiv.org/abs/2309.02382) provide the explicit supercurrent that gives $`Q`$.

## Why is the remaining finite group so large?

The pairing above explains the counts. It does not give a symmetry of the new multiplication. That takes a second argument.

The [three-block construction](ThreeBlocks.md) exhibits a change of binary coordinates that respects multiplication. Already at energy two it exchanges whole families of retained states with added states. Together with the symmetries preserving the original division it generates the Monster.

There is a mathematical connection between the two arguments. In the three-block construction one can make 31 different sign choices corresponding to 31 divisions. Our calculation with the spin representation (additional notebook, ExplanationReview.md) shows how to choose a single supercurrent whose line is preserved by the spin matrices associated with all 31 signs. Other divisions can be incompatible with that particular choice. This calculation is a private proposal with an independent review (additional notebook, SpinLinkReview.md). Preserving a line in the spin representation and changing the division in Moonshine are different actions.

A useful comparison is [the Barnes–Wall example at 32](https://arxiv.org/abs/1310.6832). There too the inversion construction removes all currents and gives extra symmetries. But the new states in the relevant half-integer sector start at weight $`5/2`$, too high to supply the required supercurrent of weight $`3/2`$. Its group also has a large proper normal subgroup. Removing continuous symmetry alone explains neither the exact equality of higher counts nor the simplicity of the Monster.

## Scope

We work with self-dual chiral spin theories with a genuine $`N=1`$ supercurrent for the full stress tensor. We require the usual positivity and regularity hypotheses under which both bosonic extensions are holomorphic, as specified in the technical note (additional notebook, ExplanationReview.md) and [Höhn and Möller](https://arxiv.org/abs/2303.17190). Physically the two constructions differ by the sign used in summing over spin structures. Merely renaming even and odd states would change nothing.

For a related motivation, the reflecting-end problem (additional notebook, Phenomenon.md) asks how many distinct reflection laws can be possible when none can be adjusted continuously. These are mathematical models. No claim is made that a material realizing the Monster has been observed.
