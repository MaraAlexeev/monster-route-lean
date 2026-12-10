# How much can we keep when continuous symmetry disappears?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Start with a complete algebra that has continuous symmetries. We work in two-dimensional conformal field theory. Here *complete* means that the algebra itself is its only irreducible ordinary module. The [precise conditions](#exact-statement-and-proof-details) restrict which subalgebras we may retain. Keep a subalgebra with only finitely many symmetries. How much of the original algebra can we keep?

Among the cases that retain the largest possible fraction, take the smallest. Now ask a second question. **If we enlarge the retained algebra again, must we get the original one back?**

In the class of algebras defined below, the answers are particularly simple.

* We can keep at most **half** of the states in the limit of high energy.
* The smallest example attaining half has 24 units of central charge. The original algebra is the one constructed from the Leech lattice. The retained part consists exactly of the states invariant under lattice inversion.
* Under the same energy grading there are precisely **two** proper simple extensions of this part, up to isomorphism. One restores the Leech lattice algebra and its continuous symmetries. The other gives Moonshine. Its full symmetry group is finite and is the **Monster**.

We did not specify a lattice, an involution, 24 dimensions, a second completion, or a lower bound on the number of symmetries. We did choose a class of algebras, a way to compare sizes, and an optimization problem. Those choices matter.

## What counts as keeping a state?

The algebras have levels numbered $`0,1,2,\ldots`$, with finitely many independent states at each level. A subalgebra $`U`$ of $`V`$ retains a space of states at each level and **all their products**. If we keep two vectors we must keep every coefficient of their product. Merely matching dimensions in two unrelated systems would not meet the condition.

Count the fraction of independent states retained at level $`n`$,


```math
f_n=\frac{\dim U_n}{\dim V_n}.
```


We maximize the limit of these fractions as $`n`$ grows. Under our assumptions the [limit exists](BlindMinimum.md). We use central charge, a measure of the growth of the number of states, to break ties in favor of the smallest system.

For a sense of the numbers, the two possible enlargements have the following dimensions.

| Level | Retained part | Leech lattice algebra | Moonshine |
|---|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 0 | 24 | 0 |
| 2 | 98,580 | 196,884 | 196,884 |

Half is a limiting value. Already at level two we keep slightly more. The two enlargements have the same dimensions at every level from two onward, even though their symmetry groups are very different.

<!-- COUNTS -->

## Why half is the limit

The essential fact about our class of algebras is that the additional states come in entire families. Multiplication by retained states takes a vector in a family to vectors in the same family. An irreducible family is called a simple module.

A standard theorem of [Dong, Jiao and Xu](https://arxiv.org/pdf/1201.2738) puts a lower bound on the size of each family. Averaged with the weights specified below, every additional simple module contains at least as many states in the limit as the retained algebra itself.

We must remove something, since the starting algebra has continuous symmetries. Removing even one family therefore costs at least half. If we achieve half, the original algebra consists of the retained part $`U`$ and exactly one additional family $`X`$ of the same asymptotic size.

There is also an algebraic consequence of equality in the dimension bound. The family $`X`$ is invertible under fusion. This means that it has an inverse family and their only possible product type is $`U`$. Here $`X`$ is its own inverse, since it is the only additional family and the original algebra has a nondegenerate pairing. Thus


```math
U U\subset U,\qquad U X\subset X,\qquad X X\subset U.
```


We can fix $`U`$ pointwise and negate $`X`$. The three product rules prove that this sign change preserves every product. **An involution follows from keeping as much as possible.** We never had to choose one.

## Why the Leech lattice occurs

Weight-one states, called currents, generate infinitesimal symmetries in this setting. Since $`U`$ has only finitely many symmetries, every current of the original algebra lies in $`X`$.

The Lie bracket of two currents is itself a current. But the product of two states in $`X`$ belongs to $`U`$. The bracket must therefore be zero.

So the original algebra has currents, and **all of them commute**. This is a strong restriction on a small complete algebra. By the [small central charge theorems of Dong and Mason](https://arxiv.org/abs/math/0203005), the first possible central charge is 24, and at 24 the only such algebra is the Leech lattice algebra.

At this minimum the sign change negates all the currents of the Leech lattice algebra. In a lattice algebra these currents measure the components of lattice momentum. Negating all the measurements takes momentum $`v`$ to $`-v`$. Up to an isomorphism, the sign change is precisely lattice inversion. This identifies $`U`$.

## Why there is one alternative

The classical module calculation for the inversion-invariant part of the Leech lattice algebra gives four possible families. The lowest weight is the first level at which a family has a state.

| Family over $`U`$ | Lowest weight | Role |
|---|---:|---|
| $`U`$ | 0 | Already present |
| Inversion-odd lattice states | 1 | Restore the original algebra |
| Half-integrally graded twisted states | $`3/2`$ | Excluded by integer grading |
| Integrally graded twisted states | 2 | Give Moonshine |

Each of the two eligible additions works by itself. We cannot add both. Their product would have to lie in the excluded family, and in a simple vertex algebra the product of two nonzero vectors cannot vanish identically. Nor can we add repeated copies or vary the products to make another algebra. The relevant spaces of product maps are one-dimensional, as detailed below.

Thus the only alternative restores none of the currents. Its first new states have weight two, where many retained states already occur. The [proof of triality](WhyNow.md) explains why some of those retained states can be exchanged with new ones by actual symmetries. The classical identification of the full group with the Monster is due to the work on the Frenkel–Lepowsky–Meurman construction. See [their announcement](https://pmc.ncbi.nlm.nih.gov/articles/PMC345262/) and [Höhn and Seysen, Theorem 2.16](https://arxiv.org/pdf/2508.01037).

## Exact statement and proof details

Work over the complex numbers with bosonic vertex operator algebras. Let $`V`$ be strongly rational and holomorphic with positive central charge. Here strongly rational includes simplicity, CFT type, self-contragredience, rationality and $`C_2`$-cofiniteness. Holomorphic means there is just one irreducible ordinary module, $`V`$ itself. This is our meaning of **complete**.

Let $`U`$ be a strongly rational conformal subalgebra, with every nonvacuum simple module of strictly positive lowest weight. It shares the vacuum and conformal vector of $`V`$. Require $`V_1\ne0`$ and $`U_1=0`$. For the equivalence of this formulation with continuous and finite conformal symmetry, respectively, one can use [Han, Theorem 1.1](https://arxiv.org/abs/2611.28814), a recent preprint identifying derivations with current zero modes, and finite-dimensional algebraicity. The statement in terms of currents is independent of this preprint.

First maximize $`\lim f_n`$, then minimize the central charge. The elementary argument below even works with the lower limit in place of the limit. The optimizing inclusion is unique up to isomorphism. At that optimum we classify **all proper simple conformal extensions of $`U`$ of CFT type**, up to isomorphisms fixing $`U`$. We do not assume that these extensions are holomorphic.

**The upper bound.** Use $`Z_M(t)=\sum_n(\dim M_n)e^{-tn}`$ for $`t>0`$, allowing the actual weights of the module $`M`$. The common central charge shift cancels. The quantum dimension $`d(M)`$ is the limiting ratio $`Z_M(t)/Z_U(t)`$ as $`t`$ decreases to zero. Under our hypotheses a simple has $`d(M)\ge1`$, with equality precisely for an invertible simple. The decomposition over $`U`$ is finite since the list of simple types is finite and each lowest weight space is finite. The vacuum copy has multiplicity one by weight zero. Hence


```math
\liminf_{n\to\infty} f_n
 \le \lim_{t\downarrow0}\frac{Z_U(t)}{Z_V(t)}
 =\frac{1}{1+\sum_{M\ne U}m_M d(M)}\le\frac12 .
```


The first inequality just averages the fractions with positive weights. Any fixed finite set of levels contributes a vanishing proportion since the denominator diverges. The levels in the denominator are nonempty for all sufficiently large $`n`$, already by translation of a current. This argument only needs a bound on the lower limit. At equality the decomposition and sign above follow, since the invariant form restricts the contragredient pairing to the unique extra summand.

For the existence of the ordinary limit, modular inversion gives vacuum dominance for both character series, uniformly in each fixed cone at zero. The coefficients are eventually nondecreasing by injectivity of translation at positive weight. [The separate derivation](BlindMinimum.md) applies the precise Tauberian theorem to get $`f_n\to S^U_{00}`$, the vacuum entry of the modular inversion matrix. This also equals the limiting weighted fraction, so the gap in the overlap review (additional notebook, AttackOverlap.md) applies. **Any retained fraction above one third is already one half.**

**Identification.** Holomorphic central charges are multiples of eight. The algebras at eight and sixteen have nonabelian weight-one Lie algebras. At 24 the nonzero abelian case is $`V_\Lambda`$. Two automorphisms negating every current there differ by one fixing the currents. Such an automorphism preserves the one-dimensional ground space at each momentum. Its scalars form a lattice character by the leading products, and the oscillators determine its action on all states. Every complex lattice character has a square root. Conjugating the standard inversion lift by the appropriate square root gives the required involution. Its fixed subalgebra is therefore $`V_\Lambda^+`$ up to conjugacy.

**Attainment at individual levels.** Write $`s`$ for inversion. The fraction fixed at level $`n`$ equals


```math
\frac12\left(1+\frac{\operatorname{tr}(s\mid V_n)}{\dim V_n}\right).
```


Nonzero momenta occur in exchanged pairs, so only zero momentum contributes to the trace. Inversion negates each oscillator. The trace series, without a central charge shift, is


```math
\prod_{m\ge1}(1+q^m)^{-24}
 =\prod_{m\text{ odd}}(1-q^m)^{24}.
```


Thus the absolute trace is at most the number of partitions of $`n`$ into odd parts with 24 colors, using each size at most once per color. The dimension is at least the number of unrestricted 24-colored partitions, from oscillators alone.

Here is an elementary comparison. Fix $`k>24`$. For a restricted partition with at least $`k`$ parts, choose a part of size at least three and split it into an even part and a one of the same color. There are at least $`k-24`$ choices. Each gives an unrestricted partition. Its sole even part determines the split uniquely, since copies of a one of the same color are indistinguishable. The proportion contributed by these restricted partitions is therefore at most $`1/(k-24)`$.

For fixed $`k`$, partitions with fewer than $`k`$ parts have at most polynomial growth in $`n`$. The unrestricted count grows faster than every fixed polynomial. For instance choose any fixed number of distinct sizes greater than one, allow up to $`\lfloor\sqrt n\rfloor`$ copies of each and fill the remainder with ones. Letting $`k`$ grow proves that the trace divided by dimension tends to zero. This proves attainment grade by grade.

**Extensions.** The four-module list, the fusion group of order four with each nonidentity element of order two, and the extension results follow from [cyclic orbifold theory](https://arxiv.org/pdf/1507.08142) and the lattice inversion calculation. The twisted vacuum weight is $`24/16`$. In particular $`U`$ has the stated regularity and positivity. To exclude multiplicities, fix one copy of an extra module. Products with all copies of that same module take values in the single vacuum copy. As the space of such intertwining operators has dimension one, two copies would give a nonzero linear combination with identically zero product against the fixed copy. Simplicity excludes this. The remaining scalar choice in the square of the extra module is removable by a square root. Both extensions exist by the lattice and Moonshine constructions.

Here we take the full symmetry group when identifying the Monster. If instead we require every retained vector to be fixed, the group has just two elements in either extension.

The displayed level-two count is $`24\cdot25/2+196560/2`$ for the retained part. Equality of the two full characters above level one follows from modularity at charge 24. Their difference is the constant 24.

## What this explains and what it leaves open

The optimization forces inversion, the dimension, the original lattice, and a unique alternative. We can ask it before knowing there is any alternative. We still need the theory of vertex operator algebras and the classification in small central charge. The problem does not show that every complete algebra of charge 24 without currents is Moonshine.

Dropping *all* conditions on the retained algebra fails. A counterexample in eight dimensions (additional notebook, AttackOverlap.md) keeps half in the limit and has no currents, but has a proper nonzero ideal. This shows why some restriction is needed. It does not show that every technical hypothesis above is necessary.

A symmetric variant (additional notebook, GeometricMinimum.md) starts with two distinct completions and asks how much they can share. A different extremal problem (additional notebook, MostSymmetry.md) dispenses with the retained subalgebra entirely. These are private arguments for expert review. No claim of novelty is made.
