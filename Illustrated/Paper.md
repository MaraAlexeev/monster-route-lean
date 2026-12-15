# The route to the Monster

*In memory of John Horton Conway.*

[Read the interactive edition](https://maraalexeev.github.io/monster-route-lean/) · [Download the HTML](https://github.com/MaraAlexeev/monster-route-lean/raw/refs/heads/main/docs/index.html) · [Works cited](#works-cited) · [Mathematical companion](../Companion.md) · [Lean proof and reports](../QuietChecks/Replay.md)

## TLDR for experts

**[The route theorem](#statements) · [Lean verification](#verification)**

Start with three copies of $`V_{E_8}`$ and take any sequence of [allowed cyclic orbifolds](#rule). If the final symmetry group is finite, the endpoint is Moonshine and its group is the Monster.

**[Twenty-four classical papers for review](https://maraalexeev.github.io/monster-route-lean/papers.html) · 15 December**

**[Two moves from thirteen points](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html).** Can we [close a triangle without adding a coordinate](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-triangle)? Our proposed proof shows that this minimum forces characteristic three and Soicher’s relation. Then [two paths](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#two-frames) share 24 operations. With one more coordinate they can share just four. [Conway’s Y](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#plane-y) · [The spider](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#from-frames-to-spider) · [Matrix recovery](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Plane/LineRigidity.md) · [Calculator](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#try-plane) · [One-page rules](https://maraalexeev.github.io/monster-route-lean/rule-card.html)

**[Three sign changes and the order of the Monster](https://maraalexeev.github.io/monster-route-lean/crayon.html).** How does adding one symmetry help make the group simple? Starting with the established matrix action, two small certificates recover the orbit counts for the order. [Check the calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Finite/README.md)

**[Thirteen points and fifteen primes](https://maraalexeev.github.io/monster-route-lean/thirteen.html).** A marked elliptic curve labels the projective plane used for two explicit generators. A separate arithmetic recipe reproduces the entire order. Why this marking detects all fifteen primes remains open.

**[What can weight six distinguish?](https://maraalexeev.github.io/monster-route-lean/through-six.html)** The proposed comparison shows that every positive solution of the four ordered trace laws passes the reconstruction tests through weight eight. Uniqueness of the input geometry remains open.

**[Why 196,883?](https://maraalexeev.github.io/monster-route-lean/capacity.html)** In a positive real vertex operator algebra of central charge 24 with no weight-one states, we propose a sharp bound of 196,883 primary states of weight two. Equality gives all four ordered trace laws. [Four Casimirs](https://maraalexeev.github.io/monster-route-lean/four-casimirs.html) derives holomorphicity directly at equality. The remaining question is Moonshine uniqueness in this positive class.

**[The Monster as a projective symmetry group](https://maraalexeev.github.io/monster-route-lean/quadrics.html).** Map each weight-two direction to its square in a finite quotient. The proposed reconstruction recovers the original product from the embedded image. Moonshine gives the Monster. Must every equality case give the same image up to projective equivalence? [Checks and failed approaches](https://github.com/MaraAlexeev/monster-route-lean/blob/main/Classical/Calculations/Extremal/README.md)

**[Testing one table](https://maraalexeev.github.io/monster-route-lean/recursion.html).** At equality a prescribed product has at most one positive extension. The [positivity test](https://maraalexeev.github.io/monster-route-lean/positivity.html) stops at weight six. The consistency tests continue at every weight. A [Jacobi calculation](https://maraalexeev.github.io/monster-route-lean/jacobi.html) restricts infinitesimal changes. If two systems of quadrics can be made to agree after omitting at most 650 dimensions on each side, [the theories are isomorphic](https://maraalexeev.github.io/monster-route-lean/separation.html). We have no proof that such an overlap must occur.

**[A global maximum cannot have exactly three interior energies](https://maraalexeev.github.io/monster-route-lean/three-energies.html).** Under the four trace laws, three levels at a maximum would force the Potts spectrum. [Its products give a larger value](https://maraalexeev.github.io/monster-route-lean/potts.html), a perpendicular pair of axes and three independent commuting rotations of order three. The remaining case has four or more levels. These are classical proof proposals for review.

**[Two energies and 496 axes](https://maraalexeev.github.io/monster-route-lean/two-energies.html).** Under four mixed trace laws, finding a split with just two shared energy levels is equivalent to finding an Ising axis. One case gives 31 frames of 16 axes. Must such a split exist?

**[Genus twenty](https://maraalexeev.github.io/monster-route-lean/genus-20.html).** The proposed vanishing argument reduces the comparison to a ten-branch condition and covering pencils. The K3 surface argument needs expert review.

**[Higher energy states](https://maraalexeev.github.io/monster-route-lean/primary-actions.html)** · **[A global bound on the cubic](https://maraalexeev.github.io/monster-route-lean/global-maximum.html)** · **[Twenty-four directions](https://maraalexeev.github.io/monster-route-lean/frames.html)**

[Optimal paths](https://maraalexeev.github.io/monster-route-lean/antipodal.html) · [Commuting operators](https://maraalexeev.github.io/monster-route-lean/commuting.html) · [Singular squares](https://maraalexeev.github.io/monster-route-lean/singular-squares.html) · [Commutator bound](https://maraalexeev.github.io/monster-route-lean/commutator-bound.html) · [Tricritical to Ising](https://maraalexeev.github.io/monster-route-lean/tricritical.html)

**Earlier results** · [120° rotation](https://maraalexeev.github.io/monster-route-lean/research.html#a-rotation-in-two-coordinates) · [Reconstruction](https://maraalexeev.github.io/monster-route-lean/one-direction.html) · [96,256 missing directions](https://maraalexeev.github.io/monster-route-lean/research.html#one-missing-direction) · [Carpi–Codogni](https://github.com/MaraAlexeev/monster-route-lean/blob/main/CarpiCodogni/README.md)

<details>
<summary>Contents</summary>

- [What is the Monster?](#what-is-the-monster)
- [Why the endpoint is forced](#abstract)
- [The two theorems](#statements)
- [The shortest path](#currents)
- [Cyclic orbifolds and uniqueness of the extension](#edges)
- [Subdivision into prime orders](#subdivision)
- [A Weyl reflection interchanging two extensions](#mirror)
- [The two prime cases](#exits)
- [Why the full group is the Monster](#group)
- [Other approaches and where they led](#alternatives)
- [Connections and Future Directions](#connections)
- [The formal proof and its scope](#sources)
- [Works cited](#works-cited)

</details>

<a name="what-is-the-monster"></a>

## What is the Monster?

Turn a circle about its center by the smallest angle you can imagine. It still fits exactly over its old outline. Every angle works.

Now put four identical dots a quarter of a turn apart on the rim. Try that small turn again. The circle fits, but the dots miss. Only four rotations match the whole drawing, counting the choice to leave it alone.

You can follow any of those four rotations by another. You can also undo each one. The rotations, together with the rule for combining them, form a **group**.

[Try a turn of 15 degrees](https://maraalexeev.github.io/monster-route-lean/#circle-turns) on both circles. It works only on the plain one. A turn of 90 degrees works on both.

Mathematicians have classified the basic building blocks of finite groups. Most belong to infinite families. There are also 26 exceptions, called the *sporadic groups*. The largest of these is the **Monster**. Here is the [number of its symmetries](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/).

**808,017,424,794,512,875,886,459,904,961,710,757,005,754,368,000,000,000**

Symmetries of what? One answer is a mathematical object called **Moonshine**. It has infinitely many levels and rules for combining things on those levels. Just as a rotation can move each dot while preserving the drawing, a symmetry of Moonshine can move individual elements while preserving the structure. All those symmetries together form the Monster.

<a name="one-apart"></a>

### Two numbers one apart

What could the Monster have to do with the shapes of repeating patterns in the plane?

There is an old formula, called *j*, that distinguishes the shapes of repeating grids of points in the plane. When you expand it in powers of a variable, one of the first numbers you see is **196,884**. John McKay noticed that this is one more than a number already familiar to people studying the Monster.

To describe a point in the plane you need two coordinates. A rotation gives a rule for changing those two numbers. You can represent the Monster’s symmetries by similar rules, but you need at least **196,883** coordinates to tell all the symmetries apart. Mathematicians call this a faithful linear representation. Even allowing complex numbers, you cannot use fewer.

In Moonshine you can see [why the difference is one](https://math.berkeley.edu/~reb/papers/whatismonster/whatismonster.pdf). One level has 196,884 independent directions. One direction plays the role of the number 1 in multiplication. Every symmetry must leave it alone. The remaining 196,883 dimensions give exactly that smallest representation.

The next number in the formula is 21,493,760. That is the size of the next level. Subtract the constant 744 from *j* and the numbers give the dimensions of [every level of Moonshine](https://math.berkeley.edu/~reb/papers/monster/monster.pdf), in order, forever.

<a name="why-this-question"></a>

### Could we have arrived at anything else?

Imagine trying to get rid of all continuous motion, as we did with the circle. We would be satisfied with **any finite number of symmetries**. Even an object whose only symmetry is to leave everything alone would do.

We start with copies of a particular eight-dimensional grid called $`E_8`$. From them we build an algebra with infinitely many symmetries. At each step we choose a symmetry of finite order, keep the part it fixes, and rebuild the rest by a [specified rule](#rule). We can choose a different symmetry each time.

How few copies do we need? At that minimum, how short can the route be? If we take a longer way around, can we succeed with a different answer?

With one or two copies, infinitely many symmetries always remain. With **three copies**, two steps suffice. The first gives the theory built from the 24-dimensional Leech lattice. The second gives Moonshine.

Here is the surprise. Starting from those three copies, **every allowed route that ends with finitely many symmetries leads to Moonshine**. We asked only for the number of symmetries to be finite. We get the entire Monster.

<a name="fig-route"></a>

![The current dimensions fall from 744 to 24 to zero, while weight two stays at 196,884.](figures/route.png)

<a name="abstract"></a>

## Why the endpoint is forced

Each algebra has a grading by weight. Its weight-one vectors are called *currents*. Three copies give central charge 24, which every step preserves. At this central charge, the presence of currents implies infinitely many symmetries. A successful path must therefore end without currents.

Along the two steps in the figure the dimension of this space falls from $`744`$ to $`24`$ to $`0`$. On a longer path it can rise as well as fall. So look for the **last** step at which the currents disappear.

Just before that step, the algebra must be the [Leech lattice theory](#order-bound). To see why, suppose it were anything else. Its currents would form a nonzero semisimple Lie algebra by the structure theorem at central charge 24. Every finite-order symmetry of such a Lie algebra fixes a nonzero vector. That vector would survive the step, a contradiction.

This already explains the number 30. On a successful two-step path, the first step must reach Leech. The starting Lie algebra has dimension $`744`$ and rank $`24`$, so a symmetry of order $`a`$ [fixes at least](#order-bound) $`(744-24)/a`$ currents. Leech has room for only $`24`$. Hence $`a\ge 30`$.

For a path of arbitrary length, [factor each step into steps of prime order](#subdivision). Locate the last loss of currents on this longer path. We know the algebra immediately before it is Leech. Two facts determine everything that follows.

* A [prime step from Leech](#negative) that removes all currents gives Moonshine.
* A [prime step between two algebras without currents](#torsion) gives isomorphic algebras.

Thus the step that removes the last currents gives Moonshine, and every subsequent step preserves its isomorphism class.

Apart from Leech inversion itself, both facts follow from the same [reflection argument](#mirror). The algebras to be compared contain a common subalgebra. Each is a sum of modules for that subalgebra. We add one lattice direction and construct a reflection that exchanges the two sets of modules. Uniqueness of multiplication then gives the isomorphism.

In the second case, the construction needs a vector of weight one when neither algebra has any. For a step of order $`p`$, the extra lattice direction supplies weight $`1/p`$. Where can we find the missing $`1-1/p`$? A [modular identity](#torsion) obtained by evaluating the Weierstrass function at points of order $`p`$ shows that the twisted module contains exactly one such state up to scale.

We can now identify the group from the multiplication in weight two. [Lean verifies](#verification) the minimum, the endpoint for every successful directed path from three copies, and the identification of its full group.

<a name="statements"></a>

## The two theorems

The connection with the Monster goes back to [Griess](https://doi.org/10.1007/BF01389186), who constructed the group using a commutative nonassociative algebra, and to [Conway](https://doi.org/10.1007/BF01388521), who used the geometry of the Leech lattice. In the Moonshine vertex operator algebra of [Frenkel, Lepowsky and Meurman](https://portal.research.lu.se/en/publications/vertex-operator-algebras-and-the-monster/), the Griess product occurs in weight two. Weight one vanishes.

Write

```math
E(r)=V_{E_8^{\oplus r}},\qquad L=V_\Lambda,\qquad M=V^\natural ,
```

where $`r`$ is a positive integer and $`\Lambda`$ is the Leech lattice. Roots have squared length two. Identify theories by isomorphisms preserving the vacuum, the conformal vector and every vertex product. A vertex is the class of a nonzero strongly rational holomorphic complex vertex operator algebra. An arrow of order $`n\gt 1`$ retains the full fixed algebra of a cyclic group and replaces the other eigenspaces by specified pieces of twisted modules. The [exact rule](#rule) follows below. Paths may be empty and may revisit vertices.

A path **succeeds** if the full conformal automorphism group of its endpoint is finite. We minimize first the number of starting copies, then the length of the path, then the two orders coordinate by coordinate. The order of a step is the exact order of the chosen symmetry.

**Theorem 1 (minimum).** Success from $`E(r)`$ requires $`r\ge3`$. From $`E(3)`$ it takes at least two arrows. For every successful path of length two

```math
E(3)\xrightarrow{a} X\xrightarrow{b} Y
```

one has $`X\simeq L`$, $`a\ge30`$ and $`b\ge2`$. The path

```math
E(3)\xrightarrow{30}L\xrightarrow{2}M
```

succeeds. Whenever $`b=2`$, the endpoint $`Y`$ is isomorphic to $`M`$ and its full group is the Monster.

**Theorem 2 (uniqueness for paths of arbitrary length).** On every successful path from $`E(3)`$ the last vertex with currents is $`L`$, and every subsequent vertex is $`M`$. More generally, in the classical graph just specified at central charge 24, any two vertices with $`V_1=0`$ in one connected component are isomorphic. Edges may be regarded as undirected in this last assertion.

Theorem 2 leaves open whether all such vertices lie in one component. It also allows different choices of symmetry to give the same vertices.

The minimum depends on where we start. Powers of $`E_8`$ give a uniform family containing the classical construction. If we allowed any rank-24 lattice theory at the start, we could simply invert Leech in one step. Even for the same starting family, minimizing the [product of orders](#product-cost) gives a different path. We also determine [which rooted Niemeier lattices attain the product bound](#niemeier).

**Relation to earlier work.** Once we identify our arrows and locate the last loss of currents, the directed endpoint conclusion follows from an assertion of [Möller and Rayhaun, Remark 5.18 and Example 8.17](https://arxiv.org/pdf/2410.18166#page=45). Their Lemma 8.15 and Proposition 8.16 also anticipate subdivision. We give that [short implication](#short-detours) and then a [direct proof](#subdivision). The distinction matters in a hypothetical component disjoint from Leech. Excluding a connection to Leech leaves open whether two theories without currents in that component could differ. The direct proof compares them with each other.

The direct argument uses [one module for the reflection](#mirror) and [separate equations at torsion points](#row), without assuming rational twining coefficients. Compare the reflection sketch of [Paquette, Persson and Volpato, §7](https://arxiv.org/pdf/1701.05169#page=14), [Carnahan’s Leech theorem](https://arxiv.org/abs/1707.02954) under its no-massless-states hypothesis, and the restrictions on traces of a hypothetical alternative due to [Carnahan, Komuro and Urano, Proposition 4.1 and Theorem 5.1](https://arxiv.org/pdf/1712.10160#page=6).

For the formal background see [the LeanVOA library paper](https://arxiv.org/abs/2611.06616) and [Guu on formalized Moonshine](https://arxiv.org/abs/2611.27001). Our [formal question](#verification) uses a concrete Moonshine construction and group model. It asks for the minima and quantifies over every allowed path, including paths of unbounded length.

<a name="modes"></a>

### Weights, products and currents

A vertex operator algebra (VOA) has a family of bilinear products, or modes,

```math
Y(u,z)v=\sum_{k\in\mathbb Z}(u_kv)z^{-k-1}.
```

The coefficients vanish for all sufficiently large $`k`$ at fixed inputs. The vacuum $`\mathbf1`$ has identity field. Creation says that $`Y(u,z)\mathbf1`$ has constant term $`u`$ and no negative powers. The conformal vector $`\omega`$ gives the Virasoro operators $`L_j=\omega_{j+1}`$, the central charge $`c`$ and grading by $`L_0`$. Our theories are of CFT type. The grades are finite-dimensional, nonnegative integral and $`V_0=\mathbb C\mathbf1`$. A state of weight $`d`$ acts by $`u_k`$ with degree shift $`d-1-k`$.

The Jacobi identity lets us reassociate products of fields after clearing powers and expanding in the appropriate order. We will use the commutator formula and skew symmetry

```math
[u_m,v_n]=\sum_{j\ge0}\binom mj(u_jv)_{m+n-j},  \qquad Y(u,z)v=e^{zL_{-1}}Y(v,-z)u .
```

On $`V_1`$, $`u_0v`$ gives a Lie bracket and $`u_1v=B(u,v)\mathbf1`$ a symmetric form. On $`V_2`$ when $`V_1=0`$, skew symmetry gives the commutative product $`u_1v`$ familiar from the Griess algebra.

Strong rationality here includes simplicity, self-contragredience (a nondegenerate invariant form), finite codimension of the span of the $`u_{-2}v`$, and complete reducibility of admissible modules. Such modules have a grading bounded below with the indicated mode shifts. Holomorphicity means the only simple ordinary module is the theory itself. On an ordinary module $`L_0`$ acts diagonally with finite weight spaces and lower truncation. In a *twisted module* the indices may be fractional. Our sign convention is easiest to see on a term $`z^{-x-1}`$. Counterclockwise continuation multiplies it by $`e(-x)`$, where $`e(t)=\exp(2\pi i t)`$. On an $`s^i`$ twist the input has $`s^i`$ eigenvalue $`e(x)`$, so this continuation acts on the input by $`s^{-i}`$.

<a name="currents"></a>

## The shortest path

For the lower bounds we need just one feature of an arrow. An orbifold of $`V`$ by $`s`$ contains the full fixed algebra. In particular its target $`Y`$ satisfies

```math
(V_1)^s\subseteq Y_1 .
```

New summands can contribute additional currents.

<a name="finite"></a>

### Finite automorphism groups and weight one

Both algebras share a conformal vector, so the central charge stays $`8r`$ along the entire path. By [Dong and Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005), at charges 8 and 16 the vertices are lattice theories. At 24, a vertex with currents is either $`L`$ or has a nonzero semisimple current Lie algebra.

Recall a few facts about the theory $`V_N`$ of a positive even lattice. Its states are oscillator monomials over charges $`\lambda\in N`$. The charge line has weight $`(\lambda,\lambda)/2`$ before adding oscillators, whose energies are positive integers. At weight one we therefore find the complexified lattice and one line per root. The character torus acts on the charges. The simple modules are labelled by dual cosets, with the same description using charges in the coset. Fusion adds cosets. In particular an even unimodular lattice gives a holomorphic theory. See [Dong, Li and Mason, Theorem 3.16](https://arxiv.org/pdf/q-alg/9508018#page=13) and [Abe, Buhl and Dong, Theorem 4.5](https://arxiv.org/pdf/math/0204021#page=9) for regularity and its relation to the finiteness conditions.

Every lattice theory here has positive rank, so its torus is infinite. This rules out one copy, two copies and a path ending at Leech. In the semisimple case some zero mode of a current acts nontrivially on currents by the adjoint action. Such zero modes are conformal derivations. Indeed the invariant form gives $`L_1V_1=0`$ by pairing with the vacuum, so currents are primary. The commutator formula gives the derivation law and commutation with the Virasoro action. Exponentiating on each finite grade gives infinitely many automorphisms. Thus success requires $`r\ge3`$, and at three copies the endpoint must have $`V_1=0`$.

<a name="order-bound"></a>

### Why Leech is necessary and where 30 comes from

How many currents must survive? Let $`\mathfrak g=V_1`$ be semisimple, of dimension $`D`$ and rank $`\ell`$. If $`s`$ has order $`a`$, then

```math
a\dim \mathfrak g^{s}\ \ge\ D-\ell .
```

This is [Reeder's Theorem 1](https://arxiv.org/pdf/2108.00235#page=4) for a simple ideal, including outer actions. For a cycle of $`k`$ isomorphic ideals, a fixed tuple is determined by a fixed vector of the induced automorphism on one ideal, whose order divides $`a/k`$. Applying the simple bound to this automorphism counts the contribution of all $`k`$ ideals. Sum over cycles. This argument works if the order on currents merely divides $`a`$.

**Where the currents disappear.** For a nonzero semisimple Lie algebra $`D\gt \ell`$. Some current therefore survives every step out of such a vertex. On a successful path from $`E(3)`$ the last vertex with currents must be $`L`$, the only remaining possibility. Since $`E(3)`$ itself has semisimple currents, the path takes at least two steps.

**Why 30 is the lower bound.** On a successful two-step path the first arrow must already reach $`L`$. Since the Leech lattice has no roots, its theory has exactly 24 currents. Each copy of $`E_8`$ contributes dimension 248 and rank eight. Hence

```math
24a\ \ge\ a\dim (E(3)_1)^s\ \ge\ 3(248-8)=720,  \qquad a\ge30 .
```

The affine $`E_8`$ diagram explains how to attain equality. On one simple ideal in a cycle of length $`k`$, the $`k`$th power of the automorphism is inner since $`E_8`$ has no diagram symmetry. It is conjugate into a torus. No opposite pair of root spaces can be fixed, as the resulting fixed algebra would fail to be abelian. Represent the torus element by a point $`x`$ in the closed fundamental affine alcove. Its simple root values and the affine wall value $`1-\theta(x)`$ for the highest root $`\theta`$ are strictly positive, and are multiples of $`k/a`$. Their weighted sum with affine marks is one. Thus $`a/k`$ is a sum of the marks with positive integer coefficients. Equality at the minimum puts each simple value at $`1/30`$.

<a name="fig-alcove"></a>

![The nine affine E8 marks are 1, 2, 3, 4, 5, 6, 4, 2, 3. Their sum is 30.](figures/alcove.png)

<a name="construction"></a>

### Attaining the bound

Equality leaves room for the Cartan subalgebra alone. This suggests choosing a torus element that fixes the Cartan and acts nontrivially on every root line. Let $`\rho`$ be the $`E_8`$ Weyl vector, which pairs to one with each simple root. Use the shift

```math
\exp(2\pi i u_0),\qquad u=(\rho,\rho,\rho)/30 .
```

On a root line it acts by $`e^{2\pi i h/30}`$, where $`h`$ is the height of the root. The positive roots have heights from 1 through 29. No root line survives, and a simple root line already sees the full order 30. Unimodularity gives the identity on the entire theory at the thirtieth power.

Could the twisted summands introduce new currents? To exclude this, use the Weyl-vector construction of [Chigira, Lam and Miyamoto, Theorem 1.1](https://arxiv.org/pdf/2104.03098#page=2). Here is the argument as sketched in [Möller and Scheithauer, proof of Theorem 6.6](https://arxiv.org/pdf/1910.04947#page=34). The hypotheses here are holomorphicity at charge 24 and nonzero semisimple currents. Our three summands have level one, lacing one and dual Coxeter number thirty, so their prescribed inner symmetry is exactly this one, up to inversion of the generator. The construction supplies positivity and type zero and bounds the orbifold by 24 currents. The Cartan of dimension 24 survives. Hence the currents are abelian and the orbifold is $`L`$ by Dong and Mason. Changing the generator to its inverse leaves the orbifold unchanged. We prove this [below](#one-sector), where we also check that the choices in our arrow rule give exactly the usual cyclic orbifold.

<a name="inversion"></a>

### Inversion and the group

We have reduced the dimension of weight one from $`744`$ to $`24`$. In $`L`$ these are all Heisenberg currents. Their simultaneous highest lines are the charge lines, so any automorphism permutes them by a lattice isometry. Conversely lattice isometries lift. For instance, a change of the usual charge cocycle preserving its commutator $`(-1)^{(\lambda,\mu)}`$ gives a symmetric cocycle ratio, which splits by lifting a free lattice basis. This rescales charge lines to give a lift. An automorphism fixing the currents pointwise acts on the lines by scalars which multiply under charge addition, hence by a lattice character.

If the target has no currents, the projected isometry $`\sigma`$ is fixed-point-free. All lifts are then conjugate by the character torus since $`1-\sigma`$ is surjective on this torus. See [Möller and Scheithauer, Proposition 3.2](https://arxiv.org/pdf/1910.04947#page=8). Moreover every lift has the lattice order $`n`$. Multiply charge lifts around $`\lambda,\sigma\lambda,\ldots,\sigma^{n-1}\lambda`$ in the twisted group algebra, taking successive factors by applying the VOA lift. Their product is scalar, since the orbit sum is zero. Cycling the first factor past the rest introduces the sign $`(-1)^{(\lambda,-\lambda)}=1`$. Applying the lift to the scalar product therefore shows that the $`n`$th power fixes each charge vector. It fixes the oscillators too.

For an involution, every eigenvalue is $`1`$ or $`-1`$. To remove all currents the lattice isometry must therefore be inversion. Its twisted bottom has weight $`24/16=3/2`$ from the half-integer oscillators. Positivity and type zero hold. Thus no current survives in the fixed algebra, and the twist starts too high to supply a new one. Frenkel, Lepowsky and Meurman construct $`M`$ as a simple conformal extension of $`L^+`$ by the integral twisted half. Lemma 3 identifies their extension over $`L^+`$ with the cyclic orbifold. In particular it inherits strong rationality and holomorphicity. [Höhn and Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25) identify the full complex group with the Monster. Their Theorem 2.16 concerns restriction to weight two and will be used [below](#group). This attains both lower bounds and proves Theorem 1 once we compare conventions.

For the dimensions in [Figure 1](#fig-route), modular invariance gives the character of a holomorphic charge-24 theory as $`J+\dim V_1`$, where $`J=j-744`$. Subtract $`J`$ to cancel the sole pole, the vacuum term $`q^{-1}`$, leaving a constant modular function. Thus weight two always has dimension 196,884. This common dimension leaves the multiplication undetermined.

<a name="edges"></a>

## Cyclic orbifolds and uniqueness of the extension

The lower bound used the part of the source that survives a step. To compare longer paths we need to know exactly what can replace the rest. There are two questions. Which modules occur? Once we know the modules, how much freedom is there in their multiplication?

<a name="rule"></a>

### Definition of an arrow

Put $`e(x)=\exp(2\pi i x)`$. Fix a symmetry $`s`$ of order $`n`$ on $`V`$. In our convention a field of $`s^i`$-eigenvalue $`e(x)`$ has indices in $`x+\mathbb Z`$ on an $`s^i`$ twist. In the convention of [van Ekeren, Möller and Scheithauer](https://arxiv.org/pdf/1507.08142#page=16), abbreviated EMS, the generator is therefore $`g=s^{-1}`$. The fixed algebra is $`U=V^s`$. For $`1\le i\lt n`$ require the irreducible ordinary twist to have positive lowest weight and all weights in $`\frac1n\mathbb Z`$. For the generator this condition on the weights is called *type zero*.

The target $`Y`$ must contain $`U`$ conformally, with the same conformal vector. Require $`U`$ to be the full fixed algebra of an order-$`n`$ symmetry of $`Y`$. Number its eigenspaces $`Y^{[i]}`$ by powers of one chosen primitive root of unity. Require each $`Y^{[i]}`$ for $`i\ne0`$ to be identified, as a nonzero module for every mode of $`U`$, as follows.

* If $`i`$ is prime to $`n`$, take the whole integral-weight part of the twist.
* Otherwise take exactly the fixed space of a lift $`R`$ of $`s`$ to that twist, meaning it implements the action on fields, with $`R^n=1`$ and $`R^i=e(-L_0)`$. This fixed space is integral.

Why does the [formal arrow](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/Orbifolds.lean#L20-L56) use a map $`p`$ from the **whole** target to the twist? Write $`z`$ for the target symmetry and $`\zeta`$ for the chosen root. Even in infinite dimension, $`z^n=1`$ gives the finite Fourier projections

```math
P_i=\frac1n\sum_{b=0}^{n-1}\zeta^{-ib}z^b.
```

The condition $`pz=\zeta^i p`$ implies $`p=pP_i`$. The nonzero eigenspace, injectivity there and the prescribed range give exactly the required module isomorphism. Conversely, compose that isomorphism with $`P_i`$, which commutes with all fixed modes. An arrow means such data exist.

<a name="grid"></a>

### Simple modules of the fixed algebra

We use [EMS, §§4–5](https://arxiv.org/pdf/1507.08142#page=11), especially Theorems 4.2, 5.1, 5.2, 5.13, 5.16 and the paragraph following 5.16. Here and throughout, theorem numbers refer to the linked versions. An optional [derivation of the table](#recover-table) below explains the roles of regularity and positivity. The twist for each power is unique up to isomorphism. In type zero the fixed algebra $`U`$ is strongly rational with precisely $`n^2`$ distinct simple modules

```math
W_{ij},\qquad (i,j)\in D=(\mathbb Z/n)^2,\qquad  Q(i,j)=ij/n\bmod1 .
```

Think of the first coordinate as specifying the twist and the second as specifying an eigenspace within it. Row $`i`$ is the $`g^i`$ twist in EMS convention. The normalized lift of $`g`$ has eigenvalue $`e(j/n)`$ in column $`j`$. Weights have residue $`Q`$. The zero cell is $`U`$. All other simples are positive by the twist hypothesis and uniqueness of the vacuum in the untwisted row.

Fusion describes possible products intertwining the action of $`U`$. For two simple inputs this product space is one-dimensional when the output label is the sum of the input labels and zero for all other simple outputs. The term *simple current* refers to an invertible module of this kind. A *current* is a state of weight one.

For a subgroup $`H`$ on which $`Q`$ vanishes (an *isotropic* subgroup), let $`E(H)`$ be the sum of its modules. EMS supplies a simple strongly rational conformal extension on this space. Orthogonality refers to

```math
B_Q(x,y)=Q(x+y)-Q(x)-Q(y).
```

By the coset description at the end of the proof of Theorem 4.2 the simple $`E(H)`$-modules restrict to sums over the cosets in $`H^\perp/H`$. In particular all except the vacuum module have positive weights. If $`H=H^\perp`$, the extension is holomorphic. We also use this extension and coset theorem for another strongly rational base with group-like fusion and positive nonvacuum simples.

Two subgroups are especially important. The row $`i=0`$ recovers the source. The column $`j=0`$ gives the usual orbifold $`O`$. Explicitly,

```math
V=\bigoplus_j W_{0j},\qquad O=\bigoplus_i W_{i0}.
```

The grading character of $`O`$ has exact order $`n`$. Inverting the normalized lift gives the requested $`R`$, acting by $`e(-j/n)`$ on $`W_{ij}`$. Its $`i`$th power acts by $`e(-ij/n)`$. For a unit $`i`$ the integral part is precisely $`W_{i0}`$.

**Why the lift matters at composite order.** Take $`n=6`$ and $`i=2`$. Both $`W_{20}`$ and $`W_{23}`$ have integral weights. On this row both $`R`$ and $`-R`$ satisfy the two power identities in the arrow rule. The first selects $`W_{20}`$ and the second selects $`W_{23}`$. Thus integrality alone does not identify the target summand, and the power identities alone do not fix a choice across rows.

In general put $`d=\gcd(i,n)`$. Two lifts on one irreducible twist differ by a scalar. Their ratio commutes with the fields and has an eigenvector on a nonzero finite weight space. This vector generates the twist. The scalar has both $`n`$th and $`i`$th powers one, so it is $`e(k/d)`$ for some $`k`$. Multiplying the normalized inverse lift by this scalar selects precisely column $`kn/d\bmod n`$. These are also exactly the $`d`$ integral columns. Multiplication in the target resolves the ambiguity.

<a name="one-sector"></a>

### Uniqueness of multiplication over the fixed algebra

Labels add under fusion. To infer a label from a product, we also need to know the product is nonzero. This is where simplicity enters.

A simple VOA has no zero divisors in the following sense. For $`b\ne0`$ the states $`a`$ satisfying $`Y(a,z)b=0`$ form a subspace stable under every mode. Indeed weak associativity gives zero for the field of the iterate $`Y(v,x)a`$ acting on $`b`$, after cancelling the clearing power of $`x+z`$ in iterated Laurent series. Take all coefficients in $`x`$. The subspace misses the vacuum and hence is zero.

For any allowed $`Y`$ the first eigenspace is $`W_{10}`$ as a $`U`$-module. Suppose the $`i`$th has label $`(i,0)`$. Products with the first lie in the $`(i+1)`$st eigenspace. At least one coefficient is nonzero, and each eigenspace is simple by the row description. Fusion therefore forces the next label to be $`(i+1,0)`$. In the order-six example a nonzero product of two states in the first eigenspace rules out column three. This argument fixes every label without assuming compatible lifts in advance. It remains to check multiplication.

**Lemma 3 (uniqueness over the base).** Two such extensions with the same support subgroup and one copy per label are isomorphic over the base. This holds also for subgroups inside them, and after transport by a conformal automorphism of the base.

**Proof.** Match the summands linearly over the base, fixing it. On each ordered pair the two products differ by a scalar $`c_{xy}\ne0`$ by the fusion rule. The scalars are one when either label is zero. Skew symmetry gives $`c_{xy}=c_{yx}`$. Comparing associativity on a triple gives

```math
c_{xy}c_{x+y,z}=c_{yz}c_{x,y+z}.
```

We can compare scalars because the iterate is nonzero by two applications of nonvanishing. We cancel the common power used to clear the two expansions.

For a cyclic support group, choose the scale on a generator. Multiplication then determines the scale on each successive summand. The only possible discrepancy comes on returning to the identity. Taking a root in $`\mathbb C^\times`$ corrects the initial choice. In general the displayed cocycle identity and symmetry define an abelian extension of the support group by $`\mathbb C^\times`$. Lift generators of its cyclic direct factors and rescale each lift to have the prescribed order. This splits the extension, giving the required rescaling of summands. $`\square`$

In particular $`Y\simeq O`$. Conversely $`O`$ satisfies the arrow rule by the two-axis description. Replacing the generator by its inverse replaces the generating integral label by its negative, so the same column and the same extension result. The isomorphism transports any subsequent step. This justifies the use of the usual orbifold construction in the proof of Theorem 1.

<a name="short-detours"></a>

### A short proof for directed paths

The part of Theorem 2 concerning successful paths already follows from the cyclic assertion of [Möller and Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166#page=45), also stated in [Example 8.17](https://arxiv.org/pdf/2410.18166#page=70). Indeed, the last vertex with currents is Leech. Every later vertex has no currents and is joined to Leech by ordinary cyclic orbifolds, by the comparison above. Cyclic duality reverses those moves. The cited assertion excludes such a connection for any theory at central charge 24 with vanishing weight one except Moonshine. This identifies every vertex after Leech.

To prove the component statement even when the component contains none of the known theories, we first factor a cyclic orbifold into prime-order orbifolds. We then use a vector of prescribed weight to construct an isomorphism between two extensions.

<a name="subdivision"></a>

## Subdivision into prime orders

Why should it suffice to consider primes? In the grid of labels, the source occupies a row and the target a column. We can replace the row by the column in stages. At each stage we keep a subgroup of index $`p`$ in both the old and the new set of labels. The point to prove is that this change of labels really is an orbifold of order $`p`$.

For $`d\mid n`$ form the subgroup

```math
H_d=\langle(d,0),(0,n/d)\rangle  \ \subset\ (\mathbb Z/n)^2.
```

Its two generators make the product of the coordinates divisible by $`n`$, so it is isotropic. It has size $`n`$ and is its own perpendicular. Thus $`E(H_d)`$ is holomorphic. At $`d=n`$ it is the source, at $`d=1`$ the destination. Suppose $`d=pe`$ with $`p`$ prime. Their common labels

```math
K=H_d\cap H_e=\langle(d,0),(0,n/e)\rangle
```

have index $`p`$ in each group. This works even when $`p^2`$ divides $`n`$. Compare [Möller and Rayhaun, Lemma 8.15](https://arxiv.org/pdf/2410.18166#page=69) for the subgroup construction in greater generality.

For example, one factorization of an order-six step uses $`d=6,3,1`$. Starting with six labels in one row, we pass through the six labels with $`i`$ a multiple of three and $`j`$ a multiple of two, then end with six labels in one column. The first two sets share three labels and the last two share two. The successive indices are $`2`$ and $`3`$.

<a name="fig-boxes"></a>

![The divisor subgroups of the order-six grid share a subgroup of prime index at each adjacent step.](figures/boxes.png)

**Lemma 4 (prime neighbors).** There is an arrow of order $`p`$ between $`E(H_d)`$ and $`E(H_e)`$ in either direction.

**Proof.** The two copies of the common extension $`F=E(K)`$ are identified over $`U`$ by Lemma 3. On each side take a character of the quotient with kernel exactly $`K`$ on the full group. Its order is $`p`$ and it fixes precisely $`F`$. Each coset sum is simple over $`F`$. Indeed any nonzero submodule contains a simple $`U`$ constituent, since restriction is multiplicity free, and nonzero products with the $`K`$ summands reach the rest of that coset. The two lists of $`p`$ simple modules share only $`F`$, as can be seen on restriction to $`U`$.

Apply cyclic theory again, now to the prime action on the first extension. Every nonvacuum simple over $`F`$ is positive by the coset description over $`U`$. This includes all constituents of nonidentity twists, by distinctness of the modules in the cyclic theorem. We still have to check type. Before type zero is known, [EMS, Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18) gives weight residue

```math
ij/p+i^2t/p^2\bmod1
```

for a module of twist index $`i`$, where $`t`$ is the type modulo $`p`$. The first list is the untwisted row. Take **one** integral simple outside it from the second list. Thus $`p\nmid i`$. Multiplying by $`p^2`$ and reducing modulo $`p`$ forces $`t=0`$, even for $`p=2`$.

In the resulting split grid the only integral labels lie on the two axes. Consequently the second list must be precisely the orbifold axis. Lemma 3 identifies the multiplication. The two extensions therefore satisfy the arrow rule. The same proof works backwards. $`\square`$

At the first step, $`d=n`$, the common labels are $`(0,j)`$ with $`p`$ dividing $`j`$. Thus we are taking the orbifold for the actual order-$`p`$ subgroup of the initial cyclic group. Any generator of that subgroup gives the same destination since over its fixed algebra there is just one other integral axis.

Factor $`n`$ in any order and repeat. This gives reversible prime steps with product $`n`$. Some intermediate vertices may have currents even when both endpoints have none. We therefore apply the argument identifying the last vertex with currents **after subdivision**. It remains to classify prime steps from Leech to a theory with vanishing weight one and to compare endpoints when weight one vanishes on both sides.

<a name="mirror"></a>

## A Weyl reflection interchanging two extensions

The grid has an evident symmetry,

```math
(i,j)\longmapsto(j,i).
```

It preserves addition and the weight residue $`ij/n`$. If an automorphism of the fixed algebra $`U`$ realizes this symmetry on its modules, Lemma 3 identifies the two extensions. We must therefore realize the transposition of two labels, $`(1,0)`$ and $`(0,1)`$, by a symmetry of $`U`$.

A root would give us a reflection, but the fixed algebra has no currents. We will construct a root in a larger algebra and restrict its reflection to $`U`$.

**Lemma 5 (reflection).** In the positive type-zero grid of order $`n`$, suppose $`U_1=0`$ and the generator twist has lowest weight $`1-1/n`$. Then one conformal automorphism of $`U`$ transports every $`W_{ab}`$ to $`W_{ba}`$. In particular $`E(H_d)\simeq E(H_{n/d})`$. The extensions may have nonzero weight one.

**Proof.** We follow the reflection of [Paquette, Persson and Volpato, §7](https://arxiv.org/pdf/1701.05169#page=15). The choice of lattice is dictated by the missing weight $`1/n`$. We want the new root to have charge two, so its reflection will exchange charges $`1`$ and $`-1`$.

**Adding the missing weight.** Tensor $`U`$ with the lattice theory generated by a vector $`H`$ of squared length $`2n`$. Use $`H`$ also for the corresponding current. A momentum $`kH/(2n)`$ has **exact integer charge** $`k`$ measured by $`H_0`$. Its lattice module depends only on $`k\bmod 2n`$. Each exact charge contributes one highest line, killed by all positive $`H`$ modes. Its weight is $`k^2/(4n)`$.

Simple tensor modules thus have labels $`(i,j,k)`$ and residue

```math
Q(i,j,k)=ij/n+k^2/(4n)\pmod1 .
```

Here the tensor product meets the extension theorem's hypotheses. Regularity lets us decompose weak modules first over one factor and then over the other, which acts on multiplicity spaces by commutation. For truncation there, evaluate on a cyclic vector of the simple first factor. This gives regularity and the list of simples. Forms tensor and the $`C_2`$ quotient is a quotient of the tensor of the finite quotients. Nonvacuum simples are positive. Fusion adds labels by the lattice and cyclic rules and [Abe, Dong and Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7), since the factor fusion spaces have finite dimension.

The ground state of the generator twist has weight $`1-1/n`$. Its residue puts it in $`W_{1,-1}`$. Pair it with charge two. Its new weight is

```math
\left(1-\frac1n\right)+\frac{2^2}{4n}=1 .
```

This explains the first of the following labels. The second places $`W_{10}`$ at charge one.

```math
A=(1,-1,2),\qquad B=(1,0,1).
```

Then $`Q(A)=0`$ and $`B_Q(A,B)=-1/n+1/n=0`$. The subgroup generated by $`A`$ has order $`n`$. Use EMS 4.2 to form its simple self-contragredient extension $`T`$. The orthogonal coset $`B+\langle A\rangle`$ gives one ordinary $`T`$-module $`P`$. The latter need not have integral weights.

<a name="fig-mirror"></a>

![Reflection exchanges the two labels and the corresponding charges, interchanging the two extensions.](figures/mirror.png)

**Constructing the reflection.** The neutral highest space of $`T`$ is exactly $`U`$, since $`2j=0\bmod 2n`$ forces $`j=0\bmod n`$. Its neutral currents are therefore precisely $`\mathbb C H`$, including the oscillator. Call the new current of charge two $`e`$.

The invariant form pairs equal weights and opposite charges, since $`H_0`$ is skew. Choose a current $`f`$ of charge $`-2`$ pairing nontrivially with $`e`$. The bracket is neutral. Invariance gives

```math
([e,f],H)=2(e,f)\ne0.
```

Rescale $`f`$ to obtain $`[e,f]=H`$. Together with $`[H,e]=2e`$ and $`[H,f]=-2f`$ this gives the usual Weyl operator

```math
w=\exp(e_0)\exp(-f_0)\exp(e_0),\qquad wH=-H.
```

On the extension this is a conformal automorphism. On the module the same exponentials implement it by the zero-mode commutator formula on finite weight spaces. Hence $`w`$ reverses charge and preserves the highest-space condition. On the neutral highest algebra it defines a conformal automorphism $`\alpha`$ of $`U`$. Subtract the invariant quadratic lattice conformal vector from the total one to see conformality.

**Reading off the two generators.** We chose the module $`P`$ to contain representatives of both generators. Their labels are

```math
B=(1,0,1),\qquad B-A=(0,1,-1).
```

In $`P`$, the label $`B+jA`$ has charges $`1+2j\bmod 2n`$. At **exact** charge one this forces $`j=0\bmod n`$. At minus one it forces $`j=-1\bmod n`$, including for even $`n`$. Their highest spaces are therefore $`W_{10}`$ and $`W_{01}`$. The same $`w`$ takes each onto the other and intertwines the $`U`$ action through $`\alpha`$. Transport preserves fusion by relabelling the base action in the intertwiner identity. Swapping the two generators therefore swaps the coordinates everywhere. In particular $`\alpha`$ acts nontrivially on $`U`$, since the two modules are inequivalent. The induced permutation of labels is an involution. The implementing operator itself can square to a central sign. Lemma 3 identifies the extensions on corresponding subgroups. $`\square`$

<a name="exits"></a>

## The two prime cases

The reflection reduces the rest of the proof to finding the required weight. On leaving Leech we can calculate it from the lattice. Once the currents have vanished, we will have to recover it from modularity alone.

<a name="negative"></a>

### Prime orbifolds of the Leech lattice theory

An involution that removes all currents gives Moonshine. Suppose instead that a symmetry of odd prime order $`p`$ removes them. We want to compare its orbifold with the inversion orbifold. Put both in a single grid of order $`2p`$. The reflection exchanges the divisors $`2`$ and $`p`$, so it will compare exactly these two algebras.

The lattice projection $`\sigma`$ of the generator is fixed-point-free of order $`p`$. Lift the **negative** isometry $`-\sigma`$ to $`t`$. The eigenvalues of the lattice isometry are all the primitive $`2p`$th roots with common multiplicity $`c=24/(p-1)`$, by rationality of the lattice matrix. Thus every nonidentity power acts without fixed vectors. By the [lift argument](#inversion), $`t`$ has order $`2p`$, its $`p`$th power lifts inversion, and $`t^{p+1}`$ is conjugate to our original symmetry.

The fixed algebra for $`t`$ has no currents. To apply Lemma 5 we compute the lowest weight of the twist. For a fixed-point-free lattice symmetry the lowest weight is the oscillator contribution, with no fixed-space momentum term. Each eigenangle $`x\in[0,1)`$ contributes $`x(1-x)/4`$. Equivalently a formal cycle of length $`d`$ contributes $`(d-1/d)/24`$ by summing over the $`d`$th roots. See [Möller and Scheithauer, §3.1](https://arxiv.org/pdf/1910.04947#page=9). This gives positivity for all nonidentity powers. The characteristic polynomial here is

```math
\Phi_{2p}(X)^c=  \left(\frac{(X^{2p}-1)(X-1)}  {(X^p-1)(X^2-1)}\right)^c .
```

With $`f(d)=d-1/d`$ the generator bottom is

```math
h_t=\frac c{24}\big(f(2p)-f(p)-f(2)\big)=1-\frac1{2p}.
```

This proves type zero and verifies the weight hypothesis of Lemma 5. In the order-$`2p`$ table, the first prime neighbor $`E(H_2)`$ is the orbifold by the order-$`p`$ subgroup, hence the original target. The other possible first neighbor $`E(H_p)`$ is the inversion orbifold $`M`$. Reflection identifies them. At $`p=3`$ these are exactly the two intermediate subgroups in [Figure 3](#fig-boxes).

<a name="torsion"></a>

### When neither endpoint has currents

Consider a step of prime order $`p`$ between two theories of central charge 24 with vanishing weight one. We will show that **each nontrivial twist has a one-dimensional lowest space of weight $`1-1/p`$**. Lemma 5 will then identify the two theories.

Here is why a modular calculation can detect a single state. In a character at central charge 24 a state of weight $`h`$ contributes $`q^{h-1}`$. Thus the state we seek contributes $`q^{-1/p}`$. We want to count this term and rule out all more negative powers. The endpoints give us information about a different coefficient, the constant term. We will convert one question into the other by multiplying the characters by functions whose positive powers of $`q`$ we know.

**Where the poles can occur.** Put $`q=e(\tau)`$, $`\zeta=e(1/p)`$ and define

```math
C_{aj}(\tau)=\operatorname{tr}_{W_{aj}}q^{L_0-1},  \qquad T_{ab}=\sum_j\zeta^{bj} C_{aj}.
```

Every $`C_{aj}`$ has zero constant term. Indeed weight one requires $`aj=0\bmod p`$. Since $`p`$ is prime, one coordinate vanishes. The two axes are the two endpoints, and both have vanishing weight one. For $`a\ne0`$ let $`m(a,k)`$ count states of weight $`1-k/p`$ in the whole row, $`1\le k\lt p`$. Positivity excludes all other poles. The cell of such a pole must have $`j=-k/a`$ in the field modulo $`p`$.

**Choosing the multiplier.** The Fourier sum defining $`T_{ab}`$ turns the modular action into a permutation. The character law in EMS 5.13 gives

```math
\begin{aligned}  T_{ab}(-1/\tau)  &=p^{-1}\sum_{j,h,\ell}\zeta^{j(b-h)-a\ell} C_{h\ell}(\tau)  =T_{b,-a}(\tau),\\  T_{ab}(\tau+1)&=T_{a,b+a}(\tau).  \end{aligned}
```

In the second line the central charge contributes $`e(-1)=1`$. Applying inversion twice gives $`T_{-a,-b}=T_{ab}`$ without assuming rationality of the coefficients.

These are exactly the permutations of the points $`(a\tau+b)/p`$ of order $`p`$ on an elliptic curve, with $`(0,0)`$ omitted. We want a multiplier of weight two, because a modular form of weight two that is holomorphic in the upper half-plane has zero constant term even if it has a pole at the cusp. The Weierstrass function $`\wp`$ has the right weight and has no pole at any of these points.

Multiplication by any unit $`r\bmod p`$ commutes with both permutations. Varying $`r`$ lets us put any chosen row in the first position. Some equations coincide. In particular $`r`$ and $`-r`$ give the same equation because the Weierstrass function is even.

Define

```math
\begin{aligned}  P(z,\tau)&=\frac{\wp(z;\mathbb Z+\mathbb Z\tau)}{(2\pi i)^2},\\  D_r(\tau)&=\sum_{(a,b)\ne(0,0)}  T_{ab}(\tau)\,P\left(\frac{r(a\tau+b)}p,\tau\right).  \end{aligned}
```

Under inversion, multiplying the new period lattice by $`\tau`$ restores the old one and sends the point to labels $`(b,-a)`$. Homogeneity supplies a factor $`\tau^2`$. Translation sends the labels to $`(a,b+a)`$. Since unit scaling commutes with both, $`D_r`$ has weight two for the full modular group. It is holomorphic in the upper half-plane, where the traces are holomorphic and no nonzero torsion section meets a lattice pole. Compare the weight-two pairing of [Möller and Scheithauer, Proposition 5.1](https://arxiv.org/pdf/1910.04947).

**Why the constant term vanishes.** Take a holomorphic primitive of $`D_r\,d\tau`$ on the simply connected upper half-plane. Under a modular substitution this primitive changes by an additive constant, giving a homomorphism to $`(\mathbb C,+)`$. The generators $`S,ST`$ have finite order, so that homomorphism is zero. In particular the integral over a horizontal period vanishes. Translation invariance leaves integral Fourier exponents. Integrating the convergent expansion high in the half-plane picks out exactly the constant coefficient.

<a name="row"></a>

### The constant term and the lowest weights

The vacuum contributes a known negative term to the constant coefficient of $`D_r`$. Every other contribution will be a nonnegative integer. After division by $`2p`$, the vacuum contributes exactly $`-1`$. This leaves very little freedom.

For $`x=e(z)`$, the [Weierstrass expansion](https://dlmf.nist.gov/23.8#E1) in our periods is

```math
P=\frac1{12}+\frac{x}{(1-x)^2}    +\sum_{h,d\ge1}d\,q^{hd}(x^d+x^{-d}-2).
```

One can derive it by grouping the absolutely summable differences in the defining lattice series along horizontal lines. Keep each subtraction paired with its summand. The zero line gives $`\pi^2\csc^2(\pi z)-\pi^2/3`$ before division by $`(2\pi i)^2`$. Pair the lines at heights $`\pm h`$ in lattice coordinates and expand the geometric derivatives. This includes the subtractions $`-2`$.

**The vacuum row.** When $`a=0`$, put $`x=\zeta^{rb}`$. We need only the coefficient of $`q`$ in $`P`$. The only pole in the trace is the vacuum $`q^{-1}`$ with coefficient one. Since the trace constant is zero, the whole horizontal contribution is

```math
\sum_{b\ne0}(\zeta^{rb}+\zeta^{-rb}-2)=-2p .
```

**The twisted rows.** For $`a\ne0`$ take $`u_a`$ to be the representative of $`ra`$ between 1 and $`p-1`$. Periodicity in the elliptic variable lets us take $`x=q^{u_a/p}\zeta^{rb}`$. Now $`|q|\lt |x|\lt 1`$. Among the positive powers, a trace pole can meet only terms of degree below one. These lie in two series.

```math
\sum_{d>0} d\,x^d,\qquad  \sum_{d>0} d\,(q/x)^d .
```

After summing over the labels, the two series contribute equally. Simultaneously negate $`(a,b)`$, leaving the trace unchanged and interchanging the two series since $`u_{-a}=p-u_a`$. At $`p=2`$ the two contributions coincide and both must be counted. In the first series set $`k=d u_a\lt p`$. The trace label is $`j=-k/a=-dr\bmod p`$. Thus the two phases cancel **for each $`b`$**, giving a factor $`p`$ after summation.

Thus a term of multiplicity $`m(a,d u_a)`$ contributes $`2p\,d\,m(a,d u_a)`$ after we combine the two sums. Cancelling the factor $`2p`$ against the vacuum contribution gives, for every unit $`r`$,

```math
\boxed{\displaystyle  \sum_{a\ne0}\ \sum_{\substack{d\ge1\\ d u_a<p}}  d\,m(a,d u_a)=1 .}
```

**How to isolate a row.** Take $`p=5`$ and $`r=1`$ in the figure. The first row alone contributes

```math
m(1,1)+2m(1,2)+3m(1,3)+4m(1,4).
```

A single state in any of the last three positions would already contribute at least two. Since all contributions are nonnegative and the total is one, those positions must be empty. Now change $`r`$ to $`2`$. The same argument applies to row $`3`$, since $`2\cdot3\equiv1\bmod5`$.

<a name="fig-torsion"></a>

![For p = 5 and r = 1 the first row has coefficients 1, 2, 3, 4. Its last three multiplicities must vanish.](figures/torsion.png)

In general, fix any row $`a\ne0`$ and take $`r=a^{-1}`$. Then $`u_a=1`$. The nonnegative integral terms of this row alone give

```math
\sum_{k=1}^{p-1} k\,m(a,k)\le1 .
```

It follows that $`m(a,k)=0`$ for $`k\gt 1`$ in every row. In the boxed equation only $`d=u_a=1`$ can contribute. This selects precisely the row $`a=r^{-1}`$. Consequently $`m(a,1)=1`$ for each nonzero row. The choices of opposite rows are consistent since setting $`b=0`$ in $`T_{-a,-b}=T_{ab}`$ gives $`m(-a,k)=m(a,k)`$. We need no linear independence among the equations.

**What averaging loses.** Sum over $`r`$. For each $`a,k`$ every divisor $`d`$ of $`k`$ contributes once, when $`u_a=k/d`$. Thus

```math
\sum_{a\ne0}\sum_{k=1}^{p-1}\sigma_1(k)m(a,k)=p-1,  \qquad \sigma_1(k)=\sum_{d\mid k}d.
```

At $`p=7`$ try two entries $`m(1,2)=m(-1,2)=1`$ and zeros elsewhere. They pass this test since $`2(1+2)=6`$. Yet for $`r=1`$ the first row alone contributes two to a sum that must equal one. This numerical example shows exactly why we keep the separate equations.

We have obtained exactly the state needed for reflection. In the generator twist it lies in $`W_{1,-1}`$ and spans the lowest space. Charge two supplies the missing $`1/p`$. Since the fixed algebra has no currents, [Lemma 5](#mirror) applies. The resulting reflection exchanges the two axes, so the endpoints are isomorphic.

<a name="conclusion"></a>

### Proof of Theorem 2

Start with a successful path from $`E(3)`$ and subdivide every arrow into prime steps. Locate the last vertex with currents **on the subdivided path**. By the fixed-current bound it is Leech. The next vertex is Moonshine by the first prime case. From then on, each step has vanishing weight one at both ends. By the second case it preserves the isomorphism class. This proves the assertion about the endpoint, however long the path.

Why did we specify the subdivided path? Subdivision can introduce currents between two vertices that had none. To see what happens at *every* vertex after the original last loss of currents, it suffices to prove the component assertion.

Take any chain joining two vertices without currents at central charge 24. Subdivide and orient the prime steps along the chain using Lemma 4. If no vertex has currents, the second case identifies all the vertices. Otherwise the first and the last vertices with currents are both Leech. For the first, read the chain backwards. The first prime case now identifies the neighbor on each outward side with Moonshine. The second identifies it with the corresponding endpoint. Thus the endpoints are isomorphic in either case.

Return to the original successful path. Its last vertex with currents is Leech by the fixed-current bound applied directly. Every later vertex belongs to the component of the endpoint and has no currents, so each is Moonshine. $`\square`$

<a name="group"></a>

## Why the full group is the Monster

At this point the endpoint is known up to conformal isomorphism. Its full group is therefore $`\operatorname{Aut}(V^\natural)`$. To identify this group with the particular rational model in the formal theorem, we compare their actions on weight two. There is a short proof using a published restriction theorem. The [proof checked in Lean](#direct-lift) shows instead that a single conjugacy class lifts and uses simplicity to conclude.

First match the concrete representatives. The [starting lattice](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/Start.lean) uses the orthogonal sum of $`E_8`$ Cartan forms. Identify orthonormal Heisenberg bases and match oscillator monomials on each charge. The [field of a bare charge](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Examples/LatticeGenVertex.lean) has the usual two exponentials of negative and positive oscillator modes, the charge shift and the momentum power. The [cocycle commutator](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Foundations/LatticeCocycle.lean) is the sign used above. Thus charge rescaling matches these fields. Adjoining an oscillator $`a_{-i-1}`$ forms the normal product with the $`i`$th derivative of its current divided by $`i!`$. Induct on the [spanning words](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Examples/LatticeGenWordFields.lean) and use [the field identity](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Examples/LatticeGenVOAInstance.lean). The vacuum matches, as does the conformal vector, the same orthonormal quadratic sum on both sides. Pulling back the normalized invariant form gives an invariant form taking value one on the vacuum pair, hence the original form by uniqueness. We can therefore transport the first arrow and then the second by the [comparison below](#transfer). Theorem 1 applied to the [realized minimizing path](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/CanonicalRoute.lean) identifies its concrete Leech and Moonshine representatives. This identification needs no assertion about generation of a rational group.

Let $`R`$ denote the rational product-and-form group called $`\mathtt{MonsterGriess.AutO}`$ in the project. Complexification followed by the concrete weight-two identification gives an [embedding](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNMonsterActionConj.lean) $`\iota`$ into the complex product-and-form group. The operations there are $`u_1v`$ and the vacuum coefficient of $`u_3v`$. A common nonzero normalization factor for the form has no effect. Write $`\pi`$ for restriction of a complex VOA automorphism to weight two. A separate [LeanVOA 1.1 result](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNSymmetryFinalAudit.lean) identifies the full VOA group with the [liftable subgroup](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNMonsterActionLift.lean)

```math
R_{\mathrm{lift}}=\iota^{-1}(\operatorname{im}\pi).
```

The same result proves that restriction preserves the rational form. Use the actual conformal isomorphism just constructed to identify the weight-two spaces. It intertwines $`u_1v`$ and preserves the vacuum coefficient of $`u_3v`$, so it transports both the ambient product-and-form group and the restriction map by the same conjugation. This compatibility is essential to the inverse image above. An abstract subgroup isomorphism alone would leave its position undetermined. By the complex restriction theorem of [Höhn and Seysen, Theorem 2.16](https://arxiv.org/pdf/2508.01037#page=14), $`\pi`$ is onto. Hence $`R_{\mathrm{lift}}=R`$, as required. An [alternative argument](#axis-lift) lifts just one conjugacy class.

<a name="alternatives"></a>

## Other approaches and where they led

The proof turns on two choices. We follow the last disappearance of currents, and we compare two algebras by finding a symmetry that exchanges them. Both choices are easier to understand by seeing what happens if we try to recognize Moonshine directly.

<a name="counting"></a>

### Can we recognize the algebra by counting states?

At central charge 24 the character is $`j-744+\dim V_1`$. Once the currents disappear, we know the dimension of **every** weight space. In particular the weight-two space has dimension 196,884. Counting more coefficients cannot distinguish two candidates. To identify an algebra we need information about products.

Counting works much better one step earlier. In the Leech theory the 24 currents account for $`24+\binom{25}{2}=324`$ dimensions in weight two through derivatives and symmetric products. The remaining $`196{,}560`$ can be separated by their charges under those currents. Each charge occurs once there. Their inner products recover the configuration of shortest Leech vectors. The [companion](../Companion.md#why-the-leech-and-moonshine-numbers-appear) gives the argument, including how to recover coordinates. At the next step the very operators that distinguished those vectors are gone.

The [torsion calculation](#torsion) uses information that the character omits. It keeps the traces of the different powers of a symmetry separate. We need only one particular state, but we need to know its row and its eigenvalue. Together these locate the state in the grid.

<a name="pointwise"></a>

### Can the isomorphism fix the common algebra?

Here is an approach we can rule out completely. The two algebras already agree on $`U`$. Why not start with the identity on $`U`$ and extend it to an isomorphism?

An isomorphism fixing $`U`$ pointwise would be a map of $`U`$-modules. Look at just one summand, $`W_{0,1}`$, in the original algebra. Where could its image go? The other algebra is a sum of the $`W_{i,0}`$. For $`n\gt 1`$ none of them is isomorphic to $`W_{0,1}`$. Every projection of the proposed image is therefore zero.

This explains why the reflection must act on $`U`$ itself. It changes the identification of the common algebra so that $`W_{0,1}`$ can correspond to $`W_{1,0}`$. It also explains why restricting a familiar symmetry of the original algebra cannot suffice. If that symmetry induced the desired identification on $`U`$, composing with its inverse would give the impossible pointwise identification. The [direct argument from fractional powers](../Branches.md) detects the same obstruction without first constructing the whole grid.

<a name="enumeration"></a>

### Can we check the possible symmetries one at a time?

Suppose a Leech symmetry removes all currents. Its action on the lattice has no fixed direction. Since the characteristic polynomial is integral, the eigenvalues occur in complete sets of primitive roots of unity. In dimension 24 this leaves a finite problem.

There is a useful trap here. An operator can have order six even if its only eigenvalues have orders two and three. For a fixed-point-free Leech isometry this cannot happen. The [shortest-vector argument](../Energy/Return.md) shows that an eigenvalue of the full order must occur. This made an enumeration practical. For example, the [odd-order calculation](../OddLeech.md#why-the-excess-is-one) leaves just nine possible orders for a current-free exit.

For each entry we still have to identify the resulting algebra. The eigenvalues of the symmetry tell us which weights to expect. To identify the algebra we need to compare products. One can finish by invoking [Carnahan’s identification theorem](https://arxiv.org/abs/1707.02954) and known results on Moonshine orbifolds, as in the [short proof](#short-detours). For a direct proof, [subdivision](#subdivision) changes the question. It lets us treat every odd prime by the same comparison with inversion. The intermediate algebras are allowed to have currents.

<a name="three-rows"></a>

### Can we construct all the products directly?

This approach explains a sharp difference between orders two and three. Label the original row by $`0`$. Suppose a state starts in row $`k`$. Two successive insertions take it through row $`i`$ and back to row $`0`$. Compare this operation with first multiplying the insertions and then acting on the state. The precise test is an identity of coefficients, with the changes of expansion required by the twisted Jacobi identity.

For the candidate fields constructed in the [direct calculation](../ChargedSectors.md#why-every-order-two-move-has-a-reverse), the tests with a repeated row can all be proved. If $`i=k`$ or $`i=0`$, one insertion preserves the row. If $`k=0`$, a four-point identity compares the two orders. A separate argument shows why testing only the output in row zero suffices. What remains is exactly the case of three distinct rows.

At order two there is no such triple. This proves [reversibility for every realized involution](../VOAProof/SignReturn.lean). At order three the two patterns

```math
1\longrightarrow 2\longrightarrow 0, \qquad 2\longrightarrow 1\longrightarrow 0
```

are already possible. The order-two proof says nothing about these comparisons. Even reversibility alone would leave the question of which algebra we had reached.

The [reflection](#mirror) gives a more economical comparison. It exchanges the modules on the two axes. Transport one multiplication across this exchange. In each allowed channel the space of products is one-dimensional, so the transported product differs from the other by a scalar. Associativity and commutativity let us absorb those scalars by rescaling the summands, as in [Lemma 3](#one-sector). This is why the separate construction of all the mixed products could be left unfinished.

<a name="avoided-constructions"></a>

### Which extra constructions can we avoid?

Two other arguments became shorter for the same reason. In each case the data already present determined the object we were about to construct.

* **Modular inversion.** An [alternative using a tensor cube](../OneCube.md) encodes addition of labels in a third-order tensor. To use it one must realize the corresponding extension and its traces. In the [formal proof](#fusion-matrix), the fusion matrices and the two given extensions already determine the normalization of $`S`$.
* **The full group.** One can try to exhibit lifts of enough explicit matrices and prove that they generate the rational group. Instead, the [one-class argument](#axis-lift) lifts every member of a single nonidentity conjugacy class. The subgroup they generate is normal, so simplicity finishes the proof. The essential point is to construct each lift without assuming that the conjugating element itself lifts.

The [mathematical companion](../Companion.md) records the other calculations and their precise hypotheses. A gap in one of these alternative arguments imposes no extra hypothesis on the [final theorem](#verification).

<a name="connections"></a>

## Connections and Future Directions

<a name="product-cost"></a>

### Minimizing the product of the orders

The shortest path uses orders 30 and 2. If we pay for a path by multiplying its orders, this costs $`60`$. Can a longer path cost less?

Five involutions cost only $`2^5=32`$, and we will see that this is best possible. The useful quantity to follow is $`\dim V_1+24`$. It starts at $`768`$ and must fall to $`24`$. A step of order $`n`$ can reduce it by at most a factor of $`n`$. The extra 24 is what makes this bound hold even at the last loss of currents. Under the [gauging assumptions](#gauging-cost), the product also has a physical interpretation as the square of the quantum dimension of the composite interface.

Prime subdivision preserves the product, since it factors each order with multiplicity. The proof below uses Lie and lattice theory directly.

**Proposition (product of orders, paper proof).** Among all successful paths from $`E(3)`$ the least product is $`32`$. Every minimizer has the same sequence of vertices up to conformal isomorphism and ends at $`M`$. In particular, if only involutions are allowed, the minimum length is five.

**Proof.** Write $`d(V)=\dim V_1`$. All vertices along the path are holomorphic of central charge 24, hence of effective central charge 24. By [Dong and Mason, Theorems 1–2](https://arxiv.org/pdf/math/0201318#page=2), the Lie algebra $`V_1`$ is reductive of rank $`r\leq24`$.

The [fixed-current estimate](#order-bound) also holds in this reductive case. The center contributes zero to dimension minus rank. Along an arrow of order $`n`$ from $`V`$ to $`W`$, the target contains the fixed currents, so $`n d(W)\ge d(V)-r`$. In particular

```math
n\bigl(d(W)+24\bigr)  \geq d(V)+24+24(n-2).
```

The quantity $`d+24`$ starts at $`744+24`$ and ends at $`24`$ by [finiteness](#finite). For a path $`V^{(0)},\ldots,V^{(s)}`$ with orders $`n_j`$, the ratios telescope.

```math
\prod_{j=1}^s n_j \geq  \prod_{j=1}^s\frac{d(V^{(j-1)})+24}{d(V^{(j)})+24}  =\frac{768}{24}=32.
```

Equality forces $`n=2`$ at every step and halves $`d+24`$ each time.

<a name="fig-involutions"></a>

![Adding 24 to the current dimension gives 768, 384, 192, 96, 48, 24. Each of the five involutions halves this number.](figures/involutions.png)

To attain equality we must halve five times, since $`768=2^5\cdot24`$. The following lattices do exactly that. Label a Niemeier lattice by its root system. Use the four successive Kneser 2-neighbors

```math
E_8^3\longrightarrow D_8^3\longrightarrow D_4^6  \longrightarrow A_1^{24}\longrightarrow \Lambda
```

and then the [Leech inversion](#inversion). The labels refer to the full unimodular lattices, including their glue. The four pairs also occur in [Höhn and Möller's neighborhood graph](https://arxiv.org/pdf/2303.17190#page=17), Table 9, entries [30](https://arxiv.org/pdf/2303.17190#page=59), [146](https://arxiv.org/pdf/2303.17190#page=61), [259 and 272](https://arxiv.org/pdf/2303.17190#page=63). We give the shifts to check the arrow convention directly.

At each of the first four sources $`N`$, choose $`v`$ of squared length 12 by repeating the indicated vector in every root component. Use the usual orthonormal coordinates for $`E_8,D_8,D_4`$ and a root $`\alpha`$ of squared length two for $`A_1`$. The last column gives the squared distance from $`v/2`$ to the dual root lattice **in one component**.

| Source | Component of $`v`$ | Distance squared |
|:--|:--|:--|
| $`E_8^3`$ | $`2e_1`$ | $`1`$ |
| $`D_8^3`$ | $`e_1+e_2+e_3+e_4`$ | $`1`$ |
| $`D_4^6`$ | $`e_1+e_2`$ | $`1/2`$ |
| $`A_1^{24}`$ | $`\alpha/2`$ | $`1/8`$ |

The first three vectors lie in the root lattice. In the last case, every $`x=\sum_i k_i\alpha_i/2\in N`$ satisfies $`\sum_i k_i^2\equiv0\pmod4`$ by evenness. Thus $`\sum_i k_i`$ is even, so $`v`$ pairs integrally with $`N`$ and belongs to it by unimodularity.

For the first distance, $`e_1`$ misses the integral part of $`E_8`$ by parity, and every half-integral vector is at squared distance at least two. For $`D_m`$, vectors of the dual have coordinates either all integral or all strictly half-integral. Either choice misses half the entries of the indicated half-shift by at least $`1/2`$. In the last row the two nearest dual points to $`\alpha/4`$ are $`0`$ and $`\alpha/2`$. Since $`N`$ lies in the dual of its root lattice, the entries sum over the components to a lower bound of three for the squared lengths in $`v/2+N`$. The vector $`v/2`$ attains it.

Take $`g=\exp(\pi i v_0)`$ and $`K=\{x\in N:(v,x)\in2\mathbb Z\}`$. In each row some root pairs oddly, so $`g`$ has order two. The [shift construction](../Companion.md#why-the-fractional-move-works), or [Dong, Li and Mason, Proposition 2.15](https://arxiv.org/pdf/q-alg/9504008#page=11), gives the irreducible twist with momenta $`v/2+N`$. It has bottom $`3/2`$ and half-integral grading. Fix $`u\in N`$ pairing oddly. The integral part has precisely the momenta $`v/2+u+K`$, since

```math
(v/2+x)^2=3+(v,x)+x^2 .
```

Adjoining that coset to $`K`$ gives an even lattice $`N'`$ since its representative has even norm, pairs integrally with $`K`$ and doubles into $`K`$. Both $`N`$ and $`N'`$ contain $`K`$ with index two, so $`N'`$ is unimodular. This is the 2-neighbor operation. The two even unimodular lattice algebras qualify as vertices by [lattice theory](#finite). The fixed algebra is $`V_K`$ on both sides, using the coset sign on $`V_{N'}`$. On restriction to $`V_K`$, the integral part of the twist and the added summand are both the [lattice module](https://arxiv.org/pdf/q-alg/9508018#page=13) labelled by $`v/2+u+K`$, with multiplicity one by their momentum decompositions. This proves the arrow.

No added coset contains roots. The roots pairing evenly give $`D_8`$ in each $`E_8`$, the two coordinate blocks in each $`D_m`$ (use $`D_2=A_1^2`$), and no roots in the last row. The resulting rootless lattice is [Leech](../Companion.md#recovering-the-coordinates). Thus the successive current dimensions are $`744,360,168,72,24,0`$.

Finally consider any equality path. Its involutions attain equality in Reeder's bound. Exchanging two simple ideals would make the inequality strict, since the fixed diagonal already has the dimension of one whole ideal. On each preserved simple ideal the action must have order two and, by [Reeder's equality criterion](https://arxiv.org/pdf/2108.00235#page=3), fix no vector on a suitable invariant Cartan. The center has no fixed vector either. Hence the involution negates a Cartan of the entire current algebra. This applies in particular to every step of the displayed path.

At a lattice vertex all such involutions are conjugate. Inner conjugacy of Cartans lifts by exponentiating current zero modes, so we may take the lattice Cartan. Two lifts of negation differ by an automorphism fixing it pointwise. As in the [inversion comparison](#inversion), this acts by a lattice character. Conjugating by a square root of the character removes the difference. For a fixed involution, [twisted uniqueness](#grid) identifies the integral parts over the fixed algebra and the [uniqueness lemma](#one-sector) identifies the two destinations. Starting at $`E(3)`$ and comparing with the exhibited path proves the assertion by induction. $`\square`$

<a name="niemeier"></a>

### Which Niemeier lattices attain the bound?

Two lattices can start with the same number of currents and have different optimal paths. At Coxeter number six one lattice attains the bound and the other misses it. The obstruction is the rank of the currents that survive the first step.

**Proposition (paper proof).** For a Niemeier lattice $`N`$ with roots of common Coxeter number $`h`$, let $`c(N)`$ be the least product of the orders along a path from its lattice theory to a finite symmetry group. One such path always exists by the [Weyl-vector construction](#construction) followed by inversion. We have $`c(N)\ge h+2`$. Exactly five lattices attain equality. The table lists every candidate for equality, including the one that fails.

| Root system | $`h`$ | Lower bound | Exact minimum |
|:--|:--|:--|:--|
| $`A_1^{24}`$ | 2 | 4 | 4 |
| $`D_4^6`$ | 6 | 8 | 8 |
| $`A_5^4D_4`$ | 6 | 8 | **12** |
| $`D_8^3`$ | 14 | 16 | 16 |
| $`E_8^3`$ | 30 | 32 | 32 |
| $`D_{16}E_8`$ | 30 | 32 | 32 |

**Why only six candidates?** There are $`24h`$ roots and 24 Cartan currents. The same telescoping inequality gives $`(24h+24+24)/24=h+2`$. At equality every step is an involution, so $`h+2`$ is a power of two. In [Niemeier’s classification](https://doi.org/10.1016/0022-314X%2873%2990068-1), tabulated by [Mongardi](https://arxiv.org/pdf/1112.5073#page=6), the largest $`h`$ is 46. This leaves $`2,6,14,30`$. Taking simply laced components of the same Coxeter number and total rank 24 gives the table. The path above and its final segments settle four rows.

**A second entrance to the same path.** From $`D_{16}E_8`$ use the preceding neighbor construction with

```math
v=(e_1+\cdots+e_8,\,2e_1).
```

This root-lattice vector has norm squared 12 and pairs oddly with $`e_1-e_9`$ in the first component. Every vector of the dual of $`D_{16}`$ has coordinates either all integral or all half-integral. At least eight coordinates consequently differ from the first component of $`v/2`$ by at least a half. This costs two in squared distance. In $`E_8`$ the distance squared from $`e_1`$ is at least one by parity in the integral part and by inspection in the half-integral part. Zero attains both bounds. Even allowing all lattice glue, the twist therefore starts at weight $`3/2`$. No new roots appear. Even pairing retains two blocks of type $`D_8`$ in the first component and the integral roots $`D_8`$ in the second. The neighbor is the unique Niemeier lattice of type $`D_8^3`$. From $`D_8^3`$ the remaining product is 16, as required.

**Why eight fails for $`A_5^4D_4`$.** Equality would force three halvings. As above, the first involution preserves each simple ideal and negates a Cartan there. On each $`\mathfrak{sl}_6`$ it is conjugate to negative transpose. Indeed their quotient fixes the diagonal Cartan pointwise and acts by a torus element, which a diagonal square root removes by conjugation. The fixed algebra $`\mathfrak{so}_6`$ has rank three. Equality leaves no room for new currents, so the next rank is at most $`4\cdot3+4=16`$. But the next halving requires rank 24.

Could the minimum be 9, 10 or 11? Each has at most two prime factors counted with multiplicity. There could be at most two steps. The [last loss of currents](#order-bound) must start at Leech, so we would need exactly two. To reach Leech from 144 roots the fixed-current estimate forces first order at least $`144/24=6`$. The last order is at least two. Thus the product is at least 12.

**Attaining twelve.** Use the Weyl-vector shift by $`\rho/6`$ and then Leech inversion. The [Weyl-vector theorem of Chigira, Lam and Miyamoto](https://arxiv.org/pdf/2104.03098#page=2) gives Leech for this shift, since all components are simply laced at level one. We check the order and the twist conditions on the full lattice.

In $`A_5`$ a dual class $`k\bmod6`$ has representative the fundamental weight $`\omega_k`$ (take $`\omega_0=0`$). Its squared norm is $`k(6-k)/6`$ and its pairing with the Weyl vector is $`k(6-k)/2`$. In $`D_4`$ all dual norms are integral and the Weyl vector $`(3,2,1,0)`$ belongs to the root lattice. For a glue vector, multiply its even squared norm by six and reduce modulo two. Changing representatives adds an even integer to the squared norm and an integer to the Weyl pairing. The four indices $`k`$ must therefore sum to an even number. Hence the total Weyl pairing is integral. By unimodularity $`\rho`$ belongs to $`N`$, and a simple root detects exact order six.

Finally $`\rho^2=4(35/2)+14=84`$. Thus $`(\rho/6)^2/2=7/6`$. Expanding the squared norm in each shifted coset $`N+i\rho/6`$ puts every weight in $`\frac16\mathbb Z`$. The five nonidentity cosets omit zero, so their lowest weights are positive. Both arrows qualify. $`\square`$

The [arithmetic check](../Illustrated/Source/check_niemeier.py) enumerates the candidates and tests the root and glue calculations. This proposition is outside the Lean statements.

<a name="gauging-cost"></a>

### Quantum dimension of the gauging interface

In a two-dimensional theory one can gauge a finite symmetry on just one side of a line. Crossing this interface takes us from the original theory to its orbifold. For the following interpretation suppose the arrows are realized this way by anomaly-free cyclic gaugings in a unitary setting. This is an extra assumption on the realization. Write $`I`$ for the topological interface, $`I^\vee`$ for its reverse and $`L_g`$ for the symmetry line of $`g`$. Compose from right to left. In the [normalization of Diatlyk, Luo, Wang and Weller, equations (2.13)–(2.15)](https://arxiv.org/pdf/2311.17044#page=15),

```math
I^\vee I\simeq\bigoplus_{j=0}^{n-1}L_{g^j}.
```

Each symmetry line has quantum dimension one. Quantum dimension adds on direct sums, multiplies under fusion and is unchanged by reversal. Thus $`I`$ has dimension $`\sqrt n`$. Fusing the interfaces along a path gives exactly the square root of our product. The full composite therefore has quantum dimension $`\sqrt{60}`$ on the optimal two-arrow route and $`\sqrt{32}`$ on the five-arrow route.

This also explains a distinction in the [prime neighbor lemma](#subdivision). Gauging the dual symmetry can restore the original theory even though the interface followed by its reverse retains a sum of symmetry lines. An example within a single theory is the Monster $`2A`$ duality line studied by [Lin and Shao, §4](https://arxiv.org/pdf/1911.00042#page=15). Its square is the sum of two lines. Their [Appendix C](https://arxiv.org/pdf/1911.00042#page=33) discusses the $`2B`$ orbifold leading from Moonshine to Leech.

<a name="connections-questions"></a>

### Open questions

**Can a simple interface have smaller quantum dimension?** The bound concerns the full composite of the specified gaugings. A simple summand might have smaller dimension. In a semisimple realization one can test simplicity by computing the dimension of the endomorphism space. For consecutive interfaces $`I,J`$, duality gives

```math
\operatorname{End}(JI)\simeq  \operatorname{Hom}(II^\vee,J^\vee J)
```

as vector spaces. When the symmetry lines are distinct simples within each group, the dimension counts the lines common to the dual group of the first gauging and the group of the second. On the exhibited two-arrow path the first dual symmetry fixes the Leech currents pointwise, while inversion negates them. If these lines implement the stated actions, only the identity is common and the composite is simple. Can one determine the simple summands of the fivefold interface by tracing the lattice characters through the four index-two intersections? This asks for extra interface data beyond our graph of chiral algebras.

**What are the other minimum products?** The [equality classification](#niemeier) leaves the exact cost open here for the remaining rooted lattices. Can passage through a theory that is not a lattice theory lower the cost? Tracking rank as well as dimension rules out some such shortcuts.

<a name="sources"></a>

## The formal proof and its scope

The [verification record](#verification) gives the exact statements checked in Lean. For readers comparing the two proofs, the main difference concerns the fixed algebra. On paper we used the cyclic theorem of EMS to describe all its simple modules. In Lean we had to recover that description, including the signs in the modular transformation. We explain the argument here, then give the [direct proof of the group identification](#direct-lift).

<a name="transfer"></a>

### Comparing the classical and formal paths

**From classical paths to Lean.** Classical regularity gives the weak complements and ordinary structures on irreducibles required by the [formal membership conditions](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/Classes.lean). The [Fourier projections](#rule) give the target maps. It remains to check that the twisted fields and the selected subspaces have the same meaning.

In [LeanVOA’s twisted module](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modularity/Twisted.lean#L344-L391), integer $`k`$ records mode $`k/n`$. Read twisted Jacobi coefficient by coefficient. For the first eigenvector take the first index in its prescribed coset, as in the classical identity. Decompose the second input into eigenvectors. Keep this first-index restriction. For a second index outside the corresponding coset both products vanish by support, and so does the iterate since eigenvalues multiply. On support the coefficients are the usual binomial coefficients at the actual fractional indices. Truncation makes each identity meaningful on each vector. Conversely these coefficients recover the formal series identity.

The power $`s^i`$ has order $`m=n/d`$, where $`d=\gcd(i,n)`$. To write its twist with denominator $`n`$, replace the index $`k`$ at denominator $`m`$ by $`dk`$ and insert zeros elsewhere. The eigenvalue condition forces precisely those missing modes to vanish. The actual indices, hence the binomial coefficients, are unchanged. Both descriptions have the same invariant subspaces, lifts and weights. The arrow still tests weights against $`\frac1n\mathbb Z`$ even when $`m\lt n`$. See [enlargement](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/EnlargeTwist.lean) and [denominator comparison](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/TwistDenominator.lean).

**From a formal path back to classical theories.** Start with the [identified lattice](#group). Transport the first arrow out of this known classical source. The coefficient comparison applies in reverse. Simplicity of the proposed target makes the successive products of its generator sector nonzero. As in the [selection argument](#one-sector), $`W_{10}`$ then forces all the $`W_{i0}`$, even for composite order. Lemma 3 identifies the conformal extension with the classical orbifold. The target is now a known classical source for the next step. Induction avoids any assumption that an arbitrary proposed target already has a classical classification.

**Vertex membership in general.** One can also compare membership without choosing a starting lattice. We need to compare two definitions of complete reducibility. Project rationality supplies weak complements in every admissible module. If $`N`$ is a **graded** submodule, choose a weak module retraction $`P`$ onto $`N`$. On vectors of level $`k`$ take just the level-$`k`$ part of $`P`$, obtaining $`P_0`$. Each homogeneous mode shifts degrees by a fixed integer, so it commutes with $`P_0`$. Since $`N`$ is graded, $`P_0`$ is still a retraction onto $`N`$. Its kernel supplies a graded complement.

For clarity, a graded cyclic submodule generated by a homogeneous vector is countably spanned by words in modes. It fits the project universe. A maximal proper graded submodule exists by the chain argument, and splitting produces a graded simple. Hence a maximal direct sum of graded simples in that cyclic module exhausts it, as any nonzero graded complement would contain another such cyclic submodule. Taking the sum over homogeneous generators and extracting a maximal independent family proves complete reducibility also for larger modules.

Even weak simplicity of each graded simple follows. Subtract the level operator from $`L_0`$ to get a graded endomorphism. Such endomorphisms are scalar by countable-dimensional Schur. Otherwise a nonscalar in the division algebra would be transcendental over $`\mathbb C`$, and its resolvents at distinct scalars would be linearly independent. Evaluation on any nonzero vector embeds this family in a countably spanned space. Thus the levels are exactly the distinct eigenspaces of $`L_0`$, and polynomial projection on each finite support makes any weak submodule graded. Finally ordinary simples are cyclic and have one weight coset, since modes shift by integers. Their lower truncation supplies the required bound. The single simple class and remaining strong rationality conditions therefore transfer as well.

<a name="recover-table"></a>

### Regularity of the fixed algebra

The [main proof](#grid) uses the cyclic theorem of EMS. The next sections give another derivation of the ordinary modules and their fusion. They explain how the formal proof obtains the inputs used in the prime-order argument. The order of the argument matters because the modular theorem assumes positivity of every nonvacuum simple module. We first prove regularity by splitting surjections, then prove positivity by embedding each simple in a twisted module. This allows us to recover the full list from the source eigenspaces. The construction of extensions from that list uses a separate theorem.

**Hypotheses.** Take a strongly rational holomorphic $`V`$ and $`s`$ of exact order $`n`$. The fixed algebra $`U`$ is simple, self-dual and of CFT type. Indeed the single modes of all states applied to a nonzero invariant vector span $`V`$ by simplicity and the single-mode spanning lemma. Averaging the acting states then proves simplicity of $`U`$. The invariant form restricts nondegenerately by the same averaging. Use [Miyamoto's cyclic cofiniteness theorem](https://arxiv.org/pdf/1306.5031#page=2). No bound on the weights of other simple modules has entered.

Work in the category of grading-restricted generalized $`U`$-modules. Energy may have Jordan blocks. Write $`XY`$ for the tensor product representing logarithmic intertwining operators, and $`\mathbf1=U`$ for its unit. We need finite length, associativity, braiding $`c`$, and the correspondence between conformal extensions and commutative algebra objects. An action unchanged by double crossing gives an untwisted module for that extension, possibly with generalized energy spaces. These facts apply at this stage by [Creutzig–Kanade–McRae, Corollary 3.40, Theorem 3.42 and Proposition 3.48](https://arxiv.org/pdf/1705.05017#page=71) and [McRae, §2.3](https://arxiv.org/pdf/2108.01898#page=16). Positive energy in the first citation concerns $`U`$ itself.

**A product with the opposite phase is an isomorphism.** Write $`A_j=V^{s=e(-j/n)}`$. The field product of two nonzero states cannot vanish identically. For fixed nonzero second state its annihilator by all modes is an ideal by weak associativity and misses the vacuum. Hence the occupied phases form a subgroup, necessarily all phases by exact order. Put $`X=A_j`$, $`Y=A_{-j}`$. The two nonzero products $`a:XY\to\mathbf1`$, $`b:YX\to\mathbf1`$ are onto. Associativity on $`XYX`$ and $`YXY`$ gives

```math
a\otimes1_X=1_X\otimes b,\qquad b\otimes1_Y=1_Y\otimes a.
```

Consequently $`a\otimes1_{XY}=1_{XY}\otimes a`$. Precompose with $`k\otimes1_{XY}`$ for the kernel inclusion $`k:K\to XY`$. This gives $`k(1_K\otimes a)=0`$. Tensoring preserves surjections, since precomposing an intertwiner by a surjection in one variable detects zero. Thus $`k=0`$. Both products are isomorphisms. Each $`A_j`$ is invertible, hence simple, and all the products $`A_jA_l\to A_{j+l}`$ are isomorphisms. Indeed they are nonzero maps between simples. The unique vacuum line makes $`h=A_1`$ of exact order $`n`$.

**A grading on every module.** Since tensoring by $`h`$ is an equivalence, the double crossing on $`hZ`$ is $`1_h\otimes m_Z`$ for a natural automorphism $`m`$. The two rules for crossing a tensor product (the hexagons) give

```math
c_{Z,h^j}c_{h^j,Z}=1_{h^j}\otimes m_Z^j,  \qquad m_{ZY}=m_Z\otimes m_Y.
```

For the first identity move the inner $`m_Z`$ through the next crossing by naturality. In particular $`m_Z^n=1`$ even on nonsimple $`Z`$. Every object splits naturally into grades $`i`$ with eigenvalue $`e(i/n)`$. Grades add. Call grade zero neutral. The horizontal objects $`h^j`$ are neutral. Indeed both crossings preserve the product by commutativity, and we can cancel that product since it is invertible.

**Splitting a surjection.** Let $`f:Z\to W`$ be a surjection between neutral objects. Give $`VZ`$ and $`VW`$ the free action by multiplication on $`V`$. These are local modules since all their summands centralize $`V`$. Thus $`1_V\otimes f`$ is a surjection of generalized $`V`$-modules. It splits by regularity of $`V`$. On restriction to $`U`$, insert $`W`$ in the unit summand and project the section onto $`Z`$ in that same summand. This splits $`f`$.

Now take $`f`$ in any occupied grade $`i`$. Choose a simple $`x`$ there by finite length and write $`y=x'`$ for its restricted contragredient. This duality is exact and involutive, so $`y`$ too is simple. Rotate the right unit intertwiner of $`x`$ and identify $`\mathbf1'`$ with $`\mathbf1`$. By [HLZ II, Proposition 3.46](https://arxiv.org/pdf/1012.4196#page=38) this gives a nonzero map $`a:xy\to\mathbf1`$. The unit is simple, so $`a`$ is onto. It follows that $`y`$ has grade $`-i`$. Now $`xy`$ is neutral and $`a`$ has a section $`u`$ by the preceding paragraph. Similarly $`1_y\otimes f`$ is a neutral surjection with a section $`b`$. The composite

```math
W\xrightarrow{u\otimes1}xyW    \xrightarrow{1_x\otimes b}xyZ    \xrightarrow{a\otimes1}Z
```

splits $`f`$. Indeed $`f`$ cancels $`b`$ after passing through $`a`$, leaving $`au=1`$. The product $`xy`$ may have other summands. This is why the proof works before we know which simples are invertible.

Split by grades to obtain semisimplicity. Simples are ordinary since the nilpotent part of energy commutes with modes and has nonzero kernel. By [McRae, Proposition 2.11](https://arxiv.org/pdf/2108.01898#page=16) every finitely generated weak module belongs to the category. An arbitrary weak module is a sum of cyclic ones, hence a sum of ordinary simples. This proves regularity, the cyclic holomorphic case of [Carnahan–Miyamoto, Corollary 5.25](https://arxiv.org/pdf/1603.05645#page=34).

<a name="simple-orbit"></a>

### Embedding each simple module in a twisted module

Let $`B`$ be any simple $`U`$-module. A single construction will first prove positivity for $`B`$, then identify the generator twist once we have computed fusion. Write

```math
B_j=A_j B,\qquad F(B)=\bigoplus_{j\bmod n} B_j,\qquad B_0=B.
```

Tensoring by an invertible object preserves simplicity, so each summand is simple. Isomorphic summands retain their separate indices. Multiplication gives isomorphisms

```math
A_a(A_j B)\longrightarrow (A_a A_j)B\longrightarrow B_{a+j}.
```

They satisfy both ordered associativity diagrams by the pentagon and associativity in $`V`$. Each action is therefore represented by a nonzero field. At $`a=0`$ it is the given $`U`$-action.

If $`B`$ has grade $`i`$, so does every $`B_j`$. The double crossing on $`A_a B_j`$ is $`e(ia/n)`$ and $`s^i`$ on $`A_a`$ cancels it. By [McRae, Proposition 4.13 and Theorem 4.14](https://arxiv.org/pdf/1910.13226#page=28) the free action gives an $`s^i`$-twisted module. The mode indices give a direct check of the sign. Positive exchange of a field at mode $`p`$ contributes $`\exp(-\pi\mathrm i(p+1))`$ and a translation. Exchanging twice cancels the translations and gives $`e(-p)`$. Thus

```math
p\in-ia/n+\mathbb Z,
```

as required by our convention. This calculation also identifies the grade from any nonzero coefficient for $`a=1`$.

Every nonzero vector of $`B_0`$ generates $`F(B)`$. The $`U`$-modes generate $`B_0`$. The action of $`A_j`$ on $`B_0`$ has a nonzero coefficient in $`B_j`$, and the $`U`$-modes then generate all of $`B_j`$. Take an irreducible quotient by a maximal proper submodule, which exists since the module is cyclic. By simplicity and the same generation argument the kernel intersects each individual summand trivially, though their images may intersect. The quotient retains a weight of least real part. Indeed $`L_0`$ preserves the kernel, polynomial projection isolates the finitely many components of any vector, and the original weights form a subset of finitely many lower-bounded integer progressions.

Assume now the positivity condition on the lowest weights of the [arrow rule](#rule). For nonzero $`i`$ it gives positivity on $`B`$ by the embedding just proved. At $`i=0`$ the quotient is $`V`$ by holomorphicity. A vector of nonpositive weight in its copy of $`B`$ would belong to the common vacuum line, and that line generates $`U`$ under fixed modes. This proves positivity off the vacuum module, independently of the number of simples and without using the type.

**How the formal proof uses ordinary tensor products (outline).** The classical proof above uses EMS directly. Once regularity is established, one can use ordinary tensor products throughout the orbit construction. Repeat the opposite-product calculation on the actual source to identify the invertible $`A_j`$. Use the evaluation associator and positive exchange for this one choice of products throughout. Each associativity test starts with two horizontal inputs and one translated simple. The product regions are $`|z_1|\gt |z_2|\gt 0`$ and $`|z_2|\gt |z_1|\gt 0`$. The iterate region is $`|z_2|\gt |z_1-z_2|\gt 0`$. Match powers on positive real overlaps, using the positive difference in each ordering and horizontal skew to reverse it. For a fixed output weight, ordinary four-point convergence and continuation identify the product with the iterate on the positive overlap. The reversed product uses the same iterate by horizontal skew. The powers around collision are integral because the fused horizontal field has integral indices. Around zero the character fixes the fractional part. Removing that monomial gives a single-valued function with poles allowed only at zero, collision and infinity by the regular singularity bounds. Taking residues in the three expansions gives twisted Jacobi. This is the coefficient approach to the same orbit construction. It requires those analytic comparisons on actual fields. It needs no identification of associators between the two categories. See the [fractional Laurent calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/FractionalLaurent.lean) and [orbit construction](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/SimpleOrbit.lean) for the coefficient argument.

<a name="single-row"></a>

### Recovering all labels from the source row

We know the source row, but we do not yet know how many other rows there are or whether all their modules are invertible. We will read that information from the way a source summand permutes the simple modules. The key observation is that the change in conformal weight under this permutation gives a character.

Positivity now lets us use [Huang's fusion eigenvector theorem](https://arxiv.org/pdf/math/0406291#page=54) in the [analytic Zhu convention](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/VerlindeEigen.lean#L157-L164). Index the matrices by one representative per ordinary simple, vacuum $`0`$. Write $`a^*`$ for the contragredient, $`q(a)`$ for the weight modulo one, and $`t_a=e(q(a))`$. Thus $`T_{aa}=T_{00}t_a`$ and $`t_{a^*}=t_a`$. For the **same** matrix $`S`$ that transforms one-point traces we have

```math
N_a(b,c)=\dim I\binom{c}{a\ b},\qquad  N_a S=S D_a,\qquad D_a\text{ diagonal}.
```

Write $`H=\{jh:0\le j\lt n\}`$ for the source row, using additive notation for its invertible labels. Let $`v`$ be its indicator row. Then $`vS=v`$. Indeed the sum of these traces is the trace on $`V`$, whose scalar inversion is one by evaluating the vacuum character at $`\tau=\mathrm i`$. Independence here uses all insertions. Vacuum characters alone can coincide.

**A consequence of the modular relations.** The $`N_a`$ commute since the $`D_a`$ are diagonal. A matrix commuting with them is determined by its vacuum row, since row $`a`$ of such a matrix is its vacuum row multiplied by $`N_a`$. Hence the $`N_a`$ span their commutant and $`N_aN_b=\sum_c N_a(b,c)N_c`$. The vacuum coefficient $`N_a(b,0)=[b=a^*]`$ follows by rotating an intertwiner as above and applying Schur’s lemma. Comparing the two associations of $`abc^*`$ at the vacuum gives

```math
N_a(b,c)=N_a(c^*,b^*).
```

The modular relation

```math
K=TST=ST^{-1}S^{-1}
```

puts $`K`$ in that commutant. Thus $`K_{ab}=K_{b^*a^*}`$, and the same holds for $`S`$. Every $`S_{0y}`$ is nonzero, as the eigenvector equation would otherwise annihilate that entire column. Also $`S_{y0}\ne0`$ by the transpose identity.

Let $`b`$ be invertible. Its permutation commutes with $`K`$, so $`K_{b+x,b+y}=K_{xy}`$. Dividing this equality by its instance with $`x=0`$ gives

```math
d_x(b+y)=r_b(x)^{-1}d_x(y),\qquad  d_x(y)=\frac{S_{xy}}{S_{0y}},\qquad  r_b(x)=\frac{t_{b+x}}{t_b t_x}.
```

Indeed $`N_b S=S D_b`$ multiplies both entries in the quotient $`S_{x,b+y}/S_{0,b+y}`$ by the same nonzero eigenvalue when we shift their row indices by $`b`$. The $`d_x`$ are independent functions of $`y`$ and are the diagonal entries of $`D_x`$. Translate the identity $`d_x d_z=\sum_w N_x(z,w)d_w`$ by $`b`$. Independence shows that **every** output $`w`$ of $`xz`$ has $`r_b(w)=r_b(x)r_b(z)`$.

**Identifying the neutral labels by Fourier summation.** Write $`r=r_h`$. It takes $`n`$th roots of unity as values since column translation has period $`n`$. The entries $`S_{jh,0}`$ are equal. Indeed translation multiplies them by a common factor, and their sum is one by $`vS=v`$. Hence $`S_{jh,0}=S_{0,jh}=1/n`$. For any $`n`$th root $`z`$ we now have

```math
\sum_{j=0}^{n-1}z^j S_{x,jh}  =S_{x0}\sum_{j=0}^{n-1}\big(z/r(x)\big)^j.
```

For $`z=1`$ the left side is $`v_x`$ by transpose. Thus $`r(x)=1`$ exactly on $`H`$. For $`z=e(1/n)`$ the column combination cannot vanish identically, so choose $`x`$ with $`r(x)=e(1/n)`$. This works for composite orders too.

Successive horizontal translates of $`x`$ multiply its twist by $`r(x)`$, so all $`n`$ are distinct. Every output of $`xx^*`$ has $`r=1`$, since one output is the vacuum. The multiplicity at $`jh`$ equals the vacuum multiplicity in $`(x-jh)x^*`$, which is one at $`j=0`$ and zero otherwise. Thus $`xx^*`$ is exactly the vacuum. Multiplication by $`x`$ permutes the simples since its matrix and its inverse have nonnegative integer entries. Subtracting multiples of $`x`$ brings any label to $`r=1`$, hence into $`H`$. All labels form an abelian group and fusion is addition, with coefficient one.

**The relation between the two generators.** The ratio $`r_b(a)`$ is now bilinear by multiplicativity and symmetry. Since $`t_{-x}=t_x`$, we have $`r_x(x)=t_x^2`$ and $`t_{ix}=t_x^{i^2}`$. As $`nx\in H`$, $`n^2q(x)=0`$ modulo one. Translate $`x`$ horizontally to put $`q(x)=t/n^2`$ with $`0\le t\lt n`$. We obtain all labels once as $`L(i,j)=ix+jh`$ for $`0\le i,j\lt n`$, with

```math
q(L(i,j))=\frac{i^2t}{n^2}+\frac{ij}{n}\pmod1,  \qquad nx=2t h .
```

Pair $`nx`$ with $`x`$ to obtain the last equality. Even at $`n=2`$ it matters which information we keep. Both $`t=0`$ and $`t=1`$ give $`2x=0`$. In the latter case $`x`$ has weight $`1/4`$ modulo one.

Return to the [orbit construction](#simple-orbit) with $`B=x`$. The action of $`h`$ lands in $`x+h`$ and raises the residue by $`1/n`$, so its mode has index $`-1/n`$ modulo one. This produces the generator twist **before** imposing type zero. The generator grid condition forces $`t=0`$. In every row the $`n`$ translates are now distinct simples. Their images in the irreducible quotient are therefore independent and exhaust it. The same weight difference for $`B=ix`$ identifies the twist as $`s^i`$. Uniqueness identifies these rows with the twists in the arrow rule. On row $`i`$ the operator acting on column $`j`$ by $`e(-j/n)`$ implements $`s`$ and its $`i`$th power is $`e(-L_0)`$. This recovers the required normalization.

<a name="fusion-matrix"></a>

### The inversion matrix

In the split group all $`N_a`$ are translations. The eigenvector equation says that $`S_{a0}/S_{00}`$ is a character, already trivial on $`H`$. To fix it on the other generator use the second holomorphic extension. Its vertical subgroup $`H'=\{ix\}`$ has indicator $`v'`$ with $`v'S=v'`$ by the same trace argument. The sum in column zero is therefore one on each axis, forcing that character to be trivial on both. Hence $`S_{a0}=1/n`$ everywhere.

Translate both indices in $`K`$ by $`-b`$. Cancel the common central-charge factor to get

```math
t_a S_{ab} t_b=\frac{t_{a-b}}{n},\qquad  S_{ab}=\frac1n e\!\left(-\frac{a_1b_2+a_2b_1}{n}\right).
```

This recovers the sign in the [inversion formula](#torsion). The source row sufficed to identify the labels. The final normalization here uses the second extension as well. The [upstream eigenvector theorem](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Huang/GenusOneG1fSeparation.lean#L401-L403) must act on precisely the family used for traces.

<a name="axis-lift"></a>

### An alternative group argument using one conjugacy class

We know that the full group of Moonshine is isomorphic to the liftable subgroup of the rational group $`R`$. How many elements of $`R`$ must we lift?

One nonidentity conjugacy class suffices. The subgroup it generates is normal, so [simplicity](https://github.com/AxiomMath/CFSG/blob/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33/CFSG/Monster/Existence/Simple.lean#L161) of $`R`$ makes it all of $`R`$. There is a subtlety here. Lifting one representative does not solve the problem, since the conjugating elements themselves need not yet be known to lift. Instead we construct the lift directly for each conjugate. First we give the argument using the Ising involution theorem. Then we derive the sign on the [concrete algebra](#direct-lift).

Take the distinguished rational axis $`a_*`$ and its [nonidentity involution](https://github.com/AxiomMath/CFSG/blob/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33/CFSG/Monster/B/Cbar/GenData.lean#L79) $`t_*`$. For any $`g\in R`$ put $`a=g a_*`$. In the rational Griess algebra, [multiplication](https://github.com/AxiomMath/CFSG/blob/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33/CFSG/Monster/Griess/AxisSpectrum.lean) $`X`$ by $`a`$ is diagonalizable with eigenvalues among $`0,1/2,4,16`$. Also $`a^2=16a`$ and its rational norm squared is eight. The [axis formula](https://github.com/AxiomMath/CFSG/blob/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33/CFSG/Monster/B/Cbar/AxisCentral.lean#L60) gives

```math
gt_*g^{-1}=1-\frac{16}{217}X(X-4)(X-16).
```

Thus we need an automorphism of Moonshine acting on weight two by minus one on the $`1/2`$-space and plus one elsewhere.

Use the [weight-two identification](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNGriessIso.lean#L257-L279), which preserves multiplication and doubles the form. Write $`f`$ for the image of $`a/8`$. Then $`f_1f=2f`$ and $`B(f,f)=1/4`$ for the vacuum-normalized form $`B`$. Weight one vanishes, so $`f_2 f=0`$. Skew gives $`f_0 f=T f`$, with $`T`$ here denoting translation. Together with $`f_3 f=\mathbf1/4`$ this gives the Virasoro relations at central charge $`1/2`$ for $`A_j=f_{j+1}`$.

**Reality of the axis.** Transport the compact conjugation $`J`$ from [Dong and Lin, Theorem 4.15](https://arxiv.org/pdf/1308.2361#page=27) along the identification with Moonshine. Write $`K`$ for conjugation in rational coordinates on weight two. Both respect the product. We need to know that $`J`$ fixes $`f`$, whereas the construction so far gives only $`Kf=f`$.

The forms $`H_J(u,v)=B(Ju,v)`$ and $`H_K(u,v)=B(Ku,v)`$ are positive Hermitian. For $`J`$ use unitarity and the positive adjoint sign on weight two. All such states are quasiprimary since weight one vanishes, so the vacuum coefficient of the third mode gives exactly this Hermitian pairing after conjugation. For $`K`$ use the [positive rational form](https://github.com/AxiomMath/CFSG/blob/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33/CFSG/Monster/Griess/Space.lean#L275). Thus $`D=KJ`$ is positive self-adjoint for $`H_K`$, since $`H_K(Du,v)=H_J(u,v)`$.

Now $`D`$ permutes the [finite set](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/MoonshineLRFiniteRigid.lean#L228) of solutions of $`x^2=2x`$ for which multiplication by $`x`$ has no eigenvalue one. Indeed the Jacobian there is invertible, so each is an isolated algebraic component. Our $`f`$ belongs to this set by the spectrum of $`X/8`$. Some positive power of $`D`$ fixes $`f`$. The positive real spectrum of $`D`$ then forces $`Df=f`$, whence $`Jf=f`$.

**Lifting the sign.** We have $`A_j^*=A_{-j}`$. The cyclic Virasoro module on the vacuum is simple. A proper submodule misses the one-dimensional bottom and splits into $`A_0`$-weights, so its invariant orthogonal complement contains the vacuum and hence the whole cyclic module. On this module $`A_{-1}`$ agrees with translation since their difference commutes with all $`A_j`$ and kills the vacuum. Thus $`f`$ generates the simple Virasoro vertex algebra at central charge $`1/2`$, the Ising model.

Under this Virasoro algebra Moonshine decomposes into three families of modules, with lowest weights $`0`$, $`1/2`$ and $`1/16`$. By [Miyamoto’s theorem](https://doi.org/10.1006/jabr.1996.0023), changing the sign on the last family alone gives a VOA automorphism. See also [the fusion explanation in §3.1](https://arxiv.org/pdf/math/0605176#page=12). Descendants shift these weights by integers. On weight two $`A_0=X/8`$, so this is precisely the required sign.

We have lifted every $`gt_*g^{-1}`$ without first lifting $`g`$. Together these elements generate a nontrivial normal subgroup of $`R`$, necessarily all of $`R`$. This proves $`R_{\mathrm{lift}}=R`$ again. The argument requires no prior normality of the liftable subgroup.

<a name="direct-lift"></a>

### Constructing the axis involution on the concrete algebra

The formal proof uses the preceding conjugacy argument. We explain how to obtain the adjoint relation and the sign rule directly on the specified Moonshine algebra.

**Adjoints.** Write the algebra as the sum of the lattice fixed space and the integral twisted space. We describe an antilinear involution $`J`$ for which $`B(Ju,u)`$ is positive for nonzero $`u`$. Use real orthonormal oscillator coordinates. Write $`|d|`$ for the length of an oscillator monomial, counting multiplicities. In either space the oscillator pairing is diagonal, with sign $`(-1)^{|d|}`$ and positive magnitude given by the product of mode frequencies with multiplicities and the corresponding factorials.

On the lattice fixed space conjugate coefficients and multiply charge $`\alpha`$ by

```math
\chi(\alpha)=(-1)^{(\alpha,\alpha)/2}\varepsilon(\alpha,\alpha),
```

where $`\varepsilon`$ is the real sign cocycle of the lattice construction. This is a character by polarization. The charge pairing contributes the same sign and pairs opposite charges. Invariance under lattice inversion relates their coefficients by $`(-1)^{|d|}`$. Thus both signs cancel in the norm.

On the twist take ordinary coefficient conjugation in the [scaled spin basis](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNGriessSpinDict.lean#L181-L193) used to identify weight two with the Griess algebra. The scale makes the [bilinear ground pairing](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNGriessSpinForm.lean#L191) $`-1/2`$ times the dot product. Every monomial in the integral part has odd length because the ground has weight $`3/2`$ and each oscillator frequency lies in $`1/2+\mathbb Z`$. This gives positivity on the second summand too.

In these coordinates the operator of a charge $`\alpha`$ on the ground space is a real signed permutation times a phase $`z`$ with $`z^2=\chi(\alpha)`$. This follows by evaluating the [defining phase relation](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNGriessSign.lean#L308) at two copies of the same class modulo twice the lattice. Thus $`\bar z=\chi(\alpha)z`$. The reciprocal phase on short vectors obeys the same conjugation law. The remaining coordinates of the rational weight-two identification are real in these bases, so $`J`$ fixes each rational axis.

For the fields of $`e^\alpha+e^{-\alpha}`$, the oscillator coefficients are real. The preceding character and phase identities therefore give covariance under $`J`$ on both summands. Iteration extends it to the lattice [fixed algebra generated by these states](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/Generation.lean#L291). Skew symmetry gives the action of the twisted part on the fixed part. To recover the remaining block for a weight-two field, pair its output with the fixed part and use [invariance](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/SimpleForm.lean#L237) of $`B`$. The input is quasiprimary, so the opposite of mode $`r`$ has index $`2-r`$ and positive sign. Nondegeneracy now gives the required covariance and $`A_j^*=A_{-j}`$.

**The sign from a quadratic equation.** Put $`H=A_0`$. In weight two the $`2`$-eigenspace is the axis line by the rational axis spectrum. The other eigenvectors $`x`$ have $`H`$-weights $`h=0,1/16,1/2`$. They are highest vectors for the $`A_j`$. Indeed $`A_1x`$ has ordinary weight one, $`A_2x`$ would be a vacuum multiple of $`H`$-weight $`h-2`$, and higher modes lower too far.

For $`h=0`$ the first descendant has squared norm $`2h\|x\|^2=0`$, so $`A_{-1}x=0`$. For the other two values set $`k=(4h+2)/3`$. Then

```math
A_{-1}^2x=k A_{-2}x.
```

Indeed applying $`A_1`$ and $`A_2`$ to the difference gives zero, since $`4h+2=3k`$ and $`6h=k(4h+1/4)`$. Adjointness gives zero squared norm.

Let $`b(m)=(m^2-1)/48`$. For a homogeneous highest vector $`v`$ of $`H`$-weight $`a=b(m)`$ with $`m`$ integral, we claim that every $`x_rv`$ lies in the span $`T`$ of descendants of highest vectors of the following weights.

```math
\begin{array}{c|c}  h & \text{allowed highest weights}\\ \hline  0 & a\\  1/16 & b(m+3),\ b(m-3)\\  1/2 & b(m+4),\ b(m-4) \end{array}
```

Include the highest vectors themselves. If the claim fails take the largest offending $`r`$, possible by truncation. The commutator

```math
[A_j,x_r]=[H,x_{r+j}]+jh\,x_{r+j}
```

puts $`A_j x_rv`$ in $`T`$ for $`j\gt 0`$. In its finite ordinary grade subtract the orthogonal projection of $`x_rv`$ onto $`T`$. The remainder is highest, since $`T`$ and its orthogonal complement are stable under all $`A_j`$.

Write $`D=H-a-h`$. The identity $`(A_{-1}y)_{s+1}=[H,y_s]-(Hy)_s`$ gives $`D x_rv=0`$ for $`h=0`$. Otherwise it gives $`(D-1)D x_rv`$ on the left of the descendant relation at mode $`r+2`$. On the right use the normal product

```math
(A_{-2}x)_{r+2}=\sum_{i\ge0}  (A_{-2-i}x_{r+2+i}+x_{r+1-i}A_{i-1}).
```

Modulo $`T`$ all first terms vanish by maximality. In the second terms only $`i=0,1`$ contribute. Commuting $`A_{-1}`$ left gives $`-D x_rv`$ modulo $`T`$, and $`A_0v=av`$. Hence on the perpendicular remainder

```math
D^2+(k-1)D-ka=0.
```

Substituting $`a=b(m)`$ gives roots $`(1\pm m)/8`$ for $`D`$ in the $`1/16`$ case and $`(-1\pm m)/6`$ in the $`1/2`$ case. Adding $`a+h`$ gives the displayed pairs. Since $`H`$ is self-adjoint and preserves highest vectors, the remainder splits into highest vectors of the allowed weights. Thus the remainder belongs to $`T`$, a contradiction. Commuting through negative modes extends the claim to descendants of $`v`$.

Give descendants of a highest vector of weight $`b(m)`$ sign plus for odd $`m`$ and minus for even $`m`$. Descendant weights differ from $`b(m)`$ by integers. The eigenvalues of $`48H`$ are even on the first span and odd on the second, so the spans intersect trivially. The vacuum has sign plus. Axis modes preserve signs, and the table shows that exactly the $`1/16`$ letters reverse them.

Finally weight two generates the concrete algebra. To see this, take the standard Leech frame used in the Moonshine construction. It separates the untwisted part into two lattice sectors. In the even sector the [lattice spanning calculation](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/ZhuGenSectors.lean#L192) expresses each grade above two by products of states of strictly smaller grades. The twisted frame generator has grade two. Modes of the even frame sector on it span the [corresponding twisted frame sector](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/CyclicTwisted.lean#L375). The [conformal triality automorphism](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/AutSigma.lean#L96-L156) preserves the generated subalgebra and carries this last sector onto the other untwisted frame sector. The full untwisted algebra acting on the twisted generator then [spans the twisted part](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/M8hKeySpan.lean#L130).

It follows that the signed spans exhaust the algebra. Indeed the space reached by words in modes of the generators on the vacuum is closed under products by the iterate identity. Acting by the two signs respects the generating fields and hence all fields by iteration. It fixes the vacuum and preserves the conformal vector, the identity for the halved weight-two product. On weight two this is the required cubic, since $`H=X/8`$. This constructs the lifts used in the group comparison.

<a name="verification"></a>

### Scope of the Lean verification

The [product bound](#product-cost) and [Niemeier classification](#niemeier) are paper results. For an independent review, check the [twist dictionary](#transfer), the [charge signs](#mirror) and the [actual rational embedding](#group). In the longer [axis argument](#direct-lift), the spin phases and real structure depend on the chosen bases. A clean source replay tests a different question, whether the published inputs reproduce the formal declarations.

**Result of 9 December 2026.** Lean checked the following [two declarations](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/MonsterGoal.lean) in the namespace `MonsterRoute.Canonical`.

```lean
monster_goal :
  Goal MonsterGriess.AutO

sharp_and_arbitrary :
  SharpMonster ∧
  Goal MonsterGriess.AutO
```

Here $`R=\mathtt{MonsterGriess.AutO}`$ is the group preserving the product and bilinear form of the specified **rational** Griess algebra. The conclusion identifies it with the **full complex conformal** automorphism group of the endpoint. This comparison gives an isomorphism of groups. It requires no separate assumption identifying $`R`$ with a subgroup given by matrix generators.

In the [formal graph](#rule), vertices are taken up to conformal isomorphism. The two declarations together say the following.

1. A path of orders $`30,2`$ from three copies exists and reaches Moonshine, whose symmetry group is finite.
2. Three is the least positive number of starting copies that allows success. With three copies the minimum length is two. Among successful paths of length two from three copies, $`(30,2)`$ is least **coordinate by coordinate**. Every successful two-step path from three copies passes through Leech.
3. For **every finite list of orders**, if a directed path from three copies has that list and its endpoint has finite symmetry group, the endpoint is Moonshine and its group is isomorphic to $`R`$. Vertices may repeat. There is no bound on the length or the orders.

The [passage theorem](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/Passage.lean) records the intermediate vertices as well. On a successful path from three copies, every stop after the last departure from Leech is already Moonshine. This applies to the original path, even when subdivision inserts other vertices. See the [separate compiler report](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/passage-verification.txt).

Two further conclusions in this paper lie outside the checked route and passage statements. One concerns arbitrary undirected components at central charge 24. The other gives the [minimum product and its equality cases](#product-cost). The [comparison of definitions](#transfer) explains how the formal graph relates to the classical one.

**How the formal proof uses the preceding results.**

* **Fixed algebras.** For every strongly rational source and every finite-order automorphism, the fixed algebra is rational in the admissible sense. In the [splitting argument](#recover-table) one first obtains a section at the identity element, where the relevant rationality is that of the original source. The cyclic grading and a pairing onto the unit transfer the splitting to the other grades. Passage to arbitrary admissible modules finishes this step.
* **Two ordinary tensor results.** For every strongly rational algebra one choice of fusion products gives both the correspondence between tensor maps and fields and the coherence needed for the extension calculations. The proof takes the associator from four-point evaluation and the braiding from upper exchange. To recover equality of tensor maps from equality of fields it uses continuation from a small interval and injectivity of iterate evaluation, including for reducible modules. The proof also uses this tensor structure for the rank-one lattice of squared generator length $`2n`$.
* **Modular transformations.** For the same complete family used in the trace calculation, the columns of the modular $`S`$ matrix are simultaneous eigenvectors of all fusion matrices. The proof applies the genus-one theorem with its positivity and analytic hypotheses verified. It uses the vacuum fusion identities on this family as well.
* **The group.** The [direct axis proof](#direct-lift) constructs the required lifts in the concrete Moonshine algebra. Simplicity of $`R`$ and the comparison with the liftable subgroup finish the isomorphism.

**Existence of twists.** A condition on the lowest weights of every irreducible twist would hold vacuously if there were none. The proof uses the [orbit construction](#simple-orbit) twice. First it embeds each simple of the fixed algebra in an irreducible twist by some power, possibly the identity. For an admissible action this gives the positivity needed in the modular calculation. Lean checks separation of the source eigenspaces, completion to a full list and the [single-row calculation](#single-row). Applying the orbit construction to the distinguished label in the first row then produces an actual generator twist. Its lowest weight belongs to $`\frac1n\mathbb Z`$, which forces type zero.

**Exchange signs in the divisor extensions.** The construction of the intermediate extensions requires a positive sign when exchanging two equal inputs of integral weight. This sign must be established before using the extension. On the horizontal axis the source fixes the sign. On an integral label $`(i,j)`$ the quadratic exchange rule then gives $`\varepsilon^i`$ for a single sign $`\varepsilon`$. For odd order $`\varepsilon=1`$. In the even cases actually used, a simple extension known to exist contains a summand of odd first coordinate. For a nonzero state there, its field on itself has a first nonzero Laurent term. Ordinary skew forces the exponent of this term to be even. Project to a simple summand retaining this coefficient. Uniqueness of the channel forces the same positive sign on the prescribed field. This fixes the remaining sign before building any new extension.

For an ordinary arrow the given target contains $`W_{10}`$. In the auxiliary order-$`2p`$ calculation, use the already constructed inversion extension for $`t^p`$. Its twisted half restricts to the integral part of row $`p`$ over $`U`$. The weight residue of $`(p,j)`$ is $`j/2`$, so the integral part contains precisely the even columns, including $`W_{p,0}`$. Its first coordinate $`p`$ is odd. This supplies the sign before we invoke any divisor extension.

**Construction of the reflecting extension.** The ordinary tensor data give the scalar comparisons needed for subdivision and for the rank-one lattice. Once the diagonal signs are known, the divisor $`1`$ construction gives a simple extension on the vertical axis. This divisor is proper for every $`n\gt 1`$, including $`n=2`$. The horizontal axis already occurs in the source. Comparing the two axes now determines the exchange phases used to construct the [single coset for reflection](#mirror). The sign argument above ensures that this use of the vertical extension is independent of the reflection. With the reflection available, the argument for paths of arbitrary length now applies.

**Reading the formal proof.** The [definition of the route](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/VOAProof/CanonicalRoute.lean) fixes what counts as a path. The [compiler output](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/monster-verification.txt) prints the conclusions, including the quantifiers. The [guide to the final checks](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/README.md) explains how the arguments fit together. The [mathematical companion](../Companion.md#read-the-theorem) indexes the intermediate results.

**Verification and reproducibility.** Lean 4.35.0-rc3 checked the final declarations with no remaining mathematical premises. For each, Lean reported only propositional extensionality, classical choice and the quotient axiom (`propext`, `Classical.choice`, `Quot.sound`).

The original check was incremental. It used compiled dependencies from earlier runs. The [downloadable proof](https://github.com/MaraAlexeev/monster-route-lean/releases/download/lean-proof-v1/monster-lean-proof-v1.zip) records 630 local compilation units and their order, including sources combined into a single module for checking. Regenerating the sources reproduced every hash. Their direct import lists matched those of the compiled objects. Recompiling the final module against the existing dependencies reproduced its report byte for byte. We downloaded the release from GitHub and regenerated all 630 sources against a fresh copy of LeanVOA v1.1. The [replay guide](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/Replay.md) explains how to repeat that check or compile the proofs. A complete replay from clean sources has yet to be confirmed.

**Attribution and review.** Mara Alexeev posed the motivating question. OpenAI Codex, using GPT-6.2 Astra for the proof work, helped formulate the problem, developed arguments, wrote and checked Lean code, and prepared this exposition. The joint proof combines work on the route and modular calculations, prime subdivision, ordinary and logarithmic tensor products, reflection, the positive form and the lifts of the rational axes. It builds on the mathematical work cited above, LeanVOA 1.1 and the formal group theory of the CFSG project.

The first research question was recorded on 7 December 2026 at 21:24:21 Eastern Standard Time. Lean completed the final module on 9 December at 01:58:31, an elapsed time of 28 hours, 34 minutes and 10 seconds, including pauses and computation. AI assistants reviewed the argument within the project. Independent human review of the full proof has not been confirmed.

<a name="companion"></a>

### Further technical material

The [companion](../Companion.md) develops the lattice coordinates, fractional modes and earlier recognition arguments. The [short paper](../PaperProof.md) gives a compact version of the proof. The [original question](../Question.md) and [review of the formulation](../Review.md) explain the choices of starting theory, allowed moves and stopping condition.

The [proof release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1) preserves the checked version with its sources, instructions and checksum. Later changes to the exposition can be read in the [repository](https://github.com/MaraAlexeev/monster-route-lean).

<a name="works-cited"></a>

## Works cited

This list covers the illustrated and short papers. Links in the arguments point to the specific theorems, equations and pages used. Dates for arXiv entries give the year of the first posting. EMS denotes van Ekeren, Möller and Scheithauer.

* Abe, Toshiyuki, Geoffrey Buhl, and Chongying Dong (2002). [Rationality, Regularity, and C₂-cofiniteness](https://arxiv.org/abs/math/0204021). arXiv math/0204021.

* Abe, Toshiyuki, Chongying Dong, and Haisheng Li (2003). [Fusion rules for the vertex operator algebras M(1)⁺ and V<sub>L</sub>⁺](https://arxiv.org/abs/math/0310425). arXiv math/0310425.

* ATLAS of Finite Group Representations. [Monster group M](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/). Group order and representations.

* Borcherds, Richard E. [What is the Monster?](https://math.berkeley.edu/~reb/papers/whatismonster/whatismonster.pdf). An introduction to McKay’s observation.

* Borcherds, Richard E. (1992). [Monstrous moonshine and monstrous Lie superalgebras](https://math.berkeley.edu/~reb/papers/monster/monster.pdf). Inventiones Mathematicae 109, 405–444.

* Carnahan, Scott (2017). [51 constructions of the Moonshine module](https://arxiv.org/abs/1707.02954). arXiv 1707.02954.

* Carnahan, Scott and Masahiko Miyamoto (2016). [Regularity of fixed-point vertex operator subalgebras](https://arxiv.org/abs/1603.05645). arXiv 1603.05645.

* Carnahan, Scott, Takahiro Komuro, and Satoru Urano (2017). [Characterizing Moonshine Functions by Vertex-Operator-Algebraic Conditions](https://arxiv.org/abs/1712.10160). arXiv 1712.10160.

* Chigira, Naoki, Ching Hung Lam, and Masahiko Miyamoto (2021). [Orbifold construction and Lorentzian construction of Leech lattice vertex operator algebra](https://arxiv.org/abs/2104.03098). arXiv 2104.03098.

* Conway, J. H. (1985). [A simple construction for the Fischer-Griess monster group](https://doi.org/10.1007/BF01388521). *Inventiones Mathematicae* **79**, 513–540.

* Creutzig, Thomas, Shashank Kanade, and Robert McRae (2017). [Tensor categories for vertex operator superalgebra extensions](https://arxiv.org/abs/1705.05017). arXiv 1705.05017.

* Diatlyk, Oleksandr, Conghuan Luo, Yifan Wang, and Quinten Weller (2023). [Gauging Non-Invertible Symmetries: Topological Interfaces and Generalized Orbifold Groupoid in 2d QFT](https://arxiv.org/abs/2311.17044). arXiv 2311.17044.

* Dong, Chongying and Geoffrey Mason (2002). [Holomorphic Vertex Operator Algebras of Small Central Charges](https://arxiv.org/abs/math/0203005). arXiv math/0203005.

* Dong, Chongying and Geoffrey Mason (2002). [Rational Vertex Operator Algebras and the Effective Central Charge](https://arxiv.org/abs/math/0201318). arXiv math/0201318.

* Dong, Chongying and Xingjun Lin (2013). [Unitary vertex operator algebras](https://arxiv.org/abs/1308.2361). arXiv 1308.2361.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1995). [Regularity of rational vertex operator algebras](https://arxiv.org/abs/q-alg/9508018). arXiv q-alg/9508018.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1995). [Simple currents and extensions of vertex operator algebras](https://arxiv.org/abs/q-alg/9504008). arXiv q-alg/9504008.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1996). [Compact automorphism groups of vertex operator algebras](https://arxiv.org/abs/q-alg/9608009). arXiv q-alg/9608009.

* Frenkel, Igor, James Lepowsky, and Arne Meurman (1988). [Vertex Operator Algebras and the Monster](https://portal.research.lu.se/en/publications/vertex-operator-algebras-and-the-monster). Pure and Applied Mathematics **134**. Academic Press. Cited as FLM.

* Griess, Robert L., Jr. (1982). [The friendly giant](https://doi.org/10.1007/BF01389186). *Inventiones Mathematicae* **69**, 1–102.

* Guu, Jin-Cheng (2026). [Moonshine Conjecture Formalized](https://arxiv.org/abs/2611.27001). arXiv 2611.27001.

* Höhn, Gerald and Martin Seysen (2025). [The Order of the Monster Finite Simple Group](https://arxiv.org/abs/2508.01037). arXiv 2508.01037.

* Höhn, Gerald and Sven Möller (2023). [Classification of Self-Dual Vertex Operator Superalgebras of Central Charge at Most 24](https://arxiv.org/abs/2303.17190). arXiv 2303.17190.

* Huang, Yi-Zhi (2004). [Vertex operator algebras and the Verlinde conjecture](https://arxiv.org/abs/math/0406291). arXiv math/0406291.

* Huang, Yi-Zhi, James Lepowsky, and Lin Zhang (2010). [Logarithmic tensor category theory, II: Logarithmic formal calculus and properties of logarithmic intertwining operators](https://arxiv.org/abs/1012.4196). arXiv 1012.4196.

* Lam, Ching Hung and Hiroshi Yamauchi (2006). [On the structure of framed vertex operator algebras and their pointwise frame stabilizers](https://arxiv.org/abs/math/0605176). arXiv math/0605176.

* Lin, Ying-Hsuan and Shu-Heng Shao (2019). [Duality Defect of the Monster CFT](https://arxiv.org/abs/1911.00042). arXiv 1911.00042.

* McRae, Robert (2019). [Twisted modules and G-equivariantization in logarithmic conformal field theory](https://arxiv.org/abs/1910.13226). arXiv 1910.13226.

* McRae, Robert (2021). [On rationality for C₂-cofinite vertex operator algebras](https://arxiv.org/abs/2108.01898). arXiv 2108.01898.

* Miyamoto, Masahiko (1996). [Griess algebras and conformal vectors in vertex operator algebras](https://doi.org/10.1006/jabr.1996.0023). *Journal of Algebra* **179**, 523–548.

* Miyamoto, Masahiko (2013). [C₂-cofiniteness of cyclic-orbifold models](https://arxiv.org/abs/1306.5031). arXiv 1306.5031.

* Möller, Sven and Brandon C. Rayhaun (2024). [Equivalence Relations on Vertex Operator Algebras, II: Witt Equivalence and Orbifolds](https://arxiv.org/abs/2410.18166). arXiv 2410.18166.

* Möller, Sven and Nils R. Scheithauer (2019). [Dimension Formulae and Generalised Deep Holes of the Leech Lattice Vertex Operator Algebra](https://arxiv.org/abs/1910.04947). arXiv 1910.04947.

* Mongardi, Giovanni (2011). [On symplectic automorphisms of hyperkähler fourfolds of K3<sup>\[2\]</sup> type](https://arxiv.org/abs/1112.5073). arXiv 1112.5073.

* National Institute of Standards and Technology. [Trigonometric series and products](https://dlmf.nist.gov/23.8#E1). *Digital Library of Mathematical Functions*, §23.8, especially equation 23.8.1.

* Niemeier, Hans-Volker (1973). [Definite quadratische Formen der Dimension 24 und Diskriminante 1](https://doi.org/10.1016/0022-314X%2873%2990068-1). *Journal of Number Theory* **5**, 142–178.

* Paquette, Natalie M., Daniel Persson, and Roberto Volpato (2017). [BPS Algebras, Genus Zero, and the Heterotic Monster](https://arxiv.org/abs/1701.05169). arXiv 1701.05169.

* Popov, Fedor K. and Leonardo Rastelli (2026). [Vertex Operator Algebras in Lean: a formal library and its companion book](https://arxiv.org/abs/2611.06616). arXiv 2611.06616.

* Reeder, Mark (2021). [Thomae's function on a Lie group](https://arxiv.org/abs/2108.00235). arXiv 2108.00235.

* van Ekeren, Jethro, Sven Möller, and Nils R. Scheithauer (2015). [Construction and Classification of Holomorphic Vertex Operator Algebras](https://arxiv.org/abs/1507.08142). arXiv 1507.08142.

<a name="formal-sources"></a>

### Formal sources

* AxiomMath and contributors. [CFSG](https://github.com/AxiomMath/CFSG/tree/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33). The group argument uses the rational Griess algebra and its automorphisms at this revision.
* Popov, Fedor K., Leonardo Rastelli, and contributors. [LeanVOA, version 1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965). The paper links individual declarations in this library.
* [The route to the Monster, proof release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1) (2026). The [replay guide](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/Replay.md) identifies the toolchain, dependencies and verification procedure.

<a name="licenses"></a>

### Licenses

The original text and illustrations of *The route to the Monster* are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Credit Mara Alexeev and the project contributors, link to the source and license, and identify changes. The original Lean proofs and software, including the interactive reader, use the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). Third-party material retains its own terms. See [licensing and attribution](../LICENSING.md).
