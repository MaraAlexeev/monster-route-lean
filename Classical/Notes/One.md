# One unit of central charge suffices

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

*Private classical argument for independent review. The proposed converse depends on the earlier charge-one reduction and on lifting the ordinary sectors. Neither a maximum nor an initial symmetry is assumed.*

Consider a unitary strongly rational holomorphic vertex operator algebra of CFT type with central charge 24 and no states of weight one. On its real weight-two space use $`xy=x_1y`$ and the vacuum-normalized form.

**Proposed criterion.** The theory is Moonshine if and only if there exists a real vector $`e`$ satisfying


```math
e^2=2e,\qquad (e,e)=\tfrac12 .
```


In particular the single-vector test needs no information about how $`e`$ acts on any other vector.

Moonshine has many such vectors. In its Leech presentation take the oscillator stress of any current line. The difficulty is the reverse implication. A stress of charge one need not visibly come from a line, or move at all. The idea is to recover enough currents in an auxiliary theory that some **other** line can turn.

For a short illustrated account, see Can one vector explain the Monster? (additional notebook, FirstQuestion.md). The internal reviews cover [the starting reduction and trace](Review-OneStart.md), [the auxiliary construction](Review-Unfold.md) and [the rank and matching argument](Review-One.md). The optional stronger claims in the second review are unnecessary here.

## Where to start

Use [the charge-one reduction](ForceMotion.md). Modular inversion forces a pure primary at some positive square weight. A primary at four gives the even oscillator and [recovers Moonshine](Reason-geometry.md). In its absence, the square tensor correspondence and the cited regularity results leave three polyhedral possibilities. The two solvable rotation groups give Moonshine by the cyclic argument there. This uses substantial literature, including the recent results on charge one cited in that note.

It remains to handle the icosahedron. Its rotation group $`H=A_5`$ has no cyclic quotient to start the same argument. In this case the full algebra at complementary energy zero is


```math
A=X_0^H,\qquad X_0=V_{A_1}.
```


The identification respects compact forms. We show how the lack of a cyclic quotient now helps. It makes every simple part of an auxiliary Lie algebra stay in place.

## Recovering the currents

The [ordinary lift](Unfold.md) gives a positive theory $`W`$ with an action of $`H`$. Upstairs, $`W`$ contains $`X_0`$ with $`H`$ acting by rotation. The construction identifies $`W^H`$ with the ordinary part of $`V`$, giving an inclusion $`W^H\hookrightarrow V`$ preserving stress and metric. We use no inclusion of $`W`$ itself in $`V`$. Write $`L=W_1`$. No current of $`L`$ is fixed by the whole group.

The lift is the main step to scrutinize. In the decomposition over $`A`$, keep the labels found in the rank-one lattice theory and its spin module. Restore the omitted binary icosahedral representation indices. The lattice intertwiners distinguish all the representation couplings. This makes it possible to recover the products on the enlarged space from their restrictions to invariant vectors. The [proof](Unfold.md) and its [independent review](Review-Unfold.md) give the locality and positivity arguments. We need this step because counting currents alone gives no Lie bracket.

The character of $`W`$ is modular invariant. Here and below use the [restriction calculation](Icosahedral-boundary.md). For clarity let $`R_{ji}`$ count copies of $`A_i`$ in a simple module $`j`$ of $`X_0`$. The two rows record dimensions of ordinary representations of the matching parity, with zero on twisted labels. The definition of $`W`$ pairs the two lattice characters with $`Rb`$, where $`b`$ is the column of complementary series in the original theory. The inverse modular law for $`b`$ follows by inserting arbitrary $`A`$ states and separating the simple traces. Restriction intertwines modular transformations by the same separation. This proves the character assertion without any rationality claim for the complementary algebra.

Here is the numerical fact that determines the rank. Take a half-turn $`s\in H`$. Then


```math
\operatorname{tr}_L(s)=-24.
```

To check it, let $`t`$ be the dimension of the complementary spin multiplicities at energy $`3/4`$, with their representation indices restored. In the original theory these cannot include a defining doublet, since no current survives. In $`L`$ they contribute $`2t`$ vectors of Cartan charge $`\pm1`$, counting both signs. There are also the two root currents of charges $`\pm2`$. The full complementary-energy-zero condition rules out other roots at this degree.

Use the same restriction calculation first for $`X_0`$, then for $`X_0^{\langle s\rangle}`$. In either case the formal dimension at weight one is 24 plus six times the sum of squared Cartan charges at that weight. This is the weight-two modular residue for a norm-two Cartan current, derived in [current accounting](Icosahedral-boundary.md). In the second calculation the ordinary contribution counts $`L^s`$. The other labels contribute nothing at weight one. Indeed they come from the shifted twists and each restricts irreducibly to $`A`$, so its diagonal term already occurs in the original theory. At a half-turn the stabilizer of a chosen twist module is cyclic of order two, even though the rotation centralizer is larger. The other two half-turns interchange the two shifts. See the [restriction check](Review-rotation-counts.md). This part uses no upper bound on transverse energies.

The roots are negated by $`s`$. Each spin line matches exactly one of the two doublet eigenvalues $`i,-i`$ of a lift. Thus $`t`$ charged vectors survive. We obtain


```math
\dim L=24+6(8+2t),\qquad \dim L^s=24+6t .
```


Twice the second number minus the first gives the asserted trace. All unknown multiplicities cancel.

## Why minus 24 forces rank 24

Work on the compact real form. Split $`L`$ into the plus and minus spaces of the half-turn. Choose a maximal commuting subspace $`D`$ in the minus space. For generic $`x\in D`$, the kernel of $`[x,-]`$ there is exactly $`D`$. Indeed the commuting skew operators for $`D`$ diagonalize together over the complex numbers. Their common kernel in the minus space is $`D`$ by maximality.

Bracketing with $`x`$ sends minus to plus. Therefore


```math
24=\dim L^- -\dim L^+\le \dim D\le \operatorname{rank}L\le24.
```


The last inequality is the central charge budget. Orthonormal commuting currents give free bosons, each costing one unit. Their stress leaves a commuting complement of nonnegative charge by positivity. All currents are primary by adjunction against vacuum translation.

Every inequality is sharp. In particular each half-turn inverts a full Cartan. No two simple ideals can be exchanged, since such a pair contributes trace zero but costs positive rank. Apply the same trace inequality to the remaining summands. Every half-turn negates the center. Since half-turns generate $`A_5`$ and this group has no nontrivial sign character, the center vanishes. Each simple ideal is preserved by $`H`$, which acts by inner automorphisms since diagram groups are solvable.

The free Cartan stress exhausts the ambient stress, their difference having norm zero. Root currents are Cartan highest by grading and orthogonality. Their squared charge lengths are therefore two. The simple ideals are simply laced at level one. Each admits inner inversion of its Cartan, so minus identity belongs to its Weyl group. The remaining types are


```math
A_1,\qquad D_{2m},\qquad E_7,\qquad E_8 .
```

## Why a type must repeat

All components have the same Coxeter number. Here is a derivation using just the character already computed. The positive level-one currents generate the root lattice theory of their direct sum $`Q`$, by the usual integrable level-one realization in types $`A,D,E`$. It has full stress. Thus $`W`$ is a finite sum of lattice modules by regularity and finite grades. They fuse by addition on $`Q^*/Q`$.

The occurring labels form a subgroup, each occurring once. Indeed a nonzero pair of vectors has nonzero series in a simple VOA by associativity (the vectors killing a fixed nonzero second input form an ideal). Simplicity here follows from positivity, invariance and the unique vacuum. This proves closure. The vacuum label occurs once by its degree zero. Pair against a fixed nonzero copy of the inverse label. Two independent source copies would allow a nonzero linear combination with zero intertwiner into the vacuum copy, since the fusion line has dimension one. This proves multiplicity one.

The union of these cosets is an even lattice by integral grading. Its theta series divided by $`\eta^{24}`$ is the character of $`W`$. Invariance under inversion gives covolume one by Poisson summation. The roots are exactly the original roots, since each gives a current. The theta series weighted by any harmonic quadratic is a cusp form of weight fourteen, hence zero. Its root coefficient says that the sum of the rank-one tensors of the roots is scalar. Taking traces on each component gives the same number of roots per rank, which is its Coxeter number.

There is one more restriction. No simple ideal can have a nonzero vector fixed by $`H`$. In type $`D_r`$, the inner action lifts projectively on the defining $`2r`$-space. It is therefore an orthogonal representation of $`A_5`$ or its binary cover. A fixed-point-free action on the Lie algebra requires that its exterior square have no invariants. Every genuine spin irreducible of the binary group is symplectic, already giving an alternating invariant. Indeed the two doublets are symplectic and so are the third and fifth symmetric powers of the defining doublet. These exhaust the spin irreducibles by the binary character table. Thus the defining representation is an ordinary sum of distinct real irreducibles of dimensions $`1,3,3,4,5`$. A repetition would again give an alternating invariant. In particular $`2r\le16`$. See also [Lusztig §§1.9–1.10](https://arxiv.org/pdf/math/0202111#page=4) for the regular actions.

The Coxeter numbers for $`A_1,D_4,D_6,D_8,E_7,E_8`$ are respectively $`2,6,10,14,18,30`$, all different. Seven does not divide 24. Thus only


```math
A_1^{24},\quad D_4^6,\quad D_6^4,\quad D_8^3,\quad E_8^3
```


can remain. We need no information about lattice glue.

## How repetition gives a line

In type $`A_1`$ there are only two nontrivial rotation representations of $`H`$ in dimension three. Choose two disjoint pairs with matching actions within each pair. For each pair subtract the stress of the diagonal level-two current algebra from the sum of the two level-one stresses. This invariant real stress has charge $`2-3/2=1/2`$ by Sugawara. It generates the simple Ising model by unitarity. The two pairs commute, so their stresses give [perpendicular Ising vectors](Two-Ising-vectors.md) in the original theory. This recovers Moonshine.

For type $`D`$ we only need two components whose defining orthogonal spaces have a common irreducible summand. In fact we can obtain identical representations. The distinct-summand possibilities in dimensions eight, twelve and sixteen number at most four, three and one, respectively. This follows by adding subsets of $`1,3,3,4,5`$. There are more components than possibilities in every case.

Use the standard free-fermion realization of the two level-one orthogonal algebras. Each is the even part on its real defining space. One way to see the identification is to pair the $`2r`$ real fermions into $`r`$ complex fermions. Bosonization gives the integral lattice $`\mathbb Z^r`$, whose even part is precisely the $`D_r`$ lattice. The orthogonal group acts as expected on currents because those currents are the antisymmetric bilinears in the original real fermions. Match orthonormal bases $`\psi_j,\chi_j`$ in the two corresponding copies of any common real summand of dimension $`m`$. In the larger fermion space


```math
J=\frac{i}{\sqrt m}\sum_{j=1}^m :\!\psi_j\chi_j\!:
```


is a unit Heisenberg current, fixed by $`H`$. Indeed the double contraction gives one and the simple pole vanishes. The factor $`i`$ gives the Hermitian current convention. The current is odd in each block separately, so every even oscillator expression belongs to the original pair of level-one factors. It is invariant. In particular the real stress of $`J`$ and its nonzero weight-four oscillator primary occur in $`W^H`$ and hence in $`V`$. Their complementary energy for this **new** stress is zero. The ambient stress restricts to the usual grading on these fermion blocks, and the oscillator already accounts for their full weights. One can even see motion directly. There are at least two common summands, and the corresponding unit currents are orthogonal and commute. Squares of every real unit combination again survive both block parities and the rotations. The [even oscillator argument](Reason-geometry.md) recovers Moonshine.

The important point is that we can use the **square** of the missing current inside the theory. There is no assertion that the current itself belongs there.

## Why the same construction works in type $`E_8`$

Here we use one classification result. An action of $`A_5`$ on $`E_8`$ with no fixed Lie vector is regular in Lusztig's terminology. Containment in a proper Levi would leave its central torus fixed. [Lusztig, Theorem 4.5 and §4.6](https://arxiv.org/pdf/math/0202111#page=21), gives exactly one such homomorphism up to conjugacy, in characteristic zero as well. For compact actions the conjugator can be taken compact by polar decomposition. We exhibit this class in the full-rank $`D_8`$ subgroup. The roots have the same length, so its affine level is one.

On the sixteen-dimensional orthogonal space take


```math
1+3+3'+4+5 .
```


This lifts to $`\mathrm{Spin}(16)`$. A half-turn has eight negative directions, so either lift squares to one. Lift the generators of orders three and five to elements of their respective odd orders, then use their product inverse for the half-turn in the triangle presentation. Map into compact $`E_8`$. Its Lie algebra restricts to the exterior square plus one half-spin space, by the standard $`D_8`$ root description.

The exterior square has no invariant by the distinct-summand test. On either half-spin space the traces at orders two, three and five are $`0,-4,-2`$. To check them, a fixed plane makes the half-spin trace half the spin trace. The latter is the product of $`2\cos(\theta/2)`$ over the eight rotation planes, with the lift sign. At two there is a half-turn plane. At three there are five moving planes of angle $`2\pi/3`$. At five there are three each of angles $`2\pi/5,4\pi/5`$ up to signs, in either five-fold class. In both odd cases the direct half-angle lift has negative central sign on raising to that odd order, so change its sign. The invariant dimension is therefore


```math
(128-20\cdot4-24\cdot2)/60=0.
```


This gives the required regular action. Each $`E_8`$ component thus contains the indicated stable $`D_8`$ with the same orthogonal representation. Apply the two-block fermion argument. This finishes the proposed converse.

## What remains

The unresolved statement is now particularly short. Why must there be a real solution of $`e^2=2e`$ with $`(e,e)=1/2`$? A proper stress always exists. The specified length remains essential. This argument does not establish unrestricted Moonshine uniqueness.

The proof uses the genuine Lie bracket in the restored theory. The earlier local maximum argument (additional notebook, NoPeak.md) gives a separate route after that same step and serves as a check. Its extra maximum hypothesis, rotation multiplicities and root enumeration are unnecessary here.
