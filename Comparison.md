# Why one sector is enough

*An argument using the literature, with links to the parts checked here in Lean. The final Lean theorem is still conditional.*

## The idea without the machinery

Imagine two sets of multiplication tables. In both, a symmetry separates the entries into a part that stays still and several parts that move. We know how to match the stationary parts. How much more do we need to match before we can tell whether the tables describe the same object?

In this problem, **one moving part is enough**. Match how the stationary part acts on it. Repeated multiplication then reaches all the other parts. There is some freedom in the choice of scale, but the complex numbers let us remove it by taking a root. [The rigidity proof](VOAProof/FirstSector.lean) makes this precise.

This changes what we need from the papers on Moonshine. Their constructions can use different conventions for the other moving parts. We only need to find the first one.

The prettiest case uses a mirror. Two pieces we want to compare seem to live in different places. Add two extra directions, arrange the pieces on opposite sides of zero in one direction, then reflect. The reflection also moves the stationary part. Accounting for that motion is the key to getting the multiplication right.

## What this argument assumes

We use the classical cyclic orbifold and Moonshine theorems cited below, with the usual identifications of the Leech lattice theory and the Frenkel–Lepowsky–Meurman Moonshine theory. We explain how those results would finish the route under the [specific edge definition](VOAProof/Orbifolds.lean). Using the paper results with the concrete LeanVOA models requires a translation. In particular one must identify the lattice cocycle conventions, the inversion construction of Moonshine and the twisted fields. We treat those identifications and the classical extension theorems as **external mathematical inputs**. The [formal endpoint](VOAProof/GluingRoute.lean) displays its hypotheses.

Let $V$ be the source of an actual move, let $g$ generate its cyclic group of order $n$, and put $U=V^{\langle g\rangle}$. We only need the two cases where $V$ is Leech or Moonshine. Both have central charge 24. Write $Y$ for the proposed destination.

### The dictionary

Use the cyclic orbifold theory of [van Ekeren, Möller and Scheithauer, §§2, 4–5](https://arxiv.org/pdf/1507.08142). For uniqueness of each irreducible twist the [formal argument](Traces.md) now suffices. We still use the type formula, and Theorems 4.2 and 5.16 with the type-zero discussion following 5.16.

1. **Twists.** The move gives irreducible twisted fields with finite-dimensional weight spaces, lower truncation, vacuum, weight operator and twisted Jacobi. The [degree and translation identities](VOAProof/FractionalDegree.lean) recover the usual mode conventions. For a power of order $d$ dividing $n$, writing modes on the finer $1/n$ grid inserts zeros off the $1/d$ grid by phase support. The prescribed positive lowest weights supply positivity for the nontrivial twisted modules. The nontrivial untwisted eigenspaces have positive weights because the vacuum line is fixed.
2. **Type.** The first lowest weight belongs to $(1/n)\mathbb Z$. Thus the type $n^2h\bmod n$ is zero. Choose the standard labels $W_{i,j}$ for the simple $U$-modules, with fusion given by addition modulo $n$ and weight residue $ij/n$. Here $i$ labels the power twisting the fields. If the sign of fractional mode indices is reversed between conventions, use the inverse generator on the literature side. The fixed algebra and the cyclic subgroup are unchanged. The comparison allows either primitive eigenvalue.
3. **The first sector.** The integral part of the generator twist is exactly $W_{1,0}$, since $j/n$ is integral only for $j=0$ modulo $n$. The ordinary theory is $\bigoplus_j W_{0,j}$. The standard orbifold is $\bigoplus_i W_{i,0}$. In the latter the character multiplying the $i$th summand by $\zeta^i$ for a primitive $n$th root $\zeta$ fixes precisely $U$. Its first eigenspace is $W_{1,0}$.
4. **Comparison.** By the move rule, the first primitive eigenspace in $Y$ is this same integral module. The two theories therefore have compatible fixed algebras and a matching first sector. [Cyclic rigidity](VOAProof/GeneratorTest.lean) identifies $Y$ with the standard orbifold up to conformal isomorphism. Equivalently one can use just a nonzero intertwiner into a primitive eigenspace of a known theory. A map defined on the integral part extends linearly to the carrier by choosing a complement.

Only the comparison of moving parts uses the rule at $i=1$. Positivity above uses the hypotheses on every nontrivial power. It does not require an equivalence between the two definitions of an orbifold at every power. In particular it avoids assigning a canonical phase to every composite-power sector in an arbitrary proposed destination.

## The two sources

**From Leech.** Assume $Y$ has no currents. The induced lattice turn has no fixed direction. Lean proves that it has the same order as the lift, and that lifts of the same action are conjugate. The [energy argument](Energy/README.md) proves $h>1$ and $n(h-1)\in\mathbb Z$. These are exactly the positivity and anomaly conditions in the frame shape convention of [Carnahan, §2](https://arxiv.org/pdf/1707.02954). His Theorem 4.5 in the Leech-to-Moonshine direction supplies a lift whose orbifold is Moonshine. We are in the anomaly-free case, so the ordinary type-zero construction applies. The comparison above identifies $Y$. For the stronger sufficient input `FrameIdentifications` one can use the lift and reference twist supplied by that construction even for classes for which we have no edge in hand.

**From Moonshine, non-Fricke case.** The other direction of [Carnahan, Theorem 4.5](https://arxiv.org/pdf/1707.02954#page=10) gives Leech. Such a move restores currents and cannot be a new current-free successor. For the moves defined here, [the Fricke test](Temperature.md#when-does-a-move-return-to-leech) now proves this direction directly in Lean.

**From Moonshine, Fricke case.** [Paquette, Persson and Volpato, Theorem 1 and §7](https://arxiv.org/pdf/1701.05169#page=14) identify the orbifold with Moonshine. They describe the VOA argument there as a proof sketch. For a type-zero Fricke element the transformed McKay–Thompson series has leading exponent $-1/n$, as in their hypothesis. This uses monstrous moonshine and the relation between anomaly and level discussed by [Carnahan, §§3–4](https://arxiv.org/pdf/1707.02954). The scalar in the modular transformation of a twisted character cannot change that exponent. Since the character subtracts $24/24=1$ from weights, the lowest weight is $1-1/n$.

Here is a version of the reflection argument using two positive rank-one lattices. The second lets us carry out the whole reflection inside a single ordinary VOA. This is convenient in Lean.

## A reflection inside one algebra

Fix $m=4n-1$. Take the tensor product of $U$ with rank-one lattice theories whose generators have squared lengths $2n$ and $2nm$. A lattice of squared generator length $2d$ has module labels $p\bmod 2d$, with weight residue $p^2/(4d)$. Its momenta are indexed by the integers in that residue class. At each exact momentum there is one highest line for the Heisenberg modes.

Label tensor product modules by two lattice residues followed by the two orbifold residues. Take the subgroup generated by

$$A=(2,0,1,-1),\qquad B=(-1,m,0,1).$$

The total conformal weight of $xA+yB$ modulo one is represented by

$$
\frac{(2x-y)^2}{4n}+\frac{(my)^2}{4nm}+\frac{x(y-x)}n=y^2.
$$

So the subgroup is isotropic. The lattice factors are positive definite. The fixed algebra and the lattice theories have group-like fusion, and every nonvacuum simple has positive lowest weight. The tensor product has the same properties, with the product fusion group. Apply the isotropic extension theorem of [van Ekeren, Möller and Scheithauer, Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=10) to the sum over **distinct subgroup elements**. Call the resulting simple self-contragredient VOA $E$. Holomorphicity of $E$ is unnecessary.

Let $H,K$ be the lattice currents, normalized so that their zero modes read the two integer momenta. Inside $E$, take simultaneous highest vectors, meaning vectors killed by all strictly positive modes of $H,K$. At three exact charge pairs the remaining factors are

| Charges | Orbifold module | Role |
|---|---|---|
| $(0,0)$ | $W_{0,0}$ | Fixed algebra $U$ |
| $(-1,m)$ | $W_{0,1}$ | Ordinary primitive eigenspace |
| $(1,m)$ | $W_{1,0}$ | Integral generator twist |

To see uniqueness of the label, exact charges $(i-j,m(i+j))$ force $y\equiv i+j\pmod{2n}$ and then $x\equiv i\pmod n$. All three labels occur. [TwoCircles](VOAProof/TwoCircles.lean) checks the arithmetic. [IsotropicLabels](VOAProof/IsotropicLabels.lean) constructs the subgroup of the four residue groups, proves integrality for every choice of representatives and verifies the exact selection rule, including even orders. The tensor factors give the indicated $U$ actions on the highest spaces.

### Where the mirror comes from

The twisted ground state has residue $-1/n$, so it belongs to $W_{1,-1}$. Tensor it with momentum $(2,0)$ in the summand $A$. The first lattice factor contributes $1/n$. The resulting vector $e$ has weight one.

The opposite summand pairs nondegenerately with this one. Here are the details needed for the reflection.

- The nondegenerate invariant form of $E$ pairs opposite charges because current zero modes are skew for the form. It pairs equal weights. Choose a weight-one partner $f$ of charge $(-2,0)$ pairing nontrivially with $e$.
- The charge-zero weight-one space is exactly the span of $H,K$. Indeed, at this charge the remaining factor is $U$, whose weight-one space vanishes. The two single lattice oscillators account for the whole space.
- Hence $[e,f]$ lies in that plane. Invariance of the weight-one form gives $([e,f],K)=0$ and $([e,f],H)=2(e,f)\ne0$. The two lattice currents are orthogonal and have nonzero norms. Rescale $f$ to obtain $[e,f]=H$. Also $[H,e]=2e$ and $[H,f]=-2f$.
- Each current zero mode preserves every finite-dimensional weight space. The operators $e_0$ and $f_0$ move the first charge by $2$ and $-2$ respectively. Only finitely many charges occur at any fixed weight, so both operators are locally nilpotent.

Lean derives these steps from the individual spaces. [ChargedEnergy](VOAProof/ChargedEnergy.lean) computes the ambient energy by normal ordering. On a highest vector of charges $p,q$, the two quadratic terms contribute $p^2/(4n)+q^2/(4nm)$. [OppositePartner](VOAProof/OppositePartner.lean) decomposes a witness to nondegeneracy into charge vectors and proves that a nonzero pairing selects the opposite charge. [NeutralPlane](VOAProof/NeutralPlane.lean) subtracts the two components measured by second poles. Any remainder would be a neutral highest current, hence a weight-one state of $U$. There are none. [OppositeCurrents](VOAProof/OppositeCurrents.lean) normalizes the pair and proves local nilpotence.

The current zero modes are derivations and kill the conformal vector. Consequently the following product of finite exponentials is an automorphism of $E$.

$$w=\exp(e_0)\exp(-f_0)\exp(e_0).$$

[CurrentReflection](VOAProof/CurrentReflection.lean) computes $wH=-H$ and $wK=K$. Therefore $w$ exchanges the two nonzero rows of the table and preserves the zero row. It preserves the conformal vector of $U$, obtained by subtracting the two quadratic lattice conformal vectors from that of $E$. Each subtracted term is unchanged. Write $\alpha$ for the resulting conformal automorphism of $U$.

The restriction $q$ of $w$ from the last row to the middle row satisfies

$$q(u_j v)=\alpha(u)_j q(v).$$

This is exactly the desired comparison if we embed the fixed algebra in Moonshine by first applying $\alpha$. [ChargeReflection](VOAProof/ChargeReflection.lean) proves the change of fixed coordinates and [ReflectedSector](VOAProof/ReflectedSector.lean) constructs the intertwiner from the three spaces. In fact [ChargeSymmetry](VOAProof/ChargeSymmetry.lean) exchanges all pairs of indices $i,j$ at once by reversing their difference and fixing their sum.

There is now a [proof that this change of coordinates is essential](Branches.md). The symmetry on the fixed algebra cannot be the restriction of an automorphism of the original theory. This holds for every successful instance of the reflection construction.

[FrickeExtension](VOAProof/FrickeExtension.lean) puts the steps together. Its conclusion is a bijection preserving the conformal vector and every product between the proposed destination and the original theory. Its input includes the Fricke weight, an ambient strongly rational algebra with two commuting orthogonal currents and a charge decomposition, the fixed algebra as the neutral highest space, and the individual charged copies with their specified actions. The proof constructs the reflecting currents and the comparison. The existence of that ambient algebra with those copies remains an input.

### Constructing the ambient algebra

There is a second formal route through this argument. [How to make the multiplications agree](Gluing.md) proves the scalar normalization theorem directly on the two-circle subgroup. Starting with the individual projective fields, their compatibility laws and the specified summands, Lean constructs $E$, proves locality and carries out the reflection. For this version it suffices to supply an opposite state with nonzero second pole. Strong rationality of $E$ drops out entirely.

## Returning to the route

With the cited orbifold results and model identifications, every current-free step from Leech leads to Moonshine, and every current-free step from Moonshine stays there. Now follow any successful route from three copies of $E_8$. The [forced passage theorem](VOAProof/CanonicalRoute.lean) puts Leech at its last stage with currents. Induction over the remaining steps gives Moonshine at the end. This reasoning only concerns the stated routes. It makes no classification claim about unrelated holomorphic theories with no currents.

### The Lean boundary

[OneTurn](VOAProof/OneTurn.lean) exposes the outstanding inputs. On the Leech side we need the first-sector identifications supplied on paper by Carnahan. On the Moonshine side we need one reference model per realized symmetry outside the sign class. A Leech placement handles the non-Fricke direction. The auxiliary extension above handles the Fricke direction. [Uniqueness of the twisted module](Traces.md) is now checked in Lean for every source in the graph.

Lean does **not** yet construct these reference models in general. The [gluing theorem](VOAProof/GluingRoute.lean) constructs the extension once the projective fields are given. The [weight theorem](VOAProof/NoZero.lean) now supplies the Fricke weight whenever the first twist has no current. The [Fricke test](VOAProof/FrickeLaw.lean) proves that return to Leech is equivalent to failure of the Fricke equation. We still need the compatible fields and specified summands in the reflection argument. The identification with the named rational Monster additionally uses the separate [group bridge](VOAProof/WithCFSG.lean). See the [verification status](README.md#what-still-needs-proof) before quoting any result as machine checked.
