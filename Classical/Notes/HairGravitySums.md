# A finite delay from geometry

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Physical interpretation](HairWhy.md) · Why arbitrary chains of small pieces remain insufficient (additional notebook, HairJoined.md)

Private argument with an independent check (additional notebook, HairGenusAudit.md). It still needs human review. I get an exact result from cutting, sewing and varying the boundary geometry. I have no derivation of unlimited first-band blindness from a bulk path integral.

**Proposed theorem.** Keep the hypotheses and experiment of [the first-band question](HairQuestion.md). Every candidate obeys these bounds, including arbitrary permutations after the disjoint exchanges.

| Input levels | Auxiliary circles guaranteed blind | Minimum auxiliaries for a witness, if one exists |
|---|---:|---:|
| Two | Up to 33 | 35 |
| Two through five | Up to 31 | 33 |

The last column uses the even total number of circles. I do not know whether either lower bound can be attained. By [the level-six calculation](HairThreshold.md), imposing any fixed positive cap of at most 31 auxiliaries at every level gives the *same* first failure, six, for every candidate. Thus even an exact check of all these experiments with 32 total circles leaves all candidates. No classification or existence of another candidate enters the lower bound.

The proof through genus fourteen uses ordinary pencils and repeated leading coefficients. It already gives blindness with 27 auxiliaries. The improvement uses a specific published genus-fifteen pencil and, for the last two auxiliaries at level two, a small but strict degree inequality. These are mathematical deductions for review, conditional on the stated boundary theory and replica prescription. There is no independent bulk selection axiom here.

## Two insertions suffice

Use the chiral theory. Its vacuum conformal block is a line at every genus. On a genus $`g`$ curve with two points in fixed local coordinates consider the two-leg amplitude with external states of weight at most five. The assertion needed is that, in the decomposition into Virasoro towers, this amplitude pairs only matching towers and uses the same descendant matrix in every copy of a given tower. Convert one insertion to an outgoing leg with the invariant pairing. In an orthonormal real primary basis the statement becomes identity on the primary multiplicity space, with no mixing of different primary weights.

Here is why this covers all the experiments. Each normalized two-sheet semicircle matrix comes from one four-punctured sphere with specified local coordinates. A trace or permutation sews labels in pairs. Selecting a complete shell on a seam means taking the coefficient of its sewing parameter at that weight, stripping universal vacuum powers. This uses the full sum over the orthonormal basis, including descendants. Incoming and outgoing charts implement contragredient sewing. Signs or inversions from converting a radial bra to an invariant bilinear pairing belong to those chart conventions. They preserve Virasoro towers and are independent of multiplicity labels.

Work with small *independent* parameters before extracting coefficients. This avoids any claim that a sewn surface is smooth at zero cylinder length. The local sewing theorem applies in families with several nodes. The chosen conformal block trivialization and common anomaly factors cannot affect an identity of **zero** amplitudes. In particular a vanishing block for the two external labels is zero coefficient by coefficient in the sewing frame, which is a frame independent of those labels. The plane blocks at the individual vertices can be normalized to vacuum one.

Disconnected pieces supply scalars. If the component containing the two free ends has $`m`$ four-punctured spheres, it has $`2m-1`$ internal seams and genus $`(2m-1)-m+1=m`$. Both free ends are on that component since all vertices have even valence. Consequently $`n`$ disjoint exchanges require genus at most $`n`$ for the open matrix. An identity for the amplitude on the entire pointed moduli space includes this particular sewing.

On a fixed shell the compressed Virasoro words supply every descendant matrix separately in each tower type, as in [the threshold argument](HairThreshold.md). Thus the chiral matrix belongs to the stress algebra. The tensor with its conjugate, its Hermitian part and the normalization for independent uniform auxiliaries give the claimed doubled statement. The reasoning permits entangled inputs and comparisons across charges.

## The quantity forced to vanish

Work on the compactified stack of stable two-pointed curves. Write $`\lambda`$ for the Hodge class and $`\psi_i`$ for the two cotangent classes. Use additive notation for line bundles. Choose real homogeneous primary states $`u,v`$ of weights $`j,k\le5`$, allowing the vacuum. Take either

* a pair of different weights,
* an orthogonal pair of the same weight, or
* the difference of the two diagonal evaluations for two unit primaries of the same weight.

Call any of these tests $`F`$. Their sphere values vanish by the invariant pairing. I claim that $`F`$ vanishes everywhere through genus sixteen, and through seventeen for the first band.

Three facts about the bundle and the boundary are essential.

1. A primary evaluation is a regular section of
   

```math
12\lambda+j\psi_1+k\psi_2.
```


   Indeed the two modules at the markings are the VOA itself. Propagation of vacua identifies their coinvariant line with the vacuum line, which is $`\lambda^{\otimes c/2}`$ in multiplicative notation. This is the compactified line in the sewing convention with powers $`q^h`$, so there is no extra $`-c/24`$ in the degree. A primary transforms by the leading coordinate derivative alone. Equivalently its insertion gives a map from the corresponding tangent powers to the coinvariant line. This explains the positive cotangent signs. Use [Damiolini, Gibney and Tarasca on coordinates and the Atiyah algebra](https://arxiv.org/abs/1901.06981), their [factorization theorem](https://arxiv.org/abs/1909.04683) and [Carpi and Codogni, §§5–8](https://arxiv.org/pdf/2605.26972#page=43) on vacuum normalization for holomorphic VOAs. For degree calculations the rational first Chern class suffices and is given directly in [Damiolini, Gibney and Tarasca, §5.1](https://arxiv.org/pdf/1910.01658#page=12). At genus one one can keep one vacuum marking when forgetting points.
2. At a generic irreducible node away from the marks, sewing in a regular frame has constant coefficient given by inserting two more vacua on the normalization. By propagation this is the same test one genus lower. It vanishes by induction. The coefficient of $`q`$ is a sum over $`V_1=0`$. Thus $`F`$ vanishes to order at least two on $`\delta_{\rm irr}`$. In genus one the normalization step is just the sphere with two additional vacuum insertions. These local statements give divisor vanishing. They do not require uniform convergence up to all deeper strata.
3. Vanishing with primaries everywhere gives the corresponding identities for arbitrary descendants on smooth pointed curves. One way to see this is to use the conformal-block connection before forgetting local coordinates. The positive modes act on coordinate jets. The negative modes act by infinitesimal changes of the sewn disk or of the pointed curve, including moving the point for $`L_{-1}`$. More explicitly, in Virasoro uniformization one may take a Laurent vector field at just one marked point and zero at the other. On the coordinate bundle it lifts the corresponding change of gluing. The Atiyah action on the class of a constant insertion is the class of the corresponding Virasoro mode acting there, up to sign convention and a scalar central term from the lift. Apply this action to the identically zero class, taking the same lift for both terms of a diagonal difference. The scalar term drops out. Iterate on the coordinate bundle. This argument uses vanishing as a section in families, where moduli derivatives are available. A vanishing value at a single complex structure would be insufficient. Equivalently these are the local stress Ward variations of zero. See the [coordinate-uniformization and localization construction, especially (32)–(34)](https://arxiv.org/pdf/1901.06981). The conclusion on smooth curves suffices by sewing and continuation.

It remains to rule out the primary section after subtracting $`2\delta_{\rm irr}`$. For this use moving pencils.

## A numerical test on pointed curves

Take a Lefschetz pencil on a smooth complex surface $`S`$ with smooth general member $`C`$ of genus $`g`$. Suppose all singular members have one ordinary node and are irreducible. Mark two distinct simple base points. Blowing up all $`C^2`$ base points gives disjoint sections of square $`-1`$, so both $`\psi`$ degrees are one. The standard Euler characteristic formulas give


```math
\deg\lambda=\chi(\mathcal O_S)+g-1,\qquad
 \deg\delta_{\rm irr}=e(S)+C^2+4(g-1).
```


The first follows by relative duality and taking the Euler characteristic over the pencil line. The second counts singular fibers by topological Euler characteristic. In the table the last column is the available margin $`2\deg\delta_{\rm irr}-12\deg\lambda`$.

| Genus | Surface and system | $`C^2`$ | $`\deg\lambda`$ | $`\deg\delta_{\rm irr}`$ | Margin |
|---|---|---:|---:|---:|---:|
| 1 | Plane cubics | 9 | 1 | 12 | 12 |
| 2 | Bidegree $`(2,3)`$ on the quadric | 12 | 2 | 20 | 16 |
| 3 to 9 and 11 | Primitive K3 sections | $`2g-2`$ | $`g+1`$ | $`6g+18`$ | 24 |

In every row $`j+k\le10`$ is strictly below the margin. A section after subtracting $`2\delta_{\rm irr}`$ restricts to a line bundle of negative degree. If the pencils sweep a dense subset of the pointed space, this proves the induction. In particular this computation includes a strict genus-one check even at $`(5,5)`$. At total primary weight twelve the genus-one argument stops. There is room for the weight-six distinction already with one exchange.

### Why these pencils move with both marks

The systems used here are very ample. A general pencil is Lefschetz over the complex numbers. Reducible members have codimension at least two. For cubics and bidegree $`(2,3)`$ this follows by counting parameters of the possible decompositions. On a Picard-rank-one K3 with primitive polarization there is no decomposition. The missing genus ten will follow by taking a leading coefficient.

Every general elliptic curve has a smooth plane cubic model. A genus-two curve has the quadric model by its degree-two pencil together with a general degree-three pencil. The resulting map is birational by the coprime degrees, and the image has arithmetic genus two, hence is smooth. General curves of genera three through nine and eleven occur on primitively polarized K3s. In the required dominance statement one can use very general rank-one surfaces, whose polarizations here are very ample. For this range see [Farkas and Popa, §2](https://arxiv.org/pdf/math/0305112#page=5) and [Barros, §2](https://arxiv.org/pdf/1705.05290).

For clarity, generality of the two base points follows by incidence. On a fixed smooth member $`C`$, choose two distinct points $`x,y`$. Sections cutting out a second member through $`x,y`$, modulo the defining equation of $`C`$, form a vector space of constant dimension by very ampleness. The resulting projective bundle over the complement of the diagonal is irreducible. For general $`C`$ it contains the nonempty open set of Lefschetz pencils with transverse base locus and irreducible singular members, by first taking such a pencil and two of its base points. This open set projects densely to the pairs. Thus the moving-pencil calculation tests a dense set of two-pointed curves.

### Taking the first nonzero coefficient at an irreducible node

One can use a pencil in lower genus even when no convenient pencil is known at the genus in question. Suppose the test is nonzero for the first time in genus $`g`$. Its **actual** order $`m`$ along the irreducible nodal divisor is finite and at least two. Normalize one such node and order its two branches. The coefficient at order $`m`$ gives a nonzero regular section on the space with genus one lower and two extra markings. It has exactly the previous Hodge and marked weights and two further cotangent powers $`m,m`$.

Here are the details at the compactification, important when markings collide. Use the clutching map gluing the last two marked points. On an étale chart with smoothing variable $`q`$ for that chosen node, divide by $`q^m`$ and restrict to $`q=0`$. One divides only by the chosen local branch. Its conormal line is the product of the two branch cotangents by the local plumbing equation. The Hodge determinant pulls back unchanged in degree, since normalization adds a trivial residue line once the branches are ordered. Existing cotangent lines pull back unchanged. The construction extends across curves with extra nodes, using the distinguished node and the ordinary normal crossings charts on the stack. Equivalently take the leading normal jet of the section along this unramified clutching map. There are no poles on collision divisors in the stable compactification.

At a generic second irreducible node with smoothing variable $`r`$, both local branches map to the original irreducible boundary. The section was divisible by $`q^m r^m`$. The new section therefore still vanishes to order at least $`m`$ there. Repeat, always taking the *actual* next order, which can only increase. After $`b`$ repetitions there are $`2+2b`$ marks and new weights $`m_i,m_i`$ with


```math
2\le m_1\le\cdots\le m_b=M.
```


The resulting nonzero section vanishes to order at least $`M`$ along the irreducible nodal boundary.

For a general primitive genus-$`a`$ K3 pencil in the table one can mark up to $`a-1`$ general points. On its smooth member $`C`$ the second hyperplane cuts a canonical divisor, and all canonical sections come from ambient hyperplanes. Up to $`a-1`$ general points impose independent conditions. For the incidence argument above one now works over this open set of independent tuples. It contains a tuple on a good pencil because the reduced canonical divisor spans its hyperplane (only its defining differential vanishes along the whole divisor), so one can pick an independent subset. All marked cotangent degrees remain one.

* A first failure in genus ten would give a section on genus nine with four marks. The degree after subtracting the guaranteed boundary is at most $`120+10+2M-72M<0`$.
* A first failure in genus twelve, thirteen or fourteen would give a section in genus eleven with at most eight marks. The corresponding upper bound is $`144+10+6M-84M<0`$.

This proves the claim through fourteen. It explains the gap at ten in the first table.

### A different surface for genera fifteen through seventeen

Use the following more substantial pencil theorem only for this extension. Through a general two-pointed genus-fifteen curve $`(C,x,y)`$ one can take a pencil on a smooth complete intersection $`S`$ of four quadrics in $`\mathbb P^6`$, with $`x,y`$ marked base points. Write $`H=K_S`$ for the hyperplane class. The intersections and pencil degrees needed are


```math
H^2=16,\qquad H C=19,\qquad C^2=9,
 \qquad \deg\lambda=22,\qquad \deg\delta_{\rm irr}=145,\qquad
 \deg\psi_x=\deg\psi_y=1.
```


See [Farkas and Verra, Theorem 3 and Propositions 8–10](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf) and [Agostini and Barros, Lemma 4.6 and (6.1)](https://arxiv.org/pdf/2008.12826#page=21). In particular one needs the nodal pencil with **no separating nodes**, so the displayed total nodal degree counts irreducible-boundary intersections. The proof of Farkas–Verra Proposition 9 uses the 2-connectedness of members of the ample system on the surface. Merely knowing uniruledness or avoiding elliptic tails would be insufficient. The numbers can be checked from $`\chi(\mathcal O_S)=8`$, $`e(S)=80`$ and the nine simple base points.

This already rules out a first failure in genus fifteen, since $`264+10-290<0`$. For a first failure in genus sixteen or seventeen take respectively one or two leading coefficients as above. Test the result on this same pencil, keeping both original markings fixed as base sections and adding $`s=2`$ or $`4`$ moving markings.

**Cost of the extra marks.** Take $`s`$ independent general smooth curves in one sufficiently very ample system $`D`$ on $`S`$. Each avoids the base points and nodes and maps to the pencil line with degree $`d=D C`$. Take the normalized fiber product to order the choices, stabilizing the sections at collisions. Divide degrees by $`d^s`$. The original Hodge, irreducible-boundary and two cotangent degrees are unchanged. Each moving cotangent degree becomes


```math
w_s(D)=2+\frac{H D}{d}+(s-1)\frac{D^2}{d^2}.
```


Indeed on the blown-up surface the relative canonical class has degree $`HD+2d`$ on the multisection. Base change over smooth fibers needs no additional correction, even at ramification points. Take the multisections unramified over the singular fibers. Each pair of curves meets in $`D^2`$ points. At a transverse collision we blow up once to separate them, adding one to both cotangent degrees, with $`d^{s-2}`$ choices of the other points. The bubble has a separating node. General choices avoid branching at the collisions, triple coincidences and singular fibers there. This is the multiple-section calculation of [Agostini and Barros, §2](https://arxiv.org/pdf/2008.12826#page=6).

Even a disconnected fiber product suffices for this negative total degree test. Choose a general $`(C,x,y)`$ where the proposed nonzero section is generically nonzero as the other marks vary on $`C`$. Choose the curves generally enough that **every** tuple they cut on this fiber lies in that nonvanishing open set. This is possible by incidence, since passing through specified points imposes one independent linear condition on each separately chosen curve, and the excluded tuples have positive codimension. Each curve component of the finite cover dominates the pencil line. Thus the section after subtracting the guaranteed boundary would be nonzero on every component. Its total degree would be nonnegative.

For genus sixteen take large multiples of $`H`$. Then $`w_2=2+16/19+16/361<3`$. A first failure gives the impossible degree bound


```math
264+10+2M w_2-145M<0.
```


This finishes the bound through genus sixteen for all levels through five.

**The first band in genus seventeen.** Here $`j+k\le4`$. A small improvement in the moving curves matters. Take very ample classes approaching the ray of


```math
D_0=4H-C.
```


For a check that this is possible, $`D_0`$ is nef. If $`R`$ is an integral curve and $`a=H R,\ b=C R`$, Hodge index on $`H^\perp`$ and adjunction $`R^2\ge-a-2`$ give


```math
b\le\frac{19a}{16}+
 \sqrt{\left(\frac{361}{16}-9\right)
       \left(\frac{a^2}{16}+a+2\right)}.
```


This gives $`b\le4a`$ for $`a\ge4`$ by squaring and also at $`a=3`$ by integrality. A line or integral conic cuts an effective divisor of degree $`b`$ on $`C`$. Hyperplanes containing its span leave at least five or four independent sections, respectively, of the degree $`19-b`$ residual system on the nondegenerate $`C`$. The Brill–Noether bound on a general genus-fifteen curve gives $`b\le3`$ or $`b\le4`$, respectively. Thus $`D_0`$ has nonnegative intersection with every curve. Alternatively, projective normality of $`C`$ as in Farkas–Verra and $`H^1(C,\mathcal O_C(2))=0`$ give 4-regularity of its ideal, so the quotient $`\mathcal O_S(4H-C)`$ after twisting is generated. Add a small positive rational multiple of $`H`$ and take sufficiently divisible multiples.

Now $`H D_0=45,\ C D_0=67,\ D_0^2=113`$. At the limiting ray


```math
w_4=2+\frac{45}{67}+\frac{339}{4489}
     =2.7471597\ldots <\frac{11}{4}.
```


The bound for the normalized degree is $`264+4+4M w_4-145M`$. It decreases with $`M`$ and at $`M=2`$ is exactly $`-102/4489`$. This is strictly negative, so it remains negative for suitably close very ample rays. For example the ample class $`100D_0+H`$ still works, before taking a very ample multiple. The calculation uses the collision correction for **all three** other moving markings. Dropping it would artificially enlarge the margin. This completes the proposed finite theorem.

## Independent checks and the precise obstruction

At the first band there is a second way to pose the entire question to a theory of closed vacuum amplitudes. Let $`A`$ be a connected chiral contraction before auxiliary factors, $`t`$ the unit stress state and $`d=196883`$. Its squared Hilbert–Schmidt distance to the stress algebra is


```math
D(A)=\operatorname{Tr}(A^\dagger A)
     -|A_{tt}|^2-\frac{|\operatorname{Tr}A-A_{tt}|^2}{d}\ \ge 0.
```


This is orthogonal projection onto the two orthogonal projectors of squared norms $`1,d`$. It detects the off-diagonal blocks too. The contraction with its reflected conjugate joins two genus-$`m`$ pieces by **two** seams. Its norm is a closed coefficient in genus $`2m+1`$. This can be computed by chiral sewing in the real form, conjugating the reflected charts and using the adjoint pairing. The trace is a one-seam closure in genus $`m+1`$. The stress entry uses two vacuum descendants in genus $`m`$, obtainable by stress variations. For one pair these genera are three, two and one. This explains why low-genus closed universality already suggests blindness. For an independent low-genus comparison see [Gaberdiel and Volpato](https://arxiv.org/abs/0903.4107) and the more general sewing and slope argument of [Carpi and Codogni, Corollary 9.1](https://arxiv.org/pdf/2605.26972#page=48).

Vanishing of $`D`$ for every contraction is equivalent to the unrestricted first-band law under the invariant-span argument of [the question](HairQuestion.md). For a *single* contraction a positive value need not by itself detect a difference in the particular doubled real readout. A nonscalar primary compression does suffice. No chiral measurement is being assumed.

For the unrestricted conclusion we would need another way to force vanishing, beginning in genus eighteen at level two or genus seventeen for the full band through five. At a first failure one has a specific section of


```math
12\lambda+j\psi_1+k\psi_2-2\delta_{\rm irr}.
```


For the first band one only needs the vacuum/primary and two-primary tests, of total primary weights two and four. For exclusion of splitting by the invariant-span theorem just the two-primary traceless tests suffice. Existence of abstract sections would leave their realization by sewing and their detection at the specified semicircle values open. This is a much narrower target than full uniqueness of closed vacuum partition functions. One must also distinguish fixed weight from asymptotic slopes. The [Bakker–Grushevsky preprint](https://arxiv.org/abs/2612.02343) reports slopes tending to zero, obstructing a uniform all-weight slope argument. It supplies no counterexample in this fixed weight and no alternative VOA.

## What bulk proposals would have to do

**Solid tori and their modular images.** [Witten's proposal](https://arxiv.org/abs/0706.3359) motivates the chiral spectrum. With the gap, holomorphic modularity gives the normalized genus-one function $`J`$ already. That determines dimensions. It has no free primary indices and gives no identity between the two different closed sewings in $`D`$. The real Einstein saddle sum of [Maloney and Witten](https://arxiv.org/abs/0712.0155) even has problems as a Hilbert-space trace. One cannot use that sum as an established exact definition of this particular doubled holomorphic theory.

**One boundary and topology sums.** The closed double above has one *connected* boundary surface. A bulk with no propagating matter can still fill it in different ways. A vacuum Virasoro block in a channel where cycles contract does not impose a vacuum projection on all cycles related by a change of channel. [Yin's handlebody proposal](https://arxiv.org/abs/0710.2129) and [analysis of other instantons](https://arxiv.org/abs/0711.2803) illustrate the distinction. An exact proof from this direction would need the weighted sum including other fillings, its definition or regularization, and control of the particular nonvacuum sewing coefficients. The shell at $`h=2`$ is already above the vacuum polar term $`q^{-1}`$ in cylinder normalization.

**Dispersion and the option of setting cusp contributions to zero.** There is a concrete falsification of the unrestricted version. In [the level-six calculation](HairSameEnergy.md) the chiral difference, summed with $`q^{n-1}`$ and with the elementary coordinate factors stripped, is $`C\Delta(\tau)`$ with $`C\ne0`$. It has no polar or constant term. The weight-twelve Petersson norm


```math
\int_{\mathcal F} |\Delta(\tau)|^2 y^{12}\,\frac{dx\,dy}{y^2}
```


is finite and positive by exponential decay. Thus a genuine response can be precisely a normalizable holomorphic cusp contribution, fixed here by nonvacuum multiplication. Discarding all such responses would change Moonshine itself. This example concerns the ordinary Petersson measure on the modular curve. Normalizability in a proposed physical bulk norm needs a separate definition.

A dispersion calculation can use more than polar data. For example [Carmi and Caron-Huot](https://arxiv.org/abs/1910.12123) use absorptive data for sphere four-point functions. A bulk proposal here would need the relevant data on pointed surfaces, an estimate controlling subtractions or other homogeneous solutions, and compatibility with sewing in other channels. Neither the sphere formula nor [spectral analysis of scalar torus partition functions](https://arxiv.org/abs/2107.10744) supplies that theorem. Simply choosing the solution orthogonal to all allowed homogeneous additions prescribes an answer once one has fixed sources, a norm and a space of additions. For the first-band test one would need an independent reason for that choice exactly there, while retaining the nonzero cusp response at six. I found none. The pointed degree argument avoids such a prescription in its finite range by proving vanishing directly.

**Factorization.** In a fixed boundary theory partition functions multiply on disjoint unions. The two-seam norm probes a connected surface and the shared internal state sum. Replacing it by the square of a one-seam answer is the extra equality under examination. Even if all disconnected bulk wormholes cancel in a fixed theory, that observation leaves the connected coefficient free of this particular argument. The distinction between a fixed theory and an average is discussed by [Marolf and Maxfield](https://arxiv.org/abs/2002.08950). For a toy warning, conjugate a nonzero traceless matrix $`X`$ by a Haar unitary. Its mean vanishes and its mean squared norm is still $`\operatorname{Tr}(X^\dagger X)`$. A proved zero average of the **nonnegative distance itself** would be useful, giving almost-sure blindness for a positive measure and all countably many tests. No such measure or calculation selecting the theories in question was found.

**Nonperturbative accuracy.** Even exact scalarity in a perturbative expansion about a family of geometries would allow a traceless term $`e^{-a/G}X`$, $`a>0`$, with positive distance $`e^{-2a/G}\|X\|^2`$. This illustrates an inference error, without asserting such a correction is consistent with sewing. At fixed $`c=24`$ there is no adjustable semiclassical parameter in the boundary question. The pointed proof rules out even exponentially small terms of the tested kind within its genus range, in every exact completion satisfying those boundary axioms.

**No other fields.** Interpreted as absence of local bulk matter, this leaves global topology, the black-hole state space and its sewing couplings unspecified. Interpreted as allowing only the vacuum Virasoro family on *every* cut, it would already erase the required weight-two primary states. Interpreted as exact blindness of every invariant one-input observable at every energy, it is falsified inside the candidate class by the level-six calculation. A symmetry could enforce the restricted result, but the distinction between gauge symmetry and global symmetry in gravity (see [Harlow and Ooguri](https://arxiv.org/abs/1810.05338)) supplies no particular irreducible action on these multiplicities.

The finite result is therefore a boundary consistency argument available to any proposed exact dual. The additional step that would single out Moonshine remains open.
