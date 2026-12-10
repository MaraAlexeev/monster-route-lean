# Can real gravity measurements recover the chiral answer?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Yes, conditional on the sewing and gravity dictionary below.** One real parameter per even genus suffices. Every closed surface in the family is the reflection double of a preparation with **one outgoing circle**. A single suitably smeared stress expectation on a small arc of that circle, for each parameter value, suffices to compare two theories. The smearing is computable from the surface alone. There is no unknown state or need to observe interference between different topologies.

Allowing more shapes, the ordinary **mean total energy** alone suffices by induction from the torus.

This is an exact uniqueness test. I have no gravitational prediction for its value. I also find a way around the apparent phase ambiguity even for the complex comparison in [the one-sided reconstruction](HairComplexCheck.md), if the doubled product is given. I take that private algebraic result as an input.

## What must be supplied

Use a single factorized boundary theory and its conjugate with unitary reflection sewing. Assume the Euclidean preparations with analytic collars exist in the Hilbert-space sense. Compare partition functions for the **same** metrics, conformal anomaly convention and local counterterms. Work in a common vacuum sewing frame with cylinder vacuum powers removed, sphere vacuum one and leading all-vacuum term one. The doubled answer there is


```math
|F_g(x,q)|^2.
```


Here $`F_g`$ is the holomorphic series of [Carpi and Codogni, Definition 3.2](https://arxiv.org/pdf/2605.26972v1#page=17). Their [Theorem 7.3](https://arxiv.org/pdf/2605.26972v1#page=43) addresses convergence and the theory-independent frame change at fixed central charge under their hypotheses. Identifying a particular gravitational measure with the physical norm in this convention is additional. For a comparison the common scalar factors cancel. A shape-dependent unknown factor peculiar to one theory would spoil the argument.

## A one-parameter family with one reflection circle

For closed genus $`G=2k`$, put $`2G`$ distinct points on the real line in consecutive groups of four ordered


```math
w_1,w_2,z_1,z_2,\quad w_3,w_4,z_3,z_4,\quad\ldots .
```


One can read this in decreasing positive coordinate order. Use translated local charts at each point. Join $`w_i`$ to $`z_i`$ by $`uv=q_i<0`$. Complex conjugation extends over each neck. The negative sign in these coordinates joins upper half to upper half since $`v=q_i/u`$. On the upper half this attaches an orientable band. The first attachment of each group splits the boundary. The interleaved second attachment rejoins its two components. Thus the upper half has genus $`k`$ and one boundary. Reflection gives a positive squared norm whenever ordinary reflection sewing applies. The separating circle has an analytic collar. Choose its angular frame in advance and use it in both theories.

Write $`x_j`$ for the ordered list of points. Fix separated positions $`x_j^0`$ and positive rates $`a_i,b_j`$ linearly independent over the rationals. For example take square roots of distinct primes. Use only the smooth surfaces given for large real $`L`$ by


```math
q_i=-e^{-a_iL},\qquad x_j=x_j^0+e^{-b_jL}.
```


Near this nodal limit take the convergent Taylor series in $`q`$ and $`x-x^0`$. Every monomial on the curve is a known sign times $`e^{-\lambda L}`$. All rates $`\lambda`$ are distinct and locally finite. Any nonzero series has a slowest nonzero term. Multiplying by its inverse exponential and taking $`L\to\infty`$ detects that coefficient, by absolute convergence at one earlier $`L`$. Thus equality along this ray, even on any unbounded sequence, determines the **whole germ**. This argument applies to holomorphic series or real analytic series in these **real** coordinates. It would fail for unrestricted smooth functions. It does not follow just from using a one-dimensional curve in a many-dimensional space.

In a compatible real form all the sewing coefficients are real at real positions. The invariant form need not be positive in those coordinates for the Casimir sums to be real. Near the vacuum corner $`F_G`$ is the positive square root. Thus one recovers, in particular, the coefficient of $`\prod q_i^2`$ in the chiral series. Its values in an open real chamber determine the rational sphere function by continuation. This includes the ordered Laurent expansions required by [the algebraic argument](HairComplexCheck.md). Odd genera follow by putting one sewing parameter to zero and using propagation of the vacuum. The genus-one series gives the graded dimensions. No independent use of the algebra of higher weights is needed here.

I claim sufficiency, without a minimality or finite-precision claim. Rationally independent rates can be very hard to separate. A generic fixed finite accuracy, a leading saddle, or an equal-rate scan at fixed positions does not give this argument.

## One normalized measurement instead of absolute norms

Suppose the ordinary stress Ward identity holds for the exact doubled theory. At the gluing circle, the expectation of each cylinder stress component in the **normalized** one-circle preparation gives the corresponding normalized insertion on its closed reflection double. The difference between the two theories' chiral one-point functions on that surface is a holomorphic quadratic differential $`Q`$. Their central charges agree, so the projective connection and common metric terms cancel. The other component gives an antiholomorphic differential. There are no insertions producing poles. Equality on any open arc would thus suffice for equality everywhere. Compare the [Virasoro action on families](https://arxiv.org/abs/1901.06981) and the [higher-genus Ward formulas](https://arxiv.org/pdf/2503.05553#page=13).

In fact one real linear measurement suffices at each $`L`$. For the known change of complex structure along the ray the Ward identity expresses


```math
\partial_L\log(Z_W/Z_M)
```


as a known linear functional of these two differences, pairing with the deformation and its conjugate. The Weyl part cancels. Include any convention-dependent constants in this functional. Here $`Z_W,Z_M`$ are the physical doubled answers. They are nonzero near the vacuum corner.

To implement the chiral pairing $`\ell`$, restrict a basis $`\phi_j`$ of quadratic differentials to a small arc, writing their coefficients in a common collar coordinate. For a smooth nonnegative cutoff $`\chi`$ supported there and positive on a subarc set


```math
G_{ij}=\int \chi\,\bar\phi_i\phi_j\,ds,
 \qquad
 f=\chi\sum_{j,i}\ell(\phi_j)(G^{-1})_{ji}\bar\phi_i .
```


No nonzero holomorphic differential vanishes on an arc. Hence $`G`$ is invertible and $`\int fQ\,ds=\ell(Q)`$. Use the conjugate construction for the other component. Take the Hermitian part of the resulting smeared cylinder observable. Its expectation difference is the real derivative above. Equivalently use a real linear combination of the physical energy and momentum profiles, with the ordinary cylinder continuation factors included. The weights can depend on $`L`$, need not be positive, and may be poorly conditioned.

If this one expectation agrees for every sufficiently large $`L`$, the doubled ratio is constant. Vacuum normalization fixes the constant after removing common factors, or any shape-independent normalization ambiguity. This version uses a continuous interval of $`L`$ for integration. It requires a stress measurement in a state prepared by the prescribed geometry. Merely knowing that every normalized state has norm one gives no such data. Nor does equality of just the conserved total energy supply the general deformation pairing.

## A simpler instrument if the geometry can vary freely

In the unitary real class, grant the common graded dimensions, hence the full torus answer, and use all smooth one-circle preparations at half genera $`k=1,2,4,8,\ldots`$. The only observable needed is the ordinary **mean energy of the entire circle** in each normalized state. It is essential to allow varying the preparation, including the length of an attached cylinder. Merely measuring energy on isolated inputs at a prescribed level would give nothing.

Suppose equality of physical vacuum answers on all closed genus $`k`$ surfaces has already been established. Write $`H`$ for the cylinder Hamiltonian and $`E_0`$ for the common vacuum energy. For a half surface $`X`$ of genus $`k`$ with a parametrized output, put


```math
N_X(t)=\|e^{-tH}\Psi_X\|^2,\qquad
 -\tfrac12\partial_t\log N_X(t)=\langle H\rangle_{X,t},\qquad
 \lim_{t\to\infty} e^{2tE_0}N_X(t)=|\langle0|\Psi_X\rangle|^2 .
```


The squared norm is the doubled genus-$`2k`$ answer. The final overlap is the genus-$`k`$ vacuum answer obtained by capping the exposed circle with a disk, including the common frame constants. Thus whenever this overlap is nonzero, agreement of the measured energies for all long collars forces equality of norms. Analyticity in length extends the equality back to the original smooth doubling wherever collars of positive width remain. The spectral sums determine the zero-extra-length limit by continuity if needed.

Alternatively, if the instrument resolves the vacuum event, even one binary probability at the original length suffices for that geometry. It is exactly $`|\langle0|\Psi_X\rangle|^2/N_X(0)`$. This version dispenses with integrating the mean.

One can discard exceptional zeros. Vary the complex structure inside the half away from the boundary. On the capped surface these variations span moduli locally. A cotangent quadratic differential annihilating every Beltrami variation supported on an interior patch would vanish there and hence everywhere. The capped vacuum section cannot vanish on a whole open set because it has a nonzero vacuum degeneration. Thus nonzero caps are dense. This step uses the larger family of preparations.

We now know the genus-$`2k`$ answers on one-circle reflection doubles, including the interleaved family above. Taking the real vacuum branch gives chiral equality. The common-frame comparison and analytic continuation on connected moduli give equality on **all** closed genus-$`2k`$ surfaces, supplying the induction hypothesis for the next step. Intervening genera follow by vacuum propagation. This argument is for real chiral sewing, since the capped surface in the induction need not itself be real.

Thus an exact gravitational prediction for the mean asymptotic mass as a function of preparation geometry could be enough. One still needs the dictionary identifying that mass with the normalized cylinder energy, including the vacuum shift, for the **full** quantum state in the fixed theory.

## What if a chiral phase is genuinely unknown?

For arbitrary holomorphic functions the modulus on real points loses information. A factor $`\exp(i f)`$ for $`f`$ holomorphic, real on the real locus and zero at the vacuum corner illustrates the problem. This is no example of a consistent alternative CFT. Moduli on a **complex open set** would determine a holomorphic answer up to one constant phase near the vacuum, since a holomorphic ratio of modulus one there is constant.

There is a stronger answer for **comparison with Moonshine**. Grant convergent doubled data of the form above on the real family, with the same bilinear sewing convention, but allow complex chiral coefficients. Write $`M`$ for Moonshine, $`W`$ for the proposed alternative and $`\overline W`$ for the coefficient-conjugate VOA. On real coordinates the doubled scalar is the holomorphic sewing value of the auxiliary chiral VOA


```math
N=W\otimes\overline W.
```


Indeed each seam Casimir and each vertex tensor factors, with level the sum of the two levels. This is an algebraic reinterpretation of the numbers. It does not identify a charge-48 chiral theory with a physical gravity dual. Equality with the real Moonshine doubles forces all holomorphic sewing germs of $`N`$ to equal those of $`M\otimes M`$ by the same ray proof. The latter is the appropriate reference because Moonshine has a real form.

Here is the needed check before applying [one-sided reconstruction](HairComplexCheck.md) to that reference.

* $`M\otimes M`$ has weight one zero, is generated at two and has weight-two algebra $`B\oplus B`$, for the unital Moonshine algebra $`B`$.
* The space of $`x\in B`$ with $`[L_x,L_y]=0`$ for every $`y`$, writing $`L`$ for multiplication, is exactly the scalar unit line. It is invariant under the Monster and contains the unit. By primary irreducibility the only other possibility is all of $`B`$. Then the commutative product would be associative. But for a real unit-norm primary $`x`$, [Norton's traces](https://arxiv.org/pdf/math/0007169#page=16) give $`\operatorname{Tr} L_x^2=4620`$ and $`\operatorname{Tr}L_{x^2}=32814\,(x^2,\omega)=65628`$.
* Consequently the only nonzero proper idempotents with that commuting property in the direct sum are the two factor units. Isometric automorphisms permute them, then preserve the two ideals up to that permutation. Both individual isometry groups are finite by the [Moonshine identification](https://arxiv.org/pdf/2508.01037). This checks finiteness for the reference.
* The reconstruction therefore gives $`N\simeq M\otimes M`$ under its stated VOA assumptions. Weight one is zero in both factors of $`N`$ by dimensions. Their two weight-two units have the commuting property and must map to the two factor units. Their multiplication images are precisely the respective ideals. Finally $`N`$ is generated at two by the isomorphism. The tensor product of the subalgebras generated at two in its two factors already contains every generator. Hence each factor is generated there and $`W\simeq M`$.

This settles the phase issue for that equality test, conditional on the private reconstruction. It does not give a unitary realization to every complex VOA or a general procedure for extracting arbitrary complex chiral phases from real data.

## A shorter coefficient test if many circles are available

There is also a family requiring only a finite Taylor order per genus. Put the pairs **adjacent**, in the order $`w_1,z_1,w_2,z_2,\ldots`$, and use the common $`q_i=-r`$. Each band splits an oval, giving $`g+1`$ circles and a planar half. For a subset $`S`$ of pairs let $`F_S(r)`$ denote the chiral series with the other pairs omitted, $`F_\varnothing=1`$. In the real case use the vacuum-normalized square roots. Then


```math
[r^{2g}]\sum_{S\subseteq[g]}(-1)^{g-|S|}F_S(r)
      =[q_1^2\cdots q_g^2]F_g .
```


A missing seam is precisely its vacuum term. The alternating sum leaves only assignments nonvacuum everywhere. The weight-one gap forces every weight to be two at this order. Alternatively apply this directly to the doubled values to obtain the needed coefficient for the auxiliary tensor product, with dimensions supplied by the thermal spectrum. This too bypasses phase extraction for comparison with Moonshine.

Only finitely many configurations per genus are needed here. Multiply the target sphere function by $`\prod_{i<j}(x_i-x_j)^4`$. It becomes polynomial by the pole bound, of degree at most $`8g-8`$ in each variable by weight-two quasi-primary decay $`O(x_i^{-4})`$ at infinity. Interpolate with $`8g-7`$ distinct samples in each of disjoint ordered intervals. The count is large. The order refers to exact derivatives at degeneration, with no assertion that finitely many finite lengths determine them.

## Where gravity is still missing

The family controls the **boundary** vacuum amplitude at fixed moduli. A particular real bulk filling, an integral over boundary moduli, the norm of a single saddle, and the ensemble mean of an amplitude need separate justification before any can stand for that quantity. [Yin's handlebody calculation](https://arxiv.org/abs/0710.2129) and [other instantons](https://arxiv.org/abs/0711.2803) illustrate why real reflection symmetry alone does not pick a unique filling. Even the [Maloney–Witten torus sum](https://arxiv.org/abs/0712.0155) encounters a spectral consistency problem.

The local anomaly fixes common transformation terms. It leaves the holomorphic quadratic differential in the stress response precisely where our test looks. Selecting the all-vacuum propagation channel fixes the initial normalization, while the requested coefficient propagates nonvacuum states on **every** seam. At genus one the stress state alone already misses the primary multiplicity. Modular covariance and the gap restore the whole thermal count there. No analogous all-genus uniqueness input follows from this argument. Even a positive ensemble mean of squared norms equal to the target value would not by itself imply equality for each member.

Thus real, reflection-positive observations suffice under the stated exact dictionary. The burden is to predict their moduli dependence universally at fixed charge 24 in a single theory. Positivity supplies neither this prediction nor an error tolerance that turns a semiclassical comparison into an exact identity.
