# Where is it impossible to get the vacuum?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

See the [independent review and analytic qualifications](HairZeroReview.md) and [the finite test](HairScan.md).

**Private argument for review.** A smooth surface with one opening can prepare a nonzero state with exactly zero chance of being the vacuum. Start at a torus where the ordinary thermal trace with a spatial rotation cancels. Attach thin handles. There is a unique nearby adjustment of the torus shape that keeps the cancellation.

I find that **this one moving zero determines the entire vacuum amplitude at that genus**. One does not need the probability at any other shape. Two different answers cannot even be ranked by which one is more likely to produce the vacuum. On suitable smooth preparations the probabilities approach zero and one, **in either order**.

There is a constraint on proposed explanations. A positive sum of independent squared holomorphic amplitudes for different fillings cannot do this job. In fact it cannot reproduce even one exactly factorized theory unless all the contributing amplitudes are proportional. An apparent escape using a coherent sum has to predict the displacements of the cancellation. Already its simplest topological prediction, leaving the torus cancellation in place, is wrong.

These are a reconstruction argument and obstructions. **I have no derivation that chooses the displacements from gravity.**

## What varies in the experiment

Use the unitary holomorphic charge-24 class with no currents, its conjugate, ordinary sewing and an exact identification of empty boundary preparations with these states. The observables are real. Allow a general oriented Euclidean surface, including spatial twists. A rectangular thermal torus by itself cannot exhibit the effect.

Write $`F_g`$ for the chiral vacuum section. Use the compactified convention in which sewing propagates weight $`h`$ with a power $`t^h`$. We use the following mathematical properties.

* On the smooth moduli stack of stable curves including the boundary, $`F_g`$ is a holomorphic section of the twelfth power of the Hodge line. At genus one use one marking. All theories are compared in the same frame.
* At a nodal curve its restriction, in the factorization identification, is the product on the normalization. Vacuum markings are forgotten, with sphere value one. This follows by propagation of the unique weight-zero state and applies also to repeated nodes.
* In the interior at genus one the trace frame gives $`J=j-744`$. In the ordinary modular form frame the section is proportional to $`\Delta J`$. In particular the cusp is not a zero.

See [Carpi and Codogni, §§5–8](https://arxiv.org/pdf/2605.26972) and [factorization of coinvariants](https://arxiv.org/abs/1909.04683). Equivalently the following divisor argument applies to **any** system of sections having those properties. Vanishing orders are on stack charts.

Open a coordinate disk on a smooth closed surface $`X`$ and leave a sufficiently long, finite cylindrical collar. Denote the prepared doubled state by $`\Psi_X`$. In a local frame its overlap with vacuum is a nonzero geometric factor times $`|F_g(X)|^2`$. The state itself is nonzero even at a zero of this overlap. In the sewing dictionary the chiral functional at one marking is a nonzero frame of the one-dimensional conformal block. The one-point coinvariant is a quotient of the whole VOA, so some finite weight evaluates nontrivially. A finite collar cannot kill that coefficient. Assume the convergent Hilbert norm and the nonzero frame normalization also used in [the real measurement](HairRealGravity.md).

Consequently


```math
P_X=\frac{|\langle0|\Psi_X\rangle|^2}{\|\Psi_X\|^2}
           =b(X)|F_g(X)|^4,\qquad 0<b(X)<\infty .
```


The forbidden vacuum event depends only on the closed conformal shape. It is independent of where we open the disk or the length of the finite collar.

## The zero set is one reduced irreducible divisor

Let $`D_g`$ denote the full zero divisor on compactified moduli. The torus statement holds since $`j=744`$ is one ordinary simple point, away from the elliptic branch values $`0,1728`$. No boundary stratum is contained in $`D_g`$, by choosing each normalized component with nonzero vacuum. Such choices exist by degenerating further to rational components. I claim the statement for every $`g`$ by induction.

1. **Each component reaches an ordinary one-node boundary.** Consider any irreducible component $`E`$ of $`D_g`$, $`g\ge2`$. It must meet some boundary by [Díaz's theorem](https://www.math.columbia.edu/department/krichever/pdfs/2005-2009/2009-TUWHATGOTMSOPRS.pdf#page=13) applied to its coarse image. A complete interior subvariety has dimension at most $`g-2`$, whereas $`E`$ has dimension $`3g-4`$. A component of the intersection with the boundary has codimension two in the ambient stack. If it were entirely in the deeper boundary it would contain a whole two-node stratum, impossible.
2. **The intersections there are generically simple.** Work on charts labeling the branches. At a nonseparating node the restriction is the lower divisor with two free markings. At a separating node it is the sum from the two sides with the attaching markings. Adding the free points is smooth with irreducible fibers. For an elliptic component one point already serves as its origin. By induction each resulting piece is reduced and irreducible before the possible finite interchange. At a general intersection in step 1 the derivative of the section **along** the boundary is nonzero. Hence the full divisor is smooth there, and $`E`$ occurs once.
3. **A separating intersection leads to a nonseparating intersection on the same component.** At a general separating intersection just one side has a simple zero. The entire corresponding piece of the restriction lies in $`E`$, by irreducibility. Hold that side fixed and degenerate the opposite side to one nonseparating node, with normalized vacuum nonzero. This is possible even for an elliptic opposite side, which becomes a nodal rational curve with the attaching mark. At the resulting two-node curve, the derivative along the zero side is still nonzero by iterated factorization. Thus there is a unique local branch of $`D_g`$, belonging to $`E`$. Smooth just the separating node, correcting the shape on the zero side by the implicit function theorem. The remaining node is nonseparating. The local independent smoothing parameters used here exist on the stack chart, also when there are automorphisms.
4. **There is only one component.** The restriction on the open nonseparating boundary is irreducible by step 2. Every $`E`$ contains this same piece by steps 1 and 3 and the dimension of the intersection. At its generic point the full divisor is smooth, so only one $`E`$ is possible.

This also proves that the interior zero set is nonempty, with a dense simple locus. Irreducibility here is on moduli, without claiming that inverse images on marked Teichmüller space stay irreducible.

## How little gravity would have to predict

Let $`F,G`$ be two candidate sections in genus $`g`$. Suppose **wherever** $`F`$ vanishes on just one relatively open smooth patch of $`D_F`$, $`G`$ vanishes too. By irreducibility it vanishes on $`D_F`$, and by reducedness $`G/F`$ has no pole there. There are no boundary poles. Normality and properness make the ratio constant. Repeated vacuum normalization fixes it to one. In particular a one-sided local bound $`P_G\le C P_F`$ even with patch-dependent finite constants would suffice, with no bound on the relative error away from cancellation.

There is an explicit place to look. Take a torus near its ordinary root, add $`g-1`$ pairs of distinct free marks and plumb each pair with a small complex parameter. Modulo translation these variables with the torus modulus give the full local dimension $`3g-3`$. At all parameters zero the section restricts to the torus section. Solve for the unique nearby root modulus as a holomorphic function of the other variables. With all seams smooth its graph sweeps the required patch. Knowing where the vacuum is impossible on this graph, even just the inclusion above, determines $`F_g`$. The same holds on a uniqueness set for holomorphic functions of the remaining variables. A lone curve without such justification would not suffice.

**One real adjustment suffices with real sewing.** Suppose the chiral theory has the compatible real form and conjugating the curve conjugates the vanishing condition. The torus root is on the unit arc $`\tau=e^{i\theta}`$ between the elliptic points. Indeed $`j`$ is real there by inversion and takes both endpoint values. Rescale the plane so its periods are $`e^{-i\theta/2},e^{i\theta/2}`$. Choose the marks at distinct real positions near fixed values, one at zero. Plumb in translated coordinates with real parameters. Complex conjugation takes this family, continued to complex $`\theta`$ and parameters, to the same family with all variables conjugated. Thus the unique nearby root $`\theta`$ stays real for real inputs. Varying the other real variables in an open box gives a uniqueness set by successive one-variable continuation. The real structures used here need not make the **capped** curve a reflection double. It is the norm of the **opened** state that uses a reflection double.

**With arbitrary twists even a one-sided prediction of the temperature ordering would decide equality.** For two theories subtract the holomorphic root functions in the original $`\tau`$ coordinate. The difference vanishes at the fully pinched point. If its imaginary part has one weak sign for every nearby smooth choice of the other complex parameters, it has that sign throughout by continuity. The harmonic minimum principle and holomorphy force the difference identically zero. So any actual difference gives both orders of the imaginary parts arbitrarily close to the degeneration, even if one is willing to retune the angular potential in each theory. With the torus period fixed this is the ordering of the inverse-temperature parameters used in preparing the torus part. It is not a Hawking temperature for a general high-genus surface.

The argument only needs an unbounded set of genera. Equality descends by vacuum propagation. The [private reconstruction](HairComplexCheck.md) then gives Moonshine for comparison to that reference, or use the [unitary argument](HairBlindPartition.md). A finite observation statement at fixed genus follows from linear algebra alone. On any open patch of the target divisor the evaluations of all sections have common kernel exactly the target line. At most $`h^0(\lambda^{12})-1`$ suitably chosen evaluations there suffice. This is a bound on exact zeros, with no efficient sampling claim.

If one also grants the distinct [private finiteness argument](Finiteness.md), there is a nonconstructive strengthening. For each rival theory some genus differs, and every larger genus then differs. Take the maximum over the finite list. At that genus one generic smooth zero of the target avoids all rival divisors. This single shape distinguishes the target. Neither how high to go in practice nor how accurately to set the shape follows from this.

## A binary prediction with nearly unit contrast

Use an extra empty collar of length $`s`$ with both vacuum energies subtracted. In a local chiral frame write $`a_h(X)`$ for the weight-$`h`$ output and $`a_0=F_g`$. The exact doubled probability is


```math
P_X(s)=\left(\frac{|F_g(X)|^2}
                 {\sum_{h\ge0}e^{-2hs}\|a_h(X)\|^2}\right)^2.
```


At each fixed shape it tends to one if $`F_g\ne0`$ and remains zero otherwise. For distinct sections each has simple zeros missed by the other, even in the patch associated with its moving torus root. Hence


```math
\sup_{X,s}(P_F-P_G)=\sup_{X,s}(P_G-P_F)=1 .
```


Finite collars and open sets of smooth shapes approach both suprema. A uniform absolute prediction to any error strictly below one half therefore separates distinct answers. Making the vacuum more probable **at every shape** cannot select one theory from several. Every distinct answer wins somewhere by almost the full available margin. Averaging with a specified measure is a different objective.

There is a cost to this contrast. At a simple root $`X_*`$ the stress one-point differential is nonzero, by the stress Ward identity for the nonzero moduli derivative. Projective-connection terms multiply $`F_g`$ there and disappear. At a generic opening this gives $`a_2(X_*)\ne0`$. Thus the limiting total energy above vacuum there is four, compared with zero off the divisor. In a transverse coordinate $`u`$ with $`F_g=c u+O(u^2)`$ put $`u=v e^{-2s}`$. Locally uniform sewing gives


```math
\lim_{s\to\infty} P_{X(u)}(s)=
  \left(\frac{|cv|^2}{|cv|^2+\|a_2(X_*)\|^2}\right)^2 .
```


The width goes to zero exponentially. For any fixed absolutely continuous distribution of smooth shapes the mean probability tends to one in every theory, by dominated convergence. Neither shape averaging at fixed resolution nor the pointwise vacuum-channel approximation away from zeros gives the uniform estimate.

## A first displacement fixed without knowing the theory

Sew two tori at zero by $`w_1 w_2=t`$ in plane charts $`w=2\pi i z`$ induced by their flat period-one coordinates. Use the [two-torus sewing convention](https://library.slmath.org/books/Book57/files/40mason.pdf#page=72) and put $`D=(2\pi i)^{-1}\partial_\tau`$. Up to a common nonvanishing frame, through the relevant order the answer is


```math
J(\tau)J(\sigma)
     +\frac{t^2}{12}D J(\tau) D J(\sigma)+O(t^3).
```


Indeed the inverse stress norm is $`2/c=1/12`$, and the flat stress insertion is $`L_0-c/24`$ in the trace including the coordinate correction. Weight-two primary traces vanish since they are cusp forms of weight two. There are no currents. Equivalently one can work in square-bracket sewing with the shifted stress vector. The root displacement below does not depend on rescaling the whole section by a nonvanishing frame.

For $`J(\sigma)\ne0`$ and $`J(\tau_*)=0`$ one obtains


```math
\tau_*(t)-\tau_*=
 -\frac{t^2}{24\pi i}\frac{D J(\sigma)}{J(\sigma)}+O(t^3).
```


Thus attaching a generic second torus **moves** the zero. A nonzero quadratic displacement also requires $`DJ(\sigma)\ne0`$. See [Mason and Tuite, equation (155)](https://library.slmath.org/books/Book57/files/40mason.pdf#page=72) for the sewing convention. At two simultaneous simple roots, use $`x=2\pi i(\tau-\tau_*)`$, $`y=2\pi i(\sigma-\sigma_*)`$. The quadratic part after division by the two nonzero trace derivatives is $`xy+t^2/12`$. The two apparent independent cancellations on the nodal surface join on smoothing. The calculation predicts a displacement from stress alone in this channel to this order. It supplies no reason for replacing all higher sewing terms by stress propagation.

## An obstruction to positive filling sums

Suppose gravity gave the fixed doubled vacuum answer by a sum or integral of squares


```math
|F(X)|^2=\int |f_\alpha(X)|^2\,d\mu(\alpha)
```


in a common frame on an open complex family. Require a positive shape-independent measure, holomorphic $`f_\alpha`$, and a holomorphic vector in $`L^2(\mu)`$, as for normally convergent square sums. Shape-independent positive weights can be absorbed in the measure. On a connected zero-free patch divide the vector by $`F`$. The quotient has constant norm one. Along any complex direction its squared norm has mixed second derivative equal to the squared norm of its derivative. The latter therefore vanishes. The vector is constant, and holomorphic continuation gives $`f_\alpha=c_\alpha F`$ as a Hilbert-vector identity.

For a discrete mapping-class orbit of fillings whose weighted terms are permuted unitarily up to phases in a common frame on a connected domain carrying the action, every member must have the same $`|c_\alpha|`$. An infinite orbit therefore contributes zero. This excludes a literal positive diagonal sum over inequivalent handlebody markings of that kind, regardless of how well an individual term approximates a degeneration. Even without holomorphy a strictly positive surviving summand at a forbidden vacuum shape would contradict the exact zero. Compare the distinction between chiral summation and absolute squares in [Yin's handlebody discussion](https://arxiv.org/abs/0710.2129). Signed regularization, nonholomorphic weights, coherent interference, or a gravity answer that is not a single factorized doubled theory need separate arguments.

For an ordinary positive ensemble of candidate theories there is an even simpler test. A patch of exact zeros of one member survives averaging only if all positive-weight members share the patch, hence agree in that genus. For continuous sampling the same conclusion holds almost surely by taking a countable dense subset of the patch. This argument applies also to averaging the individual vacuum probabilities.

## The missing physical step

A possible motivation would be that a geometric cancellation survives ignorance of which microscopic completion was used. This is very demanding. In a coherent chiral sum, holomorphy and the torus root give a moving cancellation by the implicit function theorem whenever the normalized nodal restriction survives. In an incoherent mixture the zeros can immediately disappear when the individual displacements differ. Even the local pair $`u\pm t^k`$ has this property at arbitrarily late order. Its coherent mean vanishes at zero, whereas the mean square is $`|u|^2+|t|^{2k}`$. This is a local control, not a proposed alternative VOA.

The first unsupported inference would be that a zero protected for **a** holomorphic amplitude must survive uncertainty over different amplitudes, or that a pure gravity path integral computes a positive average with support on every allowed microscopic completion and still has such a moving zero. Factorization in each individual theory gives neither premise. Ordinary positivity fixes neither the relative phases of a coherent filling sum nor the displacement. A useful independent bulk calculation could focus just on the adjustment of one angular and thermal modulus that restores the forbidden vacuum event as the extra handles vary. The reconstruction explains why that prediction, if obtained, would be so powerful. It does not make a specified displacement law a consequence of pure gravity.
