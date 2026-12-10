# What survives when the energy cutoff is removed?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

See also [the finite experiment](HairFirstReturn.md) and [the limitations of selection by stationarity](HairThresholdOrigin.md).

**Private proposal for review.** The calculation in the Leech construction can be checked independently of the proposed characterization of Moonshine. A second AI calculation gave the same main constants. A separate AI reader checked the deduction conditional on the earlier results. Section 4 develops a further observation after that review. Human review is open.

Split the energy into two commuting parts. Heat the first while keeping the second at any fixed positive temperature. Count only the beginnings of Virasoro families for the first part, with ordinary Boltzmann weights.

Here is the interesting case. **The count grows without bound, yet more slowly than the temperature.** This condition alone would select Moonshine in the class below. Inside Moonshine the smallest leading coefficient occurs in almost every direction of every Leech presentation, at every spectator temperature. Taking the closure of those directions gives all the families in the [proposed geometry of the Monster](HairTriangles.md).

This separates two questions. The [sharp energy window](HairSparseLine.md) singled out lattice vectors of squared length six. Even including the endpoint changes that answer. Thermal weighting removes the arbitrary endpoint and retains the geometry. Why nature should require any split with this growth remains open.

## 1. Why slow growth is restrictive

Assume a strongly rational holomorphic unitary chiral VOA of CFT type, central charge 24, and no weight-one states. Take a proper split into commuting real stresses. Write $`h,b`$ for their nonnegative energies and $`c,24-c`$ for their charges. At fixed inverse temperature $`T>0`$ let


```math
F(y,T)=\sum_{\text{first highest vectors}} e^{-2\pi(yh+Tb)},\qquad y\downarrow0.
```


Count a basis with multiplicities, including descendants for the second action. The first temperature is proportional to $`1/y`$. There is no vacuum shift. Write $`Z`$ for the same trace on all states. Both sums converge by comparison with the ordinary character. Orthogonal decomposition into first Virasoro modules follows grade by grade by unitarity.

* If $`c<1`$, only finitely many first highest weights are possible. Their contribution stays bounded by a constant times $`F(1,T)`$.
* Simultaneous modular inversion on the vacuum trace, [Krauel–Miyamoto, Theorem 1](https://arxiv.org/pdf/1501.00124#page=4), gives $`Z(y,T)\sim C(T)e^{\pi c/(12y)}`$ with $`0<C(T)<\infty`$. The scalar is one on the diagonal. After inversion only $`h=0`$ survives, by dominated convergence at fixed $`T`$. Explicitly $`C(T)=e^{2\pi(24-c)(1/T-T)/24}\operatorname{Tr}_{h=0} e^{-2\pi b/T}`$. The vacuum guarantees strict positivity.
* Put $`D(y)=\prod_{m\ge1}(1-e^{-2\pi ym})`$. The unrestricted Verma factor $`1/D`$ bounds the descendant contribution per top from above. Thus $`F\ge DZ`$, and eta inversion gives $`DZ\sim C(T)y^{-1/2} e^{\pi(c-1)/(12y)}`$. This excludes $`c>1`$ from slow growth. At $`c=1`$ it forces divergence. In fact the [Virasoro character formulas](https://academicweb.nd.edu/~pmnev/f22/CFT_book.pdf#page=246) at one give $`DZ\ge(1-e^{-2\pi y})F`$. A degenerate weight $`m^2/4`$ loses just a translated Verma character, with shift $`m+1`$ for integer $`m\ge0`$. Hence even without classification, unbounded growth with $`y\log F\to0`$ detects exactly charge one.

For the stronger condition $`F\to\infty`$, $`yF\to0`$, use steps 2–4 of the [earlier reduction](HairSparseLine.md). **This is the main dependency to scrutinize.** The proposed square recurrence produces a nonvacuum square primary at $`b=0`$. Generating a discrete extension and applying [Carpi, Gaudio and Giorgetti, Theorem 5.6](https://arxiv.org/pdf/2609.00347#page=35) gives invariants of a proper closed rotation subgroup. A finite subgroup of order $`m`$ supplies $`(2j+1)/m+O(1)`$ tops at $`(j^2,0)`$ by spin-character averaging. Their thermal sum alone grows at least as $`1/y`$. An infinite proper subgroup preserves an unoriented line and gives the even oscillator. The proposed [torus argument](HairOneAxis.md) and [identification of the actual stress](HairAxisGeometry.md) now put the split on a real Leech line in Moonshine. The calculation below supplies the converse examples. Even a finite liminf of $`\sqrt y F`$ with $`F`$ unbounded suffices for this reduction.

## 2. Exact answer in the known construction

Let $`u`$ be a unit vector in the span of the Leech lattice $`\Lambda`$. Use its one-dimensional oscillator stress. Let $`P`$ project orthogonally off $`u`$. Put


```math
K=\{x\in\Lambda:(x,u)=0\},\qquad R=\{x\in\Lambda:\sqrt2(x,u)\in\mathbb Z\}.
```


The second condition says the longitudinal Fock space has extra Virasoro highest vectors. Set $`q=e^{-2\pi T}`$ and


```math
A=\prod_{m\ge1}(1-q^m)^{-23},\qquad
 B=q^{23/16}\prod_{m\ge1}(1-q^{m-1/2})^{-23}.
```


Then, allowing infinity,


```math
\lim_{y\downarrow0}\sqrt y\,F(y,T)
 =
 \frac{A}{2T^{23/2}}\sum_{x\in K}e^{-\pi|x|^2/T}
 +\frac{A}{4\sqrt2}\sum_{x\in R}e^{-\pi T|Px|^2}
 +\frac{2^{11}}{\sqrt2}B .
```

**The first term counts momentum bottoms.** For each pair of nonzero opposite momenta the inversion projection keeps one full oscillator copy. Take just its first longitudinal top and all transverse excitations. Including zero with half weight changes the scaled limit by zero. The sum before the factor $`A/2`$ is a lattice Gaussian. Poisson summation and self-duality give


```math
\sqrt y\sum_{x\in\Lambda}e^{-\pi y(x,u)^2-\pi T|Px|^2}
 =T^{-23/2}\sum_{x\in\Lambda}e^{-\pi(x,u)^2/y-\pi|Px|^2/T}.
```


Dominated convergence leaves exactly $`K`$.

**The second term counts extra tops.** At $`x\in R`$ put $`m=|\sqrt2(x,u)|`$. Telescoping the irreducible characters yields one extra top at each $`(m/2+j)^2`$, $`j\ge1`$. For each fixed $`m`$ the scaled Gaussian sum tends to $`\int_0^\infty e^{-2\pi s^2}ds=1/(2\sqrt2)`$, also a uniform upper bound. Inversion halves the contribution. At zero momentum the oscillator has alternating parity on the square tops, so either parity has the same half limit, whatever the transverse parity. This gives the second term by domination for a finite sum of weights, or truncation from below when it diverges.

**The third term counts the twisted sector.** There are $`2^{12}`$ ground labels. The longitudinal half-moded oscillator has one top at each $`(2j+1)^2/16`$, $`j\ge0`$. Indeed multiplying its character by the ordinary oscillator denominator gives this series by Gauss's triangular-number identity with variable $`e^{-\pi y}`$. These weights are nondegenerate. See also [Abe on rank-one orbifolds](https://www.ed.ehime-u.ac.jp/~t-abe/ADoctor.pdf#page=29). For each transverse state, retaining integral total weight selects two classes of $`j`$ modulo four, since the increments are $`j(j+1)/4`$. The spacing of square roots is $`1/2`$ before projection. Thus the surviving scaled sum tends to $`1/(2\sqrt2)`$. The full Gaussian bounds each parity, justifying summation against $`B`$.

## 3. What the formula determines

Fix $`T>0`$. Over the splits for which $`F`$ is unbounded minimize $`\liminf_{y\downarrow0}\sqrt y F(y,T)`$. Both sums in the formula contain zero. As $`K\subseteq R`$, equality with the lower bound holds exactly when $`R=\{0\}`$. The excluded conditions are countably many proper slices of the unit sphere. Almost every direction therefore attains the same minimum **simultaneously at all temperatures**. The prediction for the minimum over all splits with unbounded count is


```math
\frac{A}{2T^{23/2}}+\frac{A}{4\sqrt2}+\frac{2^{11}}{\sqrt2}B.
```


A norm-six line has perpendicular lattice vectors, so it strictly exceeds the minimum. A norm-eight line gives infinity by its resonant multiples. More generally let $`W`$ span $`R`$. If $`u\notin W`$, projection is bounded below on $`W`$ and the second Gaussian converges. Otherwise the integral Gram matrix of a basis of the span chosen from $`R`$ shows $`\sqrt2 u`$ is rational in lattice coordinates. Some multiple belongs to $`R`$ along the line, giving divergence.

In the proposed classification the closure of the minimizing stresses inside the real weight-two space consists of the whole finite union of projective families. Each is compact. Within each the minima are dense. By [the intersection calculation](HairAxisGeometry.md) the exceptional common points are exactly norm-eight lines. Thus the points where families meet have **infinite** scaled count and still belong to this closure. The triple incidences yield the [known group presentation](HairTriangles.md). This last inference uses the actual geometry of the set of stresses. Measuring a single scalar value does not recover that geometry.

An experimental qualification matters. The trace weights vary smoothly. The condition of being an exact highest vector can jump at exceptional momenta. A detector with finite spectral resolution needs a separate analysis.

## 4. The meeting points give the largest second signal

There is a way to locate the intersections using the same experiment. Include limits of minimizing directions. Look for a term linear in temperature, and cool the spectator after measuring its coefficient. Within that closure the largest such signal occurs **exactly where three families meet**.

More precisely, let $`J(u)=\lim_{T\to\infty}\lim_{y\downarrow0} yF(y,T)`$. The preceding formula gives zero unless the line contains a nonzero resonant vector. In that case its primitive lattice generator $`v`$ has squared length $`2l^2`$ for an integer $`l\ge2`$. Indeed if $`v^2=2d`$ then resonance of a multiple makes $`\sqrt d`$ rational. Thus $`v`$ itself is resonant.

Group the resonant extra tops by $`p\in P R`$, a discrete lattice because projection along $`v`$ has rational matrix in lattice coordinates. In one fiber the longitudinal coordinates divided by $`\sqrt2`$ run over $`a+l\mathbb Z`$. The contribution before projection by inversion and before transverse factors satisfies


```math
\lim_{y\downarrow0}y\sum_{k\in\mathbb Z,\ j\ge1}
 e^{-2\pi y(|a+lk|+j)^2}
 =\frac1l\int_{\mathbb R}\int_0^\infty e^{-2\pi(|r|+s)^2}\,ds\,dr
 =\frac1{2\pi l}.
```


This is a Gaussian Riemann sum. Bounding the square below by the sum of squares gives uniform tails and a uniform bound for $`0\le a<l`$ by one-dimensional Gaussian comparison. Inversion halves the answer. The special zero-momentum tower affects only the square-root scale, as do the momentum bottoms and the twist. Therefore


```math
\lim_{y\downarrow0} yF(y,T)
 =\frac{A}{4\pi l}\sum_{p\in P R}e^{-\pi T|p|^2},
 \qquad J(u)=\frac1{4\pi l}.
```


This proves two facts. First, among Leech directions, sublinear growth fails precisely on these resonant lattice lines. Second, $`J`$ is largest at $`l=2`$, the norm-eight directions. They are exactly the intersections by the earlier geometric argument. Equivalently, [one can detect them already at weight four](HairAxisGeometry.md) by the extra pure quartic primary. The thermal calculation gives another way to find the same points. It does not require interchanging the limits or a uniform estimate in the direction.

## 5. A control for the original sharp window

In the [Leech tube count](HairSparseLine.md), replace $`b<1`$ by $`b\le1`$. Even this change eliminates every norm-six direction as a minimizer. Here are two exact comparisons. Coefficients refer to counts through total energy $`N`$, divided by $`\sqrt N`$.

Choose norm-four vectors $`a,d`$ with $`(a,d)=2`$, and take $`v=a+d`$, of squared norm 12. Such pairs exist, for example by the standard second and fourth moments of the minimal shell. Reduce any momentum modulo $`v`$ so $`|(x,v)|\le6`$. If $`x^2\ge6`$ its spectator energy is at least $`3/2`$. A minimal vector other than $`\pm a,\pm d`$ pairs at most two in absolute value with either by the lattice minimum. It costs at least $`4/3`$. Thus only the axial string and two extra cosets $`\pm a+\mathbb Zv`$ occur. The latter have cost $`1/2`$.

At zero momentum even longitudinal square tops can occur alone and odd ones with one of 23 transverse oscillators. Together they contribute $`12`$. Nonzero axial pairs likewise admit zero or one transverse oscillator. Their longitudinal energies are $`6k^2`$ and nondegenerate. The extra cosets combine under inversion into one string with integer parameter of either sign and longitudinal energies $`6(k+1/2)^2`$, also nondegenerate. A norm-six line has only the axial string. Hence the respective coefficients are


```math
12+26/\sqrt6 \quad<\quad 12+24/\sqrt3 .
```


The same comparison holds for $`1<B_0\le5/4`$ with strict cutoff $`b<B_0`$. This gives a competitor, with no claim to have found the new minimum.

Lowering the cutoff can change the answer too. Take a minimal pair with inner product one, so $`v`$ has squared length ten. Existence follows from the same moments. Reduction leaves longitudinal square at most $`25/10`$, so off-line cost is at least $`3/4`$. At any strict cutoff $`0<B_0\le3/4`$ the coefficient is $`1/2+1/\sqrt5`$, below the norm-six answer $`1/2+1/\sqrt3`$. For both examples one can check existence directly. For a fixed minimal vector the second and fourth sums against all minimal vectors are $`131040`$ and $`241920`$ by spherical averaging. After removing its opposite and itself the only absolute inner products are zero, one and two. Both positive values occur.

The change is quite sensitive. Give the endpoint $`b=1`$ alone a fractional weight $`w`$ in the original count. The norm-twelve and norm-six coefficients then differ only through the comparison of $`(3+23w)/\sqrt6`$ with $`(1+23w)/\sqrt3`$. The preference reverses at $`w=(1+2\sqrt2)/23`$.

The strict threshold remains a legitimate mathematical question. Excluding descendants of the second part does not by itself justify exclusion of the endpoint. A nonvacuum positive-energy descendant costs more than one, and translation kills the weight-zero top by unitarity.

## Next question

Can a local measurement require an unbounded supply of first highest states with sublinear thermal growth in at least one splitting? A weaker, precise target is a bound along a sequence of temperatures that first excludes the finite-rotation case. Test every proposed argument on a two-direction oscillator split and on an isolated minimal-model stress. A condition that already prescribes a free coordinate, a sign, or the value of the charge leaves the original question open.
