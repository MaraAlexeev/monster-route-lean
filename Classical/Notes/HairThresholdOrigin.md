# Why an indivisible energy channel can still grow too fast

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private argument for review.** Suppose an observer can separate local contributions to energy as finely as positivity allows. Even if every contribution can be singled out by a single low-energy test, this procedure can miss **every** split with the [desired thermal growth](HairWarmLines.md), in Moonshine itself.

There are two obstructions. A generic spin-two source is incompatible with *every* proper split, already on weight two. This holds throughout the candidate class. Special sources can admit many compatible splits. In Moonshine, two nearly identical choices can allow exactly the same number of splits, with the same charges, yet disagree on whether even one passes the growth test.

Compatibility is an operational restriction here. One wants to measure a sharp partial energy without losing stationarity under a specified additional source. An experiment free to change the apparatus need not respect this restriction.

## 1. A generic stationarity requirement blocks all splits

Work in a strongly rational holomorphic unitary theory of CFT type at charge 24 with no currents. On the real weight-two space $`B`$ of dimension $`196884`$, put $`L_x a=x_1a`$. These are symmetric matrices. A proper real stress $`e`$ satisfies $`e^2=2e`$ and excludes $`0,\omega`$. Its eigenvalues $`h`$ lie in $`[0,2]`$ by positivity of both energies.

Consider the subset


```math
\mathcal C=\{x\in B:[L_x,L_e]=0\text{ for some proper }e\}.
```


It is closed, semialgebraic, and has **codimension at least 47232**. Thus almost every additional coupling loses every proper split, even if the split is chosen *after* the coupling. On this finite shell one can use the ordinary density matrix proportional to $`\exp(-L_x)`$. An unread sharp projective measurement preserves this state exactly when it commutes with it, equivalently with $`L_x`$ by injectivity of the exponential on the real spectrum.

To prove the dimension bound, write $`m_j`$ for the multiplicity of $`j\in\{0,1,2\}`$.

* For fixed $`e`$, apply the commutator to $`e`$ itself. This gives $`(L_e-2)L_e x=0`$, so compatible sources lie in dimension at most $`m_0+m_2`$.
* Let $`e`$ vary. Differentiating the stress equation gives $`(L_e-1)\dot e=0`$. Every smooth stratum of such stresses has dimension at most $`m_1`$.

Stratify by these three integer multiplicities, then take smooth semialgebraic strata. The fiber dimension bound and projection theorem leave codimension at least the number of eigenvalues outside $`\{0,1,2\}`$, counting multiplicities, uniformly over stresses. Closedness follows from compactness of the proper stresses. Indeed $`\|e\|^2=(e,\omega)`$ and unitarity bounds both nonzero charges below by $`1/2`$.

Here is the numerical estimate. Put $`t=(e,e)`$ and $`q=t(12-t)`$. The first four [trace identities](https://arxiv.org/pdf/math/0007169#page=16) give


```math
\sum_h h(2-h)(1-h)^2=q(4072-104q).
```


For the applicability to the entire class see the [weight-two argument](Local-algebra-next.md). Each summand vanishes at the three excluded values and is at most $`1/4`$. If neither stress is Ising, both charges are at least $`7/10`$ by the unitary discrete series. Then $`(7/20)(12-7/20)\le q\le36`$. The concave quadratic on this interval is at least its value $`11808`$ at 36. If either stress is Ising, use that stress instead. Outside $`0,1,2`$ it has $`96256`$ copies of $`1/16`$ and $`4371`$ of $`1/2`$. Indeed at grade two a nontrivial integer descendant above energy one would require an ambient grade one parent or be the level-two vacuum descendant. The Ising list and the first two traces now give the numbers. Complementation preserves the count.

There is a stability statement at **fixed source**. Outside $`\mathcal C`$ the minimum commutator norm over proper stresses is strictly positive by compactness. The same holds for the commutator with the finite-shell density. There is no claim of a source-independent resolution bound. Adding a multiple of $`\omega`$ changes nothing. One can take arbitrarily small perturbations of a scalar coupling.

The finite-shell experiment avoids any assumption that arbitrary sources have convergent Gibbs traces. The obstruction is necessary also for full Gibbs states whenever they exist and restrict to these densities after conditioning on weight two. In Moonshine there is an open neighborhood of $`\omega`$ where they do exist. The Ising stresses span $`B`$ since their projections are nonzero on the irreducible real primary space, and orbit averaging gives the total stress. Each of their full zero modes is between zero and the total energy. Expressing perturbations in a fixed basis of these stresses therefore bounds sufficiently small ones in absolute quadratic form by half the total energy.

## 2. The finest positive resolution and its compatible tests

A spin-two contribution is positive if its zero mode is nonnegative on all grades. Even if one tests positivity only on $`B`$, a stress $`e`$ spans an **exposed extreme ray** exactly when $`m_2=1`$. The same equivalence holds for positivity on all grades.

Indeed the single vector $`w=\omega-e`$ gives a test $`x\mapsto(w,L_xw)`$. If $`L_x`$ is positive and this expectation is zero, then $`L_xw=L_w x=0`$, or $`L_e x=2x`$. When $`m_2=1`$ this leaves just the nonnegative ray through $`e`$, which really is positive on all grades.

Conversely, the $`2`$-space is the weight-two part of the subalgebra of zero complementary energy. Unitarity kills complementary translation on this kernel, hence the mode commutator gives closure there. The subalgebra has stress $`e`$. If its weight-two dimension exceeds one, take a stationary point of the product cubic on the unit sphere perpendicular to $`e`$ there. Its square belongs to the plane it spans with $`e`$. This plane is a unital two-dimensional algebra generated by one element satisfying a quadratic relation. Multiplication by the generator is symmetric and nonscalar, so has two different real eigenvalues. The corresponding two nonzero orthogonal idempotents, doubled, split $`e`$ into commuting real stresses by the [usual weight-two identities](HairFrame.md). Both have positive energies on the whole theory. Repeated splitting terminates because each piece costs at least half a unit of charge.

Take a complete commuting resolution $`\omega=\sum_i e_i`$ into such indivisible stresses. **Every compatible spin-two measurement is in their linear span.** Indeed, if $`L_x`$ commutes with each $`L_{e_i}`$ then $`L_{e_i}x`$ is on the $`e_i`$ line by applying the commutator to $`e_i`$. Sum and divide by two. Positivity in this span requires nonnegative coefficients by testing on $`e_i`$, and that suffices on all grades. The only stresses have coefficients zero or one by the square equation.

One additional equilibrium preparation suffices to impose this entire compatibility requirement. Use


```math
\rho \propto \exp\left(-\sum_i t_i(e_i)_1\right)
```


with all $`t_i>0`$. The trace converges by comparison with ordinary temperature. Off finitely many hyperplanes the weighted sum separates different simultaneous eigenvalue tuples **on weight two**. Commuting with its exponential then requires commuting with all the partial energies there, which already gives the span conclusion. Conversely this span commutes on every grade. The $`t_i`$ may be arbitrarily close to the same positive number.

## 3. Two complete resolutions differing by an arbitrarily small rotation

Write $`F(y,T)`$ for the sum of $`\exp(-2\pi(yh+Tb))`$ over a basis of first-part highest states. Here $`b`$ is the complementary energy, $`T>0`$ is fixed and $`y`$ tends to zero. The target requires $`F\to\infty`$ and $`yF\to0`$.

In one Leech presentation of Moonshine choose an orthogonal frame of norm-squared-eight vectors. For example use twice the coordinate units scaled by $`\sqrt2`$ in each block of the standard $`\sqrt2 E_8^3`$ embedding from [Lam, Yamada and Yamauchi, Theorem 4.6 and the following construction](https://arxiv.org/pdf/math/0403010#page=15). Use their 24 oscillator stresses.

Each has $`m_2=1`$. Zero transverse energy excludes twists by their positive transverse ground weight. It allows only longitudinal oscillators and axial momenta. The frame vectors are primitive by the Leech minimum, so no such nonzero momentum fits at weight two. Inversion leaves just the oscillator stress at that weight.

By the [thermal calculation](HairWarmLines.md), each individual channel has positive finite $`\lim yF`$, due to the resonant axial multiples. Even the lower bound is elementary. Each pair of opposite nonzero multiples gives an entire longitudinal Fock copy. For the $`k`$th multiple its degenerate Virasoro decomposition has a top at each $`(2k+j)^2`$, $`j\ge0`$. The terms $`1\le k,j\le y^{-1/2}`$ alone cost order $`1/y`$ at zero transverse energy. Every sum of at least two channels has charge above one and gives exponential growth in $`1/y`$ by simultaneous modular inversion. Thus **no compatible proper split passes**, even allowing any regrouping. All the individual stresses can move continuously.

Now rotate the whole frame by a generic arbitrarily small orthogonal transformation in the oscillator space. Each axis $`u`$ avoids $`\sqrt2(x,u)\in\mathbb Z`$ for all nonzero lattice vectors $`x`$, since the exceptions are a countable union of null sets. In particular there are no longitudinal momenta of squared norm four, and $`m_2=1`$ again. Each channel now has positive finite $`\lim\sqrt y F`$ by the same calculation. **Exactly 24 compatible proper splits pass**, counting the hotter part as distinguished. Every other compatible split still grows exponentially.

One can use the same list of positive coefficients $`t_i`$ for both preparations by avoiding both finite lists of hyperplanes. They can have arbitrarily small trace distance. For instance choose a sequence of generic rotations tending to the identity and avoid all the corresponding hyperplanes at once. Each finite-grade matrix converges and the ordinary trace at $`\min t_i`$ bounds the tails uniformly. This argument compares *which exact compatible measurements exist* for two preparations. It makes no claim about resolving their asymptotic growth in a finite experiment.

**Both answers are dense within this experiment.** There is no need to stay near a norm-eight frame. Rotate that frame by a rational orthogonal matrix. Clearing denominators gives a nonzero axial lattice vector on each rotated line, of squared length $`8d^2`$ for some positive integer $`d`$. Thus all lines are resonant. No line has a norm-four vector, since the ratio of lengths would be irrational whereas vectors on a single lattice line are commensurable. Each channel is still exposed and has positive linear growth, possibly with a very small coefficient. Rational rotations are dense. For example rational skew matrices are dense in real skew matrices and the Cayley transform reaches every special orthogonal matrix without eigenvalue $`-1`$, a dense subset. Take a countable dense family of these frames and a countable dense family of generic ones. Almost every *single fixed list* of coefficients separates the weight-two tuples simultaneously on these two families. For such a list, in every open patch of orientations there are preparations giving both answers, and the trace continuity argument applies throughout.

**Even pointwise statistical consistency fails on this family.** Fix such a list. Suppose an apparatus receives only copies of the state and must decide whether *any* compatible split passes. For any fixed finite number $`N`$ of copies the probability $`p_N`$ of “yes” is continuous on the rotation group, even for a joint quantum effect. Tensoring $`N`$ copies costs at most a factor $`N`$ in trace norm by telescoping.

* No sequential procedure can give the correct answer after finite time with probability strictly above one half at every orientation. At any “yes” example some finite horizon would already have probability above one half of having returned “yes”. The same would hold nearby, including at a “no” example.
* Even if answers may be revised forever, there is no sequence of tests whose error tends to zero at **each** orientation. The pointwise limit of the $`p_N`$ would have to be an everywhere discontinuous indicator. Such a limit of continuous functions on the compact rotation group is impossible. Directly, the closed sets on which all $`p_N`$ from index $`k`$ onward are at most $`1/3`$, together with the analogous sets for at least $`2/3`$, would cover the group as $`k`$ varies. By Baire one would contain an open set. Both answers occur there.

For the question about existence the compatibility qualification matters. Without it the theory is the same in every trial and the answer is always yes. But the very same statistical obstruction applies to the simpler question **does this one axis pass?** In that case one may give the apparatus copies of the normalized weight-two stress vector itself. Its pure state varies continuously and both answers are dense. More generally the proofs require only that each finite test have continuous outcome probabilities in the orientation. They say nothing about a promise gap, an independent exact record of the couplings or a guarantee only for almost every orientation. Estimating a continuous surrogate with an explicitly specified resolution is a different problem.

## 4. Even an indivisible unbounded channel can be exponential

An ordinary two-direction oscillator plane has exponential growth but can be subdivided. Here is a stronger control inside Moonshine. One can fully resolve the energy into 30 exposed channels, 24 bounded and six exponential. By contrast the usual 48 Ising frame has only bounded individual channels. We are comparing individual channels in this section. The obstruction even after regrouping is the norm-eight example above.

Use $`\sqrt2 E_8^3`$ again and take a full $`A_4\oplus A_4`$ root subsystem in each $`E_8`$ (the order-five node in the same [extended diagram construction](https://arxiv.org/pdf/math/0403010)). On each of the six scaled $`A_4`$ blocks take the standard successive decomposition with charges


```math
\tfrac12,\quad\tfrac7{10},\quad\tfrac45,\quad\tfrac67,\quad\tfrac87 .
```


The key verification is that the last stress stays indivisible in the **whole** theory. The following calculation includes the decomposition for clarity.

On $`\sqrt2 A_{m-1}`$ let $`\lambda_p=\sqrt2(u_i-u_j)`$ for edges $`p=ij`$ of the complete graph on $`m`$ coordinate units. Use the differences space. Write $`Q(A)`$ for the quadratic oscillator with coefficient matrix $`A/2`$, $`\Omega_m=Q(I)`$, and $`X_p`$ for the paired exponentials of $`\pm\lambda_p`$. Choose the usual trivial lattice cocycle on this scaled root lattice, possible since all inner products are even and squared lengths divisible by four. Choose the inversion-compatible lifts, or equivalently the standard real cosine convention there. The elementary lattice products are


```math
Q(I)a=2a,\qquad Q(A)X_p=\tfrac12(\lambda_p,A\lambda_p)X_p,
 \qquad X_p^2=2Q(\lambda_p\lambda_p^t).
```


Different adjacent edges multiply to the third edge of their triangle. Disjoint edges multiply to zero. These follow by taking the double pole, with adjacent opposite-signed momenta pairing to $`-2`$. Put


```math
E_m=\frac{2\Omega_m+\sum_p X_p}{m+2},\qquad S_m=\Omega_m-E_m .
```


Using $`\sum_p\lambda_p\lambda_p^t=2mI`$ gives $`E_m^2=2E_m`$, with charge $`2(m-1)/(m+2)`$ by pairing with $`\Omega_m`$. The complement $`S_m`$ is $`4/(m+2)`$ times the sum of the single-edge Ising stresses $`Q(\lambda_p\lambda_p^t)/8-X_p/4`$. Those are the $`m=2`$ complements on individual edges. All have positive zero modes. Since $`S_m E_m=0`$, each of them kills $`E_m`$ by positivity. Thus on nested blocks $`S_k E_m=0`$ for $`k\le m`$ and $`S_k S_m=2S_k`$. Successive differences from $`S_1=0`$ through $`S_5`$, followed by $`E_5`$, give the stated commuting stresses. Those below one cannot split by the half-unit bound.

If $`E_5 a=2a`$ on weight two, positivity forces energy zero outside this four-dimensional oscillator block. This again excludes twists. Even saturation inside the block adds no lattice vectors. The covering radius squared of $`\sqrt2 A_4`$ is at most $`12/5<4`$, whereas a new coset would have minimum at least four. To see the radius bound before scaling, round a sum-zero vector to a nearest sum-zero integer vector. The residual has coordinates differing by at most one, by testing every root difference. The polytope of such sum-zero residuals is the orthogonal projection of the unit five-cube to the sum-zero hyperplane. At a projected vertex with $`k`$ ones the squared norm is $`k(5-k)/5\le6/5`$.

Consequently $`a=Q(A)+\sum_p b_p X_p`$. For $`m=5`$ the equation $`E_m a=2a`$ gives


```math
A=\frac1m\sum_p b_p\lambda_p\lambda_p^t,\qquad
 2(m-2)b_p=\sum_{r\sim p} b_r .
```


Indeed substitute the first formula into the exponential coefficient and use squared inner products $`16,4,0`$ for equal, adjacent and disjoint edges. The second formula averages over neighbors. Connectivity forces constant $`b_p`$, leaving just $`E_5`$. This proves exposure. Its exponential thermal growth follows from charge $`8/7>1`$ as in [the general estimate](HairWarmLines.md).

## First unsupported step

Positivity guarantees that one can finish resolving the energy. A generic independently imposed coupling obstructs even the start if one demands compatibility. A specially prepared coupling may allow a complete resolution and still exclude every slow unbounded channel. A principle using stationarity would have to justify a privileged class of preparations, or explain why observers may change to incompatible measurements and why at least one such choice works.

None of these obstructions rules out an abstract existence theorem using more of the field products. They also give no competing complete theory. The four frame examples use only the familiar construction and its thermal counts, independently of the proposed recognition of arbitrary candidates.
