# Can a stable energy measurement pick a direction?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

I found two obstructions to deriving the [adjustable energy](HairMoving.md) from familiar physics. One concerns **which detector one can construct** from geometric operations. The other concerns **how stably a detector works** once constructed. The second gives an energy sharing law for arbitrary local spin-two sources.

* Vacuum modular flows of individual intervals, even with the full stress representation, cannot specify a nonempty set of genuine charge-one detectors. There is an exact ambiguity, already large on weight two.
* For any two distinct divisions, however close, the two tests “is the spectator energy below one?” differ by the maximum possible amount on suitable states. Smoothing the edge of the window does not help. At fixed relative resolution the energy itself varies continuously for every family of divisions.

Neither approach supplies the desired existence principle. These are private deductions for review. They give no counterexample to uniqueness of the full theory.

## An ambiguity even for a set of candidate detectors

Use the hypotheses of [the question](HairMoving.md). Give an observer the vacuum, the Hilbert space, **all** total stress modes, and hence the total thermal states. In a conformal net realization also give the vacuum modular unitaries and modular conjugations for each single interval. Here we use their usual geometric action, including reflection preserving the vacuum stress sector. See [Carpi, Kawahigashi, Longo and Weiner, §3.3 and the VOA construction](https://arxiv.org/pdf/1503.01260#page=20). The argument using just stress modes requires no net hypothesis.

There is a unitary $`W`$ equal to $`+1`$ on the closed total Virasoro vacuum module and $`-1`$ on its orthogonal complement. It preserves **all** this data. The single-interval modular unitaries are Möbius transformations. Real signs on the two reflection-invariant summands commute with the antiunitaries too. The observer does not get the full interval algebras in this experiment.

For a charge-one real stress $`e`$, we have $`(e,\omega)=(e,e)=1/2`$ and $`(\omega,\omega)=12`$. The vacuum module at weight two is just the stress line. Hence


```math
We=\omega/12-e.
```


For any two real stresses $`e,f`$, positivity gives $`2(e,f)=(e_1 f,f)\ge0`$. For every charge-one $`f`$ it follows that


```math
\|We-f\|^2\ \ge\ 11/12.
```


In particular $`We`$ cannot be an actual stress. The same argument with general charge gives strict separation for charges less than half the total.

This also covers direct proposals for producing the spectator test. Write $`K_e=(\omega-e)_1`$ and $`Q_e=\mathbf 1_{[0,1)}(K_e)`$. Then $`Q_e\omega=e`$, since the two pieces have spectator energies zero and two. Thus $`WQ_eW^*`$ is separated in operator norm by at least $`\sqrt{11}/12`$ from **every** genuine charge-one test.

A construction natural in the supplied data has to respect their symmetries, even when its output is a whole set. Equivalently, transport the field products by $`W`$. This gives isomorphic theories with identical supplied data on the same Hilbert space and disjoint sets of genuine charge-one vectors. The obstruction concerns locating even a set consisting only of genuine detectors. A theorem about their abstract existence could still use other facts about the class of allowed products.

Operations involving the full local algebras, a specified nongeometric source with its field products, or modular operators for disconnected regions need a separate analysis.

## The energy sharing law for a local source

Now allow actual local fields. Fix any division. Use $`K`$ for the spectator energy, $`D_s`$ for spectator translation, and $`D`$ for total translation. For a homogeneous field $`a`$ write $`A_m(a)=a_{m+\mathrm{wt}(a)-1}`$, so $`A_{-m}(a)`$ adds total energy $`m`$.

Take a real nonzero $`a\in V_2`$ with $`Ka=k a`$. Thus $`0\le k\le2`$. Excite a fixed homogeneous unit vector $`w`$ by $`A_{-m}(a)`$ and normalize the result. As $`m\to\infty`$ the law of $`K/m`$ converges weakly to


```math
\begin{cases}
  \delta_0 & k=0,\\
  \operatorname{Beta}(2k,4-2k)& 0<k<2,\\
  \delta_1& k=2 .
 \end{cases}
```


The intermediate density is proportional to $`r^{2k-1}(1-r)^{3-2k}`$ on $`0<r<1`$. The initial state need not be a vacuum or a spectator eigenstate. The proof uses locality in the form of the mode commutator and works before imposing holomorphicity or total charge 24. A pulse here means a selected Fourier mode of a local field around the circle. Access by a device confined to a prescribed short interval would require another argument.

**Proof.** Write $`(x)_j`$ for a rising factorial. Since weight one vanishes, both Möbius lowering operators kill $`a`$. Total quasiprimary adjunction gives $`A_{-m}(a)^*=A_m(a)`$. For fixed $`j\ge0`$ and any other fixed vector $`w'`$ of the same grade as $`w`$,


```math
\begin{aligned}
 \langle A_{-m}(a)w,A_{-m}(D_s^j a)w'\rangle
 &= \binom{m+1}{3+j}
       (2k)_j\|a\|^2\langle w,w'\rangle
       +O(m^{2+j}).
\end{aligned}
```


Indeed $`A_m(a)`$ kills $`w'`$ eventually. Commute it across. The term at ordinary product index $`i`$ has coefficient $`\binom{m+1}{i}`$ times a fixed degree-preserving mode of $`a_i D_s^j a`$. The last possible index is $`3+j`$, with vacuum coefficient


```math
\langle D^j a/j!,D_s^j a\rangle=(2k)_j\|a\|^2.
```


This last equality follows by commuting the total Möbius lowering through the spectator translations. Only its spectator part contributes.

For homogeneous $`b`$,


```math
[K,A_{-m}(b)]=A_{-m}(D_s b)+A_{-m}(Kb).
```


Thus in $`K^j A_{-m}(a)w`$ the leading term is $`A_{-m}(D_s^j a)w`$. All the others involve fewer spectator translations applied to $`a`$ and fixed powers of $`K`$ applied to $`w`$. Divide the resulting matrix element by $`m^j\|A_{-m}(a)w\|^2`$. The limiting moments are $`(2k)_j/(4)_j`$. The supports lie in $`[0,1+\mathrm{wt}(w)/m]`$, so these moments suffice.

For a general real spin-two source the limit is the mixture over its $`K`$-components with their relative squared norms. In the cross terms the top vacuum coefficient vanishes by the same lowering calculation and orthogonality. On the vacuum alone one can already see the beta law by expanding the two commuting translations with the binomial theorem. Independence from the starting state is useful below.

## Every proper division gives broad sharing in the charge-24 problem

A pulse of total stress on the vacuum goes entirely to one side or the other. This follows from $`\omega=e+(\omega-e)`$ itself. Its two probabilities are the two charge fractions. Extending this sharp response to all local spin-two perturbations would be wrong for **every** proper division.

In fact, let $`t`$ be half the spectator charge. The [first two weight-two trace identities](https://arxiv.org/pdf/math/0007169#page=16) give


```math
\operatorname{Tr}_{V_2} K(2-K)
 = 2(32814t)-(4620t+5084t^2)
 =5084t(12-t).
```


Since $`k(2-k)\le1`$, at least $`\lceil5084t(12-t)\rceil`$ independent eigenprobes have a continuous limiting distribution with support throughout the interval. Equivalently, sum the limiting expectations of $`r(1-r)`$ over an orthonormal basis of spin-two probes. The answer is $`5084t(12-t)/5`$ by the beta law. This summed measure of energy sharing depends only on the two charges. Locality gives no two-way sharp routing of arbitrary sources even at a minimizing line.

## The absolute energy window is maximally unstable

Let $`e,f`$ be distinct nonzero real stresses. For any fixed function $`0\le g\le1`$ with $`g(0)=1`$ and $`g(x)\to0`$ as $`x\to+\infty`$,


```math
\|g(K_e)-g(K_f)\|=1 .
```


The usual spectral calculus can be taken grade by grade. This includes $`Q`$, a fixed soft threshold, and any positive inverse-temperature exponential.

To prove this, put $`K=K_f`$, let $`a`$ be the projection of the **vector** $`e`$ onto $`\ker K`$, and set $`\rho=\|a\|^2/\|e\|^2`$. We may arrange $`\rho<1`$ by interchanging the two stresses. Indeed $`Ke=0`$ would give $`(e,\omega-f)=0`$ by pairing with $`\omega-f`$. If the reverse also held, then $`\|e\|^2=(e,f)=\|f\|^2`$.

Start with the vacuum. At each step apply $`A_{-m}(e)`$ for a sufficiently large new $`m`$ and normalize. All states have $`K_e=0`$. For **any fixed** $`B>0`$, put $`P=\mathbf 1_{[0,B)}(K)`$. For the current unit state $`w`$ the next probability satisfies


```math
\lim_{m\to\infty}
 \frac{\|P A_{-m}(e)w\|^2}{\|A_{-m}(e)w\|^2}
 =\rho\,\|Pw\|^2.
```


For each strictly positive $`k`$ component the probability tends to zero by the sharing law, since its limit has no atom at zero. There are only finitely many components. For the zero component $`D_s a=0`$ by the Möbius norm identity, so its modes commute with $`K`$. Its contribution follows from the $`j=0`$ norm estimate with input $`Pw`$.

After $`l`$ steps the probability can therefore be made arbitrarily close to $`\rho^l`$. These are successive limits. No uniform control over a growing input grade is needed. Take $`B`$ large enough that $`g`$ is small beyond it, then take $`l`$ large. The two expectations approach one and zero. The reverse norm bound follows because both effects lie between zero and the identity.

This is a worst-case statement over **all** energies. At bounded grade a continuous filter varies continuously. Even a fixed bound $`E`$ on the mean total energy restores uniform continuity of its expectation along a compact path. All effects preserve total grade. Dropping grades above $`M`$ costs at most $`E/M`$ in any expectation by positivity, leaving a finite matrix. This argument for continuous filters makes no continuity assertion for an eigenvalue crossing a sharp threshold.

There is also a resolution that works without any preparation bound. The map


```math
e\longmapsto K_e(1+L_0)^{-1}
```


is norm continuous on the stresses. Each $`e_1(1+L_0)^{-1}`$ is bounded by positivity of the complementary energy. Choose a basis of stresses for their finite-dimensional span and use linearity. Thus continuous functions of this relative reading also vary continuously in norm. Fixed absolute tolerance excludes all genuine motion if uniform stability on all states is required. Fixed relative tolerance with a continuous response admits every moving family, including the planes of charge two with exponentially many fresh states.

## Even discarding descendants does not repair uniform stability in Moonshine

Within one Leech presentation take distinct lines $`u,v`$ at acute or right angle $`\theta`$. On the zero-momentum oscillator space, passing the spectator test means that every oscillator lies on the measured line. For the normalized state of $`n`$ identical frequency-one oscillators on $`u`$, $`n`$ positive and even, the pass probability on $`v`$ is exactly $`\cos^{2n}\theta`$. This gives a concrete scale $`n\theta^2`$ for losing agreement on these states.

Now use instead the normalized even oscillator **primary** of spin $`j`$ on $`u`$, $`j`$ positive and even, at energy $`j^2`$. See [the rank-one construction](HairEnergyReason.md). Every oscillator monomial occurring in this state has at least $`j`$ factors. To see this, use the auxiliary level-one root theory of that line. The span of products of $`r`$ current modes on its vacuum has only spins at most $`r`$, by equivariance and the spin-one current representation. The spin-$`j`$ state is orthogonal to every shorter monomial. Oscillator occupation monomials are mutually orthogonal.

Projecting to purely longitudinal oscillators on $`v`$ multiplies each such monomial by $`\cos^r\theta`$ in the corresponding occupation basis. The probability is at most $`\cos^{2j}\theta`$. Further projection to first-part primaries can only decrease it. On $`u`$ the state already passes both tests. Consequently even the projections onto the spaces counted by [the sparse spectrum problem](HairSparseLine.md), summed over all grades, are at norm distance one. No lattice momentum resonance or crossing at the window edge is needed.

## What a mechanism would still need

Continuity of a local spin-two coupling is compatible with much larger movable contributions. Uniform continuity of everything its arbitrarily energetic users can resolve fails even for neighboring lines in the desired example. The high-frequency proof uses descendants to establish the general obstruction, and the last example separately tests genuine primaries.

An argument from geometry would need input sensitive to field multiplication outside the total vacuum stress sector. A stability argument would need a physically justified restriction on preparations or resolution, together with a reason it distinguishes the one-dimensional contribution from a plane. I know no implication from the usual locality, interval modular action, or either stability requirement to the existence of the proposed division.
