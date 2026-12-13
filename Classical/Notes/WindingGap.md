# What a gap for wrapped strings determines

[Overview](../CircleAndMonster.md) · [Where the extra symmetries come from](TwoDescriptions.md) · [Exact checks](shifted_circle.py)

**Classical proof for review · 12 December 2026.** This is an AI-generated argument in a specified family of chiral theories. It uses established cyclic orbifold theorems. The mathematical criterion below is exact for the stated spectrum. Its interpretation uses free strings. The choice to demand the gap is a separate physical assumption.

## The result

Consider a positive, type-zero cyclic orbifold of order $n>1$ of a strongly rational holomorphic vertex operator algebra $V$ of central charge 24. Write $Y$ for the orbifold. The two axes of its usual sector table are the original and orbifold theories. Define $A=\dim V_1$ and $B=\dim Y_1$, the numbers of currents at the two ends.

For the shifted-circle spectrum below, the following conditions are equivalent.

1. There is a positive lower bound on the excitation energy of **every** single-string BPS mode of nonzero winding, uniform over all radii.
2. $A>0$ and $B=0$.
3. $V$ is the Leech lattice theory and $Y$ is Moonshine, in that order.

When these hold the exact lower bound is $\sqrt{2/n}$ in the units below. Thus the largest possible bound is 1. The unique maximizing twist up to conjugacy is Leech inversion. Many twists give the same endpoint.

There is a companion result. If **both** ends have no currents then there is exactly one positive-winding charge pair at which a mode reaches zero at a finite radius, with internal multiplicity one. It has winding 1 and momentum label $-1$, even for composite $n$. The two internal theories are isomorphic by reflection. This does not identify an arbitrary currentless theory with Moonshine.

## The spectrum being tested

Take the sector table $W_{a,j}$ of $U=V^g$, with $a,j$ modulo $n$. The first index specifies the twist $g^a$ and the second the normalized eigenphase. We use the split labeling with fusion by addition, weight residue $aj/n$, and strictly positive lowest weight in every sector other than the vacuum sector. Here strong rationality includes CFT type and self-contragredience. The two axes are

$$
V=\bigoplus_j W_{0,j},\qquad Y=\bigoplus_a W_{a,0}.
$$

See [van Ekeren, Möller and Scheithauer, Theorems 5.13–5.16](https://arxiv.org/pdf/1507.08142#page=18) and [Möller and Scheithauer, §3.3](https://arxiv.org/pdf/1910.04947#page=11). In the reverse table we interchange the indices. Simultaneous negation gives contragredient modules of equal graded dimension.

In the physical model combine the action of $g$ with a translation by one $n$th of a covering circle of radius $nr$. A single turn around the quotient circle of radius $r$ implements the twist. Use a factorized heterotic model with an untwisted right-moving supersymmetric ground sector, periodic supersymmetry, no further Wilson lines and zero string coupling. The multiplicity below counts the internal left states, with the common right-moving degeneracy suppressed.

For integer winding and momentum labels $(w,m)$ the excitation energy and internal multiplicity are

$$
E_r(w,m)=\frac{1}{\sqrt{2}}\left|\frac{m}{nr}+wr\right|,
\qquad N(w,m)=\dim W_{w,m}[1+wm/n].
$$

Brackets denote exact conformal weight. Only the sector labels are reduced modulo $n$. The momentum in quotient units is $m/n$. We count a branch and its conjugate once by taking $w>0$. The absolute value allows the choice of creation operator to change when a frequency changes sign. Approaching zero from the positive-frequency side suffices for all the arguments.

These are the level-matching and projection rules of [Paquette, Persson and Volpato, equations (5.44)–(5.47)](https://arxiv.org/pdf/1601.05412#page=36), written with the quotient radius. The formulas define the spectral question for any table above, independently of the construction of a string background. They concern energy **differences**. Vacuum charges do not enter them.

Exchanging $w,m$ and replacing $r$ by $1/(nr)$ preserves the frequency. Interchanging the two sector labels preserves the multiplicities in the dual presentation. At large radius the light tower with $w=0$ reads the currents of $V$. At small radius the tower with $m=0$ reads those of $Y$. Compare [PPV, equations (4.48)–(4.51)](https://arxiv.org/pdf/1601.05412#page=25), [the order-two example](https://arxiv.org/pdf/1601.05412#page=44) and [Carnahan, Proposition 7.2](https://arxiv.org/pdf/1707.02954#page=15) for the charge exchange on the twisted Lie algebras.

## The short argument

A current of $Y$ gives a branch $m=0$ with $1\le w\le n$, choosing $w=n$ for the zero row. Its energy tends to zero as $r$ shrinks. A positive uniform gap therefore requires $B=0$.

The only remaining threat is a mode with opposite signs of momentum and winding. Put

$$
M_{a,d}=\dim W_{a,-d}[1-ad/n],\qquad a,d>0,\quad ad < n .
$$

These are exactly the possibilities. Negative weight is impossible. Weight zero would require both labels divisible by $n$ and $ad=n$, impossible for $n>1$. A nonzero entry reaches zero energy at $r^2=d/(na)$. Every mode with $wm>0$ has $E_r\ge\sqrt{2wm/n}$.

Here is the key identity when $B=0$, proved below.

$$
\boxed{\frac{A}{24}+\sum_{a,d}a M_{a,d}=1.}
$$

If there is a gap, every crossing multiplicity vanishes, so $A=24$. Conversely if $A>0$ and $B=0$, the sum is a nonnegative integer strictly below 1. It vanishes. This proves the equivalence of the first two conditions.

[Dong and Mason, Theorem 3 and Case 3](https://arxiv.org/pdf/math/0203005#page=7) identify a source with 24 currents as the Leech theory. No current is fixed since $W_{0,0}$ lies in $Y$. The induced lattice isometry is fixed-point-free. All lifts are conjugate and have the same order as the isometry, as detailed in [the paper, §2](../../PaperProof.md#2-the-minimum).

Write $c_j=\dim W_{0,j}[1]$. With no invariant directions the twisted ground weight has only the oscillator term [MS, §3.1](https://arxiv.org/pdf/1910.04947#page=9),

$$
h_g=\frac{1}{4n^2}\sum_{j=0}^{n-1}j(n-j)c_j.
$$

Every state of the generator twist of weight $h$ gives an allowed $w=1$ mode with $m=n(h-1)$, because its weight residue gives precisely the required phase. Thus a gap implies $h_g>1$. This is the no-massless-states condition of [Carnahan, §2 and Theorem 4.5](https://arxiv.org/pdf/1707.02954#page=10), which identifies the orbifold as Moonshine. One can instead use the prime subdivision and reflection in [the paper, §§3–5](../../PaperProof.md#3-subdivide-only-for-the-detour-question) and the currentless case below. The converse follows at once from the two current counts.

The forward identity below now reads $0=24+24n(1-h_g)$. Thus $h_g=1+1/n$, and $(1,1)$ attains the bound at $r=1/\sqrt n$. Maximizing the bound forces $n=2$. A fixed-point-free involution is $-1$ on all 24 currents. Its orbifold is the original Frenkel–Lepowsky–Meurman construction. This derivation assumes no choice of involution at the start.

## The identity at arbitrary order

Set

$$
P=\sum_{j=0}^{n-1}c_j\left(1-\frac{6j(n-j)}{n^2}\right),
\qquad S=\sum_{a,d>0,\ ad < n} d M_{a,d}.
$$

We claim

$$
\boxed{B=24+nP-24S.}
$$

The reverse table weights the same multiplicities by $a$ instead of $d$, since $W_{-d,a}$ and $W_{d,-a}$ are contragredient. If $B=0$, the reverse value of $P$ vanishes. This gives the short identity above. For that special case one can skip the horizontal Fourier calculation below by starting on the currentless side.

**Proof.** Let $\zeta=\exp(2\pi i/n)$ and $q=\exp(2\pi i\tau)$. Form

$$
T_{a,b}=\sum_j\zeta^{bj}\operatorname{tr}_{W_{a,j}}q^{L_0-1},
\qquad
F(\tau)=\sum_{(a,b)\ne(0,0)} T_{a,b}(\tau)
 \frac{\wp((a\tau+b)/n;\tau)}{(2\pi i)^2}.
$$

The sum runs over all nonzero pairs modulo $n$, including nonprimitive pairs. The split modular formulas send the traces under inversion and translation to the labels $(b,-a)$ and $(a,b+a)$ respectively. The torsion values follow the same permutations with weight two. Hence $F$ is holomorphic in the upper half-plane, modular of weight two for the full modular group and meromorphic at the cusp. Its constant term vanishes by the residue theorem applied to $F(\tau)\,d\tau$ on the compact modular curve. This is the pairing used in [the prime proof](../../PaperProof.md#6-prime-moves-between-quiet-theories), now retaining the weights on both axes.

With $x=\exp(2\pi i z)$ the [Weierstrass expansion](https://dlmf.nist.gov/23.8#E1) is

$$
\frac{\wp(z;\tau)}{(2\pi i)^2}
=\frac1{12}+\frac{x}{(1-x)^2}
+\sum_{k,d\ge1}d\,q^{kd}(x^d+x^{-d}-2).
$$

There are four contributions to the constant.

1. **Vacuum.** For $a=0$ and $b\ne0$ the vacuum multiplies the first coefficient. Summing $\zeta^b+\zeta^{-b}-2$ gives $-2n$.
2. **Original currents.** For $a=0$ the horizontal constant against phase $j$ is

$$
\sum_{b=1}^{n-1}\zeta^{bj}\left(\frac1{12}+\frac{\zeta^b}{(1-\zeta^b)^2}\right)
=\frac{n}{12}\delta_{j0}-\frac{n^2}{12}+\frac{j(n-j)}2.
$$

To check the last two terms, omit the $1/12$ inside the sum. The resulting cyclic sequence has second difference $n\delta_{j0}-1$ and mean zero. The quadratic $-(n^2-1)/12+j(n-j)/2$ satisfies both conditions, which determine the sequence. Summing the displayed formula against $c_j$ gives $(nc_0-n^2P)/12$.

3. **Other weight-one states.** For $0 < a < n$ the Weierstrass constant is $1/12$. Summing over $b$ kills every phase except $j=0$, even when $aj=0$ modulo $n$ for a nonzero $j$. The result is $n(B-c_0)/12$.
4. **Other poles.** For $0 < a < n$ put $x=q^{a/n}\zeta^b$. Below exponent 1 the positive exponents come from $d x^d$ and $d(q/x)^d$. In the first series the trace needs weight $1-ad/n$. Summing over $b$ requires **exactly** $j=-d$ modulo $n$. This contributes $nS$. The second series contributes another $nS$ by simultaneous negation, including when a label is its own opposite. No division by $a$ modulo $n$ occurs.

Thus $0=-2n+n(B-nP)/12+2nS$, as required.

The closest general comparison is [Möller and Scheithauer, Proposition 5.1, Theorem 5.3 and Proposition 5.5](https://arxiv.org/pdf/1910.04947#page=23). Their dimension formula is organized by powers and a remainder. We keep a chosen generator and count only the entries with actual integer charges $a,-d$ and $ad < n$. An arbitrary polar entry need not be one of these. We make no claim of priority for this calculation.

## What happens if both ends have no currents?

For $A=B=0$ the two formulas give $\sum dM_{a,d}=\sum aM_{a,d}=1$. Nonnegative integrality forces $M_{1,1}=1$ and all other crossing terms zero. There cannot be a lower generator weight, since it would yield another $M_{1,d}$.

The unique crossing has precisely the weight $1-1/n$ needed for [the reflection in §4](../../PaperProof.md#4-the-mirror-interchanges-both-labels). It follows directly that $V\cong Y$. There is no need to subdivide a currentless-to-currentless move into prime moves. See also [Volpato, Theorem 2](https://arxiv.org/pdf/2609.03043#page=10) for the reflection starting with a subunit weight.

This gives a short alternative use of the argument. At central charge 24, any cyclic step ending without currents either preserves the isomorphism class or starts at Leech. In the latter case the proof above gives Moonshine. Earlier work already obtains the conclusion for connected theories, as discussed in [the paper](../../PaperProof.md#the-short-literature-proof-for-detours). The contribution here is the direct count at arbitrary order.

## Physical checks and limitations

**A diagnostic from the large circle.** In the chiral Conway convention of [Harrison, Paquette, Persson and Volpato, Appendix A.2](https://arxiv.org/pdf/2107.03507#page=63), a periodic real chiral fermion of the appropriate sign contributes $1/24$ to the vacuum momentum, and an antiperiodic one contributes $-1/48$. For a conjugate pair of phases $x,1-x$, summing the two shifted oscillator towers by Hurwitz zeta regularization gives $B_2(x)/2$ per pair, where $B_2(x)=x^2-x+1/6$. There are 24 copies per current. Thus their large-radius massless-sector contribution in quotient units is exactly $P$. This interpretation depends on the right sector and the choice of chirality. The mathematical identity needs neither.

For a Leech twist with no fixed currents, $P=24(1-h_g)$. The first allowed momentum label at winding one is $m_{\min}=n(h_g-1)=-nP/24$. In this setting the sign $P<0$ already suffices for the full gap. Indeed $n(h_g-1)$ is then a positive integer and $B=24-24n(h_g-1)-24S\ge0$ forces it to be 1 and $S=B=0$.

| Leech action | Ground weight | $P$ | First momentum label | Uniform wound gap |
|---|---:|---:|---:|---:|
| Inversion | $3/2$ | $-12$ | $1$ | $1$ |
| Fixed-point-free order three | $4/3$ | $-8$ | $1$ | $\sqrt{2/3}$ |
| Negative of the order-three isometry | $5/6$ | $4$ | $-1$ | $0$ |

More generally a fixed-point-free prime order $p$ has each nontrivial eigenphase $24/(p-1)$ times by rationality. The oscillator sum gives $1+1/p$. The possible primes are $2,3,5,7,13$. Compare [Abe, Lam and Yamada](https://arxiv.org/pdf/1705.09022#page=9). Composite orders require care. The last line of the table has no fixed direction even for any nonidentity power, yet the gap closes. The [resulting reflection](TwoDescriptions.md) identifies the two intermediate constructions.

**Ordinary T-duality.** On the ordinary circle the uncorrected large-radius pairs of vacuum winding and momentum are $(0,24)$ and $(-24,0)$ in the same right-moving convention. Even their absolute values give insufficient information. At a nonzero null charge the internal multiplicity is the current count. With the 24 right-moving states this means 576 versus zero. A charge swap cannot equate the two spectra. Inversion on the shifted circle changes the Leech current moding. Its vacuum contribution is $-12$ in quotient units, or $-24$ in the integer momentum label. The sign and factor of two matter.

**Scope.** The winding gap leaves unwound momentum modes that become arbitrarily light at large radius. Reversing which circle is called the original exchanges the sectors being tested. Requiring a winding gap in **both** presentations is impossible. The criterion concerns the free protected spectrum, without interactions or backreaction. The [two-form source in the uncompactified Moonshine background](PhysicalControls.md#the-extra-check-that-changes-the-interpretation) still requires compensating strings in the specified chiral model. The calculation gives no requirement that a physical vacuum maximize the gap.

## Why matching state counts would not have worked

There is a tempting shortcut on the ordinary circles. At zero Wilson lines the denominator products have equal exponents whenever momentum and winding are both nonzero. The additional factors in the Leech calculation are concentrated on the axes. See [Harrison et al., equations (5.23)–(5.25)](https://arxiv.org/pdf/2107.03507#page=38). Could we discard those axes and identify the remaining Lie brackets?

Even the part with both coordinates **strictly positive** fails this test. In the fake Monster Lie algebra use norm $\lambda^2-2wm$ and take the 23 roots

$$
r_i=(1,1,\sqrt{2}(e_1+e_i)),\qquad 2\le i\le24.
$$

The last coordinates are [Leech vectors](https://arxiv.org/pdf/2102.08163#page=2). Each root has norm two and different roots are orthogonal. Every sum of two distinct ones has norm four, outside [the root support](https://arxiv.org/pdf/math/9805123#page=16). Thus the corresponding 23 independent root vectors of charge $(1,1)$ commute.

In the Monster Lie algebra this whole degree lies among the free generators of the positive free Lie algebra by [Jurisich, Theorem 5.2 and the grading on p. 24](https://arxiv.org/pdf/1311.3258#page=24) and [Corollary 6.1](https://arxiv.org/pdf/1311.3258#page=34). Two independent vectors in that degree have nonzero bracket in degree $(2,2)$. Both inputs and the output have positive charges, so removal of the axes cannot fix the difference. The actual duality uses twisted sectors.

## How to reproduce the checks

Run from the Classical directory with Python 3.9 or later.

~~~sh
python3 -B Notes/shifted_circle.py
~~~

The [script](shifted_circle.py) shifts one factor of $E_8^3$ by $v/n$, with $v^2=2n$ and a root pairing to 1. This gives a genuine order-$n$ example. In row $a$ enumerate all $x\in E_8$ with $\|x+av/n\|^2/2\le1$. The phase is $(x,v)+a$ modulo $n$, as follows by expanding the norm and using the split labels. The unshifted currents include eight oscillators and 496 states from the other two factors. Both axes have 744 currents by direct counting.

The script checks both directions for every choice of generator at each order 2 through 24, giving **358 identities**. At orders 4, 6, 12 and 24 the tables contain respectively 72, 192, 378 and 620 weight-one states off the two axes. These examples test the cancellation that a prime-only calculation misses. The script also checks the Leech energies and a few finite calculations from the companion note. It does not verify the imported theorems or the full proof.
