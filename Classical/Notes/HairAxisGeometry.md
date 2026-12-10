# Where the moving charge-one stresses meet

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private independent check. I take the local implication of [HairSingleFlex](HairSingleFlex.md) and the recognition and sign construction of [HairOneAxis](HairOneAxis.md) as inputs. The additional trace argument works. It determines the original even oscillator subalgebra as well as its stress.

**Result.** In unitary Moonshine the real charge-one Virasoro vectors that are limits of other real Virasoro vectors form a finite union of embedded real projective spaces of dimension 23, one for each conjugate of the FLM sign. On each space the exceptional points are precisely the directions of Leech vectors of squared length eight. At each exceptional point exactly three spaces meet, with pairwise orthogonal tangent spaces. Every other point belongs to just one space.

Whenever two spaces meet, they share exactly 24 points. The corresponding stresses come from an orthogonal frame, and the same third space passes through all 24 points.

Here real means fixed by PCT. Movement in the conclusion can always be taken within charge one. The result makes no claim about isolated stresses. In any unitary strongly rational holomorphic theory at charge 24 without currents, a single such limit already forces Moonshine by the two inputs above.

## 1. Allow a spectator insertion in the pole test

Let $`H=M(1)^+`$ be the compatible unitary rank-one even oscillator copy with stress $`e`$. Use the four full oscillator traces, weights and signs of [the pole audit](HairPoleReview.md). Write $`F_{ab}(u,\tau)`$ for the same sum with $`o(u)`$ inserted, $`u\in H`$. In particular $`F_{ab}(\mathbf1,\tau)=F_{ab}(\tau)`$. I get, at full square-bracket weight $`r`$,

```math
\tau^{-r}F_{ab}(u,-1/\tau)=F_{ba}(u,\tau).                 \tag{1}
```

It matters that the extra state stays at a separate point when the two probes collide. Putting it at one of the probes would allow other contractions to contribute to the pole.

Here is a proof using only current insertions. For even $`N`$ form the iterated bracket series


```math
B_N(\mathbf z)=Y[h,z_1]\cdots Y[h,z_N]\mathbf1,\qquad
 G_N(\mathbf z,\tau)=\operatorname{Tr}_V o(B_N(\mathbf z))q^{L_0-1}.
```


The formal current $`h`$ has $`h_1h=\mathbf1`$. Every coefficient of $`B_N`$ is an actual even state of $`V`$. The coefficient of $`\prod z_i^{k_i}`$ has bracket weight $`N+\sum k_i`$, since the complementary action commutes. [Zhu one-point modularity](https://doi.org/10.1090/S0894-0347-96-00182-8) in the holomorphic theory gives


```math
G_N(\mathbf z/\tau,-1/\tau)=\tau^N G_N(\mathbf z,\tau).      \tag{2}
```


The scalar is fixed by the vacuum at $`\tau=i`$. There is no modularity assertion about an individual missing current.

Write $`G_{ab,N}=F_{ab}(B_N,\tau)`$. Then $`G_N=\sum_{ab}G_{ab,N}`$. In a full signed oscillator trace the normalized meromorphic realization of $`B_N`$ is the sum over partial pairings of the labels. Give every singleton the scalar momentum $`\lambda`$ (zero outside the nonzero momentum case) and every pair $`i,j`$ the factor


```math
K_{ab}(z_i-z_j)=\sum_{\ell\in\mathbb Z}(-1)^{b\ell}
 D_a(z_i-z_j-2\pi i\ell\tau),\qquad
 D_a(t)=\frac{\cosh(at/2)}{4\sinh^2(t/2)}.
```


Multiply back by the full signed partition function, complementary shift and the coefficient used in $`F_{ab}`$. In particular a parity projection is expanded **before** computing the contractions.

For clarity there are two separate checks of this realization.

* In homogeneous cylinder fields $`X(h,x)=xY(h,x)`$, a positive mode $`h_d`$ has commutator $`d`$ with $`h_{-d}`$. In the normalized signed trace put $`v=(-1)^bq^d`$. The occupation variable has generating sum $`(1-v)^{-1}`$, so its $`k`$th falling factorial has mean $`k!(v/(1-v))^k`$. Thus a normally ordered product with $`k`$ creations and $`k`$ annihilations contributes the sum over all their pairings, each worth $`dv/(1-v)`$. Unmatched nonzero modes give zero. Commuting an earlier annihilator through a later creator adds the vacuum contraction $`d`$. Different frequencies factor. This proves the partial-pairing formula even with the signed trace. Summing the two ordered terms at a pair gives


```math
\sum_{d>0,\ d\in\mathbb Z+a/2}
 d\,\frac{e^{-dt}+(-1)^bq^d e^{dt}}{1-(-1)^bq^d}
 = K_{ab}(t),\qquad 0<\Re t<2\pi\Im\tau.
```


* Locally the product $`\prod_i X(h,e^{z_i}x)`$ expands to $`X(B_N(\mathbf z),x)`$ in nested order $`|z_1|>\cdots>|z_N|`$ near zero. Apply [Doyon–Lepowsky–Milas, Theorem 4.7, (4.16)](https://arxiv.org/pdf/math/0311151#page=36) from the innermost slot out, starting with $`X(\mathbf1,x)`$. For each fixed coefficient of the inner iterate, multiply by the required clearing factor before substitution, take the branch $`(e^{z_i}x)^{1/2}=e^{z_i/2}x^{1/2}`$ and cancel the resulting factor in Laurent series. This choice gives the same bracket at each step even if the inner coefficient is odd. Taking degree zero in $`x`$ gives exactly $`o`$ on ordinary homogeneous pieces. In particular this argument retains the twisted vacuum correction.

One can match the expansions first on each occupation diagonal. Commuting to normal order gives vacuum contractions $`D_a`$ in the radially ordered region and a finite remainder of normally ordered matrix elements on that diagonal. Thus the cleared substitutions above are ordinary Laurent expansions there. The thermal corrections are normally convergent near zero with all derivatives. Choose small ordered positive real parts for the initial expansion. Away from period collisions the image sums converge normally. On compact nome sets in the upper half-plane the absolute oscillator factors are bounded. Passing from projected to full traces costs at most one unit in lowest weight. If a copy starts at total weight $`m`$, then $`|\lambda|^2\le 2m`$ by unitarity and the two nonnegative commuting energies. At most $`N`$ momentum factors occur. The multiplicity sum is therefore bounded locally by a polynomially weighted convergent character, using a slightly larger absolute nome. These checks identify (2) with an equality of meromorphic functions.

Keep the spectator positions fixed away from collisions. On
$`z_1-z_2=2\pi i(m+n\tau)`$ only the mutual contraction of labels 1 and 2 can give a pole. Its double coefficient in $`G_N`$ is


```math
\sum_{a,b}(-1)^{am+bn}G_{ab,N-2}(z_3,\ldots,z_N,\tau).
```


The period indices on the left of (2) become $`(n,-m)`$. The double pole contributes a factor $`\tau^2`$ there. Inverting the four sign sums gives the exchange $`ab\leftrightarrow ba`$ on the remaining germs, with weight $`N-2`$. Reading their Laurent coefficients proves (1). Indeed the bracket creation monomials of even length span $`H`$, by the triangular change of coordinates from ordinary creation monomials. Only lengths zero, two and four will be needed for the spectators. Thus six currents in all suffice.

Equivalently one can work with $`Y[h,z]Y[h,w]u`$ as proposed. Take coefficients in the spectators first, keeping $`w`$ away from the period lattice of the spectator origin. Contractions involving a spectator are regular at a generic translated collision of $`z,w`$. This explains why no extra derivative term enters (1).

## 2. The restored currents see the original insertions

Let $`s`$ be the involution acting negatively exactly on the half-moded types. By [the recognition argument](HairOneAxis.md) it is conjugate under the resulting identification to the FLM sign, and its reverse orbifold is $`W=V_\Lambda`$. The common algebra is $`V^s=V_\Lambda^+`$. The 24 currents of $`W`$ are the bottom of $`V(s)`$ at weight one.

The normalization now matters. Apply the type-zero $`S`$ matrix of [van Ekeren, Möller and Scheithauer, Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18) to the one-point functions of $`V^s`$ with $`u\in H`$. Subtract the row for $`(0,1)`$ from that for $`(0,0)`$. This gives coefficient one on both twisted columns and zero elsewhere. Hence the trace on $`V(s)`$ equals the weight-$`r`$ inversion of the $`s`$-twined trace. By (1) it equals


```math
F_{00}(u)-F_{01}(u)+F_{10}(u)-F_{11}(u).
```


Decompose an ordinary state into bracket weights **before** inversion, then add the answers. On the right this just exchanges both oscillator parities with the original complementary shifts. At weight one the vacuum copy supplies the odd oscillator top. Only initially weight-two odd ordinary copies can contribute further, each giving a vacuum top. The total dimension determines their number. Thus for every $`u\in H`$,


```math
\operatorname{Tr}_{W_1}o(u)
 =\operatorname{Tr}_{M^-_{\rm top}}o(u)
 +23\operatorname{Tr}_{M^+_{\rm top}}o(u).                    \tag{3}
```


This conclusion concerns actual one-point traces. No branching isomorphism has been assumed.

All of $`W_1`$ is annihilated by strictly degree-lowering $`H`$ modes, since those preserve the added summand and it starts at one. Therefore the ordinary Zhu product acts there by composition, as it does on the two comparison tops. This also follows directly from the top-level mode identity using total weight minus one as the nonnegative module grading on the added summand. With $`E=e_1|_{W_1}`$ apply (3) to $`e`$ and then to


```math
e*e=e_{-1}e+2e_0e+e_1e.
```


The two tops see $`e_1`$ as one and zero respectively. Consequently


```math
\operatorname{Tr} E=\operatorname{Tr}E^2=1.       \tag{4}
```

## 3. Two norm equalities identify the copy

Use the standard compact FLM structure, compatible on the common summand with the compact Leech structure, as in [Dong–Lin, §4.5](https://arxiv.org/pdf/1308.2361#page=26). The identification of the pair with FLM preserves PCT. Indeed the full automorphism group of Moonshine is finite, so [Carpi–Kawahigashi–Longo–Weiner, Theorem 5.21](https://arxiv.org/pdf/1503.01260#page=41) gives uniqueness of the normalized invariant scalar product and commutation of all automorphisms with PCT. We only need the standard real structure on the common summand.

Take orthonormal lattice currents $`h_i`$ negated by PCT, with $`(h_i)_1 h_j=\delta_{ij}\mathbf1`$. In $`V_\Lambda^+`$ the stress has the orthogonal decomposition


```math
e=Q(A)+p,\qquad Q(A)=\tfrac12\sum_{ij} A_{ij}h_i(-1)h_j(-1)\mathbf1,
```


where $`A`$ is real symmetric and $`p`$ consists of norm-four momenta. The derivative currents are odd. Momentum terms have zero grading-preserving action on $`W_1`$, which has only zero momentum. A single contraction gives $`E=A`$ and two give $`\|Q(A)\|^2=\operatorname{Tr}(A^2)/2`$. By (4) this exhausts $`\|e\|^2=1/2`$. Hence $`p=0`$. Now $`Q(A)_1Q(A)=2Q(A^2)`$, so $`A^2=A`$. Its trace is one. We have proved


```math
e=\tfrac12 h(-1)^2\mathbf1
```


for a real lattice-space unit $`h`$ determined up to sign. No higher Zhu moments are required.

We can also identify the **given copy**. In the abstract oscillator take the real weight-four primary


```math
J=\left(h(-1)^4-2h(-3)h(-1)+\tfrac32 h(-2)^2\right)\mathbf1.
```


Write $`j`$ for its image under the given inclusion and $`J_h`$ for the standard polynomial along the recovered current. Both have squared norm 54. On the vacuum top $`o(J)`$ vanishes. On the odd top it acts by $`-6`$. Indeed only the second term survives, with the factor $`\binom{3}{2}`$ from differentiating the annihilating mode twice and dividing by two. By (3) the trace of $`o(j)`$ on the currents is $`-6`$. The same holds for $`J_h`$, since it kills transverse currents.

The complementary energy of $`j`$ is zero. In the zero-momentum summand this allows only oscillators along $`h`$. The even weight-four primary there spans the line of $`J_h`$. Every nonzero momentum has zero trace on $`W_1`$. The coefficient of $`J_h`$ in $`j`$ is thus exactly one. Positivity and the equal norms force $`j=J_h`$. By [Dong–Griess, Theorem 2.7](https://arxiv.org/pdf/q-alg/9710017#page=7), the stress and quartic generate $`M(1)^+`$. This proves equality of the two copies even in the presence of other pure quartic primaries.

## 4. One projective space for each sign

Fix a conjugate $`s`$ of the FLM sign and choose one identification of the pair with the standard pair. All copies with sign $`s`$ can be tested in this **same** Leech extension. Its added summand is the integral part of the unique $`s`$-twisted module, so all the fixed-algebra actions used in (3) agree. By §3 these copies are exactly the standard lines, once the converse below is checked.

For any real line in this Leech space the corresponding even oscillator has sign $`s`$. The untwisted Leech summand restricts along that line to ordinary momentum and parity modules. In the FLM twisted summand all oscillators along the line are half-moded, and projection to the chosen total parity retains only half-moded types. The sign is intrinsic to the copy. For example the two half-moded types are distinguished among the irreducibles by their graded characters. At top weight $`1/16`$ the even half-moded character has four states at relative level three, versus three in the Fock character. At $`9/16`$ the odd one has two at relative level one, versus one.

Thus the subset for $`s`$ is independent of identification. Its parametrization is the rank-one projector embedding of $`\mathbb{RP}^{23}`$ into the real weight-two space. Every point moves by rotating the line. Conversely [HairSingleFlex](HairSingleFlex.md) gives such a copy at every moving stress. For a given stress there is exactly one copy per incident sign. This reduces intersections to a question entirely within the pure charge-one subalgebra.

## 5. Exactly three spaces meet in a norm-eight direction

Work in one of the projective spaces, with the unit $`h`$ fixed. Any other compatible copy with this stress has complementary energy zero. In the twisted FLM summand the 23 transverse bosons contribute at least $`23/16`$, so no such state occurs there. In $`V_\Lambda^+`$ the zero complementary energy algebra consists precisely of the oscillators along $`h`$ and momenta in $`\Lambda\cap\mathbb R h`$, with simultaneous inversion imposed.

Its weight-four primary space always contains $`J_h`$. A nonzero momentum of squared length $`d\le8`$ could add a primary only for $`d=4,6,8`$. At $`d=6`$ the relative level one is just translation. At $`d=4`$ the relative level two is spanned by the two Virasoro descendants. Indeed at highest weight two and charge one their Gram matrix in the order $`L_{-2},L_{-1}^2`$ has entries $`17/2,12,40`$ on and above the diagonal and nonzero determinant. This exhausts the two Fock states. Inversion combines opposite momenta into one copy. Thus the only extra line occurs at $`d=8`$, given by the invariant exponential $`X`$ of momenta $`\pm\alpha`$. Without it the generator theorem gives uniqueness and hence a single incident space.

In the exceptional case $`\alpha`$ is primitive by the Leech minimum. The pure algebra is $`V_{\mathbb Z\alpha}^+`$. Write $`\alpha=2\beta`$ in an auxiliary rank-one root theory of squared root length two. Then the pure algebra is the Klein four fixed algebra there. A half-turn about the Cartan axis restricts momentum to even multiples of $`\beta`$ and a perpendicular half-turn implements inversion. Use compact rotations and the standard unitary identification, adjusting the inversion lift by a unit phase if needed. See also [Dong–Griess on the squared-length-eight case](https://arxiv.org/pdf/q-alg/9710017#page=11).

The three perpendicular coordinate axes of this root theory each give a real even oscillator copy with the common stress. The weight-four primary representation of the root theory is spin two, the traceless symmetric matrices. This follows also from the rank-one decomposition in Dong–Griess, where the multiplicity at Virasoro top four is the five-dimensional rotation representation. Klein invariants are the diagonal traceless plane $`D`$. The normalizer permutes its three coordinates. The normalized quartics of the three copies correspond to the three permutations of a common multiple of $`(2,-1,-1)`$, by axial symmetry. They span distinct lines and have mutual normalized inner product $`-1/2`$.

To exclude any fourth copy, project $`x_3 x`$ onto $`D`$ and call the resulting quadratic map $`B(x)`$. A generating quartic of any copy must satisfy


```math
x\wedge B(x)=0.
```


Indeed within that copy its product has only vacuum descendants and its own primary line at weight four. The map is equivariant under the permutation group. It is nonzero. In fact $`o(J_h)X=60X`$, since on momentum $`\lambda`$ the displayed quartic acts on the top as $`\lambda^4-\lambda^2/2`$ and here $`\lambda^2=8`$. In the projected mixed term $`X_3J_h`$ gives the same contribution as $`(J_h)_3X`$, by skew symmetry and orthogonality of derivatives to primaries.

If the displayed cubic vanished identically, the two quadratic coordinates of $`B`$ would be the coordinates of $`x`$ times a common linear functional, by coprimality. Equivariance makes that functional invariant. There is no such nonzero functional on the traceless plane. Hence this is a nonzero projective cubic with at most three roots. All three are realized. The generator theorem and §4 give exactly three incident signs. In particular different signs cannot describe the same projective space, since each space has points away from the finitely many squared-length-eight directions.

## 6. Tangent spaces at the intersections

In its own Leech description each tangent space consists of the mixed oscillators $`h(-1)k(-1)\mathbf1`$ with $`k`$ perpendicular to $`h`$. The zero mode of its own normalized quartic acts there by $`-6`$. A second incident quartic has the form $`-J_h/2+cX`$ in the first description. The zero mode of $`X`$ kills the first tangent space by momentum and degree, since its momentum sectors start at four. Thus the second quartic acts there by $`3`$. Its zero mode is self-adjoint, since it is real and primary of even weight. The two tangent spaces are orthogonal. This works for each pair, giving three mutually orthogonal 23-dimensional tangent spaces at every intersection.

This describes the actual local branches of the moving locus. It does not assert that the full linearized idempotent equation has only these directions.

## 7. Two meeting spaces share an entire frame

In fact whenever two projective spaces meet, they have exactly **24 points** in common. The same third space passes through all 24. Their three signs are the nonidentity elements of a Klein four group.

Fix a squared-length-eight vector $`\alpha`$ in the Leech description for $`s`$. Let $`t`$ be either other sign at that point. The corresponding copy lies in $`V^s`$ by §5, so $`s`$ preserves its type decomposition and commutes with $`t`$. Let


```math
\chi_\alpha(\beta)=(-1)^{(\alpha,\beta)},\qquad
 \Lambda_0=\ker\chi_\alpha.
```


Use the same letter for the momentum sign on $`V_\Lambda^+`$. This character is nontrivial by primitivity and unimodularity. On momentum $`\beta`$ the $`e`$-energy is $`(\alpha,\beta)^2/16`$ modulo integers. On $`V_{\Lambda_0}^+`$ this gives only $`0`$ and $`1/4`$ modulo integers. Neither half-moded type for the second copy can contribute, since their energies reduce to $`1/16`$ and $`9/16`$. Thus $`t`$ fixes $`V_{\Lambda_0}^+`$ pointwise.

For an involution of a simple VOA the pointwise stabilizer of its fixed algebra consists of the identity and that involution. Indeed the two summands are inequivalent simple modules by [Dong–Mason](https://arxiv.org/abs/hep-th/9412037). Schur's lemma and a nonzero odd-odd product give the assertion. Apply this first to $`\chi_\alpha`$ on $`V_\Lambda^+`$, then to $`s`$ on Moonshine. The restriction of $`t`$ to $`V^s`$ has to be $`\chi_\alpha`$, since trivial restriction would force $`t`$ to be the identity or $`s`$. Both other signs therefore restrict to $`\chi_\alpha`$ and differ by $`s`$. This exhausts its two possible lifts in the centralizer. At another squared-length-eight direction $`\alpha'`$ exactly the same pair occurs if and only if $`\alpha'=\alpha`$ modulo $`2\Lambda`$, by unimodularity. Distinct characters remain distinct on the inversion invariants, which contain a nonzero combination of each opposite pair of momenta.

For completeness the lattice count is short. The Leech theta series is $`E_4^3-720\Delta`$, by weight twelve modularity and the absence of roots. The numbers at squared lengths $`4,6,8`$ are respectively $`196560,16773120,398034000`$. For two vectors of these lengths in the same class modulo $`2\Lambda`$, other than equal or opposite vectors, both their half-sum and their half-difference have squared length at least four. The parallelogram identity forces both original lengths to be eight and their inner product zero. None is in the zero class. Thus after the shorter pairs there are


```math
2^{24}-1-196560/2-16773120/2=8292375
```


available classes, each holding at most 48 vectors of squared length eight. Their combined capacity is exactly $`398034000`$. Each is full and consists of 24 orthogonal lines of representatives. The associated stresses sum to the full stress in every incident description. This proves the frame assertion.
