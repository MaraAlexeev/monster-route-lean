# Independent check of the three meeting families

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Verdict.** I find no obstruction to [the proposed geometry](HairAxisGeometry.md), taking [the local implication](HairSingleFlex.md) and [the one-axis argument](HairOneAxis.md) as inputs. In particular the three copies at squared length eight really do correspond to three distinct signs. Below is a shorter way to identify the given copy. It keeps the entire original two-current function through inversion. It also gives a check on the normalization of the quartic product.

## Which real structure is available?

Let $`H`$ be the given compatible unitary even oscillator copy, $`e`$ its stress and $`s`$ its sign. By the one-axis proof we have the type-zero orbifold $`W`$ and an identification of $`W`$ with the Leech theory carrying the dual involution to standard inversion. Thus the common algebra identifies with $`V_\Lambda^+`$. Choose the **matching** reverse identification of $`(V,s)`$ with the FLM pair. This extends the chosen identification of the common algebra. Indeed the added module on reversal is the integral part of the unique inversion twist. The two order-two extensions by that module agree over the base after one rescaling. The only product to compare is odd times odd, its intertwiner space is one-dimensional by the split fusion rule, and both coefficients are nonzero by simplicity. Rescale by a square root of their ratio. See [van Ekeren, Möller and Scheithauer, §5](https://arxiv.org/pdf/1507.08142).

The compact FLM structure extends the compact structure on the common algebra by [Dong and Lin, §4.5](https://arxiv.org/pdf/1308.2361#page=26). The transported normalized unitary structure is this one. Indeed the full Moonshine automorphism group is finite, so uniqueness follows from [Carpi, Kawahigashi, Longo and Weiner, Theorem 5.21](https://arxiv.org/pdf/1503.01260#page=41). Equivalently, the change between two normalized invariant Hermitian forms is, up to taking its inverse, the composite of their PCT involutions, since the normalized invariant bilinear form is unique. This positive operator is a finite-order automorphism and hence the identity. The PCT operations agree too.

Consequently we may work with the standard unitary structure on the recovered Leech theory, with precisely the required PCT on $`H`$. This does not presume that every complex identification of the Leech theory preserves a compact form, or require any unitarity theorem for arbitrary twisted modules.

## The original two-current trace suffices

Write $`K_M(z,\tau)`$ for the trace germ on $`M`$ formed from the actual even states $`h[n]h`$ of the given copy, as in [the pole check](HairPoleReview.md). Write $`K=K_V`$, and denote the same trace on $`V`$ with $`s`$ inserted by $`K_s`$. Here $`h`$ is still a formal oscillator. The image formula in the pole check gives the **whole function** identity


```math
K_s(z,\tau)=K(z+2\pi i,\tau).
```


In each full oscillator trace the shift multiplies the kernel by $`(-1)^a`$. The extra scalar $`\lambda^2`$ occurs only for ordinary Focks, and stays unchanged.

Apply the type-zero fixed-algebra one-point matrix of [van Ekeren, Möller and Scheithauer, Theorem 5.13](https://arxiv.org/pdf/1507.08142#page=18) coefficientwise. Subtracting the two untwisted rows leaves coefficient one on each twisted column. Each coefficient state lies in the common algebra and has its indicated full square weight. Together with holomorphic modularity of $`K`$ this gives


```math
\begin{aligned}
 K_{V(s)}(z,\tau)
 &=\tau^{-2} K_s(z/\tau,-1/\tau)\\
 &=\tau^{-2} K((z+2\pi i\tau)/\tau,-1/\tau)\\
 &=K(z+2\pi i\tau,\tau).
\end{aligned}
```


The first equality is a germ at zero. The remaining substitutions use the meromorphic continuation already established for $`K`$. No continuation on a hypothetical full current module for $`V(s)`$ is assumed.

The last time-period shift multiplies each image kernel by $`(-1)^b`$ and again leaves the Fock constant unchanged. Thus it exchanges the two projected parities in both kinds of oscillator trace, **including the two-current insertion**. One first makes this shift in the meromorphic formula and then takes Fourier coefficients in the resulting parity-swapped expression. A termwise shift of a radial expansion beyond its domain would be unsafe.

The $`q^0`$ term comes from the current in the swapped vacuum copy and vacuum tops in swapped ordinary odd copies originally starting at two. Its value is


```math
24D_0(z)+2\cosh z,\qquad
 D_0(z)=\frac1{4\sinh^2(z/2)},\qquad D_1(z)=\cosh(z/2)D_0(z).
```


Here the total of 24 follows either from the scalar inversion or from the double coefficient, since $`W_1=V(s)_1`$ has dimension 24. The extra term is the single occupation at frequency one.

Now read the **left** side in $`W`$. Restrict the dual-odd summand to $`H`$ and decompose by the same unitary lowest-grade argument as for $`V`$. This summand is $`H`$-stable and begins at one. Thus every contribution on $`W_1`$ is a top contribution. Decomposing the whole Leech space without first fixing dual parity would require checking whether a lower top contributes descendants. Working in the odd summand avoids that issue.

The occupation-diagonal calculation on these actual tops gives

| Top | Two-current germ |
| --- | --- |
| ordinary even | $`D_0`$ |
| ordinary odd | $`D_0+2\cosh z`$ |
| nonzero Fock | $`D_0+\lambda^2`$ |
| half-moded even | $`D_1`$ |
| half-moded odd | $`D_1+\cosh(z/2)`$ |

The anti-periodic part under $`z\mapsto z+2\pi i`$ must vanish. Its double coefficient counts both half-moded tops with positive sign, so neither occurs. The coefficient of $`\cosh z`$ gives exactly one odd ordinary top. The constant then gives $`\sum\lambda^2=0`$, impossible for any nonempty collection of nonzero Focks since $`\lambda^2/2`$ is the nonnegative real $`e`$-energy. Thus the actual current space has one ordinary odd top and 23 ordinary even tops. This proves the needed statement only at that grade. It implies every inserted trace there without a general character-separation assertion.

## Recovering the stress and quartic

The operator $`E=e_1`$ on $`W_1`$ is a rank-one orthogonal projection. In compact lattice coordinates decompose $`e=Q(A)+p`$, where $`Q(A)=\frac12\sum A_{ij}h_i(-1)h_j(-1)\mathbf1`$, $`A`$ is real symmetric and $`p`$ is supported at nonzero momentum. Derivative currents are inversion-odd. Momentum conservation gives $`A=E`$. The norm $`\operatorname{Tr}(A^2)/2=1/2`$ of the quadratic part (squared) exhausts the stress norm, so $`p=0`$. The projection defines the recovered line, with unit current $`u`$ negated by PCT.

For the abstract primary take


```math
J=(h(-1)^4-2h(-3)h(-1)+\tfrac32 h(-2)^2)\mathbf1.
```


The squared norm is $`24+12+18=54`$. On an ordinary odd top the quartic monomial has zero diagonal, the second monomial contributes $`-2\binom32=-6`$, and the differentiated pair in the third monomial vanishes. Thus the image $`j`$ has $`\operatorname{Tr}_{W_1}j_3=-6`$.

Its complementary energy vanishes. Its zero-momentum part therefore lies along the line oscillators and is even and primary. Write that part as $`aJ_u`$. The remaining momentum terms have zero trace on the currents, whereas $`J_u`$ has trace $`-6`$. Thus $`a=1`$. Equality of squared norms gives $`j=J_u`$, including at exceptional directions. [Dong and Griess, Theorem 2.7](https://arxiv.org/pdf/q-alg/9710017#page=7) gives generation, so this recovers the original copy.

A scalar character comparison alone would not have justified this conclusion. Retaining the $`z`$ dependence is what distinguishes the actual tops here.

## A numerical check on exactly three copies

At fixed stress all compatible copies lie in the zero complementary energy algebra. Half-moded ambient states have transverse energy at least $`23/16`$. Ordinary states there have only line oscillators and line momenta, with inversion imposed. The only possible additional pure weight-four primary comes from squared length eight. For squared length six the sole level-one state is a descendant. For squared length four the level-two Virasoro Gram determinant is $`(17/2)40-12^2=196`$, exhausting that Fock level. A length-eight vector is primitive by the Leech minimum.

At such a direction write $`X`$ for the real invariant exponential pair of squared norm two, with a compatible choice of phase, and use $`J`$ for the recovered standard quartic. Project the third product $`x_3y`$ to the real primary plane $`\langle J,X\rangle`$ and denote it by $`x\circ y`$. Skew symmetry makes this product symmetric after projection, since all derivative corrections are perpendicular to primaries. Its trilinear form is symmetric by adjunction at even primary weight four.

In the root theory the pure algebra is the fixed algebra of the diagonal Klein four, obtained by even momentum and inversion. The primary plane consists of the traceless diagonal spin-two tensors. The normalizer acts through the coordinate permutations. In particular the functional $`x\mapsto\operatorname{Tr}(y\mapsto x\circ y)`$ is invariant and therefore zero. On a momentum top $`o(J)`$ is $`\lambda^4-\lambda^2/2`$, equal to 60 on $`X`$. Momentum, trace zero and adjunction now give the entire table


```math
J\circ J=-60J,\qquad J\circ X=60X,\qquad
 X\circ X=\frac{20}{9}J .
```


For the last equality the numerator of the $`J`$ coefficient is $`60\cdot2`$, and its denominator is 54. No $`X`$ term is possible by momentum.

An embedded copy carries the same normalized quartic and projects to the same equation $`j\circ j=-60j`$. Its other weight-four products in this degree are Virasoro descendants, orthogonal to the whole primary plane. Solving with $`j=aJ+bX`$ gives exactly


```math
J,\qquad -J/2+9X/2,\qquad -J/2-9X/2.
```


All three are realized. The three coordinate lines of the compact root currents give Klein-invariant even copies. Their quartics are the three permutations of a nonzero multiple of $`(2,-1,-1)`$ by axial symmetry. This uses rotations inside the auxiliary root theory only. No lift of a local permutation to the ambient Monster is needed.

For each fixed sign choose one matching Leech extension and apply the recovery argument there to every copy having that sign. Each stress then gives at most one such copy. Conversely every standard line in that extension has the prescribed sign by restriction of the ordinary and twisted oscillators. The sign is intrinsic because half-moded types can be detected by their graded dimensions even at coincident ground energies. Thus the three copies give three different signs. Different signs have different projective families, since at a generic direction of any one family the copy is unique.

The tangent calculation also checks. In its own presentation the mixed tangent oscillators have $`J_3`$ eigenvalue $`-6`$. The other quartics give $`3`$ there because $`X_3`$ cannot reach its momentum at weight two. By self-adjointness the three tangents are pairwise orthogonal. This is a statement about the actual families, independent of possible extra solutions to linearized equations.

## Check of the longer insertion route

The spectator proof in the geometry draft also works as written with separated positions. In the full signed oscillator traces, normal ordering and the geometric falling-factorial moments give precisely the partial pairing formula. At a generic period collision only the contraction of the two selected labels can have a double pole. Matching the local even iterates uses [Doyon, Lepowsky and Milas, (4.16)](https://arxiv.org/pdf/math/0311151#page=36) successively on fixed inner coefficients with the identity branch. Vacuum contractions must be summed before taking Laurent coefficients. The polynomial momentum bound and locally normally convergent thermal corrections in the draft suffice for each fixed number of probes. The remaining even creation coefficients span by triangular change of coordinates. The factor from rescaling the double pole removes two powers of the modular weight as claimed.

Simply transporting one current past a separately inserted zero mode would need an extra commutator argument. The separated-position proof avoids that problem. Its ordinary Zhu square $`e_{-1}e+2e_0e+e_1e`$ has the correct normalization and acts as $`E^2`$ on the indicated lowest space. The shorter two-current proof above needs neither that square nor the extra positions.
