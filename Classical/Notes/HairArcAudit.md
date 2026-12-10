# Independent review of the moving stress tensor

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

I found no gap in [the local argument](HairSingleFlex.md) or its application to [one unsigned current](HairOneAxis.md), taking the cited structure theorems as inputs. In particular, the copy obtained has stress **the original vector** $`e`$, with its translation, grading and conjugation inherited on that copy. For a unitary strongly rational holomorphic VOA at 24 with no currents, the stated accumulation hypothesis therefore implies Moonshine. The existence of such an accumulation point in an arbitrary theory of this kind remains open in this argument.

There is a direct way to evaluate the coefficient in the local identity. It also shows that the arc attains a sharp upper bound and determines the entire separated four-point function.

## The endpoint of the arc

In the real weight-two algebra, $`aa=2a`$ gives the self-products needed for a Virasoro vector. Skew symmetry gives $`a_0a=L_{-1}a`$, since $`a_2a=0`$ and $`a_3a`$ is scalar. The same calculation with the ambient conformal vector gives the commuting complement. The invariant form is positive on the PCT-fixed real space. Each partial translation is adjoint to the corresponding raising mode $`L_1`$. Starting at successive least ambient grades therefore yields orthogonal highest-weight decompositions. Each new highest weight $`h`$ is nonnegative by the translation norm $`2h`$ on a unit highest vector. At partial energy zero, translation vanishes.

Real analytic semialgebraic curve selection applies in finite-dimensional real $`V_2`$ after deleting the point $`e`$. A power reparametrization is harmless. The proof needs no differentiable choice of eigenvectors along that arc. It keeps the projection $`P`$ at $`e`$. The first nonzero coefficient $`v`$ has bidegree $`(1,1)`$. Each $`L_1`$ kills it because $`V_1=0`$, and higher modes would have negative partial energy.

For the expansion $`a=e+t^ku`$, the identities $`Pu^2=0`$ and $`q=(1-P)u=O(t^k)`$ give $`Pp^2=O(t^k)`$ for $`p=Pu`$. The real invariant cubic has derivative $`3(p',Pp^2)`$ along this curve in the eigenspace, and its constant term is zero. Thus it does not contribute even at order $`k`$. The inverse on the complement gives $`[t^k]q=-e+b/2`$ from $`v^2=2e+b`$. Consequently $`0=-1+\|b\|^2/2`$. This handles a singular endpoint and permits arbitrary higher-order drift in $`Pu`$.

## Separation and crossing

Projection onto one intermediate $`e`$-module commutes with all its Virasoro modes. The stripped operator is $`I(y)=y^{2-d}\operatorname{pr}Y(\,\cdot\,,y)`$ for complementary input weights $`1,1`$ and output $`d`$. This exponent is forced by the ambient mode degree. Comparing $`[L^e_0,I]`$ from Jacobi with the stripped grading identity gives the derivative property. Thus $`D^rv`$ differentiates only the stripped inner factor. The outer factor is evaluated at one. No tensor product decomposition of the whole theory into rational theories is used.

The level-three singular relation gives the indicial polynomial


```math
a(a-1)(a-2)-4a(2-a)+2(a-2)
=(a+1)(a^2-4),\qquad a=h-2 .
```


For instance the top coefficient of an $`L_{-2}`$ insertion on a field of leading exponent $`a`$ is multiplied by $`1-a`$. For $`L_{-2}L_{-1}`$ differentiate first and use exponent $`a-1`$. The singular vector vanishes by simplicity of the unitary copy. Virasoro commutators move descendants off the outer states, and the iterate formula reduces descendants at the moving point. Equivalently the primary output coefficients at successive levels are determined by their positive modes, since the irreducible intermediate has no positive-level singular vectors. There is no additional channel with zero top coefficient. This proves the restriction for arbitrary intermediate highest weight, including nonintegral weights before the restriction. In total degree two, the spin-zero descendant in $`e`$-weight two can only come from the actual vacuum. An $`e`$-weight-one descendant giving $`e`$-weight two would need a weight-one state. Thus the projection condition really gives $`v^2=2e+b`$.

One sign deserves care. The real highest-weight basis can be taken orthonormal for the normalized invariant bilinear form. It is the **ambient** $`v`$ that is moved across the form at $`1`$. It has weight two, hence the coefficient on each outer leg equals the inner coefficient even for the spin-one channel. The extra monomial evaluates to one there. This justifies the positive squares $`c_w^2`$. In the auxiliary lattice calculation one must use the stated positive-power limit at infinity for currents of weight one.

The three normalized blocks exist as rational functions by spin projection in the root lattice. Each spin occurs once in the tensor of two currents and pairs nontrivially with the dual outer pair. Distinct leading powers $`-2,-1,2`$ imply a nonzero Wronskian, with leading Vandermonde coefficient $`12`$. This inverts the first three equations over the rational function field. Every other equation survives by equality of Laurent expansions at zero. If some coefficient functions had a pole away from $`0,1`$, their highest polar coefficients would give a constant linear combination of the blocks vanishing to every order there, which is impossible. This excludes even a pole at a possible zero of the Wronskian. Sewing and inversion here are coefficientwise in finite ambient grades. No independent convergence of complementary conformal blocks is required.

For inversion let $`x=y+t`$. Acting first by $`(-y^{-2})^{L_0}`$ replaces $`t`$ by $`-t/y^2`$ and multiplies by $`y^{-4}`$. Acting by $`\exp(yL_1)`$ then contributes $`(1+t/y)^{-2}`$ and replaces the parameter by $`-t/[y(y+t)]`$. These are precisely the claimed factor $`x^{-2}y^{-2}`$ and displacement $`1/x-1/y`$. The remaining equal primaries have even weight. Reflection also has the required sign on each derivative. Rational functions in $`x,y`$ embed into Laurent series in $`t`$ over the field of rational functions in $`y`$, so these diagonal jets suffice for the full identities.

In the $`d=1`$, spin-two case, $`L_1^f`$ maps into complementary energy zero and its adjoint kills that target. The top is therefore ambient quasi-primary. Its odd leading exponent gives zero by skew symmetry. The two smaller spins at $`d=1`$ are excluded by $`V_1=0`$ and $`Pv^2=0`$. Thus no simple pole survives. Crossing fixes both the second principal part and the constant at infinity. This checks formula (6).

## A direct calculation and a sharp bound

Use the notation $`F_0,F_1,F_2`$ of the local proof. Take the four exponential currents with charges $`-\alpha,-\alpha,\alpha,\alpha`$ in that order at $`\infty,1,x,0`$, where $`(\alpha,\alpha)=2`$. The extreme inner pair belongs entirely to spin two. The usual lattice vacuum product is proportional to $`x^2(1-x)^{-2}`$. Normalizing the leading coefficient removes every cocycle and infinity convention. Thus


```math
F_2(x)=\frac{x^2}{(1-x)^2}.
```


The double-pole coefficient at one and the limit at infinity of $`F_0`$ are each $`1/3`$, by the two crossed contractions in the traced current product. The terms at zero begin with $`x^{-2}+2+O(x)`$. There is no vacuum descendant at level one, and the level-two coefficient for external weight one at central charge one is $`1^2/\|e\|^2=2`$. These data determine the rational function, since only a simple pole at one remains to be fitted by the constant term at zero. With $`W(x)=x^{-2}+(1-x)^{-2}+1`$, this gives


```math
F_0(x)=W(x)-\tfrac23F_2(x).
```

Write $`j=\|J\|^2`$. Formula (6) uses $`A=W+(j-2/3)F_2`$. Reading $`[x^{-2}y^0]`$ gives $`\|b\|^2=2/3+2j`$ directly, since each crossed $`F_2`$ contributes one. As a separate check, the oscillator vector in the draft has norm squared $`24+4\cdot3+(9/4)\cdot8=54`$, and its pairing with $`h(-3)h(-1)\mathbf1`$ is $`-6`$. Thus the stated calibration is correct.

Only spin one contributes to $`[x^{-1}]`$ on the separated side. The two crossed spin-two terms contribute $`-2/(1-y)^2`$ and $`2`$ to that coefficient. Hence


```math
G_1(y)=2(2/3-j)\big((1-y)^{-2}-1\big).
```


The coefficient of $`y`$ on the left is a sum of real squares. Consequently every unit real test with $`Pv^2=0`$ satisfies


```math
0\leq j\leq \tfrac23,\qquad \tfrac23\leq\|b\|^2\leq2.
```


At an arc the upper bound is attained, $`G_1`$ vanishes and $`F(x,y)=W(x)W(y)`$. This conclusion concerns this four-point function. It supplies no second stress tensor by itself.

## Reconstruction and the unitary form

Complementary energy zero is PCT-stable and is killed by $`L_n^f`$ for $`n\geq-1`$. Its fields commute with the complementary Virasoro algebra by the mode commutator, so it carries the inherited unitary structure with conformal vector $`e`$. Orthogonal projection preserves reality here. The algebra generated by $`e,J`$ is therefore unitary and simple. Every intermediate weight within it is integral. [Carpi, Gaudio and Giorgetti, equation (17), Definition 5.2 and Theorem 5.6](https://arxiv.org/pdf/2609.00347#page=33) give square-weight closure and reconstruction as a compact fixed algebra in the root lattice. The discrete theorem does apply without rationality of the extension. This is an input from a preprint.

Conjugate the compact group into $`SO(3)`$ first. The resulting whole fixed algebra carries the standard restricted unitary structure. [Carpi, Kawahigashi, Longo and Weiner, Proposition 5.19](https://arxiv.org/pdf/1503.01260#page=40) then permits a unitary identification. Explicitly, for a graded VOA isomorphism $`B`$ between these two simple unitary VOAs, uniqueness of the normalized bilinear form gives $`B^\dagger=\theta_{\rm source} B^{-1}\theta_{\rm target}`$. Thus $`P=B^\dagger B`$ is a positive graded automorphism. Its positive eigenvalues multiply on every nonzero mode product of eigenvectors, so $`P^{-1/2}`$ is also an automorphism. The map $`BP^{-1/2}`$ is unitary and preserves the normalized bilinear form, hence PCT. All maps fix the respective conformal vectors.

Spin two is the complexification of real traceless symmetric matrices. A nonzero fixed vector gives a nonzero real fixed matrix. It has a simple eigenvalue, so the compact group lies in a line stabilizer. The torus in that stabilizer fixes the zero-charge oscillator and the other component negates the current. Its fixed algebra is the PCT-compatible $`M(1)^+`$. Pulling back along the adjusted identification proves the claimed inclusion. One need not show that $`J`$ itself becomes the distinguished Heisenberg primary.

## The central-charge-24 application

The inclusion meets all the hypotheses of the one-axis argument. Here are the points where a stronger hypothesis might have seemed necessary.

* Orthogonal splitting at a fixed complementary energy gives ordinary $`H`$-modules because their ambient and partial gradings differ by a constant. The least remaining grade is finite, and the degree-zero action there factors through Zhu's algebra. Reordering modes shows the generated top is exactly the chosen simple top. Adjoint closure splits off the generated module. Neither rationality of $`H`$ nor rationality of the commutant is used. The monomial correction in the projected product has the right sign. The involution from [the rank-one fusion rule, Theorem 4.6](https://arxiv.org/pdf/math/0310425#page=23) fixes the conformal vector, since both $`e`$ and the commuting $`f`$ belong to vacuum type.
* The local iterate uses actual even states, so Zhu covariance is available coefficient by coefficient. The possible twisted vacuum correction is already present in the image sum. For example $`P_1(z)-P_0(z)=1/8+O(z^2)`$, exactly twice the ground-energy shift $`1/16`$. This also checks the square-root convention. At positive separation within the stated strip the two geometric sums converge absolutely. For a fixed nonzero absolute nome the full-to-parity character ratios are finite, uniformly on compact nome annuli by the finitely many oscillator types. The momentum term is bounded by a single energy factor because both partial energies are nonnegative. Hence summing the image formulas gives a genuine common meromorphic continuation. Equivalently compare each Taylor coefficient after subtracting the contraction, using Cauchy bounds on a small circle. No trace of a globally defined odd field is needed.
* The coordinate scaling in inversion cancels precisely against the double pole. The sign transform therefore exchanges $`F_{01}`$ and $`F_{10}`$. Only the actual vacuum can supply the leading $`q^{-1}/2`$ in $`F_{01}`$, since removing an odd ordinary oscillator ground can lower weight by just one. Thus the twisted sign is nontrivial. Inverting its character exchanges both parity pairs with unchanged multiplicities. The vacuum supplies a weight-one state, all other original grounds have weight at least two, and every exchanged summand has positive character coefficients. There can be neither a lower ground nor cancellation.
* The twisted trace law directly after [van Ekeren, Möller and Scheithauer, Theorem 5.1](https://arxiv.org/pdf/1507.08142#page=11) is available before establishing positive twisted weight. Thus the conclusion of positive weight one and type zero is noncircular. The holomorphic neighbor has nonzero abelian weight one by parity. [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005#page=3) then gives the Leech theory. On it the inverse involution acts as minus one on all currents. Its difference from lattice inversion fixes them pointwise, so acts by scalars on the multiplicity-one lattice Fock sectors. The nonzero lattice products make these scalars a character. Taking a square root of that character conjugates the involution to lattice inversion. Cyclic reversal gives the standard Moonshine orbifold.

This is a paper review using the cited results. I found no need for joint analyticity beyond ordinary VOA rationality at genus zero and the explicit convergent torus continuation at genus one.
