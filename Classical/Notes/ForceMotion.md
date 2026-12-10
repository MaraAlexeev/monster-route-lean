# Why a charge-one line cannot be bare

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Update.** The [single-vector argument](One.md) addresses the remaining icosahedral case. The reduction below is one of its inputs.

*Private classical argument for review. The Fourier step precedes any tensor-category or oscillator input.*

Suppose $`V`$ is strongly rational, unitary, holomorphic, of CFT type, $`c=24`$, $`V_1=0`$. Take **any** real Virasoro vector $`e`$ of charge one. Write $`L,K`$ for its Virasoro action and the commuting complementary action. Let $`m_n`$ be the number of intrinsic primaries at energies $`(n^2,0)`$, counting the vacuum as $`m_0=1`$.

**Result.** The drops $`m_n<m_{n-1}`$ occur with bounded gaps. In particular there are infinitely many square primaries in the complementary-zero algebra. Either $`m_2>0`$, recovering Moonshine by the [even oscillator argument](Reason-geometry.md), or the entire complementary-zero algebra is one of


```math
V_{A_1}^{A_4},\qquad V_{A_1}^{S_4},\qquad V_{A_1}^{A_5}
```


with its standard stress. The first positive square primary then has weight $`9,16,36`$ respectively. The second alternative has very restricted weight-two spectra, given below. Two of the three cases themselves force Moonshine by a cyclic argument below. Thus a hypothetical alternative with a real charge-one stress must have the **icosahedral** algebra there.

In particular **a stress admitting a square primary only very high up is impossible**. The argument has no hypothesis on the tangent space at $`e`$. With the cited external inputs, any hypothetical competing theory admitting even one real charge-one stress must have one of three concrete rational subalgebras.

## The idea

At charge one the oscillator denominator is the same for all Virasoro characters. Remove it. Each highest state leaves one positive atom on a line. Only special momenta can also leave a negative atom. In particular the vacuum leaves a negative atom at momentum one, with no current to cancel it.

Modular inversion makes the Fourier transform of this line of atoms another line of atoms. Consequently every local feature, seen through a smooth window, recurs arbitrarily far away. The difficulty is isolating the vacuum's feature from all states carrying complementary energy. A short average of complementary translations does exactly what we need. It leaves all ordinary atoms nonnegative and annihilates **every** unwanted negative contribution. Recurring negativity now has to come from new complementary-zero states.

## 1. Two temperatures

The commuting unitary energies are nonnegative by lowering and the squared norm of translation on a highest vector. Intrinsic restriction at fixed complementary energy is an orthogonal sum of simple unitary highest modules, obtained by stripping off tops in ascending degree. The spaces at prescribed joint energies are finite dimensional. Zero complementary energy means the vector lies in the complementary Virasoro commutant, since translation of a zero top is null. Denote that algebra by $`U`$. It is equally the commutant of $`C=\operatorname{Com}_V(\operatorname{Vir}(e))`$. Indeed $`C`$ contains the complementary stress, and two vectors of intrinsic and complementary energies $`(a,0),(0,b)`$ have no singular mutual products. For the latter assertion the intrinsic zero-energy vector commutes with the intrinsic Virasoro action, so all its modes preserve $`a`$. Its complementary translation agrees with ambient translation. Equivalently, for $`u\in U`$ all its modes commute with $`K`$ and on $`c\in C`$ they preserve $`b`$. Use skew symmetry: $`c_j u`$ has intrinsic energy $`a`$ while $`u_j c`$ has complementary energy $`b`$. For the largest possible $`j\ge0`$ skew symmetry identifies these two up to sign. Total energy $`a+b-j-1`$ rules this out.

For $`\tau,\sigma`$ in the upper half-plane put


```math
Z(\tau,\sigma)=\operatorname{tr}_V
 e^{2\pi i\tau(L_0-1/24)} e^{2\pi i\sigma(K_0-23/24)} .
```


Absolute locally uniform convergence follows by comparison with the ordinary trace at the smaller imaginary part. The two-variable transformation of [Krauel–Miyamoto, Theorem 1 including its last assertion](https://arxiv.org/pdf/1501.00124#page=4), applied to the vacuum, gives


```math
Z(-1/\tau,-1/\sigma)=Z(\tau,\sigma).
```


The annihilation condition in their last assertion holds for the vacuum, so convergence here suffices for their descendant condition. The scalar is one by evaluation on the diagonal at $`i`$.

## 2. A signed measure and its Fourier transform

Use $`D_r=(\delta_{\sqrt2 r}+\delta_{-\sqrt2 r})/2`$ and Fourier kernel $`e^{-2\pi ixy}`$. For each intrinsic highest vector of energies $`(r^2,b)`$, $`r\ge0`$, contribute to $`\mu_\sigma`$ the measure


```math
e^{2\pi i\sigma(b-23/24)}
 \left(D_r-\mathbf1_{2r\in\mathbb Z}D_{r+1}\right).
```


Then with $`g_\tau(x)=e^{\pi i\tau x^2}`$,


```math
\mu_\sigma(g_\tau)=\eta(\tau)Z(\tau,\sigma).
```


This is the standard charge-one character formula, see the charge-one background in [Xu, §2](https://arxiv.org/pdf/2609.29489#page=12). Off half-integral momentum the Verma module is irreducible by the determinant. At $`r=j/2`$, $`j\ge0`$, the irreducible character is $`(q^{r^2}-q^{(r+1)^2})/\eta`$. One can also see the latter by subtracting adjacent Cartan weight multiplicity spaces in the level-one $`A_1`$ branching with spin $`r`$ paired with $`L(1,r^2)`$, in the vacuum and fundamental modules respectively for integral and strictly half-integral spin.

Here are bounds justifying all distribution operations even if the momenta accumulate. For $`0<y\le1`$, $`T`$ in a compact subinterval of $`(0,\infty)`$,


```math
\eta(iy)Z(iy,iT)
   =y^{-1/2}\eta(i/y)Z(i/y,i/T)=O(y^{-1/2}).
```


Indeed the exponential from $`\eta`$ cancels the intrinsic vacuum shift on the right, and the remaining sum is bounded by the trace at fixed positive temperatures. On the left every paired difference contributes a positive term with factor
$`1-e^{-2\pi y(2r+1)}\ge (1-e^{-2\pi})y`$.
It follows that the **unsigned** total Gaussian mass, even before collecting like points, is $`O(y^{-3/2})`$. Taking $`y=R^{-2}`$ bounds total variation on $`[-R,R]`$ by $`O(R^3)`$, locally uniformly in $`\sigma`$, because taking absolute values replaces $`\sigma`$ by $`i\operatorname{Im}\sigma`$. Thus these are tempered pure point measures with a common countable set of possible atoms.

The Fourier relation is exactly


```math
\widehat\mu_\sigma=\mu_{-1/\sigma}.
```


Indeed testing on $`g_\tau`$ gives it by the Gaussian transform, inversion of $`Z`$ and $`\eta(-1/\tau)=(-i\tau)^{1/2}\eta(\tau)`$. These tests determine an even tempered distribution. Differentiating at $`\tau=i`$ gives all even powers times a fixed Gaussian, whose span contains the even scaled Hermite functions and is dense in even Schwartz space.

## 3. Killing all negative atoms except the desired ones

Fix $`T>0`$. Average $`e^{2\pi i\sigma(23/24)}\mu_\sigma`$ over $`\sigma=t+iT`$ with the probability law of the sum of two independent uniforms on $`[-2,2]`$. The new weight of each contribution is


```math
e^{-2\pi Tb}\left(\frac{\sin(4\pi b)}{4\pi b}\right)^2.
```


Call the resulting real measure $`\nu`$. Its Fourier transform is still pure point and polynomially bounded. Indeed $`-1/(t+iT)`$ stays on a compact arc and the measures there have the common countable support set and locally uniform absolute estimates of §2. In particular this average cannot produce a continuous part. No claim of local finiteness of the **set** of points is needed.

If $`2r\in\mathbb Z`$, ambient integrality forces $`b\in\tfrac14\mathbb Z`$. The displayed weight annihilates this entire part except $`b=0`$. At $`b=0`$ any such $`r`$ is integral. Other momenta contribute only positively and never on this grid. Thus all negative atoms are among $`\pm\sqrt2 n`$ for positive integers $`n`$, with exact net mass


```math
(m_n-m_{n-1})/2
```


there. In particular the mass at $`\sqrt2`$ is $`-1/2`$.

Take a nonnegative even smooth bump $`\phi`$ equal to one at zero with sufficiently small compact support. Then $`\nu*\phi`$ is strictly negative at $`\sqrt2`$, by local finiteness of total variation and shrinking the support. But it is a uniform limit of trigonometric polynomials. Its Fourier series is absolutely summable by rapid decay of $`\widehat\phi`$ and the polynomial bound on $`\widehat\nu`$. Thus it takes negative values with bounded gaps. For an elementary proof approximate uniformly within one quarter of the negative margin by a finite sum. The simultaneous returns of those finitely many phases to a small neighborhood of the identity have bounded gaps by compactness of their orbit closure in a torus. Each negative value requires a negative atom in the translated support of the bump. This proves the assertion on drops.

This is the only modular argument needed for the result. In particular there is no interchange of almost periods with a zero-temperature limit.

## 4. From some square to one of four small squares

If $`m_2>0`$, a real primary exists by conjugation. The [separate argument](Reason-geometry.md) recovers the even oscillator and the Leech neighbor. Now suppose $`m_2=0`$. Take a nonzero real primary at the least positive square weight, whose existence was just proved. Let $`B`$ be generated by that vector and $`e`$ inside $`U`$. It is unitary and simple by orthogonal complements of graded ideals and the one-dimensional vacuum. It contains only square modules.

Here use [Xu, Theorems 3.6 and 4.6, Lemma 4.7 and Corollary 3.15](https://arxiv.org/pdf/2609.29489). The square tensor correspondence identifies $`B`$ with a finitely generated commutative rational $`G=SO_3(\mathbb C)`$ algebra. A $`G`$-stable ideal would give a vertex ideal by the same correspondence and naturality of the product intertwiners. Thus there is no nonzero proper stable ideal. Restrict to a closed orbit. The restriction is onto and its kernel must vanish. So the algebra is $`\mathcal O(G/H)`$ for a reductive stabilizer $`H`$, giving exactly $`B\cong V_{A_1}^H`$ as a Virasoro extension.

The whole group would leave no positive square, and every proper positive-dimensional reductive subgroup preserves an unoriented line (up to conjugacy it lies in the torus normalizer), giving spin two. Finite cyclic and dihedral groups also preserve such a line. The remaining possibilities are tetrahedral, octahedral and icosahedral. In the three cases the first invariant harmonic beyond constants has degree $`3,4,6`$, respectively, hence the asserted square weights. This can be checked by averaging
$`1+2\sum_{j=1}^n\cos(j\theta)`$
over the rotations. Conjugate $`H`$ into the compact group. The identification respects positive structures. Indeed the complex automorphism group embeds in the finite normalizer quotient by equivariance. The two PCT maps compose to a positive metric change on each grade, using uniqueness of the normalized invariant form. Finite order makes this change trivial.

## 5. Why this gives the full algebra, and a finite spectral test

The embedded $`V_{A_1}^H`$ is regular by cyclic fixed regularity for solvable $`H`$, and for the remaining case by [Xu's icosahedral theorem, Corollary 1.2](https://arxiv.org/abs/2608.13872). We rely on the cited preprint here. By [Dong–Ren–Xu](https://arxiv.org/abs/1507.03306), all simples occur in restrictions of irreducible twisted modules of $`V_{A_1}`$. Each twist is conjugate to a rotation about the Cartan axis through $`2\pi a/p`$ with $`p`$ its order. The standard Cartan shift (Li's delta operator) applied to the two lattice modules supplies all twists, since the opposite shift undoes it. In units where a momentum $`r`$ has weight $`r^2`$, ordinary momenta lie in $`\mathbb Z`$ or $`\mathbb Z+1/2`$ and the shift is $`a/(2p)`$ up to sign. Each shifted oscillator Fock module is irreducible for Virasoro for $`2r\notin\mathbb Z`$ by the character formula. For $`2r\in\mathbb Z`$ it splits into tops at $`(|r|+j)^2`$, $`j\ge0`$, by telescoping and unitarity.

Consequently every intrinsic Virasoro top anywhere in $`V`$ has weight


```math
r^2,\qquad 2pr\in\mathbb Z
             \quad\text{for some order }p\text{ in }H.
```


Restriction uses the admissible ambient grading. In particular every top in $`U`$ has an integral **square** weight because its weight is integral and its square root rational. Adjoin finitely many more real tops of $`U`$ to $`B`$. The enlarged subalgebra is again a finite rotation fixed algebra by the same argument. As the independent reviewer points out, its first positive square degree is unchanged since the original generator already achieved the minimum for $`U`$. This pins the group type and hence the entire character. No enlargement is possible, so $`B=U`$.

On the weight-two space perpendicular to $`e`$, every eigenvector is an intrinsic top by orthogonality and the absence of currents. Hence the last display with $`0\le r\le\sqrt2`$ gives a short exhaustive list for the spectrum there. The element orders to use are $`1,2,3`$ for tetrahedral, also $`4`$ for octahedral, or $`1,2,3,5`$ for icosahedral. This step requires no assumption of regularity of $`C`$.

## 6. Removing the solvable exceptions by a cyclic change

The following additional argument is submitted separately for review. It uses the [classical quiet-path theorem, §§2–6](../../PaperProof.md). A quiet vertex means one with no currents. In charge 24, a quiet holomorphic vertex connected by admissible cyclic orbifolds to one with currents is Moonshine. It suffices here to use that statement for prime steps of order two or three.

Suppose the full complementary-zero algebra is $`A=V_{A_1}^H`$ with $`H`$ tetrahedral or octahedral. We successively decrease $`H`$ by normal subgroups of prime index,


```math
S_4\supset A_4\supset V_4\supset C_2 .
```


At each step we either already reach currents, or get another quiet vertex with the indicated enlarged algebra at complementary zero. The last group fixes a current, so the path suffices.

### One step of the descent

Write $`K'\lhd H`$ for the subgroup of index $`p`$. The eigenspaces for $`H/K'`$ in $`V_{A_1}^{K'}`$ are the powers of an integral simple current $`J`$ of exact order $`p`$ over $`A`$, by the orbifold tensor equivalence for the ordinary character sectors, for instance [McRae](https://arxiv.org/abs/1810.00747). The regular fixed algebras here have positive nonvacuum simple weights by the shifted-lattice description.

Use as inductive data that $`K_0`$, still the complementary energy operator, is diagonalizable with nonnegative eigenvalues and zero space precisely $`A`$. The ambient algebra at each ongoing step is strongly rational holomorphic of charge 24 and quiet. No positive form on the later neighbors is required.

Decompose over $`A`$ and let $`b_i`$ be the complementary multiplicity series of each simple $`i`$, shifted by $`23/24`$. Semisimplicity uses regularity on the admissible ambient grading. The lower bounds, finite pieces and convergence of these series follow directly by taking the top of $`i`$ in each copy and comparing the ambient trace on these tops. The coefficient at complementary zero occurs only in $`b_0`$, once. For any inserted state of $`A`$ the one-point function factors as the row of ordinary $`A`$ tests times the column $`b`$. The ambient and intrinsic bracket weights agree there. Modular inversion gives


```math
S b(-1/\tau)=b(\tau).
```


Indeed the tests have generic full column rank by lifts of the central idempotents of Zhu's algebra, after splitting into bracket weights for inversion. Scaling the columns by their leading powers gives a diagonal nonsingular leading test matrix. See the same use of this device in Axis-search (additional notebook, Axis-search.md).

Let $`D`$ be diagonal with entries $`S_{Ji}/S_{0i}`$. These are the monodromy scalars or their inverses by the simple-current formula, since the categorical dimension of $`J`$ is one. Thus they multiply along all fusion outputs, and $`D^p=1`$. They act on ambient isotypics as an automorphism $`g`$. To justify using fusion without a complementary rationality assumption, project a vertex operation onto three prescribed copies with fixed complementary energies $`d_1,d_2,d_3`$. Divide by $`z^{d_3-d_1-d_2}`$. Jacobi with $`A`$ survives and the intrinsic energy commutator gives the derivative rule, so the projection is an $`A`$ intertwiner. The automorphism is nontrivial. Otherwise $`Db=b`$, hence $`SDS^{-1}b=b`$ by inversion. Verlinde identifies $`SDS^{-1}`$ with permutation by $`J`$, contradicting the complementary-zero coefficient. Thus $`g`$ has exact order $`p`$.

For $`0<a<p`$, use twisted modular inversion of the twining function with those same $`A`$ insertions. Its normalization is one by [van Ekeren–Möller–Scheithauer, Proposition 5.5 and the comment before Proposition 5.7](https://arxiv.org/pdf/1507.08142#page=13), also [Möller](https://arxiv.org/abs/1803.03702). Since $`g`$ fixes $`A`$, its unique $`g^a`$ twist restricts to ordinary $`A`$ copies by regularity. The top comparison still gives convergent multiplicity series, bounded below since each of finitely many intrinsic top weights is fixed and the twist is bounded below. Complementary energy is diagonalizable as the difference of commuting diagonalizable ambient and intrinsic energies. Cancelling the test matrix gives the entire column


```math
b^{(a)}(\tau)= S D^a b(-1/\tau)
                                = S D^a S^{-1} b(\tau).
```


Here symmetry of $`S`$ is used when transforming the row of tests. Thus the complementary spectrum in the twist is nonnegative. Its zero space is **one copy of $`J^{-a}`$**, with sign depending only on the permutation convention. It has integral ambient energy. All other copies have strictly positive complementary bottom and nonnegative intrinsic weights. The entire twist has positive bottom since $`J^{-a}`$ itself has positive lowest weight. The presence of integral states proves type zero.

The cyclic orbifold is therefore legitimate by [EMS, §5](https://arxiv.org/abs/1507.08142). For prime order it keeps the integral part of each nonidentity twist, hence the entire indicated copy. The fixed sector retains $`A`$. These are exactly the new complementary-zero space, and complementary energy stays nonnegative.

### Why these copies give the enlarged algebra

If the neighbor has currents, stop. Otherwise we check closure, since nonnegative semisimple energy alone would not generally kill complementary translation. In the original quiet algebra $`b_0`$ has no coefficient at complementary energy one, by taking the intrinsic vacuum top. Consequently in the $`a`$th twist no copy of the special label $`J^{-a}`$ occurs there, by the **same permutation formula**. Complementary translation commutes with $`A`$ and raises complementary energy by one. Hence it kills the entire distinguished copy, also after passage to the neighbor. It kills $`A`$ as well.

It follows that intrinsic and ambient translation agree on the new zero space and its products stay there by the complementary energy commutator. The resulting algebra over $`A`$ is a cyclic simple-current extension. For detail, the ambient nondegenerate form is perfect on complementary zero by self-adjointness for the bilinear form. Its restriction pairs the distinguished inverse copies nondegenerately. Their product to the vacuum is therefore nonzero by testing intrinsic top vectors, which are ambient quasi-primary. Every product between two copies is now nonzero by associativity with one inverse. The ratios to the products in $`V_{A_1}^{K'}`$ form a normalized scalar two-cocycle by associativity in the one-dimensional channels. Rescaling the generator to fix its last power splits it. Thus the new zero algebra really is $`V_{A_1}^{K'}`$. All induction hypotheses are preserved whenever the descent continues.

This proves recognition for both solvable cases. The method stops at $`A_5`$ because it has no nontrivial linear characters.

## Checks and first missing step

The free oscillator along an irrational Leech line can have no nonzero pure momentum along it. This does not contradict the conclusion. Its even oscillators alone give the alternating series of square multiplicities at even spins. Conversely the three polyhedral algebras really do have periodic drops, so recurrence of the vacuum defect by itself will not remove them. The proof uses both modular inversion of the ambient theory and the vanishing of its currents. A local diagonal compact-invariant example omitting those global hypotheses cannot disprove the recurrence.

I have not shown that a candidate must contain a real charge-one stress. Even given one, recognition in the icosahedral case still needs another argument. The result forces hidden complementary-zero states in all cases and reduces their first possible degree to four options. It does not prove that every energy-one direction has a nonzero primitive projection.

## Related notes

See the halving criterion (additional notebook, Half.md), [Fourier review](Review-Fourier.md), [separate review of the cyclic steps](Review-descent-polyhedra.md) and [exploratory notes on the remaining icosahedral case](Icosahedral-boundary.md). The [rotation counts](Rotation-counts.md) give additional constraints in that case.
