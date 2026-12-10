# Why the extra one matters

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

At the first excited energy there are **196,884** states of one chirality. Exactly one is the stress tensor, the response to a change of geometry. The other **196,883** are primary states.

Here is a question about **all** of them. It gives the simplest explanation we have found of the relation between the extra one, a quantum no-hair condition and the Monster.

For the shortest route to the multiplication table, see the derivative and its interactive example (additional notebook, HairDerivative.md). For the precise observer, see [the no-hair question](HairQuestion.md).

## Two ways to divide a circle

The theory has waves travelling in two directions. Consider a pure quantum state in which each direction, examined separately, is completely random at the specified energy. Such a state pairs every orthonormal basis in one direction with some orthonormal basis in the other. We can vary the pairing.

For each pairing cut the circle into two semicircles. Measure how entangled the two semicircles are, using the second Rényi entropy. Keep all the pairings for which that entanglement is as small as possible.

Here is what the calculation gives.

1. **Every minimizing pairing matches the stress state to the stress state.** So even if we randomize over all the best pairings, one correlation survives. If the excitation travelling one way is the stress state, so is the excitation travelling the other way. The same holds for the primary subspace.
2. **In Moonshine we can remove every further correlation.** Choose uniformly among the minimizing pairings and discard the choice. Conditional on being in the primary subspace, the two directions are now completely independent and uniform. There is no coherence between the stress and primary alternatives.
3. **The minimizing pairings themselves form the Monster** in this example. Fix one as the reference and compose the relative changes of basis. The result gives the full group, including the symmetries that change the original Leech lattice construction.

The question for gravity is now particularly simple.

> Must it be possible to remove every correlation except the distinction between the stress state and the primary states?

Within our class of theories, a yes answer would force Moonshine, by two further private mathematical arguments. We have no derivation of this requirement from gravity. It is a proposed explanation for why this particular theory is interesting.

## Precisely how much is left

Write $`d=196883`$, $`b=d+1`$. Write $`t`$ for the unit stress state, $`P`$ for the primary space and $`I_P`$ for its identity. Set $`B=\mathbb C t\oplus P`$. The limiting mixture just described is


```math
\sigma_0=\frac1b|t,\bar t\rangle\langle t,\bar t|
       +\frac d b\;\frac{I_P}{d}\otimes\frac{I_{\bar P}}d .
```


The stress alternative is extremely rare. Its probability is $`1/b`$. Yet its single eigenvalue contributes $`1/b^2`$ to the purity. All $`d^2`$ primary eigenvalues **together** contribute another $`1/b^2`$.

Thus the whole mixture has purity $`2/b^2`$. A fully uniform state on all $`b^2`$ dimensions would have purity $`1/b^2`$. In terms of second Rényi entropy there is **exactly one bit** of deficit. This is a statement about collision probabilities. The ordinary von Neumann entropy deficit of $`\sigma_0`$ is the binary entropy of $`1/b`$, only about $`0.000097`$ bit. Nor is this bit the spatial entropy used to choose the pairings.

The state $`\sigma_0`$ is the unique least-pure density on the matched subspace with uniform marginals. Its two diagonal block traces are fixed by those marginals. Off-diagonal entries increase squared norm. Within each diagonal block, equality in the sum-of-squares bound requires equal eigenvalues.

## How the group appears

Use a unitary strongly rational holomorphic theory of CFT type at central charge 24 with $`V_1=0`$ and compatible positive real form, paired with its conjugate. We use all of $`B\otimes\bar B`$, at weights $`(2,2)`$. Here is a short argument that needs only the first two mixed traces. There is no need to diagonalize a four-index tensor.

**First, a distance.** Any pure pairing with uniform marginals is


```math
\Omega_U=b^{-1/2}\sum_j U e_j\otimes\bar e_j
```


for a unitary $`U`$ and any orthonormal basis of $`B`$. Take two specimens and exchange one semicircle. The normalized expectation is the spatial purity divided by vacuum purity in the standard continuum replica prescription. The four insertions on the double cover give a matrix $`M`$ on $`B\otimes B`$ on the chiral side and its conjugate on the other side. As in the two-cut calculation (additional notebook, HairTwoCuts.md), writing $`W=U\otimes U`$, expansion in the paired basis gives


```math
R(I)-R(U)=\frac1{2b^2}\|W^\dagger M W-M\|^2_{\mathrm{HS}} .
```


So the identity pairing maximizes spatial purity, equivalently minimizes spatial entropy. The ties are exactly the transformations that preserve $`M`$.

**Second, a line.** Tracing out one slot gives


```math
256\operatorname{Tr}_2 M
   =10\,238\,281\,|t\rangle\langle t|
      +3\,693\,697\,I_P.
```


The two values differ. Every tie must therefore preserve the stress line. Adjust the irrelevant overall phase so $`Ut=t`$.

**Third, the multiplication itself.** In a real orthonormal frame, for primary $`x,y,z`$, two entries of the very same matrix are


```math
\begin{aligned}
 256M_{xy,tt}&=(x,y),\\
 256M_{xy,tz}&=-4\sqrt3\,(x\cdot y,z).
 \end{aligned}
```


Here the form and the formulas on real labels extend complex multilinearly as coefficient tensors. Thus after fixing $`t`$, a preserving unitary fixes the real metric tensor, so it is real orthogonal. The next entry forces it to preserve the primary product. The stress direction and the form supply the remaining products.

Conversely, the whole matrix is built out of these products, the form and the stress vector. Every real table symmetry preserves it. **That is why exactly the symmetries give the ties.** For Moonshine the real product-and-form group is the Monster by the [classical identification](https://arxiv.org/abs/2508.01037). Neither this computation nor the result in the known model depends on our proposed uniqueness argument.

## Checking the three numbers and the cubic

Here are details for reproducing the short proof. Use the semicircle cover (additional notebook, HalfCircleProof.md) with punctures $`i,1,-i,-1`$. Equal-side labels, such as the two incoming states, sit opposite each other. Pure weight-two insertions first transform by the square of the local derivative. A stress insertion $`T=\omega`$ also contributes a scalar 3, since its Schwarzian is $`3/2`$ and $`c/12=2`$. Use $`t=T/\sqrt{12}`$ at the end.

The derivative-only four-insertion formula holds also for $`T`$ on the plane since it is Möbius quasi-primary. In units of $`1/256`$, sum the three pairings of metric products with coefficients $`16,16,1`$, and the same pairings of products $`(ab,cd)`$ with coefficients $`8,8,-4`$. The last pairing joins opposite points. This is the rational function in the four-point calculation (additional notebook, HalfCircleProof.md), before the Schwarzian corrections. With only three insertions the derivative-weighted answer is $`-(ab,c)/16`$. With only two it is their metric times $`1/4`$ at adjacent points and $`1/16`$ at opposite points.

Insert the scalar corrections by multilinearity. Three stress labels and one primary give zero. For one stress and three primaries the coefficient on the cubic is


```math
\frac{24-3\cdot16}{\sqrt{12}}=-4\sqrt3 .
```


With two stress labels the coefficient on the metric is


```math
\frac{240-192+576}{12}=52\quad\text{at adjacent points},
  \qquad \frac{60-192+144}{12}=1\quad\text{at opposite points}.
```


With all four stress labels it is


```math
\frac{5328-4608+31104+20736}{144}=365 .
```


Thus the stress trace is $`365+52d`$. For real unit $`x\in P`$, sum the primary diagonal entries with the second state running through an orthonormal basis $`u_j`$ of $`P`$. By the first two [Norton traces](https://arxiv.org/pdf/math/0007169#page=16), the primary multiplication slices are traceless and their squared inner-product scale is $`A=13858/3`$. With $`i_0=\omega/2`$ the unit, $`\sum u_j^2=d i_0/3`$ and $`\sum\|xu_j\|^2=A+1/3`$. Hence the primary trace including the remaining stress term is


```math
16d+17+8d/3+4(A+1/3)+52=3\,693\,697 .
```


The mixed trace vanishes by the same tracelessness. This verifies the displayed operator. See the independent check (additional notebook, HairStressReview.md) and arithmetic checks (additional notebook, hair_exact_check.py). The argument here uses a semicircle. At two exceptional complementary lengths the full-band set of ties doubles. The review derives those exceptions.

## Why the requirement would suffice

Call the real table group $`H`$. In Moonshine it acts irreducibly on the complex primary space. Averaging over all minimizing pairings then gives exactly $`\sigma_0`$ by Schur orthogonality. In the other direction, if $`P`$ had a proper nonzero invariant subspace $`E`$, every minimizer would miss $`E\otimes\overline{E^\perp}`$ inside the primary block. No mixture could give $`\sigma_0`$. Thus the proposed requirement forces irreducibility.

Our separate [lifting and finiteness argument](Finiteness.md) then gives an actual finite symmetry group of the theory. Since $`59`$ divides the irreducible degree $`196883`$, it divides the order. Our [order-59 argument](Fifty-nine.md) gives Moonshine. These last two private arguments need human scrutiny. The one-bit calculation on the primary space (additional notebook, HairOneBit.md) also gives a gap here. On the full space the smallest whole-band purity multiplied by $`b^2`$ is


```math
1+2\dim P^H+\dim\operatorname{End}_H(P).
```


Indeed this is the dimension of the commuting matrices on $`\mathbb C t\oplus P`$. The minimum is attained by the uniform mixture of ties. The number is two in Moonshine and at least three in any competitor under the stated inputs. The smallest possible full-band entropy deficit for a competitor is therefore at least $`\log_2 3`$ bits.

## What this explains

The stress state has a special property that can be detected from the spatial measurement alone. It also makes the proof shorter. Putting it into two of the four positions gives the metric. Putting it into just one gives the multiplication. This explains the direct connection between a spatial measurement and the algebra.

Perfect absence of correlations at fixed energy is **impossible even for Moonshine** under the specified preparation. The more selective condition allows the correlation forced by the stress tensor. That exception is derived. Requiring all remaining correlations to be removable is still an assumption. We do not know whether a gravitational argument demands that these particular preparations suffice.

Interactive example (additional notebook, QuantumHair.md) · Where the extra symmetries come from (additional notebook, FourReflections.md) · Boundary conditions and the physical question (additional notebook, HairBoundary.md)
