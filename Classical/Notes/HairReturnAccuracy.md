# How accurately must we see a return?

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[The finite experiment](HairFirstReturn.md) uses some exact equalities. Here are deliberately conservative error bounds. They show that the presentation can be read with a fixed nonzero tolerance. Finding or controlling the space of available stresses is a separate problem.

## An operator gap for the finite list

Work in the common unitary space of [the experiment](HairFirstReturn.md), with the operator norm. Every nonzero integral combination $`C`$ of Monster matrices has norm at least one. Indeed $`C^*C`$ is another such combination and preserves a full lattice by [Carnahan, Corollary 3.24](https://arxiv.org/abs/1710.00737). Its nonzero eigenvalues are positive and have product a nonzero integer by the characteristic polynomial. Only an invariant lattice is needed.

Consequently distinct halfway matrices differ by at least $`1/2`$ since twice each is integral in the group ring image. A failed incidence test likewise has


```math
\|(I-s)(I+D)\|\ge1/2.
```


An error below $`0.01`$ on each matrix is harmless. Cluster at distance $`1/4`$, select the nearer of the two known traces by real part (trace error below 1969), and declare incidence when the product norm is below $`1/4`$. The error in that product is at most $`4(0.01)+0.01^2`$.

## Rounding a near return

Take a genuine Leech line $`u`$ with $`\|U(16)-I\|\le10^{-6}`$. For every shortest vector $`x`$, the number $`q_x=8(u,x)^2`$ is within $`\delta=2.5\cdot10^{-7}`$ of an integer $`k_x`$, since $`|e^{2\pi i r}-1|\ge4\operatorname{dist}(r,\mathbb Z)`$. We prove the rounded values are achieved **simultaneously** by an exact line.

Take one representative of each shortest pair, $`98280`$ in all. The orthogonal projector $`T`$ onto evaluations of quadratic forms has entries


```math
T_{xy}=\frac{13(x,y)^2-8}{65520}.
```


This follows by averaging products of two quadratics on the radius-two sphere using the design property. Equivalently substitute the spherical second and fourth moments to check that $`T`$ reproduces all quadratics, including the constant, and note its columns are quadratic.

Now $`Tq=q`$, so


```math
0\le k^t(I-T)k=\|(I-T)k\|^2\le\|k-q\|^2\le98280\delta^2<1/65520.
```


The left side is a multiple of $`1/65520`$ and therefore zero. Thus $`k_x=M(x,x)`$ for one real symmetric form.

Here is a short way to see that $`M`$ is again a rank-one form, suggested in independent review. The shell is a spherical six-design. Hence the first three power sums of $`q_x`$ over opposite pairs are


```math
131040,\qquad483840,\qquad2764800.
```


Indeed divide by the number $`N=98280`$ of pairs to get the spherical averages $`32^j(2j-1)!!/(24\cdot26\cdots(22+2j))`$. Rounding changes the sums by at most


```math
N\delta,\qquad 2\delta\sum q_x+N\delta^2,\qquad
 3\delta\sum q_x^2+3\delta^2\sum q_x+N\delta^3 ,
```


respectively. Even the last bound is below $`0.37`$. Both lists are integers, so all three sums agree exactly.

For a symmetric form the corresponding spherical moments are proportional to


```math
p_1,\qquad p_1^2+2p_2,\qquad p_1^3+6p_1p_2+8p_3,
 \qquad p_j=\operatorname{tr}(M^j).
```


This follows at once by Gaussian pairing and radial independence. Hence $`p_1=8`$, $`p_2=64`$, $`p_3=512`$. Each eigenvalue $`r`$ is at most eight. Since $`\sum r^2(8-r)=0`$, the only possibilities are zero and eight. Thus $`M=8u'u'^t`$ for an exact returning line $`u'`$.

At halfway the oscillator and twisted actions are independent of direction within this presentation. Each momentum phase differs from $`(-1)^{k_x}`$ by at most $`\pi\delta`$. Hence $`U(8)`$ is within $`10^{-6}`$ of an exact halfway answer. The [order-three obstruction](HairRotationTest.md) excludes even approximate returns at sixteen for the other proposed charge-one cases.

## One finite sampling convention

Suppose the measured $`U(8)`$ on each genuine allowed split has operator error at most $`10^{-7}`$ after phase calibration. Square the measured matrix and retain the record if its square is within $`5\cdot10^{-7}`$ of the identity. The squaring error is at most $`2\cdot10^{-7}+10^{-14}`$. Every retained halfway matrix is therefore safely within the clustering tolerance. To see all generators and triples one needs coverage. For instance a net within $`10^{-9}`$ in operator norm of $`H`$ around every exact return suffices, since


```math
\|e^{2\pi itH}-e^{2\pi itH'}\|\le2\pi|t|\,\|H-H'\|
```


by integration. Such finite nets exist by compactness. This is a sufficient resolution bound, potentially very costly. It supplies no net. The [separate correction argument](HairReturnRepair.md) treats errors in the stress itself with an unspecified threshold. It tests a specified time, after the mathematical proof that this time is earliest. Arbitrarily small positive times always look approximately like returns.
