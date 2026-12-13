# When a symmetry modulo a prime lifts

[Overview](../TensorGeometry.md) · [Trace identities](Local-algebra-next.md) · [Constants](check_tensor_arithmetic.py) · [Six contractions](check_local_rigidity.py)

**Proposed classical argument for review · 13 December 2026.** The calculation concerns solutions of explicit trace equations. It starts with tables that already exist in characteristic zero. We give sufficient precision bounds and make no claim that they are optimal.

## Statement

Let $R$ be the ring of integers of a finite extension of $\mathbb Q_p$, $p\ge5$. Use powers of **$p$**, even when the extension is ramified. Take two free rank-196,883 modules with perfect symmetric forms and integral symmetric cubics satisfying [the mixed trace equations through length five](Local-algebra-next.md#the-equations-on-the-traceless-space), with the alternating part canceled as there. These are the primary cubics. Their contractions use the inverse metrics. The identity of the full unital algebra is external to this space.

Suppose there is an isometry modulo $p^k$ identifying the cubics modulo $p^k$. The following minimum values suffice for an exact isometry over $R$.

| Prime | $k$ sufficient | Modulus at this precision | Congruence retained |
|---|---:|---:|---:|
| $5$ | 2 | 25 | 5 |
| $7$ | 2 | 49 | 7 |
| $11$ | 3 | 1,331 | 121 |
| $13$ | 3 | 2,197 | 13 |
| $\ge17$ | 1 | $p$ | $p$ |

The corrected equivalence is unique among exact ones with the same reduction modulo $p$. For a self-comparison, any map moving something modulo $p$ therefore gives a **nonidentity symmetry**. Its order equals the order of the reduction modulo $p$. An extra factor in the order of the initial approximation modulo $p^k$ need not survive.

On the full weight-two table take the distinguished vector $\omega$ with $(\omega,\omega)=12$ and $L_\omega=2I$. An isometry fixing $\omega$ and preserving the primary cubic preserves the full multiplication, by the [block formula](Local-algebra-next.md#the-equations-on-the-traceless-space). Conversely, at $p=5$ every invertible $R/25R$-linear multiplicative map of the full table modulo 25 automatically preserves both. It fixes the unit $\omega/2$, and the [first trace](Orbifold-next.md#classical-inputs) gives

$$
\operatorname{tr} L_{xy}=32814(xy,\omega)=65628(x,y).
$$

The coefficient is a unit modulo five. Thus in this case one can search directly for a multiplicative map.

## Why the correction works

An isometry modulo $p^k$ first lifts to an isometry of the forms alone. Given a lift with Gram matrix $G+E$, where $E$ is divisible by $p^k$, multiply it on the right by $I-G^{-1}E/2$. The new error is divisible by $p^{2k}$. Iterate. Use that isometry to work on one space. The current and target cubics are now $f$ and $f+h$, with $h\in p^k$ in tensor coordinates.

Write $F_x,H_x$ for the metric slices of $f,h$ and define $(Dx,y)=\operatorname{tr}(H_x F_y)$. Let $K(L)=\sum_i F_{e_i} L F_{e^i}$ for dual bases. Put $A=13858/3$. We use two conclusions of the [contraction calculation](Local-algebra-next.md#remove-the-rotations).

1. For a skew-adjoint $L$, write $\rho(L)f$ for the infinitesimal orthogonal action with slices $[L,F_x]-F_{Lx}$. Its $D$ is $(2K-A)L$. On skew endomorphisms $K$ satisfies the quadratic with roots $845/3,-1/3$. Thus $2K-A$ satisfies the quadratic with roots $-4056,-4620$.
2. If a symmetric variation $y$ solves the linearized equations and its $D$ vanishes, then $137417280\,y=0$. This is an identity **before dividing by the final coefficient**. In the [six rows](Local-algebra-next.md#six-contractions-over-the-complex-numbers) the only divisions in the contractions and elimination are by powers of two and three. The same calculation works modulo $p^r$ for $p\ge5$. All diagrams contract dual indices. Alternatively diagonalize the perfect form over $R$ and adjoin square roots of its diagonal units by a faithfully flat extension.

Write

$$
\alpha=v_p(4056\cdot4620),\qquad
\beta=v_p(137417280),\qquad b=\max(\alpha,\beta).
$$

Take $k>b$. Because both cubics solve the same equations, the linearized equations for $h$ hold modulo $p^{2k}$. In particular $D+D^*$ vanishes to this precision by the quadratic trace. Solve

$$
(2K-A)L=(D-D^*)/2 .
$$

The quadratic in step 1 gives an inverse with denominator dividing $4056\cdot4620$, without dividing by the difference of the roots. Thus $L$ is skew and divisible by $p^{k-\alpha}$. Set $y=h-\rho(L)f$. The rotation is tangent exactly, and $D(y)$ is zero modulo $p^{2k}$. Step 2 gives

$$
y\in p^{2k-\beta},\qquad \rho(L)f\in p^k .
$$

The second estimate is important. Although the matrix $L$ may have lost precision, its first action on $f$ has lost none.

Correct the current cubic by the isometry $\exp L$. Its tensor action is $\exp(\rho(L))$. The exponential converges since $k-\alpha\ge1$. For every $n\ge2$ the valuation of the $n$th term on $f$ is at least

$$
k+(n-1)(k-\alpha)-v_p(n!)\ \ge\ 2k-\alpha ,
$$

using $v_p(n!)\le n-2$ for $p\ge5$. The new error is therefore in $p^{2k-b}$. The precision strictly increases. Iteration converges to an exact map preserving the starting map modulo $p^{k-\alpha}$. Factoring the three integers gives the table.

For uniqueness, the characteristic-zero stabilizer is finite by step 1 and the zero Lie algebra criterion. A matrix of finite order in $I+pM(R)$ is the identity. For example, the convergent logarithm has inverse exponential there, and a finite-order matrix has logarithm zero. Apply this to the ratio of two possible lifts. This also preserves every relation among reductions that do lift.

## At a good prime the symmetry groups agree

There is a converse at $p\ge17$. Once the two integral models with perfect forms exist, **every** isometric cubic equivalence over the algebraic closure of the fraction field is integral after finite extension. Reduction gives a bijection with isometric equivalences over the algebraic closure of the residue field. In a self-comparison this is a group isomorphism.

First, at these primes both denominators in the correction are units. The argument works with a uniformizer $\pi$ in place of $p$ even after ramified extension, by replacing the exponential step as follows. Lift an isometry modulo $\pi^r$ as an isometry of forms. Divide the resulting cubic discrepancy by $\pi^r$ and reduce modulo $\pi$. It is a tangent vector, hence a unique infinitesimal rotation by steps 1 and 2. Correct by $I+\pi^r L$ modulo $\pi^{r+1}$ and repeat. Two distinct exact lifts agreeing modulo $\pi$ would differ at a first higher digit by an infinitesimal stabilizer, which is zero. Any residue equivalence over the algebraic closure uses only a finite residue extension, which can be lifted by an unramified extension.

For the converse take a generic equivalence over a finite extension and use elementary divisors to make its matrix $\operatorname{diag}(\pi^{a_i})$ in integral bases on the two sides. Perfection of the forms forces $\sum_i a_i=0$ by determinants. Transport the covariant metric and cubic together. The target components are the corresponding source components multiplied by $\pi$ to the weight $-a_i-a_j$ or $-a_i-a_j-a_k$. Therefore every negative-weight source component vanishes upon reduction.

If some exponent is nonzero, divide all the exponents by their common positive gcd to obtain integers $b_i$. Over the residue field act on the reduced source by $\operatorname{diag}(t^{b_i})$. The transported components have no negative powers of $t$, and the metric determinant is unchanged. Hence at $t=0$ the metric is still perfect and the same contraction equations hold, since they use only the metric, its inverse and the cubic. The surviving weight-zero components are fixed by that diagonal group. Its derivative is nonzero because the $b_i$ are relatively prime. This contradicts step 1 applied to the limiting solution over the residue field. Thus all exponents are zero. Integrality, existence of lifts and uniqueness give the stated bijection.

Consequently a single **geometric** reduction at a good prime would suffice to test the entire orthogonal symmetry group. Looking only over the smallest finite field might miss maps defined over extensions. Neither direction gives a lower bound on the group's size.

## Scope and a practical test

An algebraic complex table can be studied at primes of a number field of definition. An exact local symmetry then supplies a complex symmetry. Indeed the polynomial equations for an isometric automorphism, with one chosen nonidentity entry of its difference from $I$ made invertible, have a solution in an extension field. They therefore have one over the algebraic closure of the field of definition. On a positive real table every complex orthogonal stabilizer element $g$ is real. Its adjoint also preserves the real cubic since $g^*=\bar g^{-1}$, so $gg^*$ belongs to a finite group. Being positive Hermitian, it equals $I$.

The [algebraicity argument](Local-algebra-next.md#from-rigidity-to-finiteness) would give good integral tables away from finitely many places by clearing denominators. It does not identify the bad places for an unknown theory. [Carnahan's integral form](https://arxiv.org/pdf/1710.00737#page=33) gives much more for known Moonshine. It cannot be assumed for a hypothetical different theory. Nor does the correction construct an integral table from a solution given only over a finite field. Passage from a table symmetry to a symmetry of the full vertex operator algebra is a separate [reconstruction proposal](Orbifold-next.md).

**First test.** Given a linear multiplicative map modulo five, try a lift $T+5X$ modulo 25 in the full table. Choose any integral representative $T$ of the map. For each pair of basis elements impose over $R/5R$

$$
X(xy)-(Xx)(Ty)-(Tx)(Xy)
=\frac{(Tx)(Ty)-T(xy)}5 .
$$

This is linear in $X$. If soluble and the reduction is a nonidentity automorphism, the theorem supplies all further corrections. The hard open step is to force such a reduction and solvability. At a good unramified place of residue characteristic at least 17, one can instead seek a single isometric table symmetry in the residue field.
