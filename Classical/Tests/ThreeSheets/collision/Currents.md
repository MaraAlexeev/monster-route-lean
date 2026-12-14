# Why the choice of the two points matters

**Independent calculation of the factor in the PI’s proposal.** This is a second derivation for review. It addresses the proposed signed lattice example, not an identity for individual Moonshine candidates.

The PI’s construction distinguishes two conditions. In the easier test, the two points to be joined must lie over the same value of a degree-three map. In a theory with no weight-one states the first propagation coefficient vanishes for **any** two points on the lower surface. The two conditions can be distinguished without computing the numerical periods of a surface.

## The multiplier is proportional to $h+1$

For the pairs in the PI’s note let $T_h$ be the scaled difference of the two lattice theta functions. The scaling for $h=12$ relative to $h=30$ is $21504/480$ in [Codogni, Theorem 6.5](https://arxiv.org/pdf/1306.1183#page=16). Here $h$ is the Coxeter number shared by all the simple components within a pair.

Use ordinary sewing at two points $P,Q$ of a smooth curve, keeping the normalization fixed. The term of order one contracts the two current insertions over dual bases of the weight-one Lie algebra. This is the weight-one part of [the sewing map](https://arxiv.org/pdf/1909.04683#page=43). There are two ways of doing the sum for these lattices.

* In one simple Lie factor, the current two-point function is invariant under simultaneous zero-mode action. This follows by moving the zero-mode contour past both insertions. The vacuum and the dual pairings on any other sewn handles are invariant. Consequently its restriction to that factor is a scalar multiple of the invariant form. Its contraction over the factor is its contraction over a Cartan subalgebra times dimension divided by rank. For the simply laced root systems here that ratio is $1+h$. In fact it is $31$ for $D_{16}$ and $E_8$ and $13$ for $A_{11},D_7,E_6$. The ratio is common to all factors within each lattice. The Cartan directions exhaust the 24 free boson currents.
* For these 24 currents use [Tuite–Welby, Proposition 7.1 and equations (131), (133)](https://arxiv.org/pdf/2312.13717#page=38) and their [lattice decomposition](https://arxiv.org/pdf/2312.13717#page=40). With a fixed list of momenta $\lambda_a$ around the handles, the Cartan contraction, divided by the common oscillator factor, is the theta summand times
$$
24\,\omega(P,Q)+
\sum_{a,b}(\lambda_a,\lambda_b)\nu_a(P)\nu_b(Q).
$$
Here $\omega$ is the normalized bidifferential and the $\nu_a$ are normalized one-forms. Their normalization can change the same common nonzero scalar for both lattices. The first term multiplies $T_h$ in a difference, so it disappears where $T_h(C)=0$. The second term is the directional period derivative $D_h(P,Q)$ times a common scalar, by differentiating the exponential theta series.

Passing from the oscillator normalization to the theta section introduces a term proportional to the lower value. That term also disappears at a zero. Hence in these conventions the ratio of the coefficients multiplying $D_h$ is

$$
\eta=\frac{\kappa_{12}}{\kappa_{30}}=\frac{13}{31}.
$$

This argument uses the comparison of ordinary sewing with the common lattice normalization. To audit it, check the equality first on the Schottky sewing charts where the current formulas are derived. In continuing to a special curve keep the terms proportional to $T_h$ until restriction to its zero. No division by a vanishing theta difference is required. As a separate check on the structure of the formula, [Hu–Norton §5.1.2](https://arxiv.org/pdf/1706.05366#page=30) gives the old-period variation and regularized new period, and [Codogni §§6.1–6.2](https://arxiv.org/pdf/1306.1183#page=14) gives the root contribution. The PI’s original argument needs only affine dependence on $h$ with nonzero slope and avoids fixing a convention for the coefficient.

## The obstruction

Assuming this comparison, the signed sum is $G=T_{12}-(13/31)^2T_{30}$. On the genus-five curve locus the PI’s slope calculation gives $G_5=\eta(1-\eta)T_{30}^{(5)}$ with $\eta(1-\eta)=234/961$. Its simple trigonal zero survives. In contrast, ordinary plumbing in genus six on pairs from one trigonal fiber cancels because $13\eta-31\eta^2=0$.

At genus four, unrestricted pairs supply a direct way to reject the control. The two ambient derivatives coincide there, so their coefficient in $G_5$ is proportional to $13-31\eta^2=234/31$, nonzero. The genus-four Schottky quadric cannot vanish on every pair of canonical points since they span the canonical space. Its restriction to pairs on one trigonal ruling vanishes by polarization.

**What this would rule out.** Linear tests that use only one fiber can reproduce the cancellation even with currents present. To use the full weight-one gap, retain the two independently chosen points of the normalization. The control is a signed sum, so a test using factorization of a single theory can also distinguish it.
