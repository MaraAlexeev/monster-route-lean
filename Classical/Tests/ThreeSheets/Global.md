# A global control for the odd coefficient

**Proposed result for review.** A signed combination of four central-charge-24 lattice partition sections has zero linear coefficient in ordinary plumbing at **every pair in a genus-five trigonal fiber** and a nonzero odd term in trigonal plumbing. This rules out relying solely on cancellation on those pairs and linear identities shared by the lattice sections. All four theories have currents. The combination does not give a theory with $V_1=0$.

## Calculation

Use the Niemeier theta differences $T_{30}$ for $(D_{16}E_8,E_8^3)$ and $T_{12}$ for $(A_{11}D_7E_6,E_6^4)$, indexed by Coxeter number. Scale the second so their **ambient** genus-four forms agree. This is the genus-five cusp relation in [Codogni, Theorems 6.4–6.5](https://arxiv.org/pdf/1306.1183#page=16). Both vanish on curves through genus four and both are nonzero on curves in genus five. These are lattice partition sections after common oscillator normalization by [Carpi–Codogni, Theorem 7.4](https://arxiv.org/pdf/2605.26972#page=45).

Write $v(P)$ for the vector of normalized holomorphic one-forms in the local coordinate, and use the ambient period derivative

$$
D_h(P,Q)=d_\Omega T_h^{(g)}
\left[\tfrac12(v(P)v(Q)^t+v(Q)v(P)^t)\right].
$$

At $T_h^{(g)}(C)=0$, the coefficient of $q$ in $T_h^{(g+1)}$ for ordinary plumbing $xy=q$ with fixed normalization is

$$
\kappa_h D_h(P,Q),\qquad \kappa_h=a+bh,\quad b\ne0 .
$$

Only the common affine dependence matters. This is the step to check independently.

* The old period block varies by a universal multiple of the displayed symmetric tensor. The new off-diagonal column tends to $P-Q$ in the Jacobian. The exponential of the new diagonal period is a universal nonzero multiple of $q/E(P,Q)^2$ to first order, in the chosen node coordinates. See [Hu–Norton, §5.1.2](https://arxiv.org/pdf/1706.05366#page=30). In their regularized integral for the constant term, integrate $d\log(E(x,P)/E(x,Q))$ between the cutoffs. The two local prime forms supply the cutoff product and the two cross terms supply $E(P,Q)^2$ in the denominator.
* The first Fourier–Jacobi coefficient $s_h$ is a section of $2\Theta$. Its value at zero is $24h T_h^{(g)}=0$. The prime-form identity in [Codogni, §6.1](https://arxiv.org/pdf/1306.1183#page=14) makes $s_h(P-Q)/E(P,Q)^2$ a universal nonzero multiple of its Hessian at zero paired with $v(P),v(Q)$. Differentiating the root sum twice gives that Hessian as a universal nonzero multiple of $h\,d_\Omega T_h^{(g)}$, since $\sum_{\alpha\ \mathrm{root}}\alpha\otimes\alpha=2hI$. See [the heat equation in §6.2](https://arxiv.org/pdf/1306.1183#page=15). This is the only term depending explicitly on $h$.

In genus four the two $D_h$ agree. Hence $\kappa_{30}T_{12}^{(5)}-\kappa_{12}T_{30}^{(5)}$ has a double zero on the irreducible boundary. Separating boundaries also give double zeros for each difference by lower-genus equality and evenness in the off-diagonal period block. A nonzero weight-12 section would have slope at most six, excluded in genus five by [Carpi–Codogni, §9](https://arxiv.org/pdf/2605.26972#page=48). Thus on all smooth genus-five curves

$$
T_{12}^{(5)}=\eta T_{30}^{(5)},\qquad
\eta=\kappa_{12}/\kappa_{30}\notin\{0,1\}.
$$

Neither constant can vanish by nonvanishing in genus five and $b\ne0$. One can fix $\eta$ without any period sign convention by taking the ratio on one curve away from the zero divisor.

On a genus-five trigonal curve the diagonal $D_h(P,P)$ represents the curve derivative up to a common scalar by Schiffer variation. In one fiber write $v_i=v(p_i)$. We have $\sum v_i=0$ by trace of one-forms and $\sum D_h(p_i,p_i)=0$ by tangency. Polarization gives $D_h(p_i,p_j)=D_h(p_k,p_k)$ for three distinct indices. Therefore the off-diagonal values on these pairs also have ratio $\eta$.

Take $G=T_{12}-\eta^2T_{30}$ in every genus. The ordinary linear coefficient of $G_6$ at these pairs vanishes by the plumbing formula. Yet $G_5=\eta(1-\eta)T_{30}^{(5)}$ on curves. The latter has a simple trigonal zero generically since it is the Schottky difference times $\Theta_{E_8}$, by [Shepherd-Barron, §3](https://arxiv.org/pdf/1306.6253#page=11). The extra factor is generically nonzero, for instance by degenerating through successive trigonal handle removals to genus zero. Thus the movement of the unused sheet gives a nonzero response in $G_6$ at a general fiber.

**Where to distinguish the control.** Already in genus four, fixed-normalization plumbing of $G_5$ at unrestricted pairs gives $\kappa_{12}(1-\eta)D_{30}(P,Q)$, nonzero for some pair since otherwise $G_5$ would have slope at most six. On pairs from one ruling it vanishes by the same trace argument. A useful next calculation should use current absence away from the common fiber, additional lower-genus zeros, or constraints on an individual theory that fail for signed sums.

## Two tests for any genus

For the derivative of a single section over a family, on a general simply branched cover either the derivative vanishes or **all $2g+4$ branch values have the odd term**. Indeed, the cover with one branch distinguished is connected by the half-twist argument in [Test](Test.md). Vanishing of $u$ at that point is a closed analytic condition independent of frame. If it holds somewhere over each cover in a nonempty open, its locus maps onto that open under a finite map. It must be the whole irreducible component. Then $u$ vanishes at every ramification point, impossible for a nonzero section of degree $2g-8$.

For a fixed target coordinate with infinity unbranched, $R_2(z)=\sum_i r_i(z)^2$ is the coefficient of a quartic differential. At $b$ the two singular terms square with the same sign. Since $R_2=O(z^{-8})$,

$$
2R_2(z)=\sum_b\frac{h_b(0)^2}{z-b},
\qquad \sum_b b^k h_b(0)^2=0\quad(0\le k\le6).
$$

These identities are automatic. Yet $R_2\equiv0$ implies $u=0$ by the degree bound, even over the complex numbers. Testing $2g-3$ distinct ordinary values suffices by the numerator degree.

Take two separated handles over $z,w$ in one unbranched disk, omitting the **same** locally continued sheet $i$. Divide out the sewing units. If the two one-node rules hold on the coordinate axes and the constant term is zero, the coefficient of $q_1q_2$ in the **square of the difference** is $2r_i(z)r_i(w)$ regardless of the mixed coefficient in the original difference. Sum over $i$, then take $w\to z$, then approach a branch. Independent choices of omitted sheet give zero. This detects a term but supplies no reason for its absence.
