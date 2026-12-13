# What can one order-three symmetry tell us?

[Literature survey](../ResearchConnections.md) · [Earlier trace calculation](../AxisMoments/TriangleToMoonshine.md#why-54-recovers-the-lattice) · [Potts reconstruction](../AxisMoments/PottsRotations.md) · [Arithmetic check](literature_checks.py)

**Classical argument for review · 12 December 2026.** The parafermion embedding is due to Volpato. The proposed step here is to recover its stress from a trace of ordinary weight-two multiplication, then use the project's earlier conditional criterion. That criterion still needs human review.

## The question

If a theory has a symmetry that repeats after three applications, can we find the three-state Potts energy operator using only the multiplication table and the fixed subspace of the symmetry?

Let $V$ be strongly rational, holomorphic and of CFT type with central charge 24 and $V_1=0$. Assume a compact real form with positive invariant inner product, the vacuum of norm one, and an automorphism $g$ of order three preserving that real form. **Assume type zero and positivity of the split cyclic table.** The anomaly assumption matters.

Write $B=V_2$ on the real form, $xy=x_{(1)}y$, $L_x y=xy$, $P=\omega^\perp\subset B$, and $D=B^g$. The conformal vector is $\omega$, with $(\omega,\omega)=12$. There are two cases.

* **The orbifold has currents.** The source is already identifiable as Moonshine by reversing the [current-removing step](WindingGap.md#the-short-argument). At weight two the trace of $g$ is 54 in this case.
* **The orbifold has no currents.** The trace is 783. The fixed space has dimension 66,150. For any orthonormal basis $d_i$ of $D$, we propose the following formula for a real Virasoro vector of central charge $4/5$.

$$
\boxed{p=\frac{\omega}{30}-\frac{1}{2430}\,
\operatorname{proj}_{P}\sum_i d_i^2 .}
$$

Thus in the second case the full symmetry matrix can be discarded once its fixed space is known. If the [two-charge criterion](../AxisMoments/TwoCharges.md) holds, these two cases together would suffice to recognize Moonshine from a **single** such symmetry. The earlier [three commuting rotations](DefectTest.md) argument allows anomalies and makes different assumptions. This calculation supplies no reason that the first symmetry must exist.

## 1. The current at the crossing

Let $U=V^g$. Suppose both ends have no currents. The [order-three residue argument](../../PaperProof.md#6-prime-moves-between-quiet-theories) gives a unique twisted ground state of weight $2/3$ in the first twist and one in the opposite twist. With $H(\tau)=(\eta(\tau)/\eta(3\tau))^{12}$, the two possible ordinary twining functions are $H+12$ and $H+12+729/H$. The second has the required pole at the other cusp and begins $q^{-1}+783q+\cdots$. The first has no such pole and begins $q^{-1}+54q+\cdots$. See the [earlier calculation](../AxisMoments/TriangleToMoonshine.md#why-54-recovers-the-lattice) and [Paquette, Persson and Volpato, §6.2](https://arxiv.org/pdf/1601.05412#page=45) for the known Monster examples.

[Volpato, Theorem 2](https://arxiv.org/pdf/2609.03043#page=10) places the order-three parafermion algebra inside $U$. Its central charge is $3\cdot3/(3+2)-1=4/5$. This is the Potts algebra. For its physical role in the known Monster theory see [Honda, Kaidi and Orii, §2](https://arxiv.org/pdf/2605.10902#page=9).

Here are details that fix the coefficient and the real form. In the [auxiliary lattice extension](../../PaperProof.md#4-the-mirror-interchanges-both-labels), add a circle contribution of weight $2^2/12=1/3$ to the two opposite ground states. They become affine currents $e,f$ of charges $2,-2$. Use the Cartan current $h$ with $h_{(1)}h=6\mathbf1$, $e_{(0)}f=h$, $e_{(1)}f=3\mathbf1$. The only weight-one spaces of these charges are the two lines just described. The level-three Sugawara vector minus the Heisenberg vector is

$$
p=\frac{\tfrac12 h_{(-1)}h+e_{(-1)}f+f_{(-1)}e}{10}
  -\frac{h_{(-1)}h}{12}\in U_2 .
$$

This expression is the stress of the coset in [Volpato, equations (2.5)–(2.8)](https://arxiv.org/pdf/2609.03043#page=8). In particular $p^2=2p$ and $(p,p)=(p,\omega)=2/5$.

For $u\in U_2\cap P$, let $t(u)$ be the scalar of $u_{(1)}$ on the first twisted ground line. It acts by that scalar on $e$ and by the same scalar on $f$ by adjointness for the invariant bilinear form. Skew symmetry gives $e_{(1)}u=u_{(1)}e$ since higher terms would require weight zero at nonzero charge. With the vacuum-normalized invariant form, $(e,f)=-3$ since these are weight-one currents. Therefore

$$
(u,e_{(-1)}f)=-(e_{(1)}u,f)=3t(u).
$$

The other summand gives the same result. The pure lattice terms pair to zero with $u$. We obtain $(p,u)=3t(u)/5$.

## 2. A residue reads that scalar from weight two

Put $q=\exp(2\pi i\tau)$ and

$$
F_u(\tau)=\operatorname{tr}_{V}\left(g\,u_{(1)}q^{L_0-1}\right).
$$

The vector $u$ is primary since $V_1=0$ and $u\perp\omega$. The one-point transformation law of [van Ekeren, Möller and Scheithauer, Theorems 2.3 and 5.13](https://arxiv.org/pdf/1507.08142#page=5) gives a weight-two form on $\Gamma_0(3)$. In detail, finite Fourier transformation of the [split sector matrix](https://arxiv.org/pdf/1507.08142#page=18) sends the pair $(0,1)$ to $(1,0)$ under $S$ with coefficient one. Translation fixes the original trace and its third power fixes the twisted trace. The pair $(0,-1)$ gives the same insertion by contragredience. These transformations suffice for $\Gamma_0(3)$.

The product $H F_u$ has no poles in the upper half-plane. At infinity $F_u$ starts with $q\,\operatorname{tr}_B(gL_u)$ because the vacuum term vanishes and $V_1=0$. At the other cusp,

$$
H(-1/\tau)=729q^{1/3}+\cdots,\qquad
(F_u|_2 S)(\tau)=t(u)q^{-1/3}+\cdots .
$$

The local parameters at the two cusps have widths 1 and 3. The sum of residues of $H F_u\,d\tau$ therefore gives

$$
\operatorname{tr}_B(gL_u)+3\cdot729\,t(u)=0,
\qquad
(p,u)=-\frac{\operatorname{tr}_B(gL_u)}{3645}.
$$

Averaging $u$ over $g$ extends the last identity to all primary $u$ because $p$ is fixed and the trace is invariant. In particular its right side is real on the compact real form. Since the component along $\omega$ is $\omega/30$, this proves that the coset stress is real without choosing a real structure on the entire auxiliary extension.

## 3. Only the fixed subspace is needed

The untwisted one-point function of $u$ is holomorphic of weight two for the full modular group, hence zero. In particular $\operatorname{tr}_B L_u=0$. Since $L_u$ is symmetric and $g$ is orthogonal, $g$ and $g^{-1}$ give equal traces against $L_u$. The orthogonal projector onto $D$ is $(1+g+g^{-1})/3$. Thus

$$
\left(\sum_i d_i^2,u\right)
=\operatorname{tr}_B(\operatorname{proj}_D L_u)
=\tfrac23\operatorname{tr}_B(gL_u).
$$

This proves the displayed reconstruction formula. It also gives a test in the other case. With no subunit twisted weight, the constant at the second cusp vanishes, so the primary projection of the sum of squares vanishes.

As a normalization check, take $u=p-\omega/30$. The [known Potts multiplicities](../AxisMoments/PottsCubic.md#the-smaller-multiplication) give $(u,u)=29/75$ and $\operatorname{tr}_B(gL_u)=-7047/5$. The ratio is exactly $-3645$. The [script](literature_checks.py) checks these numbers, independently of the residue. It does not prove the modular, representation-theoretic or reconstruction inputs.

## Why a simple optimization fails

Given any subspace $D$ of dimension 66,150 containing $\omega$, use an orthonormal basis and set

$$
s(D)=\operatorname{proj}_P\sum_i d_i^2,\qquad R(D)=\|s(D)\|^2.
$$

This is intrinsic to the subspace. The known Potts fixed space is a **saddle** of $R$ among these subspaces. So neither maximizing nor minimizing this expression will pick it out.

To see this, first take any such $D$ closed under multiplication. Replace a unit $d\in D\cap P$ by $d\cos t+b\sin t$, for a unit $b\perp D$. The first derivative of $s$ is $2db$. It is perpendicular to $D$ by invariance of the form and closure, whereas $s\in D$. These rotations span the tangent space, so $R$ is stationary.

Now specialize to the [Potts spectrum](../AxisMoments/PottsCubic.md#the-smaller-multiplication) and $s=-2430(p-\omega/30)$. Choose $d,b$ to have energies $h,k$ under $L_p$. Differentiating again gives

$$
R''(0)=8\|db\|^2+4(s,b^2-d^2)
       =8\|db\|^2+9720(h-k).
$$

* Take $h=2/5$ and $k=1/15$. This is strictly positive.
* Take $k=2/3$ and fix $b$. At energy zero there are at least 57,477 independent directions in $D\cap P$. By the [second trace formula](Local-algebra-next.md#the-equations-on-the-traceless-space), the sum of $\|db\|^2$ over an orthonormal basis of **all** of $B$ is $\operatorname{tr}_B L_b^2=4620$. Some unit vector in the indicated zero-energy space therefore gives $R''(0)\le 8\cdot4620/57477-6480<0$.

The variations above need not stay closed under multiplication. This rules out an unrestricted optimization over subspaces. It leaves open what closure itself forces.

## Later test

[Reducing modulo five](FivePlanes.md) tests necessary consequences of the proposed formula, including a characteristic-polynomial check that excludes false positives. It leaves the existence of a suitable subalgebra open.

## What to ask next

Can the hypothesis about an order-three action be replaced by conditions on a **subalgebra** $D$ of the real weight-two table? Starting with a unital 66,150-dimensional subalgebra, compute the vector above. Seek a trace or positivity argument forcing $(p,p)=2/5$ and $p^2=2p$, or construct a subalgebra for which one fails. First try this on the known fixed space and on a random subspace of the same dimension containing $\omega$. The random example tests dimension alone. It is not a counterexample to a statement requiring closure.

There are two distinct existence questions. Even if closure forces the equations, the existence of a suitable subalgebra would still need proof. The immediate review question is whether the one-point residue and coset normalization above hold for every candidate with the stated symmetry.
