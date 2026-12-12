# The 783-dimensional cubic at a Potts maximum

[What a root gives](PottsRoots.md) · [The other square test](PottsSquare.md) · [Exact arithmetic](potts_cubic.py)

**Classical research draft for review · 12 December 2026.** Assume the [compact real hypotheses](TriangleToMoonshine.md#statement) and one local maximum of the weight-two cubic at height $\sqrt{10}$. No group action is assumed. The existence of this first maximum remains open.

One order-three symmetry splits off a complex space of dimension 783. Multiplication on it gives a cubic. We derive an operator identity for this cubic and recover two constants, **98** and **1002**, that also appear in Höhn's construction of the largest Fischer group. The same calculation puts an upper bound on the cubic. [Attaining the bound](PottsRoots.md) gives an Ising vector and explains the action of its involution on all 783 coordinates.

The [root reconstruction](RootExtraction.md) uses the full matrix identity (3) to force 306,936 root rays. Together with [the Ising argument](PottsRotations.md) it reduces the existence question on this route to finding the first Potts maximum. Matching two scalar contractions alone would not justify the reconstruction.

## The smaller multiplication

Use the bilinear invariant form $(\ ,\ )$, compact conjugation and $\langle x,y\rangle=(x,\bar y)$, linear in the first slot. On $B=V_2$ write $xy=x_{(1)}y$. The [single maximum calculation](TriangleToMoonshine.md#two-useful-limits) gives a real stress $p$ with $p^2=2p$, $(p,p)=2/5$, the three-state Potts extension and its order-three automorphism $g$. Set $f=\omega-p$, $H=L^p_0$, $D=L^p_{-1}$ and $h=2/3$.

| Energy of $H$ on $B$ | 0 | $1/15$ | $2/5$ | $2/3$ | 2 |
|---|---:|---:|---:|---:|---:|
| Dimension | 57,478 | 129,168 | 8,671 | 1,566 | 1 |
| Action of $g$ | fixed | moving | fixed | moving | fixed |

Let $C=\ker H\cap B$. Choose one primitive cube root of unity. Write $S$ for its eigenspace at energy $h$. The other one is $\bar S$, so $n=\dim S=783$. Indeed compact conjugation preserves the Potts algebra by uniqueness of its extra primary line. It therefore permutes its isotypic types. Positivity of $(x,\bar x)$ and invariance of the form under $g$ force the conjugate type to carry the inverse eigenvalue. In particular $g$ commutes with compact conjugation. The [Virasoro fusion rule and Potts module list, Lam–Yamauchi (2.2) and Theorems 2.5–2.6](https://arxiv.org/pdf/1311.2829#page=4) give

$$
 SS\subseteq\bar S,\qquad S\bar S\subseteq C+\mathbb C p,\qquad CS\subseteq S .
$$

Indeed $h$ fused with $h$ permits highest weights $0,h,3$, and the charges add modulo three. States of $C$ have zero $p$-translation by positivity and their modes commute with the $p$-action. The sum $C+\mathbb C p+S+\bar S$ is therefore closed. Define

$$
 x\ast y=\tfrac32\overline{xy},\qquad
 T(x,y,z)=\langle z,x\ast y\rangle=\tfrac32(xy,z),\qquad x,y,z\in S.
$$

The product is conjugate-linear in both arguments. The cubic tensor $T$ is complex trilinear and symmetric.

## The mixed identity

For unit $x,y\in S$ put

$$
 b_x=x\bar x,\quad A=(b_x,b_y),\quad B'=\|x\bar y\|^2,\quad
 J=|(x,\bar y)|^2,\quad G=\|xy\|^2 .
$$

We will prove

$$
 A-B'=\tfrac89(1-J),\qquad
 \boxed{\ \|x\ast y\|^2=3A-J-\tfrac{11}3\ }. \tag{1}
$$

Here is the mode calculation. Use subscripts for VOA modes, write $L_j=L^p_j$, and put $a=h^2/(p,p)=10/9$. The squared norm of the projection of $\bar x y$ to $p$ is $aJ$. At grade three the squared norm of the projection of $\bar x_0 y$ to the extra primary line of energy three is $wJ$ for a constant $w$. Indeed the zero mode of the primary on the one-dimensional top of the chosen Potts module is a scalar, the same on each copy. Invariance identifies the pairing against $\bar x_0y$ with that zero-mode pairing up to sign. There are no lower ambient grades carrying the charged module. We determine $w$ by taking traces below.

First $\|x_0 y\|^2=G-B'+A$. Subtract the two commutators

$$
 [\bar x_2,x_0]-[\bar x_1,x_1]=(b_x)_1
$$

and use $\bar x_2 y=0$ and adjunction. Next take the second difference of

$$
 R(j)=\big(\bar y,[x_{1+j},(D\bar x)_{2-j}+2h\bar x_{1-j}]y\big).
$$

With $U_j=\bar x_{1-j}y$ and $V_j=x_{1-j}y$, the energy commutator $[H,\bar x_k]=(D\bar x)_{k+1}+h\bar x_k$ gives

$$
 R(j)=\langle HU_j,U_j\rangle-\langle(2h-H)V_{-j},V_{-j}\rangle .
$$

Only three values enter.

* $R(1)=3(a+w)J$. The only nonzero energy of $U_1$ is three. Its two components there are the half-translation of the $p$ component of $\bar x y$ and the extra primary. Energy two in this grade would require a vacuum-type highest vector in ambient grade one, which is absent. The derivative coefficient follows from $L_1U_1=H(\bar x y)$, and $V_{-1}=0$.
* $R(0)=2aJ-hG$ by the two products in grade two.
* $R(-1)=-h(G-B'+A)+hG/2$. Here $U_{-1}=0$. The two possible energies of $V_1$ are $h,h+1$. Since $L_1V_1=hxy$, the higher component is $D(xy)/2$ of squared norm $hG/2$.

In the mode commutator the coefficient at index $i$ is $\binom{1+j}{i}$. The resulting mode index is independent of $j$. The second difference retains exactly $i=2$. Since $x_2\bar x=0$ and $x_2D\bar x=(2h-H)b_x$, this gives

$$
 R(1)-2R(0)+R(-1)=2h A-2a.
$$

Consequently

$$
 G=2A-\tfrac23 B'-2a+(a-3w)J .
$$

Homogenize with $I_0=\|x\|^2\|y\|^2$ in place of the constant 1. Polarize separately in the two variables, then exchange the two unbarred slots. This fixes $G$, exchanges $A,B'$ and exchanges $I_0,J$. Subtraction gives

$$
 \tfrac83(A-B')=3(a-w)(I_0-J). \tag{2}
$$

## A trace determines the constant

On the Hermitian matrices on $S$ consider the real linear map $b$ given by $b(xx^\dagger)=b_x$, extended complex linearly to all matrices. Equivalently $b(xy^\dagger)=x\bar y$. Give matrices the Hilbert–Schmidt metric and put $\mathcal B=b^\dagger b$. We claim its spectrum is

| Subspace | Dimension | Eigenvalue |
|---|---:|---:|
| Scalars | 1 | 990 |
| Actions of $C_0=C\cap f^\perp$ | 57,477 | 4 |
| Orthogonal complement | 555,611 | 0 |

For real $d\in C_0$ of norm one let $M_d$ be multiplication by $d$ on $B$. It commutes with $H$ and kills $p$. The [Matsuo traces, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) give

$$
 \operatorname{tr}(H^j M_d)=0\quad(0\le j\le3),\qquad
 \big(\operatorname{tr}(H^jM_d^2)\big)_{j=1,2,3}
 =(248,168/5,248/25).
$$

One can extract these by expanding the traces of powers of $H+tM_d$. The four transverse energies separate the first traces. Applying the polynomial $H(H-1/15)(H-2/5)$ in the second calculation gives trace of $M_d^2$ equal to 8 on the whole energy-$h$ space, hence 4 on $S$ by conjugation. The restriction to $S$ is $b^\dagger d$ by invariance. Polarization gives the second row of the table. Meanwhile every unit $x$ has the same projection of $b_x$ onto the two stress lines,

$$
 b_0=\tfrac53p+\tfrac{10}{87}f,\qquad
 \|b_0\|^2=\tfrac{110}{87}.
$$

Thus $b(I)=n b_0$ and $n\|b_0\|^2=990$. This proves the table.

Sum (2) over all ordered pairs of orthonormal basis vectors, including equal indices. The two sums on the left before subtraction are $\|b(I)\|^2=990n$ and $\operatorname{tr}\mathcal B=990+4\cdot57477$. The difference is $\tfrac89 n(n-1)$. Hence $w=26/81$. Substitution gives (1).

There is a check in the next grade. The alternating map $x\wedge y\mapsto x_0 y-\tfrac12 L_{-1}^{\rm amb}(xy)$ has squared norm $G-B'+A-G=\tfrac89(1-J)$ by adjunction. Independent polarization gives a scaled isometry on the exterior square. Its vectors are primary for both stresses, by the $L_1$ calculation and ambient primarity after subtraction. The dimension $\binom{783}{2}=306153$ is exactly half the [grade-three primary count](TriangleToMoonshine.md#why-the-extra-field-exists) at $h$. Thus the image exhausts that space of opposite charge.

## Two contractions and a bound

Let $T_i$ be the symmetric matrix with entries $T_{ijk}$ in an orthonormal basis. On complex matrices set

$$
 \mathcal K(X)=\sum_i T_i^\dagger X^{\mathsf t}T_i,\qquad
 \mathcal J(X)=\operatorname{tr}(X)I.
$$

The quadratic form of $\mathcal K(xx^\dagger)$ at $y$ is $\|x\ast y\|^2$. Equation (1) therefore gives

$$
 \mathcal K=3\mathcal B-\mathrm{Id}-\tfrac{11}3\mathcal J.
$$

The three eigenvalues in the table become $98,11,-1$. In particular

$$
 \mathcal K(I)=98 I,\qquad
 \boxed{\ \mathcal K^2=10\mathcal K+11\,\mathrm{Id}+11\mathcal J\ }. \tag{3}
$$

For comparison, [Höhn, Proposition 2.12 and (2.30)–(2.32)](https://arxiv.org/pdf/2609.33331#page=21) computes the trace form and a contraction of five cubic tensors in the explicit Conway–Parker model. The trace form follows here from $\mathcal K(I)=98I$. To obtain the second identity, use $\mathcal K_{ij;kl}=\sum_a\overline{T_{ail}}T_{ajk}$. Multiply the entries of (3) by $T_{ilr}$ and sum over $i,l$. This gives

$$
 \sum_{a,b,c,d,i,l}
 \overline{T_{a i d}}\,T_{a j c}\,
 \overline{T_{b c l}}\,T_{b d k}\,T_{i l r}
 =(10\cdot98+11+11) T_{rjk}=1002\,T_{rjk}.
$$

The derivation uses neither the coordinates of the known model nor its symmetry group.

For a unit $x$ let $D_x=\mathcal K(xx^\dagger)$ and $t=\langle D_x x,x\rangle=\|x\ast x\|^2$. From (3) and self-adjointness,

$$
 \operatorname{tr}D_x=98,\qquad \operatorname{tr}D_x^2=10t+22 .
$$

In the decomposition $\mathbb C x\oplus x^\perp$, drop the off-diagonal squares and use Cauchy–Schwarz on the second block. Then

$$
 t^2+\frac{(98-t)^2}{782}\le10t+22,
 \qquad (9t-100)(87t+76)\le0 .
$$

This gives $|T(x,x,x)|\le\|x\ast x\|\le10/3$. At $t=100/9$ the operator must be $I/9+11xx^\dagger$. In fact $D_x$ is the square of the conjugate-linear map $y\mapsto x\ast y$, so this map preserves the unique leading line. A phase choice gives $x\ast x=10x/3$.

## Why these estimates stop short

At a maximum of $|T(x,x,x)|$ rephase so its value is $\mu>0$. Then $x\ast x=\mu x$ by differentiation and $t=\mu^2$. For a perpendicular unit $y$, vary along $x\cos\theta+y\sin\theta$, choosing the phase of $y$ so $T(x,y,y)$ is nonnegative. Second variation gives $|T(x,y,y)|\le\mu/2$. Hence on $x^\perp$ the eigenvalues of $D_x$ are at most $t/4$. Indeed the conjugate-linear square root $y\mapsto x\ast y$ is self-adjoint for the real inner product and preserves the perpendicular space. Apply the bound to its real unit eigenvectors. Therefore

$$
 10t+22\le t^2+\tfrac t4(98-t),\qquad 3t^2+58t-88\ge0.
$$

Even this local test permits $t=2$, far below the target 9. Take one leading entry 2, then 128 copies each of $3/8\pm1/\sqrt{128}$ and 526 zeros. The entries have exactly the required first two power sums and obey the transverse cap. This is a list of numbers only. It need not arise from a cubic satisfying (3).

**What the average misses.** Averaging $\|x\ast x\|^2$ over the complex unit sphere gives $2\|T\|^2/(n(n+1))=1/4$, by the complex fourth moment and $\|T\|^2=98n$. The upper endpoint is over forty times the mean. The [reconstruction](RootExtraction.md) gets around this failure by using (3) on the full matrix space. It supplies the endpoint directly.

Run `python3 -B Classical/AxisMoments/potts_cubic.py` for the arithmetic. Independent AI calculations checked the mixed identity, normalization and contractions. These arguments await human review.

[Licenses and reuse](../../LICENSING.md)
