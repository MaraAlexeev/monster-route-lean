# When does a polynomial rank count actual solutions?

[Research plan](../ResearchPlan.md) · [Axis equations](Certificates.md) · [Counting argument](Count.md) · [Exact example](rank_test.py)

**Classical research note for review · 11 December 2026.** The stopping criterion below is an application of an existing theorem. The example is a control for the proposed use of algebraic geometry in this project. We have not verified the criterion for the Ising equations.

A computation on polynomials of degree two gives 29 independent classes. Allow higher-degree terms to cancel and repeat. The answer stays at 29 for five successive bounds. How many solutions are there? In the two systems below the answers are **29 and 1**. Even the ranks for polynomials of degree three agree for those five bounds.

## Two degree bounds

Let $F_k$ consist of polynomials of degree at most $k$ in a polynomial ring $F$ over the reals. Fix generators $g_i$ of an ideal $J$. Define

```math
L_D=\operatorname{span}\{ m g_i: m\text{ a monomial},\ \deg m+\deg g_i\le D\},
\qquad r(k,D)=\dim F_k-\dim(F_k\cap L_D),\quad D\ge k.
```

Here $k$ measures which polynomials we want to distinguish. The bound $D$ controls how much cancellation we allow in proving a relation. For fixed $k$ the ranks decrease weakly to $\dim\big(F_k/(F_k\cap J)\big)$. Indeed, each member of a basis of $F_k\cap J$ has some finite expression in the generators.

Equivalently, homogenize each generator to its own degree with variable $t$, and call the resulting ideal $H$ in $S=F[t]$. Then $r(k,D)$ is the rank of

```math
t^{D-k}:(S/H)_k\longrightarrow(S/H)_D.
```

Setting $t=1$ identifies homogeneous forms of degree $D$ with $F_D$, and $H_D$ with $L_D$. This gives the formula. A class killed only by a high power of $t$ explains how a relation of low degree can appear late.

## A test that permits stopping

Take $D\ge k+1\ge\max_i\deg g_i$. If

```math
r(k,D)=r(k+1,D)=r(k,D+1),
```

then their common value is $\dim(F/J)$. For a reduced finite system with all complex points real, this counts the points, including the possibility of zero. For a general ideal it need not count distinct real solutions.

This is the complex-case stopping criterion of [Lasserre, Laurent and Rostalski, Theorem 4](https://arxiv.org/pdf/0806.3874#page=5) in this notation. Their two comparisons use $s=k+1$, the multiples through $D$ and their first prolongation. By monotonicity the displayed equalities also force $r(k+1,D+1)$ to have the same value.

**Proof in this case.** Work in $W=F_k/(F_k\cap L_D)$. The first equality lets us reduce any polynomial of degree at most $k+1$ to a representative in $F_k$ modulo $L_D$. The last equality gives $F_k\cap L_{D+1}=F_k\cap L_D$.

Multiply a representative by a variable and reduce. Changing representatives changes the product by an element of $L_{D+1}$. After reduction the difference lies in $F_k$, so the last equality makes the operation well defined. The resulting operators commute. Indeed, both ways of multiplying twice give representatives equal to the same unreduced product modulo $L_{D+1}$, and their difference again lies in $F_k$.

The class of 1 generates $W$ under these operators. On it every generator $g_i$ acts by zero, since its degree is at most $k+1$ and the last multiplication reduces modulo $L_D$. Thus evaluation on this class gives $F/J\to W$. Reduction uses only true relations, so the natural map $W\to F/J$ is its inverse.

## Two small systems

Modify the [one-point example](Certificates.md#4-what-interpolation-misses). In nine variables $d,z_1,\ldots,z_8$, put $s=\sum z_i$ and use the generators

```math
d^2-d,\quad z_i^2-z_i,\quad(1-d)z_i,\quad d(s-a).
```

Both ideals are radical because the quotient by the Boolean equations is a product of fields. For $d=0$ only the origin is possible. For $d=1$ exactly $a$ entries must be 1. Thus $a=2$ gives 28 additional points and $a=1/2$ gives none.

| Product degree $D$ | $r(2,D)$ for $a=2$ | $r(3,D)$ for $a=2$ | $r(2,D)$ for $a=1/2$ | $r(3,D)$ for $a=1/2$ |
|---|---:|---:|---:|---:|
| 3 | 29 | 85 | 29 | 85 |
| 4, 5, 6 | 29 | 57 | 29 | 57 |
| 7 | 29 | 29 | 29 | 29 |
| 8 | 29 | 29 | 9 | 9 |
| 9 | 29 | 29 | 2 | 2 |
| 10 | 29 | 29 | 1 | 1 |

At $D=7$ both systems allow reduction from degree three to degree two. Only the first keeps rank 29 at the next step. This is precisely the comparison needed when multiplying a relation by a coordinate.

**Reproduce from the repository root** with Python 3.9 or later and assertions enabled.

```sh
python3 -B Classical/AxisMoments/rank_test.py
```

The [script](rank_test.py) enumerates the points separately from the rank calculation. For the latter, first reduce by the first three groups of equations. These reductions never increase degree. A basis consists of 1 and the functions $z_A$ supported on $d=1$, with $z_\varnothing=d$ and $z_A=\prod_{i\in A}z_i$ otherwise. Independence follows by testing the origin and then the Boolean cube. For $k\ge1$ keep $|A|\le k$.

The remaining rows at bound $D$ are exactly

```math
(|A|-a)z_A+\sum_{i\notin A}z_{A\cup\{i\}},\qquad |A|\le D-2.
```

Indeed any allowed multiplier reduces to a squarefree monomial on $d=1$, and each listed monomial is allowed. The number of independent relations lying in $F_k$ is the row rank minus the rank after keeping only columns with $|A|>k$. The script computes both over the rationals. These are polynomial systems, with no claim to satisfy the hypotheses of a vertex operator algebra.

## What to calculate for the Monster

Fix the [cubic presentation](Certificates.md#2-a-cubic-presentation-of-the-axis-ideal). Use its displayed generators throughout. Changing generators can change every intermediate rank. For the bounds below use output coordinates with the advertised degrees, or equivalently the fixed tensor bounds in the [cancellation audit](CancellationAudit.md). Choosing components of lower degree can allow larger multipliers at the same bound. The proposed argument for this ideal gives a finite reduced set of real axes under the compact real form hypothesis. It allows the empty set.

1. **First possible loss of the known quartic bound.** Assume the [degree-eight functional](Fourth.md) and its [vanishing on the displayed products](Certificates.md#3-what-the-finite-calculation-covers). A relation obtained through product degree four pairs to zero with every polynomial through degree four. Thus $r(4,4)$ is at least the formal Gram rank $R=47\,629\,748\,230\,816\,372\,335$. Product degree five is the first step at which this reasoning could lose part of the bound.
2. **Two ways to test that step.** Form the linear map taking a tuple of allowed multipliers to the degree-five part of their sum of products. Its kernel gives all cancellations down to degree four. Test the remaining polynomials against the degree-four Gram matrix. Alternatively, extend the functional through degree nine so that it still annihilates all allowed products. Pairing with quartics would give $r(4,5)\ge R$. No positivity in degree nine is required for this implication. A failed extension alone would not establish a rank loss.
3. **What would finish the count.** Bound the limiting quartic rank above the [no-pair threshold](Count.md), or certify the entire quotient by the stopping test with a count above that threshold. Try $k=5$ for the latter because [degree five interpolates the reference axes](AQuestionAboutAxes.md). This interpolation does not give a bound on $D$. Another sufficient result would be to show that the [quadratic trace functional](Quadratic.md) kills $F_2\cap L_D$ for every $D$.

The large ranks make literal matrix construction impractical. A useful next contribution would be a symbolic reduction of the degree-five cancellations using the fusion identities, or an example of a specific cancellation that escapes them.

[Licenses for reuse](../../LICENSING.md)
