# The axis equations can pass degree twelve with no real solution

A positive real commutative algebra of dimension 25 already exhibits the problem. The two centered axis equations hold in every moment test through degree twelve. The moment matrix on polynomials of degree at most six is positive semidefinite. On **all homogeneous quadratics** the fourth moment is positive definite. Yet there is no such axis, even over the complex numbers.

The construction uses the [Grigoriev Boolean knapsack pseudoexpectation](https://www.sumofsquares.org/public/lec-lowerbound-knapsack). The short proof below gives the exact ranks. The [arithmetic check](counterexample.py) uses only the Python standard library.

## A positive algebra with the first two trace identities

Let $m=26$, write $d=m-1$, and take $P=\{x\in\mathbb R^m:\sum_i x_i=0\}$. Set

```math
n=47/192,\qquad b=23/12,\qquad A=13858/3,\qquad
c=\frac{m-2}{m A}.
```

Use the positive form $(x,y)=c\sum_i x_i y_i$ and coordinatewise multiplication followed by projection to $P$,

```math
(x*y)_i=x_i y_i-\frac1m\sum_j x_j y_j .
```

The cubic $f(x,y,z)=c\sum_i x_i y_i z_i$ is symmetric. Write $F_x y=x*y$ and let $\Pi=I-\mathbf1\mathbf1^t/m$. Extended by zero on the constants, $F_x=\Pi\operatorname{diag}(x)\Pi$. Expanding the projection in a trace gives

```math
\operatorname{tr}F_x=0,\qquad
\operatorname{tr}(F_xF_y)=A(x,y),\qquad
\operatorname{tr}(F_xF_yF_z)=A\frac{m-3}{m-2}f(x,y,z).
```

Indeed, for two or three factors every term with two or more rank-one projections has a factor $\sum_i x_i$, $\sum_i y_i$ or $\sum_i z_i$. The first two traces agree with the primary Moonshine rules. The cubic coefficient differs from 899.

One can adjoin an orthogonal identity $e$ with $(e,e)=3$, define $xy=x*y+(x,y)e/3$ on $P$, and put $\omega=2e$. The form stays invariant. For $a=x+\omega/48$ the equations $a^2=2a$, $(a,a)=1/4$ are equivalent to $x*x=bx$, $(x,x)=n$.

## A solution would require a nonintegral number of coordinates

The centered equations imply $x_i^2-bx_i=n/(mc)$ for every $i$. Let

```math
u=\sqrt{b^2+4nA/(m-2)},\qquad
r_\pm=(b\pm u)/2,\qquad t=\frac m2(1-b/u).
```

Every coordinate must be $r_-$ or $r_+$. Since the coordinates sum to zero, exactly $t$ of them must be $r_+$. But

```math
t(m-t)=\frac{m^2 n A}{4nA+b^2(m-2)}=\frac{55037047}{332011}
```

is nonintegral. No solution exists.

## What a truncated test sees

Take Boolean variables $z_i$, put $s=\sum_i z_i$, and substitute $x_i=r_-+u z_i$. Reduce powers by $z_i^2=z_i$. For $S\subseteq\{1,\ldots,m\}$ denote $\prod_{i\in S} z_i$ by $z_S$ and define

```math
L(z_S)=\frac{(t)_{|S|}}{(m)_{|S|}},\qquad
(v)_j=v(v-1)\cdots(v-j+1),\qquad (v)_0=1 .
```

Use this definition through degree $2K$ with $K=6$. It gives $L(1)=1$. For $j=|S|\le 2K-1$ the recurrence

```math
j L(z_S)+(m-j)\frac{(t)_{j+1}}{(m)_{j+1}}=tL(z_S)
```

shows that $L((s-t)q)=0$ for every admissible multiplier $q$. Thus $\sum x_i=u(s-t)$ vanishes under all these tests. Modulo the Boolean relations, $x_i^2=bx_i+n/(mc)$ exactly. Summing gives the norm relation and subtracting the mean gives the product relation, each under every multiplier of degree at most $2K-2$. This defines a functional on polynomials on $P$. Permutation symmetry gives zero mean and covariance $nI/d$ in orthonormal coordinates.

The first three moments even have the familiar formulas. On $P$, symmetric polynomials invariant under coordinate permutations in degrees two and three are multiples of the second and third power sums respectively. Contracting the third moment with $f$ gives $bn$, and $\|f\|^2=Ad$ by the second trace. Hence $M_3=bn f/(Ad)$.

## Positivity and exact ranks

For $0\le k\le K$ let $H_k(p,q)=L(pq)$ on degree at most $k$. In these examples $2K-1<t<m/2$. Use

```math
(t-j)z_S=\sum_{i\notin S}z_{S\cup\{i\}}\qquad (j=|S|<k)
```

inside the pairing. This is the relation $s=t$ multiplied by $z_S$, valid against every polynomial of degree at most $k$. Thus the degree-$k$ squarefree monomials span modulo the kernel. Their Gram entry for two $k$-sets with intersection size $h$ is

```math
\frac{(t)_{2k-h}}{(m)_{2k-h}}
=\sum_{\ell=0}^h\binom h\ell
  \frac{(t)_{2k-\ell}(m-t)_\ell}{(m)_{2k}} .
```

To see the equality, multiply by $(m)_{2k}$, factor out $(t)_{2k-h}$ and use the falling-factorial binomial formula on $t-2k+h$ and $m-t$. Every coefficient is positive. The matrix with entries $\binom h\ell$ is a Gram matrix of incidence vectors of $\ell$-subsets. At $\ell=k$ it is the identity. The squarefree block is positive definite. The affine substitution between $x$ and $z$ preserves the degree filtration, so

```math
H_k\succeq0,\qquad \operatorname{rank}H_k=\binom mk .
```

In particular, the constants and linear forms can be replaced in $H_2$ by homogeneous quadratics using $1=(x,x)/n$ and $x=(x*x)/b$. Their replacements are valid against all columns. Since $\dim\operatorname{Sym}^2(P)=\binom m2$, the entire homogeneous quadratic block is positive definite.

For $m=26$ the ranks of $H_5$ and $H_6$ are **65,780** and **230,230**. The rank condition in the [flat extension approach](AQuestionAboutAxes.md) fails. No positive measure can represent these moments, since the squared residuals of both axis equations have expectation zero and their equations have no common zero.

## Scope and checks

The same construction works at $m=12$, $K=3$ for a smaller example through degree six, and at $m=196884$, $K=6$ for the precise primary dimension. In those cases $t(m-t)$ equals $976989/27359$ and $712724460669/11834$ respectively. In the latter case the adjoined algebra also has the full first and second traces of [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16). On primary inputs the full second trace gains $2/3$ from the identity line, and multiplication by $\omega$ is $2I$.

Run `python3 -B counterexample.py` to check the quadratic numbers, recurrence, coefficients for every intersection size, and ranks. The argument disproves sufficiency of these low trace constraints, the two quadratic equations and positivity through degree twelve taken together. The third and higher Moonshine trace identities, the specific higher Moonshine moment formulas and the Ising fusion conditions remain outside this example. The example gives no competing vertex operator algebra.
