# The energy-one space and a weight-four test

[Eight flat directions](FlatDirections.md) · [Matrix argument](MatrixAxes.md) · [Exact Gram and trace calculations](flat_directions.py)

**Classical draft for review · 12 December 2026.** This supplies the two mode calculations used in the main argument. The first requires positivity and vanishing weight one. The second uses holomorphic modularity at central charge 24. We assume throughout that the charge-one stress gives a local maximum as in the [statement](FlatDirections.md#statement).

## Conventions and selection rules

Write $a_j=a_{(j)}$, $o(a)=a_{\mathrm{wt}(a)-1}$, $L_n=e_{n+1}$, $H=L_0$, $D=L_{-1}$ and $K=L_0^{\rm amb}-H$. The ambient translation is $T$. The two commuting Virasoro actions have nonnegative energies by the [norm argument](MixedMaximum.md#a-degree-seven-test). Zero energy for either action implies that its translation kills the vector. In particular the states of $K$-energy zero, called pure here, commute with all modes of the complementary stress. They form a subalgebra with stress $e$ and $T=D$ on it.

A primary below means a highest vector for $e$ unless indicated otherwise. The full space $B\cap e^\perp$ consists of primaries by $V_1=0$ and adjunction. Its $H$-energies are at most one. For a matrix coefficient of $Y(a,z)$ between primaries of energies $h$ at the input and $k$ at the output, write $F(a)$ for the coefficient of the single power allowed by the ambient grading. For $Ha=ra$,

$$
 F(L_{-n}a)=(-1)^n(r+nh-k)F(a),\qquad n\ge1.
$$

For $n=1$ use the $H$ commutator. For larger $n$ expand the iterate for $e_{1-n}a$. Negative Virasoro modes moved to the output give zero. Of the terms on the input only $D,H$ survive. Moving $D$ through the field gives the asserted formula, as in [the weight-two calculation](TriangleAlgebra.md#5-the-vanishing-product).

Two null descendants give the needed selection rules. In a partition $(n_1,\ldots,n_s)$ use $L_{-n_1}\cdots L_{-n_s}$ in that order.

* At energy one the null descendant is $(D^3-4L_{-2}D+2L_{-3})a$ for a primary $a$. Thus a nonzero coefficient requires
  $(k-h)((k-h-1)^2-4h)=0$.
* At energy four use the partitions of five in decreasing lexicographic order, starting with $(5),(4,1),(3,2)$ and ending with $(1,1,1,1,1)$. The coefficients of the null descendant are $208,-156,-128,54,64,-20,1$. For input energy four the selection polynomial has roots $0,1,4,9,16$.

Both null vectors have norm zero by the Virasoro commutators at central charge one. The [script](flat_directions.py) checks their Gram kernels and the stated polynomials. We can project a product onto primaries grade by grade. Its components along descendants are determined by the same commutators and adjunction, by decomposing each finite grade into descendants and their orthogonal complement.

## Squares in different directions

Let $E=\ker(H-I)$ on $B$ and $P$ be the pure primary space of grade four. Put

$$
 c_x=x_1x-2\|x\|^2e,\qquad m(x,y)=\operatorname{proj}_P(x_{-1}y).
$$

We claim

$$
 (c_x,c_y)=\tfrac23(x,y)^2+2\|m(x,y)\|^2\qquad(x,y\in E). \tag{1}
$$

First $EE\perp E$. The quadratic term in the spherical variation vanishes on $E$, so the cubic there vanishes by local maximality. Polarize. For two inputs from $E$ the possible primary outputs have energies $0,1,4$. Separating the line of $e$ leaves $Hc_x=0$ by the grade and $EE\perp E$.

For the calculation take unit $x,y$, let $\delta=(x,y)$ and set

$$
\begin{aligned}
 b&=\delta^2,\quad C=(c_x,c_y),\quad s=2+C,\\
 w&=x_1y-2\delta e,\quad t=\|w\|^2,\quad v=x_0y,\quad q=x_{-1}y .
\end{aligned}
$$

Then $Hw=0$ and $\|v\|^2=s$ by $[x_2,x_0]=(x^2)_1$ and $x_2y=0$. The primary commutator gives

$$
 L_n x_j y=(H+n-1)x_{n+j}y\qquad(n>0).
$$

Indeed $[L_n,x_j]=(Dx)_{n+1+j}+(n+1)x_{n+j}$ and $(Dx)_{k+1}y=(H-2)x_ky$. Thus $v-\delta Te$ is primary with energies zero and one only. Write $v_1$ for its energy-one component and $u=\|v_1\|^2$.

The descendants in $q$ are $\tfrac12 Dv_1$, $2L_{-2}w$ and

$$
 \delta\big(\tfrac13 L_{-4}+\tfrac49 L_{-2}^2\big)\mathbf1 .
$$

Indeed $L_1q=v_1+3\delta Te$, $L_2q=w+6\delta e$, $L_3q=0$, $L_4q=3\delta\mathbf1$. Subtracting the displayed descendants kills all four positive modes. They are mutually perpendicular with energies $2,2,4$ and squared norms $u/2,2t,7b/3$. The Gram entries in the ordered vacuum basis are $5,3,9/2$ (upper triangle). The remaining primary energies are $0,1,4$.

Here is a short way to extract precisely the energy-four contribution. Let $\Phi(h)=h(h-1)$, $U_p=x_{1-p}y$ and $(k_0,k_1,k_2)=(2,4,1)$. Evaluate

$$
 R(p)=\sum_{r=0}^2 k_r\,(y,[x_{1+p},(D^r x)_{1-p+r}]y).
$$

On a vector of energy $h$, $(D^r x)_{j+r}$ is the falling factorial of $H-h-1$ of order $r$ applied after $x_j$, by the $H$ commutator. Since $2+4a+a(a-1)=(a+2)(a+1)$, moving the undifferentiated $x$ across the inner product gives

$$
 R(p)=(U_p,\Phi(H)U_p)-(U_{-p},\Phi(2-H)U_{-p}).
$$

Use the decompositions above, $x_2y=0$ and $x_3y=\delta\mathbf1$. This gives

$$
\begin{aligned}
 R(-1)&=-2s+2u,& R(0)&=4b-2t,\\
 R(1)&=12b,& R(2)&=4t+u+12\|m(x,y)\|^2+26b.
\end{aligned}
$$

On the other hand the mode commutator gives $R(p)=\sum_i\binom{1+p}{i} B_i$, where $B_i=\sum_r k_r(y,o(x_i D^r x)y)$. Only two coefficients are needed,

$$
 B_2=2C,\qquad B_3=2+6C.
$$

Indeed $x_2Dx=2c_x$, $x_2D^2x=3Tc_x$, $x_3Dx=0$ and $x_3D^2x=6c_x$. These follow by moving $D$ through the modes, using the falling factorial above on $x$ and $x_0x=T(x^2)/2$. Also $o(Tc_x)=-2o(c_x)$. Now

$$
 2R(2)-5R(1)+4R(0)-R(-1)=B_2+2B_3.
$$

Substitution gives $24\|m(x,y)\|^2+8b+4+2C=4+14C$, proving (1) by homogeneity.

## Diagonalizing the pure operators

Pure zero modes preserve $E$ since they preserve $K$ and the ambient grade. All are symmetric on $E$. In fact it suffices by the recursion for $F$ to consider a pure primary $z$ of grade $r$. For $x,y\in E$, skew symmetry gives

$$
 (y,o(z)x)=(-1)^r(y,x_{r-1}z),
$$

since $y$ is ambient quasi-primary. Apply the first selection rule to the right side with input energy $r$ and output one. It requires $(1-r)r(r-4)=0$. Grade one is absent. Pure primaries of grades zero and four are ambient primaries of even weight, with symmetric zero modes. This proves the assertion.

A commutator of such operators is skew, and by the mode commutator is a sum of pure zero modes, hence symmetric. Thus it vanishes. In a common real orthonormal eigenbasis $x_i$ of $E$ we have for $z\in P$

$$
 (z,(x_i)_{-1}x_j)=(x_j,(x_i)_3 z)=(x_j,o(z)x_i).
$$

For distinct indices this is zero. Equation (1) proves orthogonality of their $c_{x_i}$.

At this point the [fourth variation and Bessel argument](FlatDirections.md#how-many-independent-directions-fit) give $d=\dim E\le23$, with $d\le7$ if $P=0$. These bounds have used no holomorphic traces.

## Two identities on weight two

Assume $P\ne0$ and take a real $J\in P$ of squared norm 54. Put $p=\operatorname{proj}_P J_3J$ and write $Y=o(J)$ and $R=-o(p)/60$ on $B'=B\cap e^\perp$. They preserve each $H$-eigenspace. Use the polynomials

$$
 A(h)=4h^2-h,\qquad B_{\ast}(h)=\frac{-908h^2+515h-27}{70},
 \qquad S(h)=(h-1)(h-1/16)(h-9/16).
$$

We claim on energy $h$ in $B'$ that

$$
 Y^2=-A(h)B_{\ast}(h)I+(A(h)+B_{\ast}(h))R,\qquad
 S(h)(R-A(h)I)=0 . \tag{2}
$$

The polynomials occur in [Dong and Nagatomo, Theorem 4.4](https://arxiv.org/pdf/math/9806051#page=17) for the even rank-one oscillator. Here we derive them for an arbitrary pure primary. In particular $p$ need not be proportional to $J$ at this stage.

For $a=1,3$ define $Z_a=\sum_{i=0}^4\binom4i J_{i-a}J$ and take zero modes term by term. On $B'$ we have $o(Z_1)=Y^2$ and $o(Z_3)=0$. To check this directly, $J_i$ kills $B'$ for $i\ge4$ by grading, $V_1=0$ and adjunction to the vacuum. For $n\le3$ the iterate identity is

$$
 o(J_nJ)=\sum_{j\ge0}(-1)^j\binom nj
 \big(J_{n-j}J_{6-n+j}-(-1)^nJ_{6-j}J_j\big).
$$

Only $n=3,j=0$ survives in the first product. In the second product, $j\le3$, so the alternating fourth difference of $\binom nj$ is zero. The output is as claimed.

Here are details for verifying the coefficients in (2) entirely with rational arithmetic. Put $s_r=J_{7-r}J$ at grade $r$. By the second selection rule, up to grade ten these states can have primary sources only at $0,1,4,9$. Grade one is absent. A grade-nine primary pairs to zero with $J_{-2}J$ by skew symmetry and odd grade. Its descendants also pair to zero by the positive mode recursion

$$
 L_n s_r=(r+3n-4)s_{r-n}\qquad(n>0).
$$

Thus only the vacuum and $p$ contribute, with initial coefficients 54 and 1. This statement includes $p=0$.

For each initial weight $l=0,4$ take the Gram matrix of the Virasoro descendants at level $r-l$, with unit top. Use partitions without parts one for the vacuum. Compute the column of pairings by applying the last recursion in partition order. Solve the Gram system, taking any representative modulo its kernel. Positivity makes the kernel a space of zero vectors. To evaluate each descendant on $B'$ replace an outer $L_{-n}$ on a state of weight $r'$ by $(-1)^n(r'+(n-1)h)$, by the first recursion with equal input and output energies. Include the initial coefficients and sum over $i$ in $Z_a$. The results are

| State | Coefficient of $I$ | Coefficient of $o(p)$ |
|---|---:|---:|
| $Z_1$ | $-AB_{\ast}$ | $-(A+B_{\ast})/60$ |
| $Z_3$ | $60(256/7875)SA$ | $(256/7875)S$ |

The degrees are at most five, since each nonconstant factor requires a part at least two. The [check](flat_directions.py) evaluates the four polynomials at six integers and checks the Gram systems, including the singular ones. This proves (2).

## One primary and three traces

Now use holomorphicity at central charge 24. The [modular moments](MixedMaximum.md#a-degree-seven-test) on $B'$ at charge one are

$$
 (M_0,M_1,M_2,M_3,M_4)=(196883,16405,3577,1450,1499/2),
 \qquad M_i=\operatorname{tr}_{B'} H^i .
$$

There must be an energy $h$ with $A(h)S(h)\ne0$. Otherwise the spectrum lies in $\{0,1/4,1/16,9/16,1\}$. The polynomial $h(h-1/4)(h-1/16)(h-9/16)$ would have trace $315d/1024$. The moments give $21735/1024$, requiring $d=69$, contrary to $d\le23$.

On this eigenspace (2) gives $Y^2=A(h)^2I$ for every $J$ of the prescribed norm. Operators for perpendicular choices of $J$ would anticommute by polarization. But they also commute. Indeed their commutator is a sum of zero modes of pure products of grade at most seven. By the second selection rule those products are descendants of the vacuum and weight-four primaries only. The same selection rule applies to two different primaries of weight four. Their descendants act symmetrically on $B'$ by the equal-energy recursion. The commutator is skew and symmetric, hence zero. Since each $Y$ is invertible at this $h$, two perpendicular choices are impossible.

Thus $P$ is a line. Write $R=\lambda Y$. At the chosen energy, $R=A(h)I$ and $Y^2=A(h)^2 I$, so $\lambda=\pm1$. Change the sign of $J$ if necessary to make $R=Y$ everywhere. By (2), $Y$ has the ordinary value $A(h)$ except for the possible value $B_{\ast}(h)$ at a root of $S$.

Finally,

$$
 \operatorname{tr}_{B'} H^kY=0\qquad(k=0,1,2).
$$

Indeed the three states $J,L_{-2}J,L_{-2}^2J$ act on $B'$ by $Y,(H+4)Y,(H+6)(H+4)Y$. On $e$ their zero modes vanish by skew symmetry, since positive modes of the stress keep them in the module of minimum grade four. Their span under ambient nonnegative Virasoro modes lies among pure descendants of $J$, of minimum grade four. Their Zhu bracket homogeneous components therefore have weights from four through eight. Apply [Zhu, Theorem 5.3.2 and the following observation](https://doi.org/10.1090/S0894-0347-96-00182-8) separately to each bracket-homogeneous component. Orthogonal splitting into Virasoro primaries and descendants in each finite grade supplies the spanning condition. Each component has a cusp form as its one-point function since the vacuum and grade-one coefficients vanish. The scalar multiplier is trivial at charge 24. No such cusp forms exist below weight twelve. Compare [Matsuo, Remark 4.3](https://arxiv.org/pdf/math/0007169#page=17).

With the exceptional counts $n_h$ the three equations become

$$
 \sum_{S(h)=0} n_h\,h^k(B_{\ast}(h)-A(h))=-(4M_{k+2}-M_{k+1})
 \quad(k=0,1,2).
$$

In the order $1,1/16,9/16$ the differences are $-9,9/128,-135/128$. The Vandermonde system gives $23,94208,4096$. For comparison [Matsuo, §4.2](https://arxiv.org/pdf/math/0007169#page=18) obtains these three numbers for the respective energy multiplicities in Moonshine at the sum of two orthogonal Ising vectors. That sum has an extra energy-two direction and fails our local maximum hypothesis. Our three counts refer to simultaneous eigenvalues of $H$ and $Y$. The first count alone exhausts $E$ by the dimension bound. This completes the input to the [circle argument](FlatDirections.md#what-a-single-primary-changes).

[Licenses and reuse](../../LICENSING.md)
