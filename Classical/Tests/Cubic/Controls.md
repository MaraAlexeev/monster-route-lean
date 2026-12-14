# A genuine maximum at charge two for the projected tests

Argument for review. [Rational check](control/check.py) · [Masses](control/mass.py) · [Extra rows](control/higher.py)

**Claim.** There are positive-metric real symmetric cubic tensors on the specified primary space with full maximum exactly **2** and all the following data at a maximizer.

* The first trace vanishes on the entire primary space. The scalar slice moments through five and the adjusted seventh hold at the chosen point.
* The six mixed tests of [MixedMaximum](../../AxisMoments/MixedMaximum.md) and five additional rows described below hold after summation over each energy eigenspace. All 560 types of transverse triple have strictly positive mass.
* Both [matrix bounds](../../AxisMoments/ChargeTwo.md) hold on the entire span of the spectral projectors including the primary line. The transverse sums of squares vanish separately on all blocks. Norton holds after summing over pairs of basis blocks. The mean of the primary squares has norm below 1.69 for every orthogonal projector of rank at least 268.

**Scope.** These are tests on a small part of the data. In particular the second trace on arbitrary pairs is not imposed. Neither the full trace hypotheses of [SharpSign](../../Notes/SharpSign.md) nor Norton on arbitrary pairs have been proved for this tensor. The construction disproves a deduction from these projected tests plus genuine maximality. It does not answer the full attainment question.

The first inference that fails is extending the nine-level exclusion to all spectra at charge two. Its fifth-difference basis is specific to those equally spaced levels, and its dual matrices and right-hand sides depend on the nine particular dimensions. Neither the positivity polynomial of SharpSign nor the second variation selects that spectrum. The following different grid exhibits the failure even after one retains genuine maximality.

## 1. The rational data

Take a primary unit $u$, $x=\sqrt n\,u$, $a=5/3$, $n=11/12$, $e=x+\omega/12$. Put $x*x=ax$ and let $F_x$ act by $r_i=i/15-1/6$ on orthogonal spaces $D_i$, $1\le i\le14$, of dimensions
$$
(76912,73865,1031,22652,5060,514,564,12048,1902,467,469,466,466,466).
$$
These prescriptions and symmetry fix every entry involving $u$. They give $e^2=2e$, $\|e\|=1$ and transverse energies $i/15$. Only the symmetric transverse tensor remains free. Prescribe the sums $W_{ijk}$ of its squared entries on each ordered triple of blocks. The array is symmetric under block permutations. All equations in this section are exact rational tests.

Write $A=13858/3$, $N=196883$, $\ell=-7/3$, $h=155/3$. Prefix $d_0=1,r_0=a$ for the $u$ line. Set
$$
K_{0i}=K_{i0}=d_i r_i^2/n,\qquad
K_{ij}=\delta_{ij}d_i r_i^2/n+\sum_{k=1}^{14}W_{ijk}\quad(i,j>0).
$$
These are the bilinear entries of the actual operator $K$ on the projectors. For $k=\ell,h$ subtract
$$
k \delta_{ij}d_i+d_i d_j\left((A-k)/N+(899-k)r_i r_j/(nA)\right)
$$
from $K$. The resulting matrices are respectively positive and negative semidefinite, with ranks 11 and 12. This is the full projected test for zero transverse sums of squares.

Here is how to reproduce the choice of $K$. In weights $d_i$ use the mutually orthogonal spaces of the constant, $r$, and the vector
$$
y_i=r_i^2/n-\ell\,1_{i=0}-(A-\ell)/N-(899-\ell)a r_i/(nA).
$$
Assign eigenvalues $A,899,h$ respectively. On vectors supported off 0 and orthogonal to $1,r,r^2,r^3$ assign eigenvalue 1. On the remaining complement assign $\ell$. Use the bilinear entries of this operator as target values. The checker tests the two semidefinite inequalities directly by elimination.

For completeness, given a polynomial $p$ on pairs, abbreviate
$$
T_i(p)=\frac1{d_i}\sum_{j,k>0}p(r_j,r_k)W_{ijk}
+\frac{r_i^2}{n}(p(a,r_i)+p(r_i,a)).
$$
It equals the average of the corresponding pair trace over an orthonormal basis of $D_i$. For $p(z,w)=z^j w^k$ that trace is $\operatorname{tr}(X^j F_v X^k F_v)$ with $X=F_x$. We test the six prescribed rows with $j\ge k$ and $j+k\le3$, and the following five further polynomials, writing $H_m(z,w)=\sum_{b=0}^m z^b w^{m-b}$.
$$
H_5-(a+r_i)H_4,\quad z^4-z^3w,\quad z^4-z^2w^2,\quad
z^5-3z^4w+2z^3w^2,\quad(z-w)^6.
$$
[The exact formulas](control/higher.py) include both primary-line contributions in the subtraction. The last four proposed constraints are tested as given in [the mixed calculation](global/identities.py). Their necessity is not needed to verify feasibility.

### The potentially missing trace in the seventh derivative

For a transverse unit $v$ of eigenvalue $r$, put $Y=F_v$. In [the seventh identity](../Traces/Seventh.md), substitute $x+s v$ and let $c_2$ denote the coefficient of $s^2$ in the five forest terms on the right. Cyclicity gives
$$
\operatorname{tr}\big(H_5-(a+r)H_4\big)[X,Y]
=\tfrac27 c_2+\tfrac12\operatorname{tr}(X^5 F_{v*v}),
$$
where a monomial on the left means the pair trace just defined. Indeed the pure seventh trace gives $7H_5/2$. The second-order term from the mixed trace before multiplying by $-7/4$ gives $2(a+r)H_4+\operatorname{tr}(X^5 F_{v*v})$. For any primary vector $z$,
$$
\operatorname{tr}(X^5 F_z)=(x,z)\operatorname{tr}(X^6)/n
+\sum_{j>0}r_j^5(s_j,z),
$$
where $s_j$ is the transverse sum of primary squares of the block. Our choice makes $s_j=0$ separately, justifying the substitution $r\operatorname{tr}(X^6)/n$. In general the extra term averaged on $D_i$ is $\sum_j r_j^5 G_{ji}/d_i$ for $G_{ji}=(s_j,s_i)$. The known cancellations through degree four alone do not justify discarding it.

### Verification

From the project root run

    python3 -B Classical/Tests/Cubic/control/check.py --global

The checker uses the standard library and the original mixed-trace evaluator. In the lexicographic order of triples with $i\le j\le k$, the 375 numeric entries in [mass.py](control/mass.py) specify $10^{14}W_{ijk}/(d_i d_j d_k)$. The other 185 entries are uniquely obtained by rational elimination using the pair sums and the mixed equations. The checker substitutes every value back and verifies all inequalities. Two optional checks use eigenvalue 15 in place of 1 on the ten-dimensional free subspace. Without options all 154 row tests have a solution with every mass greater than 257. With the option --base all 84 original row tests have one with every mass greater than 545. Only the --global data are used below.

## 2. Realizing the sums with global maximality

Let $y$ be a transverse unit vector with block components $y_i$, $t_i=\|y_i\|^2$. Define
$$
\beta=a/\sqrt n,\qquad \lambda=\sum_i t_i r_i/a,\qquad
\delta(t)=\beta(1+\lambda)\sqrt{1-2\lambda}.
$$
It suffices to make the transverse cubic $Z(y)$ strictly smaller than $\delta(t)$ for all $y$, since the same bound then holds at $-y$. Indeed, evaluate the primary cubic on $b u+\sqrt{1-b^2}y$. After division by $\beta$, the upper bound 1 asks for
$$
Z(y)/\beta\le \frac{1-b^3-3\lambda b(1-b^2)}{(1-b^2)^{3/2}} .
$$
For $-1<b<1$ the right side has derivative with sign $(1-b)((1-\lambda)b-\lambda)$, so its minimum is $\delta(t)/\beta$. The endpoints are immediate. Thus the primary maximum is $\beta$. For the full maximum, a positive maximizing vector gives a critical charge $c'=8/M^2$ and the primary part of its conformal vector has normalized cubic
$$
(2-c'/6)/\sqrt{c'(24-c')/48}.
$$
If $M>2$, then $0<c'<2$ and this value exceeds $\beta$, impossible. Our $e$ realizes 2.

### Exact block masses

Choose an orthonormal basis per block. Make all transverse entries with a repeated **basis index** zero. For a given ordered block triple the remaining count is
$$
m_{ijk}=d_i(d_j-1_{i=j})(d_k-1_{i=k}-1_{j=k}).
$$
For each unordered block triple let $m$ be the number of distinct unordered basis triples, hence $m\ge m_{ijk}/6\ge16\,000\,000$. Each of those basis triples occurs equally often among the $m_{ijk}$ ordered entries. Assign their coefficients jointly by drawing an independent uniform vector on the sphere in $\mathbb R^m$ of radius $\sqrt{m W_{ijk}/m_{ijk}}$. Symmetrize by copying the entries. The sums of squares hold exactly, all $s_i=0$, and the first trace vanishes since it vanishes separately on $x$ and on each transverse basis vector.

### Gaussian comparison

We will show $\mathbb E\sup_y (Z(y)-\delta(t))<0$. Replacing the random sphere vectors by independent centered Gaussian vectors with the same **mean radius** only increases this expression. Indeed, conditional on the directions, the supremum is convex in the radii. For a standard Gaussian $G$ in $\mathbb R^m$, integration by parts in the radial density and Cauchy–Schwarz give
$$
\mathbb E\|G\|=(m-1)\mathbb E(1/\|G\|)\ge\sqrt{m-1}.
$$
Consequently each independent Gaussian coefficient has variance at most
$$
w_{ijk}=1.000001\,W_{ijk}/m_{ijk}\le w_*=0.0000081.
$$
The last inequality is checked rationally.

Define $\sigma_i(t)^2=\sum_{jk} w_{ijk}t_jt_k$. Use independent standard Gaussian vectors $g_i$ in $D_i$ and independent standard Gaussian scalars $\eta_i$, all independent of one another. A comparison process on the sphere is
$$
Y(y)=\sqrt{18}\sum_i\big(\sigma_i(t)(g_i,y_i)+\sqrt{w_*}\,\eta_i\sqrt{t_i}\big).
$$
Its increment variance dominates that of the Gaussian cubic. To see this, write $A_i=\sqrt{t_i}$ for one point and $B_i=\sqrt{t'_i}$ for another, with $p_i$ the cosines of the block angles, arbitrary when either norm is zero. By the six permutations of each distinct basis triple, the cubic increment variance is bounded above by
$$
6\sum_{ijk}w_{ijk}\left[
 (A_i A_j A_k-B_i B_j B_k)^2+
 2 A_i B_i A_j B_j A_k B_k(1-p_i p_j p_k)\right].
$$
Here the upper bound extends the sum of squared coordinate differences to repeated indices. The first sum with its factor 6 is at most $12w_*(1-(A,B)^3)\le18w_*\|A-B\|^2$. For the second use $1-p_i p_j p_k\le(1-p_i)+(1-p_j)+(1-p_k)$. Symmetry and Cauchy–Schwarz bound that contribution by
$$
36\sum_i A_i B_i(1-p_i)\sigma_i(t)\sigma_i(t').
$$
These are bounded by the increment variances of the scalar and vector parts of $Y$, respectively.

The comparison of expected suprema with the same deterministic offset follows directly by Gaussian interpolation. On a finite subset replace the maximum by $\tau^{-1}\log\sum_j\exp(\tau z_j)$ with $z_j$ the interpolated process minus its offset. Interpolate independent centered Gaussian processes as $\sqrt{1-s}\,X+\sqrt{s}\,Y$. Gaussian integration by parts gives the derivative of the expectation as $\tau/4$ times the sum over ordered pairs of their increment variance differences, each weighted by the expected product of the two normalized exponential weights. This is nonnegative. Let $\tau\to\infty$, then take nested finite sets with dense union. The processes are continuous with integrable supremum in these finite dimensions.

### The strict margin

The positive integers $\mu_i$ in [mass.py](control/mass.py) give $b_{jk}=\sum_i d_i w_{ijk}/\mu_i$. For each of the 560 unordered triples the checker confirms
$$
6(\mu_i b_{jk}+\mu_j b_{ik}+\mu_k b_{ij})<
0.89^2\beta^2\left(1-\frac{r_i r_j+r_i r_k+r_j r_k}{a^2}
-\frac{2r_i r_j r_k}{a^3}\right).
$$
Multiplying by $t_i t_j t_k$ and summing over ordered triples, Cauchy–Schwarz gives
$$
18\left(\sum_i\sqrt{d_i t_i}\,\sigma_i(t)\right)^2
\le 18\left(\sum_i\mu_i t_i\right)\sum_{jk} b_{jk}t_jt_k
<0.89^2\delta(t)^2.
$$
Write $u_i=(\|g_i\|-\sqrt{d_i})_+$. We have $\mathbb E u_i^2\le1/2$ by bounding $u_i$ by $|\|g_i\|^2-d_i|/(2\sqrt{d_i})$ and using the variance $2d_i$. Therefore
$$
Y(y)\le 0.89\,\delta(t)+\sqrt{18 w_*}\,\|u+\eta\|,\qquad
\mathbb E\|u+\eta\|\le\sqrt{21}.
$$
Throughout the allowed range of $\lambda$, $\delta(t)>0.7$ by checking the two endpoints, since its only interior stationary point is a maximum. We get
$$
\mathbb E\sup_y (Z(y)-\delta(t))
\le \mathbb E\sup_y (Y(y)-\delta(t))
< -0.11\cdot0.7+0.056<0.
$$
Thus some actual tensor with the required block data has the stated maximum. This is a probabilistic existence argument. The checker verifies the rational inequalities and uses no random sampling.

## 3. Even the mean-square bound for arbitrary projectors holds

Use the very same Gaussian comparison with deterministic offset $0.89\,\delta(t)$. The expectation of the supremum with this offset is less than $0.056$. We may therefore take the tensor above with
$$
 |Z(y)|<0.89\,\delta(t)+0.056<\delta(t)
$$
for every transverse unit vector. For $\gamma=6/25$, $C=41/25$ and $-3/50\le\lambda\le23/50$, the checker uses cubic Bernstein coefficients to verify
$$
 (0.89\,\delta+0.056)^2\le
 \tfrac{26}{25}(0.89\,\delta)^2+26(0.056)^2<C^2(1-\gamma\lambda)^3.
$$
The first inequality is weighted Cauchy–Schwarz. Put $R=F_x/a$ on the transverse space and use the inner product with matrix $I-\gamma R$. The cubic has norm at most $C$ in this metric, hence so does its symmetric trilinear form on triples of unit vectors, by the elementary maximizing-triple argument of [Peak §1](Peak.md). If $Z_2$ denotes the vector-valued transverse product in the original metric, it follows that
$$
 \|Z_2(y,y)\|\le C\sqrt{1+3\gamma/50}\,(\|y\|^2-\gamma(y,Ry)).
$$

For an arbitrary primary orthogonal projector $P$ of rank $d\ge268$, take an orthonormal basis $p_j=b_j u+y_j$ of its range. Put
$$
 \rho=d^{-1}\sum_j b_j^2\le1/d,\qquad z=\sum_j(y_j,Ry_j)\big/\sum_j\|y_j\|^2.
$$
The $u$ component of the mean primary square is $\beta(\rho+(1-\rho)z)$, of absolute value at most $\tfrac74(|z|+1/268)$. In the transverse part the terms $Z_2(y_j,y_j)$ contribute in norm at most $C(126/125)(1-\gamma z)$. The cross terms contribute at most $\beta(23/50)/d$, because $\sum b_j y_j$ is the transverse component of $Pu$ and has length at most $1/2$. The sum of the squared bounds
$$
 \left(\tfrac74(|z|+1/268)\right)^2+
 \left(C\tfrac{126}{125}(1-\gamma z)+\tfrac74\tfrac{23}{50\cdot268}\right)^2
$$
is convex in $z$ and is less than $1.69^2$ at both endpoints $-3/50,23/50$. Thus the bound in [ChargeTwo](../../AxisMoments/ChargeTwo.md) holds here for **every** eligible projector.

There is a further distinction between diagonal and bilinear tests. Inside each block one can choose an orthonormal basis with $\operatorname{tr}(F_v^2)=A$ on every basis vector. The average is $A$ by the first projected row. Choose a unit vector attaining the average and iterate in the orthogonal complement, whose average is unchanged. This leaves all projected tests unchanged. It does not give $\operatorname{tr}(F_v F_w)=A(v,w)$ on arbitrary pairs. In fact, the independent continuous random coefficients almost surely fail this law. Varying a block with three different labels while keeping its total norm changes the norm of the slice at a fixed basis vector in that block. The equality set has measure zero in that sphere, while the strict comparison event has positive probability.
