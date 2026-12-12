# A single critical point suffices at either of two charges

[Overview](README.md) · [From one maximum to three rotations](PottsRotations.md) · [Exact arithmetic](two_charges.py)

**Classical research proposal for human review · 12 December 2026.** Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type at central charge 24, with $V_1=0$ and a compact real form with positive invariant inner product. Give the vacuum norm one. In the real weight-two space $B$ write $xy=x_{(1)}y$ and $Q(x)=(x^2,x)$.

**Proposed criterion.** It suffices to find a real vector $p$ satisfying

$$
 p^2=2p,\qquad 2(p,p)\in\left\{\frac45,\frac67\right\}.
$$

Then $V$ is Moonshine and has three independent commuting symmetries of order three. The argument uses the [proposed reconstruction from a Potts maximum](PottsRotations.md). Both arguments await human review.

Equivalently, look for any critical point of $Q$ on the unit sphere with value in the open interval

$$
 \boxed{\qquad \sqrt{224/25}<Q(x)<\sqrt{80/7}.\qquad}
$$

Indeed $p=2x/Q(x)$ has central charge $8/Q(x)^2$. The [unitary list](TriangleAlgebra.md#1-from-critical-values-to-small-central-charges) has just two charges strictly between $7/10$ and $25/28$. The critical point can be a saddle. A vector with a value in this range and nonzero tangential derivative does not suffice.

**What is open.** We have no proof that the ambient hypotheses guarantee a critical point in this interval. In particular, even knowing that the global maximum is 4 would still leave this question.

## Why these two charges?

The earlier argument starts from a local maximum at charge $4/5$. There are two obstacles to using it here.

* At charge $4/5$ the list of allowed energies includes values above one that would prevent a local maximum. The parity of the small Virasoro model gives an involution. One case identifies Moonshine immediately. In the other case a sign change on the fixed algebra replaces the original direction by one with a different spectrum in the **same real space**.
* At charge $6/7$ even the desired spectrum has two directions of energy $4/3$, too high for a maximum. On that plane the cubic is proportional to $\cos(3\theta)$. Its three peaks produce three Ising vectors. The common projection of the squares of the three peak directions supplies a commuting stress of charge $4/5$.

The link is the division of weight two into $4/3+2/3$. We derive the second stress directly from multiplication. We assume neither the existence of a group nor a choice of an extended minimal model.

## Removing odd labels

Write $m=5,6$ respectively, so the central charge is $1-6/(m(m+1))$. The vector $p$ is a Virasoro vector by skew symmetry and $V_1=0$, with complementary stress $f=\omega-p$. Their actions commute and both energies are nonnegative by [unitarity](MixedMaximum.md#a-degree-seven-test). The minimal model labels are

$$
 i=(r,s)\sim(m-r,m+1-s),\quad
 1\le r<m,\quad 1\le s\le m,\quad
 k=(m+1)r-ms,\quad h_i=\frac{k^2-1}{4m(m+1)} .
$$

The parity $\epsilon_i=(-1)^{k-1}$ is multiplicative in [Virasoro fusion, Lam–Yamauchi (2.2)](https://arxiv.org/pdf/1311.2829#page=4), using their index $m-2$. Call the labels with sign $+1$ even. The sign on the full isotypic spaces defines a real automorphism $t$ of $V$ by the [restriction argument](TriangleSpectra.md#virasoro-fusion-on-the-transverse-space). If all labels are even we can proceed directly to the [spectra](#the-two-even-spectra).

Otherwise apply the [involution calculation](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state). At trace 276 on $B$ the orbifold is Leech, and reversal gives Moonshine. The [lattice construction](TriangleToMoonshine.md#where-three-independent-symmetries-come-from) gives the rotations. At trace 4,372 the twisted space starts with a single vector of weight $1/2$.

We show that in this second case $V$ contains a real stress of the same charge with only even labels.

### Which labels can occur in the twist?

Let $U=V^t$, $X=V^-$, and write $Y,F$ for the integral and half-integral parts of the twisted module. By the bottom weight the involution has type zero. The four simples of $U$ are $U,X,Y,F$ in the split binary square. See [Carnahan–Miyamoto, Corollary 5.25](https://arxiv.org/pdf/1603.05645#page=34) and [van Ekeren–Möller–Scheithauer (EMS), Theorems 5.2 and 5.13](https://arxiv.org/pdf/1507.08142#page=18). All nonvacuum simples have positive lowest weight.

Let $b$ and $d$ be the columns of branching functions for $V$ and $Y\oplus F$ over the minimal model of $p$. They are traces on the multiplicity spaces graded by the complementary energy, with the complementary central charge shift. Let $A(u,\tau)$ be the row of minimal-model one-point functions of an insertion $u$ from that model. Write $D=\operatorname{diag}(\epsilon_i)$ and let $S$ be its minimal-model inversion matrix. By the [sine formula (5)](https://arxiv.org/pdf/hep-th/0003110#page=4),

$$
 S^2=I,\qquad SDS=J,\qquad J(r,s)=(m-r,s).
$$

Here $J$ also denotes the permutation matrix. Under inversion the inserted trace of $V$ is unchanged apart from the weight factor. By [EMS, Theorem 5.13(iv)](https://arxiv.org/pdf/1507.08142#page=18) the difference of the traces of $U,X$ goes to the sum for $Y,F$. Cancel the same weight factor on the two sides, first for square-bracket homogeneous $u$, then extend linearly. With $A=A(u,\tau)$ we obtain

$$
 A S b(-1/\tau)=A b(\tau),\qquad
 A S D b(-1/\tau)=A d(\tau).
$$

The insertions matter. The rational minimal model acts on the restrictions graded by ambient degree, separately within each fractional class. The multiplicity series converge by comparison with the ambient characters since the finitely many top weights are fixed. The complementary stress commutes with the small model, so insertions from the small model have the same ordinary and square-bracket gradings in both computations. The rows $A$ have full rank for generic $\tau$. Indeed interpolate the distinct weights $h_i$ by polynomials in the Zhu class of $p$ and choose representatives. After removing the leading powers of $q$ in each column the resulting matrix tends to the identity. This is the [inserted trace argument](../Notes/Two-Ising-vectors.md#proof-of-the-modular-identity) for one factor.

Thus $b(-1/\tau)=S b(\tau)$ and $d=Jb$. A top at total grade $n$ with label $i$ in $V$ contributes at label $Ji$ and grade

$$
 n+h_{Ji}-h_i=n+\frac{(m-2r)(m+1-2s)}4
$$

in the twisted space. For $m=5$ the shift is integral exactly for odd $s$, and for $m=6$ exactly for odd $r$. In each case this means $\epsilon_i=+1$, and $J$ preserves parity. Descendants add integers. Hence **all labels of $Y$ are even**, while those of $X$ are odd.

### How the half-weight line exchanges the two modules

Use the self-dual super extension $U\oplus F$ and [Höhn–Möller, Propositions 3.5–3.6 and the proof on pages 19–20](https://arxiv.org/pdf/2303.17190#page=19). The unique half-weight line generates a free fermion $I$ with Ising stress $e$. Write the extension as $K\otimes I$. Then

$$
 U=T\oplus D',\qquad
 T=K^{\bar0}\otimes I^{\bar0},\qquad
 D'=K^{\bar1}\otimes I^{\bar1}.
$$

The important point in that proof is that $X,Y$ restrict to the **same irreducible** $T$-module, denoted $M(15/16)\otimes L(1/2,1/16)$. Here $15/16$ specifies the weight modulo one. The fermion sign $\sigma$ on $U$ fixes $T$ and negates $D'$. It interchanges $X$ and $Y$. Indeed an isomorphism $X^\sigma\simeq X$ would be scalar by Schur's lemma over $T$, forcing every field from $D'$ to vanish on $X$. This contradicts simplicity of $U$ and $D'\ne0$. The latter follows also because $K$ of charge $47/2$ cannot be an ordinary holomorphic VOA. The vacuum is fixed and $F$ is the unique fractional simple.

We need this exchange over the given real form. Conjugation on $U$ preserves the isomorphism class of $F$ by uniqueness, so it extends to a conjugate-linear bijection on $F$ intertwining the $U$ action. Transporting the product $F\times F\to U$ by these maps changes it by a nonzero scalar, since the fusion space is one-dimensional. Rescale the bijection by a complex square root to preserve the product. This gives an antilinear automorphism of the super extension. We need no condition on its square on $F$. It preserves the unique half-weight line and its generated fermion, hence fixes $e$, the unique nonzero solution of $e^2=2e$ on the fermion's weight-two line. The sign $\sigma$ on $U$ is the sign on the two Ising labels $0,1/2$ for $e$, so it commutes with conjugation there.

Now $\sigma p\in U\subset V$ is real. Its labels on $U$ are unchanged as a multiset. On $X$ they are those of $p$ on $X^\sigma\simeq Y$. All are even. This proves the reduction without requiring a positive form on the orbifold.

## The two even spectra

From now on take the even stress as $p$. Put $H=p_{(1)}$ on $B$. Off $p,f$ the grade-two states are $p$-highest by $V_1=0$ and orthogonality to $p$. Their possible energies $h_i\le2$ are the even Kac weights in the tables. Apply [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) to $H$ through power five, including the dimension. The latter is 196,884 by the holomorphic character $j-744$. The [exact script](two_charges.py) checks both tables.

| Charge $4/5$ | $0$ | $1/15$ | $2/5$ | $2/3$ | $7/5$ |
|---|---:|---:|---:|---:|---:|
| Multiplicity | 57,477 | 129,168 | 8,671 | 1,566 | 0 |

The five columns are independent by Vandermonde. Every energy off $p$ is strictly below one, including the omitted $f$ at zero. Thus $p/\|p\|$ is a strict local maximum of value $\sqrt{10}$ by the [second variation](MixedMaximum.md#a-degree-seven-test). The [Potts reconstruction](PottsRotations.md) now applies. This finishes the charge-$4/5$ case, including the possibility of an initial saddle.

| Charge $6/7$ | $0$ | $4/3$ | $10/21$ | $1/21$ | $12/7$ | $5/7$ | $1/7$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Multiplicity | 35,972 | **2** | 7,176 | 123,556 | 0 | 782 | 29,394 |

Here the six equations have one free parameter. The primitive integer null vector in the displayed order is

$$
 (6006,-77,-1848,-11440,15,792,6552).
$$

Any other integral solution adds an integer multiple $k$ of this vector. The inequalities $15k\ge0$ and $2-77k\ge0$ force $k=0$.

## A two-dimensional calculation at charge $6/7$

Let $E$ be the real two-dimensional space of energy $4/3$ and $C=\ker H$ in $B$, including $f$. The complementary energy on $E$ is $2/3$. We first show that **every element of $C$ acts on $E$ by a scalar**.

For the even stress $Db=b$, and $b(-1/\tau)=Sb(\tau)$ holds from the untwined insertion calculation alone. Therefore $Jb=b$. At $m=6$ this pairs the vacuum with the primary label of weight five. The resulting line of weight-five primaries with complementary energy zero is stable under conjugation. Choose a nonzero real vector $w$ on it. Positive complementary modes kill $w$ by nonnegative energy, so it is ambient primary. Its complementary translation vanishes by positivity.

Write modes with subscripts. The operator $W=w_4$ on $E$ is real and skew by adjunction in odd weight. It is nonzero. For $0\ne x\in E$, the field $Y(w,z)x$ cannot vanish, by weak associativity with another $w$ and the nonzero vacuum product $w_9 w$. Take the largest $n$ with $w_nx\ne0$. Since the $p$-translation of $w$ agrees with its full translation,

$$
 [L^p_j,w_n]=(4(j+1)-n)w_{n+j}.
$$

Thus $w_nx$ is $p$-highest of weight $4/3+4-n$. Fusion by the simple current $(5,1)$ fixes $(3,1)$, the label of $E$, so $n=4$.

For $a\in C$ its $p$-translation vanishes. Hence $a_n$ commutes with the $p$-action and $a_1$ preserves $E$. It also preserves $C$, so $C$ is closed under multiplication. With $T_f=f_0$ we have

$$
 0=a_n T_f w=T_f a_n w+n a_{n-1}w .
$$

Descending from truncation gives $a_nw=0$ for every $n\ge0$. Thus $a_1$ commutes with $W$. A real symmetric matrix commuting with a nonzero skew matrix on a plane is scalar, as claimed. In particular the component of $xy$ in $C$ for $x,y\in E$ is $(x,y)c$ for a single $c\in C$.

### The two numbers needed from the traces

Take a unit $x\in E$ and put $M=x_1$ on $B$. For energies $u,v$ put $m_{uv}=\|P_u M P_v\|_{\rm HS}^2$, using orthogonal spectral projections. The block between $p$ and $E$ has squared norm $(4/3)^2/(3/7)=112/27$ in each direction. All remaining possibilities follow by fusing $(3,1)$ with the occupied labels. The following values are per direction.

| $u$ | $v$ | $m_{uv}$ |
|---:|---:|---:|
| $0$ | $4/3$ | $10/9$ |
| $4/3$ | $4/3$ | $400/81$ |
| $1/7$ | $10/21$ | $9568/9$ |
| $10/21$ | $10/21$ | $29900/27$ |
| $5/7$ | $1/21$ | $7820/27$ |
| $1/21$ | $1/21$ | $64124/81$ |

To reproduce the calculation use $\operatorname{tr}(H^i M H^j M)=\sum_{u,v}u^i v^j m_{uv}$ with $0^0=1$. Include both orders of unequal energies. For $(i,j)=(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)$ the ordered Matsuo traces are

$$
 4620,\quad \frac{10260}7,\quad \frac{308180}{441},\quad
 \frac{197636}{441},\quad \frac{3708988}{9261},\quad \frac{2042204}{9261}.
$$

Repeated arguments kill the alternating term. The six equations have rank six. The [script](two_charges.py) also checks the table using the [projected traces](MixedMaximum.md#two-tests-on-products-of-different-vectors) on $\omega^\perp$ with $p-\omega/28$ of squared norm $81/196$, multiplication eigenvalue $13/7$ on itself and energy shift $1/14$.

The first row gives $\lambda=\|c\|^2=10/9$ by the scalar action above. Thus $cx=\lambda x$. The second row determines the cubic on $E$. In fact $\operatorname{tr}(H^j M)=0$ for $j=0,1,2$ by Matsuo's formulas of lengths one to three with exactly one $M$ and $x\perp p,\omega$. Only three different diagonal blocks are possible. Their traces therefore vanish individually. In particular the cubic restricted to $E$ is harmonic, since its Laplacian at $x$ equals $6\operatorname{tr}_E(P_E M|_E)$.

In orthonormal coordinates a harmonic binary cubic on the unit circle has the form $A\cos(3\theta)$ after rotating the basis. At a peak $x$, the compression of $M$ to $E$ has diagonal entries $A,-A$ and zero off-diagonal. Hence $2A^2=400/81$. At each of the three peaks,

$$
 x^2=\frac{28}{9}p+c+\frac{10\sqrt2}{9}x .
$$

### Equality supplies the missing stress

Apply [Norton's inequality](PottsSquare.md#what-the-remainder-measures) to $x$ and $c+sp$. Since $pc=0$ this gives

$$
 Q(c)+\tfrac83s^2\ \ge\ (\lambda+\tfrac43s)^2.
$$

Taking $s=3\lambda/2$ yields $Q(c)\ge3\lambda^2$. Now set

$$
 e=\frac7{16}p+\frac3{32}c+\frac{9\sqrt2}{32}x .
$$

The squared norm is $1/4$. To see the force of the coefficients, write $e=ap+bc+\sqrt2\,t x$. The three summands are orthogonal and the preceding products give

$$
 Q(e)\ \ge\ \frac67a^3+3\lambda^2 b^3+
 6t^2\left(\frac43a+\lambda b\right)+\frac{40}9t^3
 =\frac12 .
$$

The [unitary bound](Slope.md#the-sharp-bound) gives $Q(2e)\le4$. Equality makes $2e$ a global maximum, so $e^2=2e$. Its component in $C$ gives

$$
 b^2 c^2+2t^2c=2bc,\qquad c^2=\tfrac{10}3 c.
$$

Consequently $q=3c/5$ satisfies $q^2=2q$, $2(q,q)=4/5$ and $pq=0$. This is the desired real stress. Apply the charge-$4/5$ argument to $q$.

The same calculation at all three peaks gives three Ising vectors with mutual inner product $13/1024$, since the unit directions on the plane have mutual inner product $-1/2$. This explains the small configuration directly from multiplication. The step still missing is to find the original critical direction.

[Licenses and reuse](../../LICENSING.md)
