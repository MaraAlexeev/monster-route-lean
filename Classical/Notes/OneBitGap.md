# A gap above one bit

**Classical argument for expert review · 12 December 2026.** AI-generated. This is a proposed strengthening of [HairSign](HairSign.md) under additional ambient assumptions. It uses the thermal estimate in [HairZhuReview](HairZhuReview.md), adds a way to pass to individual grades and tests failure of the sign by a difference of two products. I have no proof that the numerical threshold is optimal.

## Predictions

Let $V$ be a positive-central-charge unitary strongly rational bosonic VOA of CFT type. Suppose every nonvacuum simple $V$-module has strictly positive lowest weight. This includes the holomorphic case. Let $U$ be a PCT-stable conformal subalgebra with the same stress tensor. No regularity of $U$ is assumed. Put $W=U^\perp$, write $v_n,u_n,w_n$ for the three dimensions, and let

$$
p=\limsup_{n\to\infty}u_n/v_n.
$$

1. Every nonzero $U$-submodule $M\subset W$ satisfies $\dim M_n\ge u_n-o(v_n)$ along the **full sequence** of grades. If $V$ contains $k$ nonzero pairwise orthogonal $U$-submodules, counting $U$ as one of them, then $p\le 1/k$. In particular positive $p$ forces finite length over $U$. Above a third, a proper inclusion has exactly one additional irreducible summand. This part needs no currents.
2. For **every** proper inclusion under these hypotheses, $p>4/9$ forces the exact sign and convergence to half. The last section proves this variant by using nearby modes. The proof through $5/11$ is shorter.
3. If $U_1\ne V_1$, then **either $p\le 3/7$, or $U$ is precisely the fixed algebra of an involution and $u_n/v_n\to1/2$**. Thus there is no asymptotic loss strictly between one bit and $\log_2(7/3)\simeq1.2224$ bits. The same alternatives hold for the limsup of the hot character ratio by positive averaging. The equality branch gives a limit in either normalization. When all currents are missing, any nonabelian current algebra forces the smaller fraction.

The bound $1/k$ is sharp. For example take a finite-index sublattice $L'\subset L$ of index $k$ in a positive definite even lattice. See [Zhu, example 1 after Theorem 5.3.3](https://www.ams.org/journals/jams/1996-9-01/S0894-0347-96-00182-8/S0894-0347-96-00182-8.pdf#page=64) and [Dong and Lin, Theorem 4.12](https://arxiv.org/pdf/1308.2361#page=24). Its $k$ cosets give orthogonal $V_{L'}$-modules. The ratio tends to $1/k$ by the theta series transformation and the same coefficient theorem used below. To see a missing current with retention below a half take $L=\sqrt{2}\mathbb Z$, with $V_L$ of type $A_1$. Take $L'=3L$. The charged root currents disappear and the retained fraction tends to $1/3$. This example leaves open the interval $(1/3,3/7]$.

## Why there is a gap

If the fraction retained is near half, there is room for just one additional irreducible family. This follows by using a raising operator from each family to put almost a whole copy of the retained states into it. If the sign rule then fails, two orders of three operations give a difference with two incompatible dimension estimates. It takes a space of relative dimension at least $3p-1$ almost injectively into one of relative dimension at most $2(1-2p)$. Thus $7p\le3$.

Even when there is no missing current, two nearby modes yield a weaker gap. The longer argument for this appears in the last section.

The new issue here is the absence of a rationality assumption on $U$. With stronger hypotheses on both theories, the [earlier comparison](KeepHalf.md) gives a stronger one-third cutoff. This argument does not prove that $3/7$ can occur.

## Why the ambient estimate works on a short window

Use $q=e^{-2\pi t}$, $t\downarrow0$, and $\langle T\rangle=\operatorname{Tr}_V(q^{L_0}T)/\operatorname{Tr}_V(q^{L_0})$. Write $\|T\|_2^2=\langle T^*T\rangle$. For a fixed ordinary homogeneous field $a$ of weight $h$ we use

$$
\|t^h o(a)-\lambda(a)I\|_2=O(\sqrt t),\qquad \lambda(\mathbf1)=1. \tag{1}
$$

Here and below $o(a)=a_{h-1}$ in VOA indexing. For details see the linked trace calculation. The proof extends to our assumptions as follows. Use [Zhu, Proposition 4.3.5 and Theorem 5.3.2 with the following note](https://www.ams.org/journals/jams/1996-9-01/S0894-0347-96-00182-8/S0894-0347-96-00182-8.pdf) on square-weight components. After inversion the vacuum survives with the same nonzero multiplier $S_{00}$ in the numerator and denominator, by [Dong, Jiao and Xu, Theorem 4.1 and Lemma 4.2](https://arxiv.org/pdf/1201.2738#page=13). Every other contribution is exponentially small up to powers of $t$. In the two-zero-mode recursion only the weight-two Eisenstein series has an additive anomaly, of order $O(t)$ after scaling. The leading term factors because the low-temperature vacuum space is one-dimensional. The square-weight change is triangular. The adjoint formula in [Dong and Lin, Definition 2.2](https://arxiv.org/pdf/1308.2361#page=3) expresses $o(a)^*$ using zero modes of weights at most $h$. Applying the factorization to $o(a)^*o(a)$ gives (1).

Let $A=\pi^2 c/6$. The vacuum modular transform gives $\sum v_n e^{-zn}\sim S_{00}\exp(A/z)$ on every fixed cone $|\operatorname{Im}z|\le D\operatorname{Re}z$ as $z\to0$ within the right half-plane. This implies the cone bound of [Bringmann, Jennings-Shaffer and Mahlburg, Theorem 1.1](https://arxiv.org/pdf/1910.03036#page=2). Translation is injective in positive weight by unitarity, so after removing the constant coefficient that theorem gives

$$
v_n\sim C n^{-3/4} e^{2\sqrt{An}},\qquad C>0. \tag{2}
$$

Take $n\to\infty$ and $t=\sqrt{c/(24n)}$. Write $P(m)=q^m v_m/\sum q^jv_j$. For any fixed $H>0$,

$$
P(m)\asymp_H t^{3/2}\quad (|m-n|\le H/t),\qquad \sup_m P(m)=O(t^{3/2}).
$$

Indeed $2\sqrt{Am}-2\pi tm-A/(2\pi t)=-2\pi t(\sqrt m-\sqrt n)^2$. For $m<n/2$ the exponential beats the prefactor. Consequently every window of length $\eta/t$ at bounded multiples of $1/t$ from $n$ has probability comparable to $\sqrt t$, with fixed $\eta>0$. The mean *squared* error $O(t)$ in (1) tends to zero even after conditioning on this window.

Here is the moving-mode version used below. Fix $\delta>0$, put $N=\lfloor\delta/t\rfloor$, and for fixed nonzero integer $r$ write

$$
C_r(a)=t^{h-1/2}a_{h-1-rN}.
$$

Positive $r$ raises the energy. For each finite list of fields, labels and linear combinations at a common label with coefficients constant up to $O(t)$, the following rules hold on any of the windows just specified.

* Each operator and its adjoint has bounded conditional second moment.
* Commutators at labels not adding to zero tend to zero in conditional second moment. At opposite labels the commutator tends in the same sense to a scalar. In particular for $r>0$, $[C_r(a)^*,C_r(a)]$ tends to $\kappa I$ with $\kappa\ge0$. At a common raising label the scalars form a positive semidefinite Hermitian matrix.
* For a nonzero positive-weight primary $a$, this last $\kappa$ is strictly positive for all sufficiently small fixed $\delta>0$.

Here are checks, including the localization of the first rule. The exact commutator at labels $r,s$ with $r+s\ne0$ is

$$
[C_r(a),C_s(b)]=\sqrt t\sum_{l\ge0}t^l\binom{h-1-rN}{l} C_{r+s}(a_l b). \tag{3}
$$

At $r+s=0$ replace $\sqrt t C_{r+s}$ by the corresponding scaled zero mode $t^{\mathrm{wt}}o$. This yields the scalar

$$
\sum_{l\ge0}(-r\delta)^l\lambda(a_l b)/l!
$$

with global error $O(\sqrt t)$ in the norm of (1). Adjoint terms use the opposite label, with additional powers $t^j$ for the terms containing $L_1^j$. For a raising mode $B$ of shift $d=rN$, the global commutator mean $\langle[B^*,B]\rangle=(1-q^d)\langle B^*B\rangle$ proves positivity, also for combinations. This trace calculation is justified coefficient by coefficient by dividing the convergent commutator series by $1-q^d$ at each frozen shift. For a nonzero positive-weight primary, the highest coefficient of the commutator polynomial comes from the nonzero adjoint vacuum pairing at $l=2h-1$. Hence the polynomial is nonzero and positive for small positive $\delta$.

For the local bound let $s_m=\operatorname{Tr}_{V_m}B^*B$. Then $s_m-s_{m-d}=\operatorname{Tr}_{V_m}[B^*,B]$, with zero understood for negative grades. If $I$ is a window as above, sum the recurrence backwards. In units of the full character the weighted sum of $s_m$ over $I$ is bounded by

$$
\sum_{j\ge0} q^{jd}\left(O(1)P(I-jd)+O(\sqrt t)\sqrt{P(I-jd)}\right)=O(\sqrt t).
$$

This uses (1), Cauchy-Schwarz, the global supremum bound and $q^d\to e^{-2\pi r\delta}<1$. Division by $P(I)$ proves the first rule. A lowering mode follows by taking its adjoint and shifting the window. Now (3) proves the second rule. These estimates hold for each fixed $\eta,\delta$, with no claimed uniformity as either tends to zero.

When dealing with finite products on these windows we use convergence in measure of singular values. Throughout, negligible rank means rank divided by the ambient window dimension tends to zero. We keep this normalization on restricted domains and kernels as well. Equivalently, discard a subspace of relative dimension tending to zero for any fixed positive error tolerance. The window weights per vector are comparable since the window length is $O(1/t)$. Bounded second moments give boundedness in measure by Chebyshev. A vanishing factor times finitely many bounded factors vanishes in measure. Indeed bound each other factor by a fixed cutoff off a small exceptional subspace, pull those conditions back to the source, take the limit for that cutoff, then let the cutoff grow. The intermediate windows have comparable dimensions. In particular if $[B^*,B]\ge c_0 I$ up to an error vanishing in measure for fixed $c_0>0$, the kernel of $B$ has negligible relative dimension in the window by the min-max principle.

## Every additional family costs a copy

Take a nonzero $U$-submodule $M$ in $W$ and a nonzero vector $a$ of lowest weight in $M$. It is primary since $U$ contains the stress tensor. By skew symmetry $C_1(a)U$ lies in $M$. The window rules show that $C_1(a)$ has negligible kernel on the ambient space in $[n-N-\eta/t,n-N]$ for small fixed $\delta>0$. Choose $m$ in this window with kernel dimension $o(v_m)$ by averaging. Translation preserves $M$ and $W$ and is injective in positive grades. Therefore

$$
\dim M_n\ge\dim M_{m+N}\ge u_m-o(v_m)\ge u_n-(v_n-v_m)-o(v_m).
$$

The difference $v_n-v_m$ is at most $O(\eta+\delta)v_n+o(v_n)$ by (2). Take $n\to\infty$ along any sequence, then $\eta,\delta\to0$. This gives the full sequence bound and, by adding orthogonal summands, $kp\le1$.

Any proper $U$-submodule has a graded invariant orthogonal complement by adjunction. Repeated orthogonal splitting must therefore terminate for $p>0$. The vacuum module is simple by the same argument and the cyclic vacuum.

## The difference that detects a broken sign

For the remaining proofs take $n$ along a sequence realizing $p$. For any fixed $D$ and $n\le j\le n+(\eta+D\delta)/t$, (2) and monotonicity give

$$
v_j/v_n=1+O(\eta+D\delta)+o(1),\qquad
u_j/v_n=p+O(\eta+D\delta)+o(1).
$$

The upper estimate on $u_j$ uses the defining limsup, the lower estimate uses translation.

Here assume $U_1\ne V_1$ and $p>3/7$, so $W$ is irreducible over $U$. Choose a unit missing current $x\in W_1$ with PCT conjugate $-x$, so $x_i^*=x_{-i}$ and $[x_i,x_j]=i\delta_{i,-j} I$. All modes of any $W$-state send $U$ into $W$ by adjunction for $U$ and skew symmetry.

If $x_jx\in U$ for all $j$, the entire $W$ squares into $U$. Indeed $W$ is generated over $U$ by $x$. The condition $Y(a,z)b\in U((z))$ propagates to $u_j a$ for $u\in U$ by weak associativity. Project the product of $u$ and $a$ acting on $b$ to $W$ and apply weak associativity to the zero series. The multiplying power of $z_0+z_2$ is cancellable in the iterated Laurent series. Skew symmetry permits propagation in the other input as well. Thus $+1$ on $U$ and $-1$ on $W$ is an exact involution. If $U$ is given as the fixed space of any involution then $W$ is its negative space, since automorphisms preserve the normalized invariant bilinear form and $U$ is PCT stable. Conversely, for such an involution $x_{-1}$ injects each summand into the other one grade higher, giving convergence to half by (2).

If the sign fails there must therefore be a nonzero state

$$
y=P_W(x_{-a}x),\qquad a\ge1,\qquad h=\mathrm{wt}(y)=a+1.
$$

Every $x_l y$ with $l\ge0$ belongs to $W$. Indeed acting on the unprojected pair gives only a single oscillator or its derivative by the current commutator, and acting on the removed $U$ part lands in $W$ too. Crucially

$$
\langle x_a y,x\rangle=\|y\|^2>0. \tag{4}
$$

Take positive integer labels $r,s,b$ with $r,s,r+b,s+b$ pairwise distinct. Write $X=C_r(x)$, $Z=C_s(x)$, $Y=C_b(y)$ and

$$
F_r=[X,Y]/\sqrt t,\qquad F_s=[Z,Y]/\sqrt t,\qquad
D=F_r Z-F_s X=(XYZ-ZYX)/\sqrt t.
$$

Both $F$ operators take $U$ to $W$ exactly by (3). The two expressions for $D$ use $XZ=ZX$. We show the first makes $D$ almost injective, while the second leaves too little space for its image.

**Almost injective.** Choose $r,b$ so the limiting scalar of $[C_{r+b}(x)^*,F_r]$ is nonzero for all sufficiently small fixed $\delta>0$. Indeed by (3) that scalar is

$$
\sum_{l=0}^{a}\frac{(-r\delta)^l}{l!}
\sum_{j\ge0}\frac{((r+b)\delta)^j}{j!}\lambda\big(x_j(x_l y)\big).
$$

In the independent variables $-r\delta,(r+b)\delta$ the coefficient at $l=a,j=1$ is nonzero by (4). A nonzero two-variable polynomial cannot vanish identically along all the indicated rational slopes. Choose $s$ afterwards to avoid the finitely many collisions. Positive semidefiniteness now gives $\kappa_{F_r}>0$.

For $B$ among $F_r,Z,F_s,X$ let $\kappa_B$ denote the scalar limit of $[B^*,B]$. The four raising labels are distinct, so different operators commute with each other and with each other's adjoints up to errors vanishing in measure. Commuting factors in $[D^*,D]$ gives, up to such errors,

$$
\sum_{(B,C)=(F_r,Z),(F_s,X)}
\big(\kappa_B CC^*+\kappa_C BB^*+\kappa_B\kappa_C I\big).
$$

This is bounded below by $\kappa_{F_r}\kappa_Z I>0$. All replacements occur *after* the exact formula (3) has removed the division by $\sqrt t$. Thus $D$ has negligible kernel on the window.

**Too little room.** Choose $m$ there with negligible kernel, as before. Measure dimensions in units of $v_n$, writing $p$ for each shifted $U$ dimension, $w=1-p$ for each shifted $W$ dimension, and $d=w-p$. These abbreviations allow errors $O(\eta+(r+s+b)\delta)+o(1)$. Every map below has the indicated energy shift in units of $N$, and every subspace is taken at the grade dictated by its map.

In $V_m$ impose $Xv\in U$ and $Zv\in U$. Use the window $[n,n+\eta/t]$ here. The first constraint leaves dimension at least $p$ up to the stated errors since $X$ is injective by the positive scalar $[X^*,X]$ and has almost equal source and target dimensions. On this subspace $XZv=ZXv\in W$. Requiring it to lie in $XU$ costs at most $w-p=d$, and is equivalent to $Zv\in U$ by injectivity. The resulting space has dimension at least $p-d$.

On this space the first expression for $D$ gives output in $W$, and the second gives output in $K=XW+ZW$ at grade $m+(r+s+b)N$. The intersection of the two spaces in this sum contains the injective image $XZ U_{m+bN}$. Thus $\dim K\le 2w-p$. The projection of $XW$ onto the output $U$ has rank at least $p$ up to the same errors. Indeed $XU\subset W$, so the projection of $XW$ is the projection of the entire image of $X$, whose codimension is just the difference of the ambient grade dimensions. Therefore

$$
p-d\le\dim(K\cap W)\le2w-2p=2d
$$

in the limit. This forces $p\le3/7$, the promised contradiction.

PCT stability matters. In a lattice theory take the Virasoro vacuum algebra and all momentum sectors of charge greater than two against a fixed root. This subalgebra has a radical, misses currents and keeps half asymptotically, as in [HairHalfAudit §5](HairHalfAudit.md). It cannot be the fixed space of a sign since that would make its restricted invariant form nondegenerate. Finally, finite length of $V$ over $U$ does not by this argument imply rationality or $C_2$-cofiniteness of $U$. No categorical or operator-algebraic index identification has been used.

## The gap when no current is missing

This extension has more analytic steps than the current case. It is a separate proposal for scrutiny. Here a real obstruction is that two creation modes of the same primary need not commute. Take modes **one unit apart**, so that their commutator is small even after division by $\sqrt t$. The key to this choice is that the two modes still give independent limiting oscillators.

Assume $p>1/3$, so $W$ is irreducible. Take a unit primary $x$ of the lowest weight $h$ in $W$ with $\theta x=(-1)^h x$. If the sign fails, some $P_W(x_jx)\ne0$, by the same propagation as before. Choose $y,c\in W$ and $l_0\ge0$ so that $z_l=P_W(x_l y)$ satisfies $\langle z_{l_0},c\rangle\ne0$ and $c$ is quasi-primary.

* If some $j\ge0$ works, take the largest such $j$, $y=x$, $l_0=j$ and $c=z_j$. Then $L_1 c=0$ by the primary commutator and maximality.
* Otherwise choose any negative such $j$. Put $y=P_W(x_j x)$, $c=x$ and $l_0=2h-2-j$. Adjointness gives the desired pairing $\|y\|^2$.

For a shift $d$ abbreviate $A_d(a)=t^{\mathrm{wt}(a)-1/2} a_{\mathrm{wt}(a)-1-d}$. Choose fixed $r,b>0$ as below and put $R=rN$, $B=bN$,

$$
X=A_R(x),\qquad Z=A_{R+1}(x),\qquad Y=A_B(y),\qquad e=\sqrt t.
$$

We write $o_\mu(1)$ for operators vanishing in measure on the windows, and $o_\mu(e)$ if they do so after division by $e$. Formula (3) still holds with these exact shifts. Define

$$
F_X=[X,Y]/e,\qquad F_Z=[Z,Y]/e,\qquad D=F_X Z-F_Z X.
$$

The superscript $W$ on $F$ means replacing every coefficient state $x_l y$ on the right of (3) by $z_l$. Set $D'=F_X^W Z-F_Z^W X$.

### The two near frequencies

All window bounds apply unchanged to shifts that differ from a fixed nonzero multiple of $N$ by a bounded integer. When two opposite labels leave a residual shift of one the commutator is $o_\mu(1)$, as required for the distinct-frequency argument. To see this, the global second moment of any $A_1(a)$ is $O(1)$. Indeed the commutator mean for shift one differs from that for shift zero by $O(t)$, since in the finite opposite-label formula the binomial coefficients change by constants multiplied by $t^l$ with $l\ge1$. At shift zero the commutator trace vanishes exactly in every grade. Divide by $1-q$. The adjoint gives the same bound for shift $-1$. Multiplying by $e$ in (3) makes the global squared norm $O(t)$, still vanishing after conditioning. Meanwhile

$$
[X,Z]=o_\mu(e),
$$

because the expansions of $[X,Z]/e$ and $[Z,X]/e$ use identical shifted operators with coefficients differing by $O(t)$. Their difference is twice the first commutator divided by $e$.

The limiting scalar of $[A_{R+B}(c)^*,F_X^W]$ is a polynomial in $-r\delta,(r+b)\delta$. Its coefficient of bidegree $(l_0,2\mathrm{wt}(c)-1)$ is the nonzero adjoint vacuum pairing of $c,z_{l_0}$ divided by the two factorials, by quasi-primarity. Choose positive integer $r,b$ as in the current case so that the scalar is nonzero for all sufficiently small fixed $\delta$. Thus $\kappa_{F_X^W}>0$. The four distinct shifts $R,R+1,R+B,R+B+1$ now give the same positive lower bound for $[D'^*,D']$ up to $o_\mu(1)$. In particular $D'$ is bounded below by a positive constant on a subspace of negligible codimension. The operators $X,Z$ separately have that property by primarity.

### Counting approximate images

Work on direct sums over entire windows. All shifted windows needed can be taken above $n$ by starting at $n+HN$ with $H$ a sufficiently large fixed integer. Normalize dimensions by the number of grades in one window times $v_n$. All dimension counts below have errors $O_H(\eta+\delta)+o(1)$, enlarging $H$ for the finite list of labels. First take $n\to\infty$ at fixed $\eta,\delta$. Let $U_0$ in any source window be the intersection of $U$ with a good subspace for $X$ where $X$ is bounded below. Thus $XU_0\subset W$ has dimension $p$ to the stated precision, and the inverse on this image is bounded at fixed $\delta$.

Take the space $S$ defined by

$$
Xv\in U,\qquad ZXv\in XU_0 .
$$

As before it has dimension at least $p-d$ with $d=w-p$ and $w=1-p$. On $S$ we have $Zv=u+o_\mu(e)$ as a map, where $u=(X|_{U_0})^{-1}ZXv$ is bounded in measure. Indeed $X(Zv-u)=o_\mu(e)$, and $X$ has a bounded left inverse up to a negligible-rank error. Such a rank error still has negligible rank after division by $e$.

In the output window put

$$
K_0=XW+Z(W\ominus XU_0),\qquad \dim K_0\le 2w-p.
$$

The inputs to the two summands have their respective shifts subtracted. On $S$ we have

$$
D'=P_W D+o_\mu(1),\qquad D=P_{K_0}D+o_\mu(1). \tag{5}
$$

The first follows from $Xv\in U$, $Zv=u+o_\mu(e)$ and the exact action of $U$ and $W$ fields on $U$. For the second use

$$
D=(XYZ-ZYX-Y[X,Z])/e.
$$

The last term is negligible. Replace $Zv$ by $u$ in the first term. In the second, decompose $YXv\in W$ into $Xu'$ with $u'\in U_0$ and a vector perpendicular to $XU_0$. The map $u'$ is bounded in measure by the restricted inverse. Replace $ZXu'$ by $XZu'$ with error $o_\mu(e)$ before the division. This proves (5).

Let $L$ be a subspace of the output $U$ with $(1-P_{K_0})|_L=o_\mu(1)$. Then

$$
\dim S+\dim L\le\dim K_0+o(1). \tag{6}
$$

Indeed map $(v,l)$ into $K_0$ by $P_{K_0}(Dv+l)$. On the kernel, projection to $W$ gives $D'v=o_\mu(1)$ by (5), hence $v=o_\mu(1)$ by its lower bound modulo negligible rank. Since $D$ is bounded in measure, $l=o_\mu(1)$ as well. The identity inclusion of the kernel has singular values one, forcing its dimension negligible.

For a first bound choose a further label $j>0$, $j\ne r$, and $T=A_{jN}(x)$. In the output $U$ impose $Tu,T^*u\in XU_0$ in their respective windows. This leaves an $L$ of dimension at least $p-2d$. The commutator $[T^*,T]u$ is both $\kappa_T u+o_\mu(1)$ and within $o_\mu(1)$ of $XW$. For the latter assertion lift $Tu,T^*u$ by the bounded inverse and commute $X$ through the remaining mode. Thus (6) gives $p-d+p-2d\le 2w-p$, or $p\le5/11$.

### Reusing the constraints

A short exterior-algebra argument improves $5/11$ to $4/9$. Choose $m$ auxiliary positive labels distinct from each other and from $r$, and take their raising modes and adjoints $T_1,\ldots,T_{2m}$. Their commutator matrix tends in measure to a nonsingular skew form $\Omega$ by the window rules. On a direct sum with one copy per $k$-subset $I$ of the labels use the window translated by the sum of their signed shifts. Exterior multiplication with operator coefficients

$$
\partial=\sum_i e_i\wedge T_i
$$

takes these copies to those at $k+1$. Its square tends in measure to $\Omega\wedge$, since every surviving scalar pair has net shift zero. This last map is invertible from exterior degree $m-1$ to $m+1$. For instance in a symplectic basis the adjoint contraction $\Lambda$ for the basis inner product satisfies $[\Lambda,\Omega\wedge]=(m-k)I$ on $k$-forms, by counting empty and full pairs. The resulting norm inequality gives injectivity and the dimensions agree. The change to a symplectic basis here only rescales and orders the paired labels. The wedge map preserves the shift decomposition, so its inverse does too, and is bounded for fixed $m,\delta$.

Start with output $U$ copies in degree $m-1$ and impose $\partial u\in XU_0$ componentwise in degree $m$. This costs at most $\binom{2m}{m}d$ in dimension. For such $u$ the vector $\partial^2 u$ lies within $o_\mu(1)$ of $XW$ in each target copy by lifting and commuting $X$ as before. Thus the image $L$ under $\Omega\wedge$ has the property in (6) for the direct sum of degree $m+1$ targets. Its dimension per target is at least

$$
p-\frac{\binom{2m}{m}}{\binom{2m}{m+1}}d=p-(1+1/m)d.
$$

Use (6) on the direct sum, with an $S$ at the appropriate source window for each target. Divide by the number of targets, take $n\to\infty$, then $\eta,\delta\to0$ for fixed $m$, then $m\to\infty$. This gives $p-d+p-d\le2w-p$, hence $p\le4d$ or $p\le4/9$.

Consequently above $4/9$ the sign must hold. For an actual sign the moving primary maps both ways with negligible kernel. The single-family window argument in both directions yields $|u_n-w_n|=o(v_n)$, proving convergence. These results give no numerical onset grade and do not assert a sharp largest fraction below half.

[Overview](../WhatCommutingReveals.md) · [Licenses and reuse](../../LICENSING.md)
