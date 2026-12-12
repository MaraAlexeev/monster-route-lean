# An isolated charge-one stress in Moonshine

**AI-generated classical argument for expert review · 12 December 2026.** The construction uses the classical FLM triality, then takes its cyclic orbifold. The two copies of Moonshine share a stress. In the first copy it lies in a moving family. In the second it is isolated, even over the complex numbers.

Use ordinary modes, $uv=u_{(1)}v$ at weight two, and the invariant form with vacuum norm one. Write $H_i=(e_i)_{(1)}$ for a coordinate energy.

**Claim.** In the compact real Moonshine VOA there is a decomposition $\omega=\sum_{i=1}^{24}e_i$ into mutually commuting charge-one stresses with the following properties at each $e=e_i$.

* The entire space of complementary energy zero is the tetrahedral fixed algebra $V_{A_1}^{A_4}$. Its weight-four primary space $P$ is zero.
* The infinitesimal space $E=\ker(H_i-I)$ in weight two has dimension 23. In an orthonormal real basis the projection of $x^2$ to $E$ is $4/\sqrt3$ times coordinatewise squaring.
* The equation $v^2=2v$ has $e$ as an isolated complex solution. The [coordinate quartic](CoordinateQuartic.md) is identically zero on the unit sphere of $E$.

These are saddles. The construction leaves open the case of a [local cubic maximum](FlatDirections.md) and the existence of any charge-one stress in an unknown theory.

## 1. A common algebra and its order-three rotation

Let $\alpha_i$ be 24 perpendicular roots of squared length two. Write $G$ for the extended binary Golay code, $\alpha_c=\sum_{i\in c}\alpha_i$, and

$$
N=\bigcup_{c\in G}\left(\tfrac12\alpha_c+\bigoplus_i\mathbb Z\alpha_i\right),
\qquad \eta=\tfrac14\sum_i\alpha_i,\qquad
L=\{\lambda\in N:(\eta,\lambda)\in\mathbb Z\}.
$$

The code is doubly even, self-dual and has minimum eight. Thus $N$ is the even unimodular lattice of root type $A_1^{24}$, $2\eta\in N$ and $[N:L]=2$. The lattice $\Lambda=L\cup(\eta-\alpha_1+L)$ is Leech. Indeed $L$ omits every root and the new coset has all 24 coefficients in $\tfrac14+\tfrac12\mathbb Z$, hence squared length at least three. The new coset is even since $(\eta-\alpha_1)^2=4$. These are exactly [Shimakura's $\Lambda(2)$ and $\Lambda$, §1.4](https://arxiv.org/pdf/math/0610671#page=8).

Set $W=V_N$, $M=V^\natural$. Use the diagonal compact rotations of the 24 level-one current triples in $W$. The zero modes exponentiate grade by grade. The diagonal $SU(2)$ center acts trivially since its Cartan representative is $\exp(2\pi i(2\eta)_{(0)})$. Thus we have $SO(3)$. Its three coordinate half-turns and the identity form $K\cong C_2^2$. The Cartan half-turn $\exp(2\pi i\eta_{(0)})$ fixes $V_L$ pointwise and negates the other lattice coset. A perpendicular half-turn negates every Cartan current and so acts by a lift of inversion. On $V_L$ it can be identified with Leech inversion by a unitary lattice character, since two such lifts differ by a character and one may conjugate by its square root. This identification preserves all the coordinate stresses $e_i=\alpha_i(-1)^2\mathbf1/4$. We obtain

$$
U=W^K=V_L^+\ \subset V_\Lambda^+\subset M.
$$

In this copy of $M$, replacing $\alpha_i$ in $e_i$ by $\cos(s)\alpha_i+\sin(s)\alpha_j$ gives a genuine arc of stresses in $V_\Lambda^+$ for $j\ne i$.

Let $r$ cyclically permute the three current axes, so $\langle K,r\rangle=A_4$. Put $C=W^{A_4}=U^r$.

Here is the triality input with its module check. The rotation $r|_U$ extends to $t\in\operatorname{Aut}(M)$ of order three which cycles the three nonvacuum $U$-summands of $M$. See [Dolan, Goddard and Montague, §§7–8](https://arxiv.org/pdf/hep-th/9410029#page=58) for the classical construction. To verify the particular rotation used here, [Shimakura, Lemma 1.6, Proposition 1.14 and Corollary 4.3](https://arxiv.org/pdf/math/0610671#page=13) give the simple-current label group $R\cong\mathbb F_2^4$ of $U$ and the plane of four labels of $M$. For the count, $L^*/L$ has representatives $0,\alpha_1,\eta-\alpha_1,\eta$. There are eight untwisted labels (two signs over each coset) and eight twisted labels (four central characters, each with two signs). The four untwisted labels of $W$ form another plane $D$. Its three nonzero labels $d_0,d_1,d_2$ are cycled by $r$ as seen on the current triples, with $d_0=[V_L^-]$. Each has weight-one states, so the planes meet only in zero.

Take $a$ to be the other label in $V_\Lambda^+$ besides $U$. In $a+D$ precisely $a,a+d_0$ have integral grading. Indeed these are the two inversion halves on $\eta-\alpha_1+L$, while the other two lie over $\eta+L$, of odd norm, by [Abe, Dong and Li, equations (5.30)–(5.33)](https://arxiv.org/pdf/math/0310425#page=48). Thus the three cosets $r^i a+D$ are distinct, since their pairs of integral labels have distinct differences $d_i$. The sum of the $r^i a$ belongs to $D$ and is fixed by $r$, hence is zero. The plane of $M$ contains $a$ and selects one integral label from each of the other two cosets. Changing either or both of $ra,r^2a$ would add a nonzero sum of $d_1,d_2$. Thus $r$ cycles precisely the required labels. [Shimakura, Corollary 2.2](https://arxiv.org/pdf/math/0610671#page=11) lifts it. The cube of a lift acts by a character of this plane fixed by the cycle, hence trivially.

## 2. Determining the two twisted sectors

For $a=\pm1$ and **every** $u\in C$, take ordinary zero modes, extended linearly, and write $Q=q^{L_0-1}$. Then

$$
\operatorname{Tr}_M o(u)t^aQ
=\operatorname{Tr}_U o(u)r^aQ
=\tfrac14\sum_{k\in K}\operatorname{Tr}_W o(u)r^akQ
=\operatorname{Tr}_W o(u)r^aQ .
$$

The three cycled summands contribute zero trace since $o(u)$ preserves each. The average is the projector to $U$. Conjugation by $K$ is transitive on $r^aK$ because $r^a$ fixes no nonidentity element of $K$. All conjugators fix $u$.

Write $M(t^a),W(r^a)$ for the unique twists. They are isomorphic **as $C$-modules**. The justification matters since an ordinary scalar character would not determine any $H_i$.

1. The inclusions of $C$ have the full conformal vector, so bracket weights agree. Apply twisted modular inversion to the displayed equality for bracket-homogeneous $u$. [Van Ekeren, Möller and Scheithauer (EMS), Theorem 2.3](https://arxiv.org/pdf/1507.08142#page=5) gives proportional twisted one-point functions with one nonzero scalar independent of $u$. The vacuum insertion thus suffices to transfer the lowest weight.
2. After a simultaneous rotation preserving the $e_i$, the two twists of $W$ are the Cartan shifts by $\pm\sum_i\alpha_i/6$. By [Li, Proposition 4.1](https://arxiv.org/pdf/q-alg/9504026#page=33), twisting adds $h_{i}(0)+(h_i,h_i)/2$ to each $H_i$ for shift $h_i=\pm\alpha_i/6$ in that position. This follows by applying $\Delta$ to the quadratic stress, and the inverse shift preserves irreducibility. Indeed $\Delta(-h,x)\Delta(h,x)=1$ on states, and applying either shift to a state gives a finite sum of powers. A subspace stable under all the shifted modes is therefore stable under the original ones. The simultaneous rotation may move $C$, but fixes all the $e_i$, which are the only operators needed for this energy computation. Thus on momentum $\sum_i m_i\alpha_i/2\in N$ with oscillator grades $n_i$ we have

$$
H_i=(m_i/2\pm1/6)^2+n_i,\qquad n_i\in\mathbb Z_{\ge0}.
$$

Every $H_i$ is positive and nonintegral. The bottom is $24/36=2/3$ with multiplicity one. Relative to the minimum $1/36$, an odd $m_i$ costs at least $1/12$ and a nonzero even $m_i$ costs at least $2/3$. Any odd positions form a nonzero Golay word of weight at least eight. Thus the first positive increment is at least $2/3$, and weight one is absent.
3. Both twists on either side now have positive bottom. The cyclic fixed algebras and $C$ are regular by [Carnahan and Miyamoto, Corollary 5.25](https://arxiv.org/pdf/1603.05645#page=34), since $A_4$ is solvable. [EMS, Proposition 5.5](https://arxiv.org/pdf/1507.08142#page=13) gives the unit scalar for each inversion from twining to twist. Consequently the twisted one-point traces agree for every $u\in C$. The restrictions are ordinary semisimple $C$-modules of finite multiplicities since the grading is shared and the homogeneous spaces are finite. Their decompositions coincide by [Dong, Li and Mason, Theorem 8.7](https://arxiv.org/pdf/q-alg/9703016#page=40) applied to $C$ with trivial twisting and insertion automorphisms. Equivalently, at the smallest discrepant top weight, lifts of central idempotents in Zhu's algebra separate the simple top traces.

In particular the full list of **joint** coordinate energies in each twist is the shifted list above. The two sign conventions give the same energy data by momentum negation.

## 3. Returning to Moonshine and preserving reality

Since $9(2/3)\equiv0\bmod 3$, the automorphism $t$ has type zero. Put $B=M^t$. By [EMS, Theorems 5.13 and 5.16](https://arxiv.org/pdf/1507.08142#page=20) its cyclic orbifold is

$$
X=B\oplus M(t)_{\mathrm{int}}\oplus M(t^{-1})_{\mathrm{int}}.
$$

For order three the integral part in each nonzero row is exactly the label of second coordinate zero. The remaining nonvacuum labels have positive weights by §2 and $M_0=\mathbb C\mathbf1$. Hence $X$ is strongly rational, holomorphic and of charge 24. It has $X_1=0$ by §2.

The obstruction to moving a coordinate also supplies an Ising vector. In the notation of the current calculation in §5, take

$$
p_{ij}=(e_i+e_j+\sqrt3\,x_{ij})/4.
$$

In $W$, this vector belongs to $C$ by rotation invariance. The products calculated there give $p_{ij}^2=2p_{ij}$ and $\|p_{ij}\|^2=1/4$. It is real in the unitary lattice model. The higher singular coefficients are the Virasoro ones by $C_1=0$ and skew symmetry, giving charge $1/2$. Here $C_1=0$ since the three-dimensional rotation representation has no tetrahedral invariants. It generates the simple Ising VOA since in the unitary lattice model its cyclic Virasoro vacuum space has positive form, so the vacuum Verma radical vanishes in the image. Taking the disjoint pairs $12$ and $34$ gives two commuting orthogonal Ising vectors. Both persist in $X$, so [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10) gives $X\cong M$.

We check that each $e_i$ is real for the transported compact form. The standard compact conjugation of $M$ fixes the $e_i$ in the Leech presentation by [Dong and Lin, Theorem 4.15 and its proof](https://arxiv.org/pdf/1308.2361#page=27). The group $\operatorname{Aut}(M)$ is finite by [Höhn and Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25). Also $\operatorname{Aut}(B)$ is finite. It permutes the nine simple labels from EMS, and the kernel lifts to $\operatorname{Aut}(M)$ by Shimakura's Corollary 2.2 applied to the original cyclic extension.

On a simple VOA here with finite automorphism group, two compact conjugations agree. Their product is a linear automorphism, positive on each grade with respect to one compact metric since both metrics come from the same normalized invariant bilinear form. Explicitly with the metric conjugate linear in its first argument, $\langle\sigma\tau v,v\rangle_\sigma=\langle v,v\rangle_\tau$ for compact conjugations $\sigma,\tau$. Finite order forces this product to be the identity. In particular all automorphisms commute with the compact conjugation by transport. Thus $B$ is preserved by conjugation both as the $t$-fixed algebra of $M$ and as the dual fixed algebra of $X$. Its two induced conjugations agree. This proves the required reality without assuming a unitary orbifold theorem.

## 4. What survives at one coordinate

The projection of $B$ to $U$ is $C$, and its remaining part projects isomorphically as a $C$-module to the summand of $V_\Lambda^+$ over $\eta-\alpha_1+L$. Indeed the three cycled summands admit exactly the fixed triples $v+tv+t^2v$ with $v$ in the first. On that first summand each energy is in

$$
(\tfrac14+\tfrac12\mathbb Z)^2+\mathbb Z_{\ge0},
$$

since the Leech momenta there all have quarter-odd coefficients. Each energy is positive and nonintegral. The same two properties hold on the two added terms of $X$ by §2. Consequently **all** states of $X$ with any integral coordinate energy are in $C$.

Take $e=e_1$. In $W$ the zero space of $\sum_{j\ne1}H_j$ is precisely the first $V_{A_1}$, since no nonzero codeword is supported at one position. Intersecting with $C$ gives $V_{A_1}^{A_4}$. In weight four of $V_{A_1}$ the multiplicities at Cartan indices $0,1,2$ (half the root-normalized Cartan eigenvalue) are $5,3,1$, from the partitions of $4-m^2$. Hence the rotation representation has two spin-zero, two spin-one and one spin-two summands. Neither vectors nor traceless symmetric matrices have tetrahedral invariants, by the coordinate half-turns and the three-cycle. The two invariant states are exhausted by the independent vacuum descendants $L_{-4}^e\mathbf1,(L_{-2}^e)^2\mathbf1$ (their Gram determinant at charge one is $27/2$). Thus $P=0$.

The space of weights $(1,1)$ for $(H_1,\sum_{j\ne1}H_j)$ in $W$ is the tensor of the first current triple with the 23 other triples taken in direct sum. The first momentum coefficient must be integral, and a nonempty remaining Golay support would already cost at least two. The diagonal $A_4$ leaves one line for each pair since its triple is irreducible. Hence $E$ has dimension 23.

## 5. The local multiplication and obstruction

Choose oriented compact currents in each factor with singular products

$$
J_{ia}(z)J_{ib}(w)\sim
-\frac{\delta_{ab}}{(z-w)^2}
+\frac{\sqrt2\sum_c\epsilon_{abc}J_{ic}(w)}{z-w}.
$$

These are the level-one relations with root length two. The Sugawara stress is $e_i=-\tfrac16\sum_a (J_{ia})_{(-1)}J_{ia}$. For $i\ne j$ put

$$
x_{ij}=\tfrac1{\sqrt3}\sum_a (J_{ia})_{(-1)}J_{ja},\qquad x_j=x_{1j}\quad(j>1).
$$

They belong to $C$ and distinct unordered pairs are orthonormal by the fourth pole and their coordinate energies. The $x_j$ span $E$. Second poles give

$$
x_{ij}^2=2(e_i+e_j)+\tfrac4{\sqrt3}x_{ij},\qquad
x_i x_j=-\tfrac1{\sqrt3}x_{ij}\quad(i\ne j,\ i,j>1).
$$

Indeed a double pole in one factor contributes $-\tfrac13\sum_a (J_{ka})_{(-1)}J_{ka}=2e_k$ in the other. Two simple poles give the remaining term by $\sum_{a,b}\epsilon_{abc}\epsilon_{abd}=2\delta_{cd}$. With only one common factor its double pole gives the mixed product. Each $x_{ij}$ is real in $X$ since its simultaneous weight line is preserved by conjugation and the nonzero real linear coefficient in its square fixes the scalar.

For $x=\sum_{j>1} b_jx_j$,

$$
\Pi_E x^2=\tfrac4{\sqrt3}\sum_{j>1} b_j^2x_j .
$$

If solutions $e+u$ with $u\ne0$ approach $e$ over $\mathbb C$, divide $2(H_1-I)u+u^2=0$ by the Hermitian norm of $u$ and take a convergent subsequence of unit directions. Its limit $x$ is a unit vector in $E_{\mathbb C}$. Projecting the original equation to $E_{\mathbb C}$ and dividing by $\|u\|^2$ gives $\Pi_E x^2=0$, impossible. The cubic on the normalized sphere has a nonzero third variation along $x_j$ since $(x_j^2,x_j)=4/\sqrt3$ and the first two variations vanish. Hence this is a saddle.

Finally for real unit $x$ put $s=\sum b_j^4$, $d=\Pi_E x^2$, $c=x^2-2e-d$. Then $H_1c=0$ and

$$
\|d\|^2=\tfrac{16}3s,\qquad
\|c\|^2=2s+\tfrac43\sum_{i<j}b_i^2b_j^2=\tfrac23+\tfrac43s .
$$

It follows directly that $\|x^2\|^2-\tfrac54\|e(x^2)-4e\|^2-\tfrac83=0$ on this entire 23-dimensional space of unit directions. An argument forcing movement from the charge and the infinitesimal dimension alone would therefore fail in Moonshine itself.

[Overview](FirstCoordinateSearch.md) · [Arithmetic checks](square_zero.py) · [Licenses and reuse](../../LICENSING.md)
