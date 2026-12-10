# A moving charge-one stress recovers a Leech space

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private classical argument. No universal existence of motion is claimed. See the independent oscillator review (additional notebook, Review-oscillator.md) and the connection with the marked quartic (additional notebook, Review-reason-algebra.md).

Let $`V`$ be strongly rational, holomorphic, unitary, of CFT type and charge 24, with $`V_1=0`$. In its real weight two (fixed by PCT) write $`ab=a_1b`$ and normalize the positive form by the vacuum. Consider the compact real algebraic set


```math
\mathcal E=\{e:e^2=2e,\quad (e,e)=1/2\}.
```

**Claim.** $`V`$ is Moonshine if and only if $`\mathcal E`$ is infinite. In that case the nonisolated locus is exactly the union of the real projective 23-spaces of current lines in its Leech presentations. A sufficient local test uses just the real multiplication and form at one point. For $`e\in\mathcal E`$ and a real unit $`x`$ with $`ex=x`$, let $`P_j`$ project to the $`j`$-eigenspace of multiplication by $`e`$. It suffices that


```math
p-\tfrac14 q>2/3,\qquad p=\|P_0x^2\|^2,\quad q=\|P_1x^2\|^2.
```

The geometric idea is that turning a line reveals a missing oscillator. The second and third derivatives force a weight-four state along the line. The charge-one theory of that state contains the even powers of a free current. A modular exchange turns the even sector into the odd sector, where the current itself is visible. A single current suffices because all currents in this neighbor are odd and consequently commute.

## 1. A norm identity from four equal insertions

For the shortest proof use the direct correlator derivation (additional notebook, Review-reason-geometry.md) once the boxed identity below has been stated, then resume at [Motion](#motion). I checked its expansions at both ends, reflection, polar comparisons and the two inverse Gram norms. In particular the moving descendants acquire lower terms at infinity, and the undifferentiated correlator tends to one there. This proof only needs levels through four. I retain the independent current-tensor proof below because it makes the full crossing constraint visible.

Write $`L`$ for the Virasoro operators of $`e`$ and $`K`$ for those of $`\omega-e`$. The idempotent relation, skew symmetry, invariance and $`V_1=0`$ give the Virasoro relations of charge one and commutation with the complement. Both actions are unitary. Their energies are nonnegative by lowering and the norm of translation on a highest vector. A vector of complementary energy zero is killed by complementary translation, and lies in the complementary commutant. On it the intrinsic and ambient translations agree. Our $`x`$ is primary for both actions with weights $`(1,1)`$ by orthogonality and $`V_1=0`$.

Here and below, restriction to a PCT-stable intrinsic algebra in this commutant splits orthogonally into ordinary irreducibles. Fix complementary energy. Grades are bounded below in a translate of the integers and finite dimensional. Orthogonal complements of graded submodules are invariant by the adjoint identity, so splitting follows by taking irreducibles from the bottom up. More explicitly a simple summand of the finite top under degree-zero operators generates an irreducible since any proper graded submodule missing the top would have invariant orthogonal complement containing the generators. The same argument applies to intrinsic Virasoro when its commutant is unknown. Projecting the ambient vertex operation between three such summands of complementary energies $`u,v,w`$ and multiplying by $`z^{u+v-w}`$ gives an ordinary intrinsic intertwiner. Projection preserves intrinsic Jacobi, and the intrinsic energy commutator gives the corrected translation identity. This observation avoids any rationality requirement on the complementary commutant.

The charge-one Virasoro product of two primary modules of weight one can only reach highest weights $`0,1,4`$, with at most one coupling each. One direct check uses the null vector


```math
(L_{-1}^3-4L_{-2}L_{-1}+2L_{-3})x=0.
```


It is singular by the commutators and vanishes by unitarity. Pair an intertwiner with the highest output. Its leading power $`s=h-2`$ satisfies $`(s+2)(s+1)(s-2)=0`$ by the Virasoro Ward identity. Commuting positive modes determines the descendant pairings, and the primary coefficient determines the intertwiner. At ambient weight two this gives


```math
x^2=2e+P_0x^2+P_1x^2.
```


Indeed the energy-two component can only be a vacuum descendant because the complementary-zero weight-one top is absent. Invariance fixes the coefficient.

Let $`D`$ be the squared norm of the projection of $`x_{-1}x`$ to the Virasoro-primary subspace of intrinsic weight four with complementary energy zero. We prove the identity


```math
\boxed{\displaystyle p-\tfrac14q=\tfrac23+2D.}
```

Place identical $`x`$ at $`\infty,1,z,0`$. Temporarily give the intrinsic factor coordinate $`t`$. The formal expansion in the channel pairing the last two points is


```math
\sum_{j=0}^2 F_j(t)G_j(z).
```


Here $`F_j`$ is the intrinsic Virasoro block with unit leading coefficient and leading power $`t^{j^2-2}`$. The coefficient of $`z^{b-2}`$ in $`G_j`$ is the squared norm of the top projection at bidegree $`(j^2,b)`$ of $`x_{3-j^2-b}x`$. To see the factorization, decompose the ordinary four-point function into squared norms at ambient degree $`n`$ of $`x_{3-n}x`$, using the adjoint of the real primary of even weight two. Split each norm orthogonally according to intrinsic irreducible copies. In each copy, the intrinsic descendants at every level are fixed by the top amplitude via the same Virasoro Ward identities. Pairing those descendants gives precisely the normalized intrinsic block. Equivalently take a real orthonormal basis of each multiplicity space and use the real Virasoro Gram matrix on the irreducible quotient. Thus the physical correlator is obtained on $`t=z`$. Every $`b`$ is a nonnegative integer. At zero the leading data are


```math
G_0=z^{-2}+p+O(z),\quad G_1=q/z+O(1),\quad
G_2=D/z^2+O(z^{-1}).
```

### A concrete basis and the crossing check

Use the three level-one $`\mathfrak{sl}_2`$ currents of $`V_{A_1}`$ with double pole $`\delta_{ij}`$ and simple bracket $`i\sqrt2\,\epsilon_{ijk}J_k`$. Write


```math
U=\delta_{ij}\delta_{kl},\qquad R=\delta_{ik}\delta_{jl},\qquad W=\delta_{il}\delta_{jk}
```


in order $`\infty,1,t,0`$. Their four-point tensor, by current contraction at zero, one and infinity, is


```math
\begin{aligned}
K(t)&=A U+B R+C W,\\
A&=t^{-2}+2/(1-t),\qquad B=1-2/[t(1-t)],\qquad C=(1-t)^{-2}+2/t .
\end{aligned}
```


The standard $`SO(3)`$ decomposition of $`V_{A_1}`$ pairs spin $`j`$ exactly with Virasoro highest weight $`j^2`$ (see [McRae, compact orbifolds](https://arxiv.org/pdf/1810.00747#page=28)). Project the last two indices to scalar, alternating and symmetric traceless tensors and normalize the leading powers. This yields


```math
F_0=A+(B+C)/3,\quad F_1=(C-B)/4,\quad F_2=B+C,
```


and


```math
K=U F_0+2(W-R)F_1+\tfrac12(W+R-2U/3)F_2.
```


The three constant tensors before the scalar multipliers $`1,2,1/2`$ are orthogonal with squared norms $`9,12,20`$. In particular the Wronskian of the $`F_j`$ is $`12/[t^4(1-t)^4]`$, by direct differentiation.

Define the dual tensor $`T(z)=aU+bR+cW`$ by ordinary full contraction


```math
K(t)\cdot T(z)=\sum F_j(t)G_j(z).
```


It obeys the same crossing covariance as $`K`$ for permutations of the three fixed points. Here are details to justify this potentially delicate step without any assumption on analytic factorization. Replace just the moving insertion in the ambient correlator by $`L_{-1}^r x`$ for $`r=0,1,2`$. The result is


```math
C_r(z)=K^{(r)}(z)\cdot T(z).
```


Indeed $`[L_0,Y(v,z)]=zY(L_{-1}v,z)+Y(L_0v,z)`$ gives the successive falling factors starting at $`a'-2`$ on projection to intrinsic energy $`a'`$, and the successive powers $`z^{-1}`$. Each $`C_r`$ is rational by ordinary VOA locality. The Wronskian proves rationality of $`T`$ with possible poles only at $`0,1,\infty`$.

For a Möbius map $`f`$ permuting $`\infty,1,0`$, let $`\sigma`$ permute the slots accordingly and let $`J_f(z)`$ be the product of the four weight-one coordinate derivatives, with the usual coordinates at infinity. Thus $`K(z)=J_f(z)\sigma K(fz)`$. The three transformed $`C_r`$ are obtained by applying


```math
J_f(z)\,\partial_t^r\big[J_f(t)K(f(t))\big]_{t=z}\cdot T(f(z)).
```


To verify this jet rule, the three fixed insertions are primary of weight two. At the moving point the complementary action contributes a weight-one derivative and the intrinsic action transforms a differentiated weight-one insertion. This follows from ambient Möbius covariance because its generators are $`L_i+K_i`$ and $`L_1L_{-1}^r x=r(r+1)L_{-1}^{r-1}x`$. Thus all lower derivative terms agree, including at inversion. These are identities of rational functions obtained from ambient correlators. No separate global action moving the two coordinates independently is asserted. Since $`\sigma`$ preserves contraction, uniqueness in the three equations gives $`T(z)=J_f(z)\sigma T(f(z))`$.

At zero its double coefficient is $`\alpha U+\beta(R+W)`$, with


```math
9\alpha+6\beta=1,\qquad 10\beta=D.
```


This follows by contracting the three tensors, using absence of a double term in $`G_1`$. Its simple coefficient is $`d(W-R)`$, because $`z\mapsto z/(z-1)`$ interchanges $`R,W`$ and has factor $`(1-z)^{-2}`$, carrying a pure double pole to a pure double pole. Crossing determines all remaining terms. Explicitly $`T`$ is


```math
\frac{\alpha U+\beta(R+W)}{z^2}
+\frac{\alpha W+\beta(U+R)}{(1-z)^2}
+\alpha R+\beta(U+W)
+d\left[\frac U{1-z}-\frac R{z(1-z)}+\frac Wz\right].
```


These terms transform correctly under $`1-z`$ and $`1/z`$ by substitution, and any difference regular at zero is regular at one and decays at infinity. Finally $`G_0=9a+3(b+c)`$, $`G_1=12(c-b)`$ and $`G_2=5(b+c)`$. Thus $`q=24d`$ and $`p=6\alpha+24\beta+6d`$, proving the box.

Two checks help distinguish the normalizations. In the simultaneous inversion invariants of two free currents, with $`x`$ their mixed product, $`p=2,q=0`$ and $`D=2/3`$. In the diagonal compact $`SO(3)`$ invariants of two level-one copies, use $`x=\sum J_i\otimes J_i/\sqrt3`$. There is no complementary-zero spin two, and current contraction gives $`p=2,q=16/3`$. Both local tests use quiet unitary examples. Neither uses the global hypotheses at charge 24.

### Motion

A regular real analytic arc $`e+t x+t^2 y+t^3 z+\dots`$ in $`\mathcal E`$ can be parametrized to make $`x`$ unit. Writing $`M_e`$ for multiplication, its equations give


```math
M_e x=x,\qquad (1-M_e)y=x^2/2,\qquad (1-M_e)z=xy.
```


Thus $`q=0`$ and $`0=(x^2,y)=-1+p/2`$. The box gives $`D=2/3`$. Every nonisolated point is a limit of points carrying such arcs by real semialgebraic stratification. There is no need to differentiate at a singular point.

## 2. A single weight-four primary gives the even oscillator

Suppose we have any nonzero primary of intrinsic weight four with complementary energy zero. Its space is PCT-stable, so take a real one $`w`$. The subalgebra generated by $`e,w`$ is a unitary simple charge-one VOA. Indeed it has the intrinsic translation and a positive invariant Hermitian form. A graded ideal missing the vacuum has invariant orthogonal complement containing the vacuum. The two generating vectors $`e,w`$ lie respectively in the simple Virasoro modules of highest weights $`0,4`$, by unitarity. Choosing a single $`w`$ here will put the orbit below in one copy of spin two.

Here is the categorical input used at charge one. See [Shun Xu, §§3–4, in particular Theorems 2.15, 3.14 and 4.6, Lemma 4.7 and Corollary 3.15](https://arxiv.org/pdf/2609.29489#page=30), building on the McRae equivalence for $`V_{A_1}`$. We use the square-module and extension correspondences alone. Neither strong rationality of this generated subalgebra nor one-dimensionality of its weight-four primary space is required. Under them, a VOA extension generated by these simple square modules lies in the ind-category of the square modules. Its algebra is a commutative rational $`G=SO(3,\mathbb C)`$ algebra generated by the corresponding finite representations. The simple module of weight $`j^2`$ corresponds to spin $`j`$. Algebra inclusions and ideals correspond to vertex subalgebras over the common Virasoro algebra and to ideals. For the latter assertion, restriction of the multiplication to an ideal factors through the ideal under the intertwiner correspondence, so all its vertex coefficients stay there. The coordinate ring of an affine homogeneous space $`G/H`$ recovers $`V_{A_1}^H`$.

Apply this to our simple subalgebra. Its finitely generated coordinate algebra has no proper nonzero stable ideal. Hence it is reduced, and its variety is one closed orbit (take a minimal orbit closure). The generating spin two places the orbit in the space of traceless symmetric three-by-three matrices. It is nonzero. Every closed orbit there has a diagonal representative. For example, the invariant polynomials are the characteristic coefficients by restriction to the dense distinct-eigenvalue set and the symmetric polynomial theorem. A diagonal matrix with the given eigenvalues has closed orbit, also for repeated roots since the equations of its squarefree minimal polynomial and characteristic polynomial cut out the orbit. Use uniqueness of the closed orbit in the reductive quotient fiber.

Its stabilizer $`H`$ is either the orthogonal line stabilizer $`O(2,\mathbb C)`$ or the four diagonal rotations by signs. Both lie in the former after choosing an axis. Thus $`V_{A_1}^H`$ contains $`V_{A_1}^{O(2)}=M(1)^+`$ with stress $`e`$. Indeed the torus selects zero momentum and the extra reflection negates the oscillator.

**Real forms.** This inclusion can be used unitarily. In the diagonal model $`H`$ is the complexification of its compact real part, so standard PCT preserves both algebras. The automorphism group of $`V_{A_1}^H`$ is finite. Every automorphism fixes the stress and hence corresponds to a $`G`$-equivariant algebra automorphism of the coordinate ring, a member of $`N_G(H)/H`$. This quotient is finite in both cases by preservation of the distinguished line or permutation of the three axes. On any such simple VOA two compatible unitary conjugations agree. The normalized invariant bilinear form is unique, so the product of the conjugations is a positive change-of-metric operator on every finite grade. It is also an automorphism of finite order, hence the identity. This proves compatibility of our real structure with the standard one on $`M(1)^+`$.

## 3. A modular exchange for the even oscillator

We give the details because $`M(1)^+`$ itself need not supply a finite modular matrix. Write $`H^+,H^-`$ for the even and odd zero-momentum Heisenberg modules, $`F_\lambda`$ for nonzero momentum modulo sign, and $`T^+,T^-`$ for parity in the half-mode twist, with positive parity on its ground. These are all ordinary irreducibles of $`H^+`$ by [Abe–Dong–Li, Theorems 3.3 and 4.6](https://arxiv.org/pdf/math/0310425#page=16). Their fusion rules grade by twisted versus untwisted. Unitarity forces $`\lambda^2/2`$ real nonnegative, hence $`\lambda`$ real in the unit current coordinate. By the restriction and projection argument in §1, acting by minus on both twisted types and plus elsewhere gives an automorphism $`g`$ of $`V`$ fixing $`H^+`$. It commutes with PCT, since conjugation preserves these types. This follows directly on the oscillator models by negating the current and conjugating scalars, allowing the reversal of momentum. For now $`g`$ might be trivial.

Use $`Q=e^{2\pi i\tau}`$. Write $`b_i`$ for the complementary trace of multiplicities of intrinsic module $`i`$, including the shift $`-23/24`$. Write $`Z_{ab}`$ for the trace on the full single oscillator, including shift $`-1/24`$, with spatial inversion $`a`$ and parity insertion $`b`$ in $`\{0,1\}`$. Its modes are integral at $`a=0`$, half-integral at $`a=1`$. Use zero momentum in $`Z_{00},Z_{01}`$. The twist bottom is $`1/16`$, with the other parity starting at $`9/16`$. Let


```math
\begin{aligned}
U&=\sum_\lambda b_\lambda \chi_\lambda+(b_{H^+}+b_{H^-})Z_{00}/2,\\
A&=(b_{H^+}-b_{H^-})Z_{01}/2,\\
B&=(b_{T^+}+b_{T^-})Z_{10}/2,\\
C&=(b_{T^+}-b_{T^-})Z_{11}/2 .
\end{aligned}
```


Here $`\chi_\lambda=Q^{\lambda^2/2}Z_{00}`$. These expansions converge absolutely on the upper half-plane by the ordinary positive trace on the imaginary axis (each exceptional multiplicity trace is bounded there using its top). The ordinary trace is $`U+A+B+C`$, the twined trace $`U+A-B-C`$.

### Separating four amplitudes by three actual one-point tests

Take a normalized free current $`h`$ of double pole one in the external oscillator. In addition to the vacuum use the three coefficients $`v_k`$, $`k=2,3,4`$, of $`u^{2k-2}`$ in


```math
e^u Y(h,e^u-1)h.
```


They are even states, hence present in $`V`$. The square-bracket weights $`2k`$ agree intrinsically and upstairs because the complement commutes. With insertion $`v_k`$, the four amplitudes above acquire respectively the multipliers $`c_{00,k},c_{01,k},c_{10,k},c_{11,k}`$, where


```math
c_{ab,k}=[u^{2k-2}]\sum_{n\in\mathbb Z}(-1)^{bn}p_a(u+2\pi i n\tau),
\quad p_0(u)=\frac1{4\sinh^2(u/2)},\quad p_1(u)=\cosh(u/2)p_0(u).
```


Indeed take the trace of current insertions at $`e^u,1`$, with the factor $`e^u`$. Dividing by the oscillator trace gives, in $`0<\Re u<-\log|Q|`$, a momentum constant if present and


```math
\sum_{\substack{r>0\\r\in\mathbb Z+a/2}}
r\,\frac{e^{-ru}+(-1)^b Q^r e^{ru}}{1-(-1)^b Q^r}.
```


This follows mode by mode from the Heisenberg commutator and cyclicity, including the sign for passage across parity. Expanding geometrically gives the displayed lattice sum. At $`u=0`$, the expansion is the trace of the iterate by ordinary or twisted associativity with the local branch near $`1`$. The invertible local power in twisted associativity cancels on both sides. Thus the positive Laurent coefficients really are the claimed zero-mode traces. One can take the expansion coefficientwise in $`Q`$, where the only infinite oscillator contraction independent of positive powers of $`Q`$ is exactly $`p_a`$. The positive orders used discard the constant from momentum. Parity projections are taken after this full oscillator calculation. It never inserts a putative odd current of $`V`$.

The lattice sum has signs $`(-1)^a,(-1)^b`$ on its two periods and just the lattice double poles, leading coefficient one at zero with zero residue. Comparing principal parts under exchange of periods leaves at most an entire constant, by boundedness on a doubled parallelogram. Consequently


```math
c_{ab,k}(-1/\tau)=\tau^{2k}c_{ba,k}(\tau).
```


Translation $`\tau\mapsto\tau+1`$ sends $`(a,b)`$ to $`(a,b+a)`$.

The four columns $`(1,c_{ab,2},c_{ab,3},c_{ab,4})^t`$ are generically independent. Subtract the 00 column from 01, difference 10 and 11, and take their sum minus twice 00. After multiplying coefficient rows by $`(2k-2)!`$, the leading vectors are proportional to


```math
(1,1,1)Q,\qquad (16,4,1)Q^{1/2},\qquad (-32,16,-17).
```


The last comes from $`p_1-p_0=1/[8\cosh^2(u/4)]`$, with derivatives $`-1/64,1/128,-17/2048`$. These three row vectors have determinant $`540`$.

### The actual neighboring theory

By holomorphic Zhu inversion the four ordinary one-points transform with their indicated weights (the common scalar is one by the vacuum trace at $`i`$). Write $`M`$ for the four-column matrix, $`P`$ for the swap of its second and third columns and $`D_S=\operatorname{diag}(1,\tau^4,\tau^6,\tau^8)`$. The kernel exchange gives $`M(-1/\tau)=D_S M(\tau)P`$. Inverting the generically nonsingular matrix and continuing gives


```math
(U,A,B,C)(-1/\tau)=(U,B,A,C)(\tau).
```


Thus the inverted twining function is


```math
U-A+B-C.
```


As an ordinary trace expansion this exchanges $`H^+`$ with $`H^-`$, and $`T^+`$ with $`T^-`$, keeping all momenta. All weights are positive half-integers or positive integers. Indeed swapping the odd zero-momentum module into the vacuum cannot create weight zero, since complementary energy zero for that module would have given $`V_1\ne0`$. The twist parity exchange changes weights by a half modulo integers and both ground energies are positive. There is definitely weight one from the switched vacuum. In particular $`g`$ is nontrivial.

Use twisted modular covariance and the cyclic orbifold theorem of [van Ekeren–Möller–Scheithauer](https://arxiv.org/pdf/1507.08142), with twisted one-point covariance as there and in [Dong–Li–Mason](https://arxiv.org/abs/q-alg/9703016). The actual unique twisted character is the displayed series times a nonzero common scalar, positive by evaluation on the imaginary axis. Thus positivity and type zero hold. The integral part of this twist adjoined to $`V^g`$ yields a strongly rational holomorphic neighbor with nonzero currents. Its dual sign negates every current since the fixed part is quiet, so the currents commute. [Dong–Mason, Theorem 3](https://arxiv.org/pdf/math/0203005) identifies the neighbor with the Leech lattice theory. The dual sign is inversion up to conjugacy, as any residual lattice character can be removed by its square root. The four modules of the inversion-fixed algebra start at $`0,1,3/2,2`$. Quietness and integrality select the one starting at two for the return. Uniqueness of the simple-current extension identifies $`V`$ with Moonshine. See also [Griess–Lam, §3](https://arxiv.org/pdf/1103.1414#page=14).

## 4. Recovering the very same line and its real structure

To identify $`e`$ itself we must detect a current of intrinsic energy one. The switched scalar character on its own does not assign intrinsic energies to the states. Retain all four traces.

Identify $`V^g`$ with Leech plus. Its inherited PCT agrees with the restriction of the standard Leech PCT (take the identification making the sign standard). Indeed $`\operatorname{Aut} V_\Lambda^+`$ is finite by the local Leech theorem, see [Carnahan, §4](https://arxiv.org/pdf/2206.15391#page=17) and [Griess–Lam, §3](https://arxiv.org/pdf/1103.1414#page=16). Apply the positive change-of-metric argument in §2. Consequently the odd Leech module can be decomposed over the same real $`H^+`$ with nonnegative complementary energies and orthogonal projections.

The four twined one-points on inversion, with the weights removed, give


```math
M(\tau)(U,-A,B,-C)^t.
```


Twisted modular covariance identifies the actual twisted one-points with this vector times the **same** positive scalar for the four states. This is covariance of functionals on states with just one twisted module. To select integral weights average the values at $`\tau`$ and $`\tau+1`$ (charge shift one). This merely permutes the last two columns of $`M`$ in the shifted term. $`A`$ has integral powers, since the $`H^\pm`$ intrinsic weights are integral. Hence the second amplitude read back by $`M^{-1}`$ for the integral twist is a negative multiple of $`A`$.

The integral twist is Leech odd. Applying the oscillator decomposition directly there identifies this second amplitude as


```math
(b'_{H^+}-b'_{H^-}) Z_{01}/2.
```


Divide the amplitude equality by $`Z_{01}/2`$ before comparing complementary bottom coefficients. For $`H^\pm`$ in either theory the complementary energies are nonnegative integers by the two gradings. In $`V`$, the coefficient of complementary degree zero in $`b_{H^+}-b_{H^-}`$ is one by the single vacuum and quietness. Thus on Leech odd the difference is negative there. An actual $`H^-`$ occurs with complementary energy zero. Its top supplies a current with $`e_1h=h`$.

This eigenspace is stable under standard PCT. Choose an anti-real unit vector $`h`$ in it. Then $`h_n^\dagger=h_{-n}`$, the double pole is one, and the current stress $`e_h=h_{-1}h/2`$ is real with norm squared $`1/2`$. By skew symmetry $`h_1e=e_1h=h`$, since $`e_2h=0`$ by pairing with the vacuum and $`e_0\mathbf1=0`$. Thus $`(e,e_h)=1/2`$ by the adjoint identity. Positivity gives $`e=e_h`$.

For each Leech presentation every real current line in this anti-real 24-space gives such a stress in the common fixed algebra. The line maps injectively to the rank-one quadratic tensor by the free oscillator basis. The image is compact and consists of nonisolated points. For a fixed sign, changing the identification with Leech plus gives the same set. Indeed its automorphisms preserve the unique weight-one module, so they lift across the Leech extension by rescaling. Their lifts preserve the real current space, for example by the lattice automorphism description on currents. In Moonshine there are finitely many signs by finiteness of its full group. Moreover the unitary conjugation on Moonshine agrees with the standard one by the same positive finite-order argument. Thus these real projective spaces exist in every unitary realization of Moonshine. Their union is closed and, by the arc and recovery arguments, contains every nonisolated point. This proves the claim.

## Limit of the argument

The first missing implication for unrestricted necessity is that an arbitrary $`V`$ under the standing hypotheses has even one $`e,x`$ passing the strict local test, or some other source of a complementary-zero weight-four primary at charge one. Motion suffices and is necessary for Moonshine in the existential sense above. Merely observing a tangent eigenvalue does not justify motion. The diagonal compact invariant example illustrates that the local equality obstruction is real. It lies outside the global hypotheses, so supplies no counterexample to uniqueness. The charge-one tensor correspondence, modular covariance, orbifold existence and lattice recognition are substantive external inputs. The conclusion depends on these classical inputs.
