# How little does it take to reach the Monster?

*In memory of John Horton Conway. Proof for review, 9 December 2026.*

[Illustrated paper](Illustrated/Paper.md) · [Alternative approaches](Illustrated/Paper.md#alternatives) · [Mathematical companion](Companion.md)

[Works cited](#works-cited) · [The original question](Question.md) · [Scope and Lean verification](#7-scope-and-verification)

The [formal statement and axiom reports](QuietChecks/monster-verification.txt) cover the minimum and arbitrary detours. This paper also gives a literature argument. The [independent AI review](Review.md) explains how the conclusions answer the original question. The [replay guide](QuietChecks/Replay.md) explains which route Lean follows.

A vector of weight one often gives a continuous motion. We ask how cheaply one can reach a theory with only finitely many symmetries. The decisive constraint is on the **last loss of weight one**. It forces the route through a particular lattice. We then show why any two such successes at the least central charge give the same answer.

### Statement

Start at the complex lattice VOA $V_{E_8^m}$, with $m>0$ orthogonal copies. Use the [cyclic moves](VOAProof/Orbifolds.lean) specified below, allowing any finite path including repetitions and the empty path. Compare VOAs by conformal isomorphism. Success means that the **full** conformal automorphism group is finite.

**Minimum.** Minimize $m$, then length, then compare the lists of exact orders componentwise. There is a least list. The minima are attained together by

```math
V_{E_8^3}\ \xrightarrow{30}\ V_\Lambda\ \xrightarrow{2}\ V^\natural .
```

Every minimizing path has these same three vertices up to isomorphism. Its final group is the Monster.

**Detours.** At $m=3$ every successful path has that same destination, even without either cost restriction. This concerns the reachable component. It requires no uniqueness theorem for arbitrary holomorphic theories with the Moonshine character. Compare [Möller–Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166). Their remark already gives the detour conclusion using known Moonshine results. Here we give an argument independent of those identifications, using prime steps and a weight-two residue. The extremal question was designed with the classical construction in view.

### 1. Which moves count?

Use nonzero simple, self-contragredient, rational, $C_2$-cofinite holomorphic VOAs of CFT type. Fix a symmetry $s$ of order $n>1$ on the source $V$. Put $U=V^s$. The target $Y$ contains $U$ conformally as the fixed algebra of another order-$n$ symmetry. Its eigenspaces $Y^{[i]}$ are numbered by powers of one fixed primitive root. Each $Y^{[i]}$ for $0<i<n$ must realize a specified summand of an irreducible twist by the corresponding power. Each whole twist has positive lowest weight and weights in $\frac1n\mathbb Z$. For a generator take the entire integral part. For other powers take the entire fixed space of a normalized lift, as detailed below.

**Comparison lemma.** From a classical source these rules give exactly the ordinary positive type-zero cyclic orbifold, up to isomorphism and with the same order.

Use [van Ekeren–Möller–Scheithauer (EMS), §§2, 5, especially Proposition 5.8 and Theorems 5.1, 5.2, 5.13, 5.16 and the discussion after 5.16](https://arxiv.org/pdf/1507.08142). Numbering throughout refers to the linked versions. In their convention let $g=s^{-1}$, where $s$ is the generator in the code. Indeed a field of $s^i$-eigenvalue $e(r)$ has indices in $r+\mathbb Z$ in the library, with $e(t)=\exp(2\pi it)$. In EMS this is a $g^i$-twist (compare the mode shift on p. 16 of EMS). For a power of order $h$ write $n=dh$. Replacing a mode numerator $k$ by $dk$ pads the fields with zeros. In the [twisted Jacobi identity](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Modularity/Twisted.lean#L344-L391) the first index lies on the eigenvalue coset, hence on this subgrid. If the second index lies off the subgrid every term vanishes. Otherwise dividing the indices by $d$ gives precisely the old identity, including its binomials. Support therefore also permits the reverse change. Invariant subspaces respect weights by interpolation in $L_0$ on each finite sum. The support, fractional Jacobi identity on the support coset, truncation and finite lower-bounded weight grading are the ordinary twisted module conditions. Each twist is unique. The generator grid is type zero. Positivity for nonidentity powers and CFT type for the ordinary nontrivial eigenspaces give exactly the required positivity over $U$.

Thus $U$ is strongly rational with irreducibles $W_{ij}$, $i,j\bmod n$. Fusion adds labels with multiplicity one. The $i$th twist splits by eigenvalue $e(j/n)$ for a lift of $g$, with weight residue $ij/n$. The two extensions are

```math
V=\bigoplus_j W_{0j},\qquad O=\bigoplus_i W_{i0}.
```

Each axis equals its orthogonal complement. EMS gives the holomorphic product on $O$. Conversely these formulas give the witnesses required for a move. The inverse lift $r$ implements $s$, has $r^n=1$, and on $W_{ij}$ satisfies $r^i=e(-ij/n)=e(-L_0)$. Its invariants are precisely $W_{i0}$, the whole integral part if $i$ is a unit. Every twist lies on the grid. The grading character of $O$ has exact order $n$. Projection onto its $i$th space followed by inclusion in the twist supplies the equivariant map of the definition.

**One eigenspace suffices.** Conversely, let $Y$ be any proposed target. We need the identification only in cyclic degree one. The projection kills all other eigenspaces and is injective there, so $Y^{[1]}\cong W_{10}$. In a simple VOA any nonzero $b$ generates the whole space by single modes $a_m b$ [Dong–Li–Mason, Proposition 2.1](https://arxiv.org/pdf/q-alg/9608009#page=3). If $b$ has cyclic degree $j$, project back to that degree. Only $a\in Y^{[0]}=U$ is needed. Hence every nonzero eigenspace is simple over $U$.

Two nonzero states always have nonzero field product. Indeed weak associativity makes the annihilator of $b$ in the first slot stable under every mode, and it misses the vacuum. Multiplication by $Y^{[1]}$ therefore reaches the next eigenspace nontrivially. The fusion rule forces $Y^{[i]}\cong W_{i0}$ successively. This dispenses with comparing competing lifts altogether. The hypotheses on **source** twists still supply positivity. The canonical lifts above still supply every required witness.

For example take the order-six subgroup of the order-30 action constructed below. Its generator twist is row five of the original table and lies on the sixths grid. All powers retain positivity. In the new order-six table row two has two integral columns, 0 and 3. Negating the lift preserves its square and sixth power but interchanges those choices of invariants. Column 3 cannot receive the product of degree one with itself. This is where having one multiplication matters.

**Uniqueness on a subgroup.** After matching the modules over the common base, the two products on every pair differ by nonzero scalars $c_{ij}$, normalized when either argument is zero by the base action and skew symmetry. Weak associativity on three nonzero homogeneous inputs gives $c_{ij}c_{i+j,k}=c_{jk}c_{i,j+k}$. The iterate is nonzero by applying the annihilator observation twice, and a common clearing polynomial cancels in the iterated Laurent space of the iterate. This reasoning works on any isotropic subgroup with nonvanishing products. Skew symmetry makes the cocycle symmetric. Its central extension is abelian, so lift generators of the cyclic direct factors and rescale each to have its prescribed order. This splitting gives the desired rescaling of all summands. This also works after transport by an automorphism of the base. In particular no common choice of phases for competing powers was assumed.

### 2. The minimum

Central charge stays $8m$, since both inclusions preserve the conformal vector. Call a theory *quiet* if its weight-one Lie algebra vanishes. By [Dong–Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005), at central charges 8 and 16 every competitor is a lattice theory. At 24 every nonquiet one is Leech or has nonzero semisimple Lie algebra. Lattice characters give an infinite torus. In the semisimple case some current zero mode acts nontrivially by the adjoint action. It is a conformal derivation and exponentiates on each finite grade, giving infinitely many automorphisms. Thus $m\ge3$, and success at three requires quiet.

How many currents must survive? For a finite-order symmetry of order $N$ acting on semisimple currents of dimension $D$ and rank $r$, at least $(D-r)/N$ are fixed. Indeed on a cycle of $d$ simple ideals the fixed vectors correspond to those of the return on one ideal. Its order divides $N/d$. Apply [Reeder, Theorem 1](https://arxiv.org/pdf/2108.00235#page=4) there (finite-dimensional complex simple, including outer actions) and sum. The bound is positive and fixed currents survive each move. Thus the last nonquiet vertex must be Leech. The start is semisimple, so at least two moves are necessary.

In two moves the middle is therefore forced. It has only 24 currents. Applied to the three copies of $E_8$ the same estimate gives

```math
24\ge\frac{3(248-8)}{N},\qquad N\ge30.
```

The second order is at least two by definition.

For equality use the Weyl shift $\exp(2\pi i u_0)$ with $u=(\rho,\rho,\rho)/30$ and $\rho$ the Weyl vector. The source is positive even unimodular of rank 24, with semisimple currents $E_{8,1}^3$, lacing one and dual Coxeter numbers 30. These are precisely the semisimple hypotheses of the **surjectivity construction** in [Möller–Scheithauer (MS), proof of Theorem 6.6](https://arxiv.org/pdf/1910.04947#page=34). It gives positivity, type zero and Leech as the orbifold. Indeed their bound is at most 24 currents and the Cartan of dimension 24 survives. The order is exactly 30 since $\rho$ is integral and a simple root detects the full order.

For a Leech exit to quiet, the lattice projection $\sigma$ fixes no nonzero current. All lifts are conjugate, since the kernel is the character torus and $1-\sigma$ is surjective on that torus (MS §3, Proposition 3.2). Write $n$ for the lattice order. The lift has that same order. To see this, multiply lifts of $\lambda,\sigma\lambda,\ldots,\sigma^{n-1}\lambda$ in the twisted group algebra, choosing successive factors by applying the VOA lift. The product is a nonzero scalar since the orbit sum vanishes. Cycling the first factor past the rest has sign $(-1)^{(\lambda,-\lambda)}=1$. Applying the lift to the product therefore shows that its $n$th power fixes each charge, and it already fixes the oscillators.

For order two this forces inversion. Its twisted vacuum has weight $24/16=3/2$ with half-integral increments, so positivity and type zero hold. The extension of $V_\Lambda^+$ by the integral twisted part is exactly the Frenkel–Lepowsky–Meurman construction $V^\natural$ by §1. It is quiet. The full group theorem for this complex VOA gives the Monster, in particular finite. See [Höhn–Seysen, Theorems 2.16, 5.1, 5.6 and 5.7](https://arxiv.org/pdf/2508.01037). Restriction to weight two respects both the product and its form, read from the vacuum coefficient. Thus the theorem identifies the entire conformal group required here. This proves attainment, simultaneous minimality and uniqueness of the optimal destination.

**A little more rigidity (paper corollary).** Even the minimizing acting symmetries are determined up to conjugacy on their respective sources. For Leech this follows from inversion above. For a cycle of $d$ of the three $E_8$ ideals, the fixed algebra of its return embeds diagonally, with transport around the cycle, into the abelian Leech currents. The return is inner since $E_8$ has trivial diagram group. By [Reeder, pp. 8–9](https://arxiv.org/pdf/2108.00235#page=8), abelian fixed algebra forces all affine Kac coordinates positive. Their weighted sum is the order and the coefficients sum to 30. The return order divides $N/d$. This gives another proof of $N\ge30$. At equality every cycle has length one and all coordinates are one, a single conjugacy class. Inner conjugations lift by exponentiating current zero modes. The root lattice theory is generated by currents, since root fields generate all lattice charges and the Cartan modes generate the oscillators. Thus the conjugacy holds on the VOA. This argument treats each source separately and makes no uniqueness claim for marked embeddings.

### The short literature proof for detours

Stop here if using the cyclic conclusion of [Möller–Rayhaun, Remark 5.18, p. 45](https://arxiv.org/pdf/2410.18166#page=45). By §2 a success at three copies is quiet and its path passes through Leech. By §1 the intervening moves are genuine cyclic orbifolds between strongly rational holomorphic theories of charge 24. The split axes are interchangeable as source and orbifold by cyclic duality (EMS, Theorem 5.16 and the ensuing discussion), with positivity on both sides. Thus the endpoint is connected to Leech by iterated cyclic orbifolds. The remark excludes precisely such a connection for a quiet theory different from $V^\natural$. Only the cyclic assertion of the remark is used. Its proposed extension to more general equivalences is conjectural.

Here is a second proof of that step, to isolate what needs formalizing without using a classification of Moonshine orbifolds.

### 3. Subdivide only for the detour question

We may replace any move by a chain of prime moves. Here is the precise argument in the split grid of §1. Compare [Möller–Rayhaun, Lemma 8.15](https://arxiv.org/pdf/2410.18166#page=69) on prime neighbors of isotropic subgroups.

For any isotropic subgroup $H$ write $E(H)$ for the extension on that support. We use EMS Theorem 4.2 including the last lines of its proof. This extension is strongly rational and its simple modules restrict to the sums over the cosets in $H^\perp/H$. In particular its nonvacuum simples are positive. It is holomorphic if $H=H^\perp$.

By §1 a shared subextension is identified over $U$ on both sides. Indeed restricting the product to a subgroup still has all pair products nonzero.

For $d\mid n$ put

```math
H_d=\langle(d,0),(0,n/d)\rangle.
```

Each equals its orthogonal complement and has size $n$. The corresponding extensions run from the source at $H_n$ to the target at $H_1$. If $e=d/p$ for a prime $p\mid d$, the intersection $K=H_d\cap H_e$ has index $p$ on each side.

**Neighbor lemma.** The passage $E(H_d)\to E(H_e)$ is a legal move of order $p$, for the character with kernel $K$. The reverse holds too.

Indeed $F=E(K)$ is exactly the fixed algebra. On either side the $p$ coset sums are simple, inequivalent $F$-modules by the coset formula. To see the match even without choosing module actions, restrict each sum to $U$. Every nonzero $F$-submodule contains one constituent and multiplication by the $K$ summands reaches all the rest. The two sets of modules intersect only at $F$.

Apply EMS §5 to the order-$p$ action on the first holomorphic theory. Initially allow type $t$. The first set of modules is the untwisted row. The second set contains an integral module off that row. Its weight residue has the form

```math
ij/p+i^2t/p^2\bmod 1,\qquad p\nmid i.
```

Integrality forces $p\mid t$, including at two. In the resulting split labeling the integral points are exactly the two axes. Thus the second set is exactly the orbifold axis. Positivity holds as above. Uniqueness of multiplication finishes the identification. For $d=n$ the kernel on the source is the fixed algebra of the order-$p$ subgroup of the original cyclic action, since the common vertical labels are exactly the multiples of $p$.

Consequently we may subdivide every move into prime moves. This can increase length and is used only for the detour question. Now apply the last-nonquiet argument to the **subdivided** path. It suffices to recognize quiet successors of Leech by a prime move and prove that any prime move between quiet theories preserves the isomorphism class.

### 4. The mirror interchanges both labels

Suppose $U_1=0$ and the generator twist has lowest weight $1-1/n$. The source itself may have currents. We claim that one conformal automorphism of $U$ transports **every** $W_{ab}$ to $W_{ba}$. In particular $E(H_d)\cong E(H_{n/d})$ for every divisor.

Tensor $U$ with the rank-one lattice VOA of squared generator length $2n$. Write a simple module as $(i,j,p)$, where $W_{ij}$ is its first factor and $p\bmod 2n$ its lattice label. Its weight residue is

```math
Q(i,j,p)=ij/n+p^2/(4n).
```

The lattice current $H$ measures **integer** charge by $H_0$. In the last factor each charge congruent to $p$ has one Heisenberg highest line.

We check the extension hypotheses. Both factors are strongly rational with positive nonvacuum simples. For the lattice this follows from its dual cosets and [Dong–Li–Mason, Theorem 3.16](https://arxiv.org/pdf/q-alg/9508018) with [Abe–Buhl–Dong, Theorem 4.5](https://arxiv.org/pdf/math/0204021). Regularity passes to the product by decomposing first for one factor and then the other. Commutation makes the multiplicity spaces weak modules. For truncation on a module map, test on one cyclic generator of its simple domain. Every mode killing the image of that generator kills the whole image. Thus simples are tensors. Forms tensor and the $C_2$ quotient is a quotient of the tensor of the finite quotients. Fusion adds labels by §1, lattice fusion and [Abe–Dong–Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7) (factor multiplicities at most one).

Put $A=(1,-1,2)$ and $B=(1,0,1)$. Then $Q(A)=0$ and $Q(A+B)-Q(A)-Q(B)=0$. By [EMS, Theorem 4.2 **and the coset formula at the end of its proof**](https://arxiv.org/pdf/1507.08142#page=11), the subgroup $\langle A\rangle$ gives a simple self-dual conformal extension $E$, and the coset $B+\langle A\rangle$ gives an ordinary $E$-module $M$ with exactly those summands. The subgroup has order $n$ and acts freely by addition. Orthogonality suffices for the modules.

The charge-zero highest space of $E$ is exactly $U$, since $2j=0\bmod 2n$ forces $j=0\bmod n$. Its neutral currents therefore span just $\mathbb C H$. A twisted ground vector belongs to $W_{1,-1}$ by its weight. With lattice charge two it gives a current $e$ in summand $A$, since the lattice adds $1/n$. The nondegenerate invariant form supplies an opposite current $f$ pairing nontrivially with it (zero modes are skew and grades pair only with themselves). Invariance gives $([e,f],H)=2(e,f)\ne0$. Hence we can normalize $[e,f]=H$. Together with $[H,e]=2e$ and $[H,f]=-2f$ this gives the reflection

```math
w=\exp(e_0)\exp(-f_0)\exp(e_0),\qquad wH=-H.
```

On $E$ this is a conformal automorphism. On $M$ the same exponentials implement it by the zero-mode commutator formula on finite grades. Thus $w$ preserves the neutral highest subalgebra of $E$, acting there by some conformal automorphism $\alpha$ of $U$ (subtract the invariant lattice conformal vector from the total one).

In $M$ the summand $B+jA$ has charges congruent to $1+2j$ modulo $2n$. At exact charge $1$ this forces $j=0$ modulo $n$, and at $-1$ it forces $j=-1$, even when $n$ is even. Each highest space (killed by the positive $H$ modes) retains just its $U$-factor. Thus the same $\alpha$ interchanges the two module classes $W_{10}$ and $W_{01}$. Transport preserves fusion by relabeling the base action in the intertwiner identity. Hence it swaps both coordinates everywhere, taking $H_d$ to $H_{n/d}$. Apply §1. This is the reflection of [Paquette–Persson–Volpato, §7](https://arxiv.org/pdf/1701.05169#page=15), with exact charges and the induced base action made explicit.

### 5. Prime moves out of Leech

Order two was settled in the minimum proof. Suppose $p$ is odd and the destination is quiet. The lattice projection $\sigma$ of the generator $g$ is fixed-point-free of order $p$ by §2. Lift $-\sigma$ to $t$. All its eigenvalues on currents are primitive $2p$th roots, with common multiplicity $c=24/(p-1)$ by rationality. By §2 the lift has order $2p$, its $p$th power lifts inversion, and its $(p+1)$st power is conjugate to $g$ since $(-\sigma)^{p+1}=\sigma$.

All nonidentity powers act without fixed vectors, hence their twists have positive weight by [MS §3.1, vacuum anomaly formula](https://arxiv.org/pdf/1910.04947#page=9). There is no fixed-space momentum term. For $t$ itself the characteristic polynomial is

```math
\left(\frac{(X^{2p}-1)(X-1)}{(X^p-1)(X^2-1)}\right)^c.
```

Writing $f(d)=d-1/d$, the formula gives

```math
h_t=\frac c{24}\big(f(2p)-f(p)-f(2)\big)=1-\frac1{2p}.
```

Thus the move exists, the fixed algebra is quiet and the mirror applies.

In the grid for $t$, the neighbor lemma identifies $E(H_2)$ with the order-$p$ orbifold by $\langle g\rangle$ and $E(H_p)$ with the inversion orbifold. The choice of generator of a prime subgroup is immaterial since there is only one other integral axis over its fixed algebra. The mirror interchanges these two extensions. The destination is therefore Moonshine. The auxiliary product with inversion comes from the parallel work on odd Leech recognition.

### 6. Prime moves between quiet theories

Here the source can be any quiet holomorphic theory in our class at central charge 24. We prove that the generator twist has weight $1-1/p$ without knowing any trace coefficients in positive powers of $q$. Write $p$ for the prime, $\zeta=e^{2\pi i/p}$ and $q=e^{2\pi i\tau}$. Put

```math
T_{ab}=\sum_j\zeta^{bj}\,\mathrm{tr}_{W_{aj}}q^{L_0-1}.
```

Under $S,T$ the functions transform by the right action on $(a,b)$. This follows by finite Fourier inversion from EMS Theorem 5.13 at type zero and the weight residues (central charge 24). Writing $C_{aj}$ for the characters, the two identities are

```math
T_{ab}(-1/\tau)=p^{-1}\sum_{j,k,\ell}\zeta^{j(b-k)-a\ell}C_{k\ell}(\tau)
=T_{b,-a}(\tau),
```

```math
T_{ab}(\tau+1)=T_{a,b+a}(\tau).
```

All constant coefficients vanish. Indeed a weight-one state must lie on an axis since $p$ is prime, and both axes are quiet.

For each unit $r\bmod p$ form

```math
D_r(\tau)=\sum_{(a,b)\ne(0,0)}
 T_{ab}(\tau)\,P\!\left(\frac{r(a\tau+b)}p,\tau\right),
\qquad P(z,\tau)=\frac{\wp(z;\mathbb Z+\mathbb Z\tau)}{(2\pi i)^2}.
```

The torsion values transform by the **same** permutations with weight two, by lattice scaling. Thus $D_r$ has weight two for the full modular group. It is holomorphic in the upper half-plane since the torsion points are nonzero and the traces are holomorphic. It is meromorphic at infinity. Its constant term vanishes. Indeed a primitive on the upper half-plane changes by additive constants under the modular group. These constants form a homomorphism into $(\mathbb C,+)$ and vanish since $S$ and $ST$ have finite order and generate. Integrate over a horizontal period. Compare the weight-two pairing in [Möller–Scheithauer, Proposition 5.1](https://arxiv.org/pdf/1910.04947).

Here is the entire constant-term calculation. With $x=e^{2\pi iz}$ use the [Fourier expansion](https://dlmf.nist.gov/23.8#E1), equivalently obtained by summing the defining series over horizontal translates,

```math
P=\frac1{12}+\frac{x}{(1-x)^2}
 +\sum_{m,d\ge1}d\,q^{md}(x^d+x^{-d}-2).
```

* At $a=0$ each trace begins with $q^{-1}$ and has zero constant. The contribution summed over $b\ne0$ is $\sum(\zeta^{rb}+\zeta^{-rb}-2)=-2p$.
* At $a\ne0$ write $m(a,k)$ for the dimension of twist weight $1-k/p$, $1\le k<p$. Positivity makes these the only possible poles. The trace coefficient there is $m(a,k)\zeta^{-bk/a}$ by the weight residue, with division modulo $p$.
* Let $u_a$ be the least positive residue of $ra$ and put $x=q^{u_a/p}\zeta^{rb}$. Below exponent one, the nonconstant terms come from $\sum_{d>0}d x^d$ and $\sum_{d>0}d(q/x)^d$. In the first series set $k=d u_a<p$. The trace phase is $\zeta^{-bdr}$, exactly canceling the phase of $x^d$. Summation over $b$ contributes a factor $p$. The second series gives the same total by replacing $a$ by $-a$ and using contragredience. Both terms occur even at two.

Divide the zero constant term by $2p$. For **each** unit $r$ we get

```math
\boxed{\displaystyle\sum_{a\ne0}\ \sum_{1\le d u_a \lt p} d\,m(a,d u_a)=1.}
```

Fix $a$ and take $r=a^{-1}$. Then $u_a=1$. Nonnegativity gives $k\,m(a,k)\le1$ throughout this row. Thus every $k>1$ disappears in every row. Return to the same equation. Now $d=u_a=1$ is necessary for a contribution, selecting just that row, and $m(a,1)=1$. In particular the generator twist has lowest weight $1-1/p$. The mirror interchanges the two axes, proving the prime quiet claim. Following the quiet tail finishes the proof.

**Corollary.** In the classical class of §1 any two quiet vertices connected at central charge 24 are isomorphic, even if the edges are regarded as undirected. Subdivide and orient the path using reversibility of prime moves. If all vertices are quiet, apply §6 throughout. Otherwise apply §5 on both sides of the nonquiet part, reversing prime moves on the initial side. Both endpoints are then Moonshine.

### A different minimum

If the cost is the product of the orders, the minimum from three copies is 32, attained by five involutions. More generally, among rooted Niemeier lattices of Coxeter number $h$, exactly five attain the lower bound $h+2$. The distinction is already visible at $h=6$. From $D_4^6$ the minimum is eight. From $A_5^4D_4$ the first halving would leave too little rank for a second, and the minimum is twelve. The [full argument](Illustrated/Paper.md#niemeier) is a paper result.

### 7. Scope and verification

**Opening the cyclic theorem.** The short proof above uses EMS directly. For a path toward formalizing that input, [the vacuum summand proof of cyclic regularity](VacuumSummand.md) starts at the cofinite fixed algebra and [the cyclic table](CyclicTable.md) recovers the actual twists, labels, residues and fusion. These notes explain two steps in the formal proof. The latter explains how the [fractional Jacobi calculation](FractionalJacobi.md) can reuse previously checked ordinary intertwiners.

**Relation to the definitions.** The [library grading](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Core/VertexOperatorAlgebra.lean) already imposes CFT type. Classical strong rationality gives the required [Good](VOAProof/Classes.lean) properties. In particular regularity gives weak complements in admissible modules and ordinary structures on irreducibles, and holomorphicity gives exactly one ordinary simple class. For the opposite direction along paths there is a useful shortcut. Start with the classical lattice example. At each step §1 uses classical theory only of the **source**, and on the proposed target uses simplicity, its given conformal action and the selected eigenspaces. Thus the next vertex is itself classical by induction, transporting each next edge across the isomorphism. This avoids any general converse about weak versus graded complements. All ordinary objects needed as witnesses fit in the small universe by the finite-dimensional gradings.

The [start](VOAProof/Start.lean) uses the [orthogonal sum](VOAProof/Powers.lean) of the $E_8$ Cartan form. To identify it, identify orthonormal Heisenberg bases and match oscillator monomials at each lattice charge. The [empty word field](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Examples/LatticeGenVertex.lean) is the usual $E^-E^+e^\lambda z^{\lambda(0)}$. Its [cocycle commutator](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Foundations/LatticeCocycle.lean) is $(-1)^{(\lambda,\mu)}$, so a change of cocycle rescales charge lines (the symmetric ratio defines an abelian extension split on a free basis). Each additional oscillator of index $-i-1$ takes the normal product with the $i$th current derivative divided by $i!$. Thus the same map matches every field by induction and [YfullGen_word](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Examples/LatticeGenVOAInstance.lean). The vacuum and quadratic free-boson conformal vector match as well. Applying §§1–2 to the [checked winning path](VOAProof/CanonicalRoute.lean) now identifies its particular Leech and Moonshine representatives without a second comparison of lattice or twisted formulas.

**The specified rational group.** Put $R=$ `MonsterGriess.AutO`, preserving the product and form of the particular rational algebra in the project. Two unconditional LeanVOA v1.1 results suffice.

1. [griessConjAut_injective](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNMonsterActionConj.lean) embeds $R$ by complexification into the product-and-form group on the concrete Moonshine weight two. These are precisely $u_1v$ and the vacuum coefficient of $u_3v$. They transport under the conformal identification just established. A fixed nonzero normalization of the form has no effect.
2. [nonempty_autVnat_mulEquiv_liftable](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNSymmetryFinalAudit.lean) identifies the full VOA group with the [subgroup of $R$](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/MoonshineCFSG/MoonshineCFSG/MoonshineCNMonsterActionLift.lean) whose images extend to VOA automorphisms.

Höhn–Seysen, Theorem 2.16, gives surjectivity of precisely this restriction on the complex FLM theory. Thus the subgroup is all of $R$. This proves the desired isomorphism without having to show generation of $R$ by a particular list. Complexification alone would give only an inclusion.

**A shorter formal route to surjectivity.** The [one-class proof](QuietChecks/README.md#the-optimal-route-with-the-rational-monster) avoids the external restriction theorem. Start with the distinguished nonidentity involution of $R$. For each rational conjugate, transport its axis in weight two. The common positive form makes the axis modes adjoint in opposite degrees. The Ising sign construction gives a conformal involution for that axis. On weight two it is the same polynomial in axis multiplication as for the original axis, hence exactly the prescribed conjugate. This constructs the lift without lifting the conjugator. The liftable subgroup now contains the normal closure of one nonidentity element. Simplicity of $R$ gives surjectivity. The subgroup itself need never be shown normal.

**A stronger passage theorem.** The [alternative formal proof](QuietChecks/Passage.lean) separates the prime tests from the group comparison. Start at any nonquiet theory of charge 24, or at Moonshine itself. Subdivide the path and apply §§5–6 to every transition into a quiet theory. Every quiet stop is Moonshine. In particular all stops after the last departure from Leech on a successful three-copy walk are already Moonshine.

**Lean status.** Lean proves the [minimum](VOAProof/OptimalRoute.lean), [optimal destination](VOAProof/InversionUnique.lean), finiteness, the last nonquiet vertex and the [group at the optimal destination](QuietChecks/SharpFromAxes.lean). The separate argument for arbitrary detours in §§3–6 uses external theorems. The [final Lean theorem](QuietChecks/MonsterGoal.lean) handles arbitrary detours and identifies the group. Its [printed statement and axiom reports](QuietChecks/monster-verification.txt) have no remaining hypotheses. The [logarithmic application](QuietChecks/UseLogarithmic.lean) proves rationality of the fixed algebra. The [vacuum summand argument](VacuumSummand.md) and [group averaging](GaloisAxis.md) explain the reduction.

Given regularity, one ordinary correspondence supplies the [simple translates](SimpleOrbit.md). They give positivity and a generator sample. The [source row](SingleRow.md) then determines the whole table. [Vacuum fusion](VOAProof/VacuumRows.lean) and the [two endpoint calculation](FusionMatrix.md) reduce the modular input to the upstream fusion eigenvector theorem. The [residue proof](Residues.md) locates the reflecting weight. Finally, [subdivision supplies the second axis](QuietChecks/GoalFromSeries.lean) as soon as its diagonal sign is known. This is enough for reflection. No independent identification of a second vertical construction is necessary. The same ordinary tensor data suffice over the base and the rank-one lattice. Lean now verifies both ordinary applications using the same associator and braiding. The [eigenvector application](QuietChecks/UseRows.lean) has passed on the same family. The [joint checks](QuietChecks/README.md) give the exact hypotheses. The [finite arithmetic tests](Energy/prime_residues.py) check phase and index calculations only.

On the older direct formal routes, Leech recognition still needs the comparison of actual modules over the fixed algebra. For Moonshine the [two-lattice construction](Comparison.md) still needs compatible joint fields including mixed associativity. On the separate [group route](VOAProof/Bridge/WithGeneration.lean) the [final import](VOAProof/WithCFSG.lean) of the upstream generation proof is awaiting local verification. The one-class proof already suffices for the group. The [joint check](QuietChecks/Replay.md) applies that proof and cyclic regularity to the very same route definitions.

**Comparison of arguments.** One can alternatively keep the original moves intact, using the [finite Leech test](Energy/Return.md), the last enumeration in MS Theorem 6.9, [Carnahan, Theorem 4.5](https://arxiv.org/pdf/1707.02954#page=10) and monstrous moonshine for the Fricke weight. The prime argument removes these dependencies. In particular the proof of the detour assertion uses no list of Monster symmetries. The literature proof uses an external group theorem. The formal proof uses the one-class argument above. This explains a selection rule for a known group.

## Works cited

This list covers the illustrated and short papers. Links in the arguments point to the specific theorems, equations and pages used. Dates for arXiv entries give the year of the first posting. EMS denotes van Ekeren, Möller and Scheithauer.

* Abe, Toshiyuki, Geoffrey Buhl, and Chongying Dong (2002). [Rationality, Regularity, and C₂-cofiniteness](https://arxiv.org/abs/math/0204021). arXiv math/0204021.

* Abe, Toshiyuki, Chongying Dong, and Haisheng Li (2003). [Fusion rules for the vertex operator algebras M(1)⁺ and V<sub>L</sub>⁺](https://arxiv.org/abs/math/0310425). arXiv math/0310425.

* ATLAS of Finite Group Representations. [Monster group M](https://brauer.maths.qmul.ac.uk/Atlas/spor/M/). Group order and representations.

* Borcherds, Richard E. [What is the Monster?](https://math.berkeley.edu/~reb/papers/whatismonster/whatismonster.pdf). An introduction to McKay’s observation.

* Borcherds, Richard E. (1992). [Monstrous moonshine and monstrous Lie superalgebras](https://math.berkeley.edu/~reb/papers/monster/monster.pdf). Inventiones Mathematicae 109, 405–444.

* Carnahan, Scott (2017). [51 constructions of the Moonshine module](https://arxiv.org/abs/1707.02954). arXiv 1707.02954.

* Carnahan, Scott and Masahiko Miyamoto (2016). [Regularity of fixed-point vertex operator subalgebras](https://arxiv.org/abs/1603.05645). arXiv 1603.05645.

* Carnahan, Scott, Takahiro Komuro, and Satoru Urano (2017). [Characterizing Moonshine Functions by Vertex-Operator-Algebraic Conditions](https://arxiv.org/abs/1712.10160). arXiv 1712.10160.

* Chigira, Naoki, Ching Hung Lam, and Masahiko Miyamoto (2021). [Orbifold construction and Lorentzian construction of Leech lattice vertex operator algebra](https://arxiv.org/abs/2104.03098). arXiv 2104.03098.

* Conway, J. H. (1985). [A simple construction for the Fischer-Griess monster group](https://doi.org/10.1007/BF01388521). *Inventiones Mathematicae* **79**, 513–540.

* Creutzig, Thomas, Shashank Kanade, and Robert McRae (2017). [Tensor categories for vertex operator superalgebra extensions](https://arxiv.org/abs/1705.05017). arXiv 1705.05017.

* Diatlyk, Oleksandr, Conghuan Luo, Yifan Wang, and Quinten Weller (2023). [Gauging Non-Invertible Symmetries: Topological Interfaces and Generalized Orbifold Groupoid in 2d QFT](https://arxiv.org/abs/2311.17044). arXiv 2311.17044.

* Dong, Chongying and Geoffrey Mason (2002). [Holomorphic Vertex Operator Algebras of Small Central Charges](https://arxiv.org/abs/math/0203005). arXiv math/0203005.

* Dong, Chongying and Geoffrey Mason (2002). [Rational Vertex Operator Algebras and the Effective Central Charge](https://arxiv.org/abs/math/0201318). arXiv math/0201318.

* Dong, Chongying and Xingjun Lin (2013). [Unitary vertex operator algebras](https://arxiv.org/abs/1308.2361). arXiv 1308.2361.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1995). [Regularity of rational vertex operator algebras](https://arxiv.org/abs/q-alg/9508018). arXiv q-alg/9508018.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1995). [Simple currents and extensions of vertex operator algebras](https://arxiv.org/abs/q-alg/9504008). arXiv q-alg/9504008.

* Dong, Chongying, Haisheng Li, and Geoffrey Mason (1996). [Compact automorphism groups of vertex operator algebras](https://arxiv.org/abs/q-alg/9608009). arXiv q-alg/9608009.

* Frenkel, Igor, James Lepowsky, and Arne Meurman (1988). [Vertex Operator Algebras and the Monster](https://portal.research.lu.se/en/publications/vertex-operator-algebras-and-the-monster). Pure and Applied Mathematics **134**. Academic Press. Cited as FLM.

* Griess, Robert L., Jr. (1982). [The friendly giant](https://doi.org/10.1007/BF01389186). *Inventiones Mathematicae* **69**, 1–102.

* Guu, Jin-Cheng (2026). [Moonshine Conjecture Formalized](https://arxiv.org/abs/2611.27001). arXiv 2611.27001.

* Höhn, Gerald and Martin Seysen (2025). [The Order of the Monster Finite Simple Group](https://arxiv.org/abs/2508.01037). arXiv 2508.01037.

* Höhn, Gerald and Sven Möller (2023). [Classification of Self-Dual Vertex Operator Superalgebras of Central Charge at Most 24](https://arxiv.org/abs/2303.17190). arXiv 2303.17190.

* Huang, Yi-Zhi (2004). [Vertex operator algebras and the Verlinde conjecture](https://arxiv.org/abs/math/0406291). arXiv math/0406291.

* Huang, Yi-Zhi, James Lepowsky, and Lin Zhang (2010). [Logarithmic tensor category theory, II: Logarithmic formal calculus and properties of logarithmic intertwining operators](https://arxiv.org/abs/1012.4196). arXiv 1012.4196.

* Lam, Ching Hung and Hiroshi Yamauchi (2006). [On the structure of framed vertex operator algebras and their pointwise frame stabilizers](https://arxiv.org/abs/math/0605176). arXiv math/0605176.

* Lin, Ying-Hsuan and Shu-Heng Shao (2019). [Duality Defect of the Monster CFT](https://arxiv.org/abs/1911.00042). arXiv 1911.00042.

* McRae, Robert (2019). [Twisted modules and G-equivariantization in logarithmic conformal field theory](https://arxiv.org/abs/1910.13226). arXiv 1910.13226.

* McRae, Robert (2021). [On rationality for C₂-cofinite vertex operator algebras](https://arxiv.org/abs/2108.01898). arXiv 2108.01898.

* Miyamoto, Masahiko (1996). [Griess algebras and conformal vectors in vertex operator algebras](https://doi.org/10.1006/jabr.1996.0023). *Journal of Algebra* **179**, 523–548.

* Miyamoto, Masahiko (2013). [C₂-cofiniteness of cyclic-orbifold models](https://arxiv.org/abs/1306.5031). arXiv 1306.5031.

* Möller, Sven and Brandon C. Rayhaun (2024). [Equivalence Relations on Vertex Operator Algebras, II: Witt Equivalence and Orbifolds](https://arxiv.org/abs/2410.18166). arXiv 2410.18166.

* Möller, Sven and Nils R. Scheithauer (2019). [Dimension Formulae and Generalised Deep Holes of the Leech Lattice Vertex Operator Algebra](https://arxiv.org/abs/1910.04947). arXiv 1910.04947.

* Mongardi, Giovanni (2011). [On symplectic automorphisms of hyperkähler fourfolds of K3<sup>\[2\]</sup> type](https://arxiv.org/abs/1112.5073). arXiv 1112.5073.

* National Institute of Standards and Technology. [Trigonometric series and products](https://dlmf.nist.gov/23.8#E1). *Digital Library of Mathematical Functions*, §23.8, especially equation 23.8.1.

* Niemeier, Hans-Volker (1973). [Definite quadratische Formen der Dimension 24 und Diskriminante 1](https://doi.org/10.1016/0022-314X%2873%2990068-1). *Journal of Number Theory* **5**, 142–178.

* Paquette, Natalie M., Daniel Persson, and Roberto Volpato (2017). [BPS Algebras, Genus Zero, and the Heterotic Monster](https://arxiv.org/abs/1701.05169). arXiv 1701.05169.

* Popov, Fedor K. and Leonardo Rastelli (2026). [Vertex Operator Algebras in Lean: a formal library and its companion book](https://arxiv.org/abs/2611.06616). arXiv 2611.06616.

* Reeder, Mark (2021). [Thomae's function on a Lie group](https://arxiv.org/abs/2108.00235). arXiv 2108.00235.

* van Ekeren, Jethro, Sven Möller, and Nils R. Scheithauer (2015). [Construction and Classification of Holomorphic Vertex Operator Algebras](https://arxiv.org/abs/1507.08142). arXiv 1507.08142.

### Formal sources

* AxiomMath and contributors. [CFSG](https://github.com/AxiomMath/CFSG/tree/5437cdc31389dd9aeaa5c2a9465a4e164f8dea33). The group argument uses the rational Griess algebra and its automorphisms at this revision.
* Popov, Fedor K., Leonardo Rastelli, and contributors. [LeanVOA, version 1.1](https://github.com/Fedor-Popov/Lean_VOA/tree/faedf8eb9e3fe275d3ac09e645aac694e496e965). The paper links individual declarations in this library.
* [The route to the Monster, proof release](https://github.com/MaraAlexeev/monster-route-lean/releases/tag/lean-proof-v1) (2026). The [replay guide](https://github.com/MaraAlexeev/monster-route-lean/blob/lean-proof-v1/QuietChecks/Replay.md) identifies the toolchain, dependencies and verification procedure.

### Licenses

The original text and illustrations of *The route to the Monster* are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Credit Mara Alexeev and the project contributors, link to the source and license, and identify changes. The original Lean proofs and software, including the interactive reader, use the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). Third-party material retains its own terms. See [licensing and attribution](LICENSING.md).
