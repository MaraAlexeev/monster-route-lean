# How little does it take to reach the Monster?

*In memory of John Horton Conway. Private proof for review, 8 December 2026.*

A vector of weight one often gives a continuous motion. We ask how cheaply one can reach a theory with only finitely many symmetries. The decisive constraint is on the **last loss of weight one**. It forces the route through a particular lattice. A separate argument shows why even a long series of further moves cannot change the answer.

### Statement

Start at the complex lattice VOA $V_{E_8^m}$, with $m>0$ orthogonal copies. Use the [cyclic moves](VOAProof/Orbifolds.lean) specified below, allowing any finite path including repetitions and the empty path. Compare VOAs by conformal isomorphism. Success means that the **full** conformal automorphism group is finite.

**Minimum.** Minimize $m$, then length, then compare the lists of exact orders componentwise. There is a least list. The minima are attained together by

$$
V_{E_8^3}\ \xrightarrow{30}\ V_\Lambda\ \xrightarrow{2}\ V^\natural .
$$

Every minimizing path has these same three vertices up to isomorphism. Its final group is the Monster.

**Detours.** At $m=3$ every successful path has that same destination, even without either cost restriction. This concerns the reachable component. It requires no uniqueness theorem for arbitrary holomorphic theories with the Moonshine character. Compare [Möller–Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166). The extremal question was designed with the classical construction in view.

### 1. Which moves count?

Use simple, self-contragredient, rational, $C_2$-cofinite holomorphic VOAs of CFT type. Fix a symmetry $s$ of order $n>1$ on the source $V$. Put $U=V^s$. The target $Y$ contains $U$ conformally as the fixed algebra of another order-$n$ symmetry. Its eigenspaces $Y_i$ are numbered by powers of one primitive root. Each $Y_i$ for $0<i<n$ must realize a specified summand of an irreducible twist by the corresponding power. Each whole twist has positive lowest weight and weights in $\frac1n\mathbb Z$. For a generator take the entire integral part. For other powers take the entire fixed space of a normalized lift, as detailed below.

**Comparison lemma.** From a classical source these rules give exactly the ordinary positive type-zero cyclic orbifold, up to isomorphism and with the same order.

Use [van Ekeren–Möller–Scheithauer (EMS), §§2, 5, especially Theorems 5.1, 5.2, 5.13, 5.16 and the discussion after 5.16](https://arxiv.org/pdf/1507.08142). Numbering throughout refers to the linked versions. In their convention let $g=s^{-1}$, where $s$ is the generator in the code. Indeed a field of $s^i$-eigenvalue $e(r)$ has indices in $r+\mathbb Z$ in the library, with $e(t)=\exp(2\pi it)$. In EMS this is a $g^i$-twist. Writing indices with denominator $n$ merely inserts zeros for powers of smaller order. The support, fractional Jacobi identity on the support coset, truncation and finite lower-bounded weight grading are the ordinary twisted module conditions. Each twist is unique. The generator grid is type zero. Positivity for nonidentity powers and CFT type for the ordinary nontrivial eigenspaces give exactly the required positivity over $U$.

Thus $U$ is strongly rational with irreducibles $W_{ij}$, $i,j\bmod n$. Fusion adds labels with multiplicity one. The $i$th twist splits by eigenvalue $e(j/n)$ for a lift of $g$, with weight residue $ij/n$. The two extensions are

$$V=\bigoplus_j W_{0j},\qquad O=\bigoplus_i W_{i0}.$$

Both axes are self-orthogonal maximal isotropic subgroups. EMS gives the holomorphic product on $O$. Conversely these formulas give the witnesses required for a move. The inverse lift $r$ implements $s$, has $r^n=1$, and on $W_{ij}$ satisfies $r^i=e(-ij/n)=e(-L_0)$. Its invariants are precisely $W_{i0}$, the whole integral part if $i$ is a unit. Every twist lies on the grid. The grading character of $O$ has exact order $n$. Projection onto its $i$th space followed by inclusion in the twist supplies the equivariant map of the definition.

Why must an arbitrary permitted $Y$ be $O$? That map identifies $Y_i$ with its range, since it kills the other eigenspaces and is injective on $Y_i$. Each range is simple over $U$. For a non-generator any competing lift differs by a scalar by Schur's lemma, so still selects one eigenspace. In particular $Y_1\simeq W_{10}$. In any simple VOA $Y(a,x)b\ne0$ for nonzero $a,b$. Indeed the annihilator of $b$ in the first slot is stable under every mode by weak associativity and cannot contain the vacuum. Thus multiplication by $Y_1$ and the fusion rule force $Y_i\simeq W_{i0}$ in succession.

**Cyclic uniqueness.** After matching the modules over the common base, the two products on every pair differ by nonzero scalars $c_{ij}$, normalized on the axes by the base action and skew symmetry. Weak associativity on three nonzero homogeneous inputs gives $c_{ij}c_{i+j,k}=c_{jk}c_{i,j+k}$. The iterate is nonzero by applying the annihilator observation twice, and multiplication by the clearing polynomial is injective. In the resulting central extension of the cyclic group by $\mathbb C^\times$, rescale a lift of the generator to have $n$th power one. The splitting gives the desired rescaling of all summands. This also works after transport by an automorphism of the base. In particular no common choice of phases for competing powers was assumed.

### 2. The minimum

Central charge stays $8m$, since both inclusions preserve the conformal vector. Call a theory *quiet* if its weight-one Lie algebra vanishes. By [Dong–Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005), at charges 8 and 16 every competitor is a lattice theory. At 24 every nonquiet one is Leech or has nonzero semisimple Lie algebra. Lattice characters give an infinite torus. In the semisimple case some current zero mode acts nontrivially by the adjoint action. It is a conformal derivation and exponentiates on each finite grade, giving infinitely many automorphisms. Thus $m\ge3$, and success at three requires quiet.

A nonzero complex semisimple Lie algebra always has a nonzero vector fixed by an automorphism. Here is a quick proof including permutations. On the flag variety the inner part acts trivially on cohomology by connectedness. The diagram part permutes the Schubert classes and fixes the unit. All degrees are even, so Lefschetz gives an invariant Borel. On its abelianization the automorphism permutes the simple coroots, hence has eigenvalue one, which is also an eigenvalue upstairs. Since fixed currents survive each move, the last nonquiet vertex must therefore be Leech. The start is semisimple, so at least two moves are needed.

In two moves the middle is now forced. Write $N$ for the first order. The fixed Lie algebra embeds in the abelian Leech currents. On a cycle of $d$ simple factors, fixed vectors are determined by the fixed algebra of the return automorphism of one $E_8$. This automorphism is inner (no diagram symmetry), has order dividing $N/d$, and is conjugate into a torus. It fixes no root space, since opposite fixed roots would give a nonabelian subalgebra. Represent it by a point $x$ of the closed fundamental affine alcove. Every wall value $\alpha_j(x)$ and $1-\theta(x)$ for the highest root $\theta$ is strictly positive by regularity and is a multiple of $d/N$. Their sum weighted by the highest-root marks and the affine mark one is one. Those marks sum to $30$. Hence $N\ge30d$. The second order is at least two by definition.

For equality use the Weyl shift $\exp(2\pi i u_0)$ with $u=(\rho,\rho,\rho)/30$ and $\rho$ the Weyl vector. The source is positive even unimodular of rank 24, with semisimple currents $E_{8,1}^3$, lacing one and dual Coxeter numbers 30. These are precisely the semisimple hypotheses of the **surjectivity construction** in [Möller–Scheithauer (MS), proof of Theorem 6.6](https://arxiv.org/pdf/1910.04947#page=34). It gives positivity, type zero and Leech as the orbifold. Indeed their bound is at most 24 currents and the Cartan of dimension 24 survives. The order is exactly 30 since $\rho$ is integral and a simple root detects the full order.

For a Leech exit to quiet, the lattice projection $\sigma$ fixes no current. All lifts are conjugate, since the kernel is the character torus and $1-\sigma$ is surjective on that torus (MS §3, Proposition 3.2). The lift has the lattice order $n$. To see this, multiply lifts of $\lambda,\sigma\lambda,\ldots,\sigma^{n-1}\lambda$ in the twisted group algebra, choosing successive factors by applying the VOA lift. The product is scalar since the orbit sum vanishes. Cycling the first factor past the rest has sign $(-1)^{(\lambda,-\lambda)}=1$. Applying the lift to the product therefore shows that its $n$th power fixes each charge, and it already fixes the oscillators.

For order two this forces inversion. Its twisted vacuum has weight $24/16=3/2$ with half-integral increments, so positivity and type zero hold. The extension of $V_\Lambda^+$ by the integral twisted part is exactly the Frenkel–Lepowsky–Meurman construction $V^\natural$ by cyclic uniqueness. It is quiet. The full group theorem for this complex VOA gives the Monster, in particular finite. See [Höhn–Seysen, Theorems 2.16 and 5.7](https://arxiv.org/pdf/2508.01037). Restriction to weight two respects both the product and its form, read from the vacuum coefficient. Thus the theorem identifies the entire conformal group required here. This proves attainment, simultaneous minimality and uniqueness of the optimal destination.


### 3. Detours

It suffices to identify quiet successors of Leech and of Moonshine. Indeed, start just after the last nonquiet vertex and induct. We use two different arguments.

**Leaving Leech.** The generator twist must have lowest weight $h>1$. Here is the detail needed before applying any classification. Every fixed-point-free Leech isometry of order $n$ has a primitive eigenvalue, hence all primitive eigenvalues by rationality. Thus there is a twisted Heisenberg creator of energy $1/n$. Its powers on a nonzero ground vector never vanish, since the opposite annihilator kills that vector and has nonzero scalar commutator with the creator. If $h\le1$, applying it $n(1-h)$ times gives weight one. This is an integer number of applications and the result survives in the generator sector, impossible.

For completeness the [finite eigenvalue lemma](Energy/Return.md) has a short reproducible proof. List multisets of cyclotomic orders $d>1$ of total totient 24 ($d\le2\cdot24^2$). Discard those containing their lcm. For signed divisor powers $b=\pm\sigma^k$, test that the shell average of $t(t-1)(t-2)(t-4)$, $t=(x,bx)$, is nonnegative, since $t\in\{0,\pm1,\pm2,\pm4\}$ at norm four. Compute by spherical integration since the shell is an 11-design. Of 36,204 lists, 2,256 contain their period and 33,937 fail this test. The remaining eleven lack order four. Then $\sigma^2$ negates no line representative and fixes exactly the vectors negated by $\sigma$. Thus the shell sums of $t(t^2-1)(t^2-4)$ for $\sigma,\sigma^2$ must cancel. None does, again by spherical integration (degree ten in $x$). [Exact arithmetic](Energy/returns.py) and [formal proof](VOAProof/ReturnCriterion.lean) are available.

Now apply the **last enumeration in the proof** of [MS, Theorem 6.9 and Table 5](https://arxiv.org/pdf/1910.04947#page=42). Among all fixed-point-free lattice projections, the ones with twisted weight strictly above one and type zero give exactly the 38 algebraic classes in that table. Every listed orbifold is Moonshine by [Carnahan, Theorem 4.5 and appendix](https://arxiv.org/pdf/1707.02954#page=10). This invocation uses only the anomaly-free list. We have checked all three tests independently of extremality in the sense of MS. Conjugation transports the construction. Replacing a generator by a unit power $a$ also preserves the answer, since its integral twist is $W_{a0}$, generating the same fusion subgroup, and cyclic uniqueness applies.

**Leaving Moonshine.** Let $g$ be the EMS generator. If it is non-Fricke, Carnahan's same theorem gives Leech, inconsistent with quiet. For Fricke $g$, put $T_g(\tau)=\mathrm{tr}_{V^\natural}gq^{L_0-1}$. By monstrous moonshine in the notation of [Carnahan, §4](https://arxiv.org/pdf/1707.02954#page=9), $T_g(-1/(nb\tau))=\pm T_g(\tau)$ for a positive integer $b$. By the twisted trace transformation in EMS §5, $T_g(-1/\tau)$ is a nonzero scalar times the character of the generator twist. Comparing leading powers with $T_g(\tau/(nb))$ gives $h-1=-1/(nb)$. The grid forces $b=1$.

**Reflection lemma.** For a quiet source with a positive type-zero move and $h=1-1/n$, the target is isomorphic to the source. We spell out the extension step in the spirit of [Paquette–Persson–Volpato, Theorem 1 and §7](https://arxiv.org/pdf/1701.05169). Two positive lattice directions suffice.

Put $m=4n-1$. Tensor $U$ with two rank-one lattice VOAs of squared generator lengths $2n,2nm$. For length squared $2d$, module labels are momenta $p\bmod 2d$ with quadratic form $p^2/(4d)$. Each **exact** momentum has one Heisenberg highest line. Use the subgroup of simple modules which is the image, for integers $a,b$, of

$$
(a,b)\longmapsto (W_{ab},\,a-b,\,m(a+b)).
$$

It is isotropic, since
$$
\frac{ab}{n}+\frac{(a-b)^2+m(a+b)^2}{4n}=(a+b)^2.
$$

Take one copy per distinct image. [EMS, Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=11) gives a simple self-dual conformal extension $E$. Here are the hypotheses. All three factors are strongly rational with positive nonvacuum simples, by §1 and positive lattice theory. This passes to the tensor product. Indeed regularity gives successive isotypic decompositions for the commuting factors, with the other modes acting on multiplicity spaces (weak modules by restriction and truncation). Thus the simples are tensors and complete reducibility persists. Forms tensor and the $C_2$ quotient is a quotient of the tensor of the finite quotients. Fusion is the product by [Abe–Dong–Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7), since the factor fusion spaces have dimension at most one. No maximality is required.

Write $H,K$ for the two lattice generators as currents, whose zero modes measure integer momenta. At exact momenta $(a-b,m(a+b))$ the joint highest subspace for positive oscillator modes is $W_{ab}$ as a $U$-module. Indeed equal residue pairs determine both $a-b$ and $a+b$ modulo $2n$, hence $a,b$ modulo $n$. In particular at $(0,0)$ this space is exactly the embedded $U$.

A twisted ground vector belongs to $W_{1,-1}$ by its weight. With momentum $(2,0)$ it gives a current $e$ of $E$, since the lattice adds $1/n$. The nondegenerate invariant form supplies an opposite current $f$ pairing nontrivially with it (zero modes are skew and grades pair only with themselves). The neutral weight-one space is exactly the span of $H,K$ because $U_1=0$. Invariance and orthogonality of the two axes therefore give $[e,f]$ a nonzero multiple of $H$ and no $K$ component. Rescale $f$ to obtain $[e,f]=H$. As $[H,e]=2e$ and $[H,f]=-2f$, the conformal automorphism

$$w=\exp(e_0)\exp(-f_0)\exp(e_0)$$

negates $H$ and fixes $K$. These exponentials act on finite weight spaces. Consequently $w$ preserves the neutral highest subalgebra and acts there by some conformal automorphism $\alpha$ of $U$ (its conformal vector is the total one minus the two fixed quadratic conformal vectors). It takes every highest space above to the one for $(b,a)$, intertwining the base action through $\alpha$. In particular it matches $W_{i0}$ with $W_{0i}$ for all $i$. Cyclic uniqueness identifies the two VOAs. This argument needs neither entire extension to sit inside $E$ as a subalgebra. It finishes the induction and the detour proof.

### 4. Scope and verification

**Paper inputs.** Both results above use the cited theorems, including the finite Moonshine identifications in Carnahan. No global Moonshine uniqueness conjecture or additional multiplication hypothesis enters. The answer explains a selection rule for a known group. The group theorem and monstrous moonshine are external mathematics, so this is no independent construction of the Monster from first principles.

**Relation to the definitions.** The [library grading](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Core/VertexOperatorAlgebra.lean) already imposes CFT type. Classical strong rationality gives the required [Good](VOAProof/Classes.lean) properties. In particular regularity gives weak complements in admissible modules and ordinary structures on irreducibles, and holomorphicity gives exactly one ordinary simple class. For the opposite direction along paths there is a useful shortcut. Start with the classical lattice example. At each step §1 uses classical theory only of the **source**, and on the proposed target uses simplicity, its given conformal action and the selected eigenspaces. Thus the next vertex is itself classical by induction. This avoids any general converse about weak versus graded complements. All ordinary objects needed as witnesses fit in the small universe by the finite-dimensional gradings.

For matching particular code representatives one can even use the [checked winning path](VOAProof/CanonicalRoute.lean). Starting with the standard lattice theory, the forced middle and order-two conclusion identify both following representatives. This avoids matching formulas for an independently normalized Moonshine multiplication. The usual lattice convention change rescales the charge lines, since cocycles with the same commutator differ by a symmetric cocycle, whose extension splits on a free lattice.

**Where the internal proofs stop.** The [minimum](VOAProof/OptimalRoute.lean), [optimal destination](VOAProof/InversionUnique.lean), finiteness and the last nonquiet vertex are proved in Lean. This paper has no machine translation of the full detour proof. In particular:

* For Leech, the energy and lattice tests alone do not identify the actual orbifold modules with Moonshine. The first missing recognition input is the comparison over the fixed algebra with the ordinary eigenspace on a Moonshine model. The paper uses the MS and Carnahan list instead.
* For Moonshine, the graded sum and its first products do not yet give the joint VOA fields needed for the reflection. The first missing existence input on this route is the compatible extension product (including mixed associativity). EMS 4.2 supplies the whole extension on paper.
* For the specific rational group in [WithCFSG](VOAProof/WithCFSG.lean), the separate [formal comparison](VOAProof/Bridge/WithGeneration.lean) needs generation of the rational Griess group. The upstream bridge supplies a declaration for it. Local verification of that import is pending. The complex full group theorem used above alone does not identify an arbitrary rational form.

These are distinct checks. No verification of a new complete Lean endpoint or independent reproduction of the published classifications is claimed.
