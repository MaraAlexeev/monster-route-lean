# Prime steps and one reflection

*Private proof for review, 8 December 2026. This replaces the detour argument in [PaperProof](PaperProof.md) at a672b67. Use its §§1–2 for the definitions, cyclic dictionary and minimum.*

**Claim.** At central charge 24 every successful path from three copies ends at Moonshine. We prove this without using monstrous moonshine, any enumeration of Leech automorphisms, or any prior information about the group of the quiet theory. The full group theorem is needed separately to name the group and gives finiteness. Compare [Möller–Rayhaun, Remark 5.18](https://arxiv.org/pdf/2410.18166#page=45) for the conclusion by a different route.

Write **EMS** for [van Ekeren, Möller and Scheithauer](https://arxiv.org/pdf/1507.08142), using their labeling convention. Every move has fixed algebra $U$, positive nonvacuum simples $W_{ij}$, fusion by addition in $(\mathbb Z/n)^2$ and weight residues $ij/n$. The source is the vertical axis and the target the horizontal axis.

### 1. Subdivide a move

For any isotropic subgroup $H$ write $E(H)$ for the extension on that support. We use EMS Theorem 4.2 including the last lines of its proof. This extension is strongly rational and its simple modules restrict to the sums over the cosets in $H^\perp/H$. In particular its nonvacuum simples are positive. It is holomorphic if $H=H^\perp$.

The product is unique over $U$ on **any** such subgroup. The scalar cocycle argument of PaperProof §1 still applies. Skew symmetry makes the cocycle symmetric, hence its central extension abelian. Lift generators of the cyclic direct factors, rescaling each to have the required order. In particular the subextension on a shared subgroup can always be identified over $U$.

For $d\mid n$ put
$$H_d=\langle(d,0),(0,n/d)\rangle.$$
Each equals its orthogonal complement and has size $n$. They run from the source $H_n$ to the target $H_1$. If $e=d/p$ for a prime $p\mid d$, the intersection $K=H_d\cap H_e$ has index $p$ on each side.

**Neighbor lemma.** The passage $E(H_d)\to E(H_e)$ is a legal move of order $p$, for the character with kernel $K$. The reverse holds too.

Indeed $F=E(K)$ is exactly the fixed algebra. On either side the $p$ coset sums are simple, inequivalent $F$-modules by the coset formula. To see the match even without choosing module actions, restrict each sum to $U$. Every nonzero $F$-submodule contains one constituent and multiplication by the $K$ summands reaches all the rest. The two sets of modules intersect only at $F$.

Apply EMS §5 (Theorems 5.1, 5.2, 5.13 and 5.16) to the order-$p$ action on the first holomorphic theory. Initially allow type $t$. The first set of modules is the untwisted row. The second set contains an integral module off that row. Its weight residue has the form
$$ij/p+i^2t/p^2\bmod 1,\qquad p\nmid i.$$
Integrality forces $p\mid t$, including at two. In the resulting split labeling the integral points are exactly the two axes. Thus the second set is exactly the orbifold axis. Positivity holds as above. Uniqueness of multiplication finishes the identification. For $d=n$ the kernel on the source is the fixed algebra of the order-$p$ subgroup of the original cyclic action.

Consequently we may subdivide every move into prime moves. This can increase length and is used only for the detour question. Now apply the last-nonquiet argument to the **subdivided** path. It suffices to recognize quiet successors of Leech by a prime move and prove that any prime move between quiet theories preserves the isomorphism class.

### 2. The mirror interchanges both labels

Suppose $U_1=0$ and the generator twist has lowest weight $1-1/n$. The source itself may have currents. We claim that one conformal automorphism of $U$ transports **every** $W_{ab}$ to $W_{ba}$. In particular $E(H_d)\cong E(H_{n/d})$ for every divisor.

Tensor $U$ with the rank-one lattice VOA of squared generator length $2n$. Write a simple module as $(i,j,p)$, where $W_{ij}$ is its first factor and $p\bmod 2n$ its lattice label. Its weight residue is
$$Q(i,j,p)=ij/n+p^2/(4n).$$
The lattice current $H$ measures **integer** charge by $H_0$. In the last factor each charge congruent to $p$ has one Heisenberg highest line.

We check the extension hypotheses. Both factors are strongly rational with positive nonvacuum simples. For the lattice this follows from its dual cosets and [Dong–Li–Mason, Theorem 3.16](https://arxiv.org/pdf/q-alg/9508018) with [Abe–Buhl–Dong, Theorem 4.5](https://arxiv.org/pdf/math/0204021). Regularity passes to the product by decomposing first for one factor and then the other. The multiplicity spaces carry weak modules by commuting actions and truncation. Thus simples are tensors. Forms tensor and the $C_2$ quotient is a quotient of the tensor of the finite quotients. Fusion adds labels by §1, lattice fusion and [Abe–Dong–Li, Theorem 2.10](https://arxiv.org/pdf/math/0310425#page=7) (factor multiplicities at most one).

Put $A=(1,-1,2)$ and $B=(1,0,1)$. Then $Q(A)=0$ and $Q(A+B)-Q(A)-Q(B)=0$. By [EMS, Theorem 4.2 **and the coset formula at the end of its proof**](https://arxiv.org/pdf/1507.08142#page=11), the subgroup $\langle A\rangle$ gives a simple self-dual conformal extension $E$, and each coset $iB+\langle A\rangle$ gives an ordinary $E$-module $M_i$ with exactly those summands. The subgroup has order $n$ and acts freely by addition. Orthogonality suffices for the modules.

The charge-zero highest space of $E$ is exactly $U$, since $2j=0\bmod 2n$ forces $j=0\bmod n$. Its neutral currents therefore span just $\mathbb C H$. A twisted ground vector belongs to $W_{1,-1}$ by its weight. With lattice charge two it gives a current $e$ in summand $A$, since the lattice adds $1/n$. The nondegenerate invariant form supplies an opposite current $f$ pairing nontrivially with it (zero modes are skew and grades pair only with themselves). Invariance gives $([e,f],H)=2(e,f)\ne0$. Hence we can normalize $[e,f]=H$. Together with $[H,e]=2e$ and $[H,f]=-2f$ this gives the reflection

$$w=\exp(e_0)\exp(-f_0)\exp(e_0),\qquad wH=-H.$$

On $E$ this is a conformal automorphism. On each $M_i$ the same exponentials implement it by the zero-mode commutator formula on finite grades. Thus $w$ preserves the neutral highest subalgebra of $E$, acting there by some conformal automorphism $\alpha$ of $U$ (subtract the invariant lattice conformal vector from the total one).

Take integer representatives $a,b$ and put $i=a+b$. In $M_i$ the summand $iB+jA$ has charges congruent to $i+2j$ modulo $2n$. At exact charge $a-b$ this forces $j=-b\bmod n$, and at $b-a$ it forces $j=-a\bmod n$. Each highest space (killed by the positive $H$ modes) retains exactly the indicated $U$-factor. The reflection interchanges them through the **same** $\alpha$ on $U$. This proves the claim by uniqueness, including for even $n$. This is the reflection of [Paquette–Persson–Volpato, §7](https://arxiv.org/pdf/1701.05169#page=15), with exact charges and the induced base action made explicit.

### 3. Prime moves out of Leech

Order two was settled in the minimum proof. Suppose $p$ is odd and the destination is quiet. The lattice action of the generator $g$ is fixed-point-free of order $p$. Up to conjugation take a sign lift commuting with lattice inversion $s$. Indeed use the standard bimultiplicative lattice cocycle with diagonal $(-1)^{(\lambda,\lambda)/2}$. Its ratio under the isometry is symmetric with trivial diagonal. In basis coordinates it is the coboundary of a quadratic sign (multiply the off-diagonal signs to powers $x_i x_j$ for $i<j$), unchanged under negation. This gives the commuting lift and the torus argument of PaperProof identifies all lifts.

Use $t=sg$ of order $2p$. Rationality of the lattice matrix makes the eigenangles of $g$ the nonzero fractions $j/p$ with equal multiplicity $24/(p-1)$. Those of $t$ are shifted by $1/2$, hence all have exact denominator $2p$. Every nonidentity power acts without fixed vectors. Its twist has positive weight by the fixed-point-free lattice oscillator formula (see [MS, §§2–3 and proof of Theorem 6.9](https://arxiv.org/pdf/1910.04947)). Namely sum $f(x)/4$ over eigenangles, where $f(x)=\{x\}(1-\{x\})$. Summation gives $h_g=(p+1)/p$. Doubling permutes the angles of $g$, and
$$f(x+1/2)=1/4+f(2x)/2-f(x).$$
Thus $h_t=(3-h_g)/2=1-1/(2p)$. This checks type zero and the mirror hypothesis, and the fixed algebra of $t$ is quiet.

In the grid for $t$, the neighbor lemma identifies $E(H_2)$ with the order-$p$ orbifold by $\langle g\rangle$ and $E(H_p)$ with the inversion orbifold. The choice of generator of a prime subgroup is immaterial since there is only one other integral axis over its fixed algebra. The mirror interchanges these two extensions. The destination is therefore Moonshine. The auxiliary product with inversion is the idea of the parallel odd-order argument.

### 4. Prime moves between quiet theories

We give the calculation since it is the part that removes all use of Moonshine traces. Write $p$ for the prime, $\zeta=e^{2\pi i/p}$ and $q=e^{2\pi i\tau}$. Put
$$T_{ab}=\sum_j\zeta^{bj}\,\mathrm{tr}_{W_{aj}}q^{L_0-1}.$$
Under $S,T$ the functions transform by the right action on $(a,b)$. This follows by finite Fourier inversion from EMS Theorem 5.13 at type zero and the weight residues (central charge 24). Explicitly the permutations are $(b,-a)$ and $(a,b+a)$. All constant coefficients vanish. Indeed a weight-one state must lie on an axis since $p$ is prime, and both axes are quiet.

For each unit $r\bmod p$ form
$$
D_r(\tau)=\sum_{(a,b)\ne(0,0)}
 T_{ab}(\tau)\,P\!\left(\frac{r(a\tau+b)}p,\tau\right),
\qquad P(z,\tau)=\frac{\wp(z;\mathbb Z+\mathbb Z\tau)}{(2\pi i)^2}.
$$
The torsion values transform by the **same** permutations with weight two, by lattice scaling. Thus $D_r$ has weight two for the full modular group. It is holomorphic in the upper half-plane since the torsion points are nonzero and the traces are holomorphic. It is meromorphic at infinity. Its constant term vanishes by residues on $X(1)$ applied to $D_r\,d\tau$ (invariance gives regular descent even at elliptic points). Compare the weight-two pairing in [Möller–Scheithauer, Proposition 5.1](https://arxiv.org/pdf/1910.04947).

Here is the entire constant-term calculation. With $x=e^{2\pi iz}$ use the [Fourier expansion](https://dlmf.nist.gov/23.8), equivalently obtained by summing the defining series over horizontal translates,
$$
P=\frac1{12}+\frac{x}{(1-x)^2}
 +\sum_{m,d\ge1}d\,q^{md}(x^d+x^{-d}-2).
$$

* At $a=0$ each trace begins with $q^{-1}$ and has zero constant. The contribution summed over $b\ne0$ is $\sum(\zeta^{rb}+\zeta^{-rb}-2)=-2p$.
* At $a\ne0$ write $m(a,k)$ for the dimension of twist weight $1-k/p$, $1\le k<p$. Positivity makes these the only possible poles. The trace coefficient there is $m(a,k)\zeta^{-bk/a}$ by the weight residue, with division modulo $p$.
* Choose $1\le u<p$ representing $ra$ and set $x=q^{u/p}\zeta^{rb}$. Below exponent one the two positive-power series of interest are $\sum_{d>0}d x^d$ and $\sum_{d>0}d(q/x)^d$. They contribute at $k/p$ precisely when $d\mid k$ and $\pm dra=k\bmod p$, respectively. Indeed $k/d$ then equals $u$ or $p-u$ as an integer. In either case the phase cancels the trace phase, giving a factor $p$ from summing over $b$.

The signs give equal totals by contragredience $m(-a,k)=m(a,k)$. At two both terms still occur. Dividing the zero constant term by $2p$ yields, **for every unit $r$**,
$$
\boxed{\displaystyle
\sum_{a\ne0}\sum_{1\le k<p}
 \sum_{\substack{d\mid k\\dra\equiv k\bmod p}}
 d\,m(a,k)=1.}
$$
Fix $a$ and take $r=a^{-1}$. The term $d=k$ gives $k\,m(a,k)\le1$, so every $k>1$ disappears. With only $k=1$ left the equation says $m(a,1)=1$. In particular the generator twist has lowest weight $1-1/p$. The mirror interchanges the two axes, proving the prime quiet claim. Following the quiet tail finishes the proof.

### Dependencies and tests

This argument uses cyclic orbifold and extension theory, ordinary lattice theory, the low-charge theorem and elementary modular analysis. It also proves that even for a hypothetical different quiet theory at charge 24, a prime move to another quiet theory returns its own isomorphism class. No rationality of twining coefficients was used. The group identification and the code comparison remain as in PaperProof §4.

Averaging in $r$ too soon would only give a divisor-sum constraint and lose the bound for each $a$. Applying the calculation directly at composite order would allow off-axis integral labels. Factoring first avoids both problems. Subdivision and reflection here are paper arguments. The existing Lean proof of the minimum remains intact. The first additional inputs for this route are the isotropic extension and restriction theorem, the exact split-grid modular law and the torsion pairing. No new Lean check is claimed.
