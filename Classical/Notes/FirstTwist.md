# The first current-free twist

[Overview](../ThreeIsingSigns.md) · [Example at the threshold](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) · [The three signs](ThreeSignProof.md)

**Classical proof proposal · 12 December 2026.** AI-generated, for independent review. No priority claim. This argument starts with one involution. There is no chosen central charge, lattice, Ising decomposition or assumption that all the energy comes from currents.

## The problem

Let $V$ be a strongly rational, holomorphic, unitary bosonic vertex operator algebra of CFT type with nonzero current space $H=V_1$. Take a unitary involution $g$ of type zero, with positive twisted lowest weight, and the standard cyclic orbifold

$$
W=V^g\oplus V(g)_{\mathbb Z}.
$$

Require $W_1=0$. Record

$$
h=\min\operatorname{wt}V(g),\qquad r=\dim H,\qquad N=\dim V(g)_h .
$$

The last number counts states **before** retaining integral weights. We ask for the least possible $h$, then the largest possible $r$ at that $h$, then the largest $N$ at that pair. This is an explicit choice of optimization. Its physical necessity is open.

**Proposed theorem.** The successive optima are $3/2$, $24$ and $4096$. At the first two optima, $N>2048$ forces $V$ to have the Leech lattice theory as a tensor factor. If $V$ cannot split as a tensor product of two nontrivial strongly rational holomorphic theories, it is the Leech theory and $W$ is Moonshine. Its automorphism group is the Monster. The strict threshold is sharp even among such indecomposable sources.

## Proof

**The lower limit.** Every current is odd since fixed currents would survive in $W$. Their brackets vanish as they would be fixed. Half-integral spacing and positivity leave only $1/2$ and $1$ below $3/2$. A twisted weight-one vector would enter $W$. A twisted ground vector $v$ of weight $1/2$ would give one by applying a half-mode of a normalized current $a$,

$$
a_{1/2}a_{-1/2}v=\tfrac12 v .
$$

Thus $h\ge3/2$. See [the cyclic orbifold assumptions](ThreeSignProof.md#1-the-first-possible-twisted-energy).

**The current and multiplicity bounds.** Let $C$ be the commutant of the currents, $V_L$ the commutant of $C$ and $D=L^*/L$. As $H$ is abelian, the lattice has rank $r$ and has no roots. By [Möller and Rayhaun, §5.2](https://arxiv.org/pdf/2408.07117#page=44),

$$
V=\bigoplus_{a\in D} V_{L+a}\otimes C_a,
$$

where the $C_a$ are all the simple modules of $C$, paired without repetitions, and are simple currents. The [zero-energy argument](TwistedGroundCount.md#1-locate-the-three-signs) applies in any rank and uses no Ising hypothesis. It gives strict positivity for all nonvacuum $C_a$. Consequently the first row of the modular matrix for $C$ is constant $1/\sqrt{|D|}$ by [Dong, Jiao and Xu, §4](https://arxiv.org/pdf/1201.2738#page=14).

Put $u=g|_C$. The crucial point is that $u$ can be unknown. In the trace with $g$ inserted each nonzero momentum is exchanged with its negative. The momentum-zero space is the Heisenberg vacuum module tensored with $C$. Thus for characters normalized by the respective central charges,

$$
Z_{1,g}(\tau)=
\left(\frac{\eta(\tau)}{\eta(2\tau)}\right)^r
\operatorname{Tr}_C\left(u\,q^{L^C_0-c_C/24}\right).
$$

Here $q=\exp(2\pi i\tau)$ and $c_C=c-r$. At $\tau=i/y$ with $y>0$, bound the absolute value of the last trace by the ordinary vacuum character of $C$. This uses only the triangle inequality on each energy space. Apply modular inversion to both sides, using [EMS, Propositions 5.4–5.5](https://arxiv.org/pdf/1507.08142#page=13) on the left and the vacuum row just computed on the right. We obtain

$$
Z_{g,1}(iy)\le
\frac{2^{r/2}}{\sqrt{|D|}}
\left(\frac{\eta(iy)}{\eta(iy/2)}\right)^r
\sum_{a\in D}\operatorname{ch}_{C_a}(iy).
$$

Put $q=\exp(-2\pi y)$ and send $y$ to infinity. The left begins with $Nq^{h-c/24}$. The right begins with

$$
\frac{2^{r/2}}{\sqrt{|D|}}q^{r/48-(c-r)/24}
=\frac{2^{r/2}}{\sqrt{|D|}}q^{r/16-c/24}.
$$

The unique leading term in the sum is the vacuum. Comparing exponents, then leading coefficients when the exponents agree, gives

$$
h\ge r/16,\qquad
h=r/16\ \Longrightarrow\ N\le 2^{r/2}/\sqrt{|D|}.
$$

In particular at $h=3/2$ we have $r\le24$. At $r=24$ also, $N\le4096$. The coefficient bound would not follow from comparing just the exponents.

**The gap below equality.** If $N>2048$ at this point, $|D|<4$. An even Gram matrix of size 24 has determinant zero or one modulo four. To see this, work modulo four. If any off-diagonal entry is odd, its two coordinates give an invertible block of determinant $-1$ since both diagonal entries are even. Split it off by subtracting projections from the other basis vectors. The remainder still has even diagonal. If a nonempty even-sized remainder has all entries even, its determinant is zero modulo four. Otherwise all twelve blocks split off, giving $(-1)^{12}=1$. This proves $|D|=1$.

The rootless even unimodular lattice of rank 24 is Leech. With only one summand, $V=V_\Lambda\otimes C$ and $C$ is holomorphic. Under tensor indecomposability $C$ is trivial. Since $g$ negates the currents, $g$ is conjugate to inversion by [the character argument](ThreeSignProof.md#5-when-the-minimum-determines-the-monster). The Frenkel–Lepowsky–Meurman orbifold is Moonshine, with [the Monster as its symmetry group](https://arxiv.org/pdf/2508.01037#page=14).

**Attainment and sharpness.** For Leech inversion the trace inequality is an identity. The twist starts at $3/2$ with 4096 states. The source is tensor indecomposable since a nontrivial decomposition at central charge 24 would require a charge-eight factor with nonabelian currents by [Dong and Mason, Theorem 1](https://arxiv.org/pdf/math/0203005#page=2). The [coupled example](TwistedGroundCount.md#3-an-example-in-which-the-extra-sector-is-coupled) has the same $h,r$ and exactly 2048 states. It is also indecomposable. It shows that the strict inequality is necessary for this conclusion.

## Consequence for the geometry

At the optimum with an indecomposable source the involution admits a decomposition into three commuting Ising signs. Indeed the Leech lattice contains three perpendicular copies of $\sqrt2 E_8$, whose standard signs multiply to a lift of inversion. Conjugate the product to $g$. For a unitary lift the conjugating character can be chosen unitary. Fewer than three signs cannot reverse 24 currents by [the trace bound](ThreeSignProof.md#4-why-eight-current-directions).

Thus the signs are obtained at the end. No decomposition of the starting symmetry was used in the bound.

## Checks for a reviewer

1. The full associated lattice matters. For a smaller sublattice the multiplicity spaces need not be distinct and the vacuum row calculation can give a wrong factor.
2. The unknown action on the commutant is bounded before inversion. There is no claim that every trace of this action has positive coefficients.
3. An independent tensor factor cannot be excluded by the three numbers. Tensoring Leech inversion with the identity on Moonshine preserves them.
4. This optimization concerns a class of holomorphic theories and orbifolds with a specified source. It does not assert unrestricted uniqueness at central charge 24 or the existence of this construction in nature.
