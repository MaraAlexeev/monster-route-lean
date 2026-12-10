# Reciprocal frame signs without assuming triality

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private review of [the two returns](HairReturns.md).

**Verdict.** The argument with a single twining trace and the common fixed algebra works. The argument with two traces fails at projection to integral weight. There is also a direct proof by extending three planes of simple currents. Both proofs give the same 24 stresses in the two presentations. Neither requires a prior exchange symmetry, Monster conjugacy classes, or the Monster group theorem.

## The common algebra and its three sources of currents

Write $`W=V_\Lambda^+\oplus T_{\mathbb Z}`$, with sign $`z`$. Take a norm-eight frame representative $`b`$, put $`L=\ker((-1)^{(b,\cdot)})\subset\Lambda`$, $`a=b/2`$, and choose $`c\in\Lambda\setminus L`$. Let $`t`$ be either lift to $`W`$ of the momentum character. The elementary FLM presentation supplies these involutions and the extraspecial commutator rule. Alternatively the two lifts follow directly from the four characters in the plane proof below. Set


```math
U=W^{\langle z,t\rangle}=V_L^+.
```


All inclusions here preserve the full conformal vector. Inversion on a coset has a choice of sign, so the two halves are an unordered pair.

The four cosets in $`L^*/L`$ are represented by $`0,c,a,a+c`$. Doubling sends all four to $`L`$, and their norms are integral. The [frame count](LeechReason.md) gives the 48 roots $`\pm\alpha_i`$ of $`a+L`$, where $`\alpha_1=a`$. Indeed all shortest vectors of $`b+2\Lambda`$ have norm eight, and for any such $`2\alpha_i`$ the equality of norms implies $`(b,\alpha_i-a)`$ is even. The last coset has odd norms.

Use the [Abe–Dong classification](https://arxiv.org/abs/math/0210274) and [fixed-point regularity](https://arxiv.org/abs/1603.05645) for $`U`$. Its irreducibles with any weight one are exactly


```math
f=V_L^-,\qquad p=V_{a+L}^+,\qquad r=V_{a+L}^-.
```


Each has 24 currents. The first has the Cartan currents. Each other label has one combination of each opposite pair of roots. The vacuum and the coset of $`c`$ have no roots, the odd-norm coset has half-integral weights, and the inversion-twisted ground weight is $`24/16=3/2`$ before parity selection. All nonvacuum simples have positive bottom. In particular **any conformal extension with exactly 24 currents contains one copy of exactly one of these three labels**. An automorphism fixing $`U`$ pointwise is scalar there by Schur, even if other constituents have multiplicities.

## One trace suffices

Write $`q=\exp(2\pi i\tau)`$, including the shift by $`-1`$ in every character. In the $`z`$-presentation $`t`$ is traceless grade by grade on $`T_{\mathbb Z}`$. Conjugate it by an extraspecial lift pairing oddly with $`b`$. This sends $`t`$ to $`zt`$, which acts there as $`-t`$. On the inherited summand insert the inversion projector. The momentum sign gives the signed lattice theta series over $`\eta^{24}`$. The product of that sign with inversion gives the ordinary inversion trace, since only momentum zero contributes.

Consequently the modular inversion of the $`t`$-trace on $`W`$ is


```math
\tfrac12(A+B),\qquad
 A=\Theta_{\Lambda+b/2}/\eta^{24},\qquad
 B=2^{12}q^{1/2}\prod_{j\ge0}(1-q^{j+1/2})^{-24}.
```


Use Poisson summation and the eta transformation on $`(\eta(\tau)/\eta(2\tau))^{24}`$. The leading coefficient is $`48/2=24`$ at weight one.

For logical order, ordinary twisted modular covariance first gives the twisted character up to a nonzero constant, fixing bottom one, positivity and type zero. The two ordinary constituents have positive nonvacuum bottom as well. Now [van Ekeren–Möller–Scheithauer (EMS), Propositions 5.4–5.5](https://arxiv.org/pdf/1507.08142#page=13) give the exact normalization $`\lambda_{0,1}=1`$. Their Theorem 5.16 and reverse construction give the holomorphic extension


```math
D=W^t\oplus W(t)_{\mathbb Z}.
```


Its 24 currents are all odd for the dual sign. Their brackets are even, hence zero. [Dong–Mason, Theorem 3](https://arxiv.org/abs/math/0203005) identifies $`D`$ with the Leech VOA. Its dual sign acts by $`-I`$ on currents, hence is a lift of inversion. Any two lifts differ by a character and are conjugate by a square root character. Thus $`W`$ is the inversion construction in this chart with sign $`t`$.

**Why two traces failed.** In $`A`$ the weight of a shifted ground state is $`1+(b,x)/2+(x,x)/2`$ for $`x\in\Lambda`$. Both parities occur. In $`B`$ a single half-mode gives integral weight two, contributing $`24\cdot 2^{12}`$ there. Even if the other transformed trace is exactly proportional to $`A-B`$, the two integral projections of $`A+B`$ and $`A-B`$ already disagree in their ratio between weights one and two. No high-temperature estimate repairs that step.

## A direct alternative with no twining computation

This version uses the standard existence theorem for isotropic extensions. It also identifies the three current modules in the three Leech presentations without ambiguity.

* By [Shimakura, §1.2, §2 and Corollary 4.3](https://arxiv.org/pdf/math/0610671), $`U`$ for this 2-elementary totally even lattice has 16 simple labels forming a binary space under fusion, with multiplicity one for the permitted products. The four labels in $`W`$ form an integral plane $`M`$. Its characters are $`1,z,t,zt`$, since the two characters other than $`1,z`$ negate the inherited coset $`c+L`$. This uses the decomposition, before any normalizer or triality result.
* In the even neighbor $`N=L\cup(a+L)`$ the four summands of $`V_N`$ give another integral plane $`E=\{0,f,p,r\}`$. The two inversion eigenspaces over $`a+L`$ are taken using a lift compatible on $`L`$, achievable by a character. Closure follows from the nonzero products in the simple lattice algebra and fusion. The planes are disjoint outside zero because $`W_1=0`$.
* By [EMS, Theorem 3.4, Proposition 3.5 and Theorem 4.2](https://arxiv.org/pdf/1507.08142#page=7), conformal weights modulo one give a nonsingular quadratic form and every isotropic subgroup equal to its perpendicular has a holomorphic extension. The hypotheses hold by regularity, the list above, and the restricted invariant form on $`U`$. The planes $`M,E`$ pair perfectly. For each nonzero $`m\in M`$ exactly one nonzero $`e\in E`$ is perpendicular to $`m`$, and the three choices are distinct.
* Let $`s`$ be the character with kernel $`\{0,m\}`$. Extend on $`\langle m,e\rangle`$, which equals its perpendicular, and identify its $`U\oplus m`$ with $`W^s`$ over $`U`$. The identification needs only one square root since the product of two copies of $`m`$ is unique up to nonzero scalar. Only $`e`$ contributes currents. The sign with this fixed subalgebra negates them, so once again the extension is Leech and the sign lifts inversion.
* To see the original $`W`$ in this chart, the other $`s`$-eigenspace in $`W`$ is a simple module over $`W^s`$, by [finite-group duality](https://arxiv.org/abs/hep-th/9412037). Of the four modules for the inversion fixed algebra of Leech, the second copy of the vacuum is excluded by degree zero, the odd lattice module has currents, and one twisted half has nonintegral weights. Thus this is exactly the integral twisted half. Simple current uniqueness over the fixed algebra identifies the products and the sign.

This constructs the three presentations directly. No assumption that an automorphism already cycles them enters the argument.

## Reciprocity in either proof

In the trace proof $`z`$ lifts from $`W^t`$ to $`D`$. Indeed $`z`$ commutes with $`t`$, hence carries the unique twisted module to an equivalent one and preserves integral grading. Restrict this intertwiner to the added simple current, then rescale by a square root to preserve its self-product. In the plane proof simply extend the character on $`\{0,m\}`$ to $`\langle m,e\rangle`$.

The lift fixes $`U`$ pointwise, so acts by a scalar on all currents. Their nondegenerate product into the vacuum forces that scalar to be a sign. Multiply by inversion if necessary so it fixes the currents. In a rootless lattice VOA this makes it a character, since it commutes with every Heisenberg mode, preserves each momentum, and leading products multiply the scalars. It commutes with inversion by construction, so the character takes values in $`\{\pm1\}`$. It is nontrivial, as otherwise $`z`$ fixes $`W^t`$ pointwise and would be $`1`$ or $`t`$ by Schur and the odd self-product. Its two lifts to $`W`$ are in $`Q_t`$, proving $`z\in Q_t`$. There is no need to assume initially that a rescaled lift squares to one.

The reciprocal binary character has a norm-eight representative. In the new lattice write it as $`b'`$ modulo twice the lattice, and let $`L'`$ be its kernel. Taking fixed points again gives the same $`U=V_{L'}^+`$. Its inverted Cartan module $`V_{L'}^-`$ is the unique current label inside $`D`$. The two other current labels of $`U`$ must be coset halves. Indeed every inversion twist still starts at least at $`3/2`$, there are no roots in the Leech lattice, and $`2(L')^*\subset L'`$ for any such character. A root outside the Leech lattice has twice itself in the class $`b'`$, as required.

For the trace proof, one detail needs checking before using the **old** Cartan module as one of these two other labels. If $`D`$ also had current label $`f`$, it would contain $`U\oplus f`$ and $`W^t=U\oplus m`$. In the old chart $`m`$ is one of the twisted summands in $`W`$, since $`t`$ negates the other inherited coset. Fusing with $`f`$ reverses twisted parity by the [lattice fusion rules](https://arxiv.org/abs/math/0310425), giving a half-integral label, impossible in $`D`$. Equivalently the unique perpendicular label of $`m`$ cannot be $`f`$, which already pairs trivially with the inherited line. The plane proof gives this distinction automatically.

## The frame stresses coincide

The currents in the new presentation therefore belong to one of $`p,r`$. Compare the subextension on zero and that label with the same two summands in $`V_N`$ over $`U`$. A single square root matches their products. In each root pair normalize the current $`X_i`$ in the selected inversion half by $`(X_i)_1X_i=\mathbf1`$. Then


```math
\tfrac12(X_i)_{-1}X_i=\tfrac14\alpha_i(-1)^2\mathbf1.
```


In the lattice calculation the equal-sign terms have no constant power, the two opposite products cancel the derivative terms, and normalization fixes the remaining coefficient. This computation works in either half. Its result lies in $`U`$, so the same old stress really is the square stress of a new unit current.

To see that these are precisely the reciprocal frame directions, act with each stress on the old 24 currents in $`f`$. It acts as a rank-one projector there. In the new coordinates $`f`$ is a reciprocal root half. A unit current $`u`$ defining this same stress acts through its stress on those root pairs with eigenvalues $`(u,\alpha'_j)^2/2`$. Exactly one is one and the rest vanish. The reciprocal roots are an orthogonal basis, hence $`u`$ is on the corresponding frame line, even over the complex numbers. This proves equality of the two sets of 24 stresses.

## Finiteness and the real form

For the application to real half-periods one can avoid importing the Monster theorem even for finiteness. Each of $`z,t,zt`$ now has finite centralizer. Restriction has kernel of size two and the inversion fixed algebra has finite automorphism group by [Shimakura, Proposition 1.9 for Leech](https://arxiv.org/pdf/math/0610671). Alternatively every restriction preserving the integral twisted half preserves the unique current-bearing module and lifts to Leech, where the inversion centralizer consists of finite lattice isometries with only binary character freedom.

By finite generation from $`C_2`$-cofiniteness and [Dong–Griess, Theorem 2.4](https://arxiv.org/abs/math/0106051), the automorphism group is algebraic of finite type. Each involution has zero fixed Lie algebra and hence acts there by $`-I`$. Their product relation forces the Lie algebra to vanish. The group is finite. For the standard unitary FLM structure, [Carpi–Kawahigashi–Longo–Weiner, Theorem 5.21](https://arxiv.org/pdf/1503.01260#page=41) now gives uniqueness of the normalized form, so transports of the FLM presentation preserve it.

The reciprocal step and the two swaps in [HairReturns](HairReturns.md) thus require no prior triality. Identification of the generated group with the full Monster still needs its separate group argument.
