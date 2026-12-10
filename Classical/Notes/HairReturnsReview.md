# Review of the half-period argument

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The period calculation, the first-layer construction and the order-three conclusion in [HairReturns](HairReturns.md) pass. **Exactly 276 of the 552 independent degree-two momentum states cross for either orientation of the cycle.** The same 276 cross in both directions, with images in opposite joint eigenspaces.

The argument as first written assumes the availability of three compatible Leech presentations. Citing [LeechReason](LeechReason.md) for this is valid for a factorization of a rotation, but that source already constructs triality. Below is a way to get the needed presentations without any prior rotation or Monster conjugacy theorem. It also gives a uniform fourth power for the lift. I treat the global minimization claim in [HairSparseLine](HairSparseLine.md) separately as an input. The local conclusions make sense in the given inversion construction irrespective of that claim.

## All internal times

For an irrational line the only time giving a VOA automorphism is zero. On a primitive rational line of norm $`m`$ the answer, including the identity times, is


```math
\begin{aligned}
P&=\operatorname{lcm}(16,2m),\\
R(s)=1&\iff s\in P\mathbb Z,\\
R(s)\in\operatorname{Aut}(W)&\iff s\in\operatorname{lcm}(8,2m)\mathbb Z.
\end{aligned}
```


A nonidentity time exists exactly when $`8\nmid m`$, and then the half-period gives the original inversion-orbifold sign $`z`$.

The translation test is valid. The derivative of the rank-one stress is its longitudinal derivative since the commuting transverse stress has regular OPE with it. Integer time removes the entire ordinary oscillator contribution. For two nonzero momenta the coefficient at their sum, provided it is nonzero, survives passage to inversion invariants. Indeed exactly one sign choice contributes to that oriented sum. Opposite momenta use the nonzero vacuum pairing. Hence $`s(u,x)(u,y)\in\mathbb Z`$. For nonzero $`s`$ this puts a nonzero multiple of $`u`$ in the dual lattice. Pairing one exists on the primitive line, forcing $`m\mid s`$, hence even time. Now the twisted action is the scalar $`\exp(2\pi i s/16)`$, which must square to one. Simplicity makes the action of the inherited algebra on the twisted summand faithful, since its kernel is an ideal. Thus the inherited action of the evolution must be trivial, forcing $`2m\mid s`$. Conversely these conditions suffice by the two-piece grading. Pairing one and a transverse half-oscillator on a twisted ground vector witness the two denominators in $`P`$.

In particular $`m=6`$ gives $`P=48`$, with a unique nonidentity automorphism phase at 24. At $`m=8`$, $`P=16`$ and time eight fails. At $`m=4`$, $`P=16`$ and time eight works. The energy here acts on the full chiral space, even if the experiment selecting the line counted only a restricted band of primaries.

## The first layer and what crosses

Reduction modulo $`a`$ attains transverse squared length $`5/2`$ only on translates of minimal representatives with pairing $`\pm3`$. Arbitrary translates may have higher total degree. In degree two and at longitudinal energy $`3/4`$, each oriented $`q`$ with $`(q,a)=3`$ gives one inversion-even combination $`X_q`$. There is no contribution from twisted states or momentum-zero oscillators. In the design calculation the bound $`|(x,a)|\le3`$ follows from the minimum applied to $`x\pm a`$. The average of $`s^6-5s^4+4s^2`$ using the displayed moments is $`184/91`$. Multiplication by $`196560/720`$ gives 552.

For $`v=q-a/2`$, both $`v-v'`$ and $`v+v'`$ lie in the lattice. Off one transverse line, their norms force $`|(v,v')|\le1/2`$ and the pairing lies in $`\mathbb Z+1/2`$. The sign-triangle argument works. Once every edge from a distinguished vertex is made negative, any positive edge among the others yields an orientable all-positive triangle. All-negative edges would make the squared norm of the sum negative. For an all-positive triangle the stated $`b`$ has norm eight, $`(a,b)=3`$ and $`(q_1,b)=4`$. Also **$`a-b`$ is already a second norm-eight vector pairing oddly with $`b`$**, so no search is needed in the original presentation.

The oscillator assertion needs the qualifier **within total degree two**. Across all degrees first energy one has further states. In degree two the mixed states are $`u(-1)d(-1)\mathbf1`$ with $`u=a/\sqrt6`$ and $`d\perp u`$. Use this normalized $`u`$ in the product. The coefficient on $`X_q`$ is $`(u,q)(d,q)=\sqrt{3/2}(d,v)`$, the same on the two opposite momenta. With the invariant metric on the mixed states this recovers angles and distinguishes all 552 simultaneous eigenlines. A spectrum consisting only of multiplicities does not specify those embedded lines.

For **any** norm-eight class $`b`$ with $`(a,b)`$ odd, let $`t`$ be either lift of its momentum sign and label the involutions $`(z,t,zt)`$. On $`X_q`$ the three values are


```math
(+,(-1)^{(b,q)},(-1)^{(b,q)}).
```


The fixed-point-free pairing $`q\leftrightarrow a-q`$ toggles the parity. Thus exactly one state per transverse line has character $`(+,-,-)`$. The other 276 have character $`(+,+,+)`$. Every automorphism cycling the three signs sends the former space into the original twisted sector and the latter into the inherited sector. The two cycle orientations send the former to different character spaces. This is a statement about dimensions and the distinguished momentum eigenlines. It does not say that arbitrary superpositions cross as a whole, that the noncrossing states are fixed, or that the same longitudinal energy is preserved. The matrix from this layer to the twisted sector, with its orthogonal projection, has rank 276.

## Obtaining reciprocal signs without triality

Write $`W=V_\Lambda^+\oplus T_{\rm int}`$. Use the ordinary local FLM description of the extraspecial group $`Q_z`$ over $`\Lambda/2\Lambda`$. Its lifts act on the inherited summand by momentum parity. Their commutators and squares are given by the bilinear form and norm divided by two, respectively, with values in $`\langle z\rangle`$. This input comes from the lattice central extension on the twisted ground representation. No three-cycle is needed here. The group is normal in the sign centralizer, or one can use the kernel of the action there on the full family of oscillator lines.

Let $`b`$ have norm eight. Both lifts $`t`$ of its class are involutions. We need two facts.

1. Each $`t`$ is itself a Leech sign.
2. In that presentation $`z`$ lies in $`Q_t`$.

Here is a proof with **one ordinary twining trace**. The trace of $`t`$ on $`T_{\rm int}`$ vanishes grade by grade, since conjugating by an odd-pairing lift changes $`t`$ to $`zt`$. In the invariant half use the inversion projector. With vacuum power $`q^{-1}`$ this gives


```math
Z_{1,t}(\tau)=\frac12\left(
\frac{\sum_{x\in\Lambda}(-1)^{(b,x)}q^{(x,x)/2}}{\eta(\tau)^{24}}
+\frac{\eta(\tau)^{24}}{\eta(2\tau)^{24}}\right).
```


Poisson summation and the eta law give


```math
Z_{1,t}(-1/\tau)=\frac12\left(
\frac{\Theta_{\Lambda+b/2}(\tau)}{\eta(\tau)^{24}}
+2^{12}\frac{\eta(\tau)^{24}}{\eta(\tau/2)^{24}}\right).
```


The shift has precisely 48 vectors of norm two and no shorter vector, by the frame count. The second term starts at $`q^{1/2}`$. Thus the unique twisted module has bottom weight one of dimension 24. For normalization one can first use modular covariance up to a nonzero scalar, proving positive bottom weight, then apply [van Ekeren, Möller and Scheithauer, Proposition 5.5 and Theorem 5.16](https://arxiv.org/pdf/1507.08142) for the unit scalar and the type-zero orbifold with inverse. The reverse extension $`D=W^t\oplus W(t)_{\rm int}`$ is holomorphic with 24 currents. Their brackets vanish since the bracket of two currents is in $`(W^t)_1=0`$. Hence $`D`$ is Leech by [Dong and Mason, Theorem 3](https://arxiv.org/pdf/math/0203005). Its dual sign reverses all currents and is conjugate to lattice inversion by a square-root character. Reverse orbifolding identifies $`t`$ with the FLM sign in this presentation. This proves the first fact.

For reciprocity put


```math
L=\{x\in\Lambda:(b,x)\equiv0\bmod2\},\qquad
U=V_L^+=W^{\langle z,t\rangle}.
```


**Every simple $`U`$-module having weight one has exactly 24 states there.** Indeed $`L^*=\Lambda+\mathbb Z b/2`$. Of its four cosets modulo $`L`$, the zero coset contributes the 24 oscillators in $`V_L^-`$. The coset $`b/2+L`$ has the 48 roots, paired into 24 states in each inversion half. All roots lie in this coset since $`\|x+b/2\|^2=2`$ forces $`(b,x)`$ even. The other Leech coset has neither zero nor roots, and the other shifted coset has odd norms. Twisted modules start at or above $`24/16`$. This exhausts the [Abe–Dong list](https://arxiv.org/pdf/math/0210274). Complete reducibility here also follows from the cyclic fixed-point theorem applied to $`V_L`$.

Consequently a single multiplicity-one simple $`U`$-summand supplies the whole of $`D_1`$. The restriction of $`z`$ on $`W^t`$ lifts to $`D`$. Indeed transport of the unique $`t`$-twisted module by $`z`$ preserves its integral part. An implementing isomorphism there can be rescaled so the product of two added states is preserved, since this intertwining space is a line. Its required square root exists over $`\mathbb C`$. This lift fixes $`U`$ pointwise and commutes with the dual sign. Schur's lemma makes it scalar on that one summand. Preservation of the nondegenerate current pairing makes the scalar $`\pm1`$ on the currents. Compose with the dual sign if needed to make it $`+1`$.

A Leech automorphism fixing all currents acts by a character on momenta. Commuting with inversion makes that character binary. Thus $`z|_{W^t}`$ is a momentum parity, proving $`z\in Q_t`$. Its class is nonzero because $`z\ne1,t`$, and singular because $`z^2=1`$. In fact the class has norm eight. A norm-four class would instead give twisted bottom $`1/2`$ by the same trace calculation, whereas the original $`z`$ has bottom one. Only nonzero singularity is needed below.

If the shared frame itself is desired, call the unique module with currents $`E'`$. Since $`2L^*\subset L`$ and dual norms are integral, [Shimakura, §§1–2](https://arxiv.org/pdf/math/0610671) gives order-two simple currents and uniqueness. Thus $`U\oplus E'`$ agrees over $`U`$ with its copy inside the neighbor $`V_{L\cup(b/2+L)}`$. In that copy its currents are the original oscillators or one root combination at each of the 24 positions. Their normalized squares give the same stresses in both cases. For a root $`\alpha`$ of norm two, the same-sign products of its exponentials have no $`(-1)`$ coefficient. In the two opposite-sign products the derivative terms cancel and the quadratic terms add, giving stress $`\alpha(-1)^2\mathbf1/4`$ after normalization. Thus the 24 stresses are oscillator stresses also in the new description. No rotation on the neighbor has been extended to $`W`$ in this proof.

### Why the proposed second trace shortcut fails

One cannot discard the inversion-twist contribution on projecting to integral weights. It starts at $`q^{1/2}`$, but the first oscillator contributes $`24\cdot2^{12}`$ at $`q^1`$ before the factor $`1/2`$. The shifted theta quotient also has both parities. Thus taking the difference in place of the sum gives no constant nonzero ratio on the integral part. That argument fails before the proposed high-temperature estimate. The multiplicity-one step avoids joint modular covariance altogether.

## The order-three lift

In the first presentation use either lift $`v`$ of $`a-b`$ above. In the $`t`$ presentation choose any norm-eight class pairing oddly with the class of $`z`$, and use either lift $`w`$. The odd-pairing affine hyperplane has $`2^{23}`$ points. Translation by the nonzero singular class of $`z`$ interchanges its two quadratic values. At most 98280 singular points there have norm four, so norm eight is available. Both $`v`$ and $`w`$ are themselves Leech signs by the first fact applied in the respective presentations.

The commutator law gives two different transpositions. Thus $`h=wv`$ cycles the three involutions. The original diagonal-sign argument works if one has proved that the shared frame is fixed pointwise. There is a shorter calculation valid without that hypothesis. Both factors invert $`h`$, and $`h^3`$ centralizes both $`z`$ and $`t`$. Hence


```math
h^6=[h^3,v]\in Q_z,\qquad h^6=[h^3,w]\in Q_t
```


with commutator $`xyx^{-1}y^{-1}`$. Each inclusion uses normality in its own centralizer. Squares in either extraspecial group lie in its center, so


```math
h^{12}\in\langle z\rangle\cap\langle t\rangle=1.
```


It follows that


```math
h^4=(h^2wh^{-2})w
```


has exact order three and retains the cycle orientation. Both factors are Leech signs, hence realizable as half-periods of norm-six directions in their own presentations. The argument controls the permutation and the order. It identifies no prescribed lift on all fields.

## Generating the full group

Take all presentations inside **one** copy of Moonshine. Each contributes just its own sign, and these signs are closed under conjugation. If real stresses matter, finiteness of the complex automorphism group suffices. The Hermitian adjoint of an automorphism is again an automorphism by invariance of the normalized bilinear form and conjugation by the unitary real structure. A positive finite-order operator $`g^\dagger g`$ is the identity on every grade. Consequently transport preserves unitarity.

Known simplicity now gives full generation. Alternatively, if one wishes to derive simplicity after the exchange, apply the exact-centralizer dichotomy of [Griess and Lam, Proposition 4.23](https://arxiv.org/pdf/1103.1414#page=24) to the full finite group with its actual FLM centralizer. In the odd-normal-subgroup alternative $`z`$ becomes central modulo that subgroup. Its distinct commuting conjugate $`t`$ would have the same image, forcing the involution $`zt`$ into an odd group. This excludes that alternative. Naming the resulting group uses the classical identification.

The local factorization above is independent of this last group theorem. It uses real multiplication information through the FLM extension, cyclic orbifolding and the simple-module argument. The complete classification of meeting points and a prior triality automorphism can both be omitted.
