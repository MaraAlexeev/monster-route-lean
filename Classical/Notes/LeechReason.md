# Why triality preserves the products of Moonshine

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Start with the explanation and the moving vector](WhyNow.md). This note gives the proof over $`\mathbb C`$. Norm means squared length.

We will construct a symmetry taking a vector from the inversion-fixed lattice algebra into the twisted sector. Choose any Leech vector of norm eight. It determines 24 perpendicular lines and a neighboring lattice algebra in which we can rotate three current axes at each of the 24 positions. We use the same rotation at every position.

Two things need proof. First, the rotation on the common subalgebra must permute exactly the three modules that occur in Moonshine. Second, the maps between those modules must preserve every product. The first calculation uses addition modulo two. The second uses three changes of scale.

This explains the classical triality of Frenkel, Lepowsky and Meurman. See also [Dolan, Goddard and Montague, §§7–8](https://arxiv.org/pdf/hep-th/9410029#page=58).

## What must move

Start with the existing inversion orbifold


```math
W=V^\natural=V_\Lambda^+\oplus T_{\rm int}.
```


Here $`+`$ means invariant under lattice inversion and $`T_{\rm int}`$ is the integral part of the twisted module. The sign $`z`$ is positive on the first summand and negative on the second. Every inherited symmetry respecting this presentation commutes with $`z`$. The lattice itself still has isometry group $`Co_0`$. Even the presentation stabilizer in $`W`$ has a different description, $`2^{1+24}\!\cdot Co_1`$, where $`Co_1=Co_0/\{\pm1\}`$. It therefore suffices to exhibit an automorphism $`t`$ with $`tzt^{-1}\ne z`$.

## A frame from one vector

The Leech theta series $`E_4^3-720\Delta`$ gives the numbers of vectors of norms $`4,6,8`$. If two such vectors agree modulo $`2\Lambda`$ and are distinct up to sign, their half sum and half difference both have norm at least four. Their norms add to at most eight. Equality forces the two original vectors to be orthogonal and both of norm eight. None of the vectors lies in $`2\Lambda`$. Now


```math
1+\frac{196560}{2}+\frac{16773120}{2}+\frac{398034000}{48}=2^{24}.
```


For each norm the denominator bounds the number of vectors in a single class. Taken together the lower bounds on the numbers of classes already total the number available. Equality must hold throughout.

Fix a norm-eight vector $`b`$. Write the 48 vectors in its class as $`\pm2\alpha_i`$ with $`\alpha_1=b/2`$. Put


```math
L=\{x\in\Lambda:(b,x)\text{ is even}\},\qquad
N=L\cup(\alpha_1+L).
```


Unimodularity gives index two for $`L`$. The neighbor $`N`$ is even unimodular. Its roots are exactly $`\pm\alpha_i`$ since $`\alpha_i-\alpha_1\in L`$ and doubling any root gives another vector in that class. Also $`L^*=\Lambda+N`$, so $`2L^*\subset L`$ and every dual norm is integral.

## A rotation on a common subalgebra

In $`V_N`$ the 24 root pairs give commuting $`\mathfrak{sl}_2`$ actions by zero modes. They exponentiate on each finite weight space and preserve all fields by the derivation identity. In each copy one axis is the ordinary current and the two transverse axes are combinations of the opposite root states.

The sign cutting $`V_N`$ down to $`V_L`$ is $`\exp(2\pi i h(0))`$ with $`2h\in N`$ by unimodularity. Since it negates every root state, $`(h,\alpha_i)\in\tfrac12+\mathbb Z`$. Orient the roots and change $`h`$ by integral roots so $`h=\sum_i\alpha_i/4`$. This sign is the simultaneous half-turn about the current axes. Its square shows that the diagonal $`SU(2)`$ center acts trivially. Thus the diagonal rotations act through $`SO(3)`$.

A transverse half-turn reverses every current and so lifts inversion. Its restriction on $`V_L`$ can be matched to Leech inversion. Indeed two lifts differ by a lattice character, and conjugation by a square root character matches them. Characters extend from $`L`$ to $`\Lambda`$. The three half-turns with the identity therefore form a four-group whose fixed algebra is


```math
U=V_L^+\subset V_\Lambda^+\subset W.
```


The $`120^\circ`$ turn $`r`$ cycling the axes normalizes that four-group, hence acts on $`U`$.

## Which three modules occur? {#why-the-turn-survives}

Use [Shimakura, Lemma 1.6 and its sequel, Corollaries 2.2 and 4.3](https://arxiv.org/pdf/math/0610671). For this $`L`$, the irreducible $`U`$-modules have labels forming $`R=\mathbb F_2^4`$. Fusion adds labels, with one possible output and a one-dimensional space of product maps. The four distinct pieces of $`W`$ form a plane $`M`$ of integral labels, meaning their weights are integers. Here a plane is a two-dimensional binary subspace. It contains zero and three nonzero labels whose sum is zero. We first show that the rotation preserves this particular plane.

The four pieces of $`V_N`$ form another plane $`E`$. Its three nonzero labels $`e_0,e_1,e_2`$ are cycled by $`r`$, as seen on the three weight-one axes. Take $`e_0=[V_L^-]`$. Since $`W_1=0`$, $`M\cap E=0`$.

Let $`m`$ be the other label beside the vacuum in $`V_\Lambda^+`$. In $`m+E`$ the integral choices are **exactly** $`m,m+e_0`$. These are the two inversion halves over $`\Lambda\setminus L`$. Adding either of the two root labels instead shifts the momentum by $`\alpha_1`$, making its norm odd by the definition of $`L`$. This uses the untwisted fusion rules in [Abe, Dong and Li, Theorem 5.1](https://arxiv.org/pdf/math/0310425#page=28).

Write $`m_i=r^i m`$. The three cosets $`m_i+E`$ are distinct because their integral pairs have distinct differences $`e_i`$. They exhaust the nonzero cosets. Thus $`m_0+m_1+m_2`$ lies in $`E`$, and rotation fixes it, so it is zero. Since $`M`$ intersects $`E`$ only at zero, it contains exactly one of the two labels in each column below.

| | First | Second | Third |
|---|---|---|---|
| Rotates with $`m`$ | $`m_0`$ | $`m_1`$ | $`m_2`$ |
| Other choice | $`m_0+e_0`$ | $`m_1+e_1`$ | $`m_2+e_2`$ |

We already have $`m_0`$ in $`M`$ from the inversion-even lattice states. We must therefore use $`m_1,m_2`$ in the next two columns. Adding either or both of $`e_1,e_2`$ would make the sum nonzero. Thus the three required labels are exactly the orbit of $`m_0`$.

Call the corresponding modules $`A,B,C`$ in order. In the original lattice construction $`U\oplus A=V_\Lambda^+`$ and $`B\oplus C=T_{\mathrm{int}}`$. The rotation on $`U`$ permutes these module types. We still have to construct one map on their sum that preserves every product.

## Three changes of scale {#matching-products}

Choose linear maps $`A\to B`$, $`B\to C`$, $`C\to A`$ intertwining the action of $`U`$ with its rotated action. Together with $`r`$ on $`U`$ they define an invertible linear map $`f`$ on $`W`$. For vectors in the pieces labelled $`i,j`$, compare


```math
Y(fu,x)fv=d(i,j)\,f\bigl(Y(u,x)v\bigr).
```


Why is there a single nonzero number $`d(i,j)`$ that works for all such $`u,v`$ and all powers of $`x`$? After transporting by $`f`$, the two sides are nonzero intertwining operators of exactly the same type. The fusion space for this type is one-dimensional.

With $`0`$ denoting $`U`$, we have $`d(0,i)=1`$ by construction. Skew symmetry and associativity give


```math
d(i,j)=d(j,i),\qquad
 d(i,j)d(i+j,k)=d(j,k)d(i,j+k).
```


In the second equality one compares the associativity identities for the two products. The common iterated product is nonzero by simplicity. Any associativity scalar from the choice of bases of intertwining operators cancels in the ratio. This is the standard uniqueness argument for simple current extensions, as in [Shimakura, §2](https://arxiv.org/pdf/math/0610671).

Write $`a,b,c=a+b`$ for the labels of $`A,B,C`$. Rescaling $`f`$ on piece $`i`$ by $`s_i`$, with $`s_0=1`$, multiplies $`d(i,j)`$ by $`s_i s_j/s_{i+j}`$. We can therefore make the following three adjustments.

1. Choose $`s_a`$ with $`s_a^2=1/d(a,a)`$.
2. Choose $`s_b`$ with $`s_b^2=1/d(b,b)`$.
3. Set $`s_c=s_a s_b d(a,b)`$.

For the adjusted map we now have $`d(a,a)=d(b,b)=d(a,b)=1`$. Use the triple $`(a,a,b)`$ in the displayed identity to get $`d(a,c)=1`$. The triple $`(b,b,a)`$ gives $`d(b,c)=1`$. Finally $`(a,b,c)`$ gives $`d(c,c)=1`$. Symmetry covers every reversed pair. All the discrepancies are gone.

Call the resulting automorphism $`t`$. The two independent square-root choices give four lifts of $`r`$. Any two differ by a character of the plane, that is, a consistent choice of signs on its pieces. In the introductory diagram we used $`r`$ for the resulting symmetry as well.

## A vector that changes sectors

The cube $`t^3`$ fixes $`U`$ pointwise. It is a character invariant under the cycle of the three nonzero labels. A character takes the same sign on all three only if all three signs are positive. Thus $`t`$ has order three. It cycles the three nonvacuum pieces, the first ordinary and the other two twisted. One can already see the change in weight two. The vector $`h-\alpha_1`$ has norm four and lies in $`\Lambda\setminus L`$ since $`h`$ has odd norm and the two neighbors use the two even nonzero cosets of $`L^*/L`$. The inversion-even combination of the two opposite momentum states goes to a twisted state.

## How much follows

The signs $`M^*`$ together with $`t`$ give an $`A_4`$. Its three involutions are conjugate. One is $`z`$. The other two restrict on $`V_\Lambda^+`$ to the same momentum sign $`(-1)^{(b,x)}`$ and differ by $`z`$ on $`W`$. Different norm-eight classes give different restrictions by unimodularity. Thus even this construction exhibits at least


```math
1+2\cdot 8{,}292{,}375=16{,}584{,}751
```


conjugates of $`z`$, counting $`z`$ itself. Each gives a Leech presentation by transport. This lower bound needs no transitivity theorem. [Shimakura, Theorem 4.8, case $`i=2`$](https://arxiv.org/pdf/math/0610671#page=15) gives the stronger full permutation action on the three signs of one frame.

**With additional group theory, one turn suffices.** Use finiteness, the exact centralizer $`C=C_{\mathrm{Aut}(W)}(z)`$ and the finite-group dichotomy in [Griess and Lam, Theorem 3.8, Remark 3.10, Theorem 4.22 and Proposition 4.23](https://arxiv.org/pdf/1103.1414#page=24). Apply the dichotomy both to $`\langle C,t\rangle`$ and to the full group. In either case the alternative $`H=OC`$ with $`O`$ normal of odd order is impossible. Modulo $`O`$, the image of $`z`$ would be central, yet its two commuting conjugates remain distinct from it because their products with $`z`$ have order two. Thus both groups are simple of the same prescribed order and coincide. Naming the group uses the classical Monster identification. The dichotomy uses the actual centralizer isomorphism.

The choice of frame matters. A rotation in just one factor need not preserve the common fixed algebra. Matching dimensions would also miss the choice between the two integral labels in each coset. The proof uses the actual Leech inversion extension and its known local fusion rules. It supplies neither an initial Leech presentation for an unknown theory nor a uniqueness theorem for arbitrary theories with the same character.
