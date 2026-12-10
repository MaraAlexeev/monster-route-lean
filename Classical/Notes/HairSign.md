# Losing one bit forces a symmetry

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private classical argument. See the [independent audit of the sign rule](HairSwitchReview.md), [details and a counterexample to weakening simplicity](HairHalfAudit.md), and [the extremal inclusion check](BlindMinimum.md). A [second review](HairSignReport.md) checked the application and identified a missing restatement of the equality assumption, now included. Human review is still needed.

Start with a theory with currents. Keep some of its states and all their multiplication rules. Suppose at least one current is missing. How much can we keep?

**At most half, in the limit of high energy. We can reach half precisely when the retained states are the fixed states of a sign symmetry of the whole theory.**

The upper bound comes from adding one quantum of a suitably chosen missing current. This takes linearly independent retained states to linearly independent discarded states just one energy level higher. The interesting part is the converse. If this count is sharp, the distinction between retained and discarded states must obey the multiplication rule for plus and minus signs. This is an exact statement, even about the very lowest levels.

If we require **all** currents to disappear and choose the complete starting theory of least central charge attaining half, we get the Leech lattice. There is exactly one way to complete the retained part again while keeping the currents absent. This yields Moonshine, with full symmetry group the Monster.

For comparison, a subgroup of index two in a finite group is the kernel of a sign homomorphism. Here we count dimensions, take a limit, and obtain an involution of the algebra. A closer precedent is [Goldman's index-two theorem for subfactors](https://www.math.uni-hamburg.de/home/wockel/teaching/data/SeminarFunkAnaWS2011/vonNeumannAlgebras.pdf#page=144). For the VOA setting see also [Dong, Jiao and Xu on quantum dimensions](https://arxiv.org/abs/1201.2738). We do not assume a subfactor realization or an identification of its index with the ratio of state counts.

## The idea of the converse

At equality the oscillator accounts for almost the whole discarded space. Its commutation relation forces it to switch the spaces in both directions, up to errors of vanishing relative rank.

Why should this say anything about *other* discarded states? Try applying two oscillator modes in opposite orders before multiplying by such a state. If multiplication could keep a discarded component, the discrepancy between the orders would have two descriptions. Locality makes it a difference of expressions polynomial in one index or the other. The oscillator commutator makes it zero except when the indices are opposite. Taking finite differences shows that even this exceptional term must vanish, up to the same small errors.

The last point is why an exact conclusion is possible. A nonzero error in the multiplication would itself give a nonzero state. Pairing with a suitable second state would produce the vacuum. Its identity operator has full rank. So an error of vanishing relative rank cannot persist in the multiplication table.

## The statement

Let $`V`$ be a complex VOA of CFT type with nondegenerate invariant form, and $`U`$ a simple conformal vertex subalgebra. Thus the stress tensor is retained. Write $`v_n=\dim V_n`$, $`u_n=\dim U_n`$. Assume $`v_n>0`$ eventually and $`v_{n+1}/v_n\to1`$. Suppose $`U_1`$ is a proper subspace of $`V_1`$. Then


```math
\limsup_{n\to\infty} u_n/v_n\le 1/2 .
```


Equality holds if and only if $`U=V^\sigma`$ for an involution $`\sigma`$ of $`V`$. In that case the full limit exists. We require neither unitarity nor any representation classification for this statement.

The restriction of the normalized invariant form to $`U`$ is nondegenerate. Its radical is a proper ideal. Write $`W=U^\perp`$, so $`V=U\oplus W`$ grade by grade. Let $`J`$ act as $`+1`$ on $`U`$ and $`-1`$ on $`W`$. We will prove that equality makes $`J`$ an automorphism. For $`a\in U`$ each field mode $`a_m`$ preserves both spaces by adjunction. By skew symmetry and translation we already have


```math
w_m U\subset W\qquad(w\in W).
```


The missing assertion is $`w_m W\subset U`$.

## One oscillator gives the bound

Choose $`x\in W_1`$ with nonzero self-pairing. This is possible because $`W_1`$ is nonzero and the symmetric form on it is nondegenerate. A current is quasi-primary since translation kills the vacuum. Its modes obey


```math
[x_i,x_j]=i b\,\delta_{i,-j}I,\qquad b\ne0 .
```


For $`k>0`$ the creation map $`x_{-k}`$ is injective. Otherwise take $`x_{-k}v=0`$ with $`v\ne0`$ and let $`r`$ be the largest power with $`x_k^r v\ne0`$. Commuting $`x_k^{r+1}`$ through $`x_{-k}`$ gives a contradiction.

Thus $`u_n\le v_{n+1}-u_{n+1}`$. Translation is injective in positive weights by the lowest-weight $`\mathfrak{sl}_2`$ relations, so $`u_{n+1}\ge u_n`$ there. This proves the bound. If $`U`$ is the fixed algebra of an involution then $`W`$ is its negative space by invariance of the form. The same $`x_{-1}`$ also injects $`W_n`$ into $`U_{n+1}`$, proving convergence to half.

## Equality makes the oscillator switch both ways

Suppose the upper limit is half. Choose levels tending to infinity where the proportion tends to half at **every fixed shift**. Indeed on a maximizing sequence every fixed forward shift works by monotonicity and the bound. For successive $`l`$, go far enough to make the errors small at all forward shifts through $`2l`$, then use the midpoint as the new level.

Call a fixed-degree map negligible if its rank on these levels and every fixed shift is $`o(v_n)`$. Finite sums and composition on either side with fixed-degree maps preserve negligibility. Below, $`\equiv`$ means equality modulo these maps. All later uses involve only finitely many indices at a time.

Fix $`k>0`$. The space $`x_{-k}U`$ fills $`W`$ up to negligible codimension. Take $`i>0`$ different from $`k`$. For $`u`$ in a subspace of $`U`$ of negligible codimension write


```math
x_i u=x_{-k}a,\qquad x_{-i}u=x_{-k}a',
                    \qquad a,a'\in U .
```


Each requirement costs at most the missing dimension in its target. Both modes commute with $`x_{-k}`$. Hence


```math
i b\,u=x_{-k}(x_i a'-x_{-i}a)\in x_{-k}W .
```


As both halves have asymptotically equal dimensions, the projection of $`x_{-k}W`$ to $`W`$ has negligible rank. Taking transposes works grade by grade, with $`x_{-k}^{\,t}=-x_k`$, and gives the same conclusion for $`x_k`$. In short,


```math
Jx_iJ\equiv-x_i\qquad(i\ne0).
```

## Why every discarded field must switch both ways

Fix homogeneous $`w\in W`$. The part of $`w_m`$ that preserves the two spaces is


```math
D_m=(w_m+Jw_mJ)/2 .
```


It kills $`U`$ exactly. We will prove it negligible on $`W`$. The key distinction is between a polynomial in a mode index and the isolated nonzero entry in the oscillator commutator.

All polynomial statements below concern maps with the same total degree. For varying indices their individual ranks need no uniform estimates. At fixed integer $`p`$, the commutator


```math
[x_i,w_{p-i}]=\sum_{a\ge0}{i\choose a}(x_a w)_{p-a}
```


is polynomial in $`i`$ with degree bounded independently of $`p`$, by truncation. For $`i\ne0`$, its part switching the two spaces is $`[x_i,D_{p-i}]`$ modulo negligible rank. Thus this last commutator is also polynomial in that sense.

Fix $`k<0`$ and an arbitrary total index $`s`$. For nonzero $`i,j`$ compare the maps on $`U`$


```math
D_{s-i-j-k}x_i x_j x_k,\qquad
        D_{s-i-j-k}x_j x_i x_k .
```


The first is polynomial in $`i`$ with $`j`$ fixed. Indeed $`x_jx_k`$ returns to $`U`$ modulo negligible rank, so we may replace $`D x_i`$ by $`[D,x_i]`$. Likewise the second is polynomial in $`j`$ for fixed $`i`$. Both degree bounds are uniform. All maps being differenced have degree $`\mathrm{wt}(w)-1-s`$. Their difference is exactly


```math
i b\,\delta_{i,-j}D_{s-k}x_k|_U .
```


Take a finite difference in each index of order $`L`$ greater than the degree bound. This kills both polynomials. Use $`i=1,\ldots,L+1`$ and $`j=-(L+1),\ldots,-(2L+1)`$. Just one opposite pair survives, with nonzero coefficient. Hence $`D_{s-k}x_k|_U\equiv0`$. But $`x_kU`$ fills $`W`$ up to negligible codimension. Since $`s`$ was arbitrary, every $`D_m`$ is negligible.

## Why the conclusion is exact

No nonzero homogeneous state can have all its modes negligible. To see this, recall the general identity


```math
[a_i,b_{p-i}]=\sum_{j\ge0}{i\choose j}(a_j b)_{p-j}.
```


Taking consecutive $`i`$ from zero inverts the finite triangular binomial matrix. Thus if all modes of one input are negligible, so are all modes of every $`a_j b`$ with $`j\ge0`$. This property survives lowering by $`L_1=\omega_2`$. A counterexample of least weight $`h`$ is therefore quasi-primary. Pair it with a dual state of weight $`h`$. By adjunction their product at index $`2h-1`$ is a nonzero multiple of the vacuum. Its identity mode is never negligible. Weight zero itself is immediate.

Apply the same binomial inversion to $`a,b\in W`$. Their modes switch the spaces modulo negligible rank, so the modes of $`a_j b`$ preserve them modulo negligible rank for every $`j\ge0`$. Subtract the $`U`$ component of that state. The remainder in $`W`$ has modes that both preserve and switch, hence all negligible. It vanishes by the preceding paragraph. This proves $`a_j b\in U`$ exactly.

For $`m<0`$, pair $`a_m b`$ with any $`c\in W`$. Adjunction moves the product onto $`c`$. For $`h=\mathrm{wt}(a)>0`$ the terms there are multiples of


```math
(L_1^r a)_{2h-m-2-r}c,\qquad 0\le r\le h .
```


The indices are nonnegative and $`L_1^r a\in W`$, so all terms lie in $`U`$ and pair to zero with $`b`$. Thus $`a_m b\in U`$ for every $`m`$. The sign rule holds for all products. It fixes vacuum and stress tensor, so $`J`$ is the promised involution.

## A thermal version

There is a way to remove the adjacent-level growth assumption altogether. Count states with weights $`q^n`$ and let $`q`$ increase to one, assuming the sums converge below one. Creation gives


```math
(1+q)Z_U(q)\le Z_V(q),
           \qquad Z_X(q)=\sum_n q^n\dim X_n .
```


If the ratio approaches half even on a subsequence, repeat the proof using the same weighted sum of ranks divided by $`Z_V(q)`$. A fixed shift multiplies the weighting by a power of $`q`$ tending to one. Transposition exchanges the same ranks with the shifted weights. All inclusions, losses of dimension and finite differences therefore apply directly. Conversely the reverse injection for an actual sign symmetry forces the full thermal ratio to tend to half.

The [detailed argument](HairHalfAudit.md) also gives a counterexample when the form on the retained part is allowed a radical. This is why some condition on what it means to keep states matters. Simplicity suffices, as does keeping adjoints in a unitary theory.

## Why this leads to the Monster

Now specialize to a strongly rational holomorphic starting theory of positive central charge with nonzero currents. The [character estimate](BlindMinimum.md) gives the required growth. Remove all the currents, so $`U_1=0`$. **Suppose we attain half.** The sign rule now holds. Every current is negative under $`J`$, so the bracket of two currents is positive and is also a current. It vanishes. **The currents commute.**

By [Dong and Mason, Theorems 1–3](https://arxiv.org/pdf/math/0203005#page=3), the least possible charge with nonzero commuting currents is 24, and at 24 this forces the Leech lattice theory. Negating all the currents negates every lattice momentum. Any two such lifts differ by a lattice character since their quotient fixes the oscillators and acts by scalars on the one-dimensional momentum ground spaces. The leading products make those scalars multiplicative. Taking a square root of the character conjugates one lift to the other. Thus the retained part is precisely the inversion-fixed algebra up to coordinates. Inversion attains the bound by the two injections above.

The classical module calculation now gives [exactly two proper simple integer-graded completions](KeepHalf.md), up to isomorphism, with the given stress tensor and CFT grading. By [cyclic orbifold theory](https://arxiv.org/pdf/1507.08142), this particular fixed algebra is regular and has four simple module types. Besides the retained part, one starts at weight one, one at $`3/2`$, and one at two. Integer grading excludes the middle choice. The other two additional types cannot both occur since their product would require the excluded one. Simplicity forces nonzero products between any two nonzero states by [Dong and Mason, Lemma 3.1](https://arxiv.org/pdf/hep-th/9412037#page=8). Since a square lands in the single vacuum family through a one-dimensional space of products, repeated copies would give a linear combination with zero product against a fixed copy. The remaining scalar can be removed by rescaling. Both constructions exist. One restores the missing currents. The other adds new states starting at level two and gives the Frenkel–Lepowsky–Meurman Moonshine algebra. The [explicit triality rotation](LeechReason.md) exchanges some old and new states while preserving multiplication. This explains the additional symmetries. Identifying the entire group as the Monster is a separate classical theorem, discussed in [Höhn and Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25).

“One bit” measures the loss in the base-two logarithm of the number of states at an energy level, in the high-energy limit. The argument explains why minimizing that loss leads to the Monster under the stated conditions. Whether nature has a reason to minimize it remains a separate question. Nothing here implies unrestricted uniqueness of Moonshine at charge 24.
