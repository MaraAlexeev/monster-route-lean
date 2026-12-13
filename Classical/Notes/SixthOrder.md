# The last collision identity and a zero of order six

[Overview](../FirstGap.md) · [Collision criterion](Hyperelliptic.md#6-a-collision-criterion) · [First four powers](LowPowers.md) · [Transfer](GramReduction.md) · [Four fields](LeechProbes.md) · [Six fields](SixthOrder.md)

**13 December 2026 · AI-generated argument for human review**

Read [the first reduction](LowPowers.md), [the Gram argument](GramReduction.md) and [the Leech tests](LeechProbes.md) first. In this argument the compact Moonshine reference is used only for a nonmembership test, which transfers to every candidate by the scalar Gram argument.

**Claim.** $A^9\notin E_8$.

## 1. The single extra direction

Impose odd parity, hence a budget of seven relative modes. With six exchange fields $G$, inequality (3) in [the first reduction](LowPowers.md) requires $w\ge24-j$. At weight eighteen the only possible new odd output uses seven $A$'s. Work modulo fewer $G$'s and the whole image of $T_{-1}$ on weight seventeen. The only possible diagonal descendant of a lower six-field output within budget is already in that image. After the Vandermonde is removed, (2) of [the first reduction](LowPowers.md) is symmetric in the six $G$ positions, symmetric in the seven $A$ positions, and homogeneous of degree one. Its simultaneous translation derivative vanishes modulo $T_{-1}$. Thus it gives **at most one** extra direction. Products with fewer $A$ and the same six $G$'s have no new odd contribution here. Four or more pairs of $G$ are excluded.

It suffices to find one state $Z$ of weight eighteen constructed with six $G$ and at most six relative modes for which

$$
\langle a\otimes b,Z\rangle\ne0
$$

at one primary split $(8,10)$ where this test kills all the four-field generators. Then $A_0Z$ uses at most seven relative modes and has value $-2$ times as large. We take the even part of $Z$ first. Its odd part has budget at most five, so is killed by the test. The resulting $A_0 Z$ detects the only extra direction, while $A^9$ and $T_{-1}$ descendants pair to zero. Thus its coefficient in any relation must vanish.

For clarity about the last quotient, in the descending primary-weight argument of [the Leech tests](LeechProbes.md) order the negative modes with $T_{-1}$ leftmost. Discard comparison columns starting with that mode. On every pair of positive highest weights all the other columns remain independent modulo the image of $T_{-1}$, by PBW. Thus the polynomial test still removes every four-field generator and then every $C_k$ for $k\ge2$, descending on $k$. In the vacuum pair, a weight-seventeen vector is a combination of monomials of length at most eight, using indices at most $-2$. Acting by $T_{-1}$ does not increase this length since it annihilates the vacuum and only commutators remain. Its image therefore cannot contain the monomial of length nine with nine relative modes. The remaining vacuum-pair words with budget seven cannot produce this monomial either. This explains why it is safe to discard the **whole** translation image.

## 2. A test annihilating the earlier terms

Use standard Leech coordinates scaled by $1/\sqrt8$. Take

$$
\delta=(4,4,0,\ldots)/\sqrt8,\quad
 \alpha=2\delta,\quad h=\sqrt8(5,-5,i,7i,0,\ldots).
$$

Then $h^2=h\cdot\delta=0$. The primaries are

$$
a=(e^\alpha+e^{-\alpha})/2,\qquad b=h(-1)^{10}|0\rangle .
$$

In the trace of [the Leech tests](LeechProbes.md) §1 the untwisted input momentum must be $\pm\delta$ by inversion, so there are no oscillators. Every current has zero contraction against both the input momentum and $\alpha$. The twisted trace also vanishes. At most two of the ten currents can use the external half-oscillators, and all other contractions vanish by $h^2=h\cdot\alpha=0$. This kills all $D_{18,l}$. The test also kills their $A_0$ powers, every negative descendant, and the matched one-pair terms.

## 3. An explicit six-field test

Take the three paired full weight-two insertions $C_2$ at $\infty,1,0$ on two spheres. Put $a$ at $x$ on the first and $b$ at $y$ on the second. Let $F(x,y)$ be the contraction of these spheres. We will show $F(2,y)$ has a zero of order **exactly six** at $y=2$.

This supplies the required $Z$. Indeed apply $z\mapsto1/(z-2)$ to both spheres. All three paired positions are now finite and matched, with only scalar changes on the quasi-primary weight-two inputs. In the infinity coordinate, the second external insertion moves by $y-2$. Thus the sixth Taylor coefficient tests against the action on the matched product by the sixth power of $L_1^{(2)}=(T_1-A_1)/2$, up to a nonzero scalar. The derivative formula follows by translating in the coordinate at infinity and transposing $L_{-1}$. Any change of frame that is a regular unit leaves the first nonzero order unchanged. Each $C_2$ takes at most two $G$ fields. Project to the required weight to get an actual finite state, since a rational-function value at distinct points in a fixed finite-dimensional output belongs to the linear span of its Laurent coefficients. One can equivalently select a nonvanishing Laurent coefficient after varying the matched positions slightly.

## 4. The shell moments

For $\gamma$ ranging over norm-four Leech vectors write

$$
S_j=\sum_{\gamma\cdot\delta=j} (h\cdot\gamma)^{10}.
$$

The needed values, checked using exact integer arithmetic in [six_test.py](six_test.py), are

$$
S_2=-8579249602560000,\quad S_1=8S_2,\quad S_0=-18S_2,\quad S_{-j}=S_j.
$$

The norm-four shell has three standard types in the [Golay model](https://arxiv.org/pdf/2508.01037#page=10). They have two signed coordinates of absolute value four, an octad of signed twos with even minus parity, or one signed three and twenty-three signed ones. In the last type the signs come from the code with the distinguished coordinate reversed, and any four prescribed signs have multiplicity $4096/16$ for a fixed distinguished position by the dual distance eight. On the octads, inclusion-exclusion uses $759,253,77,21,5$ octads containing any prescribed zero through four positions by the Steiner system. Only the first four coordinates enter the sum. The imaginary parts cancel by reversing the two imaginary coordinates in these marginal counts. The two vectors with $|j|=4$ contribute zero.

## 5. Three untwisted inputs

Divide all formulas by $S_2$. The use of $(e^\alpha+e^{-\alpha})/2$ allows us to work with the positive sign alone and project onto the invariant subspace in the paired inputs. If there are only untwisted inputs at the three matched points, the nonzero term must have three norm-four lattice vectors. In fact reaching momentum $-2\delta$ with at most two of them requires both to be $-\delta$, leaving at most two oscillator contractions for ten null currents.

With three lattice momenta, the signs relating the two lists must differ at a single position up to simultaneous reversal. The distinguished momentum on the first sphere is $-\delta$ and the other two sum to $-\delta$. This follows by adding and subtracting the momentum equations for the two external fields. First let the distinguished position be 1. The first-sphere momentum $\lambda$ at zero has $\lambda\cdot\delta=-2$ and the other is determined. The first-sphere powers from the insertion of $\alpha$ are $x^{-4}(1-x)^{-8}$. On the second sphere every current contributes $\pm(h\cdot\lambda)/y$. Inversion pairing on each edge inserts $(1+\theta)/2$, and two simultaneous sign choices survive, giving $2/8=1/4$. Cocycle signs cancel, since changing momentum signs leaves a bimultiplicative sign unchanged, $\alpha\in 2\Lambda$, and norm-four exponentials pair with their negatives with sign $+1$. The contribution for this position is therefore

$$
U(x,y)=\tfrac14 x^{-4}(1-x)^{-8}y^{-10}.
$$

## 6. Two twisted inputs

The other possibilities have exactly two twisted entries. First put these at zero and infinity. An ordinary oscillator input at 1 gives zero since the null currents have too few partners, so take a norm-four exponential $e^\gamma$ there. The projection on this edge can be evaluated by summing over all signed $\gamma$, with no factor $1/2$ left, since the second sphere is invariant under reversing $\gamma$. In the twisted representation the operators for $\gamma$ and $-\gamma$ agree. The two exponential factors on the twisted ground space therefore contract to its dimension $4096$, since the operator for $2\delta$ is the identity, and the ground operator of $\gamma$ is symmetric with square one.

To check the pairing, the invariant quadratic oscillator zero modes on a single half-excitation span the symmetric elementary matrices up to scalar shifts. This follows by commuting the positive half-mode through the single excitation. Their self-adjointness makes the pairing the oscillator metric times a ground form. The invariant exponential sum at norm four acts there by a nonzero multiple of $(I-2\gamma\otimes\gamma)\otimes P_\gamma$, by the same single-excitation calculation below. Its self-adjointness makes the ground operator $P_\gamma$ self-adjoint for this form. Its square is one by the cocycle.

Here are details of the oscillator trace, using the [FLM fields](https://www.math.twcu.ac.jp/~yamauchi/math/phd/myphd.pdf#page=94) in the conventions of [the Leech tests](LeechProbes.md). In an orthonormal oscillator basis normalize single half-excitations by $\sqrt2$. Put $u^2=x,v^2=y$, $m=\gamma\cdot\alpha$, $c=h\cdot\gamma$, and $r=10$. The first sphere has matrix

$$
I-2(\gamma+u\alpha)\otimes(\gamma+\alpha/u)
$$

times

$$
2^{-20}x^{-8}\left(\frac{1-u}{1+u}\right)^m.
$$

Indeed the two exponentials give their contraction by summing half-integral modes. The incoming and outgoing single excitations either pair directly or contract against their respective linear factors in the normal-ordered exponentials. The second sphere has matrix

$$
K^r(I-2\gamma\otimes\gamma)
 +rK^{r-1}(v^{-3}\gamma\otimes h-v^{-1}h\otimes\gamma)
 +\tfrac{r(r-1)}2 K^{r-2}v^{-4}h\otimes h,
 \qquad K=-\frac{c}{v(1-v^2)},
$$

times $2^{-4}$. In fact each current contracted against the exponential at 1 gives $K$. The external half-oscillators give the remaining terms by taking the $r$th derivative at $s=0$ of

$$
e^{sK}\left[I+2(\gamma+\tfrac12 s v^{-1}h)
                 \otimes(-\gamma+\tfrac12 s v^{-3}h)\right].
$$

There are no current self-contractions.

Take the entrywise contraction of the two matrices. Equivalently use the trace of the first against the transpose of the second in the invariant pairing. The single-oscillator factor of that pairing is proportional to the standard metric, so its normalization cancels. After extracting $K^r$ the result is

$$
B_m=40+4m^2+r(1-y)(7/y-7)-r(r-1)(1-y)^2/y
  +mu(14+2r(1-y)/y)+(m/u)(14-2r(1-y)).
$$

Here $mu$ denotes the product $m\,u$. This factorization is polynomial after multiplying back by $K^r$, even for $c=0$. Let $R_m$ be the even-in-$u$ part of $((1-u)/(1+u))^m B_m$. The signed shell sum pairs opposite $m$'s, exactly producing this even part. Including the scalar factors and the shell moments gives

$$
W(x,y)=\frac{4096}{2^{24}}x^{-8}y^{-5}(1-y)^{-10}
               (2R_4+16R_2-18R_0).
$$

## 7. Sum and check

Let $H=U+W$. The other two choices of distinguished position are related by the Möbius transformations $z\mapsto1-z$ and $z\mapsto z/(z-1)$. The weight-two inputs at the three matched points are quasi-primary, with net factors one. Thus

$$
F(x,y)/S_2=H(x,y)+H(1-x,1-y)
      +(x-1)^{-16}(y-1)^{-20}H(x/(x-1),y/(y-1)).
$$

At $x=2$, writing $s=y-2$, the exact result is

$$
\frac{y^{10}(1-y)^{10}}{S_2} F(2,y)
 =-\frac{s^6}{4096}(300+600s+390s^2+90s^3+5s^4).
$$

The left side is a polynomial of degree at most ten, since this holds for the first term and the two changes are its degree-ten polynomial transforms. The script checks eleven distinct values in exact rational arithmetic. The sixth coefficient of $F(2,y)/S_2$ is $-75/1048576$. This establishes the claimed test, hence the obstruction in §1 subject to the preceding arguments.

**Scope.** These are proposed obstructions to the particular collision identities, not a counterexample to the missing-direction assertion. In the reference the latter assertion is true.
