# Half density forces an actual involution when a current is missing

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

**Private proof for independent checking.** The proposed rank argument works. There is a stronger conclusion. One missing oscillator forces parity for every field, including fields of arbitrarily high weight. The argument uses only finitely many modes at a time.

## Statement

Let $`V`$ be a complex VOA of CFT type with a nondegenerate normalized invariant symmetric form $`B`$. Let $`U`$ be a conformal vertex subalgebra on which $`B`$ restricts nondegenerately. Write $`W=U^\perp`$, $`v_n=\dim V_n`$, $`u_n=\dim U_n`$. Suppose $`W_1\ne0`$. Put $`J=1`$ on $`U`$ and $`J=-1`$ on $`W`$.

Suppose $`v_n>0`$ eventually and $`v_{n+1}/v_n\to1`$. Then

```math
\limsup_n u_n/v_n\le\tfrac12.
```

**Equality forces $`J`$ to be an automorphism of $`V`$.** In particular $`U=V^J`$ exactly. The same bound and rigidity hold with the hot character limsup in place of the grade limsup, assuming finite characters at every real $`0<q<1`$. The character version needs no adjacent-grade asymptotic.

For unitary $`V`$ it suffices that $`U`$ be PCT stable. No simplicity, regularity, finite generation or finite index hypothesis on $`U`$ needs to be supplied. The proof below uses the bilinear form throughout, without a real structure or positivity hypothesis.

If $`U_1=0`$, equality makes the entire current Lie algebra abelian, because the bracket of two odd currents is even. For strongly rational holomorphic $`V`$ this excludes central charges 8 and 16, and at 24 identifies $`V`$ with the Leech lattice VOA by [Dong and Mason, Theorems 1–3](https://arxiv.org/abs/math/0203005). Here the first two theories have nonabelian currents. The usual scalar modular characters in these three charges have adjacent coefficients of ratio tending to one, for example by the leading Rademacher term. At 24 only the coefficients of $`j`$ matter. One may use the hot version directly for a thermal question.

Moreover at 24 the **pair** is conjugate to $`(V_\Lambda,V_\Lambda^+)`$. Indeed $`J`$ negates all Heisenberg generators. Composing with a fixed standard lift $`\theta`$ of lattice negation fixes them pointwise, hence acts by a scalar on each momentum ground line and by the same scalar on its Fock descendants. The nonzero leading product from each pair of momentum lines to the sum line makes these scalars a lattice character $`\chi`$. Take a character square root $`\rho`$ on a lattice basis. Since $`\theta`$ inverts characters, $`\chi\theta=\rho\theta\rho^{-1}`$.

## 1. One oscillator fills the complement up to negligible rank

The modes of $`U`$ preserve $`W`$ by the invariant form identity, since their transposes are combinations of modes of $`U`$. Skew symmetry and translation then give $`w_mU\subset W`$ for every $`w\in W`$. All weight spaces of $`W`$ are nondegenerate. Choose $`x\in W_1`$ with $`b=x_1x\ne0`$, identifying vacuum multiples with scalars. Indeed $`L(1)V_1=0`$ by adjunction and $`b=-B(x,x)`$. We have

```math
[x_i,x_j]=i b\,\delta_{i,-j}I .
```

For $`r>0`$, $`x_{-r}`$ is injective. If it killed $`v\ne0`$, apply $`x_r^{m+1}`$ where $`m`$ is the last exponent with $`x_r^m v\ne0`$. The commutator gives a contradiction. Thus $`u_n+u_{n+1}\le v_{n+1}`$. Translation injects positive weights into the next weight by the elementary positive-energy $`\mathfrak{sl}_2`$ relations. For instance if $`L(-1)v=0`$ in weight $`h>0`$ and $`m`$ is the last nonzero lowering exponent, commuting $`L(-1)`$ past $`L(1)^{m+1}`$ gives $`(m+1)(2h-m)L(1)^m v=0`$, impossible as $`m\le h`$. Consequently $`2u_n\le v_{n+1}`$ for $`n>0`$.

At equality one can center grades $`N`$ along a sequence such that for every fixed integer $`a`$,

```math
v_{N+a}/v_N\longrightarrow1,\qquad
u_{N+a}/v_N\longrightarrow\tfrac12 .
```

Indeed along a maximizing sequence this holds at every fixed forward shift by translation. For the $`r`$th new center take a sufficiently late such grade plus $`r`$, making all the estimates for offsets $`-r,\dots,r`$ accurate to $`1/r`$.

For maps with any one fixed degree shift, identify maps whose difference on $`V_{N+a}`$ has rank $`o(v_N)`$ for every fixed $`a`$. This is a linear equivalence compatible with sums and composition, since shifts are fixed and rank cannot increase under composition. Restrictions to $`U,W`$ mean composition with the corresponding projections. The vacuum identity survives. We do **not** multiply infinite series in this quotient.

Alternatively put $`v(q)=\sum v_n q^n`$, $`u(q)=\sum u_n q^n`$. The oscillator injection gives $`q u(q)\le v(q)-u(q)`$. Along any hot sequence saturating the resulting half bound use negligible weighted rank

```math
\sum_n q^n\operatorname{rank}(A|_{V_n})=o(v(q)).
```

The same composition rule holds since each shift costs at most a fixed power of $`q`$. In either version $`x_{-r}U`$ fills $`W`$ up to negligible codimension for every fixed $`r>0`$.

Here is a direct substitute for block inverses. Fix $`r>0`$ and $`i>0`$ different from $`r`$. On $`u\in U`$ impose the two linear membership conditions

```math
x_i u=x_{-r}v_+,\qquad x_{-i}u=x_{-r}v_-,\qquad v_\pm\in U .
```

Each costs at most the negligible codimension just found at the appropriate target grade. Since $`x_{\pm i}`$ commute with $`x_{-r}`$,

```math
i b\,u=x_{-r}(x_i v_- -x_{-i}v_+)\in x_{-r}W .
```

It follows that $`x_{-r}W`$ contains almost all $`U`$. Their dimensions agree to the same precision by injectivity, so the projection to $`W`$ of $`x_{-r}W`$ has negligible rank. Transposition gives the same result for $`x_r`$ since $`x_{-r}^{\mathsf T}=-x_r`$, $`J^{\mathsf T}=J`$ and transposition preserves rank with a fixed shift. Thus, in the quotient,

```math
Jx_iJ=-x_i\qquad(i\ne0).
```

This also checks the original block argument. For negative $`k`$ the block $`Q_k\colon U\to W`$ is invertible modulo negligible rank by choosing a partial inverse on its image. The other off-diagonal block $`P_k`$ is invertible there too by injectivity of the full creation map and near equality of the two dimensions. Indeed the preimage under $`x_k|_W`$ of $`W`$ injects into $`W/x_k U`$. The positive modes follow by transpose. Factoring $`P_k`$ and $`R_k`$ on the left of the same difference in the two commutator equations gives $`R_k=0`$, with no exchange of factors.

## 2. Two finite differences detect the oscillator commutator

Fix homogeneous $`w\in W`$ and write

```math
D_m=\tfrac12(w_m+Jw_mJ).
```

It preserves the two summands and annihilates $`U`$ exactly. For each integer $`t`$, the maps

```math
[D_{t-i},x_i]\qquad(i\ne0)
```

are polynomial in $`i`$ in the quotient, of degree at most some $`d`$ depending only on $`x,w`$. Indeed take the odd part under conjugation by $`J`$ of

```math
[w_{t-i},x_i]=-\sum_{\ell\ge0}\binom{i}{\ell}(x_\ell w)_{t-\ell}.
```

This is finite even for negative $`i`$. The coefficient maps for a given $`t`$ have one common shift.

Fix $`k=-1`$ and any integer $`s`$. For nonzero $`i,j`$ form the array of maps in the quotient

```math
A_{ij}=D_{s-i-j-k}x_i x_j x_k|_U .
```

All entries have the same source and degree shift. For each fixed $`j`$ this is polynomial in $`i`$ of degree at most $`d`$. Indeed $`x_jx_k`$ preserves the two summands in the quotient, so $`D`$ kills its image on $`U`$. We may replace $`D x_i`$ by the commutator above with $`t=s-j-k`$. But

```math
A_{ij}-A_{ji}=i b\,\delta_{i,-j}\,D_{s-k}x_k|_U .
```

Take the $`(d+1)`$st forward difference in each variable on the rectangle

```math
1\le i\le d+2,\qquad -2d-3\le j\le-d-2.
```

The difference in $`i`$ kills $`A_{ij}`$ and that in $`j`$ kills $`A_{ji}`$. On the right only the corner $`(d+2,-d-2)`$ survives, with difference coefficient one. Therefore $`(d+2)b\,D_{s-k}x_k|_U=0`$ in the quotient. This step uses finitely many fixed shifts even for large $`d`$.

Since $`x_kU`$ fills $`W`$ up to negligible codimension, $`D_{s-k}`$ vanishes there as well. Vary $`s`$. **Every mode of every $`w\in W`$ is odd in the quotient.** The zero mode of the current presented no separate problem. No bound uniform in the weight of $`w`$ was used.

## 3. Returning to exact finite weights

For homogeneous states $`a,b`$ the identities

```math
[a_i,b_{t-i}]=\sum_{\ell\ge0}\binom i\ell(a_\ell b)_{t-\ell}
```

recover each coefficient by finite polynomial interpolation. In particular if every mode of $`a`$ vanishes in the quotient, then so do all modes of $`b_\ell a`$ and $`a_\ell b`$ for $`\ell\ge0`$.

There is no nonzero homogeneous such $`a`$. Otherwise take one of least weight $`h`$. Weight zero is impossible since the identity survives. Interpolation with the conformal vector gives $`L(1)a=0`$ by minimality. Pick $`b`$ of weight $`h`$ pairing nontrivially with $`a`$. Then $`a_{2h-1}b=(-1)^hB(b,a)\mathbf1`$ again contradicts survival of the identity.

For $`a,b\in W`$ homogeneous, every mode of $`a_\ell b`$ for $`\ell\ge0`$ is even in the quotient by interpolation. Its $`U`$ component already has even modes exactly. The $`W`$ component therefore has modes both even and odd, so it vanishes as an actual state.

For negative $`m`$ take homogeneous $`a,b,c\in W`$, with $`a`$ of weight $`h\ge1`$. Invariant adjunction gives

```math
B(a_m b,c)=(-1)^h\sum_{r=0}^{h}\frac{1}{r!}
B\big(b,(L(1)^r a)_{2h-m-2-r}c\big).
```

Each $`L(1)^r a`$ remains in $`W`$ and $`2h-m-2-r\ge h-1\ge0`$. Every term therefore vanishes by the singular products just proved. Hence all $`W`$ products with $`W`$ lie in $`U`$. All other parity rules were exact from the outset. The map $`J`$ fixes the vacuum and conformal vector, completing the proof.

## 4. A uniform gap for nonabelian currents

Under the unitary hypothesis and $`U_1=0`$, nonabelian currents give the explicit, possibly nonoptimal upper bound $`6/13`$ in either limsup. Choose noncommuting PCT-real currents $`x,y`$. They and $`[x,y]`$ are nonisotropic by definiteness on the real form.

Write $`t`$ for the maximizing density, $`d=1-2t`$, and normalize all dimensions by the ambient total. Use the same centering with $`t`$ in place of $`1/2`$, or the same character weighting. Suppress $`o(1)`$ throughout. Now $`x_{-1}U`$ misses at most $`d`$ of $`W`$. The two membership conditions in §1 cost at most $`2d`$ together. Therefore $`x_{-1}W`$ contains at least $`t-2d`$ of $`U`$. Since $`W`$ has size $`t+d`$, the condition $`x_{-1}w\in U`$ costs at most $`3d`$ on $`W`$. Likewise for $`y`$.

On $`U`$ impose that both ordered products of $`x_{-1},y_{-1}`$ return to $`U`$. The total cost is at most $`6d`$. Their commutator is $`[x,y]_{-2}`$, which maps all $`U`$ into $`W`$ and is injective. The surviving subspace is therefore zero, giving $`t\le6d`$ as claimed.

## 5. Failure without control of the radical

Keep a unitary holomorphic ambient example at charge 24, the lattice VOA of $`E_8^3`$. Choose a root $`\alpha`$ and grade momentum $`\lambda`$ by the integer $`a=(\alpha,\lambda)`$. All currents have $`|a|\le2`$. Take the sum of the vacuum Virasoro subalgebra and **all** sectors $`a>2`$. Charge addition makes this a conformal vertex subalgebra with no currents. The positive part lies in the radical of its restricted invariant form, since only opposite charges pair.

Its density tends to one half. To see this, fix a charge $`a`$. Translation of momenta by $`j\alpha`$ leaves oscillator words untouched and shifts the degree by the fixed integer $`ja+j^2`$. For any $`M`$, take $`M`$ distinct positive $`j`$ and a common upper bound $`C`$ on their shifts. Add enough copies of a fixed free oscillator of degree one in each image to reach degree $`n+C`$. This gives $`M`$ injections of the charge-$`a`$ space at degree $`n`$ with disjoint target charges. Thus its upper fraction is at most $`1/M`$ by adjacent-grade growth. Every bounded strip is negligible. Momentum negation pairs the remaining halves. The Virasoro summand is itself in the negligible strip.

This example has nonabelian currents in the ambient VOA. Dropping both PCT stability and nondegeneracy would therefore invalidate even the abelian conclusion. The proof of rigidity uses a missing nonisotropic current in an essential way. It makes no assertion here for a current-free ambient VOA.
