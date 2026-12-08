# Can the Moonshine function vanish at zero?

**Proved in Lean.** [NoZero](VOAProof/NoZero.lean) proves that the ordinary Moonshine function cannot tend to zero at cusp zero for any symmetry admitting a move in this project. For a move with no current in the first twist, the lowest weight is therefore exactly $1-1/N$. The proof uses the ordinary Moonshine theorems of LeanVOA. It needs no list of conjugacy classes. The [verification record](VOAProof/verification.txt) includes the dependencies of the final theorems.

This settles the weight question in the [route problem](README.md). The comparisons of products between sectors and the identification of the group are separate questions.

## The idea in ordinary language

A symmetry gives a way of counting the states in Moonshine. States can cancel in this count. The resulting function is extraordinarily rigid. Once we know where it becomes infinite and where it becomes zero, we can sometimes reconstruct it up to a constant.

Suppose the count tends to zero at a particular boundary point. We reconstruct the whole function on that assumption. In the reconstruction there is a term that cannot cancel. In Moonshine the very same term counts states in an empty room. Those two counts are incompatible.

The hard part is finding the places where the function can become infinite. We use the fact that counting with a symmetry and counting with its powers are related by polynomial identities. A large pole in the wrong place would force another one in a simpler place.

## The theorem and its inputs

Let $g$ have order $N>1$ and admit a move under the [cyclic rule](VOAProof/Orbifolds.lean) from the concrete Moonshine algebra. Write $T=T_g$ for its ordinary McKay–Thompson function, normalized by

$$
T(\tau)=q^{-1}+0+O(q),\qquad q=e^{2\pi i\tau}.
$$

The claim is that $T(-1/\tau)$ cannot tend to zero as $\operatorname{Im}\tau\to\infty$. Consequently if the move has no currents in its destination, the first twisted weight must be $1-1/N$.

We use three facts from [LeanVOA](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/VOA/Moonshine). Each function is a [normalized Hauptmodul](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/MoonshineLRConwayNortonFinal.lean) for a determinant-one group containing some $\Gamma_0(M)$. The functions satisfy [complete replication](https://github.com/Fedor-Popov/Lean_VOA/blob/v1.1/VOA/Moonshine/MoonshineCNRationalTraces.lean). Coprime powers give the same function. In particular the coefficients are real, since the traces of an inverse finite-order operator are complex conjugates. We use the compactified modular curve interpretation of a Hauptmodul. Each value has one preimage on the quotient.

The move supplies a positive lowest twist on the $1/N$ grid for every nonidentity power. Its true order $n$ can be smaller than $N$. The argument keeps the denominator $N$ throughout. No assertion of type zero with the smaller denominator is needed.

## 1. Two consequences of the trace calculation

Put $S\tau=-1/\tau$. For a nonidentity power $a$ of $g$ write $U=T_a$. At infinity write

$$
U(S\tau)=e^{-2\pi i k\tau/M} F(e^{2\pi i\tau/M}), \qquad F(0)\ne0,
$$

with $M$ a positive integer period, $k$ integral and $F$ holomorphic in the open disk. This is the Laurent expansion at a cusp. In the pole case the cusp is equivalent to infinity, so a real affine change of coordinate gives the expansion directly. More precisely there is a positive real $r$ with

$$
U(S\tau)=e^{-2\pi i r\tau} F_0(e^{2\pi i r\tau}).
$$

Indeed a symmetry composed with $S$ fixes infinity and acts by $\tau\mapsto r\tau+b$. The displacement $b$ is absorbed into the coefficients.

The [energy limit](VOAProof/PoleWeight.lean) gives lowest weight $h=1-k/M$. The full coefficient comparison gives, as formal series in $X$ with $X=e^{2\pi i\tau/(NM)}$,

$$
\frac{F(X^N)}{F(0)}
 =\frac{\sum_{j\ge0}d_j X^{Mj}}{d_0}.
\tag{1}
$$

Here $d_j$ counts the twist at $h+j/N$. The common-denominator version of this step needs care. In [ReadCharacter](VOAProof/ReadCharacter.lean) replace every series on the twist grid by its substitution $X\mapsto X^M$ and every series on the cusp grid by its substitution $X\mapsto X^N$. The numerical identities along the sequence are unchanged. Clearing the two convergent scalar denominators gives a convergent series vanishing on a sequence accumulating at zero, hence the zero series. The formal energy recurrence now uses increments $1/(NM)$ and determines every coefficient relative to the first. This does not presume convergence of the twisted character.

Two conclusions follow.

* **Period.** Since $h\in (1/N)\mathbb Z$, the leading exponential has period $N$. Equation (1) gives that same period for the entire function $U(S\tau)$.
* **Growth at zero.** In the pole case $r=1-h=b/N$ for some positive integer $b$. Comparing with the expansion in steps of $r$ gives $b\mid j$ whenever $d_j\ne0$. The [spacing proof](VOAProof/ExactSpacing.lean) first shows $b\mid N$ using the Virasoro relations. It then shows $a^{N/b}=1$ by acting on a bottom vector. Thus $n\mid N/b$ and $r\le1/n$. For the identity power the usual $J$ function gives equality directly.

For $T$ itself the period implies invariance under $\Gamma_0(N)$. We already have $\Gamma_0(M)$ for some $M$. We can now use the lower unipotent of step $N$ by conjugating the translation by $S$. Given a matrix in $\Gamma_0(N)$ with first column $(a,c)$, add a multiple of the lower row to the upper to make $a$ a unit modulo $M$. This is possible prime by prime because $(a,c)=1$. Then a lower row operation of step $N$ makes $c$ divisible by $M$, since $\gcd(N,M)$ divides $c$.

## 2. Replication bounds every pole

At a reduced rational cusp $a/s$ with $s>0$, take a matrix in $\mathrm{SL}_2(\mathbb Z)$ with first column $(a,s)$. Define $\lambda(U,a/s)$ to be zero if $U$ is bounded there, and otherwise the positive exponential growth rate after that change of coordinates, in units of $2\pi\operatorname{Im}\tau$. Different choices of the second column change only a translation. Each function has bounded rates, since a congruence subgroup has finitely many cusps.

For every power of order $n$, we claim

$$
\lambda(U,a/s)\le s/n.
\tag{2}
$$

Here is a way of avoiding a choice of maximal cusp. Suppose $n\lambda>s$. Write $r=\lambda(U,a/s)$. The case $s=1$ is excluded by the preceding bound. Choose a prime $p\mid s$ and use replication

$$
P_p(U(\tau))=T_{u^p}(p\tau)+\sum_{j=0}^{p-1}U((\tau+j)/p),\qquad U=T_u,
$$

where $P_p$ is monic of degree $p$. The left side has rate $pr$. At least one term on the right must grow that fast. Cancellation can only strengthen this requirement.

After either substitution the scale factor is the square of the common divisor of the new first column divided by the determinant $p$. To see this, complete the primitive column to a unimodular matrix and factor it out on the left. What remains is upper triangular.

There are only two possibilities.

* A summand indexed by $j$ reaches rate $pr$. Its column $(a+js,ps)$ is primitive, so the unscaled rate at that cusp is at least $p^2r$. The order is unchanged.
* The first term reaches rate $pr$. Its column $(pa,s)$ has common divisor $p$, so the rate at denominator $s/p$ for the new power is at least $r$. Its order is at least $n/p$.

In either case we have another violation, with the ratio of rate to denominator multiplied by at least $p$. At each step the ratio at least doubles. This contradicts boundedness of the rates over the finitely many powers, proving (2).

On $X_0(N)$ a cusp can be represented with denominator $s\mid N$. Its width is $N/\gcd(s^2,N)$, obtained by conjugating a translation. Its pole order is therefore at most

$$
\frac{s}{\gcd(s^2,N)}=\frac1{\gcd(s,N/s)}.
$$

So every pole is simple and occurs at an **exact divisor**, meaning $\gcd(s,N/s)=1$. At such a denominator there is only one cusp. The Lean proof gives a direct construction. Put $d=\gcd(N,c)$ for the original denominator $c$. Solve $u(N/d)a+v(c/d)=1$ by Bézout. We can adjust $v$ by multiples of $(N/d)a$ until it is coprime to $N$. Then $(Nu,v)$ completes to a matrix in $\Gamma_0(N)$ and sends the denominator to $d$. At an exact divisor two representatives differ by a level symmetry and a translation, found by one more Bézout calculation.

For the order bound, Lean needs only that the displayed width is a period. If the leading rate is positive, translating by that period leaves its nonzero leading coefficient fixed. Thus the product of rate and period is a positive integer. Inequality (2) forces it to equal one.

## 3. What a zero would imply about the symmetries

Suppose now that $T$ tends to zero at cusp zero. It has no zero in the upper half-plane. Its poles form one orbit of infinity, and its zeros one orbit of zero, under the full group $G$ of determinant-one symmetries. This follows already for the Hauptmodul group. Enlarging to the full symmetry group does not identify distinct values.

Write $H=\Gamma_0(N)$, and identify matrices up to scalar in their actions. For an exact divisor $e$ use an Atkin–Lehner matrix

$$
W_e=\frac1{\sqrt e}
\begin{pmatrix} Ae&B\\N&De\end{pmatrix},
\qquad ADe-B(N/e)=1.
$$

We recall the elementary matrix rules used here. Such matrices exist by Bézout. They normalize $H$, and choices differ by left multiplication by $H$, as seen by multiplying by the inverse. Their cosets multiply by symmetric difference of the sets of full prime powers dividing $e$. Indeed for coprime exact divisors the product has the same divisibility pattern with determinant the product before normalization, while a square is in $H$. In the general matrix pattern the lower left entry may be any multiple of $N$. On exact cusp denominators $W_e$ toggles the full prime powers in $e$. This follows by applying the matrix to a primitive column and cancelling common factors prime by prime. In particular it takes infinity to denominator $s=N/e$ and zero to denominator $e$.

For each pole at denominator $s$ we may choose a symmetry with the same image of infinity as $W_e$, by multiplying on the left by $H$. It must have the form $W_e L_t$ where $L_t$ is translation by a real $t$. Indeed after removing the primitive column both matrices are affine with the same slope $e$, since the pole has order one and width $e$. The stabilizer of infinity consists exactly of integral translations by the leading term $q^{-1}$. This also proves that these representatives exhaust the left cosets $H\backslash G$: two choices taking infinity to the same point differ on the right by an integral translation, which $W_e$ conjugates into $H$.

Real coefficients imply that reflection $\tau\mapsto-\bar\tau$ conjugates the symmetry group to itself. The reflected $W_e$ is again in $HW_e$. Hence both $W_e L_t$ and $W_e L_{-t}$ are symmetries. Thus $2t$ is integral.

There is a shorter way to do this step in coordinates. Choose $\delta$ with bottom row $(s,e)$, possible because $s$ and $e$ are coprime. Then $W_e$ acts by $\delta(e\tau)$. Reflection changes the two off-diagonal signs in $\delta$. The reflected matrix times $\delta^{-1}$ has lower left entry $-2se=-2N$, so the two give the same function. In the resulting real cusp coordinate the comparison reads $T(\delta\tau)=T(\tau/e+b)$. Conjugating gives the identical formula with $-b$. The leading term now makes $2b$ integral. This is the proof in Lean.

### Excluding a half translation

Suppose $t=1/2$ modulo integers. The inverse symmetry sends infinity to the cusp obtained by shifting a rational of exact denominator $s$ by $-1/2$. Its reduced denominator $s'$ must satisfy

$$
\frac{N}{\gcd((s')^2,N)}=e(s/s')^2.
$$

Indeed the absolute lower left entry of a determinant-one matrix taking infinity to a simple pole is its reduced denominator times the square root of the cusp width. The inverse has the same absolute lower left entry. A reduced denominator outside the divisors of $N$ labels the same denominator class as its gcd with $N$. If $s$ is odd then $s'=2s$. The new denominator must represent an exact cusp, so its width is either $e$ or $e/2$, contradicting $e/4$. If $s$ is twice an odd number then $s'=s/2$ and the width is $2e$, contradicting $4e$. Thus $4\mid s$ and $e$ is odd.

Every other pole must now also have even exact denominator. Otherwise applying this inverse symmetry first acts by $W_e^{-1}$, preserving odd exact denominators, then shifts by a half. The rational before the shift need only have **odd reduced denominator**, as its cusp has odd denominator on $X_0(N)$ and $4\mid N$. The shifted denominator is divisible by two exactly once. Its cusp cannot be exact.

Consequently all the representatives use odd $e$. The translation $L_{1/2}$ normalizes $H$ when $4\mid N$ and commutes modulo $H$ with each such $W_e$. For the latter assertion conjugate $L_{1/2}$ by the displayed matrix. The lower left entry becomes $-N^2/(2e)$, the upper right becomes $A^2e/2$, and the diagonal entries are $1\mp AN/2$. Right multiplication by $L_{-1/2}$ gives an element of $H$.

So $L_{1/2}$ normalizes $G$. It acts on the Hauptmodul coordinate by a Möbius map fixing infinity. The first two Laurent coefficients give exactly $T\mapsto -T$. It must therefore preserve the zero orbit.

But no representative can carry zero to the cusp of $1/2$. To see this, decompose the group as $HW_e L_t$. The odd part of the cusp denominator of $W_e L_t(0)$ is $e$, whether $t$ is zero or a half. At an odd prime the starting denominator is a unit and the matrix inserts exactly the prime powers in $e$. Thus reaching $1/2$ requires $e=1$. That coset is $H$ itself, which separates zero and $1/2$ since $4\mid N$. This contradiction excludes every half translation.

**How Lean proves the sign change.** The proof avoids constructing the compactified quotient. Consider
$$
P(\tau)=T(\tau)+T(\tau+1/2).
$$
It is holomorphic and invariant under $H$. At a pole with width $w$, the half translation is equivalent modulo $H$ to shifting the cusp coordinate by $w/2$. Thus the two leading terms cancel and the sum tends to zero. If only the shifted argument appears to have a pole, interchange the two terms and use the same calculation. At every other cusp both terms have finite limits. The weight-zero theorem in mathlib makes $P$ constant. Its limit at infinity is zero. Hence the sign change.

The proof of separation uses only the two columns of a symmetry. Reduce its first column to the standard pole with bottom row $(s,e)$. The second column gives the image of zero. The half-integral displacement forces the odd number $e$ to divide the denominator of this image, even after restoring the level matrix. Reaching $1/2$ would force $e=1$. At that width the standard matrix already belongs to $H$, and the displacement is integral.

## 4. The missing coefficient

It follows that $G/H$ consists of an Atkin–Lehner subgroup $E$. On $X_0(N)$ the poles have denominators $N/e$ and the zeros have denominators $e$, for $e\in E$. These lists are disjoint, so $N\notin E$. All the zeros have the same multiplicity by symmetry. Since a function on a compact curve has equally many zeros and poles counted with multiplicity, the zeros too are simple.

Use the modular discriminant

$$
\Delta(\tau)=q\prod_{m\ge1}(1-q^m)^{24}.
$$

For $d\mid N$, the form $\Delta(d\tau)$ has weight twelve on $H$, never vanishes inside, and has order

$$
\frac{N}{\gcd(s^2,N)}\frac{\gcd(s,d)^2}{d}
$$

at denominator $s$. The second factor is the same triangular matrix calculation used in (2), now with determinant $d$. The weight factor is removed by the slash operation.

For each exact divisor $e$ build exponents $v_e(d)$ as a product over $p^a\Vert N$ of entries indexed by $\operatorname{ord}_p d$. Unlisted entries are zero.

| Local choice | Entry $p$ at index | Entry $-1$ at index |
|---|---:|---:|
| $p\nmid e$ | $0$ | $1$ |
| $p\mid e$ | $a$ | $a-1$ |

The product $D_e=\prod_{d\mid N}\Delta(d\tau)^{v_e(d)}$ has the same weight for every $e$, since the sum of exponents is $\prod_{p\mid N}(p-1)$. In the order formula the local pair cancels at every index except the chosen end. There its contribution is $p^{a-1}(p^2-1)$. Thus $D_e$ has order

$$
K=\prod_{p^a\Vert N}p^{a-1}(p^2-1)
$$

at denominator $e$ and zero order at every other cusp. Comparing divisors and then leading coefficients gives

$$
T^K=\prod_{e\in E}D_e/D_{N/e}.
$$

After removing the leading power of $q$, the linear coefficient on the left is zero because the constant coefficient of $T$ is zero. On the right it is $-24B$, where

$$
B=\sum_{e\in E}\bigl(v_e(1)-v_{N/e}(1)\bigr).
$$

Here is why $B$ is strictly positive even though its summands can have either sign. Identify the exact divisors with a binary vector space, one bit per prime. Divide $v_e(1)$ by $\prod_{p\mid N}p$. The resulting function $b$ is a product of two-entry functions $(1,t_p)$, with $t_p=-1/p$ for $a=1$ and $t_p=0$ for $a>1$. Its unnormalized Fourier coefficient at **every** sign character $\chi$ is positive,

$$
\widehat b(\chi)=\prod_p (1+\chi_p t_p)>0.
$$

Summing $b$ over $E$ keeps only the characters trivial on $E$. Subtracting the sum over the translate by $N$ multiplies each surviving coefficient by $1-\chi(N)$. These multipliers are nonnegative and at least one is positive, since $N\notin E$. Hence $B>0$, the desired contradiction.

## How to check the argument in Lean

There is a useful shortcut in the last step. We can dispense with counting zeros on the compact curve. Put $U=\prod_{e\in E}(D_e/D_{N/e})$. Consider $T^K/U$. Inside the upper half-plane the denominator never vanishes. At a pole of $T$ the leading rates cancel. At every cusp where $U$ vanishes we know that $T$ vanishes, so its order is at least one in the local coordinate. That is already enough to bound the quotient there. At every other cusp both the numerator and the reciprocal of the denominator stay bounded. The weight-zero theorem makes the quotient constant, and the leading coefficient gives one. This argument needs neither a list of all zeros of $T$ nor a proof of their multiplicities in advance.

| Part | What the files establish |
|---|---|
| Comparing two grids | [CommonGrid](VOAProof/CommonGrid.lean) compares the series and proves the period in the bounded case. [LevelMoon](VOAProof/LevelMoon.lean) proves the level reduction. |
| Controlling growth | [CuspRates](VOAProof/CuspRates.lean), [ReplicationBound](VOAProof/ReplicationBound.lean) and [SimplePoles](VOAProof/SimplePoles.lean) prove (2) and the restriction to simple poles at exact divisors. |
| Removing the shift | [HalfPhase](VOAProof/HalfPhase.lean), [EvenPoles](VOAProof/EvenPoles.lean), [OddFunction](VOAProof/OddFunction.lean) and [NoHalf](VOAProof/NoHalf.lean) prove the successive restrictions in section 3. |
| Constructing the comparison function | [FirstTerm](VOAProof/FirstTerm.lean) gives the weight-zero argument and reads the linear coefficient of the discriminant. [DeltaOrder](VOAProof/DeltaOrder.lean) computes the order at every cusp after dilation. |
| Separating the cusp denominators | [PrimeMarks](VOAProof/PrimeMarks.lean) treats each full prime power as one sign. [UnitOrder](VOAProof/UnitOrder.lean) constructs the product by induction over the primes and applies the strict inequality in [SignGap](VOAProof/SignGap.lean). |
| Connecting the geometry to the product | [PoleGroup](VOAProof/PoleGroup.lean) proves closure of the pole labels and finds the necessary zeros. [NoZero](VOAProof/NoZero.lean) puts the estimates together and gives the lowest weight. |

For the analytic background see the [LeanVOA Moonshine files](https://github.com/Fedor-Popov/Lean_VOA/tree/v1.1/VOA/Moonshine) and mathlib on [Fourier expansions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/QExpansion.html) and [weight-zero modular forms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ModularForms/NormTrace.html).
