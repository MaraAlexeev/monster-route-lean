# Reading a symmetry at two temperatures

## What the question means

Imagine a stack of rooms. The bottom room contains just one object. The higher rooms can contain enormous collections. The rules of Moonshine let us move between rooms, and a symmetry acts within each room.

One way to count a room is to count everything in it. Another is to count with the symmetry switched on. For example, if the symmetry reverses some directions and leaves the others alone, we subtract the number reversed from the number left alone. A pair of objects that trade places contributes zero. In general the count is a sum of complex numbers called a trace.

There are two quite different uses for the same symmetry. We can switch it on while counting the old rooms, or use it to build a new stack with its own floor. We would like to learn the height of that floor just by counting in the old stack.

Give higher rooms smaller weights. At low temperature those weights decay very fast, so the floor is easy to see. At high temperature many rooms contribute. The remarkable fact is that **a hot count in the old stack tells us the cold answer in the new one**.

Lean proves this by comparing the same array of numbers in two directions. The precise result below uses a sequence of temperatures.

## Counting with a symmetry

Write $V_m$ for the ordinary space of weight $m$. For an automorphism $g$ of finite order put

$$
A_g(q)=\sum_{m\ge0}\operatorname{Tr}(g\mid V_m)q^m.
$$

For Moonshine this is $qT_g(q)$, where $T_g$ is the McKay–Thompson series, beginning with $q^{-1}$. [The coefficient comparison](VOAProof/TwiningTrace.lean) uses the actual LeanVOA definitions.

A second count inserts the energy, multiplying each coefficient by $m$. It is $q A_g'(q)$. Both series converge for $|q|<1$. The absolute value of each trace is at most the dimension of its room. Termwise differentiation is justified inside a slightly smaller disk. The ratio

$$
B_g(q)=\frac{q A_g'(q)}{A_g(q)}
$$

is the analogue of a mean energy wherever the denominator is nonzero. The counts can have either sign, so the usual probability interpretation would be misleading.

### Why a whole family of traces helps

Allow another operation $v$ in the count. Use its part that preserves the room. Write $F(v)$ for the resulting series. Two special choices already give the two counts above. The vacuum $\mathbf1$ does nothing and the conformal vector $\omega$ measures energy.

A round trip between two rooms can be counted starting at either end. If the first operation has phase $a$ under $g$, moving it past $g$ in the trace picks up that phase. Each repetition moves the starting level by the same amount. Summing these contributions produces the [inserted Ward identity](VOAProof/InsertedWard.lean). In one direction each winding contributes $a$, in the other $a^{-1}$.

The coefficients in these equations converge because all phases have absolute value one. That fact will let us substitute numerical temperatures even though we have made no convergence claim for the other traces $F(v)$.

### Why the equations determine the ratio

Work in a sufficiently large finite window of ordinary grades. At $q=0$ all the winding terms disappear. The remaining rows are the ordinary Zhu circle relations. We may take the first input of a circle to be a phase vector, since the symmetry preserves each grade. The circles and the vacuum span this window by the [one-dimensional Zhu argument](Traces.md).

Suppose a formal solution vanishes on the vacuum throughout. Its constant coefficient vanishes on every circle, hence everywhere in the window. The same reasoning kills the next coefficient, since all winding terms involve only earlier coefficients. Induction gives zero.

[Elimination](VOAProof/TwiningRows.lean) now supplies finitely many rows and two convergent scalar series $d,c$, with $d$ nonzero as a formal series, such that

$$
d F(\omega)=c F(\mathbf1).
$$

This equation holds for the formal traces. It also holds for every numerical solution of those rows after evaluating their coefficients. Only $d,c,A_g,q A_g'$ need to converge to compare the two statements.

A nonzero analytic function cannot vanish on an interval. Apply this to $d A_g$, whose second factor starts with $1$. We can choose a sequence of positive values $x$ tending to zero, with $d A_g$ nonzero at $q=e^{-x}$ throughout. Along that sequence [Lean proves](VOAProof/HotTrace.lean) that every numerical solution with nonzero vacuum has energy ratio $B_g(e^{-x})$.

## Why we may exchange the periods

Put $\tau=ix/(2\pi)$. Changing $\tau$ to $-1/\tau$ replaces $x$ by $4\pi^2/x$, so a very hot temperature becomes a very cold one. To prove the change of variables we work with the coefficients of the equations themselves. This avoids having to assume that the formal twisted traces converge.

Consider a phase $\eta=e^{2\pi i a}$, where $0\le a<1$ is rational. For $k=m+2$ the same array of complex numbers gives both coefficients, up to a known normalization and the factor $\tau^k$ from the change of variables.

$$
\frac{\eta^u}{(u\tau+v)^k},
\qquad (u,v)\in\mathbb Z^2\setminus\{(0,0)\}.
$$

Sum over $v$ first. Every row carries the single multiplier $\eta^u$. The Fourier expansion of the row gives the round trips with the symmetry switched on.

Sum over $u$ first. The multiplier now varies **inside** each row. Split the integers into residue classes modulo the order of $\eta$. Summing the roots of unity picks out one residue class in the Fourier expansion. This is exactly where the fractional steps of the twisted theory come from. The row through the origin gives a Bernoulli polynomial. The [calculation on the two axes](VOAProof/AxisExchange.lean) keeps that row, including its sign.

### The one dangerous rearrangement

Above weight two the whole array is absolutely summable. At weight two its absolute values have a divergent sum. Here is the [short way around the problem](VOAProof/PeriodSum.lean). Write $K(u,v)=(u\tau+v)^{-2}$, with $K(0,0)=0$. Exchange the two sums for

$$
\eta^u\bigl(K(u+1,v)-K(u,v)\bigr).
$$

Taking the difference gives cubic decay, enough for absolute summability in two dimensions. Shifting the index back in each iterated sum multiplies the original answer by $\eta^{-1}-1$. When $\eta\ne1$ we cancel that factor. When $\eta=1$ the problematic coefficient multiplies a zero-mode term that already vanishes in the trace equations. We need no rearrangement in that case.

### Matching the equations

The two sides count their initial terms differently. For a nonzero shift the [simple-pole equation](VOAProof/SimpleWard.lean) supplies exactly the missing endpoint. Translating the binomial polynomials in the double pole produces the same Bernoulli correction as the row through the origin. [The polynomial calculation](VOAProof/LambertRotation.lean) and [the two series evaluations](VOAProof/ReadSlope.lean) finish the match.

Consequently a cold solution, with square weight $j$ scaled by $\tau^{-j}$, satisfies the inserted equations at the hot temperature. This is the property called `rotates` in [TurnTemperature](VOAProof/TurnTemperature.lean).

## Reading the floor

At central charge 24 the vector of square weight two is $\omega-\mathbf1$. This subtraction explains both occurrences of $1$ below. For a strongly rational holomorphic source and a lowest irreducible twist of weight $h$, [Lean proves](VOAProof/ReadSlope.lean) that along a sequence as above,

$$
h-1=\lim_{x\to0^+}
  -\frac{x^2}{4\pi^2}\bigl(B_g(e^{-x})-1\bigr).
$$

The rotated energy ratio must equal the hot one, while the [cold energy theorem](Traces.md) reads the bottom weight of the twist. Any independent evaluation of the limit along the whole positive axis therefore determines $h$. The sequence qualification matters because the elimination divided by analytic functions that can have zeros.

This result tells us where to look for the energy of each particular symmetry. Identifying the destination with Moonshine also requires control of multiplication. The [reflection argument](Comparison.md) explains which products between sectors matter.

## Why a pole fixes the answer exactly

There is more information in the same argument. Imagine hearing a tune very slowly. From the first sound you can tell when it begins. From all the gaps between sounds you may be able to recover the tick of the clock that recorded it. Here both pieces of information matter.

The [comparison theorem](VOAProof/ReadCharacter.lean) reads every coefficient up to a common factor. Suppose the transformed energy ratio can be written as the quotient of two convergent series on the new grid. Clear denominators against the scalar solution. The difference vanishes at a sequence tending to the cold origin, so it vanishes identically. The trace of energy in level $j$ is its dimension times $h+j/N$. This gives a recurrence determining every dimension relative to the first.

For Moonshine, write $T_g(q)=A_g(q)/q$. Suppose that, with $y=4\pi^2/x$, we have

$$
T_g(e^{-x})=e^{ry}F(e^{-ry}),\qquad r>0,\quad F(0)\ne0.
$$

This is what happens when a symmetry of the modular function carries the cusp zero to infinity. A horizontal displacement merely changes the coefficients of $F$ by phases. Differentiation gives $h=1-r$. Since an allowed move puts $h$ on the grid, write $r=b/N$. Comparison of coefficients now says that **every occupied level above the bottom has index divisible by $b$**.

[Why must $b=1$?](VOAProof/ExactSpacing.lean) The Virasoro relations force a state one whole unit above the bottom when $h\ne0$. Hence $b$ divides $N$. Also every nonzero state of the old algebra acts by at least one nonzero mode on a chosen bottom vector. Otherwise the states annihilating that vector by all modes would form a nonzero proper ideal, by twisted associativity. The allowed indices of those modes record the phase of the state. The putative coarser spacing would therefore give $g^{N/b}=1$. The order is exactly $N$.

This proves the [Fricke weight](VOAProof/PoleWeight.lean) $h=1-1/N$. A finite nonzero cusp value instead gives $h=1$ by the same differentiation, so the first twist contains a current and the move returns to Leech.

### Why the function cannot tend to zero

LeanVOA proves that each ordinary Moonshine function is a normalized Hauptmodul. This means it gives a one-to-one coordinate on a compactified quotient of the upper half-plane. The [cusp argument](VOAProof/MoonCusp.lean) reduces the problem to excluding a zero limit at cusp zero. [The proof excluding this possibility](ZeroCusp.md) uses replication to locate the poles and the modular discriminant to recover a coefficient that cannot be zero. In Moonshine it counts the trace on the empty space of currents, so it must vanish. This contradiction gives the [weight theorem](VOAProof/NoZero.lean).

## When does a move return to Leech?

Picture a rectangle with opposite sides glued together. The proportions of the rectangle determine how much weight to give the higher rooms in our count. Turn the rectangle sideways. Sometimes the resulting count is exactly the original count with the scale changed by the order of the symmetry. This is the *Fricke* symmetry of the count.

**Theorem.** Let $g$ have order $N$ and admit a move from Moonshine under the [cyclic rule](VOAProof/Orbifolds.lean). Its destination is Leech if and only if the following equation **fails** as an identity of functions on the upper half-plane.

$$
T_g(-1/\tau)=T_g(\tau/N).
$$

If the identity holds, continuous symmetry stays absent. There is a second conclusion. Count each level of the first twisted space in units of the size of its bottom level. The numbers you get are precisely the original counts with the symmetry switched on, in the same order. In particular those traces must all be real and nonnegative.

More precisely, let $d_j$ be the dimension at weight $1-1/N+j/N$. Then

$$
\boxed{d_j=d_0\,\operatorname{Tr}(g\mid V_j)}\qquad(j\ge 0).
$$

This formula leaves $d_0$ undetermined. The theorem concerns a move that exists. It gives no existence test for moves.

### Proof

First suppose the destination has no currents. By the [return criterion](VOAProof/ReturnCriterion.lean), the first twist has no current either. We have excluded a zero limit at cusp zero, and a finite nonzero limit would give weight one. So the cusp is a pole. The weight formula fixes its rate at $1/N$. Since $T_g$ is a Hauptmodul, moving this pole to infinity gives

$$
T_g(-1/\tau)=T_g(\tau/N+b)
$$

for a real number $b$. We must determine $b$ before comparing coefficients.

The coefficients of $T_g$ are real. Reflecting across the imaginary axis therefore replaces $b$ by $-b$ without changing the answer. Thus $2b$ is a period. The leading term $q^{-1}$ forces that period to be an integer.

Suppose $b$ were an odd half-integer. We can take $b=1/2$ by periodicity. The displayed identity gives the symmetry $z\mapsto 1/2-1/(Nz)$. It takes infinity to $1/2$. At this new pole the rate would be $4/N$. Indeed, putting $\delta(t)=t/(2t+1)$, we have

$$
\frac12-\frac{1}{Nz}=\delta\left(\frac{Nz}{4}-\frac12\right).
$$

So $T_g(\delta(t))$ grows at rate $4/N$ as the imaginary part of $t$ tends to infinity. But the [replication bound](VOAProof/SimplePoles.lean) says that at denominator two the rate is at most $2/N$. This contradiction removes the half-period and proves the identity.

Conversely, suppose the identity holds. The comparison of logarithmic derivatives now gives the weight $1-1/N$. The [character comparison](VOAProof/ReadCharacter.lean) recovers every coefficient up to one common factor. This follows by comparing two power series with the same logarithmic derivative after clearing denominators. Their constant terms fix the factor, giving the boxed formula. In particular $d_1=0$, because Moonshine has no states of ordinary weight one. The first twist therefore has no current, which excludes a return to Leech.

[FrickeLaw](VOAProof/FrickeLaw.lean) contains the proof. The remaining question in this case is whether we can match **products** with Moonshine. Equal counts alone give no such matching.

The theorem about all destinations still needs the products between sectors and the other comparisons listed in the [proof status](README.md#what-still-needs-proof).
