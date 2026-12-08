# A rotation that tells the whole time

## The puzzle

Imagine a clock with two hands. One comes home after two ticks, the other after three. The clock as a whole takes six ticks to repeat. Neither hand shows the full period.

Now take the Leech lattice, a pattern of points in 24 dimensions. Turn it so that the pattern looks the same and no direction stays fixed pointwise. Each complex eigenvalue acts like the hand of a clock. The two-hand puzzle **cannot happen** here. Some hand always shows the full period. In fact every possible hand of full period occurs.

The reason has to do with the angles between the nearest points. We can use them to count how many pairs of opposite points a turn exchanges. Calculating that number in two ways rules out the last eleven possible exceptions.

Why care about clocks? In our problem we start from Moonshine, choose a symmetry, and make a new algebra. We want to know whether we have returned to the Leech lattice theory. If so, a second symmetry on the new algebra acts on its 24 currents just like a turn of the lattice. The clock result forces something very specific to appear in the first new sector. We can look for it using equations from Moonshine alone.

## The geometric theorem

Let $g$ preserve the integral Leech lattice and its inner product. Suppose $gx=x$ only for $x=0$. Let $n$ be its order. Then every primitive $n$th root of unity is an eigenvalue of its complexified matrix.

The proof needs neither a list of Conway group conjugacy classes nor a hypothesis on the energy of a twist.

### 1. What could the clocks be?

An integral matrix of finite order has a characteristic polynomial made up of cyclotomic factors. Write $d_1,\ldots,d_s$ for their orders, with repetitions. Then

$$
d_i>1,\qquad \sum_i\varphi(d_i)=24,\qquad
\operatorname{lcm}(d_1,\ldots,d_s)=n.
$$

We want $n$ itself among the $d_i$. The bound $d\le 2\varphi(d)^2$ makes the search finite. The proof of [whole blocks](../VOAProof/WholeSpectrum.lean) in this project uses the integrality of power traces and finite Fourier inversion.

There are 36,204 possible multisets. Of these, 2,256 already contain their period. The [quartic inequality](README.md) excludes 33,937 others. To recall why, take a shortest vector $x$, normalized to squared length four. For any signed power $b$ of $g$, put $t=(x,bx)$. The possible values lie in

$$
\{-4,-2,-1,0,1,2,4\}.
$$

The polynomial $t(t-1)(t-2)(t-4)$ is nonnegative there. The shortest vectors form a spherical 11-design, so its sum can be calculated from the spectrum. A negative prediction is impossible.

### 2. The five interior values suggest the right polynomial

Take one $x$ from each opposite pair and sum

$$
D(b)=\frac1{720}\sum_{\{\pm x\}} P((x,bx)),\qquad
P(t)=t(t^2-1)(t^2-4).
$$

The five interior values contribute zero. At $4$ we get $+1$ after division, and at $-4$ we get $-1$. Thus $D$ counts lines fixed pointwise minus lines on which $b$ exchanges the two ends. The choice of representative makes no difference.

Suppose now that $4$ is absent from the block orders. Then $g^2$ cannot negate a nonzero vector, since that would require the eigenvalue $i$ or $-i$ for $g$.

Which vectors can $g^2$ fix? If $g^2x=x$, then $x+gx$ is fixed by $g$. Hence $x+gx=0$. Conversely $gx=-x$ implies $g^2x=x$. So each line contributing $-1$ for $g$ contributes $+1$ for $g^2$, and these are the only contributions. We have proved

$$
\boxed{D(g)+D(g^2)=0\quad\text{if the order-four block is absent}.}
$$

This is the [cancellation argument](../VOAProof/NoQuarter.lean).

### 3. The count from the spectrum

The expression $P((x,bx))$ has degree ten in $x$. This is just within the reach of the design. Put $A=(b+b^{-1})/2$ and $t_j=\operatorname{tr}(A^j)$. The relevant spherical moment numerators are

$$
\begin{aligned}
M_1&=t_1,\\
M_3&=t_1^3+6t_1t_2+8t_3,\\
M_5&=t_1^5+20t_1^3t_2+60t_1t_2^2+80t_1^2t_3\\
   &\quad+160t_2t_3+240t_1t_4+384t_5.
\end{aligned}
$$

One derivation is to expand $\det(I-2sA)^{-1/2}$, the moment generating function of a standard Gaussian quadratic form. Divide the $j$th moment by $24\cdot26\cdots(24+2j-2)$ to pass to the unit sphere, multiply by $4^j$ for our radius, and multiply by 98,280 for the number of lines. Lean uses [repeated differentiation](../VOAProof/RadialFive.lean) of the polynomial moment identities. Both give

$$
720 D(b)=6M_5-1800M_3+65520M_1.
$$

Here are all eleven survivors. Exponents in the block column denote repetition.

| Order | Block orders | $D(g)$ | $D(g^2)$ |
|---:|---|---:|---:|
|30| $2^4,3,5,6,10,15$ |−17|3|
|30| $2^2,3^2,5,6,10,15$ |−1|3|
|30| $2^2,3,5,6^2,10,15$ |1|3|
|30| $3^2,5,6^2,10,15$ |2|30|
|30| $3,5,6^3,10,15$ |−8|30|
|30| $3,5,6,10^2,15$ |−2|8|
|30| $5^2,6^2,10,15$ |0|8|
|30| $5,6^2,10^2,15$ |−20|8|
|30| $6^2,10,15^2$ |−15|−1|
|60| $5,12,20,30$ |−2|−20|
|60| $10,12,15,20$ |2|−20|

None contains four. No row sums to zero. This proves the theorem.

[The small Python calculation](returns.py) reproduces the table using integer arithmetic. The [Lean enumeration](../VOAProof/PeriodSearch.lean) checks the disjunction directly for every multiset. Its correctness does not depend on the table or on Python. The listed powers are simply opportunities to find a negative quartic sum. Exhausting the list without finding one forces the checker to justify the row another way.

## Why the first sector detects a return

Suppose an allowed move from Moonshine lands at Leech. Its dual symmetry $z$ of order $n$ multiplies sector $i$ by $\zeta^i$ for some primitive root $\zeta$. The fixed part comes from Moonshine, which has no currents. So $z$ fixes no nonzero current. Its action on the Leech lattice has the same order by [the lift argument](../VOAProof/LeechPeriod.lean). The theorem supplies an eigenvector with eigenvalue **that very $\zeta$**. It is a current in the first sector.

Conversely, a weight-one state in the first twist survives the move because this sector retains all integral weights. Any currents at the destination force Leech by the earlier classification along the route.

Thus the first twist contains a weight-one state exactly when the move returns to Leech. The [finite character test](../Traces.md#can-we-hear-the-whole-sequence) reads this fact from the original algebra and symmetry. It works for composite orders even though a non-generator sector may retain only some of its integral states.

This argument assumes that the move exists. It does not construct a move in the reverse direction. When the test rules out a return, the remaining question is whether the current-free destination is isomorphic to Moonshine.
