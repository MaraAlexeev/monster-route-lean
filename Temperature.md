# Reading a symmetry at two temperatures

## What the question means

Imagine a stack of rooms. The bottom room contains just one object. The higher rooms can contain enormous collections. The rules of Moonshine let us move between rooms, and a symmetry acts within each room.

One way to count a room is to count everything in it. Another is to count with the symmetry switched on. For example, if the symmetry reverses some directions and leaves the others alone, we subtract the number reversed from the number left alone. A pair of objects that trade places contributes zero. In general the count is a sum of complex numbers called a trace.

There are two quite different uses for the same symmetry. We can switch it on while counting the old rooms, or use it to build a new stack with its own floor. We would like to learn the height of that floor just by counting in the old stack.

Give higher rooms smaller weights. At low temperature those weights decay very fast, so the floor is easy to see. At high temperature many rooms contribute. The remarkable prospect is that **a hot count in the old stack could tell us the cold answer in the new one**.

This note separates the pieces of that argument that Lean checks from the change of variables that still needs proof.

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

## The missing change of periods

In a twisted sector the round trips have fractional steps. [A second Ward equation](VOAProof/SimpleWard.lean) handles a simple pole in every nonzero phase. The same scalar solution satisfies it and the earlier double pole equation. This uses cancellation of a nonzero formal vacuum series.

Put $\tau=ix/(2\pi)$. Exchanging periods replaces $x$ by $4\pi^2/x$. The precise hypothesis [`rotates`](VOAProof/TurnTemperature.lean) asks that after scaling each square weight $j$ by $\tau^{-j}$, the cold solution satisfy the inserted rows at the hot temperature. **This identity remains to be proved.**

At central charge 24 the vector of square weight two is $\omega-\mathbf1$. This subtraction explains both occurrences of $1$ in the following formula. If the change of periods holds, Lean proves that for a lowest irreducible twist of weight $h$, along a sequence as above,

$$
h-1=\lim_{x\to0^+}
  -\frac{x^2}{4\pi^2}\bigl(B_g(e^{-x})-1\bigr).
$$

The reason is that the rotated energy ratio must equal the hot one, while the [cold energy theorem](Traces.md) reads the bottom weight of the twist. A separately known limit along the whole positive axis would therefore determine $h$.

Even determining the energy would leave a multiplication problem. The [reflection argument](Comparison.md) explains why particular products between sectors matter for identifying the destination with Moonshine.
