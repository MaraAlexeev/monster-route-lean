# Four weight-three flags on the last sphere

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research argument for review, 15 December. I use the hypotheses on the unmarked genus-twenty section and ordered boundary symbols of [HandleAudit](HandleAudit.md) and [ElevenFlagsAudit](ElevenFlagsAudit.md). This is a separate argument from the elliptic cusp calculation in [FourRaised](FourRaised.md). It applies directly to the last rational component and rules out
$$
                 (m_1,\ldots,m_{20})=(2^{18},3,3).
$$
The idea is to recover a differential by testing its large pole coefficients at four fixed points. Any simultaneous choice of such coefficients would require too many original labels near one fixed point.

## 1. Inputs

Take the nonzero ordered first coefficient on the rational curve with the twenty original pairs. Call the 36 labels of weight two ordinary and the four of weight three anchors. The ordinary cotangent lines are the stated powers of the cotangent line on the varying sphere. The determinant of the Hodge bundle contributes a constant line by residues. The poles in ordinary frames occur only at collisions. In particular

* two ordinary mates have order at least eight,
* an ordinary label has pole order at most two against any other label.

These are the elliptic tail and cross orders in [HandleReview](HandleReview.md) and [HandleAudit](HandleAudit.md), applied before and through the last handle. More explicitly, immediately before the later of two cuts the new collision edge and that handle are nonseparating, giving stable order at least the later weight on the new edge. For mates use stable order at least twelve before cutting their handle. Subtract the sum of the incident weights to pass to ordinary frames.

Use the [two-flag exclusion](FourRaised.md#5-a-separate-stronger-two-flag-test) at every valence $10\le d\le40$. One weight three, one weight $x\le d-2$, and all other weights two is impossible. The same holds when that three or the other weight drops to two by [ElevenFlagsAudit §1](ElevenFlagsAudit.md). We need these as coordinatewise vanishing statements over both factors of a degeneration.

## 2. Remove the poles between ordinary positions

Only merge ordinary positions with ordinary positions. At an actual pole of order $l$, take its nonzero leading coefficient and replace the two positions by one position. It has weight the sum of their weights minus $l$. All orders against another position are bounded below by the sum of the two previous orders there. Orders between untouched positions cannot decrease. These assertions follow by factoring the diagonal powers locally before restriction as in [SevenTests](../Notes/SevenTests.md). A final block of $n$ ordinary labels weighs $w=n+1-e\ge2$, where the excess $e$ is the sum of the $l-1$ in its binary mergers. The floor two follows from the stable order of the final edge. A singleton has $w=2,e=0$.

We can arrange that at most eight singletons survive.

1. Exhaust all poles between singletons. The remaining singletons now have nonnegative mutual orders.
2. As long as any pole joins a singleton to a larger ordinary block, take one of largest order among those. At the end of this stage a surviving singleton has no poles against the other ordinary positions. At the four anchors it has at most eight pole powers in total. Its degree is $-4$. Therefore it has order at most four against the block containing its mate. This applies with all other positions fixed generally.
3. In stage 1 a surviving singleton whose mate went into a pair still has order at least $8-2=6$ against that pair. This order cannot drop during stage 2, since only singletons join the pair. A mate also still alone has order at least eight. Hence every surviving singleton lost at least four units of mate order at the **one** step in stage 2 when its mate joined a larger block. The competing pole against that larger block had order at least four. By largest-order selection the chosen pole then had order at least four too. Each such step accounts for at most one survivor.

If $s$ survive, the excess is at least $3s$ and at most $36-s-1$, since there must be a nonsingleton and each block has $e\le n-1$. Thus $s\le8$. Now merge any remaining poles among larger ordinary blocks until none remain. No pole against a singleton can appear.

## 3. An upper bound on simultaneous pole coefficients

Fix the four anchors generally. The resulting nonzero tensor in the remaining positions has poles only at the fixed anchors. Consider any nonempty collection $I$ of blocks with $n=\sum_{i\in I}n_i\ge8$, and bring all their roots simultaneously to one anchor $a$. The central rational bubble, after smoothing the interior of the chosen trees, has $n$ ordinary labels, the anchor and the outgoing node. Thus $d=n+2$. The two-flag test forces outgoing order at least $n+1$. The other three anchors keep the complement stable.

More explicitly, denote by $q_i$ the original handle parameters incident to the ordinary labels of this bubble, listed once per edge, by $u$ the handle parameter at the anchor, and by $v$ the outgoing parameter. After removing the square floors in all these parameters, the residual section is in
$$
                 (q_1,\ldots,q_r,u^2,v^{n-1}).
$$
This is precisely what the one- and two-flag tests say for the rectangle of residual exponents $0,1$ at $u$ and $0,\ldots,n-2$ at $v$. It persists when the rational components further degenerate. Internal edge variables are nonzerodivisors in the quotient by this ideal. As in [HandleFiveAudit](HandleFiveAudit.md), in extracting successive first coefficients in any other edges we may retain the ideal. Ordered coordinates change node equations only by units. Loops retain the independent handle parameters. In particular the weight-three extraction at the anchor and the weight-two extractions at the ordinary handles impose the asserted order in $v$ after all our pole mergers.

Use ordinary coordinates $z_i$ centered at $a$ and set $z_i=\epsilon b_i$ for $i\in I$ with distinct general $b_i$. Ordinary order in $\epsilon$ is at least $n+1-3-\sum_{i\in I}w_i$ after subtracting the weights including the anchor. There are no remaining poles between these positions. Thus every Laurent monomial with nonzero coefficient and exponents $-l_i$ at this corner satisfies
$$
                \sum_{i\in I}(l_i-1+e_i)\ \le\ 2.             \tag{1}
$$
Indeed a smaller total exponent could not vanish identically in the independent $b_i$. Requiring generic $b_i$ up to common scaling is enough by homogeneity. The other variables here are free, so this exclusion survives taking further Laurent coefficients in the other variables at any of the other anchors.

## 4. Enough large coefficients to detect the tensor

In any position of weight $w$, take Laurent coefficient functionals of orders $-l$ with $l\ge1+b_a$ at the four anchors, in fixed local coordinates. If $\sum_a b_a<2w$, these functionals separate all meromorphic $w$-differentials with poles only there. Their common kernel would have at most $\sum_a b_a$ pole powers, insufficient for degree $-2w$. The choices can be made independently at each position. Since there are no mutual poles, apply separation successively to get one **nonzero** joint coefficient.

* For each nonsingleton use $b_a=\lfloor(2w-1)/4\rfloor$ at every anchor. Then
$$
 l-1+e\ge e+\left\lfloor\frac{2(n+1-e)-1}{4}\right\rfloor
 \ \ge\ \lfloor n/2\rfloor\ge n/3.
$$
* For each singleton use zero at the first anchor and one at the other three. Such a singleton contributes at least one to (1) at those three anchors and at least zero at the first.

Assign each block to the anchor of its selected functional. Each of the last three anchors receives at most seven original labels by (1). The first either receives at most seven or receives at most six nonsingleton labels plus at most eight singletons. In all we have room for at most $3\cdot7+14=35$ original labels. There are 36. This proves the exclusion.

## What this test does not do

The four anchors matter. With six anchors even groups of seven labels per anchor can accommodate all 34 ordinary labels without triggering (1). With a weight-four anchor the simple two-flag test does not give the required order growing with $n$. Neither case follows just by changing the numerical count.
