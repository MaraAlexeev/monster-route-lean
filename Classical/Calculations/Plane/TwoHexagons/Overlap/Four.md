# Two probes at a single fold

[Route to this step](Bridge.md) · [Independent integer calculation](Direct.py) · [Small binary check](Four.py) · [Output](Four.txt)

Assume the old signs are aligned and the signed coordinate permutations and all switches are available with their reference actions up to the common sign $z$ on the new space $W$. How much must we test on a single fold once these are known?

Take the fold $s$ on the consecutive blocks of four, distinguishing the first. Write $S$ for the reference lift with the required old signs and $A$ for the candidate over the same old action. The following **three projective equalities** suffice. Here $\sim$ means equality up to a single sign on all of $W$.

$$
A^2\sim S^2,\qquad
A D_i A^{-1}\sim S D_i S^{-1}\quad(i=1,2).
$$

Every right side has monomial coordinates. Thus it can be tested with known operations matching its old action, without knowing $S$ on $W$. The cost is three relations. Converting each relation to geometric measurements is a separate step.

Then $A$ equals $S$ on $W$ up to the common sign and at most one further change of basis. That change fixes the original marks and preserves every monomial operation up to sign.

## Four easy probes first

Put $m=[8e_1]$, $p=[\mathbf1-4e_1]$, $O=\{1,3,4,5,10,15,19,21\}$, and $v=[2\mathbf1_O]$ in $V=L/2L$. Use the signed permutations $a,b$ specified as follows. Write the permutations $\pi,\sigma$ of the 24 positions as in [the two returns](../FullSwitches/TwoTests.md#specify-the-experiment). In the strings only, read left to right with letters p, q, s meaning $\pi,\pi^{-1},\sigma$, respectively.

    a     psppsppsp
    b     qqqsqspsqspppp   followed by negation on 1,4,6,7,11,12,13,14

Both fix $m$ and $sm$ in $V$. They permute the six consecutive blocks, and the negation meets each block evenly. Recall $m+sm=[4\mathbf1_{\{1,2,3,4\}}]$. So $sas^{-1}$ and $sbs^{-1}$ fix $m$, hence are signed coordinate permutations by the coordinate frame argument.

For the four-probe version, require the conjugation comparisons for $X_p,X_v$ and any two reference lifts of $a,b$. We show that the discrepancy $J=S^{-1}A$ is tightly constrained by commuting projectively with these four.

1. **Switches.** The $a,b$ translates of $p,v$ span $V$ by the check. A monomial operation conjugates a switch by acting on its label, up to sign. Thus $J$ commutes projectively with every signed switch. Write $W=\mathbb R^{4096}\otimes\mathbb R^{24}$ so the switches on $W$ are $P_u\otimes I$. Their multiplication implies that the commutation signs of $J$ form a character of $V$. The nonsingular binary pairing gives a unique $y$ with character $u\mapsto(-1)^{b(y,u)}$, where $b(\cdot,\cdot)$ denotes the form. Strip off $P_y$. The switch matrices span the full matrix algebra on the first factor, so $J=P_y\otimes D$ with $D$ orthogonal.
2. **The 24 positions.** Projective commutation with the monomial lifts forces $ay=by=y$ and $D$ to commute projectively with $a,b$. Indeed the first tensor factors after conjugation have labels $ay,by$, and different labels cannot be proportional. The cube of the second signed permutation negates exactly $2,4,6,7,13,16,17,19$. Its trace is eight, so $D$ commutes with this negation exactly, as well as with every conjugate under $a,b$. There are only two permutation orbits on pairs, the 36 within blocks and the 240 between them. The mask separates positions 5 and 6, and also positions 1 and 6. Thus its conjugates separate all positions, forcing $D$ diagonal. Whether the two diagonal signs on a pair are equal is invariant under $a,b$. Inside blocks all signs agree since four signs cannot all differ. The same argument on the six blocks makes $D$ scalar.
3. **The remaining bit.** The common fixed space of $a,b$ on $V$ has dimension two by the check, hence equals $\langle m,sm\rangle$. The square comparison says that $A^2$ and $S^2$ agree projectively, so $sy=y$. This leaves $0$ or $m+sm$. Conjugation by $P_m\otimes I$ on $W$, fixing the old space, adds $m+sm$ to the discrepancy label. It preserves the other monomial operations up to sign since they fix $m$.

The square of a reference fold need not be assumed equal to the identity. Its coordinate map is the identity, so the square comparison is against a known switch lift.

## Pack all four into two

Read products rightmost first again. The signed permutations $c_1=ba$ and $c_2=b^2a$ have order 15. They generate $a,b$ since $c_2c_1^{-1}=b$. Choose any reference lifts $L_i$ over them. Their fifteenth powers are switch lifts, so their thirtieth powers act as scalars on $W$. Therefore $L_i^{16}$ still has the desired coordinate action and has scalar fifteenth power on $W$.

Take
$$
D_1=X_p L_1^{16},\qquad D_2=X_v L_2^{16}.
$$

The powers merely prescribe the old signs of the desired monomial lifts. They need not be evaluated as long words. Use a representative made from the certified monomial operations of [steps 1 and 2](Bridge.md). An arbitrary word with the right old action could still carry an error on the new space.

If $J$ commutes projectively with $D_1,D_2$, it does so with their fifteenth powers. These are switches up to sign, with labels
$$
p'=\sum_{j=0}^{14}c_1^j p,\qquad
v'=\sum_{j=0}^{14}c_2^j v.
$$
The same short check shows that $p',v'$ also span $V$ under $a,b$. Conjugation by $D_1,D_2$ realizes this label action. Thus step 1 works unchanged. For step 2, after learning the tensor form of $J$, use commutation with $D_1,D_2$ to get $c_1y=c_2y=y$ and projective commutation of $D$ with $c_1,c_2$. This gives the required statements for $a,b$. Step 3 applies directly.

## What fits on paper

On the six blocks the two permutations $c_1,c_2$ induce
$$
(4\ 2\ 3\ 6\ 1),\qquad(4\ 2\ 3\ 6\ 5).
$$
Suppose for the moment the error is just a sign on each block. Commuting up to sign with the first cycle requires the five signs on it to agree. The fixed block rules out a global change of sign. The second cycle brings in the omitted block. This accounts for the six-box drawing on the [interactive page](https://maraalexeev.github.io/monster-route-lean/#two-overlaps). The matrix argument above handles arbitrary orthogonal errors.

For an independent check use the two integer sums before reduction modulo $2L$. Apply all words in $a,b$ of length zero through three. The two lists together give 30 rows. The matrix of pairings (dot products divided by eight and reduced modulo two) has rank 24. Hence the rows span $V$. Pair their differences under $a,b$ with the same 30 rows. This gives rank 22. The orthogonal complement of the difference span is the common fixed space since the pairing is invariant. The [direct check](Direct.py) tests independence and invariance of $m,sm$ too. See [its output](Direct.txt).

## Why a single probe cannot suffice here

Keep the square comparison, and choose any single monomial probe $D$ with coordinate action $c$ for which $scs^{-1}$ is monomial too. The permutation of $c$ must preserve the partition into six blocks. Put $d=scs^{-1}$. Then $cs=sd$, since $s$ is an involution. The supports of the columns of $s$ are exactly its six blocks. On the left, $c$ permutes the positions in these supports. On the right, $d$ only permutes the columns and changes signs. Hence the set of six supports is preserved.

Choose a nonconstant sign on the six blocks. If $c$ has several orbits on blocks, take the sign constant on each orbit. If it is a six-cycle, alternate signs around the cycle. In either case, let $D_0$ be diagonal on the positions with the chosen block signs. It commutes projectively with $c$ and exactly with $s$, since $s$ acts separately on each block.

Consequently $J=I\otimes D_0$ commutes projectively with the probe on $W$ and exactly with $S$. Set $A=SJ$ on $W$, retaining the prescribed old action. It passes the square and the single overlap comparison. Yet the nonconstant $D_0$ rules out both allowed answers. This lower bound concerns these projective conjugation tests for a single fold, without further relations between folds.

The square check is independent too. Drop it and take $J=P_m\otimes I$ on $W$, again leaving the old action of $A$ unchanged. Since every monomial fixes $m$, this $J$ commutes projectively with every overlap probe. But $A^2$ differs from $S^2$ on $W$ by the nonzero switch label $m+sm$ up to sign. Even testing all such overlaps cannot force the square.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
