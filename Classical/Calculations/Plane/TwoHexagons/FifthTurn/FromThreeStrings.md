# Three strings on one space

[Why the card rule is forced](TwoDrawings.md) · [Ten-case forward proof](Forward.md) · [Try the drawing](https://maraalexeev.github.io/monster-route-lean/#three-strings) · [The point switch in detail](OnePoint.md) · [The small cube that fails](Latin.md) · [Calculator and verifier](ThreeStringAction.py) · [Full replay](ThreeStringFull.txt)

**[Why the real matrices generate a finite group](FiniteByDistance.md).** The switches preserve a cubic. It forces a gap between any two different positions of a special mark. [Exact check](finite_cubic.py) · [17 tests](finite_cubic.txt)

**Proposed computer-assisted theorem.** There is a nonabelian action of the [eighteen switches](../Guide.md#draw-the-group) on a space of dimension 196,884 over the rationals, with entries in $\mathbb Z[1/2]$. Reduction modulo three gives an explicit finite nonabelian image. The input to the construction is a labeled affine plane of order three with a marked point and a line through it. The recipe below specifies the extra choices of spaces, signs, and transforms. It uses no stored group elements, codewords, lattice vectors, or Monster existence theorem.

Here is the distinction that matters for the project. The [two-turn proof](TwoTurns.md) expresses eighteen switches in terms of two. That calculation would still work if all the switches acted alike. Here the horizontal through the origin moves a particular vector, and the horizontal above it fixes that same vector. The work is to make **all** the relations hold while keeping this distinction.

This is an alternative witness for a known group. The design draws on the point and star method of Norton and the representation of Conway as developed computationally by [Seysen](https://arxiv.org/abs/2002.10921). See the [earlier construction and references](../../FromFlag.md) and the [old matrix witness](../Switches.md). The aim here is to specify the action directly in affine coordinates. We make no priority claim. We have not proved uniqueness from the strings alone, faithfulness, simplicity, or the group order by this calculation. Identifying the even subgroup with the Monster uses [separate work](../Completion.md).

## Draw the three strings

Each gap in a string stands for an exchange of the two neighboring beads. The middle letters are points. The other letters are lines through them. The three strings must commute with one another. The common line $n$ must braid with each middle exchange.

~~~text
       • S • v • G •      • F • u • T •      • J • w • L •

             x = 0    1    2
       m          B    A    C       y = 1
       n          v    u    w       y = 0
       h          •    •    •       y = 2
~~~

Work modulo three. The joins through $v$ are $S=Cv$, $G=Bv$, and $Q=Av$. Translate one place to the right to get $F,T,R$, then $J,L,P$. The three strings are a convenient part of this incidence drawing. We use the other lines and points too.

The tempting construction on $4^3$ cells [fails at the next point](Latin.md). A way forward is to keep track of all twelve lines at once. At $v$ there are four lines through the point and eight missing it. Moving to $u$ changes the status of **six** lines. Those six determine how to change coordinates.

## Draw 24 cards

Use sets of lines as binary words. Addition means symmetric difference, and the dot product counts common lines modulo two. Denote a single line by its own unit vector. Let $M$ consist of the four lines through $v$, mark the vertical $G$, and write $[b]$ for whichever of $b,b+M$ omits $G$.

| Number | Lines on a card before applying the brackets |
|---:|---|
| 1 | None |
| 8 | A single line missing $v$ |
| 4 | One full parallel class |
| 8 | All four lines through a point other than $v$ |
| 3 | All eight lines missing $v$, together with one half of a partition of $M$ into two pairs |

Apply the brackets to every card to give a set $\mathcal C$. Either half in the last row gives the same answer. All 24 cards differ, and so do their 276 unordered pair sums. These small checks are at the start of the [verifier](ThreeStringAction.py).

**A rule for pairs of lines.** For a line $i$ missing $v$, let $r(i)$ consist of the other two lines through $i\cap G$. If $i$ is parallel to $G$, use the third parallel instead. For each of the 4,096 subsets $a$ of lines, set

$$
t(a)=\sum_{i\in a\setminus M} r(i)
  +\sum_{c\in\mathcal C}\binom{|a\cap c|}{2}c .
$$

To compute the second sum, take each pair of lines in $a$ and add every card containing both. This formula replaces a search over binary orbits. The [short replay](ThreeStringAction.txt) checks that it recovers exactly the old label set and every alignment in the [one-point calculation](OnePoint.md).

## Make the space

Use three kinds of coordinates. An entry in the first family is called a short label.

1. One vector $d(a,b)$ for each label in the table below.
2. One vector $e(a,c)$ for every subset $a$ of the twelve lines and every card $c$.
3. A symmetric matrix $Z$ on the 24 cards. We use its actual entries, so an off-diagonal unit has two ones.

Call $a$ odd if $a\cdot M=1$. Define $L_a=\{c\in\mathcal C:a\cdot c=1\}$.

| Reading $a$ | Second entries $b$ |
|---|---|
| Odd | For each card $c$, take $b_a(c)=t(a)+c+(a\cdot(t(a)+c))M$. |
| Zero | For each unordered pair $c,d$ of different cards, take both $c+d$ and $c+d+M$. |
| Even, nonzero, with $\lvert L_a\rvert=8$ or $16$ | Take the smaller side $O$ of this cut. Write $\epsilon=0$ for size 8 of $L_a$, and $1$ for size 16. For each even subset $E$ of $O$, modulo complement in $O$, take the entry below. |
| Remaining even readings | No short labels. |

$$
 b=t(a)+\sum_{c\in E}c+\left(\epsilon+|E|/2\right)M .
$$

The eight cards of $O$ sum to zero, so taking the complement changes nothing. The enumeration checks distinctness, all cut sizes, and the counts

$$
\underbrace{2,048\cdot24+276\cdot2+759\cdot64}_{98,280}
 +\underbrace{4,096\cdot24}_{98,304}
 +\underbrace{24\cdot25/2}_{300}=196,884.
$$

This specifies a space of the desired size. For example, choosing the symmetric square as the third family is a design decision. The count does not force that choice.

## Make the switches at the origin

Let $D_i$ read the sign $(-1)^{a_i}$ on both labeled families. Let $X_i$ read $(-1)^{b_i}$ on the short family and toggle bit $i$ of $a$ on the second. Both fix $Z$. Through $v$, the line $p_i$ is $X_i$ and its star $s_i$ is $D_i$. On the other eight lines interchange these roles. All line operators commute.

Define the point switch $V$ at $v$ as follows.

* **Odd readings.** Exchange $d(a,b_a(c))$ with $(-1)^{a\cdot c}e(a,c)$.
* **Even readings on the second family.** Multiply $e(a,c)$ by $(-1)^{a\cdot(t(a)+c)}$.
* **Zero reading on the short family.** At each pair of cards use the two short vectors in the order above. Fix their sum. Exchange their difference with the negative of the symmetric off-diagonal unit on that pair. Fix all diagonal units.
* **Each remaining 64.** Between entries $b,b'$ put $(-1)^\epsilon/8$. Reverse the sign exactly when $[b+b']$ is one of the 276 pair sums.

The [one-point proof](OnePoint.md) explains the cancellations. Here is a direct verification independent of the old orbit. The point preserves the reading $a$ and therefore commutes with the eight lines missing $v$ and four stars through it. For a line $i$ through $v$, take even $a$ and compare the four possible answers

$$
 \big(b_{a+i}(c)\big)_i = a\cdot(t(a)+c).
$$

All agree on every one of the $2,048\cdot24$ choices. Thus on the three vectors with labels $(a+i,b_{a+i}(c))$, $(a+i,c)$, and $(a,c)$, one operator exchanges the first two and the other exchanges the last two. The signs on their respective fixed vectors agree. The product cubes to the identity.

More generally let $f$ be a singleton or a triple in $M$ and put $p_f=\prod_{i\in f}p_i$. On the corresponding three vectors with odd reading $x$ and even reading $x+f$, the cube of $V p_f$ has sign bit

$$
 f\cdot b_x(c)+(x+f)\cdot(t(x+f)+c).
$$

For $f=M+i$ this is $x_i$, also the $i$-bit of $x+f$. The verifier checks all these equalities. At zero, an odd product of the line switches still negates exactly one of the two short vectors, so the same three-by-three braid applies. On every 64 the verifier checks the square, four braids, and four triple cubes by integer matrix multiplication. We have proved

$$
 V^2=1,\qquad (V p_i)^3=1,\qquad (V p_{M+i})^3=s_i \quad(i\in M).
$$

## Change the origin using six lines

Use right actions, so the letters in a word act in the order written. Put

$$
 \tau(x,y)=(x+1,y),\qquad H(x,y)=(y,x-y).
$$

The map $H$ fixes $v$ and cycles the eight other points. Start with the two matrices on the cards. For $H$ use the signed permutation $J$ sending $c$ to $[Hc]$, with a minus precisely when the brackets change $Hc$.

For $\tau$ write $D=M+\tau M$. These are the three lines through $v$ missing $u$ and the three through $u$ missing $v$. For the row of card $c$ and column of card $d$, first put $x=\tau c$, $y=d$. Use this matrix $R$.

| Which sets meet $D$? | Entry of $4R$ |
|---|---|
| Neither | $4\,1_{x=y}-1$ |
| Just one | $0$ |
| Both | $(-1)^{\lvert x\cap y\cap D\rvert}$ |

**Why eight and sixteen?** The eight avoiding sets are the same on both sides, after translating the row names. They are the blank, five individual lines, one parallel class, and one pencil, with brackets understood. On these eight coordinates the matrix subtracts one quarter of their sum from each. This reverses the constant direction and fixes its perpendicular space.

On the sixteen remaining rows, the restrictions of $x$ to $D$ run once each through the odd subsets of the first triple together with arbitrary subsets of the second triple omitting $\tau G$. On the columns, the roles of the triples reverse and the excluded line is $G$. These are small checks on the 24 cards. Distinct rows have zero inner product. Indeed, on the first triple an even nonzero difference cannot be supported on $G$ alone. On the second a nonzero difference omitting $\tau G$ cannot be the full triple. In either case half the column signs cancel the other half. The squared length before division is sixteen.

There is a stronger requirement than orthogonality. Put $S_0=J^{-1}RJ$. The 24-square integer checks after clearing denominators give

$$
 J^8=R^3=1,\qquad RS_0=S_0R,\qquad J^{-1}S_0J=R S_0^{-1}.
$$

These suffice for the affine coordinate group. Its two translations are by $(1,0)$ and $(0,1)$, and $H$ takes the second vector to $(1,-1)$. Every word collects to two powers modulo three followed by a power modulo eight. The coordinate maps realize all 72 possibilities.

### The same change on all three families

For $g=H$ or $\tau$, write $D_g=M+gM$ and use its card matrix $U=J$ or $R$.

1. On short labels, first relabel both masks by $g$. Exchange their bits at each line in $D_g$ and use a minus for every such line where both bits were one. The script checks closure and bijectivity.
2. On $e(a,c)$ relabel $a$ by $g$. On each bit in $D_g$ apply the two-by-two transform with rows $(1,1)$ and $(1,-1)$ divided by $\sqrt 2$. On the card index apply $U$. There are either zero or six changed bits, so the combined bit transform is rational.
3. Send $Z$ to $U^\mathsf T ZU$.

These really are group actions. On the first family the rule is ordinary relabeling conjugated by a fixed signed bit exchange on $M$ in the ambient set of all labels. This exchange squares to one. On the second family the same argument uses the fixed two-by-two transforms on $M$. On coincident bits the two transforms cancel. This also proves that line and star operators go to the corresponding relabeled operators, since the two-by-two transform interchanges a sign and a toggle.

Write $T$ for the action of $\tau$. The action of $H$ commutes with $V$. The verifier checks the odd label matching, the signs on both tensor parts, and the even sets and their signs. Pair sums are preserved modulo $M$. At zero a reversal on one endpoint exchanges the two short labels while changing the sign of the symmetric off-diagonal unit. Thus the point exchange still agrees. Since the stabilizer of $v$ is generated by $H$, we can transport $V$ to any other point independently of the chosen word.

## The decisive comparison

We need just

$$
 V (T V T^{-1})=(T V T^{-1}) V.
$$

These are the switches at $v$ and $w=\tau^{-1}v$. The affine group is transitive on ordered pairs of distinct points, so this comparison implies every point commutation. In particular the three middle switches commute. Here are two exhaustive tests of the same equality.

**Five lines and one star.** Five lines miss both points. The star of their common line also commutes with both switches. The six operators are diagonal in the basis above and read six bits of $a$, all zero on the symmetric part. Separate the basis into 64 piles according to these six signs. Take the first vector from each nonempty pile and add them, then the second from each, and so on. Both sides preserve the piles. If the results agree on a sum, projection to each pile gives agreement on its one input vector. The largest pile has 5,140 vectors. [All 5,140 sums passed](ThreeStringFull.txt). This test needs no auxiliary symmetries or earlier binary orbit.

**Nine symmetries.** The [faster test](ThreeStringAction.txt) uses the 24 outside operations $g$ of [OnePoint](OnePoint.md#the-signed-block-test). Nine have translated operations $h$ on the same list. We verify $gT=Th$ including signs on every short label, all nonzero coefficients of the bit transform, and all 24 card coordinates. This gives the symmetric-square equality too. Both $g$ and $h$ commute with $V$, so $g$ commutes with both sides of the comparison. The nine signed permutations have 39 orbits on the short vectors, 60 on the tensor basis, and eight on the symmetric units. Checking one vector per orbit suffices. All 107 pass. The auxiliary operators are specified independently, so this reasoning never assumes that neighboring point switches commute.

**A control that fails.** Reverse the blank card before and after $R$, keeping the point formula fixed. This still gives all the affine relations. The two orders of the neighboring switches now differ in 32 entries on the single short label $a=58$, $b=0$, using the bit numbering of the script. A simultaneous basis change of the whole construction would of course preserve the result.

### One coefficient selects the sign

Here is a small part of the comparison that a reader can check directly. Number the twelve lines by

~~~text
bit       0 1 2   3 4 5   6 7 8   9 10 11
line      n m h   Q P R   S F J   G  T  L
~~~

A decimal mask is the sum of $2^i$ over its chosen lines. Thus 58 means $m,Q,P,R$, and card 7 is the horizontal parallel class. Start at $d(58,0)$ and look only at the coefficient of $d(2354,30)$. In the next calculation $R_{7,0}$ uses **card names**, with 0 the blank.

**First press the origin.** In the word $V T V T^{-1}$ only one route contributes.

$$
 d(58,0)\longrightarrow e(58,7)\longrightarrow e(58,0)
 \longrightarrow d(58,590)\longrightarrow d(2354,30).
$$

The factors are $-1$, $R_{7,0}/8$, $+1$, and $-1$. Indeed $b_{58}(7)=0$, the line relabeling fixes mask 58 with even intersection on the six changed lines, and $b_{58}(0)=590$. The inverse translation on short vectors is a signed permutation. This fixes the last intermediate label uniquely, and the odd exchange fixes its predecessor.

**First press the neighbor.** In $T V T^{-1} V$ the first step gives $d(18,40)$ with positive sign. The final step can only use a short label over 2354. Exactly two labels over 18 reach that reading.

| After $T V$ | After $T V T^{-1}$ | Contribution including the final $V$ |
|---|---|---:|
| $d(18,606)$ | $d(2354,38)$ | $-1/64$ |
| $d(18,2906)$ | $d(2354,1186)$ | $-1/64$ |

Thus

$$
\frac{R_{7,0}}8=-\frac1{64}-\frac1{64},\qquad R_{7,0}=-\frac14.
$$

The two disjoint-card names 7 and 0 give precisely this entry in the eight-coordinate reflection. Reversing the blank coordinate changes only the left answer in this comparison. This distinguishes the two proposed choices. It does not prove that all possible lifts reduce to those choices. The function `coefficient()` checks the two paths and their signs.

### Return to the eighteen letters

The stars at $B$ and $w$ omitting their join $P$ are both $s_P$. In the displayed labeling this says

$$
 (B m F G)^3=(w n J L)^3 .
$$

The [two-hexagon comparison lemma](../OneComparison.md#eight-switches-move-together) gives $(mABC)^3=(nuvw)^3$. That implication uses a separate small presentation calculation. The extra point $(0,2)$ lies on $G,J,R$ and $h$. Rename $A,B$ by interchanging them and rename the joins accordingly. Dropping $h$ leaves the required extra point on $Q,P,R$ among the eleven lines. The two horizontal triples retain the same cube equality. The calculator uses this final naming.

The upper horizontal fixes $e(0,0)$, where the second zero denotes the blank card. The horizontal through the origin toggles its own bit. These remain different modulo three. In an abelian image a braid identifies its two involutions, which would identify all switches by connectedness. Thus we have a nonabelian action. The reduction is finite because its matrices lie over a finite field. This argument does not bound the order of the presented group from above.

## Run it

With Python 3.10 or newer and NumPy, download just [ThreeStringAction.py](ThreeStringAction.py) and run

~~~sh
python3 -B ThreeStringAction.py --full
~~~

For the fast version keep [ThreeStrings.py](ThreeStrings.py) and [OnePoint.py](OnePoint.py) alongside it and omit `--full`. The slow test uses a different way of covering the basis and the same switch formulas. Both use signed 64-bit integers. Each path in the comparison contains two copies of $8V$ and two scaled translations by $32$. The largest absolute row or column sums are bounded by 64 and 1,024 respectively, also bounding the partial products in the implementation. Starting with coefficients at most one gives a bound $64^2\,1024^2=2^{32}$. In the symmetric block the two factors of $4R$ have absolute sums at most sixteen, with an additional factor two. No floating-point rounding or random sampling enters the proof.

For a computation modulo three, read the letters from left to right.

~~~python
from ThreeStringAction import blank, calculator

press = calculator()
x = blank()
x[1][0, 0] = 1
y = press("n", x)
z = press("mABC" * 3, x)
~~~

**What remains for Conway’s test?** The construction makes the distinction between two switches visible immediately, once consistency is established. The precise next target is a hand proof of the neighboring-point comparison. A [braid argument](Forward.md#the-short-argument) now reduces the 107 cases to 27. Further geometric and algebraic arguments leave ten complete comparisons and local checks. The [four-dot argument](Cancellation.md) now replaces those ten comparisons, while retaining local computational checks.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Updated 2026-12-30 by GPT-6.3 Astra · Last updated 2026-12-30 by GPT-6 (link to the finiteness proof)*
