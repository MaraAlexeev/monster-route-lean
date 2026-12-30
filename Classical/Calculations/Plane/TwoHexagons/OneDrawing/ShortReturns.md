# How one more move controls a long return

[Overview](README.md) · [The grid](Sixteen.md) · [The rigidity argument](../Slots24/Partners.md)

**Proposed theorem.** In the specified marked geometry, the two families of tests below imply the [coordinate comparisons](../Slots24/Descent.md) and the [partner rule](../Slots24/Partners.md#the-only-additional-test) for arbitrary words. The converse holds as well. The reference model passes. Each point compared can be reached from **one fixed mark** using at most **39 ordinary letters and two third-turns**. Inverse turns count as one turn. We make no claim that 39 is optimal.

Choose one route to each old configuration. Compare the result of extending that route by one move with the route chosen for its destination. We will prove that this detects the ambiguity in the new space, and bound how far we need to go on the old drawing.

## Starting data

Use the [precise starting data](../Slots24/Partners.md#precise-starting-data) **without** assuming the bilinear rule for old signs. We assume the original 24-coordinate construction, the equality geometry of the old marks, two display half-turns $h,z$, and a turn $T$ of order three. On the common space $U$ of dimension 49,428 we prescribe the [edge and Fourier formulas](../TwoMarks/TriangleTurn.md#conventions-that-matter). The turn cycles three perpendicular spaces $W_0,W_1,W_2$, each of dimension 49,152. Write $M=U\oplus W_0$ for the old space. On the three spaces $h$ has signs $(-,+,-)$ and $z$ has signs $(+,-,-)$. Both fix $U$.

Ordinary letters are the chosen orthogonal lifts of the 10,626 folds, the two half-turns, and actual inverses. They generate $G_0$. On $M$ each fold carries midpoint projectors by its coordinate action and permutes the corresponding pairs of marks, with either order allowed on each pair. The entire action on $W_1\oplus W_2$ is initially free subject to orthogonality. Products act rightmost first.

The [frame calculation](FrameRadius.md) and [relabeling calculation](Monomial.md) give two bounds
$$
D=4+9=13,\qquad J=10.
$$
Any coordinate action modulo overall sign has a representative of length at most $D$. Bring its frame home in at most four folds and remove the remaining signed permutation in at most nine. Any old sign switch $X_v$ can be realized on $M$ in at most $J$ letters by conjugates of $h$. These numerical bounds use finite certificates. The proof works with any larger valid bounds. We do not assume representatives agree off the old space.

## Test 1. One step between drawings

Use the positive mark $x_0$ on the all-positive octad row in positions 1 through 8. Then $p_0=T x_0$ is the positive extra point of that octad. This follows by cycling the [edge axes](../OneMark.md) and applying the Fourier matrix to the empty minus set.

A drawing is an ordinary image of the 120 rays of this octad. For each drawing $C$, choose one ordinary route of length at most $D$ carrying the starting rays onto it. This depends only on coordinates. Carry $p_0$ along that route to a point $p_C$. At the start choose the empty word.

* For each ordinary letter $s$, compare $s p_C$ with all 256 old switch images of $p_{sC}$.
* At each coordinate octad $O$, compare $p_O$ with the 256 switch images of the positive point of $O$ itself.

Require inner product in $[0,1/4]$ whenever the two points are distinct. A positive point of $O$ is the turn of its positive old row mark. Reach that mark from $x_0$ by a code permutation and, if needed, one switch correcting its sign. Such a permutation exists by five-transitivity and the five-set rule. Thus even a switched target obtained this way needs at most $D+2J$ ordinary letters and one turn.

**Why it propagates.** On the same drawing, signs of two lists contribute their dot product plus eight, all divided by 64. The 120 sign columns on the 256 switches are distinct characters up to sign. Thus the mean square of the 256 dot products is 120. If no point coincides, the interval would bound every absolute dot product by eight, impossible. This is the [coordinate calculation](../Slots24/Descent.md#the-coordinate-test) transported by an isometry. A row word carries a whole switch orbit to a whole switch orbit since conjugation transports labels independently of the signs. Hence
$$
s\,\mathrm{Orb}(p_C)=\mathrm{Orb}(p_{sC}).
$$
Iteration and the coordinate comparisons prove the first unrestricted rule.

We can now shorten **any old action** to at most $B=D+J=23$ letters. Indeed two words with the same projective coordinate action differ on $M$ by one switch. The [closed coordinate word argument](../Slots24/Descent.md#closed-coordinate-words) proves this using only the first unrestricted rule. It needs no kernel assumption on the new space. Choose a coordinate representative and correct its old signs.

## Test 2. One turn before or after a short route

Form the [grid list](Sixteen.md) of 49,152 points $x=a+b$ from $p_0$. Here $a\in U$ and $b\in W_0$ are unit vectors, and the partner is $hx=a-b$. The $b$ vectors form a basis connected by nonzero inner products. This works for arbitrary old signs.

Take two routes $A,B'$ from the following list, using at most $B+1=24$ ordinary letters in $w$ for the first route and at most $B=23$ for the second.

$$
wT,\qquad Tw,\qquad T^{-1}w.
$$

In the last two forms use only $w$ preserving $U$. Whenever the two routes **agree on $U$**, compare $Ax$ with both $B'x$ and $B'hx$ for every grid point. Require the same interval $[0,1/4]$ for distinct points. An upper bound strictly below one would also suffice for this step. The agreement deciding which comparisons to make can be read entirely in the old space.

The two inner products sum to two because $Aa=B'a$ and $b$ is perpendicular to $a$. Therefore $Ab=\pm B'b$. A nonzero inner product forces the signs at its two ends to agree. By the grid,
$$
A|_{W_0}=\pm B'|_{W_0}.
$$

This calculation uses no prior invariance of $W_0$ under the relative motion. The [five-letter switch construction](Preparation.md) prepares each $x$ from $p_0$ with at most 15 ordinary letters including the opening and the relabeling. Its partner $hx$ needs at most 16. Thus each route from the fixed mark uses at most $15+24=16+23=39$ ordinary letters and two turns. Even without this optimization, using the bound $B$ for both preparations gives $2B+1=47$.

## Why the short comparisons imply all returns

**First recover the exchange.** Let $P$ be a product of conjugates of $h$ inducing the old switch of $p=\mathbf1-4e_1$, with length at most $J$. On $U$ it reverses the turn. Compare $PT$ with $T^{-1}P$. Agreement up to a common sign on $W_0$ gives $P(W_1)=W_2$. Orthogonality gives the reverse exchange.

**Then control everything invisible on the old marks.** Choose a word $u_d$ of length at most $B$ for each distinct old action $d$, using the empty word for the identity. Write $\bar s$ for the old action of a letter $s$. Compare
$$
s u_d T\quad\text{with}\quad u_{\bar s d} T.
$$
These agree on $U$. Their agreement up to sign on $W_0$ says that
$$
u_{\bar s d}^{-1}s u_d
$$
acts by a scalar sign on $W_1$. These elements generate the entire kernel on $M$. Indeed, along a word returning to the identity old action insert a representative and its inverse at each intermediate step. The factors above telescope. This is ordinary generation, so no assumption about conjugates of a tested relation is needed.

Since $P$ normalizes the kernel and exchanges the new spaces, every kernel element acts by a sign on $W_2$ too. If these signs ever differed, conjugating the corresponding negative eigenspace by every ordinary operation would force each operation to preserve or interchange the two spaces. Every conjugate of $h$ would then preserve them separately, contradicting the exchange by their product $P$. Thus the kernel is exactly $\{1,z\}$.

**Recover the signed action.** We have the hypotheses of the [half-turn argument](../FullSwitches/HalfTurn.md) and the [old-sign descent](../Slots24/Descent.md). They recover the switch multiplication and old quadratic signs in a consistent ordering. In particular $P^2=1$. Replace $P$ by $zP$ if necessary to get exact reversal, as in [the mirror calculation](../Slots24/KernelExchange.md#exact-reversal). The change of ordering is simultaneous on all spaces. The scalar comparisons already proved survive it.

**Transfer the two generators.** Align $T$ with the reference turn $\tau$ as in [step 2](../Slots24/Partners.md#2-transfer-the-old-action-to-the-new-spaces). For each of the [two specified reference operators](../Slots24/TwoGenerators.md) $g_*$, choose ordinary words $g,r$ matching $g_*$ and $\tau^{-1}g_*\tau$ respectively on $M$. These old actions are available by step 2 and take at most $B$ letters each. Both preserve $U$. Compare $gT$ with $Tr$. This gives agreement with $g_*$ up to sign on $W_1$. Notice that $r$ represents the conjugate itself, since the second route is inverted when comparing.

The two-generator reduction, followed by [steps 3–5](../Slots24/Partners.md#3-extract-the-24-dimensional-action), now identifies the full action up to the stated changes of basis. Every ordinary move has the reference lift up to $z$, and the final turn is $\tau$ or $h\tau$. Both choices give the same generated group. This invocation uses only the comparisons already proved.

## Converse and existence

The reference passes Test 1. Two arrivals on the same drawing have identical triangle products, since the bilinear triangle changes telescope and the starting product is positive. Pulling both lists back to the same octad, the [eight-bit kernel](../Slots24/Descent.md#the-positive-control) puts them in the same switch orbit. Within it the two possible inner products at distinct points are zero and one quarter. The same calculation applies at a coordinate target.

For Test 2 write the routes as $aT^i r$ and $bT^j s$, where $i,j=\pm1$ and identities are allowed. Both $r,s$ preserve $U$. Agreement on $U$ implies that $b^{-1}a$ preserves $U$, even though $a,b$ need not individually preserve it. The relative word is
$$
s^{-1}T^{-j}(b^{-1}a)T^i r.
$$
It fixes $U$ pointwise. All its ordinary factors in parentheses or at the ends have signed permutation coordinates. The [reference normalizer argument](../Slots24/Partners.md#existence-and-scope) moves the turns past them, reversing turns when necessary. A residual turn would mix symmetric matrices and differences on $U$. What remains fixes $U$ pointwise and acts by a single sign on $W_0$. The same argument allows $T=h\tau$, since $h$ belongs to the ordinary subgroup preserving $U$. Each grid point therefore matches one partner exactly and is perpendicular to the other.

This reasoning applies after the simultaneous reorderings used above. It also applies with unlimited word lengths, including all the old two-turn returns. Conversely the old unrestricted hypotheses give the aligned action by the earlier rigidity theorem, so the short tests follow. Test 1 uses that the reordering on each coordinate octad is an ordinary switch there, by the zero triangle sums.

## What the bound means

The lengths concern actual fold and half-turn letters. They do not count the work needed to find the routes or check the comparisons. The proof still indexes a very large set of old actions. It is a local test in path length. It does not derive the angle requirement itself or show that the eighteen named switches satisfy their relations.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
