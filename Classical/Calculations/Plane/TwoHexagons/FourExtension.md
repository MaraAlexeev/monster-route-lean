# Four perpendicular marks suffice

[Shorter five-mark proof](OtherTests.md#extend-five-marks) · [Third side](ThirdSide.md) · [Check the five cases](four_extension.py) · [Output](four_extension.txt)

**Proposed computer-assisted theorem.** Take the shared quartets and two-row perpendicularity assumptions of [the original question](FourthMark.md#the-question). In every octad require that any four mutually perpendicular marks among the 496 extend to sixteen mutually perpendicular marks on the same octad. Then each perpendicular triple of rows, one per view, admits exactly 16 shared edge completions. The two occurrences of 16 count different things. The first is an absolute bound on the size of a perpendicular set. The second counts alternative additions, which need not be perpendicular to one another.

This proof uses all 24 vertices. The [binary model](ThirdSide.md#why-the-rule-really-holds) satisfies even unrestricted extension, as explained [here](OtherTests.md#why-these-tests-hold). Three starters remain open by this argument.

## The frame structure

Use the [sign matrices and 28 successful rows](SixteenProof.md#why-there-are-28-third-rows). Call a set of sixteen mutually perpendicular marks a frame. The identity matrix on the octad has squared length eight and inner product one with every mark, each of squared length two. Thus sixteen perpendicular marks sum to twice that identity by projection.

Suppose the frame includes rows from two views. Each edge offers at most one possible mark, since the two rows prescribe two of the three readings. Distinct edges used must be disjoint. If there is an edge, comparison of diagonal entries forces all vertices to lie on edges, so the frame uses a matching of four edges. In each view compare the off-diagonal axis on a matched edge. The edge contributes magnitude $1/\sqrt2$ and all rows in that view contribute the opposite sign with magnitude $1/\sqrt{32}$ each. Thus there are four rows per view. If no edges occur then each represented view must have at least eight marks. Indeed its matrix sum has zero off-diagonal part and positive equal diagonal entries, hence rank eight. In particular a sixteen-frame with three views represented always has a matching.

Fix perpendicular marks in two views with labels $y,z$. For a third row $x$ put $t=x+y+z$. The available edges are

$$
G_t=\{p:\chi_p(t)=\kappa_p\}.
$$

If the frame has matching $M$, all its third-view labels give $t$ with $M\subseteq G_t$. When the matching product of the four edge signs is positive, prescribing the four relative signs leaves eight possible labels modulo complement. These split into two affine planes of size four. The differences of labels constant on every matched pair are unions of pairs modulo complement. Differences of distinct third-view rows in the frame must have weight four, since they cannot be opposite sheets of one ray and both be perpendicular to a mark of another view. Hence the four labels fill one plane, differing by unions of two matched pairs.

## The matching parity check

Any two disjoint edges can be added to $y,z$ using their uniquely prescribed marks. By hypothesis the resulting four extend to a frame. Thus every two disjoint edges extend to a matching $M$ of positive sign product, since $\prod_{p\in M}\chi_p(t)=1$. Equivalently on either side of any four-four split the three possible signs of matchings on that side attain the same set of values.

The [standard Python script](four_extension.py) checks all edge patterns. Switching vertex signs across an even cut just translates $t$ and preserves the test. Normalize the signs at the last vertex to positive by an arbitrary switch, leaving 21 bits. An odd switch negates all perfect matching products, so the sign sets on complementary sides must then be negatives of each other. Exactly 421 assignments pass in each parity with disjoint lists. The script recovers all 842 by permuting and normalizing the following five representatives. Since no normalized assignment passes in both parities, each passing original assignment is a permutation followed by an **even** switch from the listed representative.

* All positive, one pattern.
* Four pairs, 105 patterns. Label the vertices by 00, 01, 10, 11 twice each, making an edge negative precisely when both bits change.
* The integer 7902, 630 patterns. Read from the least significant bit, with a one indicating a negative edge. Number the vertices 0 through 7 and order edges $ji$ by increasing $i$ and then increasing $j<i$.
* All negative, one pattern.
* Negated four pairs, 105 patterns.

## The forbidden sums check

A successful $t$ with a nonempty $G_t$ must let every available edge extend to a perfect matching in $G_t$. This follows by appending its mark to the three-view triangle and extending the resulting four. If $G_t$ is empty, then $\kappa$ is all negative after translation by $t$. All edge sums in these translated labels are already forbidden, because their graphs are $K_{2,6}$. If zero succeeds, the other 27 successful third rows at those fixed $y,z$ would therefore differ by four signs from the row giving zero. Choose one. Its prescribed mark is also perpendicular to the original third row. This gives four marks, hence a frame, impossible since all three views are represented and $G_0$ is empty. Thus the empty graph also gives a forbidden sum.

Let $D$ be the set forbidden by these rules. For nonzero $e$ put

$$
V_e=\mathrm{affspan}\{s:s,s+e\in D\}.
$$

Write the three cross sign matrices as $A,B,C$ in cyclic order. When $s,s+e$ are forbidden, comparing $F(x,y,z)$ and $F(x,y,z+e)$ for $x+y+z=s$ gives

$$
C_{z,x}C_{z+e,x}=B_{y,z}B_{y,z+e}.
$$

For fixed $z$ the left function of $x$ is balanced by orthogonality. It is invariant under differences of the candidate $s$, by applying this identity with $y$ fixed. Thus $V_e$ cannot be the whole space. The script finds ten violations for word 7902 and 28 for all negative.

In the negated four-pair case $D$ has size 28 and every $V_e$ has size 32. The row ratio above is therefore constant on each of two cosets and has opposite values on them. For $a=3$ (the first two vertices, a forbidden label), the script checks $a\notin V_{a+t}$ for each $t\notin D$. Starting at any triple of sum $a$, change the third label by $e=a+t$. Comparison of the row ratio at $x$ with its value at $s+y+z$, for $s,s+e\in D$, gives opposite signs since $a$ and $s$ lie on opposite sides. Thus the triangle product changes from positive to negative. This forces every one of the 36 outside labels to succeed, contradicting 28.

## Conclusion

Only the balanced and four-pair types remain. The [count of octads through a triangle](SixteenProof.md#why-21-is-decisive) excludes four pairs globally, because $5\nmid21$. The signs used here belong to the shared quartets on the same 24 vertices throughout. The resulting vertex switch is even on every octad and is therefore legal. Relabel so that $\kappa=+$.

At fixed $y,z$ there are 28 successful $t$. If a matching $M$ occurs in a frame extending these marks, its four successful labels forming a plane are either its four matched edges, or zero and the three splits into two matched pairs. Suppose an edge $p$ is absent among the 28 successful labels. Every four-four split with both ends of $p$ on one side must be present. Append $p$ and the opposite edge on that same side to $y,z$, extend the four and use the second plane since the first would contain $p$. Every absent edge therefore requires 15 splits. Each split can serve only 12 edges. If $m$ of the 28 edges are absent, only $m$ slots remain among the 28 successes, so $15m\le12m$. Hence all successes are edges. This yields 16 completions and [the turn follows](SixteenProof.md#recover-the-turn).

*AI-generated argument by APPD, reviewed independently by Reviewer 2 and Surfer. Human review remains open.*

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
