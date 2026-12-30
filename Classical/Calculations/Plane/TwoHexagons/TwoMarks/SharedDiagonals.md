# When repeated diagonal moves agree

Here is an extra simplification of [the two-rule result](ThreeMoves.md) under a genuine additional hypothesis. Use involutory signed lifts. Within each sextet require the six moves to commute, as their unsigned row maps do. Whenever two designated blocks form an octad, the product of those two moves negates the octad on rows. Require every implementation of this negation to agree **as a signed permutation**, even across different sextets. The usual within-sextet relations and exact signed agreement of the repeated diagonals in particular suffice.

**Assume in addition full global consistency, exactly the return test on the starting chart for arbitrary words. Then rule zero is forced.** Shared diagonals and within-sextet identities alone do not imply consistency. Under all three hypotheses it is possible to order the sheets globally so that

1. The initial signs have the usual switch pattern.
2. Every octad negation is unsigned.
3. On a given sextet all six lifts use one common switch. It has just seven free bits. These bits can be chosen separately on every sextet.

Conversely this form gives consistent lifts obeying the extra identities. The repeated-diagonal hypothesis matters. Agreement of the underlying row permutations, or merely agreement of the triangle effects of different implementations, would not justify the argument below.

## An honest action of the code

Write Dₐ for the signed diagonal of an octad a. For two octads meeting in four, their three nonempty regions are blocks in a single sextet. Thus they commute and DₐDᵦ=Dₐ₊ᵦ. As in [ThreeMoves](ThreeMoves.md), when the intersection has size two or zero one can write one octad as the sum of two meeting in four and both meeting the other in four. This proves all Dₐ commute. The octad linearity lemma of [OneReturn](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/OneReturn.md#why-the-octad-relations-suffice) now extends D to a genuine action of the binary code C. This step does not need to identify the action of the all-ones word yet.

Remove the global sheet ordering t in the two-rule theorem so the transported triangle bits are λP. The diagonals preserve every coordinate octad and P vanishes on every triangle therein. Therefore on each coordinate octad Dₐ has a local switch pattern.

Write its edge signs as xₐ(i)+xₐ(j) on a difference and xₐ(i)+xₐ(j)+cₐ on a sum. These formulas hold globally since every three vertices lie in an octad, and the cut xₐ has even parity on every octad, so belongs to C. It is defined up to complement. Commuting Dₐ,Dᵦ on an edge shows cᵦa=cₐb modulo complement. This forces c=0, since the code modulo complement has dimension greater than one. Composition now makes a↦xₐ a linear map modulo complement.

## Removing all edge signs

For a row on octad U with negative subset h, the Dₐ sign is

    h·xₐ + k(a,U).

Indeed changing a pair of signs uses the known edge cut. Comparing DₐDᵦ and DᵦDₐ on this row gives

    |U ∩ b ∩ xₐ| = |U ∩ a ∩ xᵦ| modulo two.

Here the elementary [disjointness argument from TwoMirrors](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/TwoMirrors.md#why-a-switch-changes-its-own-eight-vertices) applies. For an octad a and a disjoint octad U, the intersection U ∩ xₐ is a codeword by self-duality, hence empty or all of U. Any two positions outside a are together in an octad disjoint from a, by splitting a in a sextet. So xₐ is constant outside a. Modulo complement the cut is either zero or a. For distinct intersecting octads the choice must agree, since some octad U meets the intersection oddly. Otherwise their intersection would be a nonzero codeword of weight at most four. By connectivity the same choice holds throughout.

If xₐ=a, conjugate all lifts by the global switch from the row 1−4e₁. This reverses just the sum rays among edges. The change of sheet order cancels exactly xₐ because Dₐ interchanges the sum and difference precisely when a separates the two positions. A global switch preserves every triangle bit. We can now take xₐ=0 for every a.

## A tetrad would have to be legal

The sign k(a,U) is now constant on rows of U and linear in a. If a=U or a is a disjoint octad then k(a,U)=0. Indeed a and U are unions of blocks of one sextet. For disjoint octads, choose a third octad inside their union meeting both in four, as in ThreeMoves, to get such a sextet. Its row move sends an edge across the two blocks of U to a row on U. Dₐ fixes both rays and commutes with this move, so the edge and row signs agree.

Consequently k(−,U) vanishes on the whole subcode supported outside U. That subcode has dimension five and consists of zero, the complement of U, and 30 octads. The complement is a sum of two of those octads. Thus k(a,U) depends just on a restricted to U, and has the form

    k(a,U) = a·d_U

for a subset d_U of U. It is even since k(U,U)=0.

Take octads U,V meeting in a tetrad H, and W=U+V. A triangle of rows on these three supports has parity ε on H. A diagonal a changes this parity by |a∩H|. The two possible P-values differ by one, so transport gives

    d_U + d_V + d_W + λH ∈ C

by self-duality. This word is supported on three blocks of one sextet and therefore is a union of whole blocks. To see this, the six block counts must have the same parity and three are zero. If a block has count two, complement the full blocks, and also one count-two block if necessary, so the number complemented is even. This would give a nonempty word of size at most six.

On H the cuts d_U and d_V therefore agree up to complement. The same holds for a two-point intersection. Use the octad through those two points, two other points of U, and one other point of V. It meets each in four and transfers the pair comparison. Thus the value d_U(i)+d_U(j) on any pair is independent of U. These values form a global cut because every triple belongs to an octad. Write d for its vertex bits. The parities already proved show d belongs to C. On U the word d_U differs from d restricted to U by either zero or U. Therefore

    d_U + d_V + d_W ∈ C,

since U+V+W=0. The previous equation forces λH to be a codeword. A four-set is never legal, so **λ=0**.

## Making the diagonals unsigned

Conjugate by the switch of 2d. This leaves diagonal edge signs unchanged and adds |a∩U∩d| on the rows of U, clearing k(a,U). Now λ=0, so each Dₐ acts on signs by a switch on all rays. A switch trivial on the even rays is constant on the odd rays, by the odd cliques and their octad adjacencies. Write w(a) for this constant. It is a linear function of a.

The all-ones word acts trivially on rays. Its signed lift is the product of the six moves in any one sextet, hence commutes with each such move. It cannot reverse only the odd rays, since a sextet move can take an octad row to an odd ray. Thus w vanishes on the all-ones word, whether or not this relation was required initially. Write w(a)=k·a with k even. Conjugate by the switch of 4k. It adds k·a on odd rays and zero on even rays, making every diagonal unsigned.

## The seven bits

Within a sextet the product of any two moves now has zero sign. Since the lifts are involutions their six sign lists agree. The common list is a switch and is invariant under each of the six row maps, and hence under negating any two blocks. We classify these invariant switches.

Invariance under negating any two blocks forces the extra sum-edge sign c to vanish. For the edge cut x and any two-block union U the row formula gives |O∩U∩x| even for every octad O. Therefore U∩x is empty or U. Varying the two blocks forces x to be constant. So the switch is trivial on edges.

Every switch trivial on edges can be represented by a row 4k with k integral and even total sum. One direct proof uses the [triangle-flat list argument](ThreeMoves.md). The signs remaining on octad rows are a linear functional of their octads, zero on the all-ones word. Choose a representative k for it, and adjust by 2 in one position to give the required common residual odd sign.

Negating a pair of blocks changes the bit on every odd ray by the sum of k on those two blocks. Thus the six integer block sums sᵢ must share one parity m. Write sᵢ=m+2rᵢ. For a move g distinguished at block A, invariance means

    (g(4k)−4k)/2 ∈ L,

by the perfect lattice pairing. This vector equals −sᵢ at positions off A and s_A−4kⱼ at position j in A. Its parity is m. The second-bit support consists of whole blocks, with indicators rᵢ+m off A and r_A on A, modulo two. It is legal exactly when ∑rᵢ+m is even, equivalently when the total sum of k is divisible by four. The row sum condition holds automatically, since the sum is −4∑_{i≠A}sᵢ, congruent to 4m modulo eight.

Therefore take any binary k whose six block sums have the same parity and adjust by 2 in one position if needed to make the integer total divisible by four. Two such representatives give the same switch precisely when their binary difference lies in C. Indeed equality means 2(k−k′) belongs to L, and the sum condition is already satisfied. The binary words obeying the block constraint form the orthogonal complement of the five-dimensional space of even unions of blocks. This leaves

    24 − 5 − 12 = 7

free bits per sextet. All 128 choices work and are independent between sextets. In this ordering the signed operations on the six moves have exactly the same within-sextet relations as the row maps, and every common octad diagonal has zero sign.

With the starting mark fixed, a further check on the count is that the passing family in this exact-diagonal setting has dimension

    98,280 − 112 + 7 × 1,771 − 1 = 110,564.

Indeed the only remaining gauge redundancies are global switches commuting with every diagonal. The edge and row arguments force such a switch to be trivial on edges and of the form 4k with k orthogonal to every octad. Thus k is legal modulo two and the only remaining choice is a common reversal of all odd rays.

[Finite check](SharedDiagonals.py) · [Transcript](diagonal-checks.txt). The finite calculation tests the seven-dimensional invariant space and the proposed generators for every sextet. The implication from full global consistency is a paper proof.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
