# Erase the names

*Research note for independent review*

**The old geometry does not decide how both marks move.** Two explicit rules have the same old points, the same switches, the same starting list, and the same moves on rays. Both pass every return. Even if we add all 256 extra points on each of any four prescribed drawings, their point sets still match by exchanging some pairs of old marks. Five drawings can tell the rules apart, even with every point unlabeled.

Now add **every** transported drawing and erase everything except distances. We can recover which points were old, which two form a pair, and which drawing each new point belongs to. The two resulting clouds are different even without names.

## What is given, and what is added

Use the integer Leech rows of squared length 32, up to reversal. For a ray r put uᵣ=r/√32 and Pᵣ=uᵣuᵣᵀ. Its two old marks are

    Pᵣ + dᵣ,   Pᵣ − dᵣ.

The dᵣ are orthonormal and perpendicular to the symmetric matrices. Use the trace inner product on matrices. **Any** permutation of the two marks on each ray separately is already an isometry of the old set. It acts by changing signs of the dᵣ.

A drawing X consists of the 120 rays in an image of the starting octad. Its projector Pₓ has rank eight. A choice of signs f on X gives a new mark

    m(X,f) = (Pₓ + ∑_{r in X} f(r)dᵣ)/8.

We add the switch orbit of one such mark to each drawing. This addition is extra information. Each old or new mark has squared length two, so a distance determines its inner product by 2 minus half the squared distance.

### A fixed ray already shows the ambiguity

Use the move distinguished by 1234 in the sextet of consecutive fours. It fixes r=4(e₅−e₆). On the octad 5,7,9,10,13,15,21,23 put alternating entries +2,−2 in that order and zero elsewhere. This row y has sum zero in each block, misses the distinguished block, and is fixed by the move. Its switch changes a sign on v by the bit y·v/8 modulo two. On r the bit is one.

Start with the lift carrying both labels unchanged and compose with this switch. It is still an involution because the two operations commute. One lift fixes both old marks on r, the other exchanges them. They differ even after reversing the names of the two marks on r. **If we allow a switch to be appended to a move**, this particular ambiguity disappears. The next one survives.

## Two explicit rules, without a classification assumption

Write L for the integer row lattice and V=L/2L. On V use

    b(x,y)=x·y/8 mod 2,      q(x)=x·x/16 mod 2.

The form b is perfect. Indeed the parity, code, and sum conditions give lattice index 2^(23+12+1), so the Gram determinant for the pairing divided by eight is one. Thus linear functions on V are exactly the switches. Every ray has q=0. In any drawing the ray classes span a totally singular space Uₓ. This holds on the initial octad by the row formulas and is preserved under all row moves.

Choose a bilinear form β with β(x,x)=q(x) and β(x,e)=0 whenever e is an edge ray 4(eᵢ±eⱼ). Such a form exists. Begin a basis with the span of the edges, which is totally singular, and use the upper triangular matrix with q on its diagonal and b above it. Then β(x,y)+β(y,x)=b(x,y).

* **Rule zero.** Use all positive signs on each drawing and their switch images. Move marks without reversing signs.
* **Rule one.** On Uₓ take a quadratic function Qₓ with zero constant and polarization β restricted to Uₓ. It exists since this restriction is symmetric with zero diagonal. Use the signs (−1) raised to Qₓ on the rays, and their switch images. The choice of primitive is immaterial because two differ by a linear function. Extend such a function from Uₓ to V to obtain a switch.

The two rules give the very same 256 lists on the initial drawing. On each of its triangles x,y,x−y the Rule one sign product is (−1) raised to β(x,y). Each such triangle contains an edge, so this is positive. On the initial octad a list positive on triangles is a switch. Briefly, the difference-edge bits give a cut on eight vertices, and sum edges have that cut plus one common bit. Reversing four successive disjoint pairs in an octad row returns the same ray and forces an even cut. One further bit fixes all octad row signs by two-position changes. This leaves at most eight bits, all realized by the 256 switches.

To lift a row move g in Rule one, multiply the sign on input x by (−1) raised to a quadratic function with polarization

    β(x,y) + β(gx,gy).

This is an alternating form. The lift carries the full orbit on each drawing to that on its image, since the two resulting quadratic functions differ only by a linear function. For an involution, a primitive F can be made invariant. The function F+F∘g is linear and vanishes on ker(1+g), so equals a linear form composed with 1+g. Add that form to F. This proves the two rules admit actual involutory lifts and satisfy all returns. No assumption about a complete list of possible rules is needed.

## Recovering the data from distances

**First find the old marks.** An old mark has inner product in (1/32)ℤ with every point. With another old mark this follows by squaring the normalized ray product, apart from the two marks on its own ray, where it is immediate. Against a new mark its matrix contribution is ‖Pₓr‖²/256. Move X to the starting octad. The squared projection of an edge, octad row, or odd row belongs to 0, 8, 16, 32, since octads meet evenly. The remaining contribution is 0 or ±1/8.

Every new mark fails that test. Here is a way to see the witness on paper. Circle the first eight places. Split the 24 places into blocks of four with 1239 as the first block. The circled counts are

    3    1    1    1    1    1.

Indeed the six counts have the same parity. Perform the block move. Each matrix entry in a block has magnitude 1/2. Hence the trace of the product of the original and moved projectors is (3²+1²+1²+1²+1²+1²)/4 = 7/2. For any drawing X transport this **pair of drawings together** to make X the first, and call the second Y. The inner product of any new mark on X with any on Y is

    (7/2 + sum of the relative signs on shared rays)/64.

It is an odd multiple of 1/128, so it cannot pass the old-point test. There is no need to know the signs or choose a special mark on Y.

**If we show only five drawings, count neighbors instead.** Join two points at inner product 1/16. A point of the old set has 94,208 neighbors already in that set. By [transitivity on old rays](https://github.com/MaraAlexeev/monster-route-lean/blob/156f01299824ca73e8961d7c0fa380b25bebb9da/Classical/Calculations/Plane/TwoHexagons/ThreeRightAngles.md#why-the-moves-are-available) use the edge 4(e₁−e₂). We need absolute integer dot product 8. No other edge works. An octad must contain exactly one endpoint, giving 2(253−77) × 64 rays by the five-set design. On an odd row the two underlying code signs must be different, even if one entry carries the exceptional magnitude three. This gives 24 × 1,024 more rays, and each ray gives two marks.

A new point has only 69,120 old neighbors. Its supporting rays give inner products 0 and 1/4. The other rays must have squared projection 16. These are the 2 × 8 × 16 edges with one endpoint inside, the 280 × 64 octad rows with four positions inside, and the 8 × 2,048 odd rays with the exceptional entry inside. The 280 octads come from 70 four-subsets, each with four extensions besides the starting octad. Double the ray count for marks. Even adding every new point from five drawings gives at most 69,120 + 5 × 256 = 70,400 possible neighbors. **Keep exactly the points with degree above 80,000.** This recovers the old set without any given labels.

**Then find the pairs.** Among old points join two when their inner product is 1/16. The two marks on a ray have exactly the same neighbors. Conversely that adjacency records b(r,s)=1. Indeed two different rays have absolute integer dot product 0, 8, or 16 by integrality and the minimum length. The ray classes span V. To see this, subtract an odd minimal row if needed, then octad rows to clear the code layer modulo four, using that octads span the code. Remaining rows 4k with even total of k are generated by edges. Equal neighborhoods therefore force the same class in V by nonsingularity. Distinct rays cannot have the same class. Otherwise (r+s)/2 and (r−s)/2 are both nonzero lattice vectors with squared lengths adding to only 32. So equal neighborhoods recover exactly the old pairs.

**Finally find each drawing.** Compare a new point with the two marks of every old pair. The two distances differ exactly on its 120 supporting rays. Call the closer mark on each such ray its preferred mark. This reads the sign intrinsically. Equal supports group the new points into their drawings.

## What five drawings detect

Ask whether one can choose a preferred old mark on every ray so that, on every drawing, **some one new point realizes all 120 choices**. Rule zero says yes. Rule one says no. This question uses only the incidence and distances just recovered. It makes no reference to names, signs, or moves.

The witness is the [five-line pentagram](Pentagram.md). Its five drawings are the starting octad and four two-step images. On each line choose one new point and multiply its four indicated signs. Each crossing ray occurs twice. Any global choice realized on all five drawings would give total product +1. In Rule one each line's four classes sum to zero, so a switch on any line leaves the answer unchanged. The pentagram calculation gives −1. Consequently **no distance-preserving bijection between the two complete clouds exists**, even one allowed to mix all point types at the outset.

### Why four drawings cannot do this

Here the input consists of the old set and the **complete switch orbits** on at most four prescribed chart supports. It does not include fixed names for the two marks, a distinguished representative per orbit, or signed paths. We show that one simultaneous orthogonal sign change of the dᵣ matches these data.

Write each drawing's Rule one list as bits Qᵢ(r). To match Rule zero we need bits t(r) on rays and linear functions ℓᵢ on the chart spans such that Qᵢ(r)=t(r)+ℓᵢ(r) at each incidence. If this linear system is inconsistent, adding some equations cancels all unknowns and gives one. Thus every ray occurs evenly and the selected ray classes at each chart sum to zero.

Pair equal selected rays between charts. For each chart pair i,j let vᵢⱼ be the sum of the classes paired there. The incident labels at each chart sum to zero. Add empty charts up to four if necessary. The three labels joining charts 1,2,3 are pairwise b-orthogonal because any two share a chart. Their span is totally singular. All other labels belong to that span by the vertex sums. Take one quadratic primitive Q* of β on this span.

In the selected sum of Qᵢ-values, combine the rays going from i to j into vᵢⱼ. The correction is the sum of β on their unordered pairs. It occurs at both ends and cancels. Replace Qᵢ on the incident labels by Q*. Their difference is linear on the incident span, and these labels sum to zero. Every Q*(vᵢⱼ) now occurs twice. The sum is zero, a contradiction. Thus the matching exists. It can depend on the four drawings.

Five is minimal in this precise sense. For any prescribed four chart supports there is a matching isometry between the two rules. For the five pentagram drawings the degree test recovers the old points and the sign test distinguishes the rules even if all labels are erased. For the full cloud use the circled-block test instead.

[Numerical checks of the examples](erased.py) · [Recorded counts](erased.txt)

## Scope

An actual signed lift on one named pair is extra information. Even after quotienting by ordinary switches and allowing arbitrary common relabelings, the two orbit geometries above differ. Extra structure could select one of them. The old angles and all returns alone do not. The proof does not decide which lifts extend to a prescribed full Monster action, and it does not construct the action on the unmarked spaces.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
