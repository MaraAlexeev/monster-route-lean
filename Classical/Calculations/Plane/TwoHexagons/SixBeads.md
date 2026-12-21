# Six beads between three cubes

[The five solids](FiveSolids.md) · [Forty drawings](Forty.md) · [The unlabelled graph](CubeGraph.md) · [The 364-point model](Triple.md) · [Replay](six_beads.py) · [Transcript](six_beads.txt)

**A proposed reduction for review.** Three overlapping arrangements fit together in a small way. Color six beads with three colors. Interchange adjacent beads. To change the third cube, move the colors of the two end beads back one step. This commutes with the three middle interchanges. One of those commutations is exactly the relation needed to combine two larger, independently constructed groups. The unanswered question is whether that commutation can be realized on the larger objects while retaining their symmetries.

**Which way to turn?** [Two triangles](TwoTriangles.md) show why reversal forces the two ends to take opposite steps and how the two surviving character lists are related. The projected group comparison leaves [one switch on three axes](TwoTriangles.md#the-remaining-comparison).

**Where do the six places come from?** [Two triples of cubes draw a hexagon](SixFaces.md). The [overlapping boards](BoardRoutes.md) explain the three color totals. [Four edges](CubicLift.md) give all ten local bead groups at once and an obstruction to the next switch. A [separate character test](BeadSignTest.md) explains why pairwise agreement is insufficient.

## A result at each scale

| What we start with | What follows | Scope |
|---|---|---|
| At each vertex the neighborhood is a $3\times3\times3$ board. Distinct cells are joined when they share a coordinate. | [Forty vertices and 36 switches](Forty.md) | Every connected graph with the stated local rule. |
| The unlabelled graph of changes of three out of five cubes | [Three squares determine a switch](CubeGraph.md) | Its automorphism group is exactly the binary group $L$. |
| One triple of cubes, its three hub switches and the last switch | [An explicit model on 364 points](Triple.md) | The model exists independently. Its necessity assumes the original binary group survives the full relations. |
| Three triples containing the same two cubes | Six beads with three possible color totals | The common moves act on each total. Changing the third cube cycles the totals. |

None of the small models is assumed to be a faithful action of the entire group.

## The game

Number the cubes 0 through 4. Keep 0 and 1 in play. Choose 2, 3 or 4 as the third cube. Call the three drawings $012,013,014$.

Use the colors $0,1,2$ modulo three. Two words of six colors are the same if one adds the same number to every bead. There are $3^5=243$ words. The **total** modulo three is well defined because adding a color six times changes nothing modulo three. Each total gives 81 words.

~~~text
            a₀     B₀      G      B₁     a₁
         ● ──── ● ──── ● ──── ● ──── ● ──── ●
         ↑                                  ↑
       subtract one                      subtract one
~~~

Each named switch interchanges the adjacent beads. Subtracting one at both ends adds one to the total. Thus the three totals correspond to the three choices of the third cube. Notice that only total zero admits a word fixed by all five switches. Such a word has all beads alike.

## Why these are the cube moves

Use the [cyclic orders of the five cubes](FiveSolids.md#from-cubes-to-letters). In a triple the first axis at each active cube pairs the other two active cubes. In $012$ let $a_0,a_1$ be those first axes. **Keep those very same two switches** when the third cube changes. Their positions, counting from zero in the new cycles, are as follows.

| Triple | First axis at 0 | First axis at 1 | Positions of the original axes $(c_0,c_1)$ | Total |
|---|---|---|---|---|
| 012 | 12 / 34 | 02 / 34 | $(0,0)$ | 0 |
| 013 | 13 / 24 | 03 / 24 | $(2,1)$ | 1 |
| 014 | 14 / 23 | 04 / 23 | $(1,2)$ | 2 |

Here and below we rename the three active indices in the triple calculation to match the chosen drawing. The [five-digit action](Triple.md#the-five-digits) restricted to these switches leaves the third cube digit unchanged. Write the remaining four digits as $x_0,x_1,u,v$.

* $a_i$ replaces $x_i$ by $c_i-x_i$.
* $B_i$ adds $x_i+v$ to both $x_i$ and $u$.
* $G$ interchanges $u$ and $v$.

For bead colors $y_1,\ldots,y_6$ take differences $D_i=y_i-y_{i+1}$. These determine the colors up to a common shift. Set

$$
(D_1,D_2,D_3,D_4,D_5)
=(x_0+c_0,\ x_0+v,\ u-v,\ x_1+v,\ x_1+c_1).
$$

Each switch negates its own difference and adds its previous value to the neighboring differences. That is exactly an adjacent interchange. The map is injective for fixed offsets, by reading off $x_0,x_1$, then $v$, then $u$. Its image consists of all 81 words with

$$
\sum_j y_j=D_1-D_2+D_4-D_5=c_0-c_1.
$$

Going from one row of the table to the next changes the first difference by $-1$ and the last by $+1$. It is exactly the end-bead move.

### Why the fixed positions matter

Identifying the 81 states of one drawing with those of the next, while keeping the same five switches, fails immediately. One drawing has a simultaneous fixed point and the other does not. The three color totals let us keep them separate and relate their actions.

The difficulty persists on the [364 null lines](Triple.md). The five switches together fix four lines in the first drawing and one in each of the others. More generally, even taking arbitrary nonempty disjoint unions of the natural projective point actions, including either nonzero norm, cannot identify the first and second drawings equivariantly for all the shared moves.

To see this, consider the four translations $R=\langle r_0,r_1,z,z'\rangle$ of [the five-cube calculation](FiveSolids.md#the-seventh-coordinate). In the notation of the triple model, a line represented by $p$ has trivial $R$-stabilizer exactly when $(d,p)\ne0$. For $(d,p)=0$ the translations only add multiples of $d$, so a subgroup of dimension at least three fixes it. Otherwise scale to $(d,p)=1$. We may write $p=h+w+td$ and all four translations act freely. Both cases follow by substituting in $T^d$.

On this free part the same four digits and one unused digit describe $w$, and the norm determines $t$. At total zero there is a simultaneous fixed position in every norm class. At either other total there are none, since fixing the two hubs requires $x_0=x_1=-v$, whereas the end switches require $2x_i=c_i$. This obstruction concerns these particular permutation actions. It is consistent with an embedding of the groups into a larger one.

## The common subgroup

Assume the [two-braid relations](TwoBraids.md#the-drawing) and that $L$ embeds. The subgroup $H$ generated by the two axis triples, $B_0,B_1,G$, is

$$
H\cong 3^4\!:\!S_6.
$$

Indeed $R$ is normal in it by the [conjugation laws](FiveSolids.md#what-seven-digits-capture). The five consecutive switches in the drawing satisfy the adjacent-swap relations of $S_6$. Their action on $R$ is the permutation action on the zero-total six-tuples modulo constants. This is faithful. A permutation fixing every difference of unit vectors modulo constants fixes it literally, as the discrepancy is supported on at most four positions. Such a permutation fixes all six positions. Thus the five switches generate a copy of $S_6$ meeting $R$ trivially. The remaining axes come from the turns $r_i$. Equivalently, changing the first axis to the next supplies translation by $(-1,1,0,0,0,0)$, whose permutations span the zero-total space modulo constants.

### Changing the third cube

Let $\pi=(234)$ and $\sigma=(34)$ act on cube indices and on the names of their pairings. They belong to $L$ by [the slot permutations](CubeGraph.md#how-to-make-the-graph). They preserve both pair tables at 0 and 1, hence commute with $B_0,B_1$ by the table stabilizer property. They commute with $G$.

On the six beads $\pi$ acts by adding $t=(-1,0,0,0,0,-1)$, and $\sigma$ negates the colors. These give the correct conjugations on $H$. In fact $t-(12)t=(-1,1,0,0,0,0)$, the other end has the opposite shift, and the middle swaps fix $t$. Negation reverses both cycles and fixes the five starting swaps. The two permutations of cube names generate $S_3$ disjoint from $H$, since $H$ centralizes the individual axis switches on all three other cubes. Thus

$$
\langle H,\pi,\sigma\rangle
\cong (\mathbb F_3^6/\langle\mathbf1\rangle)\rtimes(S_6\times C_2).
$$

Here $t$ supplies the missing total, and negation is outside $S_6$ since that faithful group has trivial center. The order is $243\cdot720\cdot2=349\,920$. This is a faithful action for these moves. It does not represent all five-cube switches.

### The exact overlap, including the possible sign

Write $J_{01k}$ for the full active group of [the triple calculation](Triple.md#why-the-full-local-action-is-forced), with its three hubs and $G$. Under the hypotheses above,

$$
J_{012}\cap J_{013}=J_{012}\cap J_{013}\cap J_{014}
=H\times\langle c\rangle ,
$$

where the last factor is trivial or the order-two scalar sign of the triple model. Here is why the sign is the same in all three groups.

In the notation of that proof take $b=\alpha_0+\alpha_1$. The word $K_b$ reverses the six positions, and $k_b=-s_b$ on the five-space. This $k_b$ swaps $\alpha_0,\alpha_1$, sends $d$ to $-d$, and negates the remaining basis vectors. In binary coordinates it exchanges slots 0 and 1, matching their axes by the transposition of their names, and fixes every other slot pointwise. In particular it commutes with $\pi$. So does $K_b$, since the end-bead shift is invariant under reversal. Their product $c=K_b k_b^{-1}$ is therefore the same sign in the other two triples by transport. It is outside $H$ if nontrivial, since $H$ has trivial center by its faithful action on $R$ and the absence of nonzero $S_6$-fixed translations.

Conversely a shared element centralizes the three axis switches at slot 2, since $J_{013}$ does. In the projective model of $J_{012}$ these reflections have normal lines through $\alpha_2,\alpha_2+d,\alpha_2-d$. Centralizing them fixes each of the three normal lines and hence the radical line of their span, $\langle d\rangle$. One can see this directly on linear lifts. A reflection cannot be conjugate to its negative, since the eigenspace dimensions differ.

Take the unique lift fixing $d$ as a vector. It fixes $\alpha_2$ too, since it preserves each of the two other normal lines. The stabilizer of the line of $d$, modulo scalars, has the same structure as the [stabilizer of the line of $f$](Triple.md#matching-the-bound-and-ruling-out-hidden-quotients). There are $3^5$ translations and a group of order 51,840 on the perpendicular quotient. The latter acts transitively on the 72 vectors of norm one, since it acts transitively on the 36 reflecting lines and a reflection negates its own normal. Fixing $\alpha_2$ modulo $d$ therefore leaves at most $51840/72=720$ choices. Fixing its lift cuts the translations down to $3^4$ by one nonzero linear equation. The upper bound modulo signs is $720\cdot81=58\,320$, already attained by $H$.

## Why the turns cannot all commute

There is another obstruction to joining charts. Inside one triple all the translates of the common turn $z$ by its binary group commute. Across different triples the same assertion is false. We assume as above that the binary group embeds. This calculation does not require $G$.

At each of the five cubes take consecutive axes $a_i,b_i$ and write $P_i=B_i a_i$, $Q_i=B_i b_i$. With $[x,y]=xyx^{-1}y^{-1}$ one has

$$
Q_i=P_i r_i^{-1},\quad P_i r_i P_i^{-1}=r_i z^{-1},\quad [P_i,Q_i]=z .
$$

The middle equality follows from $B_i r_i B_i=r_i^{-1}z$. All these elements centralize $z$ and elements from distinct slots commute. Thus the five pairs generate a group of order $3^{11}$ with center and commutator subgroup both $\langle z\rangle$. Indeed every word collects to $z^c\prod_i P_i^{p_i}Q_i^{q_i}$ with exponents modulo three. Commuting this word with the ten generators detects all ten exponents, and $z$ has order three. This is an extraspecial group of exponent three.

Why do these elements occur among the turns from the drawings? Within a triple the translation for the special first axis $\alpha_i$ is $B_i a_i$. The [mirror calculation](FiveSolids.md#adding-three-translations) represents $z$ by translation through $\lambda=-2\alpha_i-\beta_i$. Since $(\lambda,M)=1$, the product of $z$ with the inverse of its conjugate by $s_M$ translates by $M$. The ordinary mirrors carry that root to every other root. Hence the conjugates of $z$ generate all the translations of that triple. Change the third cube from 2 to 3 while keeping 0 and 1. The preferred axis at 0 changes from $a_0$ to $b_0$. Thus two individually commuting families supply $P_0,Q_0$ whose commutator is the original turn itself.

## One remaining commutation

Here is an equivalent construction target using two concrete finite groups. Neither needs the Monster to be defined.

1. Take $A=L\times\langle G\rangle$, with $L$ obtained from the [unlabelled five-cube graph](CubeGraph.md) and $G$ an independent involution.
2. Take $J$ to be the **linear** [seven-coordinate model](Triple.md#construction) for $012$, retaining the scalar sign. Its $G$ is reflection in $e+f$. Its extra switch $B_0$ is reflection in $\alpha_0-f$.
3. Identify the 36 binary switches on $012$ and $G$ across the two groups. This common subgroup is $F=W\times\langle G\rangle$, with $W$ the group of the 40-point drawing. Impose just one more relation.

$$
\boxed{\pi B_0=B_0\pi.}
$$

**Claim.** The resulting group $(A*_{F}J)/\langle\!\langle[\pi,B_0]\rangle\!\rangle$ is the [two-braid presentation](TwoBraids.md#the-drawing). Here the amalgamated product means using both multiplication tables and equating the elements of their common subgroup. This is a reduction of the construction problem. It gives no independent guarantee that the two groups remain embedded after imposing the commutation.

**From the new rule to the old rules.** Use cube 0 as hub, so the twelve letters lie in four triples numbered 1 through 4. Inside $J$, the switch $B_0$ commutes with all fifteen ordinary pair switches on the six letters of slots 1 and 2. For the nine cross-pairs this is precisely the rule that the axis at 0 pairs 1 with 2. Transport by $\pi$ and $\pi^2$. This gives all pairs on slots 1 and 3, then 1 and 4. Their union is connected on the twelve letters, so these transpositions generate every ordinary permutation. In $J$, $B_0$ already braids with the single hub axis, which is a cut, and with $G$. This gives every old relation. These generators suffice, since the other hubs in $J$ are conjugate to $B_0$ by the [three-cube swaps](FiveSolids.md#bringing-the-other-two-cubes-into-the-same-calculation).

**Conversely.** In the two-braid presentation $\pi$ preserves the hub table, so it commutes with $B_0$. The [translation and shortening proof](Triple.md#why-the-full-local-action-is-forced) shows that the abstract relations supplied by the old presentation on a triple present the explicit linear group $J$. Thus the old presentation receives a map from $J$, agreeing on $F$. In particular this uses only identities before the noncollapse test in that proof. Even the all-switches-equal quotient receives this map by determinant, since the generators are reflections. The two maps undo one another on $L,G,B_0$.

**Why the last relation has mathematical content.** Before imposing it, neither $\pi$ nor $B_0$ belongs to $F$. The former moves a spectator slot and the latter sends $\alpha_0$ outside $P$ while $F$ preserves $P$. Thus the commutator is a reduced alternating word of length four in the free product with amalgamation. It is nontrivial there by [the normal form theorem for amalgamated products, Theorem 5.19](https://people.maths.ox.ac.uk/bays/GGI22/script.pdf#page=29). The six beads realize the commutation on the shared moves, but the relations on the shared subgroup $F$ alone cannot force it on the larger groups.

**Next experiment.** Seek compatible actions of $A$ and $J$ on a common set with agreement on $F$ and the displayed commutation. It suffices to distinguish two of the original switches. The fixed-position test rules out assembling this set just from the natural projective points of triples. A viable construction needs other objects or a different action. This would address [the noncollapse question](NextStep.md) independently of the existing large matrix witness.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
