# Carry a second seven-digit row

[The four-edge rule](CubicLift.md) · [The bead game](SixBeads.md) · [Where the offsets come from](SixFaces.md) · [Replay](derivative.py) · [Output](derivative.txt)

**One set of moves fits all ten pairs of cubes, including reversal.** Write two rows of seven ternary digits. The top row is a normal line, so it has norm one and we may reverse all its signs together. The bottom row is unrestricted. There are $378\cdot3^7$ positions. A cubic on the top row tells us how to correct the bottom one. At the end we show why these particular permutations cannot extend to all binary switches.

## The rule

Let $E$ have coordinates $w=(x_0,\ldots,x_4,u,v)$, unit vectors $e_i,e_u,e_v$, and form

$$
q(w)=\sum_i x_i^2+2uv.
$$

Write $[w,r]=q(w+r)-q(w)-q(r)$. For $q(r)=1$ the reflection is $s_r w=w-[w,r]r$. Use the [axis positions](FiveSolids.md#from-cubes-to-letters) $p_k(ij)$ and put $h_{ii}=0$, $h_{ij}=\sum_{k\ne i,j}p_k(ij)$. Thus $h_{04}=h_{13}=1$, $h_{03}=h_{14}=-1$, with symmetry and zero elsewhere.

Each switch has a linear part $g$ and a homogeneous cubic $P$.

| Switch | $g$ | $P(w)$ |
|---|---|---|
| Axis $A_i(p)$ | $s_{e_i}$ | $-p(q(w)x_i+x_i^3)$ |
| Hub $B_i$ | $s_{e_i+e_u}$ | $(x_i+v)\sum_j h_{ij}x_j^2$ |
| $G$ | $s_{e_u-e_v}$ | $0$ |

Each acts on the top line $\langle w\rangle$ and bottom vector $y$ by

$$
(\langle w\rangle,y)\longmapsto
(\langle gw\rangle, g(y-\nabla P(w)-wP(w))).
$$

The gradient uses the polar form, so $[\nabla P(w),a]$ is the coefficient of $t$ in $P(w+ta)$. Differentiate formally before using $x^3=x$. The correction is even in $w$. For successive moves the cubics add with the same substitutions as scalar phases, by the chain rule and preservation of the form.

**Without derivatives.** Apply $g$ on both rows. At an axis add $p e_i$ on the bottom, and at $G$ do nothing further. At a hub set $r=e_i+e_u$, $m=\sum_j h_{ij}x_j^2$, $Z=\sum_j h_{ij}x_j e_j$. Add on the bottom

$$
-mr-(x_i+v)(Z+m\,gw).
$$

All inputs on the right use the old top row. These formulas follow by differentiation. In particular $q\ell+\ell^3$ for a linear form $\ell$ gives $\nabla P+wP=\nabla\ell$ at $q=1$.

## What the replay verifies

Use functions rightmost first. The replay records each permutation by its action on the 378 top lines, one offset at each input line, and its linear map on all $3^7$ bottom vectors. Composing these records checks every position.

* All switches square to one. Distinct axes at a slot braid. A hub braids with the three axes there and with $G$. All other distinct pairs commute.
* $A_i(1)A_i(0)$ translates by $e_i$. Its product with $B_i$, squared, translates by $e_u$ for every $i$. Conjugating by $G$ gives $e_v$.
* For each $i<j$ and each third cube $k$ reverse the chain with successive swaps $A_i(p_i(jk)), B_i,G,B_j,A_j(p_j(ik))$. Multiply this reversal by the three spectator switches $A_t(p_t(ij))$ for $t\ne i,j$. All three choices of $k$ give the same operation $S_{ij}$. The adjacent $S_{ij}$ obey the symmetric group relations. On both linear parts they act by minus the slot transposition, negating $u,v$ too. Conjugation transports every hub and every named axis by that transposition, and fixes $G$.

Thus actual permutations on the same states implement every change of names. In particular the cycle of the other three cubes commutes with both retained hubs. On each bead chain the five swaps act faithfully as $S_6$ on the four translation directions $e_i,e_j,e_u,e_v$ by the [difference calculation](SixBeads.md#the-common-subgroup). The four translations lie in the action too. This gives the whole $3^4{:}S_6$ for each pair.

## The exact kernel

Project to the linear part and call its image $R$. Uniform bottom translations form a normal subgroup $T\cong E$. The replay starts with the eleven lifts $A_i(0),B_i,G$. They are conjugate since the braid edges connect them. Conjugating by these eleven generators reaches all 378 norm-one normal lines. The first lift found at each line is kept. On every return the two lifts differ by a uniform translation along that normal. These $378\cdot11$ checks suffice for conjugation along arbitrary words, since translating uniformly is normal. The other axes differ from the starting ones by such translations.

A kernel element adds some vector $t(w)$ on each line. Its commutator with every starting lift belongs to $T$ by the closure check. Hence

$$
t(gw)-g t(w)
$$

is constant in $w$ for each of the eleven generators. Subtract a uniform translation to make $t(e_0)=0$. Every generator except $B_0$ fixes that line, so its constant vanishes. Now $t(e_1)$ is fixed by every axis flip, by $G$ and by $B_2$, so it is zero. Since $B_0$ fixes the line of $e_1$, its constant also vanishes. Transitivity now gives $t=0$. **The kernel is exactly $T$.**

This extension does not split. A splitting would give an affine action on $E$ alone with the prescribed linear parts and translations. Let the cycle $(234)$ have offset $a$. By involutivity the offsets of $A_i(0),B_i$ lie along their normals and are fixed by the linear cycle for $i=0,1$. Its commutations with the hubs imply $a_0+ a_v=a_1+a_v=0$. Yet it advances the two end axes oppositely, requiring $2a_0=1$ and $2a_1=-1$.

## Return to the scalar action

The check also detects identities between the formal cubics. If $\nabla P+wP$ vanishes everywhere on $q=1$, pairing with $w$ gives $-P=0$ there, since $[w,\nabla P]=3P=0$. Hence all first derivatives vanish on that shell. Its vectors $e_i,e_i\pm e_u,e_i\pm e_v,e_i\pm e_j+e_u+e_v$ for $i\ne j$ detect every coefficient of a homogeneous quadratic. Thus the derivatives vanish identically. Only a cube of a linear form remains, and the shell spans $E$, so this too vanishes.

Consequently the same group acts by $(w,t)\mapsto(gw,t+P(w))$ on either shell $q=0$ or $q=1$ with nonzero $w$ and one extra trit $t$. Indeed the cubics compose by substitution, and the kernel over $R$ consists exactly of $q\ell+\ell^3$ by the uniform translations above. Each shell spans, and these shifts restrict to $(q+1)\ell$ there, so each action is faithful. For the zero shell use $e_u,e_v,e_i+e_u+e_v$. On $q=2$ the translations disappear.

## Size and limit

The group $R$ contains every norm-one reflection. It has index two in the full orthogonal group. Indeed reflections generate the latter by aligning an orthogonal basis one vector at a time. Equal nonzero norms allow reflection in the difference, or in the sum followed by a sign flip if the difference is singular. Any two norm-two vectors can be joined via a norm-two vector perpendicular to both. Their common perpendicular has a nondegenerate part of dimension at least three, and every nondegenerate two-dimensional form over this field represents both nonzero values. Perpendicular norm-two vectors have norm-one difference. Hence all norm-two reflections are conjugate under $R$, giving index at most two since $R$ is normal. Each norm-one reflection swaps $(702-234)/2=234$ pairs of norm-two vectors, while $-I$ swaps 351 pairs. The index is exactly two.

For six successive perpendicular unit vectors the counts are $756,234,72,30,12,2$, checked in the coordinate complements. The last norm-two vector has two choices. Thus $|R|=9,170,703,360$ and the extension has order **20,056,328,248,320**.

Finally $A_0(1)A_0(0)$ has no fixed position while $B_0 A_0(0)$ fixes $(\langle e_1\rangle,0)$ because $h_{01}=0$. The full [twelve-letter rules](TwoBraids.md) would make them conjugate. Choose an ordinary pair $P$ crossing the cut $A_0(0)$ within one side of $A_0(1)$. Both $A_0(1),A_0(0),P$ and $P,A_0(0),B_0$ form three-switch paths. On each path the adjacent products are conjugate by the four-letter swap relations. This rules out extending this specific permutation action. Even mixing the two models fails by the [spectator test](CubicLift.md#what-the-next-switch-would-have-to-do). Other actions of the same local group remain possible.

Run `python3 -B derivative.py` with the standard library.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
