# Recovering the old signs from the partners

Start with the [partner test](Partners.md) and all its geometric data, but allow **arbitrary signed permutations of the old differences** over their prescribed row maps. Keep the prescribed even turn. Add just the following kind of old comparison. Whenever an ordinary row word takes the starting coordinate octad drawing to any coordinate octad drawing, the starting positive point must arrive in the positive switch orbit there. This includes every return to the starting drawing. The two-sided interval comparison below suffices.

Then a reordering of the old pairs commuting with the prescribed even turn gives the bilinear rule. This proof uses the [ray stabilizer](RayStabilizer.md), the [switch commutators](../FullSwitches/HalfTurn.md), and the first step of the partner proof. It is independent of the two-rule classification. In particular the turned triangle comparison is unnecessary here.

## The coordinate test

An extra point on a drawing $C$ of 120 rays is
$$
m_C(f)=\frac18\left(P_C+\sum_{r\in C}(-1)^{f(r)}d_r\right),
$$
where $P_C$ is its rank-eight projector. Its ordinary switch orbit consists of 256 sign lists. Start with the positive list on the first coordinate octad.

There is an angle version of this test. On any one target drawing compare the arriving point with all 256 points of the prescribed orbit, requiring inner products in $[0,1/4]$ for distinct points. If it belonged to none of them, the 256 sign-list dot products would all have absolute value at most eight, since the inner product is $(8+f_{\pm}\cdot g_{\pm})/64$ in sign notation. Their mean square is 120 by orthogonality of the switch columns. Thus the test forces membership. The 256 points on each coordinate octad themselves arise by turning an octad mark and using ordinary switches, by the one-point construction. Consequently a bound on the full orbit of the old marks would supply these comparisons.

Both ends of the interval matter in this argument. Reversing every sign of one list gives sign-list dot product $-120$ against it and $\pm8$ against all the others. This example passes the upper bound alone on this drawing.

## Closed coordinate words

A word with coordinate map $\pm I$ changes an even number of signs on each root triangle. Indeed, conjugating it by any ordinary word still gives a return to the starting drawing. A switch there sums to zero on each triangle. The signs of the conjugating word cancel, and every triangle is reached by [transitivity on pairs of absolute cosine one half](../ThreeRightAngles.md#the-small-geometric-orbit-argument). Such a pair determines the third ray uniquely.

Here is a short proof that any list with zero triangle sums is an ordinary switch. The [edge argument](#one-switch-aligns-all-coordinate-octads) clears all edge bits by a single switch and then gives one constant bit $b_O$ on the 64 octad rays of each support $O$. For fixed codeword $d$ modulo complement, the 24 odd rows
$$
r_i(d)=(-1)^d(\mathbf1-4e_i)
$$
all have one bit $A(d)$ because their pairwise differences are edges. For $i$ outside $O$ the difference $r_i(d)-r_i(d+O)$ is an octad row. Hence
$$
A(d)+A(d+O)=b_O.
$$
These differences are independent of $d$. Octads span the code, so $A$ is affine on the code modulo complement. Write its linear part as $u\cdot d$ with $u$ an even-weight indicator, by linear extension. The switch of $4u$ contributes $u\cdot O=b_O$ on octad rows, zero on edges, and $|u|/2+u\cdot d$ on odd rows modulo two. The remaining common odd bit is cleared by the switch of $m=8e_1$.

## Compare signs with conjugation

The recovery of the mirror and kernel in [step 1 of the partner proof](Partners.md#1-recover-the-mirror-and-the-invisible-kernel) needs only the row permutations, the two display half-turns, the prescribed even turn, and the partner comparisons. The reason is that conjugating a switch on old marks transports its label independently of the signs on the conjugating word. The mixed drawing uses only the nonzero coefficients of its odd directions.

Thus the group $H$ of conjugate switches maps onto $V=L/2L$ with kernel $\langle z\rangle$. The switch commutators and squares are $z^{b(v,w)}$ and $z^{q(v)}$. Choose lifts $e_v$ in $H$ with
$$
e_v e_w=z^{\beta(v,w)}e_{v+w}.
$$
To obtain them, multiply lifts of basis vectors in fixed order. Moving these factors past each other and canceling repeated labels gives a bilinear exponent with diagonal $q$. Its difference from the desired $\beta$ is alternating, so multiplying the lifts $e_v$ by $z$ to a quadratic primitive of that difference gives the stated law.

For a row word $a$ with coordinate map $g$, write $f_a$ for its actual input bit on the old rays. Define $D_a$ on $V$ by
$$
a e_v a^{-1}=z^{D_a(v)}e_{gv}.
$$
Conjugating a product shows that $D_a$ has polarization $\beta+g^*\beta$. Both $D_a$ and $f_a$ obey the exact composition law with the input convention. For example, for $b$ with coordinate map $k$,
$$
D_{ab}(v)=D_b(v)+D_a(kv).
$$

If $g=\pm I$, the first part says $f_a$ is a switch, say of label $w$. The partner kernel gives $a=e_w$ up to $z$. Therefore $D_a(v)=b(w,v)$, exactly the actual switch bit. This is why the difference $f_a+D_a$ on the rays satisfies the composition law **on the projective coordinate group itself**. The [ray stabilizer proof](RayStabilizer.md#application-to-sign-choices) now gives a single list $t$ on the rays such that
$$
f_a(r)=D_a(r)+t(r)+t(gr).
$$

## Retaining the even turn

On a triangle $\Delta$ in a coordinate octad the bit $P(\Delta)=\beta(x,y)$ for sides $x,y,x-y$ vanishes because the triangle contains an edge. Hence $D_a$ has zero sum on a triangle taken between coordinate drawings. The same holds for $f_a$ by the coordinate comparison. Indeed, all coordinate drawings are reachable by the available permutations, and one may first transport from the starting drawing. Ordinary words carry switches to switches by conjugation. It follows that $\delta t$ is invariant under such transports.

All triangles of three edges are related by the available permutations and code sign changes. Each remaining coordinate triangle has an edge and two octad rows differing in two signs after orientation. Partition the octad into two tetrads with both changed positions in the first. By a legal sign change arrange an odd number of minuses on each tetrad of the first row, hence also the second. This is possible since the code projects onto all even subsets of the octad, by self-duality and minimum weight eight. The row move for this partition preserves the coordinate drawing and sends both rows to edges. It also sends the original edge to an edge. Consequently $\delta t$ is one common bit on all these triangles.

Add that constant to the entire list $t$. This leaves $t(r)+t(gr)$ unchanged and makes $\delta t$ vanish on every coordinate octad. The [single-switch adjustment](#one-switch-aligns-all-coordinate-octads) now gives a reordering commuting with the prescribed turn on the even space. The resulting sign on a row word is $D_a$ plus a linear form.

One can even keep the full turn fixed. If the adjusted reordering acts by $D$ on $W_0$, change the unmarked coordinates by $T^i D T^{-i}$ on $W_i$ for $i=1,2$. The simultaneous change commutes with $T$ by its cube condition, and with the two display half-turns. It carries the original pairs, the tested words, and all their comparisons into the new ordering. The partner theorem therefore applies.


## One switch aligns all coordinate octads

The following alignment step uses only zero triangle sums on each coordinate octad. Write $i\pm j$ for $4(e_i\pm e_j)$. Difference-edge triangles give $t(i-j)=x_i+x_j$. Triangles with two sum edges give $t(i+j)=x_i+x_j+c$ for a common bit $c$. These statements hold across all 24 coordinates, since every triple lies in an octad. On any octad reverse the entries of its positive row in four disjoint pairs, one pair at a time. The intermediate triangles each use a sum edge, and the last ray is the starting ray. The four edge bits therefore sum to zero. This says $x$ meets every octad evenly, so $x$ is a Golay word by self-duality and octad spanning.

Add to $t$ the **single ordinary switch** with lattice vector $2x+c(\mathbf1-4e_1)$. This clears every edge bit. It leaves $\delta t$ unchanged and only adjusts the linear parts of the sign rules, since row moves transport switches to switches. Two-position changes now show that $t$ is constant on all 64 row differences of each coordinate octad. The constant may depend on the octad.

Consequently the reordering by this adjusted $t$ fixes all midpoint matrices and both differences in every edge cycle, and acts as a scalar on each Fourier block. It commutes with $T|_U$. There is no claim here about a fixed basis on the two unmarked spaces.

## The positive control

The [explicit bilinear family](../FullSwitches/ExactPaths.md) passes the extra coordinate tests by the same triangle calculation. The sign changes sum to zero on every triangle on arrival, since the contributions of intermediate drawings cancel. On one octad this implies switch membership directly. The eight edge labels $x_i$ must have even sum, and complementing them changes nothing. This leaves six free bits, plus one for the sum edges. One initial row bit determines all the rest. Thus at most eight bits are free, and the 256 ordinary switch lists attain the bound. See also [the triangle argument](../TwoMarks/OneReturn.md#why-switches-are-exactly-the-kernel). The family passes the partner tests by the reference calculation in [Partners](Partners.md#existence-and-scope). No bound on arbitrary pairs in the full orbit is required.

*AI-generated by GPT-6 (variant unverified) · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
