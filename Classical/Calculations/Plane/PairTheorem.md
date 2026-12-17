# The pair comparison follows in the flag representation

*AI-generated proof proposal for review · Original model unverified · Created 2026-12-16 · Last updated 2026-12-16 by GPT-6.3 Astra*

[Illustrated overview](https://maraalexeev.github.io/monster-route-lean/from-the-plane.html#one-edge) · [The decisive edge](ThreeCubes.md) · [What fails for incidence alone](Obstruction.md)

**Question.** At each of the thirteen points calculate a star from the other three points on a line through it. Must the stars at the ends of at least one pair conjugate its point operation in the same way?

**Proposed answer.** Yes, for every pair and every choice of the two lines, in the specified ternary representation. The underlying incidence diagram admits a [25-dimensional counterexample](Obstruction.md) if we change the representation.

## Precise claim

Use the fixed [flag coordinates](FromFlag.md), including the signed bit operators, on the $196\,884$-dimensional space over $\mathbb F_3$. Write $P_i$ for a formal point switch, $p_i=P_0P_i$ for its given pair operation, $s_i$ for the given star, $z$ for the central sign in the bit group, and $U$ for the given rotation. Actions are on the right. Write $g^h=h^{-1}gh$. Let $D=\{0,1,3,9\}$, with subscripts modulo 13. Require of an invertible $x$ only

$$
\begin{aligned}
(p_i x)^3&=1 &&(i\in D),\\
(p_i x)^2&=1 &&(i\notin D),\\
s_i x&=x s_i &&(i=1,3,9),\\
x^{-1}p_{-j}y&=y^{-1}p_{-j}x &&(y=x^{U^j},\ 1\le j\le12).
\end{aligned}
$$

The last twelve equations express commutation of the line switches. They are distinct from the comparison in question. By the [even-word argument](StarRecovery.md#2-why-incidence-calculations-apply) one may use the incidence relations among the formal switches to calculate with their even words. In particular on $M=D-j$ the anchor is $o=-j$ and $x_M=P_o M=x^{U^j}$. The calculated star at $i\in M$ is

$$
e_i(M)=(P_a M P_bP_c)^3,\qquad \{a,b,c\}=M\setminus\{i\}.
$$

The proposed theorem gives $e_i(M)=s_i$ on all 52 flags. Thus for $a\ne b$, $p=P_aP_b$ and any $M\ni a,\ H\ni b$,

$$
e_a(M)\,p\,e_a(M)=z p=e_b(H)\,p\,e_b(H).
$$

In particular the rotated stars $d_i=e_i(D+i-1)$ satisfy $(d_1U)^{13}=1$ by the given product of the $s_i$. The line sign is $z^{x_M}=z\prod_{i\in M}s_i$. The [row tests](ThreeTests.md) follow. No orthogonality of $x$, fixed diagonal, prescribed star word or pair comparison is needed for these conclusions.

## Proof in five steps

1. **Two lines.** Conjugating the same sign in two orders shows that all line signs commute. Of 256 possible cubes of block indices, the [local count](RowSigns.md#2-count-three-signs-at-once) settles 234. The 22 exceptions are subsets of a single row of a three-by-three affine plane. A line meeting each row once changes all of them into settled cases. See [the transversal](BadCubes.md), or [a dimension argument with five shifts](Commute.md). Then use [the point law](Commute.md#3-what-follows-without-identifying-a-star) and [Lines §3](Lines.md#3-a-five-letter-calculation-across-an-intersection). We use no assumption from the start of Lines about a transported star.
2. **Zero or eight.** Put $T=\ker(z+1)$ and $E=\ker(z-1)$. On $T$, the operators $[e_i(M),P_iP_b]$ for the three nonanchors of a line agree. Their common positive dimension per 24-dimensional point character space is zero or eight. [OppositeCube §§1–4](OppositeCube.md) first handles the possibility of noncommuting opposite vertices and then proves commutation on all cubes. The count uses only the given dimensions in $E$.
3. **One edge.** In the eight case a move from line $D$ would carry one short coordinate line to another. A star from $D-2$ commutes with the move. Three required readings force it to act by opposite signs at the two ends. [ThreeCubes](ThreeCubes.md) obtains the counts directly from 24 positions. [OneEdge](OneEdge.md) uses the full coordinates. [RankEight](RankEight.md) gives a second count from the same data.
4. **The tensor space.** Now the commutator is $z$ on $T$. It is also $z$ on the negative space of $z^x$ in $E$. These two spaces together are invariant under $x$ and the point pairs. Apply the affine line identities there, then the [tensor calculation](TensorStars.md) with the [two changes in OppositeCube §5](OppositeCube.md#5-after-excluding-rank-eight). This identifies all stars and line signs on $T$.
5. **The even space.** The action of a star on $T$ determines its action on parts of $E$ by transport along each incident line. Three simultaneous discrepancies could lose three times as many dimensions as they could replace. [SharedEven](SharedEven.md) makes this precise and recovers all line signs on $E$. [LastLeaf](LastLeaf.md) uses the braid relation on two lines and the dual action to eliminate the remaining individual discrepancies. This closes the proof.

## How to check the claim

Read steps 2 and 3 together. The eight possible fixed directions in step 2 must be counted with multiplicity. The end of the edge in step 3 rotates into a reading of multiplicity two. Both copies have the same sign. In step 4 check the invariant space before using the affine calculation. In step 5 the first deletion must ignore the point omitted from the star. Treating all point operations as commuting with that star on $E$ would assume part of the conclusion.

Run in this directory with Python 3.10 or later, NumPy and assertions enabled.

~~~sh
python3 -B row_signs.py
python3 -B opposite_cube.py
python3 -B corner_counts.py
python3 -B compare_corners.py
python3 -B one_move.py
python3 -B one_edge.py
python3 -B rank_eight.py
python3 -B tensor_stars.py
python3 -B shared_even.py
python3 -B last_leaf.py
python3 -B obstruction.py
~~~

The scripts verify finite inputs to the argument. The deductions about arbitrary $x$ are in the written proof. The different counts share the flag data. A human review of the reduction to zero or eight and the transport of the two endpoint readings would be especially valuable.

**Scope.** The known ternary model supplies substantial structure. The proof does not derive the model from the thirteen dots, establish simplicity or compute the group order. The [cycle reconstruction](CycleFreedom.md) assumes an isometry. To recover the entire second move we also fix the diagonal. The [earlier proof starting with a comparison](CalculatedSign.md) remains available for comparison.
