# Which of the two marks arrived?

Compare the two paths below on the difference edge 1–5. They agree on the entire 24-dimensional coordinate space. They can nevertheless **send the same mark to opposite marks**. Every triangle product can agree along the paths, even on triangles well outside the starting drawing.

## A single change

Use the integer Leech row convention, in which a shortest row has squared length 32. A ray identifies a row with its negative. A move acts on each block of four by subtracting half its sum, then negates its distinguished block. We name each move by this block, which determines the other five. A sheet choice names the two marks on a ray plus and minus.

Start with positive transport on all rays. Put $m(r)=r_1\bmod 2$. All entries of a row have common parity, so this records whether the row is odd. This is the ordinary switch with lattice vector $8e_1$, since a switch has bit $y\cdot r/8\bmod 2$.

Change only the six moves $s$ of the sextet containing the block 1256. Exchange the two marks exactly when the move changes row parity. In bits the change is

$$
f_s(r)=m(r)+m(sr).
$$

This conjugates all six lifts by the same switch. Every identity within the sextet survives. A pair of moves in that sextet gives a coordinate negation, which preserves parity, so the signed map for each such pair is unchanged. Fixed rays also keep their original signs.

Each $f_s$ is itself an ordinary switch because row changes preserve the lattice. It has zero sum on each triangle $x,y,x-y$. This holds step by step, so **all triangle products on all paths** are unchanged. Each transported set of 256 switch images of an extra point is unchanged too. In particular, all the relabeling and sign conditions formulated *modulo switches* still hold for the positive reference. Exact equivariance under coordinate permutations would be a stronger demand.

## Watch edge 1–5

Read from left to right. Take $A=1239$, $S=1234$, $T=1256$, and $U=3456$. Let $D$ be the two successive moves distinguished by $(9,10,21,22)$ and $(13,14,17,18)$ in the sextet of $T$. Compare

$$
A\,T\,U \qquad\text{and}\qquad A\,D\,S\,D.
$$

The [replay](OrderedMarks.py) checks the two coordinate maps on a basis. On $4(e_1-e_5)$, the first step $A$ gives an even row supported on $1,2,3,5,9,14,19,24$. Its three entries in 1256 sum to $-2$, so $T$ produces an odd row. That one step changes the sign. On the other path each $D$ cancels its changes. The endpoint rays agree and their marks differ.

Over the full starting octad the two paths disagree on 56 of 120 rays. Their discrepancy is the switch with lattice vector $A(8e_1+T(8e_1))$. The extra points have inner product $2-56/32=1/4$, an allowed value. The paths previously agreed on every mark, so a single global change of sheet names cannot explain this example.

The construction works relative to **any** consistent reference, including a proposed $\lambda=1$ model. Conjugate only the six indicated lifts by the oddness switch. The 56 signs then measure the *change* in the comparison. The absolute discrepancy can depend on the original lifts. Any test depending only on the transported sets of 256 points, including comparisons with another fixed drawing, gives the same answer as before.

## Counting the freedom

Even if every individual move must preserve the positive triangle products and all paired diagonal actions must be exactly positive, the following count applies. Require involutory lifts.

A sign list with zero sum on each root triangle is an ordinary switch, by the [triangle-kernel lemma](OneReturn.md#why-switches-are-exactly-the-kernel). Exact paired diagonal actions force the six lifts on one sextet to have the same sign function. Indeed, applying $s$ and then $t$ on input $sr$ compares the sign of $s$ at $sr$ with that of $t$ at $r$. Involutivity replaces the former by the sign at $r$. Thus the common switch must be invariant under each of the six moves, and this condition also suffices.

The [calculation](OrderedMarks.txt) uses a basis of 24 lattice rows modulo twice the lattice. The pairing of this basis with itself has binary rank 24. The six invariance conditions together have rank 17, leaving seven bits per sextet. If a fixed ray must also keep both marks, the rank rises to 23. The one remaining bit is the parity change above. The ranks apply to every sextet by transitivity under code permutations.

Only one bit in either count can come from a global reordering $t$ of the marks. Indeed, the triangle sum of $t$ must be unchanged by all moves, since $t(r)+t(sr)$ is a switch. Transitivity on root triangles makes that sum constant. Subtract a constant from $t$ so all its triangle sums vanish. Exact paired diagonals also make $t$ invariant under all code sign changes.

Write $x(i,d)=(-1)^d(\mathbf 1-4e_i)$ for an odd ray with codeword $d$. Its bit now depends only on $i$. For an octad $H$ take $i$ outside $H$. The difference of $x(i,0)$ and $x(i,H)$ is a row on $H$, so its bit is zero. Legal sign changes realize all even sign patterns on $H$, so every octad row has bit zero. For distinct $i,j$ in $H$, the difference of $x(i,0)$ and $x(j,H)$ is again a row on $H$. Thus all odd rays have the same bit. Differences within one codeword, followed by coordinate sign changes, give zero on every edge. Hence $t$ is a multiple of $m$, and that one change really is available.

There are $\binom{24}{4}/6=1,771$ sextets. After global sheet relabeling the two counts therefore give **12,396 independent bits**, or **1,770** if all fixed rays keep both marks. The count concerns this specified class of lifts. Conditions relating the signed maps of different sextets exactly can reduce it.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
