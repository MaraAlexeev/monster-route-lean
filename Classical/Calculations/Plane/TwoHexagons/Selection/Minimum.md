# Why a pentagon and a swap cost least

[Drawing](README.md) · [Proof of sufficiency](Proof.md) · [Arithmetic](Check.py)

**Question.** Consider any two calibrated monomial overlap comparisons at the specified fold, together with the square test of [the single-fold problem](../Overlap/Four.md). Among pairs that determine the fold up to the allowed changes, minimize the total number of tetrahedra moved. Among ties minimize the total number of vertices moved. Each movement contributes its own count. We count changes of position, ignoring signs.

**Claim.** The least pair of counts is $(7,36)$. The two box permutations must be a five-cycle and a transposition joining its fixed point to its rim. There are exactly two unsigned arrangements at that cost, up to simultaneous renaming preserving the marking family and exchanging the roles of the probes if necessary. Both admit successful signs and labels. Exactly one admits a marking preserved by both motions.

The cost is a proposed simplicity criterion. We use the term *box* for the four vertices of a tetrahedron.

## Count boxes first

A monomial operation available on both sides of the fold permutes the boxes, by the column supports of the fold. Its underlying permutation preserves the [64 markings](Pins.md#comparison-with-the-numbered-drawing). Indeed the coordinate permutations in this construction preserve the legal subsets, and the minority vertices of the odd subsets are the markings.

If the two permutations fail to act transitively on the boxes, reverse signs on all vertices in one orbit. This commutes with the fold and with both signed permutations. As an error on the second tensor factor it escapes the comparisons. If one fixes all boxes and the other is transitive, alternate signs around the six-cycle. This works too, since commutation up to a global sign suffices. These are the [block sign counterexamples](../Overlap/Four.md#why-a-single-probe-cannot-suffice-here), independent of the switch labels.

So the two nonempty supports cover six boxes and share at least one. At cost seven they share just one. Every nontrivial cycle must contain that box, since a disjoint cycle would be an orbit by itself. Thus there are two possibilities, with cycle lengths $2,5$ or $3,4$.

## Count the vertices

Use the four letters $0,1,w,w^2$ with $w^2=w+1$ in characteristic two. By the [marking lemma](Pins.md#what-the-marking-rule-supplies) the markings have the following form.

$$
H=\{(x,y,z,x+y+z,x+wy+w^2z,x+w^2y+wz)\}.
$$

Here are lifts of the rim turn and the swap to markings. A bar squares each entry.

$$
\begin{aligned}
P(u)&=(w^2u_6,u_4,w^2u_2,wu_1,u_5,wu_3),\\
\delta(u)&=(\bar u_1,\bar u_2,\bar u_3,\bar u_4,\bar u_6,\bar u_5).
\end{aligned}
$$

Substitution verifies that both preserve $H$. On boxes these are $(4\,2\,3\,6\,1)$ and $(5\,6)$. Conjugating the swap by the turn exchanges the center with any rim box, so every box permutation is available.

Two lifts of the same box permutation differ by a transformation fixing every box. These are exactly translations by markings and common multiplications by a nonzero scalar, by the [fixed-box argument](Pins.md#why-the-two-moves-are-forced). Since $P$ is linear and $\delta$ squares the letters, every odd permutation acts in each stationary box by $x\mapsto a x^2+b$ with $a\ne0$. It fixes at most two vertices.

| Cycle | Upper bound on vertices fixed | Lower bound on vertices moved |
|---|---:|---:|
| 2 | $4\cdot2=8$ | 16 |
| 5 | $4$ | 20 |
| 3 | $4+1+1=6$ | 18 |
| 4 | $2\cdot2=4$ | 20 |

For the three-cycle, rotate the first three input letters to $(z,x,y)$. The three stationary multipliers are $1,w,w^2$. Common scaling permutes these, and the two nonidentity multipliers each allow exactly one fixed vertex even after translation. This proves the bound. The two totals are at least **36** and **38**, respectively.

## Why there are two arrangements

Rename the boxes so the permutations are as above. Fixing all four central vertices makes the turn $P$ followed by a translation zero at 5. All such translations can be removed by shifting the origins. Indeed the fixed markings of $P$ form the line

$$
H^P=\langle(1,w,1,w,1,w)\rangle_{\mathbf F_4}.
$$

This follows by following one letter around the rim. Thus $(1+P)H$ has 16 elements, all zero at 5, exhausting that plane. We can now take the turn to be $P$.

A common scaling commutes with $P$ and brings the swap to $u\mapsto\delta(u)+t$. To fix eight vertices, each stationary box must have two solutions of $x^2+x=t_i$. Thus the first four entries of $t$ are binary. The formula for $H$ makes this equivalent to $\delta(t)=t$, giving eight possibilities. In particular each such swap squares to the identity.

The remaining changes of origin are translations by $v\in H^P$. They change $t$ by $(1+\delta)v$. No nonzero multiple of the displayed vector has all its first four entries binary. So this action gives two orbits of four. One orbit, containing $t=0$, consists precisely of the swaps that fix some marking fixed by $P$. The other does not. Further renamings cannot erase that distinction.

**A local way to tell.** Compare the two vertices fixed by the swap in box 4 with the two fixed in box 2. Does the turn carry one of the first pair to one of the second? The turn acts on this arrow by $x\mapsto x$, and the stationary vertices solve $x^2+x=t_i$. Thus this holds exactly when $t_4=t_2$. Of the eight binary triples determining $t$, four satisfy this condition. All common-marking cases satisfy it, hence it is equivalent.

The [sign and fold proof](Proof.md) supplies successful examples in both classes, proving sharpness. Requiring one shared marking selects the first class. Neither minimal movement nor the fold comparisons alone require that further choice.

*AI-generated by GPT-6.3 Astra · Created 2026-12-29 · Last updated 2026-12-29 by GPT-6.3 Astra*
