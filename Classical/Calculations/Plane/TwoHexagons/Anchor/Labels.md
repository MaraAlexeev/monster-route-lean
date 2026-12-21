# The first braid on 306,936 labels

Run `python3 -B labels.py` using Python 3.10 or newer. The code needs only the standard library. It constructs the labels and all the permutations, and checks every input. The expected output is in [checks.txt](checks.txt).

## The labels

In this note $T$ is the cut switch called $F$ in [the presentation](../TwoBraids.md). Use even subsets of twelve letters modulo complementation, with addition by symmetric difference. Write

$$
 q(X)=|X|/2\pmod{2},\qquad b(X,Y)=|X\cap Y|\pmod{2}.
$$

For every mark $k$ with $q(k)=1$, the operation $t_k(X)=X+b(k,X)k$ preserves $q$. Use eleven consecutive pair swaps and the cut $T=t_{123456}$ as generators. Write $L$ for the resulting permutation group on marks. It acts directly on all the following objects, because the marks include the pairs and hence span the space.

1. Take all 528 marks.
2. Take the orbit of the set of 66 pairs. Its 104,448 members are the tables.
3. Split the letters into six pairs. The unions of two pairs give fifteen nonzero vectors of a totally singular four-space. Indeed, on the six pairs take the even subspace modulo the all-ones word. Take the orbit of that four-space and decorate each member with one of its eight tips. This gives $25{,}245\cdot8=201{,}960$ further labels.

A **tip** is defined using only sums and incidences inside the four-space. A line is a triple of distinct nonzero vectors summing to zero. A spread consists of five disjoint lines. Take the families of six spreads in which each pair shares precisely one line. A tip consists of seven such families in which each pair shares precisely one spread. Exhaustively enumerating these objects gives 35 lines, 56 spreads, 28 families and 8 tips. Incidence is preserved by every linear isomorphism, so changing the chosen basis only renames the tips. This uses the earlier ten-place construction of the eight decorations.

The counts refer to explicit orbits. We need no classification of the four-spaces or identification of the resulting permutation group. The choice of orbit sizes was motivated by [Linton, Lux and Soicher, proof of Theorem 6.7](https://emis.de/ft/51978#page=14). The computation starts from the twelve letters. It assumes no Fischer group identification.

## The unique permutation

Let $S$ be the group of letter permutations. Write the $S$-orbits in the following order, starting at zero.

| Orbit | Description | Size |
|---|---|---:|
| 0 | Pairs | 66 |
| 1 | Cuts | 462 |
| 2 | Original table | 1 |
| 3 | Tables with 30 ordinary pairs | 462 |
| 4 | Tables with 18 ordinary pairs | 5,775 |
| 5 | Tables with 12 ordinary pairs | 30,800 |
| 6 | Tables with 6 ordinary pairs | 62,370 |
| 7 | Tables with no ordinary pair | 5,040 |
| 8 | Decorated spaces | 62,370 |
| 9 | Decorated spaces | 20,790 |
| 10 | Decorated spaces | 118,800 |

The full group of permutations commuting with $S$ consists of five independent involutions. In order they exchange orbits 1 and 3, act inside 5, exchange 6 and 8, act inside 9, and act inside 10. Each operation fixes all remaining labels. These instructions determine each involution uniquely.

To see why the search is exhaustive, an equivariant permutation must identify whole orbits of equal size. For each possible source and target, choose a source point $x$. A spanning tree gives words carrying $x$ to every source point. An image $y$ for $x$ forces all the other images along the same words. To shorten the search, discard any $y$ moved by a loop at $x$. Every survivor is tested on every generator at every source point. Inverse maps account for the reverse direction. The script checks these counts, the disjoint supports and the involution rules.

Of the resulting 32 permutations, **exactly one** satisfies $BTB=TBT$. Use operations one, two, three and five. It fixes 66 marks, 10,816 tables and 20,790 decorated spaces. The five labels numbered 16, 100, 2665, 12292 and 17135 in the script suffice to rule out all the alternatives. The winner passes on all 306,936 labels. It carries each cut $X$ to $t_X O$, where $O$ is the original table. The other 461 cut braids follow by permuting letters.

## Why copying this action cannot give the second braid

The same test finds that only the identity among the 32 permutations commutes with $T$. Consequently every $L$-equivariant permutation of any one of the three $L$-orbits is the identity, since it would extend by the identity elsewhere.

Consider a disjoint union of any positive number of copies of this action, allowing additional individual points fixed by all its generators. Suppose an involution $G$ commutes with $L$ and satisfies $BGB=GBG$. It must carry each $L$-orbit to one of the same size, preserving the actual labels under the copy identifications. Each of the three orbits contains a point $x$ fixed by $B$. Now $Gx$ is also fixed by $B$. The braid at $x$ reads $Gx=x$. Transitivity then fixes that entire orbit under $G$. On all three orbits $G$ is therefore the identity, contradicting the braid wherever $B$ moves a point.

There is a stronger consequence for an action containing the displayed one as an invariant subset under $L$ and $B$. The two larger $L$-orbits, tables and decorated spaces, **must both leave that subset under $G$**. If one stays inside, $G$ fixes it pointwise by the trivial centralizer. But it contains a moved pair of $B$ wholly inside it, from orbit 5 or 10, which contradicts the braid. Thus at least 306,408 additional labels are required for that type of extension. Nothing here requires a general solution to contain this action.

## Importing the calculation

Use `from labels import marks, tables, frames, V, B, blocks, idx`. Importing computes and checks the result silently. The first eleven permutations in `V` are the adjacent swaps and the last is $T$. The arrays give images indexed by input. Labels $0$ through $527$ index the marks, $528+i$ refers to table $i$, and $104976+8i+j$ to tip $j$ at four-space $i$. The list `blocks` is the orbit table above and `idx` takes a label to its orbit number. The twelve letter positions start at bit zero. Representatives omit bit eleven by taking complements.

See [the three colors](Lift.md) for a refinement of this specific action and [the graph](README.md) for the application. The full two-braid construction remains open by this route.

*AI-generated by GPT-6 (agent variant unverified) · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
