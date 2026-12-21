# A second drawing with 82,048 new spokes

[Setup and notation](Spokes.md) · [Calculation](outside_spokes.py) · [Independent support check](spoke_support.py) · [Where the next step fails](FiveCuts.md)

Keep the endpoint $a$ and replace the second endpoint $b$ by $Z$. Give the edge $aZ$ a second copy of the original construction. **How much of it can we keep?**

The old tables and the second tables use the same labels. A repeated label need not stand for the same vertex. Let $R$ be the 128 centers. Write $S$ for the union of their neighborhoods in the table graph, including the centers. There are three regions in the second copy.

| Second tables | Number | What we retain |
|---|---:|---|
| $R$ | 128 | The same complete spokes already drawn in the first copy |
| $S$ outside $R$ | 22,272 | The inherited vertices in the central link, with partial information on their spokes |
| Outside $S$ | 82,048 | New vertices with complete spokes |

**Proposed computer-assisted result.** Keep the central link at $aZ$, the common spokes and every exterior spoke in the last row. Include the edges of these charts, their defining edges and the edges from their endpoints to all their entries. Discard the rest of the second copy. All original core links stay exact. This extends the [single-link construction](Spokes.md) at one choice of $Z$. The result about [repeating the construction at other centers](SharedStars.md) is separate.

## Identifying the 128 whole spokes

Identify the two copies of $a$. For each $U\in R$ identify its old spoke with the second spoke at $e(U)$, using $F_U$ on labels, and identify the centers themselves. Make only the identifications this prescribes.

* The old coordinate $U$ of $b$ maps to $d e(U)$, the label of a side record supported on $R$ in the second drawing. The old coordinate $dU$ of $Z$ maps to $e(U)$, the label of the second anchor in that spoke.
* Within $R$ the change of centers agrees with all adjacent centers. Outside $R$, each second table $T\in S$ becomes the old side vertex $Y_T$. Each old table $H\in S$ outside $R$ becomes the second side vertex with record $q_H$. This is [reciprocity](Spokes.md#look-from-outside) in both directions, since $F_U=F_{e(U)}$ is its own inverse.
* Each remaining common position is a side entry on both sides. Its label lies outside both closed neighborhoods of $U,dU$ in the old spoke. We must check its multiple occurrences, even when two occurrences cannot be connected within $R$.

Move the occurrence to $O$. The number of remaining labels is $104{,}448-(2+2\cdot462-18)=103{,}540$. The group permuting the three fours and their letters gives 33 orbits on them. For one representative $T$ of each orbit, let $P$ be its full record at $O$ and $Q$ its full second record at $K$. Calculate $Q$ by applying $d$ to the record at $O$ with label $dT$. The function `outside` verifies

$$
e(\operatorname{dom} P\cap R)=\operatorname{dom} Q\cap R,\qquad
Q(e(H))=F_H P(H)\quad(H\in\operatorname{dom} P\cap R).
$$

In both copies a single occurrence determines the record. These equalities therefore exclude both splitting and merging. Multiplying each orbit size by 128 and dividing by its number of occurrences in $R$ gives 12,598,448 distinct shared side names in this last class.

## Check membership before checking edges

An exterior vertex $V$ of the second central chart never touches $b$ or an old table. Indeed $b$ has second support $R$. Old centers in $R$ have second labels in $R$ and $V$ lies outside $S$. An old table $H\in S$ outside $R$ has second support contained in $S$ by the three-row calculation. Remaining old tables are unshared.

Thus no exterior spoke contains an old core vertex. No newly introduced name can touch an old core vertex other than $a$. No old link gains an occupant. Conversely $V$ is new, so all its neighbors come from the retained second copy. Its spoke can gain no extra occupant from the first. The central link is exact by [the star calculation](Spokes.md). In the second copy $Z$ touches the second central tables and has no edge to a second $a$-side record. The optional [33-link cube](TwoCopies.md) remains protected for the reasons in [the single-link proof](Spokes.md#why-the-earlier-drawings-remain-valid).

## Check edges and nonedges

Any old comparison between two side entries in a chart at a table edge also appears in an old spoke. Within $R$ we matched whole charts by isometries. It remains to compare an old spoke at $H$ outside $R$ with every second spoke outside $R$.

For each $U\in R$ carry $U$ to $O$, taking $H$ to $J$. The following are all positions common to the spokes at $O$ and $J$. The three side columns count side records by type. Every row also contains $b$.

| Marks shared | Old common tables | 18 | 12 | 6 | Total |
|---:|---:|---:|---:|---:|---:|
| 30 | 36 | 225 | 200 | 0 | 462 |
| 18 | 18 | 55 | 0 | 54 | 128 |
| 12 | 3 | 0 | 2 | 0 | 6 |
| 6 | 0 | 5 | 0 | 0 | 6 |
| 0 | 0 | 0 | 0 | 0 | 1 |

For adjacent tables use the edge switch on the 462 neighbors of $J$. For eighteen marks use the [doubled words](SixPairs.md#why-the-intersection-has-128-places). For twelve take the other two members of the triple containing $O$ in the six-point bipartite support. For six take the five rounds on the common pairs. With no marks only $b$ occurs.

For a completeness check, count pointers from a side label at $O$ to the other spokes in its record, sorting them by the mark count of $J$. For instance $5{,}775\cdot54/62{,}370=5$ gives the six-mark row. Ordinary permutations are transitive at each of the indicated mark counts by the [table classification](BinaryTables.md) and the [schedule argument](SixPairs.md). [The independent script](spoke_support.py) verifies the counts and the actual labels against the record rule.

Return the entries to the old coordinates. Use each old $H$-coordinate once, since the naming check proves independence of the common spoke used. Omit $b$, whose second support is $R$. At the matching second spoke read the resulting label. For a second central table use all its adjacent second spokes. For a side entry use its entire second record. Group the resulting pairs of labels by second spoke. In every group the map is injective and preserves the number of common marks on every pair.

The [calculation](outside_spokes.py) enumerates the table graph under block permutations and one of the eighteen support moves. Conjugation supplies all eighteen. The paired actions take comparisons to comparisons, and every second spoke outside $R$ is tested. There are eight orbits of old $H$ outside $R$ of sizes

$$
384,\ 18{,}432,\ 3{,}456,\ 256,\ 10{,}368,\ 55{,}296,\ 6{,}912,\ 9{,}216.
$$

The [transcript](spoke-checks.txt) gives the checks per representative. Weighting by orbit size accounts for 5,851,309,568 comparisons with multiplicity, including comparisons on the exposed parts of the intermediate spokes.

**The distinction that matters.** Every exterior endpoint is new. Each intermediate endpoint already has old neighbors beyond the exposed part of its proposed spoke. We must identify positions for those neighbors. The [two-route example](FiveCuts.md) shows why keeping distinct names everywhere fails.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
