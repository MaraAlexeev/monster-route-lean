# Five cuts determine the match. Two routes force a merger.

[The 128 neighborhoods](Spokes.md) · [The two copies](OutsideSpokes.md) · [Short grid check](grid_routes.py) · [Independent cut check](two_routes.py) · [Transcript](spoke-checks.txt)

**Boundary of the construction.** Keep the coordinate choices and common spokes of the two copies. Two specified additional spokes cannot both be kept with all the side records of the second copy distinct. One old vertex must receive two of those records. Their supports are disjoint. This rules out the simplest way of extending the drawings. It leaves open the possibility of identifying the records.

## How a crossing works

An old table $H$ and a second table $Y_V$ are already adjacent when $H,V$ are outside $R$ in $S$ and $V$ occurs in the record $q_H$. Use the [notation of the star calculation](Spokes.md#which-names-recur). The triangle $a,H,Y_V$ then has two descriptions. Its common neighbors must appear in both spokes, as the 462 neighbors of

$$
A=q_V(H)\quad\text{in the old spoke},\qquad
B=q_H(V)\quad\text{in the second spoke}.
$$

In each description the 462 positions are the unordered divisions of twelve letters into six and six. Two are joined if they differ by one exchange. An isomorphism of these graphs is an ordinary permutation of the twelve letters. Indeed at a division its 36 neighbors form a six-by-six grid. Its rows and columns recover the two sets of letters up to exchange. The [rectangle argument](Octahedron.md#why-one-step-of-a-symmetry-determines-the-next) then determines every other division.

How many positions were already paired by the 128 common spokes? For each of the [three representatives](Spokes.md#which-names-recur) $H$, try every $V$ in the support of $q_H$ outside $R$. [The calculation](crossing_cuts.py) reads every name shared via the common spokes. It checks that every such neighbor of $A$ occurs in the second chart, that its image neighbors $B$ and that the map is injective. Reversing the two copies gives the same test.

| Type of $H$ | Choices of $V$ per representative | Pairs already given |
|---|---:|---:|
| 18 | 96 | 104 |
| 18 | 16 | 275 |
| 12 | 2 | 104 |
| 12 | 2 | 135 |
| 6 | 2 | 106 |

## Five suffice and four cannot

Draw a row of twelve dots for each division. Color six of them. Read down the columns. Each letter now has a binary word. Reversing the colors of a row flips one bit in **every** word. Thus a permutation matches the two sets of divisions exactly when we can flip whole rows and then match equal columns.

![Five rows of paired cuts. Read each column to identify its partner in the other array.](FiveCuts.svg)

At every crossing in the table we found **five suitably chosen pairs of divisions** for which all twelve columns are distinct and only one choice of row flips matches the two sets. Try the 32 possible flips. The resulting permutation agrees with every remaining prescribed pair. We use a fixed sequence of trials to locate the five rows. The proof checks the witnesses exactly. It does not require arbitrary sets of five to work.

**Why four cannot suffice.** If two columns coincide, exchange their letters. Otherwise the twelve four-bit words omit four of the sixteen possibilities. Every row contains six ones, so the four missing words have bitwise sum zero modulo two. They must be $p,p+x,p+y,p+x+y$ for some independent $x,y$. Adding $x$ preserves the missing set, hence permutes the twelve columns while changing only whole rows. That gives a second solution whenever a solution exists. This lower bound concerns unoriented cut pairs alone.

For a fixed $H$ we also tested every ordered pair of different crossings through it. Whenever the same position in that spoke receives two predictions, they refer to the same second record, by the [common-position calculation](OutsideSpokes.md#check-edges-and-nonedges). This checks 36, 300 and 163,296 repeated predictions at the representatives of types 6, 12 and 18. It does not settle repetitions through different old spokes.

## Two triangles suffice

Here is a shorter way to compute one crossing. Take $U\in R$ with $e(U)=U$, put $F=F_U$, and choose $H=t_i U$, $V=t_j U$ outside $R$ with $H$ adjacent to $F(V)$. This describes two neighbors of $U$ in the two copies. The coordinates of the crossing are $A=t_i F(V)$ and $B=t_j F(H)$ by the adjacent-spoke rule. Let $t_r$ be the switch along the edge from $U$ to $B$.

The forced correspondence on the 462 positions is

$$
T\ \longmapsto\ t_r t_j F t_i(T).
$$

Indeed the route through the shared spoke takes $A$ to $U$, takes $U$ to $B$, and maps the 36 common neighbors of $A,U$ to those of $U,B$. The last switch exchanges $U,B$ and fixes the latter grid pointwise. The full map therefore sends $A$ to $B$ and fixes $U$. Since one distinguished division and its grid determine all 462 divisions, no other map is possible.

Use letters with weights $1,2,4,\ldots,2048$ and encode a set by their sum, identifying complements. The blocks are the first four letters, the next four and the last four. Start each row at $U=t_u O$.

| Route | $u$ | $i$ | $j$ | $r$ computed |
|---|---:|---:|---:|---:|
| First | 63 | 1841 | 1806 | 2046 |
| Second | 111 | 1182 | 1198 | 1118 |

Take the entry $t_{497}O$ in the first old spoke $H$. Read its record to get the same vertex in the second old spoke. In each row the entry is a neighbor of $A$, so it must occur in the corresponding second-copy spoke. [The grid rule](grid_routes.py) and [the five-cut calculation](two_routes.py) agree on both images. In each row 104 pairs are given and the queried entry lies among the other 358.

**These two images belong to different records in the second copy.** Each has 128 supporting tables. Their intersection is empty. Of the 16,384 cross-pairs of tables, 8,192 share twelve marks and 8,192 share eighteen. None is adjacent. So the two records must be identified if the indicated spoke placements are retained. There is no immediate collision of two positions in a single spoke.

There is a stronger check in the separate fan of spokes with one anchor. [Enumerating all cross-pairs](merge_pair.py) gives 1,097,728 comparisons of entries shared between such spokes, with multiplicity. The two candidates have identical mark counts against every shared entry. No new incidence with a central table inside a spoke arises, since there are no cross-edges. This verifies the single proposed merger on the anchor spokes in isolation.

[The three-cycle](ThreeRecords.md) puts this pair into a symmetric triple. With the revised names, [both routes agree](ReverseTurn.md#the-next-crossings). The general comparison across different starting spokes remains open.

## Replay

After [the 128 checks](Spokes.md#replay), run these additional scripts in the same directory.

~~~sh
python3 -B grid_routes.py
python3 -B compare_routes.py
python3 -B merge_pair.py
python3 -B three_records.py
~~~

The [transcript](spoke-checks.txt) includes both calculations and the comparison between them.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
