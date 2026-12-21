# Turn the two drawings in opposite directions

[Why we changed the names](FiveCuts.md) · [The core still works](FourEnds.md) · [Finite checks](edge-checks.txt) · [Replay](#replay)

Draw three dots in a triangle. Put 128 centers at each dot. Keep the top dot fixed and interchange the lower dots. A clockwise step on the first triangle is a counterclockwise step on the second.

![The first group stays at the top and the second and third exchange places.](ReverseTurn.svg)

**Proposed result.** Use the [revised naming rule](ThreeRecords.md) on both sides of the core. For any one side vertex $Z$ with 384 old neighbors we can now complete its link with its anchor $a$ and **74,880 further spokes simultaneously**. All 24,336,385 original core links stay exact. These calculations are for review. The older [82,048-spoke extension](OutsideSpokes.md) used different names. The two counts cannot be added.

**Why the direction matters.** Turn both triangles the same way. On the first new test, exactly the same thirty positions appear. Yet 24 have the wrong partners, including all three old common neighbors. Reversing one turn fixes every tested comparison.

## One drawing supplies the instructions for the next

Here is the rule without any choice of clockwise direction. In the first drawing take the spokes at $O$ and $K$. Write down the labels in the first spoke of every vertex also in the second. Opposite each label write that vertex's label in the second spoke. **These 384 pairs are the change of centers we need.** The [six comparisons below](#six-checks-for-the-names) verify this description.

For the details use the [spoke notation](Spokes.md#set-up-the-drawings). The link $L(a,b)$ is the table graph $\Gamma$, and the spoke at $U$ is $L(a,U)$. We construct a second copy with central link $L(a,Z)$. The same table labels in the two copies generally stand for different vertices.

Divide twelve letters into fours $A,B,C$. Let $O$ be the table of pairs and $K=dO$, where the block involution $d$ adds $A$ to marks meeting $B$ oddly and $B$ to marks meeting $A$ oddly, testing both parities first. The original 128-center support $R$ consists of [three-letter words in two copies](SixPairs.md#drawing-the-words-as-tables). Under the [block cycle](ThreeRecords.md#two-block-exchanges) $c$ the support grows to

$$
M=R\ \sqcup\ cR\ \sqcup\ c^{-1}R.
$$

The vertex $Z$ has coordinate $dU$ at each $U\in M$. In $R$ use the [previous map](Spokes.md#the-rule-for-placing-a-star) $e_0(U)$ on centers and $F^0_U$ on spoke labels. To compute $F^0_U$, interchange the letters within both pairs of every nonblank split and apply $d$ as well if the number of splits is odd. For $U\in R$ and $i=0,1,-1$ put

$$
e(c^i U)=c^{-i}e_0(U),\qquad
F_{c^iU}=c^{-i}F^0_U c^{-i}.
$$

The last factor first brings the old spoke back to its original component. The first factor then turns its image the other way. The [frame calculation](reverse_turn.py) verifies that $e$ preserves adjacency on $M$, that $F_U(dU)=e(U)$ and that $F_U(V)=e(V)$ for adjacent centers. Also $e^2=1$ and $F_{e(U)}=F_U^{-1}$.

For symmetry reduction, use permutations of blocks and letters within them on both drawings, the eighteen [paired switches](Spokes.md#the-rule-for-placing-a-star) and the two opposite turns. For every pair $(g,h)$ the script verifies at every center

$$
e(gU)=h e(U),\qquad F_{gU}g=hF_U.
$$

These pairs act transitively on the centers, and interchanging the two actions gives allowed pairs again. They preserve the enlarged record of $Z$ by the [three-record calculation](ThreeRecords.md#two-block-exchanges).

## Why the first 128 determine the rest

A star consists of one center and its 462 neighbors. At $O$, drawn at $K$, eighteen neighbors are centers. The other 444 divide into three kinds, according to the switch at $K$. Block and within-block permutations are transitive on each kind.

| Switch | Marks shared with $O$ | Choices | Total old spokes of the side name | Occurrences in the three components |
|---|---:|---:|---:|---|
| Pair across blocks | 18 | 48 | 384 | 16, 16, 16 |
| Cut of profile 123 | 12 | 288 | 30 | 2, 2, 2 |
| Cut of profile 222 | 6 | 108 | 6 | 4, 0, 0 |

The last column comes directly from the revised records in the first drawing, by counting their centers in each component. Symmetry carries this table to any center, permuting components. In particular **$48+288=336$ neighbors of every new center were already placed by the first component**.

Suppose the first 128 stars and the names are fixed, and the new link must be a copy of $\Gamma$. Two different centers in $\Gamma$ have [at most 36 common neighbors](EdgePatch.md#the-local-rule). The 336 neighbors therefore leave at most one position for the center.

Even the labeling of the remaining cuts is forced. Any two labelings differ by a [permutation of twelve letters](Octahedron.md#why-one-step-of-a-symmetry-determines-the-next). If it moves $p$ to $q$, an invariant cut whose halves are preserved puts both letters together. There are at most $\binom{10}{4}=210$ choices. If the halves are exchanged, every cycle alternates colors. There are at most six cycles, hence at most $2^6/2=32$ unordered cuts. Since $210+32<336$, only the identity can fix all the placed neighbors. This is uniqueness **relative to the initial placements**, with existence checked below.

## Checking the central link

Let $S$ be the union of the neighborhoods of $M$, including $M$ itself. For $T\in S\setminus M$ choose a center $e(U)$ adjacent to $T$. At the old spoke $U$ read the complete record $q_T$ of the side name at $F_U^{-1}T$. For a representative of each row the [check](reverse_turn.py) verifies

* the support of $q_T$ lies in $S$,
* its occurrences on $M$ are exactly those $V$ for which $e(V)$ neighbors $T$,
* at each such $V$ its coordinate is $F_V^{-1}T$.

Thus a name cannot split, and its position recovers the name. Counting appearances gives $384\cdot48/48=384$, $384\cdot288/6=18{,}432$ and $384\cdot108/4=10{,}368$ different side names. With the centers, $|S|=29{,}568$.

For $T,H\in S\setminus M$ we also check $H\in\operatorname{dom} q_T$ if and only if $T\in\operatorname{dom}q_H$. This uses every entry of the three representative records and the symmetry exchanging the two actions. Thus the part of the new link already present at old spoke $H$ has positions $\operatorname{dom}q_H$. At a position $T$ its old coordinate is $e(T)$ for a center and $q_T(H)$ otherwise. Each row is injective and preserves every pairwise mark count. The three rows on 384, 30 and 6 positions have 3,456, 45 and 0 edges respectively.

Every earlier comparison of two such side vertices occurs in an old spoke, including those prescribed at [table edges](FourEnds.md). All old neighbors of $Z$ touching $a$ have been accounted for. Give the remaining 74,880 central positions fresh vertices. None touches an old table or $b$. Joining the positions as in $\Gamma$ therefore supplies $L(a,Z)$ while keeping the original core charts exact.

## Six checks for the names

We now use the revised construction also in the second copy. Identify each old spoke at $U\in M$ with the entire second spoke at $e(U)$ via $F_U$. The old anchor $b$ becomes the second side record with coordinate $d e(U)$, since $F_U(U)=d e(U)$. The within-pair swaps preserve the blocks and the cycle permutes them, so each factor of $F_U$ commutes with $d$. The old vertex $Z$ becomes the new anchor. The other identifications involving central positions are exactly the reciprocal records just checked.

Let $P_J$ carry labels of positions common to the old spokes at $O,J$ from the first spoke to the second. This is a **partial map**. For $J$ sharing 30, 18, 12, 6 or 0 marks with $O$ it has 462, 384, 30, 6 or 1 entries respectively. Start with the [earlier common positions](OutsideSpokes.md#check-edges-and-nonedges). For 18 and 12 use the enlarged lists and [their transfer rules](ThreeRecords.md#one-rule-across-all-the-spokes). Completeness follows by counting newly shared occurrences per first spoke. For 12 marks the added 24 per pair account for $30{,}800\cdot24=5{,}775\cdot128$ entries from the three-record rule. For 18 marks the added 256 per pair account for another 128 per partition plus the 24 additions at each twelve-mark label. The [script](shared_spokes.py) also regenerates every listed occurrence at one representative per mark count.

By paired symmetry take the first common spoke to be at $O$. Its image has center $K$ and unchanged labels. Apply $d$ to both second-copy spokes, bringing $K$ back to $O$. The required identity, **including domains**, is

$$
F_U P_U=d P_{d e(U)} d.
$$

[The calculation](shared_spokes.py) first checks $e=P_K$ and then the identity. Permuting blocks and their letters leaves only six cases.

| Marks with $O$ | Marks with $K$ | Choices of $U$ | Common positions |
|---:|---:|---:|---:|
| 6 | 6 | 54 | 6 |
| 12 | 18 | 128 | 30 |
| 18 | 12 | 128 | 384 |
| 18 | 18 | 54 | 384 |
| 18 | 66 | 1 | 384 |
| 30 | 30 | 18 | 462 |

There are 82,752 comparisons per first spoke, or 31,776,768 with multiplicity. Equality of partial maps prevents either combining distinct names or splitting one name. In the same-turn control at $U=cO$ the proposed center is $cK$ and the frame is the identity. Matching just the domains would have missed all 24 errors.

## The exterior spokes

Keep the central link at $aZ$, the 384 common spokes and every second spoke whose center is outside $S$. Include their defining edges and incidences. Keep no further charts from the second copy. The membership argument of [the earlier extension](OutsideSpokes.md#check-membership-before-checking-edges) applies with $M$ replacing $R$. The second support of $b$ is $M$. The old centers in $M$ map to $M$. Each other shared old table has second support inside $S$. Thus every exterior endpoint is new and its spoke contains no old core vertex. Adding these charts cannot enlarge an old core link, and the first copy has no edges incident to a new exterior endpoint. Any newly introduced edge from an old table in a common spoke was already present there.

For the induced graphs, comparisons made at old table edges between two entries on the $a$ side already occur in an old spoke. Common spokes match by isometries. It remains to compare each second exterior spoke to all old spokes outside $M$. Interchange the two copies, which is legitimate since the identifications are reversible. Run the [exterior calculation](outer_turn.py) as follows.

1. Fix an exterior table $H$ in the first copy. Through each common spoke $U$, use $P_J$ with $U,H$ moved to $O,J$ to list its shared positions. Keep each coordinate at $H$ once, by the six checks.
2. Omit $b$, whose second support is $M$. Transport the rest by $F_U$. Each is a second side label. A second central position shared here would have an old support reaching $H$ outside $S$, which the central check excludes.
3. Follow each such name through its full second record and group the resulting pairs of coordinates by second spoke outside $M$. In each group check injectivity and the mark intersection of every pair, including nonedges.

Permutations of the blocks and of the letters within them, one support switch and the turn generate the needed action. The permutations supply the other support switches by conjugation. Enumeration leaves three orbits outside $S$.

| Orbit size | Shared positions including $b$ per representative | Pair comparisons per representative |
|---:|---:|---:|
| 10,368 | 10,555 | 5,316,240 |
| 55,296 | 3,952 | 215,412 |
| 9,216 | 1,141 | 4,320 |

The weighted count is 67,070,011,392, including repetitions. The script runs the representatives. This gives $24{,}336{,}385+1+74{,}880=24{,}411{,}266$ complete links for this choice of $Z$. This count excludes the separate [cube extension](TwoCopies.md).

## The next crossings

The $29{,}184$ second spokes at $S\setminus M$ remain to be assembled. They have inherited endpoints. An old table $H$ in that region and a second table at $V$ give a crossing if $V\in\operatorname{dom} q_H\setminus M$. The two descriptions of the triangle through $a$ give 462 cuts around $q_V(H)$ and $q_H(V)$. A completion keeping the proposed spoke coordinates must pair these cuts.

[The check](more_crossings.py) starts only with the positions already shared via $M$. Each of the three types of $H$ has one representative by paired symmetry. For each $V$ it verifies membership and injectivity, finds [five paired cuts](FiveCuts.md#five-suffice-and-four-cannot) determining a unique permutation of the twelve letters, and checks that permutation on every already paired position.

| Type of $H$ | Crossings by number of known pairs |
|---|---|
| 6 | 2 with 106 |
| 12 | 12 with 223, 6 with 243, 6 with 246 |
| 18 | 288 with 246, 48 with 299 |

The multiplicities sum to $10{,}368\cdot2+18{,}432\cdot24+384\cdot336=592{,}128$ crossings before symmetry reduction.

**Check one spoke at a time.** Apply every forced permutation to all 462 cuts. Fix an old spoke $H$. If a label in that spoke receives several predictions, do they all denote the same vertex in the second construction? For each label take the first prediction and check every other one against its complete second record. For an ordinary second table use its own label in every neighboring spoke. For the second anchor use the center of each spoke. For a side vertex move the first predicting spoke to $O$ and regenerate its revised record.

| Type | Distinct old labels receiving predictions | Labels predicted more than once | Disagreements |
|---|---:|---:|---:|
| 6 | 906 | 18 | 0 |
| 12 | 8,993 | 569 | 0 |
| 18 | 29,567 | 29,567 | 0 |

In the last row every label in the test gets at least two predictions. Some get 48. The earlier naming rule also passed a fixed-spoke test. Its [counterexample](FiveCuts.md#two-triangles-suffice) used **two different starting spokes**.

**Return to the original counterexample.** [Replay both routes](revisit_routes.py) starting with the cuts 63 and 111. In both triangles the original 36-place grid and its distinguished cut survive, so the forced maps on the 462 cuts are unchanged. Regenerate the complete revised record from each occurrence. Both starting positions give the same 384-place source record and both images give the same 384-place destination record. More specifically, the source already appears on sixteen of the common spokes. Transporting those sixteen entries by $e,F$ gives exactly the sixteen corresponding occurrences of the destination. This explains why these particular paths now agree.

**Limit.** The repeat check fixes one old spoke at a time. Distinct labels could still acquire one name on combining predictions. A name can occur in different old spokes. Do their predictions agree when the name occurs on none of the 384 common spokes? Can the resulting identifications preserve every earlier incidence and nonedge? [These are the next questions](NextStep.md#what-to-try-next). We have not completed the intermediate spokes, proved that the proposed naming choices are the only ones, or constructed a global graph.

## Replay

Use Python 3.10 or later, with assertions enabled, from this directory of the repository. The scripts import the earlier constructions. No stored group or matrix model is used. The first three test [the table edges](FourEnds.md), the fourth tests [the separate cube observation](FourEnds.md#one-cube-can-be-kept), and the rest test this note.

~~~sh
python3 -B across_sides.py
python3 -B four_ends.py
python3 -B all_edges.py
python3 -B no_board.py
python3 -B reverse_turn.py
python3 -B shared_spokes.py
python3 -B outer_turn.py
python3 -B revisit_routes.py
python3 -B more_crossings.py
~~~

[Recorded output](edge-checks.txt). Some imports also print counts for the previous versions of the construction. The last command can take several minutes. All computations and arguments here remain subject to independent human review.

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
