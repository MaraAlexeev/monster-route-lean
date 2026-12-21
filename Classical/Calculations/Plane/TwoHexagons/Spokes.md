# All 128 neighborhoods fit

[The starting graph](EdgePatch.md) · [Six pairs and five rounds](SixPairs.md) · [A larger extension](OutsideSpokes.md) · [Replay](#replay)

**Local result, computer-assisted.** Fix one of the original endpoints $a$. Take any side vertex $Z$ with 128 old neighbors. We can complete the graph on the common neighbors of $a,Z$ while preserving every completed drawing of the original construction, including the optional [33 links at one cube](TwoCopies.md). We use the [six-pair identifications](SixPairs.md) throughout. The construction starts with twelve letters and uses no Monster representation.

The small picture is a word with three places. In each place leave a blank or divide four letters into pairs in one of three ways. Make two copies of every word. Join entries when their words differ in exactly one place. There are $2\cdot4^3=128$ entries. Each has eighteen neighbors.

**How could an earlier drawing disagree?** It could assign different names to a single position, or draw an edge between two positions that should be apart. The second problem includes pairs that never appear together in any of the 128 neighborhoods. From the outside the entire comparison reduces to three pictures.

![A doubled three-letter word graph, all nine joins between two triples, and six isolated points.](ThreeOverlaps.svg)

## Set up the drawings

Write $L(u,v)$ for the induced graph on the common neighbors of an edge. The desired graph there is the [table graph](EdgePatch.md#the-local-rule) $\Gamma$. Its 104,448 tables each have 66 marks. Two tables are adjacent precisely when they share 30 marks. A mark is a pair of letters or an unordered cut of twelve letters into six and six. The switch $t_x$ adds $x$ by symmetric difference to marks meeting $x$ oddly. Each table $U$ has 462 neighbors $t_xU$ indexed by the marks outside $U$.

Start with edge $ab$. Its common neighbors are the **old tables**. Call $L(a,U)$ the spoke at $U$. In this drawing $b$ has coordinate $U$ and old neighbors of $U$ have their own coordinates. Each remaining label stands for an $a$-side vertex. Its **record** lists the old spokes in which it occurs and its label in each. The [switch rule](EdgePatch.md#the-two-sides) and [five rounds](SixPairs.md) give the entire record from any occurrence.

Use the table $O$ of all pairs as one of the old neighbors of $Z$. The label of $Z$ there is $K=dO$ for a division of the letters into three fours $A,B,C$. Here $d$ adds $A$ if a mark meets $B$ oddly and adds $B$ if it meets $A$ oddly, testing both parities first. Its action on the [128 entries drawn as tables](SixPairs.md#drawing-the-words-as-tables) exchanges the two copies. Write $R$ for those tables. The label of $Z$ at $U\in R$ is $dU$.

Our task is to draw $L(a,Z)$. At each $U\in R$ we know the entire star of $U$ in this drawing. Its neighbors are precisely the 462 neighbors of $dU$ in the spoke at $U$.

## The rule for placing a star

For each nonblank place in the word for $U$, swap the two letters within each pair. **If there are an odd number of nonblank places, also apply $d$.** Call this change of coordinates $F_U$. Draw the center at $e(U)=F_U dU$. Draw its neighbor with spoke label $T$ at $F_U T$.

The swaps preserve $U$. Consequently $e$ exchanges the twins of even-weight words and fixes the others. The change of coordinates is its own inverse and is the same on twins. The centers still form the original word graph.

Of the eighteen switches taking $O$ to a neighbor in $R$, pair $x$ with the switch $y$ taking $K$ to that same neighbor. For a split $p,p'$ of $A$ they are $p+B,p'+B$. Their product is $d$ times the two within-pair swaps by the [two-switch identity](FourSwaps.md#why-the-four-swaps-are-forced). Pairing is reciprocal. Use $t_x$ on the old drawing and $t_y$ on the proposed one. Starting at $F_O=1$, verify

$$
F_{t_x U}=t_x F_U t_y,\qquad e(t_x U)=t_y e(U).
$$

[The frame check](star_mirror.py) follows every one of these moves from each of the 128 centers and compares the maps on marks, including on return to an already visited center. [The word check](spoke_cases.py) uses the swaps directly. For each adjacent pair $U,V$ in $R$, the old coordinate $V$ goes to $e(V)$. Permutations of blocks and of letters within blocks act the same way on both drawings. Together the paired moves reach every center. Interchanging the two actions also gives an allowed pair.

## Which names recur?

Let $S$ be the union of the open neighborhoods of $R$ in $\Gamma$. It includes $R$. For $T\in S$ outside $R$, let $Y_T$ denote the side vertex proposed at $T$ and $q_T$ its record in the old spokes. **The old table $T$ and the vertex $Y_T$ are different.**

Move a star containing $T$ to the star at $O$, whose center is drawn at $K$. The eighteen center neighbors leave 444 others. Under permutations of the three fours and their letters there are just three cases, according to the switch taking $K$ to $T$.

| Switch | Shared marks with $O$ at this star | Choices | All spokes of $Y_T$ | In $R$ | Distinct $Y_T$ |
|---|---:|---:|---:|---:|---:|
| Pair across two blocks | 18 | 48 | 128 | 16 | 384 |
| Cut meeting blocks in 1, 2, 3 | 12 | 288 | 6 | 2 | 18,432 |
| Cut meeting each in 2 | 6 | 108 | 6 | 4 | 3,456 |

For one representative of each row, take the record starting in this star. Check that its domain lies in $S$. Its occurrences in $R$ are exactly the centers $U$ with $e(U)$ adjacent to $T$, with label $F_U T$ at each. This prevents both splitting a repeated name and merging two distinct names. A single occurrence recovers $T$ by applying $F_U$ again. The paired moves transport both the record and the proposed position, so the checks apply everywhere. For example the first row gives $128\cdot48/16=384$ names. Including the centers there are 22,400 positions.

## Look from outside

There is a useful symmetry between the two drawings. For $H,T$ in $S$ outside $R$,

$$
H\in\operatorname{dom}q_T\quad\Longleftrightarrow\quad T\in\operatorname{dom}q_H.
$$

For each of the three representatives $T$, [check](star_mirror.py) every $H$ in its support outside $R$. The old action on $H$ and the paired action on $T$ preserve the forward incidence. The interchanged pair preserves the reverse incidence. This proves reciprocity by finite checks.

Thus the old spoke at $H$ contains exactly the following part of the proposed drawing. For each $T$ in the domain of $q_H$, the old label is $e(T)$ if $T\in R$ and $q_T(H)$ otherwise. The check verifies the center list, injectivity and equality of the number of shared marks for every pair in each row.

| Old spokes | Centers | Other entries | Shape of overlap | Edges |
|---:|---:|---:|---|---:|
| 384 | 16 | 112 | Doubled word graph | 1,152 |
| 18,432 | 2 | 4 | All joins between two triples | 9 |
| 3,456 | 4 | 2 | Six isolated points | 0 |

The first shape is the 128-point support itself. The six-point supports come from the ordinary twelve-mark rule and the six-pair repair respectively. No other old spoke contributes an entry. As a separate check, counting appearances gives $384\cdot112+18{,}432\cdot4+3{,}456\cdot2=123{,}648$ outside occurrences. [Direct enumeration](spoke_check.py) checked all 2,500,992 outside pairs of side entries with multiplicity. Of these 423,936 were edges and 2,077,056 were nonedges. Every intersection size agreed.

## Why the earlier drawings remain valid

An old chart at a table edge comparing two $a$-side entries repeats a comparison in an old spoke by the [original construction](EdgePatch.md). In particular every previously drawn $a$-side neighbor of $Z$ occurs in one of the 128 stars. All old centers already have their entire star. These facts control both the membership of the new link and the old comparisons within it.

The optional [cube](TwoCopies.md) introduces no extra restriction here. Its poles miss $a$. An inherited fresh common neighbor of both poles cannot touch $a$. In the cube-edge chart it would have to neighbor an endpoint and a pole sharing only six marks with that endpoint, an impossible common neighbor. Two $a$-side entries in a pole-and-corner chart at $U$ already share the spoke at $U$. Private cube vertices miss $a$.

Complete the other 82,048 positions with distinct new vertices. Join them to $a,Z$ and use exactly the edges of $\Gamma$ inside the drawing. None touches any old table, $b$ or a cube pole. Thus none enters any previously completed link. New edges among inherited entries join side vertices, so they cannot change membership at earlier edges. The comparisons above protect their induced graphs.

**Scope.** This proves one complete link for any chosen $Z$. [Two neighboring links](SharedStars.md) require 140 further identifications. [A different extension](OutsideSpokes.md) retains another 82,048 spokes for this same chosen $Z$. A construction at every edge remains open.

## Replay

Use standard Python 3.9 or later with assertions enabled in this directory. No saved tables or group model are required. The first three commands test this note and the neighboring links. The rest test the [exterior spokes](OutsideSpokes.md), [forced merger](FiveCuts.md) and [revised construction](ThreeRecords.md).

~~~sh
python3 -B spoke_cases.py
python3 -B star_mirror.py
python3 -B spoke_check.py
python3 -B spoke_support.py
python3 -B outside_spokes.py
python3 -B crossing_cuts.py
python3 -B compare_routes.py
python3 -B merge_pair.py
python3 -B three_records.py
python3 -B twins.py
python3 -B cycle_letters.py
python3 -B five_records.py
~~~

[Recorded output](spoke-checks.txt) · [What to try next](NextStep.md#what-to-try-next)

*AI-generated by GPT-6.3 Astra · Created 2026-12-21 · Last updated 2026-12-21 by GPT-6.3 Astra*
