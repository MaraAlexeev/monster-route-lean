# Genus twenty, independent audit of the six ordered lists

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical review of [HandleReview](HandleReview.md) and [ElevenFlagsAudit §7](ElevenFlagsAudit.md), 15 December 2026.

**Conditional pass.** I found no faulty extraction, sign error or maximality inference in the reduction. Independently recomputing the degree tests gives the same six necessary lists
$$
 (2^{17},\,2+k,\,3,\,c),\qquad k\in\{0,1\},\quad c\in\{3,4,5\}.
$$
Here $2^{17}$ denotes seventeen successive orders two. Existence of a section realizing any list is open in this argument.

I take as inputs the ordered boundary and covering-pencil facts of [Genus19Proof §§1–3](../Notes/Genus19Proof.md), [Genus19](../Notes/Genus19.md), [TwoMoreHandles](../Notes/TwoMoreHandles.md) and [SevenTests](../Notes/SevenTests.md). Only the **two-exit ideal** in Genus19Proof §2 is needed from that section. Its special genus-fifteen exclusion of two triples does not transfer on replacing 19 by 20. I also assume the all-square and two-raised-flag exclusions at valence forty from [ElevenFlagsAudit §§1–2](ElevenFlagsAudit.md), including their supporting geometric hypotheses. These last inputs enter only to remove $m_{19}=2$. The argument concerns an unmarked nonzero section $F$ of $12\lambda$ with nonseparating order at least two. It uses no marked sewing statement.

## 1. Does fusion preserve the right bounds?

Take successive first nonzero coefficients on the ordered gluing sources, keeping the residual boundary zeros. The section just after $j$ cuts has nonseparating order $m_{j+1}$ and gives the $i$th pair weight $m_i$ on both branches. The rational-tail floors are $12m_i-12$ for mates and $m_j$ for a cross between $i<j$. In the latter case, immediately before cutting $j$ the new tail edge and the $j$th edge are both nonseparating. Two independent factors survive there. For mates use the elliptic-tail test immediately before cutting $i$.

At a collision of two weight-two labels on different intact pairs with **actual** stable order $a$, restrict the leading coefficient on the three-pointed bubble. Its old marked cotangent lines are constant and its attaching conormal supplies one mark of weight $a$ on the complement. Two intact pairs disappear, two original mates survive and one attachment is added. The number of marks falls by one and the sum of their weights falls by $4-a$. A disjoint later collision has an independent local parameter $v$. The nonseparating parameter of a new node on the main component is also independent. Divisibility by $v^s$ persists on dividing by the $a$th power of the chosen collision parameter and restricting. The same holds for two disjoint collisions involving the surviving **original** marks. No inherited floor on a collision with the **new attachment** is needed in the pencil calculations.

The extra bound at the two surviving mates needs more. Before any cuts, write $u,v$ for the two exits at the two bubbles joined by the original handle edges. The elliptic component has genus one regardless of degenerations elsewhere. At a general point of the two-exit gluing source, each nonzero component $u^i v^j$ of the first homogeneous normal symbol retains the nonseparating square on the elliptic factor. The two-base-point cubic test gives $12+i+j\ge24$. The lower symbols vanish on the full gluing source, so $F\in(u,v)^{12}$ also at this degeneration. All original cuts and other disjoint fusions use parameters independent of $u,v$. Such a parameter is a nonzerodivisor modulo this ideal, and restriction in it preserves the ideal. When the $u$ extraction has order two, the remaining $v$ order is therefore at least ten. This also works with a weight-three cut elsewhere. There is no need to commute a higher extraction past a lower one.

For maximality, start from the specified nonzero coefficient and extend a chain whenever **its current** intact crosses permit another extraction of the requested order. The chain terminates since it uses up two intact pairs each time. At its end an available order-two cross would extend the chain. Its absence upgrades the remaining intact floors to three. In genus four one first rules out any nonempty such chain, by testing the fourth step if reached and otherwise the terminal step. This gives floor three on the original coefficient. That floor survives on disjoint intact crosses throughout the subsequent order-three chain, so exhaustion upgrades it to four. In genus two maximality upgrades only the intact ordinary pairs. No deduction about the crosses of different fused triples follows from maximality.

## 2. Independent degree calculations

For the normalized cover of a degree-$D$ line test I used fixed cost $h$ per fixed mark of weight $h$. A moving pair of common weight $h$ and stable mutual floor $s$ costs
$$
 C_D(h,s)=2h(2-3/D)+(2h-s)2/D .
$$
For two moving pairs of respective weights $h,h'$ with common cross floor $a$ I added $4(h+h'-a)/D^2$. These are upper bounds after subtracting the known zeros from the effective section. The test must meet a general configuration on each covering component. This is where coverage by fixed base marks and independently chosen lines is essential. No residual transversality is needed. The new bubbles at ordinary collisions are separating on the marked test family, so they do not also enter the discriminant subtraction.

With $M=m_{15}$ the first seven fixed pairs contribute at most $14M$. Increasing a terminal segment of $j$ moving weights in the sextic test changes the moving bound by $j(j-7)/18$. Thus the first residual bound is $100-33M$, reduced by at least two at $M=3$ if any of the first fourteen orders is two. In the all-three case the nine-pair bound is exactly zero. Every tested cross has positive normalized degree, so even one strictly larger tested generic floor would contradict effectivity. Extracting one order-three cross and moving eight intact pairs gives $-8/3$. This proves the first fifteen squares. The quartic increment is $j(j-21)/8$ and the two original quartic residual bounds are $215/2-27m_{18}$ and $96-20m_{19}$. At the last cut degree $-2c$ and a mate zero of at least $10c-12$ require at least $12c-12$ other pole powers. Counting weakly increasing lists gives $2+21+18=41$ with the two-flag input.

For the new tests the following are **residual** upper degrees assuming the next order is at least three. Here $a$ is the extraction order, $t$ counts completed fusions and $s'$ is the intact cross floor used. For genus $g$ and $r$ moving pairs I computed the fixed count $f=2(20-g)-t-2r$ and the fixed weight $2f+(a-2)t$.

| $g$ | $a$ | $t$ | $r$ | $f$ | $s'$ | Upper degree |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 2 | 10 | 8 | 2 | $-2/3$ |
| 5 | 2 | 0, 1 | 10 | 10, 9 | 3 | $-5/3,-11/3$ |
| 4 | 2 | 4 | 8 | 12 | 2 | $-46/25$ |
| 4 | 2 | 1, 2, 3 | 10 | 11, 10, 9 | 3 | $-4/5,-14/5,-24/5$ |
| 4 | 3 | 2 | 10 | 10 | 3 | $-4/5$ |
| 4 | 3 | 0, 1 | 10 | 12, 11 | 4 | $-6,-7$ |

In particular the maximum fixed counts are ten and twelve. The extra unmarked base point of the genus-four quintic model is available among the eighteen base points. The genus-five count fits the bicanonical system of projective dimension eleven. These strict contradictions imply $m_{16}=m_{17}=2$.

At genus two, select the smallest $r$ leaving at most ten fixed marks, then move all $k$ raised pairs and as many intact ordinary pairs as possible. Fill the rest with pairs of survivors. This gives exactly the $p,q,r$ of HandleReview §3. In increasing $t$ the survivor counts $q$ are $0,0,0,0,1,3,4,6,7,9$ with the final entry absent for $k=1$. In every case $q\le t$ and $0\le p\le18-k-2t$. The number fixed is ten for even $t$, nine for odd $t$. All attachments are fixed. I summed $C_4(2,12)=1$, $C_4(3,24)=-3/2$ and $C_4(2,10)=2$ over the selected pairs, then added the cross terms individually. A raised pair crosses an ordinary or survivor pair with floor three, since both survivor labels were originally ordinary marks. There is at most one raised pair.

For reproducibility, the **positive deficits** below are four times the amount by which each upper degree misses $80$ before discriminant subtraction.

| $k$ | $t=0$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 14 | 22 | 30 | 38 | 31 | 14 | 13 | 4 | 9 | 8 |
| 1 | 12 | 20 | 29 | 37 | 32 | 17 | 18 | 11 | 18 | — |

Thus $m_{19}\le3$. The closest case is $k=0,t=7$ with upper degree $79$.

## 3. Can a singleton evade the elliptic argument?

With $b=m_{19}$, $c=m_{20}$, translation and division by the discriminant give weight $W=84+2(k+b)-12c$ over the product of the smooth parts of the universal elliptic curve with one label fixed as origin. The stable-to-ordinary conversion subtracts the **sum** of the incident weights on a diagonal. The resulting ordinary orders are at least $10h-12$ for mates and $-\min(h,h')$ otherwise. This last bound matters when a weight-two mate pair is split between two small blocks.

A pole of order $l$ has leading coefficient in the old line tensored with the $l$th power of the diagonal normal line, of weight $-l$. Locally remove the actual diagonal factors in a regular chart. The remaining factor is regular, including near the generic nodal fiber, because there are no other polar divisors. Restricting it and the unselected factors to the chosen diagonal adds the two old orders against every third block. A residual zero can improve this lower bound. At a generic cusp point of the new product no other diagonal is present, so no cusp pole appears. Recentring uses translation on the smooth group, including the smooth part of the nodal cubic. After all poles have been removed the section is constant on every smooth compact fiber. Evaluation along the all-origin section extends the resulting modular form across the cusp. Its nonvanishing generically forces nonnegative final weight and excludes any forced positive terminal diagonal order.

First exhaust poles between singleton labels only. At that instant the remaining singletons have nonnegative orders against **each other**. Record those bounds now, before any singleton joins a two-element seed. While singletons remain, merge only a singleton into a block with one seed. For a surviving singleton its mate is either another singleton, in a seed, or a former singleton in a seeded block. The lower bounds against the mate block in these three cases are respectively $8$, $8-3$ and $8-6$. All the other former singletons in that block cost at worst zero by the recorded bounds. Thus the surviving singleton has a zero in its variable, and some pole is compulsory on a general compact fiber. That pole cannot join two singletons. If there were no seeded block at all, the zero would already contradict regularity. This proves the induction without any assumption that the first matching is largest possible.

After this step every block has size at least two. Two terminal blocks of size two cannot share a mate pair of weight $h$, since the lower bound for their diagonal is $(10h-12)-2h-3=8h-15>0$. Nor can mates form one two-element block. If there are $j$ terminal two-element blocks, their $2j$ labels have $2j$ distinct mates outside them, giving $j\le9$. The block count is at most $\lfloor(38+j)/3\rfloor\le15$. Hence $W\ge38-15=23$, whereas $c\ge6$ would give $W\le20$.

Finally, $b=2$ implies all first nineteen orders are two. At $c=2$ the all-square exclusion applies. At $3\le c\le5$ only the last loop is raised and its two flag orders sum to at most ten. This is exactly where the prior two-flag exclusion is used. Without it, the pencil and elliptic arguments above alone would still allow that branch. With it, $b=3$ and the six lists follow. No exclusion of two raised **loops** follows from exclusion of two raised **flags**.
