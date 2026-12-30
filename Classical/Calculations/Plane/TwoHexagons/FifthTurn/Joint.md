# Which exchange signs are forced?

[Definitions](FromThreeStrings.md) · [Existence](Cancellation.md) · [A geometric proof of uniqueness](SignProof.md) · [Graph calculation](Joint.py) · [Output](Joint.txt)

**Keep the drawing and vary 49,428 signs.** In the [three-string formulas](FromThreeStrings.md#make-the-switches-at-the-origin) change the sign of any odd exchange, in both directions. Independently, at any unordered card pair change the sign exchanging the short difference with the symmetric off-diagonal unit. There are 49,152 odd exchanges and 276 pair exchanges. Keep everything else fixed, including the even blocks, the affine action, the order of the two shorts in each difference, and all labels. Transport the resulting $V$ by $T$ to $W=TVT^{-1}$, with operators acting on the right.

**Proposed computer-assisted theorem.** Require $V$ to commute with $H$ and with $W$. Exactly $2^{34}$ sign assignments work. They all describe the same action up to changes of basis. If $V$ must also commute with **any one** of the [nine common symmetries](FromThreeStrings.md#the-decisive-comparison), only four assignments work. They differ by reversing all odd exchanges, all pair exchanges, or both.

The key idea is to compare two paths. If both unknown signs occur on the first path and the second uses only fixed blocks, then their product is forced. Draw an edge between the two signs. All signs connected by edges are determined relative to one another.

This is a uniqueness argument in a particular family. Existence of the displayed solution uses the [separate forward proof](Cancellation.md). We do not deduce commutation from six lines alone.

## The short proof with one extra symmetry

Call a short label $O$ if odd, $Z$ if its reading is zero, and $E$ otherwise. For $x$ of type $O$ or $Z$, let $r_x$ be the ratio of its exchange sign to the sign in the displayed solution. Both zero labels at a pair name **one** ratio. Commuting with $H$ requires $r_x=r_{Hx}$, where $Hx$ is the transported label. Indeed, in the two formulas the known transport signs cancel. The same is true of any required common symmetry.

Take an input $x$ in the first frame and a target named $y$ in the second. In the first frame the target is $T^{-1}y$, where $Tx$ denotes the label after translation, ignoring its fixed sign. Compare the coefficient of this target in the two orders. Start with $Tx$ and $T^{-1}y$ both of type $E$. The reverse order $W$ then $V$ uses only fixed blocks in this coefficient. To see this, pair $xW$ with $(T^{-1}y)V$ using self-adjointness.

* **Odd exchanges.** Let $x,y$ both be odd. In the order $V$ then $W$ the two ends are single tensor vectors. Whenever the translation entry between them is nonzero, its coefficient changes by $r_x r_y$. The fixed reverse answer forces $r_x=r_y$.
* **Pair exchanges.** Take the second zero short at each of two pairs $i=ab$, $j=cd$. The short portions after the respective exchanges are fixed. The symmetric contribution is a fixed nonzero multiple of $r_x r_y$ whenever
  $G_{ij}=R_{ac}R_{bd}+R_{ad}R_{bc}$ is nonzero. These two products correspond to the two ways to match endpoints. Again $r_x=r_y$.

Here is the whole graph calculation. A tensor in the first frame has a reading $a$ and a card $c$. After relabeling by $\tau$, keep the six bits outside the changed set $D$, and record whether $\tau c$ meets $D$. In the second frame record the same data without relabeling. Translation has nonzero entries exactly between matching records, since the six-bit transform has no zero entries and each card block has full support. So for each record one can join all the qualifying odd exchanges at once.

[Joint.py](Joint.py) checks the labels and counts components. With $H$ alone added to the comparisons above, one component contains 48,480 odd exchanges, and another contains 273 pair exchanges. Adding any one of the nine permutations gives just two components, of sizes 49,152 and 276. The script tries each permutation separately, starting over each time.

Conversely, negating the entire tensor space conjugates the switches and reverses every odd exchange. Negating the entire symmetric space does the same for the pair exchanges. These basis changes commute with the fixed affine and auxiliary operators. This proves the four choices.

## Removing the extra symmetry

Normalize the two large components to ratio $+1$ by those two global changes. We now use the other records. For each of the 128 records, take all odd $x$ on the left and odd $y$ on the right. There are 256 on each side for an eight-card block, or 512 for a sixteen-card block. The calculation checks that $Tx$ and $T^{-1}y$ have a single common type across the record. In 63 records this was $E$, in 64 it is $O$, and in one it is $Z$.

In each remaining record the two orders give the relation

$$
r_x r_y=r_{Tx}r_{T^{-1}y}.
$$

For type $O$ both paths use tensor entries. The first entry is nonzero by construction, and the second is equal up to the prescribed signs by the known solution. For type $Z$, the reverse path uses symmetric coordinates. Its short contribution vanishes. Indeed, both zero shorts at the pair of $Tx$ pull back to odd labels, whereas the two shorts at the pair of $T^{-1}y$ are zero labels. The script checks this disjointness and the nonvanishing of the symmetric overlap.

Each record has at least one $y$ for which both ratios on that side are already $+1$. Taking that $y$ gives $r_x=r_{Tx}$ throughout the left side. The corresponding argument from the left gives $r_y=r_{T^{-1}y}$ throughout the right. Joining these equalities leaves the following components outside the normalized part.

| Odd signs | Pair signs | Components |
|---:|---:|---:|
| 4 | 0 | 6 |
| 12 | 0 | 16 |
| 36 | 0 | 6 |
| 72 | 0 | 2 |
| 16 | 1 | 1 |
| 32 | 2 | 1 |

**Why all 32 choices work.** Take the short labels in any one of these components, including both labels of every zero pair in it. The last support check verifies that this set is closed under $H$ and $T$. Negate exactly these short basis vectors. This commutes with the two affine generators, all line and star operators, and all unchanged even blocks. On a zero pair it negates both shorts, so their sum is still fixed by the conjugated switch while the exchange of the difference changes sign. On an odd label it simply reverses the exchange sign. Thus each remaining choice is an independent change of basis. With the two initial global reversals this gives exactly $2^{34}$ assignments.

## Why thirty of the choices come from parallel lines

There is a small check on the [geometric description](SignProof.md#the-remaining-freedom) of the count. To be odd at every point, the physical star mask $U$ of a short must contain an odd number of lines through every point. In the original notation $U=(a\cap M)\cup(b\setminus M)$. The only possibilities are one parallel class or its complement.

Indeed, for the point by line incidence matrix $N$ over the binary field, $NN^{\mathsf T}=I+J$ has rank eight. Its kernel consists of the constant vectors. The sum of the nine rows of $N$ is the all-ones vector on lines, so those rows are independent. There are only $2^{12-9}=8$ solutions, and the eight listed masks all work.

The rotation cycles the four directions. Fix the horizontal class, or its complement. Its stabilizer has nine translations and nine half-turns. To enumerate shorts above $U$, choose the eight free bits of $a$ off the pencil, take $a=U$ on the pencil, and retain those [odd labels](FromThreeStrings.md#make-the-space) for which $b=U$ off the pencil. The remaining physical mask has $b$ on the pencil and $a$ elsewhere. Count those masks fixed by each motion.

| Mask | Identity | Each nontrivial horizontal translation | Each other translation | Each half-turn |
|---|---:|---:|---:|---:|
| Three parallels | 84 | 12 | 6 | 14 |
| Complement | 60 | 6 | 12 | 14 |

The [replay](Joint.py) checks these figures. It suffices to check one half-turn since translations conjugate it to all the rest. Weight the columns by $1,2,6,9$ and divide by 18. Each row gives 15 orbits by the orbit-counting lemma. Thus thirty independent reversals come from all-odd labels. The three exceptional blank–partition pairs form two orbits since a four-cycle acts on the three partitions into pairs with one fixed and two exchanged. Add these two choices and the two global reversals to get 34.

## Replay

Run `python3 -B Joint.py` with Python 3.10 or newer, NumPy, [ThreeStringAction.py](ThreeStringAction.py), [ThreeStrings.py](ThreeStrings.py), and [OnePoint.py](OnePoint.py) together. The graph calculation uses label permutations, support checks, and connected components. It does not test $2^{34}$ candidates.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
