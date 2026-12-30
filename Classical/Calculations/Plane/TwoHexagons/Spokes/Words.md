# Two outcomes in the same eighteen switches

[The drawing](README.md) · [Generation proof](Freedom.md) · [Word evaluator](Named.py) · [Output](Named.txt) · [C++ word replay](FiveWordCheck.py)

We use the [eighteen named switches](../Switches.md#the-drawing-and-the-matrices) in the existing model. The question here is whether **being words in those same switches** requires the turn and exchange to share a marking. The answer is no. A rule specifying which words to use could impose more.

## The words

The initial symbol on each line is a name for an entire word. The number is its length. Read only the final string from left to right, preserving case. For example the first three switches of the first word are lowercase m, lowercase n, and uppercase S. The letters R, G, and F inside a string are single original switches.

~~~text
R 31 mnSAmJAunFuBmFBwJLweQReAmQABmGB
G 84 eQRevQGvunFuvnQvBmGBwnJwvnGvAmTABmPBuTFuBFPBCmRCeRPeBFmBuFTuBPmBATmAunRuwJLwCmRCunFu
H 88 AQJAwnLweQReCRLCunRuCmLCeQReAmJAAmTABmPBuTFuBFPBCmRCeRPeBFmBuFTuBPmBATmAunFuwJLwCmRCunFu
F 64 AmJABmGBwnLwvnGvAmQABmGBAQJAeQReBmPBwnJweQReBmPBAmJAvnGvwJLwAmJA
~~~

Outside strings, formulas act from right to left. The code reverses the arguments in mathematical products to accommodate the library's right action.

To find candidates we used short returns. For a point $p$ and two incident lines $i,j$, try the block $pijp$. Combine short lists of these blocks from each end of the desired permutation. For the exchanges put the same signed operation between two such lists. No claim of minimal word length or intrinsic choice is made.

## Read the drawing

Use this order of the library's coordinates, with entries in each row named $0,1,w,w^2$.

~~~text
 4  5  7  6
 8 11 10  9
12 14 13 15
16 17 19 18
 0  1  3  2
20 21 23 22
~~~

[Named.py](Named.py) checks the eighteen involutions, 153 pair orders, and both returns on forks before evaluating these words. It uses the [mmgroup implementation of the switch subgroup and its normalizer](https://mmgroup.readthedocs.io/en/latest/c_interface.html). The projection reads the action on the Leech coordinates up to overall sign, with kernel the extraspecial switch group. As a second check the program tests the predicted actions of $R,G,H$ on each of the 300 symmetric basis elements over the field of three elements.

* $R$ projects to the turn $P$. It has order ten and $R^5$ is exactly the original letter S. Its label is $[2\mathbf1_O]$ for the one-face octad with the five rim origins and the other three vertices of box 5.
* $G$ and $H$ have order four. They project to $d$ with shifts $0$ and $(0,0,1,1,w^2,w)$, respectively. The minus edges are $\{0,w\}$ on boxes 1 through 4 in both examples.
* $F$ is an involution lifting the fold with distinguished box 4. Within each box subtract half the sum from each entry, then reverse every sign in box 4. Conjugating each of $R,G,H$ by $F$ returns to the monomial subgroup.

The label $m=[8e_1]$ has switch $M$ in this chart. This is distinct from the generator written lowercase m. The words $R,G,H$ commute with $M$. The original S commutes with $M$ and has commutator $z$ with $FMF^{-1}$. The readings required in the [calibrated fold argument](../Selection/Proof.md#the-comparisons) are $(0,1)$.

## An equality that uses only switch words

Put $[a,b]=aba^{-1}b^{-1}$, $Q=[R,D]^3$, and $S=R^5$. Then

$$
[QSQ^{-1},S]=
\begin{cases}
1 & D=G,\\
z & D=H.
\end{cases}
$$

The element $z$ is the nonidentity involution given by the string JmATQmATQmATQ repeated twice. It is central in the switch subgroup. The [parity proof](CubeTest.md) explains this reading without an equality test on large matrices. The five-move replacement of $H$ gives 1. A passing test means that the two switches commute. It says nothing about $Q$ being the identity.

The [23-dimensional orbit argument](Freedom.md#what-follows-for-the-actual-switch-labels) gives the strict inclusion $\langle R,G\rangle\subsetneq\langle R,H\rangle$ in this model. The given $G$ can be recovered inside the larger group, though the five-move replacement alone has a different shared marking.

## Two lifts of the turn

Set $D_j=R^j D R^{-j}$. On the six boxes the exchange of the center with either of two corners satisfies the braid relation $D_iD_jD_i=D_jD_iD_j$. [The two-edge obstruction](Braid.md) shows why one cannot simply impose this relation everywhere on lifts when $R^5=S$. Going once around the rim introduces conjugation by S.

Change to $a=R^6$. Its coordinate movement is still $P$, but $a^5=1$. Write $c=a^4Ga^{-4}$ and set

$$
j=(GcG)(cGc)^{-1},\qquad
u=a^{-2}GjG^{-1}a^2,\qquad B=Gu.
$$

The error $j$ is a switch up to central sign. The [direct computation](Named.txt) verifies that $u$ is also in the switch kernel and that $B$ still has the signed coordinates of $G$. All ten pairs of $a^i B a^{-i}$ for $0\le i<5$ braid exactly. The first pair fails even up to central sign with $R$ in place of $a$. This is an example with particular lifts. It does not justify replacing $R$ with $a$ in a proof requiring the fifth-power label.

## Independent replay

~~~sh
python3 -B Named.py
c++ -O3 -std=c++17 ../switches.cpp -o switches
python3 -B FiveWordCheck.py ./switches
~~~

The Python model check used mmgroup 1.0.8 and NumPy 2.3.5. The last two commands run separately with a C++17 compiler and standard Python. They use the project's [five test vectors](../FiveDots.md) for word comparisons, including the fifth power, the commutators, and the orders of the four words. Allow time for the long corrected word. To repeat only the two starting comparisons, append the case numbers 4 and 5 to the final command.

[All fourteen checks passed](FiveWordCheck.txt), including the 14,292-letter test of the repaired word after free cancellation. The five-vector computation checks the stated word actions. Its interpretation as an equality test for the presentation depends on the earlier [five-vector argument](../FiveDots.md). It does not independently verify the coordinate identification or the order of the group in the generation proof.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
