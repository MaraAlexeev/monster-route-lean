# Independent check of the selector and hexagon

The [independent calculation](independent_hexagon.py) reproduces the degree-five coefficients, the nonzero forest residual in degree six and the zero residual after adding the hexagon. This is a classical calculation in the known positive real Griess algebra. Positivity is used to pass from a vanishing squared norm to tensor equality.

## Counting and interpolation

[Höhn, Lam and Yamauchi, Theorem 5.1](https://www.math.k-state.edu/~gerald/papers/e7revision.pdf#page=30) identify the Ising vectors with the 2A class by the involution map, which respects the Monster action. [Breuer, Magaard and Wilson, Table 1](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/doc/ctblm.pdf#page=5) give the nine suborbit sizes. [Franchi, Mainardis and Shpectorov, Lemma 10.2](https://arxiv.org/pdf/2101.10315#page=39) give the allowed coordinate pairs upon multiplying the axis projections by 256. Indeed the projection coefficient is $(e,a)/(e,e)=4(e,a)$, and the other coordinate pairs $a$ with its image under the involution of $e$.

There is a short way to avoid assuming a match between group class names and two-axis algebra names. For the diagonal $p=256$. By positivity no other axis can have $p=256$. Choose independently any of $0,4,5,6,8,13,32$ on each of the remaining eight suborbits. The zero first centered moment forces

```math
\sum_j N_j p_j=16N/3.
```

The function `compatible_labels` compares the two lists of $7^4$ partial sums. There is a unique solution. In Table 1 order it is $256,32,0,13,4,8,4,6,5$. The repeated value 4 causes no ambiguity in any squared norm. The selector itself uses only the list of possible pairs. Substituting all nine gives the claimed Kronecker delta. The degree-four dimension bound is exact before restriction.

## Scaling and pentagons

The checker scales the full cubic by $\sqrt 3$. The normalized stress direction $\omega/\sqrt{12}$ then acts as the identity. For primary external inputs, expand every interior edge in [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16) into primary and stress contributions. At a vertex, one stress slot leaves a metric, two give zero and three give 1. Subtract from each cycle the terms with at least one stress edge. The resulting integer coefficients, in the order of the primary trace equations in [Local-algebra-next](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space), are

| Cycle length | Coefficients for the scaled cubic |
|---|---|
| 2 | 13858 |
| 3 | 2697 |
| 4 | 496, −348, 965, 120 |
| 5 | 89, 12, −66, 185, 30 |

Each closed graph with $v$ cubic vertices is divided by $3^{v/2}$ to undo the scaling. This also checks the stress subtraction against the actual axis traces up through degree five.

For a girth-five graph take one pentagon and fix its exterior. There are twelve cyclic orders on its five legs up to reversal. Rotation and reversal are even permutations on these five positions. For every order that creates a shorter cycle, the program subtracts that order’s tree expression from its independently reducible cycle value and multiplies by the sign of the permutation. These quantities must agree because the remaining tensor is alternating. They agree in every case encountered. The calculation uses no numerical value for the alternating multiplier.

## Outputs

Run `python3 -B independent_hexagon.py` in this directory. Both orders of each Gram pairing are computed and checked. Positive pivots verify that the displayed tensors are linearly independent. The results include

```math
\|M_6\|^2=\frac{181124887}{24477087500987092489469952},\qquad
\frac{\|M_6-\Pi_{\rm forests}M_6\|^2}{\|M_6\|^2}
\simeq 0.06995990406 .
```

The six coefficients in the [question’s order](AQuestionAboutAxes.md) are

```math
\begin{aligned}
&\frac{775211}{27632239893345101414400},\quad
\frac{537763}{71931545119184073523200},\quad
\frac{43457}{20140832633371540586496},\\
&\frac{1451}{2179743791490426470400},\quad
\frac{229}{2664131300710521241600},\quad
\frac{2221}{83920135972381419110400}.
\end{aligned}
```

A useful regression test for any extension of the graph routine is a Petersen graph with a disjoint metric circle. In the original normalization the Petersen graph has value $-78155392232087354080/81$. Adding the circle must multiply this by 196883, including when the first nontrivial reduction uses a pentagon. This checks that the scalar from contracting metrics survives that branch.
