# Why proper subsets of five slots cannot isolate the top layer

**Classical calculation in the known Moonshine algebra.** The degree-five layer contains an irreducible $L$ of dimension $49609712911192813665$. Three much larger irreducibles have exactly the same support on every proper subset of the five tensor slots. This rules out recovery of $L$ by imposing the local pair, triple and quadruple conditions, even with arbitrary positive local tests. It also gives a lower bound of **ten cubic vertices** for a diagram formula for $M_{10}$.

The calculation concerns operators on the five tensor slots themselves. It places no such restriction on a test involving an extra coordinate wire as in [AxisConstruction](AxisConstruction.md).

## Character and degree-seven checks

Use the [GAP Character Table Library 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/), file `data/ctomonst.tbl`. The script [local_support.py](local_support.py) parses the arrays without executing GAP, computes integer class sizes, and compares all the primary character values and power maps through exponent 16 with [molien.py](molien.py). For $k\le7$ it averages over all permutations of $k$ letters. Each cycle of length $j$ contributes $\chi_P(g^j)$. The resulting symmetric characters agree on all 194 classes with the Newton recurrence. The invariant dimensions starting in degree zero are $1,0,1,1,2,2,6,6$.

I also reran [seventh.py](seventh.py). The Gram elimination gives five independent forests. Writing $R$ for $M_7$ minus its orthogonal projection onto their span, one obtains

```math
\|R\|^2=\frac{9830502351077}{1276509549073441297704651424006144},\qquad
\langle R,\text{forked hexagon}\rangle=\frac{6962842693575}{187166654464},\qquad
\langle R,\text{heptagon}\rangle=\frac{48739898855025}{748666617856}.
```

The invariant complement of the forests has dimension one. Thus either extra diagram $D$ suffices, and its coefficient in the formula for $M_7$ is $\|R\|^2/\langle R,D\rangle$. This verifies the step that avoids the norm of $D$. The run shares the earlier short-graph evaluator.

## Four indistinguishable supports

Write $R_1=P$ and use $R_2=F$, $R_3=A$, $R_4=U$ of dimensions

```math
196883,\quad 18538750076,\quad 1109944460516150,\quad 47377503606648784400
```

respectively. For each of these four choices $R_j$ occurs once in $P^{\otimes j}$, lies in $\operatorname{Sym}^jP$, and is absent at all lower orders. Also $R_{j+1}$ occurs in $R_j\otimes P$ for $1\le j<4$. The character calculation gives the following simultaneous multiplicities.

| $W$ by dimension | $P^{\otimes 0}$ through $P^{\otimes 4}$ | $P^{\otimes5}$ | $\operatorname{Sym}^5P$ | $U\otimes P$ | $2.B$-fixed lines |
|---|---|---|---|---|---|
| $49609712911192813665$ | all 0 | 1 | 1 | 1 | 1 |
| $60683762052057587326065$ | all 0 | 1 | 1 | 1 | 0 |
| $433528694560598978525184$ | all 0 | 1 | 1 | 1 | 0 |
| $1037605886984697481755304$ | all 0 | 1 | 1 | 1 | 0 |

Work over $\mathbb C$ with the invariant Hermitian form from the positive real model. Multiplicity one first forces $W\subset U\otimes P$ for each row. Iterating and using complete symmetry gives

```math
W\subset R_j\otimes P^{\otimes(5-j)}
```

on **every** subset of $j$ slots. Let $\Pi_V$ be the orthogonal projector onto a subrepresentation $V$. The partial trace of $\Pi_W/\dim W$ on any $j$ retained slots is supported on $R_j$, commutes with the group, and has trace one. Schur's lemma forces it to equal $\Pi_{R_j}/\dim R_j$, independently of the row.

Two consequences follow.

* A positive semidefinite sum of operators each acting on at most four slots cannot have kernel exactly $L$ on the symmetric fifth power. The terms may be indefinite or non-invariant. If the sum kills $L$, its normalized trace on each of the other three rows is zero as well. Positivity then puts all three rows in the kernel. This argument also works after compression to the symmetric fifth power.
* An equivariant operator on at most four slots acts on all these rows by the same scalar, because the relevant $R_j$ has multiplicity one in the full $j$-fold power. This property survives products, sums, slot permutations and spectral projections of self-adjoint elements of the resulting operator algebra.

The tenth axis moment with five inputs and five outputs distinguishes the first row from the others. Indeed it is the Gram operator of degree-five homogeneous evaluation on the orbit. The degree-five selector gives surjectivity for degree at most five. The first row has one copy in the orbit representation by Frobenius reciprocity and none at lower degrees, so homogeneous evaluation is nonzero there. It vanishes on the other three rows by the last column. Thus the common local conditions necessarily admit extra vectors.

## Trees cannot give the missing test

Consider any metric and cubic diagram with five inputs and five outputs. If a connected component has more inputs than outputs, the diagram factors through fewer than five primary wires by evaluating that component first. It therefore vanishes on all four rows. The same applies with inputs and outputs interchanged. If there are several components with external wires and each is balanced, the map is a product of proper-subset maps up to permutations, hence has a common scalar. Closed components simply supply scalars.

A connected ten-leaf diagram has $8+2g$ cubic vertices where $g$ is the number of independent cycles. The case with eight vertices is a tree. It has an edge cutting off a branch with three or four leaves. To find one, root at a leaf and descend to a smallest subtree with at least three leaves. Both children have at most two leaves. The following argument applies to **any** such branch, regardless of the rest of the diagram.

1. If the input and output counts differ by more than one, count the cut wire as one output on the larger-input side. A factorization through fewer than five wires again kills all four rows.
2. For two inputs and one output, the cut wire makes the branch an equivariant two-to-two operator. On $F$ it is a scalar identity. One external wire now passes straight through, so the remaining operator acts on at most four slots. The transpose handles one input and two outputs.
3. For two inputs and two outputs compress both pairs to $F$. This does not change matrix coefficients on any of the four rows. The branch belongs to $\operatorname{Hom}_M(F,F\otimes P)$, of dimension one by the same character computation. A nonzero element of this space is the family of compressions of $F_y\otimes I$ to $F$, with $F_y(v)=y*v$. Indeed on the symmetric square its compression is $(F_y\otimes I+I\otimes F_y)/2$. For a centered axis $y$ this is invertible since no two primary eigenvalues sum to zero. Its further compression to $F$ cannot vanish because $2\dim F>\dim\operatorname{Sym}^2P$. Thus the branch can be replaced, up to a scalar, by this one-slot action. The two compressing projectors drop against the exterior input and output vectors in $W$. The second slot passes through unchanged, leaving a proper-subset map.

Every full diagram is equivariant, so its matrix coefficients on each multiplicity-one row determine its scalar there. This proves the eight-vertex obstruction.

## A finite test at ten vertices

A connected diagram of cost ten has one cycle. Every tree hanging from the cycle must have only one or two leaves to escape the preceding argument. In the fully symmetric tensor the only possible words are therefore cyclic traces of the letters $x=F_y$ and $d=F_{y*y}$, weighted one and two. A five-cycle with all five letters $d$ reduces by the ordinary fifth trace on repeated inputs. At lengths six through ten the numbers of dihedral words are $3,4,4,1,1$ respectively.

There is a further reduction **modulo operators acting by a common scalar on the four rows**. The [mixed computation](local_words.py) uses the same graph values as [the block calculation](two_blocks.py). It obtains six independent relations among the thirteen words. Thus it suffices at cost ten to test the seven words

```
ddxxdxx     dxdxdxx     dxdxxxxx     dxxdxxxx
dxxxdxxx    dxxxxxxxx   xxxxxxxxxx
```

For reproducibility, start with the degree-seven diagrams symmetric on two blocks of sizes 3 and 4, and the degree-eight diagrams symmetric on blocks of sizes 2 and 6. Mark all possible subsets for the first block and group them under diagram automorphisms. The corresponding tensors are sums over each orbit of subsets. For any pair of diagrams sum the closed contractions over leaf matchings and subset colors carried by the matching. This gives the Gram entries multiplied by a common product of block factorials. As in the independent calculation, each cubic is scaled by $\sqrt3$.

Substitute $y*y$ for every marked leaf and $y$ for the others. A connected cycle with only singles and cherries after substitution contributes its word with coefficient the size of the subset orbit. In each degree all such surviving cycles have the same original number of vertices, so the cubic scale is common to them. Every other term acts by a common scalar, by the branch argument or the disconnected case. Append these thirteen image columns to the Gram matrix. Row elimination over integers, removing common factors, gives the following ranks.

| Block sizes | Tensors | Gram rank | Rank with images |
|---|---:|---:|---:|
| 3 and 4 | 55 | 40 | 45 |
| 2 and 6 | 125 | 82 | 88 |

The Gram nullspace consists of true tensor identities by positivity. Rows with zero Gram part supply their images after substitution. Together the images have rank six. The reduction is an upper bound on the space of tests, with no assertion that these seven words suffice to isolate $L$. Determining their scalars on the four rows is a concrete next test. The local impossibility and the eight-vertex lower bound above do not rely on this last computation.
