# What can the consistency tests distinguish at weight six?

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

At weight six, products of two complicated operators enter a Gram matrix for the first time. We prove that for every positive real solution of the four ordered trace laws, the entire Gram matrix has the Moonshine spectrum. It is enough to compare maps between tensor powers with at most three factors on each side. A finite calculation finds 195 independent maps modulo a prime by composing small operations. A single additional diagram brings the count to 196, the required dimension. An algebraic argument extends the result to the tests at weights seven and eight.

## 1. The question and the answer

Suppose a commutative algebra $B$ of dimension 196,884 has a positive invariant real metric, unit $j=\omega/2$ of squared norm three and the [four ordered trace identities](Capacity.md). Write $P=j^\perp$, with symmetric cubic $f(x,y,z)=(xy,z)$ for $x,y,z\in P$. The other entries of multiplication are determined by the metric and the unit.

**Theorem.** Every such table passes the [recursive tests](Recursion.md) through weight eight. The Gram matrix is positive semidefinite through weight seven. We make no claim about its sign at weight eight, where the recursion no longer requires a sign check.

As a consequence, adjoining these tests to the four trace identities does not change the set of candidate tables. **Uniqueness remains open.** If the four laws alone were to force Moonshine, the tests would be redundant even in that case. We have no example of a second table satisfying all four laws.

This result is about the extent of a comparison with a known example. It uses the Monster in that example only. It gives no independent construction of the group.

## 2. Why three factors suffice

Use $a[m]=a_{1+m}$ for a weight-two mode lowering weight by $m$, and $T=\omega[-1]$. At grade $h$ start with the formal sum

$$
 \mathcal D_h=\bigoplus_{m=1}^h B\otimes V_{h-m}.
$$


Write $a[-m]u$ for a formal generator. Its pairing with $b[-n]v$ is the pairing of $u$ with

$$
 \left(b[-n]a[m]+[a[m-1],b[1-n]]
 +(ab)[m-n]+\binom m2\delta_{m,n}(a,b)I\right)v.
 \tag{1}
$$

All intermediate grades are strictly below $h$. The first five grades have [positive coordinate models](ThroughFive.md) inside finite direct sums of $\mathbb R,P,P^{\otimes2}$. Thus at $h=6$ the symbols themselves use at most three factors of $P$. The problem is to compare the **whole** matrix, including the part in which two zero modes act successively on weight five.

Two counts will matter. The number of free indices controls the size of the space of operators. The number of cubic tensors in a formula controls whether an identity can be copied to a proposed algebra. They need different bounds.

## 3. A comparison for three tensor factors

Let $P_*$ be the primary space in the compact real Moonshine example. For $0\le r,s\le3$ take the Monster-equivariant maps

$$
 P_*^{\otimes r}\longrightarrow P_*^{\otimes s},
 \qquad P_*^{\otimes0}=\mathbb R.
$$

Represent maps by diagrams made of copies of $f$ and contractions with the metric. Their cost is the number of copies of $f$. The cost of a sum is the maximum of the individual costs. Permutations, pairings and metric tensors have cost zero.

**Comparison lemma.** These spaces of maps admit a simultaneous injective linear realization on the corresponding powers of $P$ preserving identity, composition, transpose and trace. A diagram of cost at most eight with the indicated input and output sizes goes to the very same diagram evaluated on the proposed table. Free indices can be regrouped within these sizes.

**First bound.** The [closed contraction calculation](../Calculations/Extremal/Through16.md) extends the twelve-vertex argument of [the preceding paper](ThroughFive.md) to sixteen vertices. Short cycles reduce by the trace laws and their [fifth-order consequence](../AxisMoments/FifthFromRanks.md). At orders fourteen and sixteen there is one remaining class of girth six apiece. Compare the two reductions of overlapping pentagons. The equation has coefficient 54 in both cases. The [enumeration](../Calculations/Extremal/coverage.py) checks coverage as well as the two equations. Therefore the squared norm of any tensor expression of cost at most eight agrees in the two algebras. In particular all linear relations among these diagrams transfer in both directions.

**Second bound.** For $k=r+s$ the dimension in the reference example is the mean of $\chi^k$ over the Monster, where $\chi$ is the character of $P_*$. Indeed averaging projects onto the invariant tensors. We use the [ordinary character table](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html) only here. For $k=0,1$ the dimensions are $1,0$.

Call a diagram layered if, starting at the inputs, its vertices can be processed one or two at a time with at most three wires between stages. Contract paired inputs at the start and supply paired outputs at the end. Such a diagram is a composition through the stated powers, with each step costing at most two. The [rank calculation](../Calculations/Extremal/three_slots.py) uses the following finite selection of layered diagrams of total cost at most six.

| Free indices | Number tested | Rank modulo 1,000,003 | Rank with stars | Reference dimension |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 | 1 |
| 3 | 1 | 1 | 1 | 1 |
| 4 | 6 | 6 | 6 | 6 |
| 5 | 37 | 26 | 26 | 26 |
| 6 | 331 | 195 | 196 | 196 |

At six indices, add the six permutations of the four-vertex star

$$
 f(F_{x_1}y_{\sigma(1)},F_{x_2}y_{\sigma(2)},F_{x_3}y_{\sigma(3)}),
 \qquad (F_x y,z)=f(x,y,z).
$$

One new independent column suffices. The script evaluates the Gram matrix by closing pairs of diagrams. A nonzero minor modulo the prime gives a lower bound over the rationals, and the character gives the upper bound over the reals. We make no characteristic-zero upper-bound claim from rank 195. For five and six free indices the only splits are $2+3$ and $3+3$ up to transpose. At four the selected diagrams also work for $1+3$. At smaller sizes the metric and the cubic suffice.

**Composition.** Every reference map now has an expression of cost at most six. Use one such expression to define its copy. The first bound proves independence of choices and covers all diagrams of cost at most eight. To multiply by a layered diagram, append one layer to a reduced expression. The cost is at most $6+2$. Replace this product by its reference expression of cost at most six, an equality which transfers by the first bound. Repeat. This works from either side. The one remaining case is the product of two stars, costing $4+4$. Bilinearity finishes the proof.

Transposition and changing the grouping of free indices in a reduced expression do not increase cost. Closing the expression gives the trace. This proves the lemma. The same construction works on direct sums, entry by entry, and on orthogonal summands by using their ambient projectors. In particular one must reduce the ambient map **before** regrouping indices.

**Consequence.** A self-adjoint equivariant block matrix and its copy have identical spectra, with multiplicities. All traces of powers agree, including the zeroth. Polynomial interpolation therefore copies square roots of positive semidefinite operators and projections onto their images. The rank of a rectangular map is read from its product with its transpose. No group action on the candidate has been assumed.

## 4. The entire sixth Gram matrix

Use the explicit models in [the weight-five paper, §§3–6](ThroughFive.md). All the single-mode tensors through grade five are copies under the comparison lemma. Indeed, prior to projecting the two ends their costs are at most one, except for the primary zero mode between two copies of the final skew summand $N$, of cost three. Each end costs at most two. Even the latter map has total cost at most seven, with the operator's own argument included as a free index. The unit direction and Virasoro coefficients are numerical.

In (1) consider the terms containing two operators. In each, move the left operator across the inner product by adjunction. This pairs two single-mode outputs of equal weight. On either side the inputs now consist of one element of $B$ and a state of grade at most five. Hence these are maps out of at most three factors, paired over at most two. Compose using the lemma. In the crossed term the two $B$ arguments are on the opposite sides from where they started. Regroup them after composition. This is why we needed a comparison preserving more than spectra of individual operators.

For the term $(ab)[m-n]$ first express the single-mode tensor in at most six vertices. Split the operator argument using multiplication, costing at most one more vertex, and regroup the free indices. The scalar term is immediate. This proves that the **whole** matrix is copied, even for $m=n=1$. Its spectrum agrees with Moonshine and it is positive semidefinite.

Define two candidate spans in the full Gram quotient by

$$
 S_h=TV_{h-1}+B[-2]V_{h-2},\qquad
 R_h=TV_{h-1}+B[-3]V_{h-3}.
$$

In the reference theory $R_h=V_h$ for $h\ge5$ by [the spanning formula](FourModes.md), and $S_h=V_h$ by $[T,a[-2]]=a[-3]$. Restricting the sixth matrix to the symbols for either span uses only inclusion of the conformal vector and coordinate maps. Both restrictions therefore have the full rank also for our proposed table. Positivity gives $S_6=R_6=V_6$.

Let $H$ denote the matrix of (1) on the Euclidean symbol space. Identify $V_6$ isometrically with the image of $H^{1/2}$ by sending a symbol to its image under that operator. Thus the creation maps **into** grade six, and their adjoints, are copied on ambient spaces of at most three factors. This assertion does not insert an extra free operator index on a general grade-six state.

## 5. Two purely algebraic steps

The next two facts concern any successful prefix through $h-1\ge4$. They use the full Gram quotient at $h$, even if its signature is unknown. They are useful because the span test and the zero-mode prescriptions in [the recursion](Recursion.md) have different logical roles.

**Zero modes.** On symbols for $S_h$ write $S$ for their evaluation and $R_a$ for the prescribed action of $a[0]$ on them. Thus

$$
\begin{aligned}
 R_a(Tu)&=T a[0]u+a[-1]u,\\
 R_a(b[-2]v)&=b[-2]a[0]v+[a[-1],b[-1]]v+(ab)[-2]v.
\end{aligned}
$$

Here the left sides denote formal inputs. The [zero-mode calculation](../Calculations/Extremal/Automatic.md) proves $R_\omega=hS$ and $S^*R_a=R_a^*S$. Its essential step is to establish the adjacent relation with indices $(0,-1)$ on the last **previous** grade by testing against its spanning derivatives and products. The [three resulting pairings](../Calculations/Extremal/SmallSpan.md) use no new zero mode. If $S$ is onto, the displayed adjoint identity implies $R_a(\ker S)=0$ by nondegeneracy. Thus the zero modes descend and are self-adjoint. This completes the weight-six step.

**Passing one span to the next.** The [triangle calculation](../Calculations/Extremal/Triangle.md) proves, before any new zero mode is defined, translation $[T,b[-s]]=(s-1)b[-s-1]$ for $s\ge1$ and the adjacent commutator relation with indices $(-1,-3)$ into the new grade. The latter follows by taking three differences of the operator Jacobi identity. After cancellation all positive modes kill the error. Their adjoint images span by the definition of the full quotient.

It follows that

$$
 R_{h-1}=V_{h-1}\quad\Longrightarrow\quad S_h=V_h .
$$

Indeed all terms $b[-m]v$ with $m\ge2$ lie in $S_h$ by translation, starting with $m=2$. For $a[-1]u$, write $u$ using the assumed span. The derivative term works because $[T,a[-1]]=0$. For the other term use

$$
 a[-1]b[-3]v=b[-3]a[-1]v+[a[-2],b[-2]]v+(ab)[-4]v.
$$

Every summand belongs to $S_h$. This proves $S_7=V_7$.

## 6. Why we get one further step

At seven, restrict the Gram matrix to the symbols for **both** spans together,

$$
 TV_6,\qquad B[-2]V_5,\qquad B[-3]V_4.
$$

All three domains still fit the comparison lemma. For derivative pairings use

$$
 (Tu,Tv)=12(u,v)+(L_1u,L_1v),\qquad
 [L_1,b[-n]]=(n+1)b[1-n]\quad(n=2,3).
$$

These follow from the mixed identities, including the conformal input. They use the copied creation and lowering maps of §4. For $m,n=2,3$ in (1), the forward shifted product pairs two outputs in grade six. The other products have intermediate grades $7-m-n$ and $8-m-n$, both at most four. Regroup their indices as in §4. The single product term touches only grades four and five. Thus this restriction is copied from the reference example.

The restriction to $S_7$ is positive semidefinite. Since $S_7$ already spans the full nondegenerate quotient, this proves positivity there. The ranks for $S_7$ and $R_7$ coincide by comparison with Moonshine, so $R_7$ also spans. Apply §5 again. The zero modes at seven descend, $S_8$ spans, and the zero modes at eight descend. This proves the theorem.

**Where the argument stops.** The reconstruction criterion [omits sign checks above six](Positivity.md) when testing the entire infinite sequence. A successful finite prefix gives no infinite extension. In particular we have not proved positivity at eight. To continue the same proof we would need $R_8=V_8$. Already $B[-2]V_6$ can require four input factors. The preceding implication produces $S_8$, and substituting it for $R_8$ would be unjustified.

## 7. Reproduction and review

Use the [calculation guide](../Calculations/Extremal/README.md) for the contraction enumeration, character input and rank calculation. Two separate checks test the algebraic manipulations on [free words](../Calculations/Extremal/check_words.py) and the [index shifts](../Calculations/Extremal/triangle.py). Finite tests of the latter formulas supplement their general proofs. The highest priority for review is the change of grouping in §4 and the use of the **previous** spanning statement in §5. Checking only a positive submatrix without proving that its symbols span would leave room for additional states of either sign.
