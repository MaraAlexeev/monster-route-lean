# The six-commutator case

**Proposed theorem.** Under the [three tensor identities and positive primary multiplication assumptions](OneDirection.md#the-hypotheses), at order five either all the $X_a$ commute or there is a single $a$ for which at least seven of the commutators $[X_a,X_b]$ are linearly independent.

There is no family under these hypotheses with a nonzero commutator span of dimension at most six. The same conclusion applies when the total dimension is unknown but each fixed $a$ produces at most six.

## 1. Why exactly seven variables?

Take any irreducible noncommuting block. It exists if commutation fails, since all the operators are self-adjoint. On this block put
$$
 k=\max_a\dim\operatorname{span}_b\{[X_a,X_b]\},\qquad
 d=\operatorname{codim}\{a:X_a\text{ acts by a scalar}\}.
$$
Restricting to a block cannot increase $k$. The [commutator estimate](Weights.md) gives $d\le\max(k+1,2k-5)$, and the [moment estimate](OneMore.md) gives $d\ge7$. Thus $k\le6$ forces $k=6$ and $d=7$.

In these seven active coordinates let $K$ be the space of leading quadrics of all zero brackets of degree at most two. A zero bracket is a polynomial identity in the [truncated moment calculation](Moments.md). The leading quadric retains only the terms of degree two. Write $h$ for the codimension of their common zero set over $\mathbb C$ in affine seven-space, also called the height of the ideal. Independent equations can share components, so the number of equations and their height can differ.

The [rank estimate](OneMore.md#1-initial-reduction-and-a-rank-test) gives $\dim K\ge7$. We rule out each possible geometry.

## 2. When the equations impose few independent conditions

For $h\le3$ a common projective component has dimension at least three. [The new geometric argument](HeightThree.md) shows that its span, together with its complex conjugate, must come from a real space of dimension five or six.

In either case the derivative of the square equation, projected to this space, is a fixed matrix times an affine scalar. The multiplication equations supply a nonzero affine weight that makes its averaged trace zero. But the spectral data give a strictly negative upper bound for that same trace. The contradiction excludes even components with multiplicities, since the span argument only needs the underlying set of points.

## 3. When the equations impose more conditions

For $h\ge5$, use the [finite algebra calculation](OneMore.md#4-a-complete-intersection-to-extend-the-functional). We have polynomial moments through degree eleven.

| Height | Chosen equations | Dimension of the initial quotient | Last graded degree |
|---|---|---:|---:|
| At least six | Six quadrics and one cubic | $2^6\cdot3=192$ | $6+2=8$ |
| Five | Five quadrics and two cubics | $2^5\cdot3^2=288$ | $5+4=9$ |

In the second row an additional independent quadric has nonzero leading class. All its products have zero moment since $2+9=11$. The perfect pairing on the graded complete intersection shows that quotienting by this quadric kills the last layer. In either case representatives of degree eight suffice. The remaining cubics can be imposed since $3+8=11$.

This gives a functional supported on at most 288 real axes. The interpolation proof applies since
$$
 288(11/35)^5=46382688/52521875<1.
$$
The operators would commute.

The [height-four calculation](HeightFour.md) also excludes four. Its key step is to weight the polynomial average by the square of one affine function. If the original average fails to descend to a combination of point evaluations, the equations supply such a function for which the new average is nonzero and confined to at most three variables. In three variables there are enough moments to recover a common eigenvector. This contradicts irreducibility of the noncommuting block.

All heights have been excluded. This proves the theorem.

## 4. What changed

The [determinant argument](Determinant.md) would need moments through degree fifteen to descend through the seven-rowed minors. Only eleven are available. The new proof changes the question. It examines the linear spaces containing common zeros at infinity, then uses a weighted trace inequality requiring moments only through degree six. The smaller degree cost is specific to this part of the proof.

This is still a conditional result. A proof forcing a sign change would have to show that the original table supplies a suitable family of coordinate matrices. The natural [order-two attempt](PairFailure.md) has no joint eigenvector even in the known Moonshine example.
