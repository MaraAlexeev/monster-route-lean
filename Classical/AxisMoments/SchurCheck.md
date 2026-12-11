# Positivity at degree four from two identities

This is a conditional proof for the centered axis Gram matrix through degree four. It allows the eight-slot moment to use products through lower orders. **No spanning assertion for skew operators on the fourth symmetric power is needed.** The [full operator proof](Fourth.md) supplies the required expression with ordered intermediate indices and uses fewer vertices. This alternative calculation isolates two identities that might also be useful at higher degrees.

## Assumptions and notation

Take the known real Moonshine primary space and a candidate with positive real metric. Assume equality of all closed metric and primary-cubic diagrams through 36 cubic vertices, including the dimension. Wires, permutations and symmetric projections cost zero. Thus an identity between expressions of cost at most 18 on each side transfers by taking the squared norm of the difference. A disconnected scalar diagram is the product of its connected factors.

Write $S_j=\operatorname{Sym}^j P$ with the tensor-product inner product, $V=\bigoplus_{j=0}^3 S_j$, $E=S_4$. In the reference use the uniform distribution on the centered axes and its Gram matrix

```math
G=\begin{pmatrix}H&B\\B^*&C\end{pmatrix},\qquad
G_{ij}=\mathbb E\left[x^{\otimes i}(x^{\otimes j})^*\right],
\qquad i,j=0,\ldots,4 .
```

Assume every reference-invariant block $S_j\to S_i$ with $i,j\le4$ and $\min(i,j)\le3$ is spanned by diagrams of cost at most 7. Call these the lower blocks. Assume that the reference block $C$ has an expression

```math
C=C_0+\sum_\nu D_\nu^*E_\nu ,
```

where $C_0$ costs at most 8 and each pair of factors maps $E$ into a common $S_i$ with $i\le3$, each of cost at most 7. It is enough for this equality to hold as a $4$-by-$4$ tensor. Symmetrizing with respect to adjoints makes the sum manifestly symmetric. The full eight-slot permutation identities, if needed, transfer from this expression at squared cost at most 28.

**Ordered auxiliary slots are allowed.** One may also factor through $P^{\otimes i}$, $i\le3$, without symmetrizing those slots. In that version require the same cost-seven spanning for maps between the auxiliary spaces used, and for maps to and from $E$. The symmetric spaces of lower order are corners of the ordered powers by the cost-zero symmetrizers. The proof below uses only the cost of these expansions.

## The reference spectral data

Define

```math
T=C-B^*H^\dagger B,\qquad
K(M)=\sum_i F_i M F_i,\qquad
Z=\operatorname{Sym}_4\left(\frac{K+7I/3}{54}\otimes I^{\otimes2}\right)\operatorname{Sym}_4 .
```

Here $F_i$ are primary multiplication matrices indexed by an orthonormal basis. The operator on the first pair acts on symmetric matrices, and $\operatorname{Sym}_4$ denotes orthogonal symmetrization. The cost of $Z$ is two. The [primary trace rules](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) give the eigenvalues $155/3,-7/3$ of $K$ outside the metric and primary channels. The two eigenspaces have dimensions $842609326$ and $18538750076$, respectively. Thus this operator kills the latter, denoted by $F$. Removing the metric and primary channels as well gives the small pair projector, with identical compression on the two new fourth-order types below.

For the eigenvalues one can contract the fourth trace against a symmetric matrix $M$ perpendicular to the metric and the slices. Indeed the kernel of $K^2$ is $\operatorname{tr}(F_i F_a F_b F_j)$ with output indices $i,j$ and input indices $a,b$. Thus $K^2(M)=(148/3)K(M)+(1085/9)M$. The roots are $155/3,-7/3$. The actions on the metric and the slices are $13858/3$ and $899$. Taking the trace of $K$ on symmetric matrices gives $(13858/3)\dim(P)/2$. This fixes the two remaining multiplicities. The character check identifies the two constituents of these dimensions.

The following data are verified in detail below. There are orthogonal projections $Q_Y,Q_U$ with ranks

```math
a=251098487132187500,\qquad b=47377503606648784400
```

such that in the reference

```math
T=sQ_Y+tQ_U,\qquad ZQ_U=0,\qquad Q_Y Z Q_Y=zQ_Y ,
```

with

```math
s=\frac{19}{2007508672434929664000},\qquad
t=\frac{1}{51151320973642007838720},\qquad
z=\frac{176}{513}.
```

There is no need for $Z$ to preserve the image of $Q_Y$.

## The two identities and their costs

In the reference $T^2-sT=t(t-s)Q_U$ and $TZT=s^2 z Q_Y$. Consequently

```math
\boxed{Z(T^2-sT)=0},\qquad
\boxed{T^2=tT+\frac{s-t}{sz}\,TZT}.
```

To transfer them, first choose a cost-seven expression for every lower block needed, including $H^\dagger$ and $H^\dagger B$. Whenever two such blocks multiply to a lower block, reexpress their product at cost seven by the spanning hypothesis. The product identity transfers at squared cost at most 28. The same argument works with one factor of cost eight, at squared cost at most 30. By successive multiplication within $V$ this transfers all polynomials in $H$, hence its reference spectral projections, positivity, rank and pseudoinverse. It also transfers $HH^\dagger B=B$. Trace agreement follows by closing the two index sets on each diagonal block.

The candidate $T$ therefore has the same form as $C$ above, with one more lower factorization for each block of $B^*H^\dagger B$. In a monomial in either boxed equation there are at most two occurrences of $T$ and at most one $Z$.

* If neither $T$ uses a lower factorization, the total cost is at most $8+8+2=18$.
* If one $T$ uses a factorization, cut it at its lower intermediate index. Each side of the cut has at most one cost-seven factor, one cost-eight factor and one $Z$, for at most 17. Both sides are lower blocks. Reexpress each at cost seven using a squared identity through 34 vertices, then join them at total cost 14.
* If both occurrences use factorizations, cut at both lower indices. The middle block costs at most $7+2+7=16$ and reexpresses at seven. Each outside block costs at most nine and also reexpresses at seven. Combine the middle with an outside block and reexpress again before the final join.

These are literal equalities in each algebra, so substitutions are allowed inside subsequent expressions. The expanded identities now transfer by squared norms at cost at most 36. Traces of $T$ and $T^2$ agree by direct closure, even without these reductions.

Self-adjointness of the candidate $T$ suffices to finish. If $Tv=\lambda v$ with $\lambda\notin\{0,s\}$, the first identity gives $Zv=0$. The second gives $\lambda^2=t\lambda$, so $\lambda=t$. Hence $T$ is positive semidefinite. Its two nonzero multiplicities agree with the reference by the two traces since $st(s-t)\ne0$. Block elimination by the shear with upper-right entry $-H^\dagger B$ gives the congruence

```math
\begin{pmatrix}I&0\\-B^*H^\dagger&I\end{pmatrix}
G
\begin{pmatrix}I&-H^\dagger B\\0&I\end{pmatrix}
=\begin{pmatrix}H&0\\0&T\end{pmatrix}.
```

This proves positivity and the reference rank **47,629,748,230,816,372,335** through degree four. This conclusion alone does not furnish a representing measure.

## Checking the reference data

Run `python3 -B schur_check.py` alongside [local_support.py](local_support.py), [independent_hexagon.py](independent_hexagon.py) and the file `data/ctomonst.tbl` from the [GAP Character Table Library 1.3.11](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/), placing that table in the working directory. The script checks the integer character averages, the nine orbit weights, and both the full kernels and their leading terms.

By the [Ising and 2A correspondence](https://www.math.k-state.edu/~gerald/papers/e7revision.pdf#page=30) the reference function space of the orbit is the permutation module for $M/2.B$. The nine irreducibles listed by the script each have a one-dimensional $2.B$-fixed space and their dimensions exhaust the orbit size. All nine have Frobenius–Schur indicator $+1$. The last three by dimension, $Y,U,L$, are absent through order three. Their multiplicities in $S_4$ are $2,1,0$ respectively. For the repeated value $p=4$, the possible $r$ values are 4 and 32. Their assignment is fixed by $\mathbb E[r]=16/3+1024 n\,(4371/196883)$, obtained by applying the sign to the isotropic second moment. The script checks all assignments. The six lower tests $1,p,p^2,r,p^3,pr$ are independent on the nine weighted pair types. They have degree at most three in the moving axis and are fixed by the first axis stabilizer. Since each orbit constituent has one stabilizer-fixed line, evaluation through degree three fills precisely the first six constituents.

Write $V_4:E\to\mathbb R^{\rm axes}$ for homogeneous fourth-order evaluation with uniform probability inner product on functions. Write $D$ for projection away from the six lower constituents. Then $R_4=DV_4$ satisfies $R_4^*R_4=T$. Its image lies in the single copies of $Y,U$ in the orbit. Also $U$ lies in $F$ on every pair of slots by the multiplicity-one calculation in [LocalSupport](LocalSupport.md). Thus $Z$ kills $U$. On the one copy of $Y$ selected by $R_4^*$ the **compression** of $Z$ is scalar. The ensuing calculations verify that both copies selected by $R_4^*$ are nonzero.

On the nine types use the [pair values and suborbit weights](HexagonReview.md), and let $\mathcal D$ remove the span of the six lower tests by weighted orthogonal projection. Apply this rowwise to invariant orbit kernels. Because the orbit representation is multiplicity-free, its invariant kernels commute with $D$, so this already projects on both sides. Set

```math
R=\mathcal D(p^4),\qquad S=\mathcal D\left(\frac7{27}(p^4+p^2r)\right).
```

These are the rows of $1024^4 R_4 R_4^*$ and $1024^4 R_4 Z R_4^*$. For the second formula, put $x,y$ equal to two centered axes, with $x$ fixed. The [primary axis spectrum](../Notes/GlobalGeometry.md#5-the-orbit-moments-now-follow) gives

```math
F_x^2=\frac7{512}\tau_x+\frac5{12}F_x+\frac{25}{4608}I+\frac{35}{3}x\otimes x ,
```

where $\tau_x$ is the sign associated to the uncentered axis. In fact the formula holds separately on each of its four primary multiplication eigenspaces. Now $\langle x^{\otimes2},K y^{\otimes2}\rangle=(y,F_x^2 y)$. Put $w=(x,y)=p/1024-1/192$. One has $(y,\tau_x y)=r/1024-1/192$ and $(y,F_x y)=(23/12)w$. In the kernel

```math
\frac{1024^4 w^2}{54}\left((y,F_x^2 y)+\frac73 w^2\right)
```

the terms of weighted degree four are precisely $(7/27)(p^4+p^2r)$, counting $r$ twice. Every remaining term is removed by $\mathcal D$.

Finally let $R_0,S_0$ denote the diagonal entries of these rows. Write $\langle R,S\rangle$ for the weighted row inner product. By transitivity these are the two operator traces and the Hilbert–Schmidt pairing, respectively, with the uniform probability convention for the kernels. The script gives $S_0>0$. Since $S$ vanishes on $U$, the scaled eigenvalues $\sigma=1024^4 s$ and $\theta=1024^4 t$ satisfy

```math
\sigma=\frac{\langle R,S\rangle}{S_0},\qquad
\theta=\frac{R_0-a\sigma}{b},\qquad
z=\frac{S_0}{a\sigma}.
```

They give the positive constants used above, with no choice between quadratic roots.
