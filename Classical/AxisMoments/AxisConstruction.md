# The two axis equations force the last commutator to vanish

*Classical argument for review, 11 December 2026. Conditional on transfer through eleven tensor slots.*

In Moonshine the coordinate functions of the Ising axes act by commuting matrices on the space of functions on the axes. We would like to construct matrices with the same properties in another algebra using only tensors of bounded order. Their joint eigenvalues would give actual points.

A direct check of commutativity uses twelve tensor slots. The obstruction occurs only in the last diagonal block. We show how to build that block from the preceding one, then force commutativity from the two quadratic axis equations. This reduces the requirement to **eleven slots**. A [further argument](TenSlots.md) gives a different sufficient condition using ten slots and three scalar comparisons. The [two cancellations](SixIndices.md) reduce those comparisons to one.

## Statement and inputs

Use the positive real primary space $P$, its symmetric cubic $f$ and the metric conventions of [the axis question](AQuestionAboutAxes.md). Work in an orthonormal basis, with primary multiplication matrices $(F_a)_{ij}=f_{ija}$. For a centered standard axis $x$ in the reference,

```math
(x,x)=n=\frac{47}{192},\qquad x*x=bx,\qquad b=\frac{23}{12}.
```

The greatest eigenvalue of $F_x$ is $b$ and the eigenspace is the line spanned by $x$. The three other eigenvalues are $-1/24,11/24,1/48$. See [GlobalGeometry, §5](../Notes/GlobalGeometry.md).

By **transfer through eleven slots** we mean real linear maps from the Monster-invariant tensors in $P^{\otimes k}$ into the corresponding tensor powers of a candidate primary space with positive real metric and symmetric cubic, for $0\le k\le11$. They preserve scalars, metric, primary cubic, permutations, contractions and joins of two tensors whenever the inputs and the result have at most eleven slots. A join contracts matching indices using the metric, allowing the empty matching for a tensor product. Joining several matching wires at once counts as one join. No symmetry group of the candidate is assumed. The existence of such maps is an open hypothesis.

**Claim.** Given transfer through eleven slots, the candidate has a finite probability measure on real points satisfying $(x,x)=n$ and $x*x=bx$. Its moments through degree ten are precisely the transfers of the moments of the uniform standard axis orbit.

### Which reference representations are needed?

Let $W$ be the real functions on the finite standard axis orbit with uniform probability inner product. Let $W_j$ be polynomials of degree at most $j$ on that orbit, $W_{-1}=0$. The degree-five selector in the axis question proves $W=W_5$. Write $L=W\ominus W_4$. We need two facts about the reference. First, $L$ is irreducible of dimension $49609712911192813665$ and occurs just once in $W$. Second, $P$ occurs once in $\operatorname{Sym}^2 L$.

Here are details of the character inputs. As in [the degree-four calculation](SchurCheck.md), identify the standard axis permutation representation with that on $M/2.B$ for the Monster. Use the [GAP character table library](https://www.math.rwth-aachen.de/homes/Thomas.Breuer/ctbllib/ctbltoc/data/M.html), file `ctomonst.tbl`. The nine dimensions of the constituents of $W$ are

```math
\begin{gathered}
1,\quad196883,\quad842609326,\quad18538750076,\quad36173193327999,\\
1109944460516150,\quad251098487132187500,\quad
47377503606648784400,\quad49609712911192813665 .
\end{gathered}
```

Each has one $2.B$-fixed line and the dimensions exhaust the orbit. Fix one axis and use the pair functions $p,r$ of [the axis question](AQuestionAboutAxes.md). The eight functions $1,p,p^2,p^3,p^4,r,pr,p^2r$ have degree at most four in the moving axis and are fixed by the stabilizer of the other. Their evaluations on the nine pair types have rank eight. Thus $W_4$ contains at least eight constituents by Frobenius reciprocity. The last constituent in the list is absent from all tensor powers through four. This proves the assertion about $L$.

Here is a short reproduction with ordinary GAP characters.

```gap
t:=CharacterTable("M");; h:=CharacterTable("2.B");;
irr:=Irr(t);; p:=First(irr,x->x[1]=196883);;
l:=First(irr,x->x[1]=49609712911192813665);;
f:=GetFusionMap(h,t);;
mult:=x->ScalarProduct(h,TrivialCharacter(h),ClassFunction(h,List(f,j->x[j])));;
List(Filtered(irr,x->mult(x)>0),x->[x[1],mult(x)]);
List([1..5],k->ScalarProduct(t,p^k,l));
sq:=PowerMap(t,2);;
ScalarProduct(t,ClassFunction(t,List([1..Length(l)],j->(l[j]^2+l[sq[j]])/2)),p);
pairs:=[[256,256],[32,256],[0,256],[13,13],[4,4],[8,0],[4,32],[6,6],[5,13]];;
RankMat(List(pairs,v->[1,v[1],v[1]^2,v[1]^3,v[1]^4,v[2],v[1]*v[2],v[1]^2*v[2]]));
```

The character averages and pair rank have also been checked in exact Python arithmetic on the same tables. The outputs after the constituent list are $[0,0,0,0,1]$, $1$ and $8$.

## 1. Coordinate multiplication on the reference

Embed the layer $W_j\ominus W_{j-1}$ isometrically and equivariantly in $P^{\otimes j}$. Evaluation of homogeneous polynomials followed by layer projection is onto, so use the isometry from the polar decomposition of its adjoint. The constant function is the unit in the zeroth layer. Regard these layer spaces as orthogonal summands of the direct sum of tensor powers. Every block operator is extended by zero on unused orthogonal complements.

For coordinate multiplication $X_i$ on $W=W_4\oplus L$ write

```math
X_i=\begin{pmatrix}
            B_i&A_i\\ A_i^*&Y_i
            \end{pmatrix}.
```

Each array of blocks, with the index $i$ free, is invariant. In particular $Y$ has eleven slots. Multiplication by a coordinate raises degree by at most one, and $X_i$ is self-adjoint. Thus $A_i$ goes into the fourth layer.

The map $(v_i)_i\mapsto\sum_i A_i v_i$ from $P\otimes L$ to $W_4$ is nonzero. Otherwise multiplication by coordinates would preserve $W_4$, contradicting $W_4\ne W$.

### Recovering the last block from the one before it

If $Y=0$ we will not need the following formula. Otherwise

```math
S_a:=\sum_{ij} f_{ija} A_i^*A_j=\lambda Y_a                    \tag{1}
```

with **nonzero** $\lambda$. Indeed each side defines an equivariant map from $P$ to the self-adjoint operators on $L$. On the left, symmetry in $i,j$ gives self-adjointness. Proportionality follows because $P$ occurs once in $\operatorname{Sym}^2 L$.

To prove nonvanishing, suppose the left side were zero. Multiplying functions on actual axes gives $\sum_{ij} f_{ija}X_iX_j=bX_a$. Its last diagonal block would then give

```math
\sum_{ij} f_{ija}Y_iY_j=bY_a .
```

Consequently every vector $(Y_i v)_i$ lies in the $b$-eigenspace of the compression of $\sum_j F_j\otimes X_j$ to $P\otimes L$. The full operator on $P\otimes W$ acts pointwise by $F_x$, and its greatest eigenvalue is $b$. Equality in the Rayleigh bound puts all these vectors in the full $b$-eigenspace. That space consists of the functions $x\mapsto x\,w(x)$ for $w\in W$. It is equivariantly isomorphic to $W$, since every $x$ is nonzero.

The nonzero equivariant map $v\mapsto(Y_i v)_i$ would supply a copy of $L$ entirely inside $P\otimes L$ in that eigenspace. But the unique radial copy of $L$ is $v\mapsto (X_i v)_i$, which has a nonzero $P\otimes W_4$ component because $A\ne0$. This contradiction proves (1).

## 2. Exactly which equations transfer?

Use the same letters for the transferred projectors and blocks. The projectors remain self-adjoint idempotents of the same ranks by multiplication and trace. The blocks remain supported on the corresponding images. The candidate operators $X_i$ on this direct sum are self-adjoint. Write

```math
C_{jk}=[X_j,X_k].
```

For any product of two blocks with both coordinate indices free, the output order is the sum of the two outside layer orders plus two. Thus all blocks of $C_{jk}$ are zero by transfer except possibly the last diagonal block. Use $C_{jk}$ for this remaining operator on $L$ as well.

We can also transfer

```math
\sum_i X_i^2=nI,\qquad
       \sum_{ij} f_{ija} X_iX_j=bX_a .                            \tag{2}
```

For the first identity join the intermediate layer and the coordinate simultaneously. In the second identity everything away from the last diagonal block transfers by the same bound used for commutators. The last diagonal block has two terms.

For $S_i=\sum_{pq} f_{ipq}A_p^*A_q$, first join $f$ to $A_q$ on $q$. The result has $5+4+2=11$ slots. Now join $A_p^*$ on both $p$ and the fourth-layer wires. Thus the expression for $S_i$ transfers, as does (1) when $Y\ne0$.

If $Y\ne0$, substitute $S_i/\lambda$ for the first factor of $\sum_{ij}f_{aij}Y_iY_j$. Build the expression

```math
\lambda^{-1}\sum_{p,q,j}\left(\sum_i f_{aij}f_{ipq}\right)
                          A_p^*(A_qY_j).
```

First $A_qY_j$ has $4+5+2=11$ slots. Apply the four-slot tensor in parentheses to $q,j$, replacing those slots by $a,p$. Finally join $A_p^*$ on both $p$ and the fourth layer. There are still only eleven slots. If $Y=0$ this term vanishes.

This proves (2) on the full candidate space without ever multiplying two last blocks with both coordinate indices open.

## 3. The commutator is forced to vanish

Take the commutator of both identities (2) with $X_k$ and read the upper-right block. Any commutator on the right is supported on the last diagonal block. In $[X_iX_j,X_k]=X_i C_{jk}+C_{ik}X_j$, only the first summand can contribute to the upper-right block. We obtain

```math
\sum_j A_j C_{jk}=0,\qquad
             \sum_{ij} f_{ija}A_i C_{jk}=0 .
```

Multiply the second equality by $A_a^*$ on the left and sum over $a$. Symmetry of $f$ and (1) give

```math
\sum_j Y_j C_{jk}=0 .
```

This equality is automatic if $Y=0$. Together these say $\sum_j X_j C_{jk}=0$. Taking adjoints gives $\sum_j C_{jk}X_j=0$ as well. Thus $\sum_j[X_j,[X_j,X_k]]=0$. Pairing with $X_k$ in the Hilbert–Schmidt inner product gives

```math
\sum_j\|[X_j,X_k]\|_{\mathrm{HS}}^2=0 .
```

Here self-adjointness of $X_j$ makes its commutator action self-adjoint on the space of matrices. All the operators commute. Everything in this step is ordinary matrix algebra on the candidate.

## 4. Recovering actual points

Joint diagonalization now gives a finite probability measure on real vectors, with masses the squared norms of the projections of the constant unit vector onto the joint eigenspaces. Both quadratic equations hold on its support by (2).

To see which moments agree, apply a word in the $X_i$ of length at most five to the constant vector, leaving the coordinate indices free. Each step transfers by joining on the intermediate layer. The output has at most five coordinate and five layer slots. Pair two such vectors. The scalar in the layer indices is precisely the moment tensor in the remaining coordinate indices by commutativity and self-adjointness. Thus the moments through degree ten agree under transfer.

For the candidate VOA with a compact real form, these points give genuine Ising vectors. The third moment is a multiple of the candidate cubic because the space of invariant cubics in the reference is one-dimensional and the transfer preserves its generator. The [cubic test](Pair.md) therefore gives a commuting pair. The [independent check](CommutatorAudit.md) includes a lower bound for the proportionality constant in (1).

The assumption on transfer is substantial. In particular a bound on the number of cubic vertices in a closed diagram does not directly bound the number of free indices in an intermediate tensor or establish these transfer maps. It would suffice to transport the specific layer projectors, blocks, products and moment tests used above.
