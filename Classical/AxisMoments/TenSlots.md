# Recovering the axes with three extra scalar checks

[Overview](README.md) · [Eleven-index construction](AxisConstruction.md) · [Quadratic test](Quadratic.md)

**AI-generated conditional argument for review, 11 December 2026.** The earlier construction used an assumption about transferring invariant tensors with up to eleven free indices. Here we can use ten free indices and three additional scalar comparisons. Neither the ten-index transfer nor the three comparisons have been obtained from the currently available diagram calculations.

**Update, 12 December.** [Two cancellations](SixIndices.md) eliminate the second and third comparisons in the proof below. Only the first comparison and ten-index transfer are needed. The original derivation is retained to show where the extra terms entered.

## Why these three numbers

If coordinate multiplication on a finite set of points is represented by symmetric matrices, those matrices commute. Conversely, commuting real symmetric matrices admit a common eigenbasis. Reading off their eigenvalues gives points.

The [earlier construction](AxisConstruction.md) represents functions on the known Moonshine axes by polynomials through degree five. Split that space as $W\oplus L$, where $W$ is spanned through degree four and $L$ is the last orthogonal layer. A matrix with one coordinate index mapping $L$ to itself has $5+1+5=11$ indices. We can construct it directly on the candidate. Instead of comparing all its products with the reference, we test three numbers.

Write $f$ for the primary multiplication tensor, $n=47/192$, $b=23/12$. In the reference, use the coordinate operators

```math
X_i=\begin{pmatrix} B_i&A_i\\A_i^t&Y_i \end{pmatrix}.
```

Here $B_i,Y_i$ are symmetric. Put

```math
S_a=\sum_{ij} f_{aij}A_i^t A_j,\qquad
Z_a=\sum_k A_k^t B_a A_k,\qquad T=\sum_k A_k^t A_k.
```

In the reference, $T=\alpha I_L$ with $\alpha>0$ and $S_a=cY_a$, $Z_a=tY_a$ for constants $c\ne0,t$. Indeed $L$ is irreducible and the primary representation occurs just once in its symmetric square. The [last-layer computation](CommutatorAudit.md) shows $Y$ is nonzero, $\alpha=15/128$ and $c>0$. These constants can be defined by the reference inner products with $Y$ divided by its squared norm for $c,t$.

Copy $B_i,A_i$ and the layer projectors by the [transfer rule](AxisConstruction.md#statement-and-inputs) with the limit changed to ten. **Define** $Y_a=S_a/c$ on the candidate. Set

```math
C_{jk}=[X_j,X_k],\quad
H=\sum_i X_i^2-nI,\qquad
D_a=\sum_{ij} f_{aij}X_iX_j-bX_a .
```

The following three real scalars are zero in the reference. Assume they vanish in the candidate as well. The subscript $WL$ means the block from $L$ to $W$.

```math
\begin{aligned}
&\sum_{j,k}\|(C_{jk})_{WL}\|_{\rm HS}^2,\\
&\sum_a\|Z_a-tY_a\|_{\rm HS}^2,\\
&\sum_a\operatorname{tr}\big((D_a)_{LL}Y_a\big).
\end{aligned} \tag{1}
```

The last test is a single pairing. We will deduce that every $D_a$ is zero.

## What ten indices already provide

All lower projectors and the top projector transfer with their ranks. The $B_i$ use at most nine indices and the $A_i$ at most ten. Write $G_{ip}=A_iA_p^t$, which has at most ten free indices when formed by joining on the entire $L$ layer.

* $T=\alpha I_L$ transfers by joining on the lower layer and the coordinate simultaneously. The $WW$ commutators vanish by products of two $B$ blocks and the $G$ blocks, leaving at most ten indices. The first scalar check and transposition then make $C_{jk}$ supported on $L$.
* The $WW$ blocks of $H,D_a$ vanish by the same products followed by contraction. For the $WL$ blocks, terms in $B_iA_j$ with the coordinates contracted can be formed by first joining $f$ to $B_i$ or by directly identifying the two coordinates for $H$. The terms involving $A_iY_j$ use

```math
c\sum_{ij}f_{aij} A_iY_j
=\sum_{ipq}\left(\sum_j f_{aij} f_{jpq}\right)G_{ip}A_q.
```

  Replace the two coordinate indices $i,p$ on $G$ by $a,q$ using the four-index tensor in parentheses. Then join on $q$ and the intervening layer. For the radial term use $c\sum_i A_iY_i=\sum_{ipq}f_{ipq}G_{ip}A_q$. These expressions stay within ten. Thus $H,D_a$ are supported on $L$.
* For the last block of $H$, $\sum_i Y_i^2$ transfers. Indeed

```math
c^2\sum_iY_i^2
=\sum_{pqrs}\left(\sum_i f_{ipq}f_{irs}\right)A_p^t G_{qr} A_s .
```

  Replace $q,r$ by $p,s$ on $G$, then join $A_p^t$ on $p$ and the lower layer together. This leaves at most $5+4+1=10$ indices. Joining $A_s$ finishes the calculation. Consequently $H=0$.

The two displays above expand the candidate definition of $Y$ before applying transfer. No eleven-index identity was used.

## Why the last equation follows from one pairing

Work entirely on the candidate. Denote the possibly nonzero last blocks of $D_a,C_{jk}$ by the same letters. Take the $WL$ blocks of $[H,X_k]=0$ and $[D_a,X_k]$. This gives

```math
\sum_j A_j C_{jk}=0,\qquad
-A_kD_a=\sum_{ij}f_{aij}A_i C_{jk}.
```

Multiply the second identity on the left by $A_a^t$ and sum over $a$. Since $S_j=cY_j$,

```math
-\sum_a A_a^t A_k D_a=c\sum_jY_j C_{jk}.
```

Take the trace after multiplying by $Y_k$ on the left and sum over $k$. On the right, $\sum_j A_j C_{jk}=0$ permits replacing $Y_kY_j$ by the last block of $X_kX_j$. Antisymmetry in $j,k$ and skew symmetry of $C_{jk}$ turn this into $(c/2)\sum_{jk}\|C_{jk}\|_{\rm HS}^2$.

On the left, the mixed commutation identity, transposed and multiplied by $A_k$, gives

```math
\sum_k Y_k A_a^t A_k=Y_a T+A_a^t\sum_k B_k A_k-Z_a .
```

The middle term drops out after taking the traces against $D_a$ and summing. Indeed $\sum_a[X_a,D_a]=0$ by symmetry of $f$ and cyclic relabeling, whose $WL$ block gives $\sum_a A_a D_a=0$. Its transpose supplies the needed cancellation. Hence

```math
\frac{c}{2}\sum_{jk}\|C_{jk}\|_{\rm HS}^2
=(t-\alpha)\sum_a\operatorname{tr}(D_aY_a)=0
```

by the second and third checks. All coordinate matrices commute. Consequently $[D_a,X_k]=0$ and $A_kD_a=0$ for every $k$. Now $T=\alpha I$ with $\alpha>0$ implies $D_a=0$.

The joint eigenvalues therefore solve the two axis equations. For the unit constant vector, squared projection onto the joint eigenspaces gives nonnegative weights. The first coordinate images of the constant lie in the lower layers and transfer directly, so their Gram matrix is $(n/d)I$. This is the distribution needed for [the quadratic test](Quadratic.md).

## How to test the remaining cost

In a scalar trace word, replace $Y$ by $S/c$ and pair adjacent $A_i A_j^t$ into $G_{ij}$. All three scalars in (1) can be written just with $B,G,f$. Suppose compatible reference formulas for the $B,G$ blocks, including their projections, cost at most $u,v$ cubic vertices respectively. Then upper bounds for the three scalar costs are

| Check | Cost at most |
|---|---|
| Mixed commutator | $\max(2u+v,u+2v+1,3v+2)$ |
| Proportionality of $Z$ | $\max(2u+2v,u+2v+1,2v+2)$ |
| Pairing with $D$ | $\max(3v+4,2v+2)$ |

For instance the last check uses the trace of $S_aY_a-bY_a^2$ and a contraction of three $Y$ blocks with $f$. The first two traces use two $G$ blocks, and the last uses three $G$ blocks and four copies of $f$. For the middle check, the squared $Z$ term uses two $G$ and two $B$ blocks.

At hypothetical costs $u=9,v=10$, the three bounds are 32, 38 and 34. This arithmetic gives no formulas of those costs. In particular the middle bound exceeds the 36 vertices of the proposed genus-19 comparison. Even agreement on those scalars would leave the lower transfer work. The [local obstruction](LocalSupport.md) explains why the fifth layer is hard to construct.

[Licenses](../../LICENSING.md)
