# Reading current traces with weight-two insertions

**Proposed result.** For every $g\ge14$, the 71 rational functions
$$
 B_g(V)=[q_1^2\cdots q_g^2]Z_{V,g}
$$
of the standard charge-24 holomorphic VOAs are linearly independent. Thus the [free-points genus-14 calculation](../free-points/Free.md) can be matched using only one weight in every handle. This strengthens the simpler [open-chain argument](Global.md#independence-at-weight-two-alone). It does not assert optimality or completeness of the 71 functions.

## A single handle starts and closes a trace

Use the [normalized invariant pairing and independent positions](https://arxiv.org/pdf/2605.26972#page=17) on the sphere. Write $U=V_1$, $W=V_2$, $\partial=L_{-1}$, and $M_a=a_{(1)}|_U$ for $a\in W$. The following operation on rational functions produces
$$
 \operatorname{Tr}_{U}(M_{a_1}\cdots M_{a_l}),\qquad l\ge1,
$$
from the $l$ fields of the $a_i$ and just one extra weight-two handle. The other ends of the $a_i$ may be paired however desired. We argue separately for each fixed set of labels before the dual sums.

First isolate the scalar sphere cluster. Translate its center to a finite point and multiply all its local positions by $\varepsilon$. Take the coefficient of $\varepsilon^{-2(l+2)}$. Each incoming weight is two, so the combined output has weight zero and hence is a multiple of the vacuum. Its scalar is exactly the vacuum correlation of the cluster with the original local positions. For example, expand the product on the vacuum around the common center in a radial order. Simultaneous scaling multiplies the weight-$h$ output by $\varepsilon^{h-2(l+2)}$. Inserting the resulting series at the center with the other fields outside uses ordinary associativity. This argument works with arbitrary exterior labels. In particular multiple disjoint clusters can be isolated in succession while the original inverse metrics continue to couple their labels.

Denote the extra pair positions by $z,y$ and set $F=Y(a_1,z_1)\cdots Y(a_l,z_l)$. For a weight-two label $b$ on the first end take the coefficient of $z^{-3}$ at infinity. By invariant-form adjunction this replaces the left vacuum by $L_1 b$, since
$$
 (\mathbf1,Y(b,z)X)=(e^{z^{-1}\partial}(z^{-4}b+z^{-3}L_1b), X).
$$
Here $L_1 V_1=0$. The inverse metric of $W$ on $\partial U$ is $\tfrac12\sum_i\partial u_i\otimes\partial u^i$, where $u_i,u^i$ are dual for the invariant form on $U$. Its other summand is killed by $L_1$. Since $L_1\partial u_i=2u_i$, the selected coefficient is
$$
 \frac{d}{dy}H(y),\qquad
 H(y)=\sum_i (u_i,FY(u^i,y)\mathbf1).
$$

The additive constant needs care. Reorder the current to the left of $F$ to expand at $y=\infty$. A term of $F\mathbf1$ in weight $h$ contributes a power $y^{-h}$ to the weight-one output, so $H(\infty)=(\dim U)(\mathbf1,F\mathbf1)$. Recover the rational primitive with zero value at infinity, namely $H(y)-H(\infty)$. Now put $y=0$ and take the coefficient of $\prod_j z_j^{-2}$ in the nested expansion with $|z_1|>\cdots>|z_l|>0$. The subtracted term contributes zero because the rightmost zero mode kills the vacuum. What remains is precisely the trace. No knowledge of $\dim U$ or of the discarded term is needed in this operation.

**Control.** For an empty word the subtraction kills the desired dimension as well. For example the derivative of the current two-point function with one current at infinity is zero. The nonempty word is essential.

## One trace evaluates a prism

Use the current form $B$ defined by $u_{(1)}v=B(u,v)\mathbf1$, the negative of the normalized invariant form on $U$. Let $S$ swap the factors of $U^{\otimes2}$, $H$ be the operator $x\otimes u\mapsto B(x,u)\Omega$ for the inverse tensor $\Omega$ of $B$, and $K=\sum_j\operatorname{ad}(c_j)\otimes\operatorname{ad}(c^j)$ for dual bases for $B$. We use $H$ in this section only for the indicated operator.

By skew symmetry, $M_a x=x_{(1)}a$ since the prospective correction is a derivative of a scalar. Adjunction gives $B(M_a x,y)=(a,x_{(-1)}y)$. Thus two such entries paired over the weight-two handle give
$$
 (x_{(-1)}y,v_{(-1)}u)
 = B([x,v],[u,y])+B(x,v)B(y,u)+B(x,u)B(y,v).
$$
Indeed commute $x_{(1)}$ through $v_{(-1)}$ after moving the first current by adjunction. The commutator is $[x,v]_{(0)}+B(x,v)I$.

For $m\ge2$ take the single trace of the word
$$
 M_{a_1}\cdots M_{a_{m-1}} M_{a_m}
 M_{a^{m-1}}\cdots M_{a^1} M_{a^m},
$$
summed over the $m$ dual pairs in $W$. Its cost including the extra handle is $m+1$. The answer is
$$
 U_m=\operatorname{Tr}_{U^{\otimes2}}
       (S+H+KS)^{m-1}(I+S-KS).
$$
To verify the order, follow a matrix entry from input to output, reading the applied word right to left. One strand traverses indices $1,\ldots,m-1$ and a return strand $m-1,\ldots,1$. At each index the two entries take $x\to y$ and $v\to u$, respectively. Viewed from $(x,u)$ to $(y,v)$ the preceding formula gives $KS+S+H$. At the two ends, the entries indexed by $m$ take $u\to x$ and $y\to v$. Pairing them gives $I+S-KS$, since the bracket term is now $B([u,y],[v,x])$. This last kernel is symmetric, so closing the contraction gives the displayed trace. Drawing two independent traces instead would cost an extra handle.

## Numerical formula

Write $t=\dim U$ and $\lambda=t/12-2$. For a nonabelian entry each simple factor has adjoint Casimir $\lambda$ in the current metric by the [dimension relation](https://arxiv.org/pdf/2005.12248#page=6). Write $P_j=\operatorname{Tr}K^j$ on the full square. We use
$$
 P_0=t^2,\qquad P_1=0,\qquad P_2=t\lambda^2,\qquad P_3=-t\lambda^3/4.
$$
For the last two identities use that the adjoint trace pairing is $\lambda B$ and the trace on three adjoint operators is $\lambda B([x,y],z)/2$ by transposition. The contraction of the two bracket tensors is $-t\lambda$ by skew adjointness. The [independent Weyl computation](GenusReferee.md) gives the higher $P_j$.

The swap commutes with $K$. On $\Omega$, $K$ acts by $-\lambda$ and $H$ by $t$. On the alternating square, $K$ acts by $-\lambda/2$ on a $t$-dimensional space and zero elsewhere. Indeed for $b(x\otimes y)=[x,y]$, the Jacobi identity gives $b^*b=K(I-S)$ by the four-current pairing, and $bb^*=-\lambda I$ by the adjoint trace pairing. For the abelian Leech entry all eigenvalues of $K$ vanish and the same formulas apply with $\lambda=0$. For Moonshine simply take $U_m=0$.

Starting with $(1+K)^{m-1}(2-K)$ everywhere and correcting on the metric line and alternating square gives
$$
\begin{aligned}
 U_m={}&\sum_{j=0}^{m-1}\binom{m-1}{j}(2P_j-P_{j+1})\\
 &+(2+\lambda)\big((1+t-\lambda)^{m-1}-(1-\lambda)^{m-1}\big)\\
 &+t(1-\lambda/2)^{m-1}\big(-2-(1+(-1)^{m-1})\lambda/2\big)\\
 &-2\big(t(t-1)/2-t\big).
\end{aligned}
$$
The alternating square contributes $(-1)^{m-1}K(1+K)^{m-1}$ before subtracting the starting polynomial. At $m=2$ and $t=24$ the formula gives $2t(t+1)/2+2t=t^2+3t$ on the abelian example, consistent with the direct symmetric projection.

## A reproducible rank certificate

Set $g=14$. Use zero, one or two prisms with $2\le m\le13$, allowing repeats. When their combined cost is at most $g$, use the remaining $r$ handles for a [fourth-pole cycle](Global.md#a-fourth-pole-sees-currents-even-when-every-handle-has-weight-two) of length $j$ and $r-j$ singletons, for each $1\le j\le r$. This multiplies the prism product by
$$
 \big(196884+(3^j-1)t\big)(196884+2t)^{r-j}.
$$
If $r=0$ keep the prism product itself. Each entire product is one **linear** operation on $B_g$, by taking disjoint clusters of the same sphere.

The [exact calculation](check_anchor.py) generates 156 rows and 71 columns in the order Moonshine, then the 70 positive entries of [the audited list](GenusReferee.md). It takes the first linearly independent rows in script order modulo $1\,000\,000\,007$ and forms a square submatrix. Its determinant is $776\,340\,561$ in that field, and $46\,300$ modulo $65\,537$. Run from the project root with Python 3.9 or newer.

    python3 -B Classical/WeightTwo/double-top/check_anchor.py

Thus already the all-weight-two functions are independent at genus 14. Additional singleton closures scale each column by a nonzero scalar, giving independence at higher genus. The analogous 123 rows in genus 13 have rank 56 modulo the first prime. This is a control on the tested set, with no claim of minimality.

The upper bound on the span sought in [Global.md](Global.md) remains open. The calculation proves a lower bound on that span.

**Independent computation.** Adding the option --compare to the command above reproduces all $156\cdot71=11\,076$ rational entries using [the separate joint eigenvalue calculation](check_word.py). They agree exactly. The numerical agreement checks the representation and arithmetic steps. The trace extraction still requires the argument at the start of this note.

**A consequence without losing any handles in the final comparison.** Suppose $V_1=0$ and $B_g(V)$ belongs to the standard span at $g\ge16$. Close $g-16$ singleton handles, then combine the last two auxiliary handles to multiply the remaining function by
$$
 \frac{D\big(D+8t\big)-(D+2t)^2}{4}=t(D-t),\qquad D=196884 .
$$
This kills both $V$ and Moonshine. Every positive-current column is multiplied by a nonzero number. Independence in genus 14 therefore kills all their coefficients. In the original relation only the Moonshine multiple remains, and the full singleton closure fixes the multiple to one. Hence $B_g(V)=B_g(V^\natural)$ at the original genus. The [30-handle interpolation](Global.md) has the advantage of using only dimensions and no rank computation.

**Why use one trace?** Two separate traces, pairing the dual letters in reverse order on the second, would give $\operatorname{Tr}(S+H+KS)^m$ at cost $m+2$. In the analogous restricted test family [this comparison](check_open.py) gives rank 67 modulo $1\,000\,000\,007$ at genus 15 and 71 at genus 16. The final reversing pair of the single word closes the two strands at the cost of just one ordinary weight-two handle.
