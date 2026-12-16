# The last leaf

*AI-generated classical proof proposal · 16 December 2026 · For independent review*

[Common negative spaces](SharedEven.md) · [Support check](last_leaf.py) · [Affine line identities](Lines.md)

Assume the preceding calculation of all line signs $t_H=w_H$ and all tensor stars. We show that **all 52 stars are the given stars on the entire space**. No comparison of two stars, diagonal hypothesis or isometry of the unknown move is required at this step.

The geometric point is that a leaf omitted on one line is still a leaf on a second line. The first line forces a negative sign after projection. The second line rules out an actual negative sign. There is only one coordinate available to account for the difference, and the dual calculation has to use that same coordinate.

## 1. The few possible readings

Let $M=D-j$ with $j\in I=\{1,3,9\}$. Let $V$ be the negative space of $h=e_0(M)s_0$ on the entire representation. It lies in $E$, since $h$ fixes $T$. Write $\Pi=(1-h)/2$ for the projection onto $V$. Use primes for the construction with the inverse-adjoint move. Since $h$ is an involution, $\Pi'=\Pi^*$, so $V,V'$ pair nondegenerately.

The involution $h$ commutes with all given stars. Indeed $e_0(M)$ commutes with all $t_H=w_H$, and the product of the four $w_H$ through $i$ is $s_i$, since $\prod_i s_i=1$. Thus in [SharedEven §2](SharedEven.md) we can now use the two extra nonanchor signs on **each** tested line $N=D-k$, $k\in I$. These signs commute with $x_N$ and with the point pairs on $E$.

Start by excluding every singleton in all four frames through zero. This follows from transfer since $A_H=W_H$. Use both deletion rules of [SharedEven](SharedEven.md) on each $s_0$ space, with the following refinement. Keep full characters as possible coefficient labels. For a fixed outside group and fixed extra signs ask whether any two remaining labels have identical given star readings and point characters differing just at point zero. In the usual normalization these characters are $\chi$ and $\chi\oplus4095$.

If no such pair exists, the point pairs avoiding zero together with the given signs already separate the two possible bits at zero on this support. Their simultaneous eigenspaces decompose the indicated part of $V$, and $P_fP_0$ acts as a scalar on each eigenspace for $f$ outside $N$. Hence this part is invariant under $P_fP_0$. Only in this case may the unequal-reading test include zero. Otherwise all tests ignore the bit at zero. Iterate until no labels are deleted.

The [check](last_leaf.py) leaves no symbols for $s_0=-1$ and 121 possible symbols for $s_0=+1$, counting the whole symmetric space as one symbol. Normalize at a point outside $M$. All bits outside $M$ are zero. With the low bit for zero and the three higher bits for the other points of $M$ in ascending order the counts are

| Local reading | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Symbols | 19 | 18 | 6 | 0 | 6 | 0 | 10 | 0 | 6 | 0 | 10 | 0 | 10 | 0 | 18 | 18 |

Of the 19 symbols of reading zero, all have distinct given star readings, including the all-positive symmetric space. At reading one none has all given stars positive. The same bounds apply to $V'$.

## 2. Two lines through zero

Choose another $N=D-k$ with $k\in I$, $N\ne M$, and take $f$ off both lines. Write

$$
r=P_fP_0,\qquad y=P_f M,\qquad u=P_f N,\qquad p_a=P_fP_a\quad(a\in M\setminus\{0\}).
$$

All are involutions. The operators $y,u,p_a$ commute with $h$, since both lines have nonzero anchors and all the point pairs used to express these operators avoid zero. We do not assume this for $r$.

The three other points of $N$ are outside $M$. Their point operators relative to $f$ therefore fix $V$ by the table. Each has product of order dividing three with $u$, so $u$ fixes $V$ as well. Since $(ru)^3=1$, we obtain an injection
$$
V\longrightarrow E,\qquad b\longmapsto b(1+r).
$$
Indeed a vector fixed by $u$ and negated by $r$ must vanish. The same holds on $V'$.

Split $V=A\oplus B$ by the three commuting signs $p_a$. In $B$ they are all equal and in $A$ they are not all equal. By the table $r$ fixes $A$ pointwise. The four readings of the three leaves up to simultaneous reversal have equal dimensions by the four-node inversion argument of [EvenStars §3](EvenStars.md), since $e_0(M)$ is negative on $V$. Write $\dim B=m$, so $\dim A=3m$.

## 3. What the first line forces

On $V$ let $R$ be $r$ followed by projection $\Pi$. It commutes with all $p_a$ and fixes $A$, so $C=1-R$ is supported on $B$. Let $L=(1-y)/2$ on $V$.

For $v\in A$ the braid $yry=ryr$ gives $v y r y=v y r$. Projecting to $V$ yields $v y R L=0$. Expand $R=1-C$ and $y=1-2L$. Since $v C=0$,

$$
v L=2v L C L\qquad(v\in A). \tag{1}
$$

In particular $VL=BL$ and $\operatorname{rank} L\le m$. Also $VL\cap A=0$ by (1).

The three $p_a$ are conjugate to $y$ on $V$ by the order-three relations. Thus each has negative rank at most $m$. Their negative ranks sum to at least $3m$ because every simultaneous eigenspace in $A$ has at least one negative sign. Equality follows. Each $p_a$ has negative rank $m$, on $A$ exactly one of the three signs is negative, and on $B$ all three are positive.

Let $D_a=(1-p_a)/2$ on $V$. Let $D_B=1-\sum_aD_a$, the projection onto $B$. Expanding the braid $yp_a y=p_a y p_a$ gives

$$
4LD_aL-L=4D_aLD_a-D_a .
$$

The common image lies in $VL\cap A=0$, hence $LD_aL=L/4$. In particular $AL=VL$, so (1) gives $LCL=L/2$. Also $LD_BL=L/4$. The maps $D_B:VL\to B$ and $L:B\to VL$ are isomorphisms since their composite is multiplication by $1/4$ and both dimensions are $m$. As $C=D_B C D_B$, cancellation in $LCL=2LD_BL$ gives
$$
C=2D_B,\qquad R|_B=-I.
$$

## 4. One coordinate cannot furnish two orthogonal images

Suppose $B\ne0$. Choose a nonzero simultaneous given-star component $B_\sigma$ of $B$. The corresponding component $B'_\sigma$ is nonzero by the nondegenerate pairing, since the given signs and all $p_a$ are self-adjoint on $E$.

Both spaces have local reading zero or one because the three leaf signs are positive. If all given signs are positive then reading one is absent. This would make $r$ the identity on $B_\sigma$, contradicting $R|_B=-I$.

Otherwise their images under $1+r$ lie on the same single short coordinate of reading zero and signs $\sigma$, since $r$ commutes with the given stars on $E$. Both images are nonzero by §2. Yet for $b\in B_\sigma$ and $b'\in B'_\sigma$,

$$
\langle b(1+r), b'(1+r)\rangle
=2\langle b(1+r)\Pi,b'\rangle
=2\langle b(1+R),b'\rangle=0.
$$

A nondegenerate short coordinate cannot contain two nonzero orthogonal vectors. Thus $m=0$ and $V=0$.

This proves $e_0(M)=s_0$ on all three nonanchor lines. Rotation gives every nonanchor star and therefore the point commutator $z$ for the transported stars. [Lines §2](Lines.md) now gives the line product on the whole space and hence every anchor star. The initial comparison follows for every pair.

Run the check alongside `even_stars.py` using Python 3.10 or later and NumPy.

~~~sh
python3 -B last_leaf.py
~~~
