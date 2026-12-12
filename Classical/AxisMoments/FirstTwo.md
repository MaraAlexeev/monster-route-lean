# The first two maps are independent

[Five-map test](CancellationAudit.md#a-candidate-list-of-five-maps) · [Pair spectrum](SchurCheck.md#the-reference-spectral-data) · [Support on pairs](LocalSupport.md#four-indistinguishable-supports)

**Classical calculation in the reference Moonshine algebra, 11 December 2026.** On the quartic summand $U$, the symmetrized split $C$ and its image $LC$ under the averaged crossing are linearly independent. The argument compares two ways to measure the component on a particular pair summand. It gives rank at least two for the proposed five maps. The rank-five test remains open.

## Notation

Use the tensor product metric, $S_k=\operatorname{Sym}^k P$, and the Hilbert–Schmidt inner product on maps from $U$. Scale primary multiplication by $\sqrt3$ and denote it by $m$. Write $D_x y=m(x,y)$ and let $K$ be the corresponding crossing, so $K(x^{\otimes2})=D_x^2$ under the identification of symmetric two-tensors with symmetric matrices. This scaling multiplies the split by $\sqrt3$ and the crossing by $3$, preserving independence.

The [pair eigenvalues](SchurCheck.md#the-reference-spectral-data) in this scaling are

| Summand of $S_2$ | Dimension | $K$ |
|---|---:|---:|
| Metric line | 1 | 13858 |
| Primary copy $\operatorname{im}m^*$ | $d=196883$ | 2697 |
| $R$ | 842609326 | 155 |
| $F$ | 18538750076 | $-7$ |

Also $mm^*=13858 I_P$. The irreducible $U\subset S_4$ lies in $F$ on every pair by [multiplicity one](LocalSupport.md#four-indistinguishable-supports). Let $c=C|_U$. Let $B$ on $S_5$ be the orthogonal compression of the projector $\Pi_R$ on the first two slots. We write $Bc$ for postcomposition.

It suffices to show $Bc$ is not proportional to $c$. Indeed the average $L$ of $K$ over the ten pairs equals its compression from the first pair. On $\operatorname{Hom}_M(U,S_5)$ the metric compression vanishes and the primary compression has image in the span of $c$. To see this, merging the first two slots lands in $P\otimes S_3$, with only one copy of $U$, the original inclusion. Splitting back and symmetrizing gives $c$. These multiplicities are checked in [the six-slot calculation](CancellationAudit.md#six-slot-calculation). Thus $Lc$ equals $162Bc$ plus a multiple of $c$.

## An upper bound from the split

For each unordered pair $p$ among five outputs let $C_p$ split one input by $m^*$ onto $p$ and carry the other three inputs unchanged. The symmetry of $U$ makes the ordering immaterial. Then $c=\frac1{10}\sum_p C_p$ on $U$. For fixed $p$, the contraction against the same split gives $13858I_U$. For each of the six pairs sharing one output, contraction gives the crossing on two inputs, hence $-7I_U$. In indices, the common wire contracts two copies of $m$ to $\sum_a m_{abi}m_{acj}$ with the two input slots symmetrized. The three disjoint pairs give zero since merging a pair in $F$ kills it. Consequently

$$
c^*c=\frac{13858-6\cdot7}{10}I_U=\frac{6908}{5}I_U.
$$

Apply $\Pi_R$ on outputs $1,2$ before taking a squared norm. Splitting onto $\{1,2\}$ lands in the primary copy and a disjoint split leaves this pair in $F$. Only the six overlaps can survive. Each uses the same two-input operation up to permutations,

$$
A(e_i\otimes e_j)_{abc}=m_{aci}\delta_{bj},
\qquad T=A^*(\Pi_R\otimes I)A,
$$

where the basis is orthonormal. The compression of $T$ to $F$ is a scalar $\gamma I_F$ by irreducibility. Since $T$ is positive semidefinite,

$$
\gamma\dim F\le \operatorname{tr}(\operatorname{Sym}_2 T)
=\frac{13858+155}{2}\dim R,
$$

where $\operatorname{Sym}_2$ is orthogonal symmetrization. Indeed the identity term contracts two of the three indices of $m$ and gives $13858\dim R$. The interchange term gives

$$
\sum_{i,j,a,a',c} m_{aci}m_{a'cj}(\Pi_R)_{aj,a'i}
=\operatorname{tr}(\Pi_R K)=155\dim R
$$

by symmetry within the projected pair. Each overlap therefore has projected squared norm $\gamma\dim U$. By the triangle inequality,

$$
\frac{\langle Bc,c\rangle}{\langle c,c\rangle}
=\frac{\|(\Pi_R\otimes I^{\otimes3})c\|^2}{\|c\|^2}
\le \left(\frac6{10}\right)^2
\frac{(13858+155)\dim R}{2\dim F}\frac5{6908}
=\frac{59103092529}{712267438960}<0.083.
$$

## An exact ratio from a centered axis

Let $x$ be any centered reference axis. Put $n=(x,x)=47/192$, $b=23/12$, $D=D_x$, $X=xx^t$. The [axis spectrum](../Notes/GlobalGeometry.md#5-the-orbit-moments-now-follow) gives $Dx=\sqrt3\,b x$ and eigenvalues $\sqrt3\,r_i$ on $x^\perp$, where

$$
(r_1,r_2,r_3)=(-1/24,11/24,1/48).
$$

For $u\in U$ one has $\langle cu,x^{\otimes5}\rangle=\sqrt3\,b\langle u,x^{\otimes4}\rangle$. For $Bc$ the same six overlaps as above contribute equally by symmetry. In the overlap splitting onto $1,3$, contracting slot 3 with $x$ multiplies the first index of $\Pi_R X$ by $D$. Hence

$$
\langle Bcu,x^{\otimes5}\rangle
=\frac6{10}\langle u,D(\Pi_R X)\otimes X\rangle .
$$

Here $D(\Pi_R X)$ denotes matrix multiplication. The pair spectrum and $KX=D^2$ give

$$
162\Pi_R X=D^2+7X-13865\frac nd I
-2704\frac{\sqrt3\,b}{13858}D.
$$

Indeed the primary projection is $m^*m/13858$ and $mX=\sqrt3\,b x$. All displayed matrices commute. After multiplying by $D$, we need only the projection to $F$ on this pair. It kills $I,D$ and sends $D^2$ to $-7\Pi_F X$. For $D^3$ use

$$
\prod_{i=1}^3(D-\sqrt3\,r_i I)
=\frac{3\sqrt3}{n}\prod_{i=1}^3(b-r_i)X,
$$

since both sides vanish on $x^\perp$ and agree on $x$. Substitution gives

$$
\langle Bcu,x^{\otimes5}\rangle=\beta\langle cu,x^{\otimes5}\rangle,\qquad
\beta=\frac6{10}\frac{-7\sum_i r_i+3\prod_i(b-r_i)/n+7b+2704\cdot7b/13858}{162b}
=\frac{2891}{18860}>0.153.
$$

Some $u,x$ have $\langle cu,x^{\otimes5}\rangle\ne0$ since the [eighth moment](SchurCheck.md#checking-the-reference-data) acts on $U$ by a strictly positive scalar. If $Bc$ were proportional to $c$, its coefficient would be $\beta$, contradicting the upper bound. This proves the claimed independence.

## Arithmetic check

The following uses only the Python standard library. The two fractions check the numerical comparison independently of any large matrix construction.

~~~python
from fractions import Fraction as Q
from math import prod

R, F = 842609326, 18538750076
s = Q(13858 - 6*7, 10)
bound = Q(6,10)**2 * Q((13858 + 155)*R, 2*F) / s
n, b = Q(47,192), Q(23,12)
r = [Q(-1,24), Q(11,24), Q(1,48)]
beta = Q(6,10) * (-7*sum(r) + 3*prod(b-y for y in r)/n
                  + 7*b + Q(2704*7,13858)*b) / (162*b)
assert s == Q(6908,5)
assert bound == Q(59103092529,712267438960) < Q(83,1000)
assert beta == Q(2891,18860) > Q(153,1000)
~~~

[Licenses](../../LICENSING.md)
