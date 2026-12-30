# A common line of reflection on eight cards

[The ten-case proof](Forward.md) · [The card rule](TwoDrawings.md) · [Definitions](FromThreeStrings.md) · [Check the labels](Forward.py)

Here is a hand comparison on an invariant space of dimension 156. The two switches reduce to reflections. In each nontrivial part, their negative spaces are either perpendicular or share a line and have perpendicular remainders.

Use the notation of [Three strings on one space](FromThreeStrings.md), with $W=TVT^{-1}$ in right-action notation. Thus $W$ is the point at $w=\tau^{-1}v$. Addition of masks below is binary, so $1$ denotes the singleton $n$. Put

$$
M=585,\qquad B=M+1=584,\qquad A=\tau^{-1}B=2320,\qquad A'=\tau B=1184.
$$

The six changed lines before translation form $A+B$. In the original coordinates the eight avoiding cards and their translates are

$$
O=\{0,2,4,7,32,128,1024,1185\},\qquad
O'=\tau O=\{0,2,4,7,16,256,2048,2321\}.
$$

These are precisely the cards meeting $A$ and $A'$, respectively, in **even** size. In fact they miss their respective triples altogether. Both readings therefore have $\epsilon=1$ and $\sigma=-1$. Both offsets are $1$. For a short check, the first sum in $t$ has terms $130,36,1024$ for $A$ and $260,18,2048$ for $A'$. The second sums are $1191$ and $2327$. They come from cards $3519,3575,3582$ together with $2321$ and $1185$, respectively.

For an even subset $E$ of $O$ modulo complement put $u_E=\sum_{i\in E}i$ and $q(E)=|E|/2\bmod 2$. There are 28 pair classes $e$ with $q=1$ and 36 classes $t$ with $q=0$, including the empty class. These names are unambiguous. The only nonempty even subset of $O$ summing to zero is $O$ itself, as is seen by taking the six independent cards $2,4,7,32,128,1024$ and observing that their sum is $1185$.

Write $a,b,c,d$ for the following four short families. In the translated column $u'=\tau u$, which is the sum on the corresponding subset of $O'$. Every sign in this column is positive.

| Family | Original short label | After $T$ |
|---|---|---|
| $a_e$ | $(0,u_e)$ | $(0,u'_e)$ |
| $b_e$ | $(0,u_e+M)$ | $(A',u'_e+1)$ |
| $c_e$ | $(A,u_e+1)$ | $(0,u'_e+M)$ |
| $d_t$ | $(A,u_t+B)$ | $(A',u'_t+B)$ |

Indeed, at reading $A$ the octad formula gives $1+u_E+(1+q(E))M$, and similarly at $A'$. For translation, the bits on $A+B$ exchange between the two masks before relabeling. The first mask has support only on $A$ there and the second only on $B$, so no sign occurs.

Add the symmetric matrices supported on $O$. Translation carries these to matrices supported on $O'$ by relabeling followed by conjugation by $R_8=I-J/4$, where $J$ is all ones. The dimensions now sum to $3\cdot28+36+36=156$.

### The two sets of normals

Identify the pair space with Euclidean space on the 28 edges of the complete graph on $O$. Use the ordinary Frobenius inner product on symmetric matrices. Write $U$ for the isometry sending edge $ij$ to $(E_{ij}+E_{ji})/\sqrt{2}$, and $F x=R_8(Ux)R_8$. For an edge-space vector $x$, denote the corresponding vectors in the first three short copies by $a(x), b(x), c(x)$.

On $a,b$ and the symmetric matrices, the negative space of $V$ consists of the unit-normal family

$$
r(x)=\tfrac12(a(x)-b(x)+\sqrt{2}Ux).
$$

On $c,d$ the matrix of $V$ is the symmetric involution

$$
\begin{pmatrix}L&T_0\\T_0^{\mathsf T}&N\end{pmatrix}_{E,H}
=-\tfrac18(-1)^{q(E+H)}
$$

with the pair classes first. The square is the identity by ordinary character cancellation on the even subsets modulo complement. The table shows that $W$ has exactly the same description with $b,c$ interchanged and $U$ replaced by $F$. In particular its first normals are $r'(x)=(a(x)-c(x)+\sqrt{2}Fx)/2$.

The key calculation is

$$
G=U^{\mathsf T}F=\tfrac12 I-L.
$$

For two edges $ij,kl$, the overlap is $(R_8)_{ik}(R_8)_{jl}+(R_8)_{il}(R_8)_{jk}$. It is $5/8,-1/8,1/8$ for equal, adjacent, and disjoint edges, respectively. These are exactly the three entries of $I/2-L$. If $D$ is the ordinary vertex-edge incidence matrix, then

$$
G=I-D^{\mathsf T}D/4+J/8,\qquad DD^{\mathsf T}=6I+J.
$$

In the two formulas $J$ denotes an all-ones matrix of the required size. Thus $G$ is $1$ on the constants and $\ker D$, and $-1/2$ on the remaining seven directions. Take an orthonormal eigenbasis. Distinct directions give mutually orthogonal calculations, since $U^{\mathsf T}F=G$ and $T_0T_0^{\mathsf T}=I-L^2$.

* If $Gx=-x/2$ and $x$ is unit, then $Lx=x$ and $T_0^{\mathsf T}x=0$. The only negative directions here are $r(x)$ and $r'(x)$. Their inner product is $(1+2(-1/2))/4=0$.
* If $Gx=x$ and $x$ is unit, then $Ux=Fx$, $Lx=-x/2$, and $y=2T_0^{\mathsf T}x/\sqrt{3}$ is unit. Squaring the octad matrix gives $Ny=y/2$ and $T_0y=\sqrt{3}x/2$. The extra negative normals for $V,W$ are therefore
  $s=(\sqrt{3}c(x)-d(y))/2$ and $s'=(\sqrt{3}b(x)-d(y))/2$. The two negative planes have the common vector $\sqrt{3}r(x)-s=\sqrt{3}r'(x)-s'$. Their remaining directions $r(x)+\sqrt{3}s$ and $r'(x)+\sqrt{3}s'$ are perpendicular by direct substitution.

On the unused part of the fourth short family both switches act by $N$, because $\ker T_0$ is $N$-invariant. On the symmetric complement of both isometry images both switches are the identity. Consequently the two orthogonal projections onto negative spaces commute, which proves $VW=WV$ on all 156 dimensions.

To check the dimension, the seven perpendicular cases use five directions each, as do the 21 cases with a common line. That leaves 15 directions in the fourth short family and one symmetric direction, the identity matrix on the eight cards. The two switches agree on all sixteen remaining directions.

*AI-generated by GPT-6.3 Astra · Created 2026-12-30 · Last updated 2026-12-30 by GPT-6.3 Astra*
