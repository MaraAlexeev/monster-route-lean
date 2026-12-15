# A finite-dimensional bound from the third moment

*AI-generated classical argument for independent review · 15 December 2026*

Here is a second way to obtain the number in [the dimension bound](../../Papers/Capacity.md). It needs more information about the lower traces, and less about the higher states. No vertex algebra is assumed.

Let $P$ be a real Euclidean space of positive dimension $d$ and $f$ a symmetric trilinear form. Write $(F_x y,z)=f(x,y,z)$ and $K(H)=\sum_i F_{p_i} H F_{p_i}$ in an orthonormal basis. Suppose

$$
 \operatorname{tr}F_x=0,\quad
 \operatorname{tr}(F_x F_y)=A(x,y),\quad
 \operatorname{tr}(F_x F_y F_z)=b f(x,y,z),
$$

where $A=5d/213-7/3$ and $b=8A/41-7/3$. These are the constants obtained in §4 of the paper by setting the primary pieces of the scalar and multiplication summands to zero. They are additional assumptions when $d$ varies.

Define $W$ to be the orthogonal complement of the identity and the slices $F_x$ in symmetric matrices. Assume just two positivity conditions,

$$
 R=K+I/3\ge0\quad\text{on skew matrices},\qquad
 G=K+7I/3\ge0\quad\text{on }W .
$$

**Claim.** Then $d\le196883$. At equality the fourth ordered trace of the paper follows on adjoining the normalized unit. The two upper operator bounds used in the paper are unnecessary given the three trace equations here.

**Proof.** Necessarily $A\ge0$, hence $d\ge100$ and $A>0$. By total symmetry, $K(I_P)=AI_P$ and $K(F_x)=b F_x$. The first and second traces of the restrictions of $K$ are exactly the table in §4 of the paper with $A,b$ in place of its constants. A third contraction gives

$$
 \operatorname{tr}K^3=\sum_{i,j,k}
  \big(\operatorname{tr}(F_{p_i} F_{p_j} F_{p_k})\big)^2
  =b^2\|f\|^2=dAb^2.
$$

No transpose trace at order three is needed. Remove $A^3+db^3$ for the known blocks, then use the binomial theorem on each of the other two blocks to shift by $1/3$ and $7/3$. Write $r_i=\operatorname{tr}R^i$, $g_i=\operatorname{tr}G^i$. In particular $r_1=d(11d+71)/71$ and $g_1=3d(1139d+419)/2911$. [Collecting terms](cubic.py) gives

$$
 r_3+g_3-\frac{r_2^2}{r_1}-\frac{g_2^2}{g_1}
 =-\frac{5d(d-196883)(5d-497)(5d+77)(11d+71)}
 {601648391(1139d+419)}.
$$

The left side is a sum of two nonnegative quantities. For example the first is the sum of $\lambda(\lambda-r_2/r_1)^2$ over the eigenvalues of $R$. Thus $d\le196883$. At equality all nonzero eigenvalues of $R$ equal $r_2/r_1=282$, and those of $G$ equal $g_2/g_1=54$. The final contraction of §4 of the paper now gives the ordered fourth trace.

The argument limits a search for counterexamples. In dimension 196,883, a table passing the first three laws and failing the fourth must have a negative eigenvalue in at least one of these two tests. It leaves open how many tables pass all four.

[Research plan and checks](README.md) · [Licenses and reuse](../../../LICENSING.md)
