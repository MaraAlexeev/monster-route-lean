# How the charge-eight split produces 496 axes

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proof proposal, 15 December. This is the second case of [TwoEnergies](TwoEnergies.md). No coordinates are assumed. Use the same positive table, [mixed traces](../Reconstruction/Recovery.md) and [repeated fifth consequence](../Reconstruction/Foundations.md).

Let $D=L_e$ for a charge-eight stress. Assume the energies $0,1/2,1,2$ have full spaces $Z,H,U,A$ of dimensions $2296,126976,67456,156$, respectively. Put $j=e/2$, a unit vector. Then $A$ is a subalgebra with identity $j$. In fact multiplication by each $a\in A$ preserves all four spaces. Indeed $(\omega-e)a=0$ implies $[L_{\omega-e},L_a]=0$ by the equality case of Norton. Similarly each $z\in Z$ preserves all four spaces, so $az$ lies in both $A$ and $Z$ and is zero.

**Idea.** Each element of the small algebra $A$ acts by a symmetric matrix on $H$. The trace identities force those matrices to commute on $H$. A simultaneous eigenvector then gives a linear functional on $A$. Representing it by a vector in $A$ produces a peak. Its norm and cubic are forced by different traces.

## 1. The trace data

Write $Y_a=L_a$. For unit $a\in A\cap j^\perp$, in particular primary, put $f(a)=(a^2,a)$. The block traces are
$$
\begin{array}{c|rrr}
 & \operatorname{tr}Y_a&\operatorname{tr}Y_a^2&\operatorname{tr}Y_a^3\\\hline
 H&0&768&64 f(a)\\
 U&0&3808&816 f(a)\\
 A&0&44&20 f(a)
\end{array}
$$
For every unit $y\in H$ one also has
$$
                      \operatorname{tr}(P_A Y_y^2)=1                     \tag{1}
$$
where $P_A$ is projection onto $A$. For $a,b\in A$ and a block $S$, put
$$
 \Delta_S(a,b)=\operatorname{tr}_S(Y_a^2Y_b^2-Y_aY_bY_aY_b)
  =\tfrac12\|[Y_a,Y_b]|_S\|_{\rm F}^2 .
$$
The crucial relation is
$$
            \tfrac12\Delta_H(a,b)-\Delta_A(a,b)
                =-10\big((a^2,b^2)-\|ab\|^2\big).                    \tag{2}
$$
Section 4 derives these constants.

## 2. Why the matrices on $H$ commute

Take an orthonormal basis $a_i$ of $A$ beginning with $j$. Here write $B_i=Y_{a_i}|_A$ and $C_{ijk}=(a_i a_j,a_k)$. The operator $\sum B_i^2$ has entries $\operatorname{tr}(B_k B_l)$ by symmetry of $C$, so it is diagonal with entries $156,44,\ldots,44$. Thus $\sum a_i^2=156j$ and
$$
 \sum_{i,k}\left((a_i^2,a_k^2)-\|a_i a_k\|^2\right)
 =156^2-156-155\cdot44=155\cdot112 .
$$
The other sum we need is
$$
 \sum_{i,k}\operatorname{tr}(B_i B_k B_i B_k)
 =\sum_{i,k,l} C_{ikl}\operatorname{tr}(B_i B_k B_l)
 =156+3\cdot155\cdot44+20\cdot155\cdot42 .
$$
The first equality relabels the six edges between four copies of the symmetric tensor $C$. In the second, terms with three copies of the unit give 156. Those with one unit give the middle term. With no unit the polarized third trace is $20C_{ikl}$ since the trace of three symmetric matrices is symmetric. The squared norm of $C$ on three nonunit slots is $155(44-2)$, subtracting the two unit entries in each nonunit slice.

It follows that
$$
 \sum_{i,k}\Delta_A(a_i,a_k)
 =156^2+155\cdot44^2-(156+3\cdot155\cdot44+20\cdot155\cdot42)
 =155\cdot1120 .
$$
By (2) the sum of the $\Delta_H$ is zero. Each term is nonnegative, so they all vanish. This proves simultaneous diagonalizability on $H$. The action on $A$ itself does not commute.

## 3. Every common eigenvector gives a peak

Choose a simultaneous orthonormal eigenbasis $y_i$ on $H$. Write $a y_i=(u_i,a)y_i$ for all $a\in A$, so $u_i=P_A y_i^2$. Equation (1) gives
$$
 \|u_i\|^2=\sum_k\|a_k y_i\|^2=\operatorname{tr}(P_A Y_{y_i}^2)=1.
$$
Moreover $(j,u_i)=1/4$ because $j=e/2$. Put $v_i=u_i-j/4$, with $\|v_i\|^2=15/16$. The three $H$-traces now say
$$
 \sum_i v_i=0,\qquad \sum_i v_i v_i^t=768 I\ \text{on } A\cap j^\perp,
 \qquad \sum_i v_i^{\otimes3}=64 C|_{(A\cap j^\perp)^3}.
$$
Consequently
$$
 \frac1{126976}\sum_i (u_i^2,u_i)
 =\frac1{64}+\frac34\frac{15}{16}+\frac{64\cdot155\cdot42}{126976}=4 .
$$
The full cubic has ceiling four on the unit sphere by Foundations. Thus **every** $u_i$ attains it. In particular $u_i^2=4u_i$ and $u_i/2$ is a charge-half axis.

For fixed $i$ put $d_k=(u_i,u_k)$. These are eigenvalues of multiplication by the peak $u_i$ on $H$. They belong to $\{0,1/8,1\}$ since the remaining eigenvalue four occurs only on the peak line. The first two sums above give
$$
             \sum_k d_k=7936,\qquad \sum_k d_k^2=1216.
$$
So exactly 256 of the $d_k$ are one. As all the vectors are unit, these are exactly the copies of $u_i$. There are $126976/256=496$ distinct peaks, of which each has 240 others at inner product $1/8$ and **255 perpendicular**. This counts the peaks constructed by the argument. The [two-axis proof](../OneDirection/PairRoute.md) can now be applied.

## 4. Reproducing the constants

For the full multiplication matrices on primary inputs the second and third traces use 4620 and 900, respectively. The fourth rule is the one in [PairRoute §2](../OneDirection/PairRoute.md). In the order of the five cyclic expressions printed in [Recovery](../Reconstruction/Recovery.md), the **full** fifth coefficients for primary inputs with a repetition are
$$
                         30,\quad4,\quad -22,\quad62/3,\quad10/3 .
$$
Indeed a closed word visiting the scalar line once contributes $1/3$ to the first tree coefficient. Two visits contribute $1/9$ to the first metric coefficient. A primary multiplication has zero scalar-to-scalar entry. These exhaust the possibilities.

Put $d=e-\omega/3$. Then $D=Y_d+(2/3)I$, $(d,d)=8/3$, $d*d=(2/3)d$, where the star denotes primary projection. Also $da=(4/3)a$ for a primary in $A$ and $dy=-y/6$ on $H$. Substituting in the full traces gives
$$
\begin{array}{c|rrr}
 &\operatorname{tr}Y_a^i&\operatorname{tr}(D Y_a^i)&\operatorname{tr}(D^2 Y_a^i)\\\hline
 i=1&0&0&0\\
 i=2&4620&4280&4176\\
 i=3&900f(a)&888f(a)&912f(a)
\end{array}
$$
Since $Y_a$ kills $Z$, invert the three moment equations at $1/2,1,2$ to get the first table. Similarly for unit $y\in H$ the traces of $D^k Y_y^2$ for $k=1,2,3$ are $2930,4245/2,6887/4$. Now $P_A=D(D-I/2)(D-I)/3$ gives (1).

In (2) we may subtract the unit components of $a,b$ in $A$ as $Y_j$ commutes with all the actions and the gap also ignores those components. For the remaining primary inputs write $g=(a^2,b^2)-\|ab\|^2$, $p=\|a\|^2\|b\|^2-(a,b)^2$. The full fourth rule gives $\sum_S\Delta_S=282g$. In the fifth rule subtract the cyclic contractions for $(d,a,b,a,b)$ from those for $(d,a,a,b,b)$. In the same order as above the five differences are
$$
 (4g-16p/9,\ -4g+16p/9,\ 0,\ 8p/3,\ -8p/3).
$$
For example $a*b=ab-(a,b)\omega/6$ and $d$ acts by $4/3$ on $ab$ before projection. These differences give $104g$ after applying the coefficients. Restoring $(2/3)I$ adds $188g$. We have computed $\sum_S h_S\Delta_S=292g$, with $h_S$ the energy of each block. Subtraction gives exactly (2).

## 5. All the peaks and the resulting signs

[Independent mixed trace calculation](EightTraceReview.md) · [Independent audit and binary geometry](EightGraphReview.md)

For any unit peak $u$ in $A$, $(u,j)=1/4$ follows from $u^2=4u$. The same trace argument for $L_u|_H$ forces 256 of the $u_i$ to coincide with $u$. Thus the 496 peaks exhaust the peaks in $A$. A peak here is twice the charge-half stress.

The [geometry proof](EightGraphReview.md) identifies the 496 peaks with the nonsingular vectors of a ten-dimensional binary quadratic space of plus type. It gives 16 perpendicular peaks summing to $4j$, and 1,024 sign symmetries on the entire algebra. Their simultaneous character spaces have dimensions 2,452 at zero, 256 at each of 496 nonsingular labels, and 128 at each of 527 nonzero singular labels. Products respect addition of the labels because the signs preserve multiplication. This determines allowed outputs, without claiming every allowed product is nonzero.

Here are two alternative checks.

* For a sum $w=u+v$ of distinct perpendicular labels, $S=\{x:B(w,x)=0\}$ has 240 points. Call $x\in S$ covered if $x+w$ is a point. If $x$ is covered, it has exactly 112 neighbors in $S$, the common neighbors of $x,x+w$. An uncovered point misses $u,v$ and all their common neighbors. Indeed a neighbor of a covered point in $S$ is covered, by the two successive adjacent sums. Every common neighbor of $u,v$ is covered in the same way. Thus an uncovered point has degree $240-2\cdot112=16$ within $S$. But the least adjacency eigenvalue $-8$ gives average degree at least $(240+8)240/496-8=112$ there by removing the constant projection. Hence all are covered, an alternative to the triple count in the review.
* To prove the signs act faithfully already on $H$, one can instead use the [sign rank theorem](../Notes/SignRank.md). Each fixes $A\oplus Z$ pointwise, so a product trivial on $H$ could negate at most 67,456 dimensions, below the required minimum 96,256 for any nonidentity sign. The full traces then follow from the single sign dimension and the [joint table of perpendicular pairs](RowMotion.md). In contrast, negating **all** of $H$ would negate 126,976 dimensions, beyond the permitted maximum 98,491. The signs distinguish directions within the two interior energies.

[Exact check of the contractions](eight_checks.py) uses the full formulas of the independent trace review. It keeps the two quartic pairings symbolic, without imposing relations from the reference algebra. It also checks the cancellation, mean and character arithmetic. The geometric arguments are separate.
