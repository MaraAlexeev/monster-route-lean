# Can a positive sixth moment give actual Ising vectors?

[Overview](README.md) · [Construction of the sixth moment](BabyMoments.md) · [Four peaks suffice](FourPeaks.md) · [Exact calculation](baby_lift.py)

**Classical argument for review · 12 December 2026.** Assume the hypotheses and notation of [the sixth moment calculation](BabyMoments.md), including one real Ising vector $e$. The matrix $M_6$ on cubics has rank $N=13{,}571{,}955{,}000$. Its kernel contains the cubics

$$
 (z,C_x x)-\lambda(x,x)(z,x),\qquad \lambda=45/7.
$$

On the unit sphere their common zeros are exactly the peak directions. We have positivity on squares, but the presence of real common zeros is still open.

**A sufficient test.** Find a fully symmetric real tensor $M_8$ whose contraction over two indices is $M_6$, positive semidefinite on quartics and of rank at most $N$. We show that this would give all $N$ peak lines. Conversely in Moonshine the sum of eighth powers of unit representatives works. Then we rule out an entire class of formulas for $M_8$, even for Moonshine.

## Why the rank test works

Give cubics and quartics the respective inner products defined by $M_6,M_8$ and divide out their null spaces. Denote the two resulting spaces by $D,E$. In orthonormal coordinates on $X$, multiplication by $x_i$ gives a well-defined map $X_i:D\to E$. Indeed the sum of the squared lengths of $x_i p$ is the squared length of $p$, so a null cubic has null products. Full symmetry gives

$$
 \sum_i X_i^*X_i=I,\qquad X_i^*X_j=X_j^*X_i .
$$

Take $A=\sum_i a_i X_i$ of maximum rank. For $p\in\ker A$, $X_i p$ is perpendicular to the range of $A$ because $A^*X_i=X_i^*A$. It also lies in that range. To see this, take bases in which the only nonzero block of $A$ is invertible. Border that block with one more row and column in $A+tX_i$. The coefficient of $t$ in this vanishing minor is the determinant of the invertible block times the corresponding entry of $X_i$ from the kernel to the cokernel. Hence $X_i p=0$ for every $i$, so $p=0$.

Consequently $\dim E\ge N$. Under the proposed bound $A$ is invertible. The maps $X_i A^{-1}$ on $E$ are symmetric and commute, by the same identities. Take a common orthonormal eigenbasis. For an eigenvector with tuple $v$, write $\ell$ for its inner product functional on quartics. Then

$$
 a\cdot v=1,\qquad \ell(x_i p)=v_i\ell((a\cdot x)p).
$$

Apply this four times to a monomial, using commutativity to select each successive factor. Thus $\ell(Q)=Q(v)\ell((a\cdot x)^4)$ with nonzero last factor. The $N$ functionals are independent, so the tuples represent distinct lines. Every kernel cubic vanishes on them because its product by $a\cdot x$ is null. After normalization they are all peaks. Already [four lines suffice](FourPeaks.md) to identify Moonshine.

The eigenbasis expansion gives $M_8=\sum_r w_r r^{\otimes8}$ on unit representatives with positive weights. Taking the two-slot trace and using [orthonormality of the cubes](BabyMoments.md#orthogonality-for-the-inverse-metric) forces every $w_r=1$.

## A failed construction

Try all linear combinations of symmetric tensors with eight free indices formed by contracting at most four copies of $U$ and any number of metrics. **No formula in this span passes the rank test.** The obstruction is a contraction that would have to be negative although it is a squared length.

To compute the target norm, fix a peak $r$ in a putative solution. Besides itself, the lines have squared overlaps $0,s=1/49,t=1/784$. Write $k,l$ for the counts at $s,t$. Contracting down to $M_2,M_4$ gives

$$
 ks+lt=N/4371-1,\qquad ks^2+lt^2=\alpha+\lambda\beta-1.
$$

Here $(\alpha,\beta)=(88128,28296)/49$. Hence $k=3968055$, $l=2370830336$ and

$$
 \|M_8\|^2=N(1+ks^4+lt^4)=2705813524440000/117649 .
$$

### Reducing the diagrams

Represent each $U$ by a vertex with four slots. An internal edge sums over a shared orthonormal index. Fill all free slots with $x$. A loop or a double edge reduces by (1) of [the sixth moment calculation](BabyMoments.md#two-contractions).

For two triangles sharing an edge we need one more rule. Use the **whole** space $C$ this time. On $C\otimes X$ use $\widehat T_{ab}=A_b A_a$ and columns $D,W$ mapping $X$ into that space, with $D_a=A_a$, $W_a=\frac23(a,f)I$. Then

$$
 \widehat T W=D,\quad \widehat T D=153W+38D,\quad
 W^*W=\tfrac{47}9 I,\quad W^*D=I,\quad D^*D=837I .
$$

For example $\widehat T D$ uses $U(A_a)$, with eigenvalues 38 and 837. Off the two columns we are in $P\otimes X$ perpendicular to the image of the operator $J$ of [equation (2)](BabyMoments.md#a-cubic-equation-for-an-operator). The columns span an invariant subspace, so (2) applies on its orthogonal complement. Substituting on the columns gives

$$
 \widehat T^3+14\widehat T^2-101\widehat T-114I
 =101DD^*+369(WD^*+DW^*)+1431WW^* .
$$

Evaluate the block at $a=c(i,j)$, $b=c(k,l)$ for four vectors in $X$. Then $W_a=(i,j)I$, $A_a=U(i,j,-,-)$ and likewise for $b$. The cubic block is

$$
 \sum_{d,g\in C} A_d A_a A_g A_d A_b A_g
$$

in orthonormal indices. Contracting the two $d$ factors and the two $g$ factors gives the two triangles with shared edge. The quadratic block $U(A_a A_b)$ is a single triangle. All other terms use at most two vertices. This proves the replacement rule with six external slots, so it also works inside larger closed diagrams.

For a single triangle the [three traces](BabyMoments.md#two-contractions), expanded with $c_x=\operatorname{pr}_P c_x+(6/47)qf$, give

$$
 \operatorname{tr} C_x^3=5(c_x^2,c_x)+18qu+27q^3
 =\tfrac{20}3 w+18qu+27q^3
$$

by (3). For a triangle with one extra edge to a fourth vertex, differentiate this identity in direction $C_x x$ and divide by six. The derivatives of $q,u,w$ in this direction are $2u,4w,6(x,C_x^3 x)$.

This exhausts the reductions needed here. With four vertices a simple connected graph with eight free slots has four edges, hence is a cycle or a triangle with a tail. Five or more edges already contain two triangles sharing an edge. With three vertices only a path or triangle is connected. Counting disconnected products and padding with metric factors leaves the following list of polynomials for symmetric tensors $F_i$.

$$
 q^4,\qquad q^2u,\qquad qw,\qquad u^2,\qquad
 (x,C_x^3 x),\qquad \operatorname{tr} C_x^4 .
$$

### The contradiction

Let $H_{ij}=(F_i,F_j)$ with full tensor contraction. At any peak $C_r$ has nonzero eigenvalues $\lambda$ once and $\mu=3/7$ with multiplicity 1938. Thus $M_8=\sum_i z_i F_i$ would require

$$
 Hz=b,\qquad b=N(1,\lambda,\lambda^2,\lambda^2,\lambda^3,\lambda^4+1938\mu^4)^t,\qquad
 b^t z=\|M_8\|^2.
$$

The [exact script](baby_lift.py) computes $H$ by averaging over the $8!$ bijections of the free slots on each side. It checks the multiplicity of the bijections, reduces each closed graph by the rules above and verifies that only $H_{66}$ has an unresolved term. That entry is

$$
 H_{66}=\frac{1001696853393984879}{35}+\frac4{315}K,
$$

where $K$ is the contraction on the complete bipartite graph $K_{4,4}$. The first five rows and the squared norm determine $z$ uniquely. The last row then requires

$$
 K=-1989770695637701305573/13147.
$$

But group the four left vertices into two pairs. The four right vertices give the operator $U^{\otimes4}$ between the two copies of $U\otimes U$, ordering slots by their neighbors. This operator is positive semidefinite by (1) and the Gram construction of $U$. Thus $K\ge0$, a contradiction.

### The next candidate

At five vertices the complete bipartite graph $K_{2,3}$ gives a further candidate

$$
 \sum_{a,b,c,d,e,f} U(x,a,b,c)U(x,d,e,f)(C_x)_{ad}(C_x)_{be}(C_x)_{cf}.
$$

It has neither a double edge nor a triangle. The [square rule](BabySquare.md#the-five-vertex-candidate) reduces this candidate to the same six polynomials. The obstruction now covers all contractions with at most six vertices. Existence of a positive extension of rank $N$ remains open.

Run `python3 -B baby_lift.py` in this directory with the [sixth moment script](baby_moments.py) alongside it. Both use only the Python standard library.

[Licenses and reuse](../../LICENSING.md)
