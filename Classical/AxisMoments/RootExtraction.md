# Recovering 306,936 root rays from a cubic

[The matrix identity and the known example](RootLaw.md) · [Application to Moonshine](PottsRotations.md) · [Exact checks](root_graphs.py)

**Proposed classical theorem for review · 12 December 2026.** Let $T$ be a symmetric complex trilinear form on a 783-dimensional Hilbert space $S$. Take the product and the operator $K$ defined below. Assume

$$
 K(I)=98I,\qquad K^2=10K+11\,\mathrm{Id}+11J,\qquad J(X)=\operatorname{tr}(X)I. \tag{1}
$$

Then $\|r\|^2=9$ and $r\ast r=10r$ have exactly **306,936 rays** of solutions, each consisting of three vectors differing by cube roots of unity. Their tensor squares form a basis of $\operatorname{Sym}^2 S$. Each gives an antiunitary automorphism of the product by the [root formula](RootLaw.md#why-every-root-reflects).

## Idea

Suppose we already knew the roots. In a basis made of their squares, the operation of multiplying by the coordinate function $\bar r_i r_j$ would be a diagonal matrix. All those matrices would commute.

We reverse this observation. First write down candidate matrices using only the coefficients of the cubic. Small diagrams determine their identities. A symmetry of five indices then gives commutativity. In a simultaneous eigenbasis we can read off the coordinates, and positivity forces each basis vector to be the square of the corresponding direction.

## Coordinates

Use orthonormal coordinates, with dagger for the Hermitian adjoint and $\mathsf t$ for ordinary transpose. On $W=\operatorname{Sym}^2 S$ use the inherited metric. Both orders of an index pair are included in every sum. Maps on $W$ are extended by zero on alternating tensors, so $I_W$ is represented by the symmetrizer. Put

$$
 \begin{aligned}
 n&=783,\quad N=\dim W=n(n+1)/2=306936,\quad r^{[2]}=r\otimes r,\\
 M_{a,ij}&=T_{aij},\quad x\ast y=\overline{M(x\otimes y)},\\
 K(X)_{ij}&=\sum_{a,k,l}\overline{T_{ail}}T_{ajk}X_{kl},\\
 H&=72 I_W+36M^\dagger M .
 \end{aligned}
$$

Here $M$ is a linear map into the conjugate space $\bar S$. In particular $MM^\dagger=98I$ by (1) and

$$
 H^{-1}=\tfrac1{72}\left(I_W-M^\dagger M/100\right).
$$

The [known example](RootLaw.md#the-fourth-moment-of-the-known-family) satisfies (1). In that example the matrix $X$ of columns $r^{[2]}$, one per ray, is invertible with $XX^\dagger=H$. These properties follow there from [Höhn's constructed family](https://arxiv.org/pdf/2609.33331#page=26). We use those roots only in the comparison model.

## What small diagrams determine

Consider tensor expressions made from $T$, $\bar T$, Kronecker deltas and numerical constants. Give each slot of $T$ sign $+$ and each slot of $\bar T$ sign $-$. A delta has one of each sign. Sum only over pairs of opposite signs. All summands must have the same signs on corresponding free slots.

**Transfer principle.** If an identity between such expressions holds in the known example and each term contains at most six copies of $T$ and $\bar T$ combined, the identity holds for every cubic satisfying (1).

Expand the squared norm of the difference. Each term is a closed diagram with at most twelve trivalent vertices. Erase delta wires, giving a factor 783 for each closed wire with no vertices. The diagram is bipartite because all edges join opposite signs.

A double edge contracts by $MM^\dagger=98I$. In a simple cubic bipartite graph without a square, a vertex and its six neighbors at distance two would be seven distinct vertices of the same color. Both colors would need at least seven. Therefore any remaining nonempty diagram contains a square. The four vertices around it contribute

$$
 \sum_{a,b,c,d} \overline{T_{aid}} T_{ajc}\overline{T_{bcl}} T_{bdk}
 =10\sum_a\overline{T_{ail}}T_{ajk}
   +11\delta_{ik}\delta_{jl}+11\delta_{ij}\delta_{kl}
$$

by (1). Symmetry allows reordering slots within each vertex. Every replacement preserves the signs and decreases the number of vertices. Thus the squared norm reduces to the same number in all examples. If zero in one, it vanishes in all of them.

## Constructing the coordinate maps

For $P\in W$ and $z\in\bar S$ define the following maps, summing repeated internal indices.

$$
 \begin{aligned}
 Y_i(P)_{jk}&=\overline{T_{iuv}}T_{uja}T_{vkb}P_{ab}+T_{ajk}P_{ia},\\
 B_i(z)_{jk}&=\delta_{ij}z_k+\delta_{ik}z_j+\overline{T_{icu}}T_{ujk}z_c,\\
 L_i&=\tfrac1{12}(Y_i-B_i M/10),\qquad U_i=L_iH .
 \end{aligned} \tag{2}
$$

Both $L_i$ and $U_i$ map $W$ into $\bar W$. The slot $i$ has sign $-$, and the output and input pairs have sign $+$. In the comparison model,

$$
 L_i(r^{[2]})=r_i\bar r^{[2]}. \tag{3}
$$

Here is the reason for (2). The root automorphism $\rho_r(x)=r\ast x-\langle r,x\rangle r$ preserves multiplication and $r\ast(r\ast y)=y+11\langle y,r\rangle r$, with $\langle x,y\rangle=y^\dagger x$. Expand $\rho_r(x)\ast\rho_r(y)=\rho_r(x\ast y)$ to get

$$
 \begin{aligned}
 12\langle x,r\rangle\langle y,r\rangle r
  ={}&(r\ast x)\ast(r\ast y)+\langle r,x\ast y\rangle r\\
   &-\langle x,r\rangle y-\langle y,r\rangle x-r\ast(x\ast y).
 \end{aligned}
$$

Take $x=e_j,y=e_k$, select entry $i$, and use $\bar r=M(r^{[2]})/10$. This gives exactly (3).

Three identities follow for the unknown cubic.

**First,** $\sum_i\bar L_i L_i=9I_W$. In the model, test on the basis of root squares using (3). The expression has at most six vertices, so the transfer principle applies.

**Second,** $U_i$ is symmetric in all four slots other than $i$. In the model this follows from

$$
 U_i=L_iXX^\dagger=\sum_r r_i\bar r^{[2]}(\bar r^{[2]})^{\mathsf t}.
$$

This takes at most five vertices. For the next identity it matters that we can reduce the count to three. Direct contraction gives $Y_iM^\dagger=11B_i$. In the first term of $Y_i$ the contraction at $jk;c$ is a square, with value

$$
 10\overline{T_{icu}}T_{ujk}+11\delta_{ij}\delta_{kc}+11\delta_{ik}\delta_{jc}.
$$

The second term supplies one more $\overline{T_{icu}}T_{ujk}$. Thus $L_iM^\dagger=B_i/10$ and

$$
 U_i=6Y_i+3B_iM. \tag{4}
$$

**Third,** the entries at $ab;cd$ of

$$
 E_{ij}=U_iL_j^\dagger=L_i\bar U_j=U_i H^{-1}\bar U_j
$$

are symmetric separately in $(j,a,b)$ and $(i,c,d)$. The equalities use $H^\dagger=H$ and $U_j^{\mathsf t}=U_j$. In the model the expression is

$$
 E_{ij}=\sum_r r_i\bar r_j\,\bar r^{[2]}(r^{[2]})^{\mathsf t}.
$$

Use $U_i L_j^\dagger$ and (4) for transfer. There are at most six vertices, with positive slots $j,a,b$ and negative slots $i,c,d$. No inverse is used in transferring an identity.

For an independent check, [root_graphs.py](root_graphs.py) reduces the squared norms directly, without referring to the known model. The two permutation checks for $E$ on $j,a,b$ suffice because $E_{ji}=E_{ij}^\dagger$.

## Five symmetric slots give commutativity

Three factors could require eighteen vertices to check by squaring. We can avoid that calculation. Consider

$$
 D_{ijk}=U_i H^{-1}\bar U_j\bar H^{-1}U_k
    = L_i\bar L_j L_k H .
$$

In the factorization $E_{ij}\bar H^{-1}U_k$ the slot $j$ can exchange with either of the two outer row slots. In $U_iH^{-1}\bar E_{jk}$ it can exchange with either outer column slot. These transpositions generate all permutations of the five slots. In particular $D_{ijk}^{\mathsf t}=D_{ijk}$.

On the other hand, transposition reverses the order of the factors. Each $U$ is symmetric and $(H^{-1})^{\mathsf t}=\bar H^{-1}$. Therefore $D_{ijk}^{\mathsf t}=D_{kji}$. Cancel $H$ to obtain

$$
 L_i\bar L_j L_k=L_k\bar L_j L_i.
$$

It follows for $C_{ij}=\bar L_i L_j$ that

$$
 C_{ij}C_{kl}=C_{il}C_{kj}=C_{kl}C_{ij}. \tag{5}
$$

For the first equality interchange the outer factors of the last three. For the second do the same on the first three, using the conjugate identity.

## Turning eigenvectors into roots

Use the positive metrics $H^{-1}$ on $W$ and $\bar H^{-1}$ on $\bar W$. The metric adjoint of $L_i$ is $H L_i^\dagger\bar H^{-1}=\bar L_i$ by symmetry of $U_i$. Hence the adjoint of $C_{ij}$ is $C_{ji}$. By (5) these operators commute with one another and with all their adjoints. Choose an orthonormal simultaneous eigenbasis in the new metric.

For each basis vector $Z$, the eigenvalue matrix $[c_{ij}]$ has entries $(L_i Z)^\dagger\bar H^{-1}(L_j Z)$. It is positive semidefinite, its trace is nine by the first identity, and every two-by-two minor vanishes by (5). Therefore $c_{ij}=\bar r_i r_j$ for some $r=r(Z)$ of squared norm nine.

The metric normalization gives

$$
 H=\sum_Z ZZ^\dagger,\qquad C_{ij}H=\sum_Z\bar r_i r_j ZZ^\dagger.
$$

View the entries $(C_{ij}H)_{ab;cd}$ as a matrix with rows $(j,a,b)$ and columns $(i,c,d)$. This is the positive matrix

$$
 \sum_Z(r\otimes Z)(r\otimes Z)^\dagger .
$$

But $C_{ij}H=\bar E_{ij}$, so every column belongs to $\operatorname{Sym}^3 S$. The range of a sum of positive rank-one matrices is the span of the defining vectors. Hence each $r\otimes Z$ is symmetric. Choose $p$ with $r_p\ne0$. Symmetry gives $r_p^2Z_{ab}=r_ar_bZ_{pp}$, so $Z=\gamma_Z r^{[2]}$ with $\gamma_Z\ne0$. No two basis vectors can give the same line.

It remains to check the product on these lines. The [squared norm identity](RootLaw.md#why-every-root-reflects) gives $\|r\ast r\|^2\le900$. Thus

$$
 1=Z^\dagger H^{-1}Z
 =\frac{|\gamma_Z|^2}{72}\left(81-\frac{\|r\ast r\|^2}{100}\right)
 \ \ge\ |\gamma_Z|^2.
$$

Every ordinary squared norm $\|Z\|^2$ is therefore at most 81. Their sum equals $\operatorname{tr}H=72N+36\cdot98n=81N$. Equality holds for every vector. In particular $|\gamma_Z|=1$ and $\|r\ast r\|^2=900$.

By the same squared norm identity $K(rr^\dagger)=I+11rr^\dagger$. This is the square of $y\mapsto r\ast y$, so that conjugate-linear map preserves the unique leading line $\mathbb C r$. Write $r\ast r=\alpha r$ with $|\alpha|=10$. Replacing $r$ by $\lambda r$ with $\lambda^3=\alpha/10$ makes it a root. We obtain $N$ distinct rays and the [pair bound](RootLaw.md#pairs-of-rays) excludes any more.

As $|\gamma_Z|=1$, we have the **unweighted** fourth moment (2) of [the known example](RootLaw.md#the-fourth-moment-of-the-known-family) for the recovered rays as well. This gives a [short route to three commuting rotations](PottsRotations.md).

Run `python3 -B Classical/AxisMoments/root_graphs.py` and `python3 -B Classical/AxisMoments/root_counts.py`. The first script reduces seven squared norms to zero by exact integer arithmetic. As a control, changing one sign in each test gives a strictly positive residual. The computation uses only small diagrams and never builds a matrix of size 306,936. Independent AI reviewers checked the index orientations, vertex bound, five-slot argument and positive-matrix step. Human verification is still needed.

[Licenses and reuse](../../LICENSING.md)
