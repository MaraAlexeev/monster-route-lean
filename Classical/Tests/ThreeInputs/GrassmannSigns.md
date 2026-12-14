# A projective test for a sign without points at infinity

Classical argument for review. Use [the quadratic equation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/ThirdSolution.md), a positive real metric and its bilinear complexification. Write $N=\dim P$, $F_x y=x*y$, $K(X)=\sum_i F_i X F_i$ in an orthonormal basis. Assume
$$
\operatorname{tr}(F_xF_y)=A(x,y),\qquad
\lambda_{\max}(K|_{\mathrm{skew}})<A/3. \tag{1}
$$
For the primary table $A=13858/3$ and the skew eigenvalues are $845/3,-1/3$ by the fourth trace.

## 1. No proper coisotropic subalgebra

Suppose a proper complex subalgebra $S$ contains its perpendicular $L=S^\perp$. Then $L\ne0$ and $f(L,S,S)=0$. Decompose $P_\mathbb C=L\oplus M\oplus\bar L$ Hermitian orthogonally, possible since $L$ is totally isotropic. Then $S=L\oplus M$ and $M$ is conjugation-stable. Reality and the vanishing give only the following possible supported types and their permutations.
$$
 MMM,\quad LM\bar L,\quad LL\bar L,\quad L\bar L\bar L .
$$
Let $J$ act by $i,0,-i$ on $L,M,\bar L$, a nonzero real skew operator. Define $Y_J f$ by summing the insertions of $J$ into the three slots. On a supported entry with charges $a,b,c$ in $\{1,0,-1\}$ one has $(a+b+c)^2\le(a^2+b^2+c^2)/3$. Summing and applying the slice Gram gives $\|Y_Jf\|^2\le A\|J\|_F^2$. But expanding in a real orthonormal basis gives
$$
 \|Y_J f\|^2=3A\|J\|_F^2-6\langle J,K(J)\rangle_F,
$$
since each cross term is $\sum_i\operatorname{tr}(JF_iJF_i)$. This contradicts (1). The same expansion rules out infinitesimal orthogonal symmetries and complexifies. Every complex orthogonal symmetry is real because $g^*g$ is positive Hermitian and in the finite stabilizer.

## 2. Projective equations

For $1\le r<N$ and $X=\mathrm{Gr}(r,P_{\mathbb C})$ use $D=W^\perp$ for the variable $r$-plane $W$. Impose
$$
 f(W,W,W)=0,\qquad f(W,D,D)=0. \tag{2}
$$
These imply $W*W\subset D$, $D*D\subset D$, $D*W\subset W$. Hence $W+D$ is a coisotropic subalgebra, with perpendicular $W\cap D$. Section 1 gives $W\cap D=0$. The equations are exactly the sign rules for the map $+1$ on $D$ and $-1$ on $W$. Thus the projective zero set consists precisely of the negative spaces of rank-$r$ signs, all real.

There is no scheme multiplicity. Over the dual numbers at any point nondegeneracy persists, and $H=I-2\operatorname{proj}_W$ still preserves the product by the sign rules. A nonzero tangent would give an infinitesimal skew symmetry after translating by $H^{-1}$. The motion of $H$ determines that of $W=\operatorname{im}(I-H)$. Hence the finite scheme is reduced.

Let $S$ denote the tautological bundle and $Q$ the quotient. The bilinear form identifies $D$ with $Q^*$ even at degenerate planes. Equations (2) are a section of the dual of
$$
 E^*=\operatorname{Sym}^3 S\oplus S\otimes\operatorname{Sym}^2 Q^* .
$$
They are homogeneous cubics on the Plücker embedding. For decomposable $p\in\bigwedge^r P$ take each argument in $W$ by contracting $p$ with an arbitrary $(r-1)$-covector, and each argument in $D$ by contracting the dual volume-form image of $p$ with $N-r-1$ vectors followed by the metric identification. They span the two spaces fiberwise. Write $I$ for the cubic ideal inside the Plücker coordinate ring $R$.

There is also a compactification of the whole group. A maximal isotropic plane $L\subset P\oplus P$ for the difference of the two metrics, closed under componentwise multiplication, has two coisotropic image subalgebras under projection. For example $(x,0)\in L=L^\perp$ whenever $x$ is perpendicular to the first image. By §1 both images are the entire space, so $L$ is the graph of an orthogonal algebra automorphism. Maximal isotropy turns closure into vanishing of the difference of the two cubics on $L$. Requiring invariance under factor interchange selects involutions including identity.

## 3. A linear bound on the degree of the exact count

Let $d=N-r$, $B=\max(r,d)$. For every $k\ge 2B+3$,
$$
 \boxed{\dim(R/I)_k=\#\{\text{signs with negative dimension }r\}.} \tag{3}
$$
In the range given by [the sign rank bound](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SignRank.md) one can take $k=201257$.

Twist the Koszul complex of the section by $\mathcal O_X(k)$ with $\mathcal O_X(1)=\det S^*$. Its term in degree $-i$ is $(\bigwedge^i E^*)(k)$. Its homology sheaves are supported on the finite zero scheme since away from the zeros the complex is contractible. Thus degree-zero hypercohomology is $H^0(\mathcal O_Z(k))$, of dimension the number of points. No regular-section hypothesis is needed.

Every summand in the exterior power before twisting is of type $\mathbb S_\lambda S\otimes\mathbb S_\mu Q^*$ where $\lambda,\mu$ are partitions with $|\lambda|+|\mu|=3i$, by decomposition of polynomial representations. By the [Borel–Weil–Bott formula, Theorem 3.1](https://arxiv.org/pdf/2511.03519#page=10), the possible cohomological degree, if any, is the number $C$ of cells
$$
 (a,b),\qquad 1\le a\le r,\quad 1\le b\le d,\quad
 \lambda_a+\mu_b\ge k+a+b.
$$
The two weights before adding the decreasing staircase are $(k-\lambda_r,\ldots,k-\lambda_1)$ and $(\mu_1,\ldots,\mu_d)$. Repeated entries after the staircase give no cohomology. Otherwise one counts strict inversions.

The cells form a left-justified partition diagram. If $C>0$ let $t$ be the maximum number of cells with no two in one row or column. Then $C\le Bt$. For $t=\min(r,d)$ this is immediate. Otherwise if every one of the first $t+1$ rows $a$ had length at least $t+2-a$, the antidiagonal would give $t+1$ cells. A violating row shows the diagram is covered by $a-1$ rows and $t+1-a$ columns.

Moreover there is such a maximum matching with $\sum(a+b)\ge C+t$. Pick the last cell of the last nonempty row. Some maximum matching contains this corner. If both its row and column are matched elsewhere, the opposite corner of the rectangle also exists, allowing a swap. If just one is matched, simply move the match. Delete its row and column and repeat in the compressed diagram. A chosen corner with current indices $a,b$ removes exactly $a+b-1$ cells, and its original indices are at least these. Summing proves the inequality.

Consequently
$$
 3i\ge\sum_{\mathrm{matched}}(\lambda_a+\mu_b)
     \ge C+(k+1)t.
$$
If $C\ge i-1$ this implies $(k+1)t\le 2C+3\le2Bt+3$, impossible. Hence for $i\ge2$ both degrees $i-1,i$ vanish, and degree one also vanishes for $i=1$.

In the hypercohomology spectral sequence starting with cohomology of the terms, degree zero therefore comes exactly from the cokernel
$$
 H^0(E^*(k))\longrightarrow H^0(\mathcal O_X(k)).
$$
For $k\ge3$, sections of each summand on the left are generated by the corresponding Plücker contractions of degree three multiplied by degree $k-3$ scalar sections. Indeed before contracting with $f$ and identifying $Q^*$ with $D$, these tensor-valued families have nonzero general-linear invariant spans. Using a fixed volume form changes equivariance by a determinant character, which leaves their spans invariant. The target section space of each summand is irreducible by the same Bott formula, and multiplying a nonzero section by a nonzero scalar section remains nonzero. Likewise all degree-$k$ scalar sections are generated by Plücker products. This proves (3).

## 4. What remains

For the full trace hypotheses the affine quadratic ring of ThirdSolution.md has dimension
$$
 2+\sum_{1\le r<N}\dim(R_r/I_r)_{2\max(r,N-r)+3}.
$$
Indeed cyclic permutation of the three paired affine equations gives
$$
 2 f(Qx,Qy,z)=f(Qx,y,z)+f(x,Qy,z)-f(x,y,Qz).
$$
This is an invertible linear recombination and says exactly that $H=I-2Q$ is a self-adjoint algebra endomorphism. Any complex ideal has Hermitian orthogonal projector commuting with the real symmetric slices. The symmetric and skew fourth-trace spectra show the full complex commutant is scalar, because every commuting matrix is an $A$-eigenvector of $K$. Thus $H$ is either zero or an automorphism, orthogonal by the second trace. Infinitesimal changes of automorphisms vanish by §1. At the zero endomorphism linearization kills every product and products span by the second trace. This proves the affine ring count directly.

**First gap.** A nonzero cokernel at even one admissible rank has not been forced. Removal of points at infinity and a proven finite degree threshold make this a sufficient and necessary coefficient test. They do not give the lower bound. See Control.md for a check that even the strict skew inequality excluding all boundary points is insufficient by itself.
