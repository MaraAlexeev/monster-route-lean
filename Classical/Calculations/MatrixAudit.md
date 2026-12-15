# A positive local minimum at primary rank 47

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent audit and proposed extension, December 15. The extension in §§2–4 passed the [fresh local review](MinimumReview.md). The two precision edits have been applied to the displayed bound and the script.

**Claim.** In the reference Griess algebra the ordinary Grassmannian of primary 47-planes has a local minimum of the unordered gap sum $D$ with
$$
2256/23\ \le D<98.334.
$$
A commuting frame elsewhere has $D=0$. This obstructs proofs by universal local descent at the target rank. The argument gives no information about how to find the first matrix algebra in an unknown table. It does not concern the cubic-zero 24-plane constraint.

By [GapPI](GapPI.md) and [MatrixTrial](MatrixTrial.md), the minimum restricted to the symmetric matrices exists in this interval. I show that **every** matrix plane with the upper bound admits a rotation with strictly positive normal quadratic form. Apply this to a matrix minimizer. There is no need to assume that the numerical trial is stationary.

## 1. What passed the audit

Use the [reference actions](../Reconstruction/Coordinates.md), with $J=\operatorname{Sym}_{24}$, metric $\operatorname{tr}(AB)/2$, product $A\cdot B=AB+BA$ and unit $I/2$. Adjoin the unit slot and keep it fixed. Use Frobenius orthonormal $X_i$, algebra orthonormal $A_i=\sqrt2 X_i$, $P,R,E,H,M$ as in MatrixTrial. In particular $R=\sum X_i^2$. GapPI uses twice this $R$.

* The ordinary matrix gap is $\operatorname{tr}(A^2B^2-ABAB)$. I obtain the same energy and partial-transpose identity, including the sign of $C/23$. The balanced two-slot motion at eight triples gives a change of $-4\sin^2(t)/3$. The two unbiased diagonal spaces at primary rank 46 attain 92. Their two-plane union bound is about 0.18808, giving the stated rank-46 example.
* For exterior velocities $z_i\in J^\perp$, write $B_i=L_{A_i}|_{J^\perp}$. Expand $2D=\|\sum_i A_i\cdot A_i\|^2-\sum_{ij}\|A_i\cdot A_j\|^2$ after replacing $A_i$ by $A_i+t z_i-\tfrac12t^2\sum_j(z_i,z_j)A_j$. The coefficient of $t^2$ in $D$ is
$$
 \sum_i(z_i,Gz_i)-\sum_{ij}M_{ij}(z_i,z_j)
 +2\|\sum_i B_i z_i\|^2
 -\sum_{ij}(B_i z_j,B_j z_i)
 -\sum_{ij}(L_{A_i\cdot A_j} z_i,z_j),
 \qquad G=L_{4R}-\sum_i B_i^2.
$$
Here the sums include a zero velocity at the unit, with $M$ extended by zero there. The second term comes from orthonormalization. The exterior summands decouple. On a momentum line the $B_i$ are scalars $2\sqrt2\,u^t X_i u$. Thus $G=8(u^t R u-p)$, and the last three terms for a unit velocity with matrix combination $X$ sum to $-8(\|Xu\|^2-(u^tXu)^2)$. On the twisted copies $L_{4R}=12I+2R$, which justifies the lower bound $8r_- I$ there. The Laplacian, gradient estimate and moment recurrence for $p$ in MatrixTrial pass too.
* I reran [matrix_trial.py](matrix_trial.py) with one BLAS thread. I get the certified upper bound 98.33350405407772 and union estimate 0.8635903847928392. The integer Gram error includes the cross terms with the scalar. The partial trace costs at most $\sqrt{24}$ times the Frobenius error. The sandwich contraction is the reshuffled tensor on symmetric inputs. The signed 64-bit intermediates fit the stated bounds. The fourth-power check uses arbitrary-precision integers. The checks certify the rounded list on the run, with no assertion about convergence. Use Python with assertions enabled.

## 2. A joint margin bound

Assume $D<98.334$. Set $\epsilon=2\|E\|^2+\|H\|^2=D-2256/23<0.2475$. All tensor norms are Frobenius. Thus $\|E\|<0.352$, $\|H\|<1/2$, $1.648<r_-\le r_+<2.352$, and $\lambda_{\max}(M)<5.56$ by MatrixTrial. The twisted margin is automatically positive. With $b=48/256+2/16+r_+/2$ it is at least
$$
 12+2r_- -2b-1/4-2r_+-5.56>1.8.
$$

For a unit direction $u$ put $U=uu^t$, $e=(E,U)$, $p=(PU,U)$ and
$$
 q=p-e/7,\qquad z=6/7.
$$
For any unit exterior velocity on this momentum line let $X$ be its unit Frobenius combination of the primary $X_i$. Set $t=2(\|Xu\|^2-(u^tXu)^2)\in[0,1]$, by counting both off-diagonal copies. MatrixTrial gives the quadratic coefficient divided by eight as
$$
 2-12/23-q-\tfrac12(t+F),\qquad
 F=(E,X^2-2zU)+(H,X\otimes X).
$$
Here it matters that the same $X$ occurs in both terms.

Write $Y_0=Y-\operatorname{tr}(Y)I/24$ and $W^-=(W-W^\Gamma)/2$. The tensor $H$ is anti-invariant, and its contraction $H(I)=-E$ follows immediately from $P(I)=I$ and $P^\Gamma(I)=R$. For data $(B,W)$ paired with $(E,H)$ use squared dual norm $\|B\|^2/2+\|W\|^2$. The data for $F$ are
$$
 ((X^2-2zU)_0,\ (X\otimes X)^-).
$$
Their squared norm is $23/48-2z(\|Xu\|^2-1/24)+2z^2(23/24)$, using $\|(X\otimes X)^-\|^2=(1-\operatorname{tr} X^4)/2$. We may project away the null datum
$$
 (A,\,((I\otimes A+A\otimes I)/2)^-),\qquad A=U_0.
$$
Indeed it pairs to zero with $(E,H)$. Its squared norm is $6\|A\|^2$, and its inner product with the previous datum is $-z\|A\|^2$. For a direct check, the two anti-invariant tensors contracted against $I$ give $-X^2/2$ and $22A/4$, respectively. Thus
$$
 F\le\sqrt{\epsilon d(t)}\le \epsilon+d(t)/4,\qquad
 d(t)=23/48+z/12+(11/6)(23/24)z^2-zt.
$$
Here we used $\|Xu\|^2\ge t/2$. Since $t+d(t)/4$ increases and $d(1)=2315/2352$, **$q<0.73$ suffices** for a momentum coefficient exceeding 0.01, uniformly in the velocity.

## 3. A small fourth moment for the harmonic part

Let $u$ be uniform on the unit sphere, $\mu=5/26$ and $T$ the symmetric fourth-order tensor with
$$
 T[u,u,u,u]=q-\mu,\qquad
 T=\operatorname{Sym}P-\mu\operatorname{Sym}(I\otimes I)
                   -\tfrac17\operatorname{Sym}(E\otimes I).
$$
Here $\operatorname{Sym}$ averages all permutations. The homogeneous polynomial on $\mathbb R^{24}$ uses $p(u)-e(u)\|u\|^2/7-\mu\|u\|^4$. It is harmonic since the Euclidean Laplacians of the three unscaled terms are $20\|u\|^2+8e(u)$, $56e(u)$ and $104\|u\|^2$. Thus every trace of $T$ vanishes and $\Delta_S q=20-104q$.

Three elementary bounds suffice.

1. $\|T\|^2<40$. Indeed $\|\operatorname{Sym}P\|^2=48-\|P-P^\Gamma\|^2/3$, with $\|P-P^\Gamma\|^2\ge48/23$. Subtract at least $\mu^2\cdot24\cdot26/3$ by orthogonality of the three summands in $\operatorname{Sym}P=T+\mu\operatorname{Sym}(I\otimes I)+\tfrac17\operatorname{Sym}(E\otimes I)$.
2. As a map from one index to three, $T$ has squared operator norm less than $5/2$. Fix a unit vector $v$. Each permutation of $P$ contracted with $v$ has norm $\sqrt{v^tRv}$ by orthonormality. Pair the defining expression for $T(v,\cdot,\cdot,\cdot)$ with itself. Terms containing an identity on two remaining indices vanish by tracelessness. In $\operatorname{Sym}(E\otimes I)$ only half the terms remain, each of norm $\|E\|$. Hence $\|T(v,\cdot,\cdot,\cdot)\|\le\sqrt{r_+}+\|E\|/14<\sqrt{5/2}$.
3. As a map from two indices to two, $T$ has operator norm below $6/5$. It kills scalar and skew matrices. For any traceless unit symmetric $Y$,
$$
 (T,Y\otimes Y)=(PY,Y)-\tfrac23(1/23+\mu)
       -\tfrac23(H,Y\otimes Y)-\tfrac{2}{21}(E,Y^2).
$$
This follows by averaging the three pairings of four positions. Use $0\le(PY,Y)\le1$, $\|(Y\otimes Y)^-\|\le1/\sqrt2$ and $\|Y^2\|\le1$.

For a standard Gaussian vector expand the fourth moment of the quartic by pairings, then divide by its radial moment $24\cdot26\cdots38$. Tracelessness leaves only pairings between distinct copies of $T$. The three pairs of opposite edges on the four labelled copies have equal multiplicities on opposite edges, say $i,j,k$ summing to four. For an ordered triple the number of pairings is $(4!)^4/(i!j!k!)^2$. After dividing out $(4!)^2$, the four types and their total coefficients are

| Type | Coefficient | Bound on the contraction |
|---|---:|---:|
| $(4,0,0)$ | 3 | $40^2$ |
| $(3,1,0)$ | 96 | $(5/2)40$ |
| $(2,2,0)$ | 108 | $(6/5)^2 40$ |
| $(2,1,1)$ | 432 | $(6/5)^2 40$ |

For the second row, contracting three indices between each paired set of copies gives the squared Frobenius norm of the one-index Gram matrix. For the last two rows first contract the doubled edges, giving two copies of $T^2$ as a two-index map. The remaining contraction is their inner product up to a permutation of indices, bounded by $\|T^2\|_F^2$. These bounds give
$$
 \mathbb E(q-\mu)^4 <79/2351440 .
$$

## 4. One rotation for every momentum line

All gradients here are spherical. From MatrixTrial, $\|(p-1/2,\nabla p/\sqrt8)\|\le1/2$. Also $\|(e,\nabla e/\sqrt8)\|\le\|Eu\|$. Subtract the second vector divided by seven. Then
$$
 \|\nabla q\|^2/8\le g(q),\qquad g(s)=s(1-s)+0.054.
$$

Use a nondecreasing piecewise linear test $f$. Set $a=0.73$, $h=(a-\mu)/200$, $s_j=\mu+jh$, $f(\mu)=0$ and recursively
$$
 f(s_{j+1})=f(s_j)+h\frac{(s_j-\mu)^4+13(s_j-\mu)f(s_j)}{g(s_j)+h}.
$$
Interpolate linearly, extending by constants on both sides. On each interval $g(s)\le g(s_j)+h$, while the numerator with variable $s$ is increasing. Thus for $\mu<s<a$,
$$
 g(s)f'(s)-13(s-\mu)f(s)\le(s-\mu)^4 .
$$
Below $\mu$ the left side vanishes. Above $a$ it is at most $-13(a-\mu)f(a)$. Integration by parts on the sphere gives
$$
 0=\mathbb E\big[f'(q)\|\nabla q\|^2/8-13(q-\mu)f(q)\big].
$$
The Lipschitz test is valid by smoothing, or by the weak chain rule. If $q$ is constant it equals $\mu$ and the conclusion is immediate. Otherwise its level sets on the sphere have measure zero. Consequently
$$
 98280\,\Pr(q\ge a)\le
 \frac{98280\,\mathbb E(q-\mu)^4}{13(a-\mu)f(a)}<0.865 .
$$
The [exact arithmetic](matrix_audit.py) gives $f(a)>0.5467$. By a union bound one common rotation succeeds. This rotates the chosen matrix plane within $J$, requiring no automorphism of the ambient algebra.

Finally take a matrix minimizer with this orientation. Every nearby primary plane first projects to a plane in $J$ and is then a graph into $J^\perp$. The graph derivative vanishes at zero over every matrix plane by closure of $J$ and invariance of the form. The strictly positive graph quadratic form persists for nearby projected planes, giving a uniform local lower bound by the energy of the projection. That energy is at least the matrix minimum. This proves the proposed full local minimum. It cannot be strict since a nontrivial small rotation in $J$ leaves the value unchanged. For example the traceless symmetric matrices are irreducible under rotations, as seen by diagonalizing, differencing permuted diagonals and rotating diagonal differences into off-diagonal units.

The scripts check scalar bounds and the trial. The proof of the tensor contractions, sphere estimate and transfer to the ambient algebra is by hand.
