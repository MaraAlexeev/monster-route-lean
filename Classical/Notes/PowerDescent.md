# From many copies to one symmetry

[Overview](../TensorGeometry.md) · [Trace equations](Local-algebra-next.md) · [Constants](check_tensor_arithmetic.py)

**Proposed classical proof for review · 13 December 2026.** A comparison on tensor powers can give an exact comparison on one copy. The proof needs actual maps. To get a nonidentity symmetry we also need to detect motion of a single copy.

## Statement

Take two real symmetric cubics $f,f'$ on a Euclidean space $E$ of dimension $d=196883$, satisfying the [first four mixed trace identities](Local-algebra-next.md#the-equations-on-the-traceless-space). Write $(F_x y,z)=f(x,y,z)$. This is the primary part of weight-two multiplication. The metric and energy vector complete the table.

Group the copies of each index together, so $t=f^{\otimes m}$ and $t'=(f')^{\otimes m}$ have three factors of dimension $D=d^m$. Write $X^{[j]}$ for a matrix acting on copy $j$ within one such factor, with identities on the rest. Use $\|X\|_2^2=\operatorname{tr}(X^*X)/D$ for normalized matrix norm and $\|\cdot\|_F$ for ordinary Frobenius norm.

Suppose along $m\to\infty$ there are three complex linear maps $A_i$, each of operator norm at most one, with

$$
(A_1\otimes A_2\otimes A_3)t-t'=G+R,\qquad
\frac{\|R\|_F}{\|t\|_F}\longrightarrow0 .
$$

Allow $G=0$, or assume every nonzero entry of $G$ has modulus at least $2\cdot30^m$ in an orthonormal product basis. This includes an integer error divisible by a sufficiently large prime power **in those coordinates**. Integrality of orthonormal coordinates is not assumed.

* There is a real orthogonal $B$ with $f(x,y,z)=f'(Bx,By,Bz)$.
* For $f=f'$ we get a **nonidentity symmetry** if some input copy $j=j(m)$ on some factor, say the first, satisfies the following test for a fixed orthonormal basis $\mathcal B$ of $E$ and some constant $\epsilon>0$ along the sequence.

$$
\min_{1\le k\le m}\ \max_{x\in\mathcal B}
\|A_1 F_x^{[j]} A_1^*-F_x^{[k]}\|_2\ \ge\ \epsilon .
$$

Thus moving the multiplication operators must differ detectably from renumbering copies. Conversely, a nonidentity orthogonal symmetry gives such a sequence by acting on one copy on each factor. Distinct copies have orthogonal traceless slices, and $x\mapsto F_x$ is injective.

The last section treats exact comparisons at a fixed power by arbitrary linear maps. The approximate result is restricted to contractions and a single product of three maps.

## 1. How to distinguish one copy

Write $A=13858/3$ and $K(X)=\sum_i F_{e_i}X F_{e_i}$ for an orthonormal basis. We have

$$
\operatorname{tr} F_x=0,\qquad
\operatorname{tr}(F_x F_y)=A(x,y),\qquad
\operatorname{tr}(F_x F_y F_z)=899 f(x,y,z).
$$

The self-adjoint map $K$ has the following possible eigenvalues.

| Matrices | Eigenvalues |
|---|---|
| Scalars | $A$ |
| Slices $F_x$ | $899$ |
| Remaining symmetric | $155/3,-7/3$ |
| Skew | $845/3,-1/3$ |

Indeed the traces give $K(I)=AI$ and $K(F_x)=899F_x$. The [fourth-trace calculation](Local-algebra-next.md#remove-the-rotations) gives $K^2=(496/3\mp116)K+(965/9\pm40/3)I$ on the last two spaces respectively. Complexify this decomposition. In particular $K$ is invertible on skew matrices and contraction gives

$$
[F_v,F_w]=K(vw^T-wv^T).
$$

Independent real vectors therefore have noncommuting slices.

On $m$ copies consider $C_m=(K/A)^{\otimes m}$. Its top eigenvalue is one on scalars. Its next largest in modulus is $r=899/A$, on exactly the subspace

$$
W_m=\bigoplus_{k=1}^m\{F_x^{[k]}:x\in E_{\mathbb C}\}.
$$

All other eigenvalues have modulus at most $\max(r^2,845/(3A))<r$. This gap is independent of $m$. The same holds for the primed tensors.

## 2. Separate the two errors

Each entry of $t$ after arbitrary contractions on the three factors has magnitude at most

$$
b^m=\left(899+\frac{A-899}{d}\right)^{m/2}<30^m .
$$

Take unit vectors on two factors and sum the squared modulus over an orthonormal basis on the third. By symmetry this sum divided by $A^m$ is $\operatorname{tr}(Y C_m(X))$ for rank-one orthogonal projectors $X,Y$ on the two chosen vectors, with one vector conjugated according to convention. This bounds the square of every individual entry after rescaling back.

Split $X=\sum_S X_S$ orthogonally by which copies have traceless matrices, with scalar matrices elsewhere. On support $S$ the norm of $C_m$ is at most $r^{|S|}$. Cauchy–Schwarz bounds the absolute trace by the geometric mean of $\sum_S r^{|S|}\|X_S\|_F^2$ and the same expression for $Y$. Retain each copy independently with probability $r$ to get a random set $T$. Then

$$
\sum_S r^{|S|}\|X_S\|_F^2
=\mathbb E_T\sum_{S\subseteq T}\|X_S\|_F^2
=\mathbb E_T\,d^{-|T^c|}\|\operatorname{Tr}_{T^c} X\|_F^2
\le(r+(1-r)/d)^m.
$$

The middle equality projects onto matrices scalar on discarded copies. The partial trace is positive of trace one. This proves the entry bound even when the chosen vector within a factor is entangled across copies.

Wherever $G$ is nonzero, the left side of the comparison has entry size at most $2b^m$. Thus $|R|\ge(1-(b/30)^m)|G|$ entrywise there. So $\|G\|_F=o(\|t\|_F)$ as well.

The three flattenings of $t$ have Gram matrix $A^m I$ by the second trace. In particular $\|t\|_F^2=DA^m=\|t'\|_F^2$. The output norm is asymptotic to the input norm. Applying any one contraction alone loses at most as much norm, so $\|A_i\|_2\to1$. A unitary polar completion satisfies $\|U_i-A_i\|_2^2\le1-\|A_i\|_2^2$ by singular values. Substitution one factor at a time changes the relative tensor norm by $o(1)$ by the flattening Grams. It changes the movement test by $o(1)$ since individual slices have fixed operator norm.

## 3. Transport the slices

Let $s=(U_1\otimes U_2\otimes U_3)t$ and $\delta=\|s-t'\|_F/\|t\|_F$. For a chosen input factor $i$ and output factor $k$, flatten $s$ with columns indexed by $k$ and rows indexed by $i$ and the remaining factor. Divide by $A^{m/2}$ to obtain an isometry $J_s$. Form the compression

$$
C_s^{i\to k}(X)=J_s^*(X\otimes I)J_s.
$$

For $t$ this is $C_m$ in every direction. The compressions contract operator norm and normalized matrix norm, since they preserve trace and $C_s(X)^*C_s(X)\le C_s(X^*X)$. Trace preservation follows from the input Gram matrix. Telescoping the two isometries bounds the change from $s$ to $t'$ by $2\delta\|X\|_{\mathrm{op}}$ in normalized matrix norm.

For the third index $\ell$ we have $J_s=(U_i\otimes U_\ell)J_t U_k^T$. Writing $\operatorname{Ad}_U X=UXU^*$, direct substitution gives

$$
C_s^{i\to k}(\operatorname{Ad}_{U_i}X)
=\operatorname{Ad}_{\overline U_k} C_m(X).
$$

Return by the reverse compression for **$\bar s$**. The conjugate matters for complex maps. For $X=F_x^{[j]}$ the two steps give $r^2\operatorname{Ad}_{U_i}X$. Replacing both compressions by those of the real target changes the result by at most $4\delta\|X\|_{\mathrm{op}}$. The uniform spectral gap of $(C'_m)^2$ implies that $Z_x=\operatorname{Ad}_{U_i}F_x^{[j]}$ is within $o(1)$ of its orthogonal projection onto $W'_m$,

$$
Y_x=\sum_k (F'_{T_kx})^{[k]} .
$$

The $T_k$ are real linear because $Z_x$ is Hermitian and the target basis matrices are real symmetric. The error is uniform on the fixed-dimensional unit sphere of $E$. Normalized second traces give $\sum_k T_k^T T_k\le I$ with limit $I$.

## 4. Why the image concentrates on one copy

Third traces give, uniformly for bounded $x,y,z$,

$$
f(x,y,z)=\sum_k f'(T_kx,T_ky,T_kz)+o(1).
$$

Indeed the normalized trace of $Z_x Z_y Z_z$ is $899 f(x,y,z)/d$. In the corresponding product of projections all terms involving different copies vanish by tracelessness. To justify the replacement in a growing dimension, write $\tau=\operatorname{tr}/D$. For $Y=\sum_k Y_k$ a sum of centered Hermitian one-copy terms, expansion gives

$$
\tau(Y^4)=\sum_k\tau(Y_k^4)+6\sum_{k<l}\tau(Y_k^2)\tau(Y_l^2)
\le(d+3)\left(\sum_k\tau(Y_k^2)\right)^2 .
$$

This is uniformly bounded for our projections. In each telescoping term use Cauchy–Schwarz on the error and the product of the other two matrices, then bound that product's second norm by their fourth norms.

Let $M,M'$ be the positive maxima of $|f(x,x,x)|,|f'(x,x,x)|$ on the respective real unit spheres. The third trace gives $M\le M'$ since $\sum_k\|T_kx\|^3\le1$ on that sphere. Applying the adjoint unitaries gives the reverse comparison with the same error. Thus $M=M'$. At a maximizing $x$, $\sum_k\|T_kx\|^3\to1$. As $\sum_k\|T_kx\|^2\le1$, one term must have norm tending to one.

Select its index $k=k(m)$ and a subsequence with $T_k\to B$. The contraction $B$ is isometric on a nonzero subspace $H=\ker(I-B^TB)$. For $v\in H$ all other $\|T_l v\|$ tend jointly to zero in squared sum. The third trace and Cauchy–Schwarz therefore imply

$$
F_v=B^T F'_{Bv} B \qquad(v\in H).
$$

Both $F_v$ and $F'_{Bv}$ have Frobenius norm $\sqrt A\|v\|$. In a singular-value basis, multiplication on the two sides scales each matrix entry by a product of two singular values at most one. Equality forces $F_v$ to be supported on $H\times H$.

If $w\perp H$, symmetry gives $F_w v=F_v w=0$ for every $v\in H$, so $F_w$ is supported on the complementary block. The slices would commute, contradicting step 1 for nonzero $v,w$. Hence $H=E$, $B$ is orthogonal and the identity gives the claimed single-copy equivalence. If $B=I$ in a self-comparison, the projections at the selected site converge to the unchanged slices there and the other terms vanish in normalized norm. This contradicts the movement test.

## 5. Exact comparisons at any finite power

At any fixed $m\ge1$, even arbitrary linear maps giving **exact** equality can first be made unitary. Full flattening ranks force invertibility. Write the polar decompositions as unitary factors times positive factors $\exp(H_i)$, separating out the scalar parts so that $H_i$ are traceless Hermitian. Let $L$ be the sum of the $H_i$ acting on their respective whole factors. The function $\|\exp(sL)t\|_F^2$ is convex with derivative zero at 0 and 1 by the scalar flattening Grams of both endpoints, allowing a scalar multiple at the second endpoint. It is constant, so $Lt=0$. But

$$
\|Lt\|_F^2\ge A^{m-1}(A-2\cdot899)\sum_i\|H_i\|_F^2 .
$$

The diagonal terms are $A^m\|H_i\|_F^2$. Each cross term before doubling is bounded by $899A^{m-1}\|H_i\|_F\|H_j\|_F$ by the traceless norm of $C_m$, with the transpose on one input preserving its norm. Thus all traceless parts vanish and the three positive scalars multiply to one.

Now steps 3–4 work exactly, without subsequences, for every input copy. The output copies are distinct by orthogonality of the corresponding spaces of slices. The one-step compression identity shows the assignment and the orthogonal maps $B$ agree on all three factors, since the transported slices are now real and $r\ne0$. Finally the commutant of the one-copy slices is scalar. A commuting $X$ satisfies $K(X)=AX$. After undoing the copy permutation and the individual $B$'s, each map commutes with every copy's slices and is therefore scalar, as seen by expanding in matrices on the remaining copies. The three scalars multiply to one.

Thus an exact equivalence of equal powers descends to an equivalence of the original real tables. The only extra freedoms are common permutations of copies and scalars on the three factors.
