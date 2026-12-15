# The Monster as the symmetry group of a projected Veronese variety

*AI-generated classical proof proposal · 15 December 2026 · For independent review*

## Abstract

At the weight-two dimension bound, take the finite Poisson algebra $R=V/C_2(V)$. Retain only the commutative multiplication, discarding the grading, bracket and metric. We show how to recover the Griess product up to isometry. Alternatively keep only the Lie bracket, and even pass to its two-step nilpotent quotient. This too suffices. For Moonshine the first construction gives an embedded projective space whose group of ambient projective symmetries is the Monster. Whether every equality case gives the same embedding is open.

## 1. A geometric form of the question

Assume the hypotheses of [Four Casimirs](FourModes.md). Thus $V$ is the complexification of a positive real VOA of CFT type, $c=24$, $V_1=0$, $\dim V_2=196884$. Put $B=V_2$, $P=B\cap\omega^\perp$, $d=\dim P=196883$. Distinguish the products

$$
 ab=a_1 b\in B,\qquad a\cdot b=[a_{-1}b]\in R_4 .
$$

The first is the Griess product. The second defines a projective map

$$
 \nu_V:\mathbb P(B)\longrightarrow\mathbb P(R_4),\qquad [a]\longmapsto[a\cdot a].
$$

**Theorem.** This is a closed embedding. Each of the following data, on its own, determines the real weight-two algebra with its metric up to isometry.

1. The embedded image $X_V$ up to complex projective equivalence.
2. The ordinary complex commutative algebra $R$, without any marking or grading.
3. The complex Lie algebra $N=R/[R,[R,R]]$, using the Poisson bracket alone.

In particular any of the three identifications with the corresponding Moonshine object implies $V\cong V^\natural$ by [Dong, Griess and Lam, Theorem 1](https://arxiv.org/pdf/math/0506321#page=2) and [the four-mode theorem](FourModes.md). This changes the comparison required in [Miyamoto, Proposition 19](https://arxiv.org/pdf/2312.02427#page=11), which uses a Poisson isomorphism preserving the form. Our hypotheses include positivity and the sharp dimension.

The ambient projective stabilizer of $X_V$ is exactly the real isometric automorphism group of $B$ with its original product. For $V^\natural$ this is the Monster by [Höhn and Seysen, Theorems 2.16 and 5.7](https://arxiv.org/pdf/2508.01037#page=25). Here the complex group acts on the compact real form too. Indeed for any complex automorphism $g$ preserving the bilinear form, its Hermitian adjoint is $\bar g^{-1}$, also an automorphism. For Moonshine the cited group theorem implies that $g^*g$ is positive and of finite order, hence the identity. A unitary orthogonal matrix is real.

The projective qualification matters. The abstract variety is simply projective space. Its **placement by quadrics** restricts the possible symmetries. The ordinary algebra also admits changes on the annihilator of its maximal ideal which induce no change on the input space.

## 2. Why the square is an embedding

This step works in every positive real VOA of CFT type with $V_1=0$. In degree four $C_2(V)$ is precisely $TV_3$, where $T=L_{-1}$. Give the quotient its orthogonal norm. For complex $a,b\in B$ define

$$
 N_0=\|a\|^2\|b\|^2,\quad C=|(a,\bar b)|^2,\quad
 D=(a\bar a,b\bar b),\quad X=\|ab\|^2,\quad Y=\|a\bar b\|^2,
$$

with bilinear pairing and Hermitian norms. Then

$$
 \|a\cdot b\|^2=N_0+C+\tfrac12(D+Y)+\tfrac1{10}X\ \ge\ N_0+C . \tag{1}
$$

Indeed the symmetric state $z=(a_{-1}b+b_{-1}a)/2$ represents the class by skew symmetry. The commutator calculation in [the dimension paper, (4)](Capacity.md) works for all weight-two inputs since $L_1B=0$. It gives $\|z\|^2=N_0+C+X+(D+Y)/2$. Now $L_1z=3T(ab)/2$ and $L_1T^2(ab)=10T(ab)$. Orthogonal projection subtracts $3T^2(ab)/20$, of squared norm $9X/10$. Finally $D-Y=\|a_0b-T(ab)/2\|^2$ by the same calculation in weight three.

In particular no two nonzero complex inputs have zero product in degree four. The kernel of $\operatorname{Sym}^2B\to R_4$ misses every nonzero symmetric tensor of rank at most two, since over $\mathbb C$ any such tensor factors as $a\odot b$. Thus the projection of the quadratic Veronese separates points and tangent directions. Concretely, a coincident pair factors as $(a-\lambda b)\odot(a+\lambda b)$ after choosing a square root, and a lost tangent as $a\odot(b-\lambda a)$. This proves the embedding.

## 3. Two subspaces of matrices

We give the linear algebra of the proof so that it can be checked without any hypothesis about an unknown group. Let $F_x y=\operatorname{pr}_P(xy)$ on $P$, and set

$$
 m(H)=\sum_{ij}H_{ij}F_{p_i}p_j,\quad M=m^*m,\quad
 K(H)=\sum_i F_{p_i} H F_{p_i},\quad J(H)=\operatorname{tr}(H)I_P
$$

in a real orthonormal basis. The adjoint satisfies $m^*x=F_x$. Write $A=13858/3$. We use [the dimension paper, §4](Capacity.md), in particular $mm^*=AI_P$ and the following orthogonal blocks.

| Space | $K$ | $M$ |
|---|---:|---:|
| Scalar matrices | $A$ | 0 |
| Slices $F_x$ | 899 | $A$ |
| $\mathcal G=\operatorname{im} B_4^*$ | $155/3$ | 0 |
| Remaining symmetric | $-7/3$ | 0 |
| $\mathcal L=\operatorname{im} B_3^*$ | $845/3$ | 0 |
| Remaining skew | $-1/3$ | 0 |

Here $B_n(H)$ is the primary part of $\sum H_{ij}(p_i)_{3-n}p_j$. The dimensions of $\mathcal G,\mathcal L$ are $842609326,21296876$ respectively. The spaces and operators are complexified using the real bases.

**The commutative algebra.** Choose the basis $e=t\omega$ followed by the $p_i$ and give it the auxiliary Euclidean metric making it orthonormal. We will choose $t>0$ in §5. This is a temporary choice for comparing quadratic systems. Modulo translation the Gram calculation gives

$$
 x\cdot y=\tfrac{11}{852}(x,y)\omega\cdot\omega
    +\tfrac{11}{82}\omega\cdot F_x y+[B_4(x\odot y)]
 \qquad(x,y\in P).
$$

The coefficients are those of $L_{-2}^2\mathbf1$ and $L_{-2}P$ in the two Virasoro projections, checked [here](../Calculations/Extremal/four_modes.py). Since $B_4$ is onto and vanishes on the scalar and slice blocks, the image of the product spans $R_4$. The dual system of quadrics $\mathcal S\subset\operatorname{Sym}^2 B^*$ therefore has the following orthogonal decomposition,

$$
 D_0=\begin{pmatrix}1&0\\0&\alpha I_P\end{pmatrix},\qquad
 E_z=\begin{pmatrix}0&z^t\\z&\beta F_z\end{pmatrix},\qquad
 \begin{pmatrix}0&0\\0&H\end{pmatrix},\quad H\in\mathcal G ,
$$

where $\alpha=11/(852t^2)$ and $\beta=11/(82t)$.

This system is intrinsic to the ordinary algebra. Its unique maximal ideal $\mathfrak m$ consists of the positive degrees. It satisfies $\mathfrak m^2=R_4$, and $\operatorname{Ann}(\mathfrak m)=R_3\oplus R_4$ by (1). Thus multiplication on $\mathfrak m/\operatorname{Ann}(\mathfrak m)$ with values in $\mathfrak m^2$ recovers the quadrics. The embedded image also recovers them, since an isomorphism between projective spaces is projectively linear and hyperplanes pull back to this system. Conversely the system gives the embedding up to ambient coordinates. The image spans, so an ambient projectivity acting trivially there is trivial. Indeed the fixed lines of a nonscalar matrix lie in a finite union of proper linear subspaces.

**The Lie algebra.** In $R$ the bracket is $[a_0b]$ on classes, so $\omega$ is central. By the cutoff, the image of the bracket of $P$ with $P$ is $P_3$ and the triple brackets lie in degree four. In $N$ the induced alternating map on $P$ is $B_3$. Its dual image is $\mathcal L$. It has no common radical, as the scalar row calculation in §6 will show. Hence $N/Z(N)=P$ and $[N,N]=P_3$. Both spaces and the alternating system are intrinsic even after dropping the grading. Any extra central directions are irrelevant.

## 4. How to recover a metric

Let $\mathcal A$ be either system of bilinear forms on its input space, written as matrices. Give the matrices the Hilbert–Schmidt metric. For an orthonormal basis $Y_i$ of the system define

$$
 \Phi_{\mathcal A}(X)=\sum_i Y_i X^t Y_i^* .
$$

This is independent of basis. Under unitary congruence $Y_i\mapsto UY_iU^t$ the operator transforms by conjugation on $X$, because $U^t\bar U=I$. Call the system balanced if $\Phi_{\mathcal A}(I)$ is scalar.

For clarity, if an input map $T_0$ identifies the systems by pullback, then $T_0^t\mathcal A'T_0=\mathcal A$. The forward congruence $Y\mapsto gYg^t$ uses $g=T_0^{-t}$. When $g$ is a scalar times a real orthogonal matrix, that same orthogonal matrix represents $T_0$ projectively.

**Lemma.** Suppose two systems are balanced and their unitary stabilizers are finite modulo scalars. Every complex congruence between them is scalar times unitary.

**Proof.** Up to a scalar write the congruence as $U\exp H$ with $H$ Hermitian and traceless. Put $\rho(H)Y=HY+YH^t$. Let $Q_s$ project orthogonally onto the system transported by $\exp(sH)$. At $s=0,1$ the systems are balanced since one may omit the final unitary. Hence $\operatorname{tr}(\rho(H)Q_s)=0$ at both ends, by summing $2\operatorname{tr}(HY_iY_i^*)$ over an orthonormal basis of symmetric or skew forms. Differentiating the projection gives

$$
 \frac{d}{ds}\operatorname{tr}(\rho(H)Q_s)
   =2\|(I-Q_s)\rho(H)Q_s\|^2.
$$

Indeed the image-to-complement block of the projection derivative is $(I-Q_s)\rho(H)Q_s$, the reverse block its adjoint, and the diagonal blocks vanish by idempotence. The derivative must vanish throughout. Thus $\rho(H)$ preserves the initial system and $\exp(isH)$ gives unitary stabilizers for all real $s$. Projective finiteness makes $H$ scalar, hence zero.

**Finiteness test.** In both applications the unitary stabilizer, up to phase, will act by real orthogonal automorphisms of the cubic. These form a finite group. Indeed a real skew infinitesimal automorphism $D$ satisfies $[D,F_x]=F_{Dx}$. Squaring and summing over a basis gives

$$
 A\|D\|^2=2A\|D\|^2-2(D,K(D)).
$$

The largest skew eigenvalue of $K$ is $845/3<A/2$. Thus $D=0$ and the closed subgroup of the orthogonal group is discrete and compact.

## 5. Recovering the product from the quadrics

Use the notation of §3 and put

$$
 r=\dim\mathcal G,\quad \mu=\frac{1+d+r}{1+d},\quad
 u=\frac1{1+d\alpha^2},\quad v=\frac1{2+A\beta^2}.
$$

Thus $\sqrt{u}D_0$ and $\sqrt{v}E_{p_i}$ are normalized. Choose $t$ by the single equation $u+dv=\mu$. Its left side increases strictly with $t$, with a unique solution in $(1.37,1.38)$.

Here are the details verifying balance and identifying a distinguished line. On the lower block the contribution of $\mathcal G$ alone is

$$
 \Phi_{\mathcal G}(X)=\frac1{54}\left(
 \frac{M(X)+K(X)}2+\frac76(X+J(X))
 -\frac8{41}K(X^t)-\frac5{213}X^t\right).
$$

Indeed the projector onto $\mathcal G$ is $(K+7I/3-8M/41-5J/213)/54$ on symmetric matrices and zero on skew matrices. For a projector with entries $Q_{ik,jl}$ on ordered matrix units the contraction is $\sum_{kl}Q_{ik,jl}X_{lk}$. This gives the formula by symmetry of the cubic. On $I_P$ the result is $(r/d)I_P$. The contributions of $D_0,E_{p_i}$ also take block scalars to block scalars since $\sum F_{p_i}p_i=0$ and $\sum F_{p_i}^2=A I_P$. Thus $\Phi_{\mathcal S}(I)$ is block scalar, with first entry $u+dv$ and trace $1+d+r$. The choice of $t$ makes it $\mu I$.

On the remaining block-scalar line $\operatorname{diag}(d,-I_P)$ the eigenvalue is $\lambda=u-v$. We verify it is simple. On any nonscalar lower block with transpose parity $\epsilon$, $K$-eigenvalue $k$ and $M$-eigenvalue $m_0$, the lower entry of the operator is multiplication by

$$
 f=\epsilon(u\alpha^2+v\beta^2 k)
  +\frac{(m_0+k)/2+7/6-\epsilon(8k/41+5/213)}{54}.
$$

Only the slice block mixes with off-diagonal matrices. More explicitly, on the symmetric off-diagonal with column $z$ and the lower slice $F_z$ the matrix is

$$
 \begin{pmatrix}
 u\alpha+v&v\beta A\\
 2v\beta& f
 \end{pmatrix}.
$$

The skew off-diagonal has eigenvalue $v-u\alpha$. These entries follow by multiplying the displayed matrices in §3. The [rational interval checks](../Calculations/Extremal/quadrics.py) give

| Block | Entry or eigenvalue |
|---|---:|
| Distinguished line | $(0.074,0.079)$ |
| Symmetric and skew cross blocks, diagonal terms | $(0,0.024)$ |
| Slice diagonal | $(47,49)$ |
| $\mathcal G$ | $(0.31,0.34)$ |
| Remaining symmetric | $(0,0.01)$ |
| $\mathcal L$ | $(3.5,3.7)$ |
| Remaining skew | $(0,0.02)$ |

The two diagonals of the mixed matrix straddle $\lambda$ and its off-diagonal product is positive. Thus it cannot have eigenvalue $\lambda$. This proves simplicity.

Any unitary equivalence now preserves the distinguished matrix line. Its eigenvalue multiplicities $1,d$ recover $\mathbb Ce$ and $P$ separately. After a phase change the matrix is $\operatorname{diag}(1,U)$. The subsystem supported on $P$ alone is $\mathcal G$, so its orthogonal complement inside the system is also preserved. Within this complement the line with zero cross term is exactly $\mathbb C D_0$. The top entry forces $D_0$ itself to match. Thus $UU^t=I$, and unitarity makes $U$ real. Matching the remaining $E_z$ gives $U F_z U^t=F'_{Uz}$. This recovers precisely the original product, since $xy=F_x y+(x,y)\omega/6$ on $P$ and $\omega a=2a$.

Finiteness and the lemma in §4 now apply. Conversely any real isometric algebra isomorphism preserves these quadrics by their formulas. This proves the assertions for the commutative algebra and the embedded variety.

## 6. Recovering the product from the bracket

The second route is shorter. On skew matrices the projector onto $\mathcal L$ is $(K+I/3)/282$ and it vanishes on symmetric matrices. The contraction of §5 gives

$$
 564\,\Phi_{\mathcal L}(X)=M(X)-K(X)+(J(X)-X)/3 .
$$

On $I_P$ the eigenvalue of the right side is $61008$. This proves balance and the assertion about the common radical in §3, since a common null vector of all the skew forms would contradict the invertibility of $\sum Y_iY_i^*$ in a real basis. On the slices the eigenvalue is $3720$. On the remaining four blocks in table order it is $-52,2,-282,0$. In particular the slice space is intrinsic under unitary equivalence.

If $U$ gives such an equivalence then $UF_xU^*$ is symmetric for every real $x$. Transposition shows $U^tU$ commutes with all $F_x$. Hence $K(U^tU)=A U^tU$. By the table this matrix is scalar, so a phase change makes $U$ real orthogonal.

Transport the second cubic back by this real isometry. Its slices must be $F_{Sx}$ for an orthogonal matrix $S$ since the two slice spaces coincide with the same normalization. Total symmetry implies $F_z S=S^t F_z$ for all $z$. Multiplying by $F_z$ on the right and summing over a basis gives $K(S)=A S^t$. The block table forces $S$ scalar, hence $S=\pm I$. Change the global sign of the isometry on $P$ if needed, and extend by fixing $\omega$. We have recovered the isometric algebra map. Apply §4 to pass from unitary to arbitrary complex equivalences. This completes the theorem.

## 7. Can the geometry alone force a symmetry?

**Control.** Arbitrarily close to each of these quadratic systems there are balanced systems defining embeddings of the same dimension and degree with trivial projective stabilizer. This tests how much work the VOA relations do. No claim is made that the perturbed systems arise from vertex algebras.

Write $n=196884$, $m=n(n+1)/2$, $s=842806210$. Vary the $s$-plane of quadrics in the complex Grassmannian. Missing the rank-at-most-two locus is open by projectivity. Finiteness of the projective stabilizer is also open here. The infinitesimal action of traceless matrices into the tangent space of the Grassmannian is injective at the model by §§4–5. This is an open rank condition, and a zero-dimensional algebraic stabilizer is finite.

Any nonidentity element of a finite projective stabilizer has a nonscalar diagonalizable lift. On quadrics each eigenspace has codimension at least $n-1$. Indeed pick two coordinates of different eigenvalues. Pair their products with each of the other $n-2$ coordinates and pair the first square with the product of the chosen two. These $n-1$ disjoint pairs each have unequal eigenvalues.

If the eigenspaces have dimensions $m_i$, an invariant plane splits with dimensions $s_i$. Its family for a fixed decomposition has codimension

$$
 s(m-s)-\sum_i s_i(m_i-s_i).
$$

If every $m_i\le m/2+s$ this is at least $s(m/2-2s)$. Otherwise let the largest block have dimension $m-a$ and write $k$ for the total plane dimension on the other blocks. Ignoring all further splittings bounds the codimension below by

$$
 (s-k)(a-k)+k(m-a-s+k)
 =sa+k(m-2a-2s)+2k^2\ge s(n-1).
$$

Both bounds exceed $n^2$. There are only finitely many partitions of the coordinate monomials into equal-eigenvalue classes. Changing the coordinate basis costs at most $n^2$ parameters. Thus the exceptional planes occupy a proper algebraic subset after taking closure.

Finally one can restore balance by a small change of coordinates. For a nearby system $\mathcal A$ vary it by $\exp H$ with $H$ traceless Hermitian and take the traceless part of $\Phi_{\exp H\mathcal A}(I)$. At the original system and $H=0$ its derivative in $H$ is invertible. Indeed its pairing with $H$ is $\|(I-Q)\rho(H)Q\|^2$ by §4. This is positive for $H\ne0$ by projective finiteness. The implicit function theorem applies. Real perturbations work as well, by Zariski density on real coordinate charts and the same argument for real symmetric $H$.

The surviving question is precise. Can the **specific relation between the cubic and the projector onto $\mathcal G$** allow a second placement? The general features of a balanced quadratic embedding do not force even one nonidentity symmetry. In the VOA problem the projector in §5 is fixed by the very same slices that occur in the cross terms. The perturbations above do not impose this condition.

An abstract isomorphism on either quotient can rescale the input space and act separately on central directions. The theorem uses only the resulting projective identification. It does not assert that the entire chosen map lifts to a vertex algebra map.

[Calculation and review guide](../Calculations/Extremal/README.md) · [Licenses and reuse](../../LICENSING.md)
