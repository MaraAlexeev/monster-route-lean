# One quadratic equation for a first sign

[Overview](../FirstGap.md) · [Complex subalgebras](ComplexSearch.md) · [A control in the full dimension](CyclicPair.md)

**13 December 2026 · AI-generated classical proposal for human review**

Let $P$ be the [positive primary multiplication table](SharpSign.md#1-statement). Write $F_x y=x*y$. Allow complex coefficients, using the bilinear extension of the real metric. Look for a **symmetric** matrix $Q$ such that, for all $x,y$,

$$
Q(x*y)=Q\big((Qx)*y+x*(Qy)\big).
$$

The two constant answers are $0$ and $I/2$. We prescribe no rank, eigenvalues, vectors or subalgebras.

**Claim.** Every other answer is the real orthogonal projector onto the negative space of a nonidentity involution preserving multiplication. Every such involution gives an answer. This detects a sign of any rank. The existence of a third answer under the full trace identities remains open.

## 1. Why a solution is a projection

Write $D=\ker Q$, $W=\operatorname{im}Q=D^\perp$, $H=I-2Q$. Two observations suffice.

* For $w\in W$, $H F_w=-F_w H$. Pair the equation with arbitrary $z$, move the outside $Q$ to $z$ and set $w=Qz$.
* For $d\in D$, $H F_d=F_d H$. Substitution gives $QF_d=QF_dQ$. Transposition gives $F_dQ=QF_dQ$.

Thus $D$ is closed under multiplication, and $H$ commutes with its multiplication operators while anticommuting with those from $W$.

Over the complex numbers we must check that $D$ and $W$ have zero intersection. If $n$ belongs to both then $HF_n=F_nH=0$. Thus $F_nD=0$ since $H$ is the identity on $D$. For $w\in W$, $F_nw=F_wn$ has eigenvalue $-1$ under $H$ if nonzero, yet $HF_n=0$. So $F_nW=0$ as well. By symmetry the image of $F_n$ lies in $(D+W)^\perp=D\cap W$, where $H$ acts by one. This forces $F_n=0$ and hence $n=0$ by the second trace.

Now $P=D\oplus W$ over the complex numbers. If $D=0$, then $H$ anticommutes with every slice. In the symmetric tensor $f(x,y,z)=(x*y,z)$, moving $H$ from one argument to another changes the sign. Moving around all three gives the negative of the starting value, so $H=0$ and $Q=I/2$.

Otherwise $H^2$ commutes with every slice. The only symmetric matrices with this property are scalars. Indeed for $K(M)=\sum_i F_{e_i}M F_{e_i}$ in an orthonormal basis, a commuting matrix satisfies $K(M)=aM$ for $a=13858/3$. The [mixed traces through four](Local-algebra-next.md#remove-the-rotations) give eigenvalue $a$ on $I$, $899$ on the multiplication matrices and only $155/3,-7/3$ on their joint orthogonal complement in the symmetric matrices. Thus $H^2$ is scalar, equal to one on $D$. It follows that $Q^2=Q$ and $H$ acts by $-1$ on $W$.

The two commutation laws now read $HF_x=F_{Hx}H$ for every $x$. This is precisely preservation of the product. By the [finite stabilizer argument](ComplexSearch.md#2-how-a-scalar-action-gives-a-real-symmetry), $H$ is real. Conversely, for any orthogonal sign symmetry the negative part of a product comes from the two mixed terms. This gives the equation with $Q=(I-H)/2$.

## 2. Which solutions detect the sharp bound?

For a symmetric $Q$ define its contraction and rescaling by

$$
s(Q)=\sum_i e_i*(Qe_i),\qquad v(Q)=\frac{564}{96256}s(Q).
$$

The contraction is basis independent since $(s(Q),y)=\operatorname{tr}(QF_y)$. Add just one more quadratic equation,

$$
Q F_{v(Q)}=Q.
$$

**Claim.** The nonzero solutions of these two equations correspond exactly to real Ising axes, with $v(Q)=48e-\omega$. Their rank is automatically 96,256.

Indeed the second equation puts every $v(Q)*x-x$ in $D$. The first ensures closure of $D$. By [the complex search](ComplexSearch.md) this forces the claimed axis and the generated subalgebra is its even part. To check that $D$ cannot be larger, $Q$ is a projection by §1 since $s(I/2)=0$. Its trace is

$$
\operatorname{tr}Q=(s(Q),v(Q))=\frac{96256}{564}(v(Q),v(Q))=96256.
$$

Here $(v(Q),v(Q))=564$ for an axis. Thus $D$ is exactly the even part.

Conversely for an axis set $v=48e-\omega$, $V=F_v$. The [four eigenvalues](OneMissing.md#4-what-the-missing-direction-implies) give the negative projector

$$
Q=(V-92I)(V+2I)(V-22I)/5733 .
$$

The first four traces give $\operatorname{tr}(QF_y)=0$ for $y\perp v$, since $v*v=92v$. Pairing with $v$ gives $\operatorname{tr}(QV)=96256$, so $v(Q)=v$. This also proves the converse without specifying the projector in advance.

There is a shorter way to verify the forward implication here. After §1 one has a real subalgebra and $v(Q)\in D$ because products of two odd vectors are even. The [real scalar-action lemma](OneMissing.md#5-a-consequence-for-arbitrary-subalgebras) now applies directly. The complex search also covers arbitrary starting vectors with no matrix equation.

## 3. What goes wrong with three shortcuts

**Using only the first two traces.** Take a single [cyclic block](CyclicPair.md#four-cyclic-blocks) with $k=3$, $a_{\mathrm{block}}=4$ and length $196883\equiv1\bmod 7$, scaled as there. The adjacency proof applies to this length. In the unscaled normalization the eigenvalue 12 of $K$ is simple, since the diagonal graph is connected and the off-diagonal column bound is 11. Thus the symmetric commutant is scalar. The same proof that a symmetry is a signed permutation works over the complex numbers, since the diagonal spectral space distinguishes the coordinate lines. The sign recurrence and the unique negative triple leave only the identity. The proof in §1 therefore gives just the two constant solutions. Yet [the local argument](CyclicPair.md#local-agreement) makes every one-ended diagram through 16,406 vertices zero since $12\cdot16406<196883$. This example **fails the fourth trace**.

**Contracting the equation.** Summing against the coefficients of $F_y$ on the two inputs gives $aQ=2QK(Q)$. This weaker equation has spurious solutions even under the full hypotheses. Take a unit stationary point $u*u=\beta u$ with $\beta\ne0$ and $P_u=uu^t$. Then $K(P_u)=F_u^2$ and $Q=aP_u/(2\beta^2)$ solves the contraction. Its nonzero eigenvalue exceeds 150 by [the sharp bound](SharpSign.md#3-one-nonnegative-polynomial), whereas a genuine nonconstant solution has eigenvalues zero and one.

**Counting solutions at infinity.** Homogenize the displayed quadrics individually with a scalar $t$ multiplying the left side. This can introduce extra zeros. The projective closure of the finite affine solution set itself has none at infinity. At $t=0$ the equation says $QF_w=-F_wQ$ for $w\in W$. In fact it is equivalent to $W*W=0$. To see this, define a nondegenerate symmetric form on $W$ by $b(Qx,Qy)=(x,Qy)$. It is well defined even if the original form restricts degenerately. Each $F_w$ preserves $W$ and is skew for $b$ by anticommutation. Thus $b(w*w',w'')$ is symmetric in the first two slots and skew in the last two. Cycling forces zero. Conversely $W*W=0$ gives $F_wQ=QF_w=0$. In particular every nonzero $n$ with $n*n=0$ gives a point at infinity $Q=nn^t$. The cyclic example has these points and no third affine solution.

## 4. A question about existence

For a nonzero real subspace $W$ with $f(W,W,W)=0$, let $Q$ be its orthogonal projector and $D=W^\perp$. Expanding the second trace in an adapted basis gives

$$
a\dim W-2\operatorname{tr}(QK(Q))
 =\sum_{w\in\mathcal B_W,\ d,d'\in\mathcal B_D} f(w,d,d')^2.
$$

Here the two bases are orthonormal. In the expansion of $a\dim W$ the terms with exactly two $W$ indices occur twice, and $\operatorname{tr}(QK(Q))$ counts them once. Thus equality to zero says exactly that $D*D\subseteq D$. It gives a sign, since both types of odd triples vanish.

Can the higher traces force this sum to vanish for **some** such $W$? A large cubic-null subspace without the equality, or a solution of the contracted equation without the null condition and projection, does not answer the question.

## 5. The solutions have no infinitesimal motion

Under the mixed trace assumptions the solution set is finite by §1 and the finite stabilizer. Here is a check that even a first-order perturbation of any solution must be zero. This matters if one tries to count roots with multiplicity.

Write $Q+\epsilon R$ with $R$ symmetric and $\epsilon^2=0$. At $Q=I/2$ linearization gives $(Rx)*y+x*(Ry)=0$ for every $x,y$. Moving $R$ through the three slots with a minus sign gives zero, hence $R=0$.

At a projection, including zero, use its splitting $D\oplus W$. For inputs $x,y,z$ in single summands denote their projection eigenvalues by $q_x,q_y,q_z\in\{0,1\}$. The linearized equation paired with $z$ is

$$
(1-q_x-q_y) f(x,y,Rz)
 =q_z\big(f(Rx,y,z)+f(x,Ry,z)\big).
$$

Take $z\in D$ and $x,y$ both in $D$ or both in $W$. The $D$ component of $Rz$ has zero slice on both diagonal blocks. Its other blocks vanish by parity. Slice injectivity gives $R(D)\subseteq W$. Next take $x\in D$ and $y,z\in W$. The term with $Rx$ vanishes by parity. Thus the $W$ component of $Ry$ has zero slice on $D\times W$ and hence everywhere. This gives $R(W)\subseteq D$.

Define $J$ to equal $-R$ on $D$ and $R$ on $W$. It is skew. Taking $x,y\in D$ and $z\in W$, and then all three in $W$, gives

$$
f(Jx,y,z)+f(x,Jy,z)+f(x,y,Jz)=0.
$$

The other triples give zero by parity. Thus $J$ is an infinitesimal symmetry and the [skew calculation](Local-algebra-next.md#remove-the-rotations) kills it. This proves $R=0$.

Consequently the complex affine coordinate ring, obtained by imposing the quadratic equations on the entries of a symmetric matrix, is a finite product of copies of $\mathbb C$. Indeed the maximal ideal of each Artinian local factor equals its square by the tangent calculation, hence vanishes by nilpotence. The dimension of the ring is exactly two plus the number of nonidentity sign symmetries. **Showing this dimension exceeds two would suffice.** A lower bound for a truncated calculation need not survive the higher relations.
