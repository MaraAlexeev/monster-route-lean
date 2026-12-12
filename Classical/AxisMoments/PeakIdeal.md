# The cubic equations for peak lines have only real projective solutions

[Overview](README.md) · [The sixth moment](BabyMoments.md) · [Why four lines suffice](FourPeaks.md) · [Arithmetic](peak_ideal.py)

**Classical argument for human review · 12 December 2026.** Assume the hypotheses of [the sixth moment calculation](BabyMoments.md), including a real Ising vector $e$. In the 4,371-dimensional space $X$ where $ex=x/2$, the quartic $u(x)=\|x^2\|^2-1$ on unit vectors is at most $45/7$. A line attaining this value gives two further Ising vectors.

We can search for these lines using **homogeneous cubic equations over the complex numbers**. Every projective solution is real and has multiplicity one. Even the isotropic quadric contains no solutions. The key observation is that the kernel of multiplication by a complex vector in this space is defined over the reals.

The [four-line argument](FourPeaks.md) would give Moonshine from just four solutions. We have no proof that there is one.

## Which cubics to use

Extend all pairings bilinearly. Write $q=x^t x$, $C=\ker L_e$, $f=\omega-e$ and $P=C\cap f^\perp$. For $a\in C$ put $A_a=L_a|_X$. Set

$$
 c(x,z)=xz-2(x,z)e,\quad c_x=c(x,x),\quad C_x=A_{c_x},\quad
 U(x,y,z,w)=(c(x,y),c(z,w)).
$$

Here $U$ is fully symmetric, $A_f=3I/2$ and $(c(x,z),a)=(A_a x,z)$. Put $\lambda=45/7$ and $\mu=3/7$. Use the equations

$$
 \boxed{\quad (C_x-6xx^t)A_a x=\mu q A_a x\qquad(a\in C).\quad} \tag{1}
$$

The case $a=f$ is $C_x x=\lambda qx$. Every real unit peak satisfies (1). Indeed $C_x$ is the Gram matrix of $z\mapsto c(x,z)$ over the reals, so its image is spanned by $A_a x$. On this image its eigenvalues are $\lambda$ on $x$ and $\mu$ on the perpendicular complement, by [the Ising sign calculation](BabyMoments.md#the-ceiling-and-the-angles).

## Why there are no nonreal points

For any complex $x$ set $Z=\ker c(x,-)$ and $W=Z^\perp$. If $z\in Z$, full symmetry gives

$$
 0=(c(x,z),c(\bar x,\bar z))=(c(x,\bar z),c(\bar x,z))=\|c(x,\bar z)\|_{\rm Herm}^2 .
$$

Thus $\bar z\in Z$. Both $Z$ and $W$ have real orthonormal bases. Moreover $W$ is the span of the $A_a x$ and contains $x$. The matrix $C_x$ kills $Z$ by full symmetry.

Now assume (1). The orthogonal projection $\Pi$ onto $W$ is real, and (1) says

$$
 C_x=\mu q\Pi+6xx^t.
$$

On matrices, $U(xx^t)=C_x$ and [the double contraction](BabyMoments.md#two-contractions) gives $U(C_x)=38C_x+153qI$. Applying $U$ to the last display yields

$$
 32C_x=q(\mu U(\Pi)-153 I).
$$

If $q=0$, then $C_x=0$ and $xx^t=0$, so $x=0$. Otherwise $C_x/q$ and hence $xx^t/q$ are real. The latter is a real symmetric projection of rank one. Its image is the desired real line, and $C_x x=\lambda qx$ makes a real unit representative a peak.

At a unit solution the derivative of $C_x x-\lambda qx$ on $x^\perp$ is $3C_x-\lambda I$, invertible there since the transverse spectrum is contained in $\{0,\mu\}$. Thus the local projective tangent space is zero. By [Nakayama's lemma](https://stacks.math.columbia.edu/tag/00DV) the local maximal ideal is zero. All projective points are reduced and isolated, and there are finitely many.

## A rank interpretation

For $x\ne0$ let $\rho(x)$ be the complex rank of $c(x,-)$. Its kernel equals the kernel of $z\mapsto xz$ on $X$, since $f$ detects $(x,z)$. Then

$$
 \rho(x)\ge1939,\qquad \rho(x)=1939\ \Longleftrightarrow\ [x]\text{ is a peak line}.
$$

For a real unit $x$, put $l=u(x)$. On the image of $C_x$ split off the line of $x$. The remaining diagonal block has trace $837-l$ and squared norm at most $38l+153-l^2$ by the double contraction. Cauchy gives

$$
 (837-l)^2\le(\rho(x)-1)(38l+153-l^2).
$$

The resulting rank bound decreases strictly for $0\le l\le45/7$ and reaches 1939 at the right endpoint. Peaks have exactly this rank. For $x=a+ib$ the conjugation argument gives $Z_x=Z_a\cap Z_b$. If $\rho(x)=1939$, every nonzero real combination of $a,b$ therefore gives a peak. Finiteness forces $a,b$ to be dependent.

**A gap above the minimum.** In fact the next possible rank is at least 2354. For a set $S$ of real vectors write $N(S)$ for their common real kernel under $c$. If $c(x,z)=0$, differentiate [the square identity](BabyMoments.md#a-consequence-for-every-square) $c_x^2=(4/3)c(x,C_x x)$ in direction $z$. The derivatives of $c_x$ and $C_x x$ are zero, so $c(z,C_x x)=0$. Thus every $N(S)$ is closed under $x\mapsto C_x x$.

For any nonzero complex input take $D=N(Z_x\cap X_{\mathbb R})$, containing its real and imaginary parts. A unit minimum $r$ of $u$ on $D$ is stationary on the whole sphere since the gradient belongs to $D$. Also $\rho(r)\le\rho(x)$. By [the stationary-point calculation](FourPeaks.md#stationary-points-give-two-small-virasoro-vectors), $g=3c_r/(2u(r))$ is a stress of charge $s=9/(2u(r))$, with $s=7/10$ or $1\le s\le47/2$. The upper bound follows from the complementary stress $f-g$.

The energies $a$ of $A_g$ lie between zero and $L=3/2$ by the two commuting positive energy actions. The [trace calculation](FourPeaks.md#the-two-traces), valid for this single stress by the same primary decomposition, gives

$$
 m_1=279s,\quad m_2=19s+17s^2,\quad m_3=5s+3s^2+s^3,\quad m_i=\sum a^i .
$$

For $1\le s<47/2$, Cauchy with weights $L-a$ on positive energies gives

$$
 (L\rho(r)-m_1)(Lm_2-m_3)\ge(Lm_1-m_2)^2,\qquad
 L\rho(r)\ge279s+\frac{289s(47/2-s)}{1+s}.
$$

The last expression increases up to $47/2$ and at one gives $\rho(r)\ge2353.5$. At $47/2$ the first trace gives full rank. Thus if $\rho(x)<2354$ then $s=7/10$ and $r$ is a peak. A minimum equal to the global ceiling makes the entire unit sphere in $D$ consist of peaks, so $\dim D=1$. This proves the gap for complex inputs as well.

## How the equations arise from the sixth moment

Identify symmetric tensors with homogeneous polynomials. The components of (1) span exactly $\ker M_6$. Here are the details using [the operators of the sixth moment proof](BabyMoments.md#the-moment-on-cubics).

Let $v=9/47$, $d=837-v$, $(Dz)_a=A_a z$ in an orthonormal basis of $P$, and $w=L^*x^{\otimes3}=\operatorname{pr}_P(c_x)\otimes x$. Then $DD^*=J$, $D^*D=dI$. The $T=-19$ component of $w$ vanishes identically. Removing its $T=-1$ component imposes precisely the kernel cubics from $E=12$. The remaining kernel cubics are $C_x x=\lambda qx$.

On imposing these equations, only the $T=6$ space and $\operatorname{im}D$ remain. Since $T$ acts on the latter by $38-v$,

$$
 (T-6I)w=\frac{32-v}{d}Jw,\qquad D^*w=(\lambda-v)q x .
$$

The $a$-block on the left is $(C_x-vqI)A_a x-6(a,c_x)x$. Since $v+(32-v)(\lambda-v)/d=\mu$, we obtain (1) by rearranging. Conversely the equation for $f$ gives the second identity, and the equations for $P$ then give the first. Projection onto $T=-1$ kills that component. All operations here are linear combinations of cubics with constant coefficients.

## A finite test for existence

Let $S=\mathbb C[X]$ and $I$ be generated by the components of (1). Then

$$
 \dim(S/I)_{8743}=\#\{\text{peak lines}\}.
$$

In particular a lower bound of **four** at this degree would suffice. This is a theoretical cutoff. Building the full matrix at this degree is impractical.

Choose a linear form $\ell$ missing the finite set of projective points. On its zero hyperplane choose $n-1$ combinations of the cubics with no common projective zero, where $n=4371$. At each step choose a combination nonzero on every remaining irreducible component, possible since the field is infinite and there are no base points there. Each step drops dimension by at least one. Let $J$ be the ideal of the chosen cubics in $S$.

These cubics followed by $\ell$ form a homogeneous system of parameters and hence a regular sequence by [Cohen–Macaulayness](https://stacks.math.columbia.edu/tag/00ND) and [the regular sequence criterion](https://stacks.math.columbia.edu/tag/02JN) at the origin. For homogeneous equations regularity there suffices, since localization at the origin detects every nonzero graded kernel.

Put $B=S/J$. The Hilbert series of $B/\ell B$ is $(1+t+t^2)^{n-1}$ by successive multiplication by the regular elements. Thus multiplication by $\ell$ on $B$ is injective and becomes bijective from degree $2(n-1)=8740$. Since $I/J$ is generated by cubics, for $m\ge8743$ we have

$$
 (I/J)_{m+1}=I_3 B_{m-2}=\ell I_3 B_{m-3}=\ell (I/J)_m.
$$

Hence multiplication by $\ell$ on $S/I$ is bijective from degree 8743. Its direct limit is the quotient on the chart $\ell=1$, by homogenizing with powers of $\ell$. The dimension counts the reduced points by the [Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV).

**Why low-degree counts fail.** There are $356{,}058{,}746$ independent kernel cubics. Counting all their multiples gives $\dim(S/I)_4\ge13{,}673{,}950{,}252{,}485$, already over a thousand times the largest possible number of lines. Relations among the multiples can only increase this lower bound. The missing step is proving that sufficiently many classes survive to high degree.

The [Boolean example](Counterexample.md) shows a further danger. Its positive sixth moment has a positive definite fourth moment but the cubics in its kernel have no common projective point. Indeed use that example's notation, let $q=\sum x_i^2$, $q_0=n/c$, $\alpha=r_+$ and $\beta=r_-$. Two families of kernel cubics follow directly from the Boolean substitution and $q=q_0$ under the pairing,

$$
 (x_i-x_j)(x_i x_j+q/m),\qquad
 x_i^3-x_j^3-(\alpha^2+\alpha\beta+\beta^2)(q/q_0)(x_i-x_j).
$$

At $q=0$ the first forces all nonzero coordinates equal, impossible with sum zero. Scale otherwise to $q_0$. The first forces exactly two distinct values with product $\alpha\beta$ and the second fixes the square of their sum to $(\alpha+\beta)^2$. Thus the values are $\alpha,\beta$ up to simultaneous sign. This contradicts the nonintegral count in that example. It does not satisfy the special quartic identities here.

[Licenses and reuse](../../LICENSING.md)
