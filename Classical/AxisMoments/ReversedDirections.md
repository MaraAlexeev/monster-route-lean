# How many reversed directions force a symmetry?

[Overview](README.md) · [A test without choosing directions](LocalDisturbance.md) · [Exact arithmetic](channel_checks.py)

**Classical research draft for review · 12 December 2026.** AI-generated. Independent checks led to stronger sufficient bounds. No optimality or existence claim is made.

* A compatible local channel that acts as minus the identity on **62,780** independent weight-two primary directions is an involution of the entire theory.
* At **96,257** directions the involution must give Moonshine, by the project's [involution calculation](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state).
* Given a proposed negative space of dimension at least 96,257, **two cubic vanishing conditions** decide whether a sign exists on the multiplication table that negates every vector in that space.

Products of two reversed directions have positive sign. Their span is so large that the part of the theory on which the channel acts reversibly must generate the whole theory. The first bound comes from measuring how large the span must be. The second is one more than the number reversed by the other possible involution.

## A dimension estimate

Let $V$ be a strongly rational holomorphic VOA of CFT type, central charge 24, with $V_1=0$ and a compact real form giving a positive invariant metric. Normalize the vacuum to norm one. Work in the real primary part $P$ of weight two, perpendicular to the conformal vector. Write $d=196883$, $u*v$ for the orthogonal projection of $u_{(1)}v$ to $P$, $F_u v=u*v$, and $f(u,v,w)=(u*v,w)$. Products of spaces denote linear spans. Use the ordered tensor metric.

We use the [project's primary trace calculation](../AxisMoments/RankIdentity.md#recovering-the-two-traces), based on the [Norton–Matsuo identities](https://arxiv.org/pdf/math/0007169#page=16). Put

$$
A=13858/3,\qquad a=7/13858,\qquad b=899/A,\qquad
 K(X)=A^{-1}\sum_i F_{e_i} X F_{e_i}
$$

in any orthonormal basis. Then $\|F_u\|_{\mathrm{HS}}^2=A\|u\|^2$. The map $K$ is self-adjoint on symmetric matrices, fixes $I$, and has spectrum in $[-a,b]$ on the traceless part. For projections $Q,R$ onto subspaces $U,W$,

$$
\langle R,K(Q)\rangle=A^{-1}\sum_{u,w}\|u*w\|^2,
$$

summing over orthonormal bases of $U,W$. This follows by symmetry of $f$.

**A proper subalgebra has dimension at most 122,229.** Let $D\subset P$ be closed under $*$, and let $Q$ project onto its orthogonal complement, of dimension $k>0$. Each $F_u$ for $u\in D$ preserves both summands. In a remaining basis slice the two off-diagonal blocks have equal squared norm, so either accounts for at most $A/2$. Center $Q$ by subtracting $(k/d)I$ and use the upper spectral bound. We obtain

$$
(1-b) k(1-k/d)
 \le k-\langle Q,K(Q)\rangle
 =A^{-1}\sum_i\|QF_{e_i}(I-Q)\|_{\mathrm{HS}}^2
 \le k/2.
$$

Thus $\dim D\le d/(2(1-b))<122230$. This is the earlier codimension estimate from the project's boundary calculation.

**A subspace on which the cubic vanishes generates many directions.** Let $N\subset P$ have dimension $n$ with $f(N,N,N)=0$. Here and below the notation means vanishing for every triple drawn from the indicated spaces. Put $B=N*N$. Then $B\perp N$. Take $Q$ now to project onto $N$. The lower spectral bound gives

$$
t=\langle Q,K(Q)\rangle\ \ge\ t_0=(1+a)n^2/d-an .
$$

Also $At$ is the sum of the squared lengths of products of all ordered pairs of basis vectors of $N$. Taking components along an orthonormal basis of $B$, each component contributes at most $A$ by the slice norm. Hence $\dim B\ge t$.

The crude bound $\dim(N+B)\ge n+t_0$ already suffices for generation at $n=85299$. We can do better by accounting for the unused directions.

Take $Q$ onto $N$ and $R$ onto **any** $k$-dimensional subspace of $(N+N*N)^\perp$. With $t=\langle Q,KQ\rangle$ and $s=\langle Q,KR\rangle$ we have $2t+s\le n$. Indeed, sum $f(i,j,l)^2/A$ over the first slot in $N$ and the other two unrestricted. The total is $n$. The events that $j$ or $l$ lies in $N$ contribute $t$ each, with zero overlap. The terms with $j$ in the image of $R$ have zero contribution when $l$ lies in $N$, by $R(N*N)=0$. They contribute a further $s$ without any overlap. Set

$$
X=uQ+wR,\qquad Y=vQ+wR,\qquad u>v\ge0,\quad u+v=4w .
$$

Then

$$
\langle X,KX\rangle-\langle Y,KY\rangle
=\tfrac12(u^2-v^2)(2t+s)\le\tfrac12(u^2-v^2)n .
$$

Bound the first term below and the second above by centering each matrix. The following number must be nonpositive.

$$
H=\frac{(1+a)(un+wk)^2-(1-b)(vn+wk)^2}{d}
 -a(u^2n+w^2k)-b(v^2n+w^2k)-\tfrac12(u^2-v^2)n.
$$

Exact substitutions give the following contradictions.

| $n$ | $k$ | $(u,v,w)$ | $H$ |
|---:|---:|:---:|---:|
| 62,780 | 74,654 | $(48,4,13)$ | $72921875824/104938639$ |
| 62,932 | 74,654 | $(4,0,1)$ | $3139098800/1364202307$ |
| 96,257 | 4,698 | $(4,0,1)$ | $4998979552/1364202307$ |
| 98,304 | 394 | $(4,0,1)$ | $2190688432/1364202307$ |

If $N$ of dimension 62,780 lay in a proper subalgebra then at least 74,654 missing directions would be available. The first line excludes this. The third line shows that at dimension 96,257 the codimension of $W=N+B$ is at most 4,697. Each conclusion extends to larger spaces by taking a subspace of the indicated dimension.

## A local channel

Use the strongly local realization $\mathcal A$ of $V$ as in [the local probability test](LocalDisturbance.md#a-precise-experiment). Take a channel $\Phi$ in the exact sense of [Bischoff, Del Vecchio and Giorgetti, Definition 4.1 and Lemmas 4.2–4.3](https://arxiv.org/pdf/2204.14105#page=8). It consists of compatible normal unital completely positive maps on all interval algebras. They preserve the vacuum state, respect Möbius transformations and fix the Virasoro subnet pointwise. Extremality, multiplicativity and invertibility are not assumed. An arbitrary linear map on $P$ does not qualify.

The vacuum implementation $T(x\Omega)=\Phi_I(x)\Omega$ is a contraction independent of $I$ and commutes with the conformal action. In particular it preserves the energy grading. Suppose $Tv=-v$ for every $v$ in a real $n$-dimensional subspace $N$ of the compact form $P$. Equivalently this counts the dimension of its complex span.

1. Take the subnet $\mathcal B$ fixed by $\Phi^2$. It is conformal by [Proposition 4.14](https://arxiv.org/pdf/2204.14105#page=12). Its vacuum Hilbert space is $\ker(I-T^2)$. Indeed the Cesàro averages of $(T^2)^j$ converge strongly to the projection onto this kernel. Applied to $x\Omega$, the corresponding averages of $\Phi_I^{2j}(x)$ are bounded in operator norm. Any ultraweak cluster point is fixed by $\Phi_I^2$ by normality and telescoping. Its vacuum vector is the projected vector. Vacuum cyclicity for $\mathcal A(I)$ gives the asserted equality. The converse inclusion is immediate.
2. On $\mathcal B(I)$ the channel has itself as its completely positive inverse. It preserves products there. In detail, the Schwarz inequality for $\Phi$ followed by $\Phi$ again gives both inequalities for $\Phi(x^*x)$ and $\Phi(x)^*\Phi(x)$ on this subalgebra. Polarization gives multiplicativity. Thus it acts as a vacuum-preserving automorphism of the subnet. On its vacuum space the implementing unitary is the restriction of $T$.
3. By [Carpi, Kawahigashi, Longo and Weiner, Theorem 7.4](https://arxiv.org/pdf/1503.01260#page=57), $\mathcal B$ corresponds to the unitary subalgebra $U=V\cap\ker(I-T^2)$. It contains the conformal vector and $N$. [Theorem 7.1](https://arxiv.org/pdf/1503.01260#page=55) identifies its vacuum net, and [Theorem 6.9](https://arxiv.org/pdf/1503.01260#page=53) applied to $U$ makes the restricted symmetry a VOA automorphism. Consequently $f(N,N,N)=0$, since this scalar changes sign under the automorphism. The real weight-two primary part of $U$ is closed under $*$ and contains $N+B$.
4. If $n\ge62780$, the dimension estimate gives $U_2=V_2$. Here we use [generation by weight two](../Notes/Orbifold-next.md#classical-inputs), with the Casimir hypotheses explained there and [Tuite–Van, Proposition 4.4 and Section 5](https://arxiv.org/pdf/1401.5229#page=11). Thus $U=V$. Hence $T^2=I$, and vacuum separation gives $\Phi^2=\mathrm{id}$ on every interval. This makes $\Phi$ an automorphism of order two.

**Why 96,257 matters.** By the project's [involution argument](../Notes/Three-involutions.md#first-fact-an-involution-gives-currents-or-one-half-weight-state), an involution has trace 4,372 or 276 on the full 196,884-dimensional space. The corresponding negative dimensions are 96,256 and 98,304. Negating 96,257 independent primary directions excludes the former. The same argument would then identify Moonshine. This final implication relies on that earlier proposal.

**An irreversible channel in Moonshine.** On Moonshine let $z$ be the Leech grading sign and $h$ a noncentral involution in the [extraspecial subgroup of its centralizer](https://arxiv.org/pdf/2206.15391#page=17). Such elements exist since the quadratic form on the quotient has dimension 24 and isotropic nonzero vectors. The elements $h$ and $zh$ are conjugate by nondegeneracy of the commutator. The UCP average of the automorphisms $z$ and $zh$ has implementation $z(I+h)/2$, which kills the negative part of $h$. Its exact negative space at weight two is the joint $z=-1,h=+1$ space of dimension

$$
(196884-276+\mathrm{tr}(h)-\mathrm{tr}(zh))/4=49152.
$$

The sign trace 276 follows from the FLM split $98580-98304$. The automorphisms act unitarily by [CKLW Theorems 8.15 and 6.9](https://arxiv.org/pdf/1503.01260#page=65). Thus a universal sufficient cutoff for reversibility lies between 49,153 and 62,780 inclusive.

## Can repeated small steps produce a sign directly?

Fix the theory and $\varepsilon>0$. Consider finite products of compatible channels whose individual implementations on the complex primary space satisfy $\|T_j-I\|_{\mathrm{op}}\le\sqrt3-\varepsilon$. Even a limit of such products cannot be a nonidentity symmetry.

**First, different symmetries are separated by at least $\sqrt3$.** Compare their quotient $g$ with the identity. If the distance is smaller, the principal angles on its eigenvectors lie strictly between $-2\pi/3$ and $2\pi/3$. Whenever the complex multilinear cubic is nonzero on three eigenvectors, their angles sum to a multiple of $2\pi$, hence to zero. Scaling all angles by a common real parameter would give a continuous orthogonal family preserving the cubic. Conjugate eigenvectors have opposite angles, so this preserves the real form. The [infinitesimal stabilizer calculation](../Notes/Local-algebra-next.md#remove-the-rotations) excludes every nonconstant such family. Indeed a skew generator would satisfy $2K(L)=L$, but the only possible eigenvalues there are $845/13858$ and $-1/13858$.

**Next, a large loss in any prefix cannot be repaired.** The set of channel matrices on the primary space is compact by [Theorem 4.10](https://arxiv.org/pdf/2204.14105#page=10). Matrix entries are continuous by approximating vectors by local vacuum vectors and using contractivity. Its unitary matrices come from symmetries. In fact the channel has a compatible adjoint by [Lemma 4.5](https://arxiv.org/pdf/2204.14105#page=9). If the matrix is unitary, both compositions with the adjoint fix weight two. By the fixed-space argument and generation above both compositions are the identity.

If products converge to a unitary, every prefix has least singular value at least that of the product, since all remaining factors are contractions. Thus all prefixes approach the unitary set uniformly by compactness. Take neighborhoods of radius less than $\varepsilon/3$ around the finitely many unitary matrices. Successive prefixes are at distance at most $\sqrt3-\varepsilon$, so once all prefixes lie in these neighborhoods they cannot pass from one to another. They start at the identity.

This obstruction concerns direct composition. An average can still yield a projection from which a sign is recovered by $2E-\mathrm{id}$. The [local probability test](LocalDisturbance.md) uses exactly that distinction.

## A finite test on the multiplication table

For a real subspace $N$ of dimension at least 96,257 form

$$
B=N*N,\qquad O=N+(N*B),\qquad E=B+(B*B).
$$

An orthogonal sign preserving the table and negating $N$ exists if and only if

$$
f(O,O,O)=0,\qquad f(O,E,E)=0.
$$

The requirements are necessary by the sign rule. For sufficiency the first implies $f(N,N,N)=0$, so $W=N+B$ has codimension at most 4,697. We show $W*W=P$.

For unit primary $z$ set $F=F_z$, $q=f(z,z,z)$, $S=\|Fz\|^2$, $r=\operatorname{rank}F$. The primary traces give $\operatorname{tr}F=0$, $\operatorname{tr}F^2=A$, $\operatorname{tr}F^3=899q$ and $\operatorname{tr}F^4=(644/3)S+2050/9$. The two bounds in [Slope](Slope.md#the-sharp-bound) give $S\le16$ and $S-q^2\le8$. Indeed these hold even before dropping the squared stress component $1/3$.

List the nonzero eigenvalues $\lambda_i$ with multiplicities. The vectors $(1)_i$ and $(\lambda_i)_i$ are orthogonal. Project $(\lambda_i^2)_i$ on both to get

$$
\frac{A^2}{r}+\frac{899^2 q^2}{A}\le\operatorname{tr}F^4 .
$$

Since $644/3>899^2/A$, this yields

$$
\frac{A^2}{r}\le(644/3)16+2050/9-8\cdot899^2/A,
\qquad r\ge665337006178/70553995>9430 .
$$

The rank of a slice vanishing on $W\times W$ would be at most $2\cdot4697=9394$. Thus $W*W=P$ already, even without adjoining $W$. Indeed a unit vector perpendicular to $W*W$ would have just such a slice.

Now $O+E$ contains $W*W$. The first test gives $O\perp B$ since $N\subset O$. The second gives $O\perp B*B$ since $B\subset E$. Therefore $P=O\oplus E$ orthogonally. Give $O$ the negative sign and $E$ the positive sign. The tests eliminate exactly the cubic coefficients with an odd number of negative inputs. This is the unique extension since $N$ generates. Fixing the stress direction gives a sign of the full weight-two multiplication table.

Counting leaves in products of vectors from $N$, the two conditions involve at most nine and eleven leaves, respectively. This bounds product length. Searching over subspaces can still be expensive. If already $B=N^\perp$, only $f(N,N,N)=0$ and $f(N,B,B)=0$ are needed. The step from a table symmetry to a VOA symmetry uses the separate [proposed lifting argument](../Notes/Orbifold-next.md#consequence-for-recognition). The channel result does not need that step.

### Checking the rank inputs

[Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16) give the coefficients and the general holomorphic case. The latter remark is important because the corollary alone is stated for Moonshine. In the stress-unit basis the off-diagonal coupling of full multiplication by a primary $x$ is $x/\sqrt3$. Thus the full second trace loses $2/3$, the third loses $q$, and the diagonal fourth loses $4S/3+2/9$. The full fourth is $216(S+1/3)+156$. These give the primary constants above. The mixed fourth yields the symmetric spectrum in [RankIdentity](RankIdentity.md#recovering-the-two-traces), with an additional division by $A$ for the normalized $K$.

For completeness the full cubic maximum $M$ gives a Virasoro vector of central charge $8/M^2$ at its maximizing unit vector after scaling by $2/M$. [Friedan, Qiu and Shenker, Theorem 1](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf) gives $M\le4$. Norton's inequality follows from the mode norm in [PottsSquare](PottsSquare.md#what-the-remainder-measures). Here are details for the slope bound used in the rank estimate. Maximize $h=(x^2,y)$ over orthonormal real pairs in full weight two. Write $q=(x^2,x)$. Rotating the pair at a maximum gives $(xy,y)=q/2$. For $h>0$ one has $x^2=qx+hy$ and Norton gives $(y^2,y)\ge h-q^2/(4h)$. The two unit vectors $(y\pm x)/\sqrt2$ then give $4h-q^2/(4h)+5|q|/2\le8\sqrt2$. Since $|q|\le4$, this precludes $h>2\sqrt2$.

**What remains open.** A finite criterion for checking a proposed space does not construct that space. Similarly, the first bound shows why a channel would have to be reversible once it reverses enough directions. The [local probability test](LocalDisturbance.md) asks for a process without any prescribed action on a particular vector. Its existence also remains open.
