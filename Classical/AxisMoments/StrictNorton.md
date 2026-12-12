# Strict Norton and the first two traces do not force even a first symmetry

[Overview](README.md) · [The earlier perturbation argument](../Notes/HairCriticalForcing.md) · [Exact bounds](strict_norton.py)

**Classical counterexample for review · 12 December 2026.** Which properties of Moonshine multiplication could force its first symmetry? We test dimension, the first two mixed traces and positivity of the obstruction to associativity. Even the full positive definite form on pairs allows an algebra whose only automorphism is the identity.

The counterexample is a finite-dimensional real algebra. It violates other identities of a vertex operator algebra. In particular, in the last section we show why its rank is too large for weight three.

Let

$$
d=196883,\qquad A=13858/3,\qquad \lambda=1/\sqrt3 .
$$

We construct real commutative algebras of dimension 196,884 with a positive invariant inner product, the prescribed unit, both mixed trace identities and a trivial automorphism group. Norton's inequality is strict on every pair with independent primary components. In the same examples, every proper real stress $p$ has irrational charge, and all its transverse energies lie strictly between zero and two. Here a proper stress satisfies $p^2=2p$ with $p\ne0,\omega$, its charge is $2(p,p)$ and the transverse energies are the eigenvalues of multiplication by $p$ on $\langle p,\omega\rangle^\perp$.

## A strict starting point

Take the orthogonal sum of the real spaces of traceless *complex Hermitian* matrices of sizes 258 and 361. Their dimensions are 66563 and 130320. Use the real trace metric and the cubic on each block

$$
f(X,X,X)=s_n\operatorname{tr}X^3,\qquad s_n^2=\frac{2nA}{n^2-4}.
$$

There are no mixed terms. The slice is $F_X=s_n P J_X P$ with $J_X Y=(XY+YX)/2$ and $P$ subtracting the scalar projection. On the full Hermitian space the trace and trace of square of $J_X$ for traceless $X$ are zero and $n\operatorname{tr}(X^2)/2$, by diagonalizing $X$. Removing the scalar line loses $2\operatorname{tr}(X^2)/n$ in the second trace. Thus

$$
\operatorname{tr}F_X=0,\qquad \operatorname{tr}(F_X F_Y)=A(X,Y)
$$

on the whole primary space. Adjoin a unit-length $w$ with multiplication $\lambda I$ and put $XY=F_XY+\lambda(X,Y)w$, $\omega=\sqrt{12}w$. With $L_x$ denoting multiplication these give exactly the first two [Norton–Matsuo traces](https://arxiv.org/pdf/math/0007169#page=16),

$$
\operatorname{tr} L_x=32814(x,\omega),\qquad
 \operatorname{tr} L_x L_y=4620(x,y)+5084(x,\omega)(y,\omega).
$$

For primaries $X,Y$, let $X_i,Y_i$ denote components. With the commutator measured in Hilbert–Schmidt norm, the Norton difference is

$$
(X^2,Y^2)-\|XY\|^2
 =\tfrac13\|X\wedge Y\|^2+
 \sum_i s_{n_i}^2\left(\tfrac14\|[X_i,Y_i]\|^2-\tfrac1{n_i}\|X_i\wedge Y_i\|^2\right).
$$

Indeed the unprojected Jordan calculation follows by expanding under trace. The two projected exterior squares are mutually orthogonal. Both costs $s_n^2/n=2A/(n^2-4)$ are below $7/50$, so the margin on orthonormal pairs exceeds $19/100$. Adding scalar parts to either input changes nothing. Strictness persists under small perturbations, by compactness on orthonormal pairs and the determinant-squared transformation law on their span. This implies $0<h<2$ for every transverse energy of a proper stress $p$, by applying strictness to $p$ and a transverse unit eigenvector, with difference $2h-h^2$.

In fact the associated form is positive definite on the entire exterior square of the primary space. For primary vectors define

$$
R(X\wedge Y,Z\wedge T)=(XZ,YT)-(XT,YZ)
$$

with the restored product. Polarizing the Jordan calculation directly gives

$$
R=\tfrac13 I+\sum_i s_{n_i}^2\left(\tfrac14 C_i^*C_i-\tfrac1{n_i}\pi_i\right),
$$

where $C_i(X\wedge Y)=[X_i,Y_i]$ with the real Hilbert–Schmidt metric and $\pi_i$ projects to the $i$th exterior square. For example $4\operatorname{tr}(J_X Z\,J_Y T-J_X T\,J_Y Z)=-\operatorname{tr}([X,Y][Z,T])$ by cyclicity. Thus the same margin works on every bivector, and keeps working with a slightly reduced margin after perturbation.

## Freedom to vary the cubic

Use the ordered Hilbert–Schmidt norm on tensors. On each block $\|F_X\|_{\rm op}\le s_n\|X\|<6\|X\|$ for $X\ne0$. Also

$$
K=\sum_i F_i\otimes F_i\succeq -19 I
$$

on the twofold tensor power, and $K$ vanishes on mixed blocks. To check this, first use a full orthonormal Hermitian basis $E_i$. Its entries satisfy $\sum_i (E_i)_{ab}(E_i)_{cd}=\delta_{ad}\delta_{bc}$, since it is a trace-dual complex basis of all complex matrices. Under complexification, $\sum J_{E_i}\otimes J_{E_i}$ is one fourth the sum of four operators. The two simultaneous left or simultaneous right actions swap the row or column indices. The left-right and right-left actions are positive. For instance the left-right one sends $e_{ab}\otimes e_{cd}$ to $\delta_{ad}\sum_k e_{kb}\otimes e_{ck}$. Thus the lower bound is $-1/2$. Removing $I/\sqrt n$ costs $1/n$. Now compress and multiply by $s_n^2$. This proves the claim.

Here is the normal-space calculation from [the earlier perturbation argument](../Notes/HairCriticalForcing.md) with these constants. The normals for the two trace constraints are

$$
N(H,l)_{ijk}=\operatorname{Sym}(H_{ia}f_{ajk}+l_i\delta_{jk}),
$$

with $H$ symmetric and Sym averaging permutations. Expand to get

$$
3\|N\|^2=A\|H\|^2+2(H,K H)+(d+2)\|l\|^2+4(H,F_l).
$$

The last term in absolute value is at most $40\|H\|^2+(A/10)\|l\|^2$. Hence $\|N\|^2\ge1500\|H\|^2+65000\|l\|^2$. In particular the constrained cubics form a smooth manifold locally. For any subspace $U$ of dimension $r\le3$, projection of $N$ onto symmetric tensors with at least two positions in $U$ has norm at most

$$
\sqrt{3r}(6\|H\|+\|l\|).
$$

For two specified positions use the slice norm bound in a restricted position carrying an index of $f$, summing over its $r$ coordinates. Each metric term costs at most $\sqrt r\|l\|$. Then use all three choices of position pairs. This bound is strictly below $\|N\|$ if $N\ne0$, so the tangent space projects onto that entire tensor subspace. This holds uniformly nearby by compactness.

## Breaking all symmetries

Take $x$ on the primary unit sphere. A stress with nonzero primary part can be written $p=t w+s x$ with $s>0$. The two scalar conditions are $\lambda(t^2+s^2)=2t$ and $2\lambda t+s b=2$, where $F_x x=bx$. Here $s>0$ implies $0<t<2/\lambda$. Thus $x$ is a critical point of the primary cubic and its critical value $b$ determines the charge by $2(p,p)=12(1-b/\sqrt{b^2+4/3})$.

A generic nearby constrained cubic on the primary sphere has only nondegenerate critical points, pairwise distinct critical values and no rational proper charges. For the first assertion, varying the constrained cubic moves its spherical gradient freely by the preceding surjectivity with $U=\mathbb R x$. Apply [Sard's theorem](https://math.berkeley.edu/~jchaidez/materials/reu/lee_smooth_manifolds.pdf#page=147) to the projection of the smooth critical incidence onto the parameter manifold. Specifying a value adds an independent equation, so the incidence with any prescribed value projects to a null set. Avoid zero and the countably many values corresponding to rational proper charges, by the charge formula above. In each Morse chart the finitely many critical points continue smoothly, and equality of critical values at two nonantipodal points has nonzero differential by the two-dimensional restriction. Antipodal ties at zero were excluded.

In such a Morse chart with unique maximizing primary $x$, the transverse symmetric operator $F_x|_{x^\perp}$ can have simple spectrum on an open dense subset. For a repeated eigenvalue, choose two orthonormal eigenvectors $v,w$ and use $U=\langle x,v,w\rangle$. Vary $f(x,v,v)$ without varying $f(x,w,w)$ or $f(x,x,-)$ to first order. The maximizer has zero first variation by nondegeneracy. Thus the compression of the derivative to this repeated eigenspace is nonscalar, so the eigenvalue splits to first order. Indeed on the continuously varying spectral subspace for the cluster, after smooth orthogonal identification, the matrix is a scalar plus the parameter times that compression plus smaller order terms. Repeating finitely many times breaks all multiplicities without closing earlier gaps.

On this open set choose local unit eigenvectors $v$ smoothly. The equation $f(v,v,v)=0$ has nonzero differential at each such zero. Use $U=\langle x,v\rangle$ to vary $f(v,v,v)$ while keeping $f(x,x,-)$ and $f(x,v,-)$ unchanged to first order. Then $x$ and $v$ have zero first variation. Excluding these finitely many hypersurfaces leaves a nonempty open set, within which one can still avoid every rational proper charge. Every metric automorphism fixes the unit, hence the primary space, fixes its unique maximizing $x$, and preserves each transverse eigenline. It cannot reverse any one of them since its cubic value is nonzero. This proves triviality. In fact the full first trace recovers the metric here since $\operatorname{tr}L_z$ is a nonzero multiple of $(z,w)$ and $(xy,w)=\lambda(x,y)$.

## Which tests fail?

Already a normalized traceless part of a rank-one projector in the 258 block has cubic value $s_{258}(258-2)/\sqrt{258\cdot257}>5$. Also $\operatorname{tr}F_X^3/f(X,X,X)=A(n^2-12)/(2(n^2-4))\ne899$ on a block with $f(X,X,X)\ne0$, by the same diagonal calculation. Both defects persist locally. The example therefore violates both the [unitary cubic ceiling](Slope.md#the-sharp-bound) and the third mixed trace. The full cubic maximum already exceeds five at a primary vector.

There is a further failure in weight three. In the VOA, the [mode commutator](BabySquare.md#the-square-rule) represents the form $R$ as the Gram matrix of $X_0Y-\partial(XY)/2$. It would have rank at most $\dim V_3=21493760$, by the holomorphic character $j-744$. Here it has rank $\binom{196883}{2}$. Positivity and the rank restriction impose very different constraints. In fact [two rank bounds](RankIdentity.md) recover the full third and fourth trace identities and force local rigidity. Whether they force nontrivial symmetry remains open.

The [arithmetic check](strict_norton.py) verifies the constants and the trace defect. The symmetry-breaking step is an existence argument by perturbation.

[Licenses and reuse](../../LICENSING.md)
