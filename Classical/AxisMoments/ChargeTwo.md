# A fourth-trace bound excludes the repaired charge-two spectrum

[Overview](../FirstGap.md) · [Exact check](check_charge_two.py)

**13 December 2026 · AI-generated argument for human review**

Assume exactly the positive primary table and mixed traces of [SharpSign](../Notes/SharpSign.md), including the repeated-input fifth trace. This uses no vertex algebra hypothesis.

**Claim.** No charge-two stationary point can have the second spectrum in [MixedMaximum](MixedMaximum.md). This excludes every assignment of products on that spectrum, including at a saddle. Other charge-two spectra and the existence of an Ising direction remain open.

## A uniform bound on the mean square

Write $A=13858/3$, $N=196883$, $a=899/A$ and $b=A/N$. Let $P$ be any orthogonal projector on primary space of rank $d\ge268$. For an orthonormal basis $v_j$ of its range define $w=d^{-1}\sum_j v_j*v_j$ and $t=\|w\|$. We prove $t<1.69$.

For a full unit vector $v$ maximize $m=\|v^2\|$ on the sphere. At a maximizer $v(v^2)=m^2v$. Setting $y=v^2/m$ gives $m^2=\|vy\|^2\le(v^2,y^2)\le 4m$ by Norton and the full cubic bound of SharpSign. Thus on a primary unit $u$, $z=\|u*u\|^2\le16-1/3=47/3$.

If $w\ne0$ put $u=w/t$. The useful residual is

$$
R=F_u^2-aF_{u*u}-bI-12uu^t.
$$

The first two subtractions remove orthogonal projections onto multiplication matrices and the identity. The remaining diagonal entry on $u$ before the last subtraction is $(1-a)z-b$. The fourth trace gives

$$
\|R\|_F^2=(644/3-899a)z+2050/9-Ab-24((1-a)z-b)+144 <584.
$$

The coefficient of $z$ is positive. In particular the same residual bound works for every primary unit $u$.

For every $v$, $\operatorname{tr}(P F_v)=d(w,v)$. Cauchy–Schwarz on the $d$ columns gives $dt^2\le\operatorname{tr}(P F_u^2)$. Taking the trace of the residual against $P$ yields

$$
t^2\le a\sqrt{47/3}\,t+b+12/d+\sqrt{584/d}.
$$

At $d=268$ and $t=1.69$ the left side already exceeds the right side and their difference is increasing in $t$. This proves the bound. It also bounds the mean of the top $d$ eigenvalues of any unit primary slice, by taking that spectral projection.

## The exact lower bound

Let $h_i=i/9$ for $0\le i\le8$ and suppose their transverse multiplicities are

$$
d=(11150,149596,268,10480,21172,292,292,3220,412).
$$

Take $x=e-\omega/12$, $n=\|x\|^2=11/12$, $r_i=h_i-1/6$. Write $P_i$ for the transverse projector and $s_i$ for the sum of primary squares over its orthonormal basis projected perpendicular to $x$. Put $G_{ij}=(s_i,s_j)$ and $M_{ij}=\sum_k W_{ijk}$ with the symmetric sums of squared triple products of MixedMaximum. Its six equations per $i$ are

$$
\sum_{j,k}r_j^p r_k^q W_{ijk}=B_{ipq},
\qquad (p,q)=(0,0),(1,0),(2,0),(1,1),(3,0),(2,1).
$$

Here $B_{ipq}$ is $d_i$ times the mixed trace after subtracting the $x$ row and column, computed by the existing function `rhs` in [mixed_maximum.py](mixed_maximum.py). The $W$ are nonnegative and $W_{0jk}=0$ for $j\ne k$ because multiplication by an energy-zero vector commutes with multiplication by $e$ by the equality case of Norton in SharpSign.

By [MatrixTest](MatrixTest.md), $\sum_i r_i^j s_i=0$ for $0\le j\le4$, so $G$ is supported on the span of the four shifts of $(1,-5,10,-10,5,-1)$ in nine slots. Indeed these vectors give fifth differences and are independent. Write $U$ for the $9\times4$ matrix with those columns. For $k=\ell=-7/3$ or $k=h=155/3$ set

$$
\alpha_k=(899-k)/A,\qquad
 (C_k)_{ij}=\delta_{ij}d_i(r_i^2/n-k)
 -d_i d_j\big((A-k)/N+\alpha_k r_i r_j/n\big).
$$

The two spectral bounds for $K$ in MatrixTest read

$$
M+C_\ell\succeq\alpha_\ell G,\qquad M+C_h\preceq\alpha_hG.
$$

In particular $M$ here omits the $x$ contribution, which is included in $C_k$.

Use the rational constants in [charge_two_certificate.json](charge_two_certificate.json), dividing every entry other than `den` by `den`. The arrays `lower` and `upper` are the lower triangles of symmetric matrices $L,H$. Let $w_5$ denote `weight5`, $\eta_{ipq}$ denote `dual` in the order of the six equations, and $D$ have diagonal entries $1/d_2^2$ at 2 and $w_5$ at 5, all other entries zero. Exact elimination verifies

$$
L,H\succ0,\qquad U^t(D+\alpha_\ell L-\alpha_h H)U\succ0.
$$

Furthermore for each of the 129 allowed unordered triples the sum over its distinct permutations $(i,j,k)$ of

$$
H_{ij}-L_{ij}-\sum_{p,q}\eta_{ipq}r_j^p r_k^q
$$

is positive. With the trace pairing, the support of $G$ and the two spectral bounds therefore give

$$
\begin{aligned}
 \langle D,G\rangle
 &\ge \langle H,M+C_h\rangle-\langle L,M+C_\ell\rangle\\
 &\ge \sum_{i,p,q}\eta_{ipq} B_{ipq}
     +\langle H,C_h\rangle-\langle L,C_\ell\rangle
 > (1+w_5 d_5^2)\,(1.70)^2 .
\end{aligned}
$$

Since $w_5>0$, at least one of $\|s_2\|/268$ and $\|s_5\|/292$ exceeds 1.70. Both are bounded by the mean primary square norm above, a contradiction.

Run `python3 -B Classical/AxisMoments/check_charge_two.py` from the repository root. The script uses exact rational arithmetic, the standard library and the existing mixed trace evaluator. A numerical cutting-plane search found the coefficients. Verification does not require that search or its numerical output beyond the displayed certificate.
