# From symmetric matrices to perpendicular axes

[Eight flat directions](FlatDirections.md) · [Selection rules](FlatModes.md#conventions-and-selection-rules) · [Arithmetic](flat_directions.py)

**Proposed classical argument for review · 12 December 2026.** Suppose the real weight-two algebra $B$ of the [theory in question](FlatDirections.md#statement) contains the real symmetric matrices $J$ of order 24, with product $ab+ba$ in matrix notation and inner product $\operatorname{tr}(ab)/2$. We derive two orthogonal Ising vectors directly. We assume no embedding of a Heisenberg vertex operator algebra.

The idea is to examine the other 196,584 dimensions. If the energy contributions from the 24 coordinates can change under multiplication by a matrix, the changes must be very specific. A trace shows that some states have a different pattern. One of them must carry all its energy along a single line after an orthogonal change of coordinates.

## An identity on the orthogonal complement

Use the diagonal units $e_i$ and symmetric off-diagonal units $x_{ij}$ in $J$. The $e_i$ are mutually orthogonal charge-one stresses with sum $\omega$ by total charge. Their Virasoro actions commute since energy zero implies vanishing translation. Put $W=B\cap J^\perp$, invariant under multiplication from $J$ by symmetry of the cubic form. Write $H_i$ and $X_{ij}$ for the actions on $W$, and $D_i=(e_i)_0$ for the partial translation. A joint eigenvector in $W$ has nonnegative energies $h_i$ summing to two and is primary for every $e_i$.

For distinct $i,j,k$ take

$$
 a=x_{ij},\quad b=x_{ik},\quad c=x_{jk},\qquad
 A=X_{ij},\quad B_0=X_{ik},\quad C=X_{jk}.
$$

We use subscript modes $a_n=a_{(n)}$. First $a_0 b=D_j c$. Both sides have squared norm two. For the left use $[a_2,a_0]=(a^2)_1$ and $(a^2,b^2)=2$. For the pairing apply the first positive Virasoro mode of $e_j$ to $a_0 b$. The result is $(D_ja)_2b+2a_1b=2c$, since the first term is $(1-0-1)c=0$ by the energy commutator.

The next identity is in ambient grade four,

$$
 a_{-1} b=2(e_i)_{-1}c+\tfrac12 D_j^2c . \tag{1}
$$

The left squared norm is 5 by $[a_3,a_{-1}]=2(a^2)_1+I$. The terms on the right have distinct $i$-energies and squared norms 2 and 3 by the charge-one Virasoro commutators. To check the pairings, write $L_n^{(s)}=(e_s)_{n+1}$. Then

$$
\begin{aligned}
 L_2^{(i)}(a_{-1}b)&=(D_i a)_2b+3a_1b=c,\\
 L_1^{(j)}(a_{-1}b)&=(D_j a)_1b+2a_0b=3D_jc .
\end{aligned}
$$

The derivative terms are $(0-1-1)c$ and $(2-0-1)D_jc$ by the respective energy commutators. Applying $L_1^{(j)}$ once more gives $6c$. Thus the pairing with the right side of (1) is $2+3=5$. Positivity proves the identity.

On $W$ write $\delta C=[H_j,C]$. The grade-preserving modes of $D_jc,D_j^2c$ are $(\delta-1)C,(\delta-2)(\delta-1)C$. Every $v\in J$ kills $W$ at modes $n\ge2$ by grading, $V_1=0$ and orthogonality. Thus the normal product formula gives

$$
 o(a_{-1}b)=B_0A+[b_2,a_0]=B_0A+(1-\delta)C.
$$

Indeed $b_0a=D_kc$ and $[H_k,C]=-[H_j,C]$. Similarly $o((e_i)_{-1}c)=H_iC$ since the fields commute. Substitute in (1) and take adjoints to get

$$
 \begin{aligned}
 B_0A&=2H_i C+\tfrac12(\delta^2-\delta)C,\\
 AB_0&=2H_i C+\tfrac12(\delta^2+\delta)C .
 \end{aligned} \tag{2}
$$

## How energies can change

Suppose $C$ has a nonzero component from one joint eigenspace to another, decreasing $h_j$ by $p>0$ and increasing $h_k$ by $p$. Only these coordinates can change since all other stresses commute with the field of $c$. Exchange $j,k$ to choose the orientation. The [charge-one selection rule](FlatModes.md#conventions-and-selection-rules), with insertion of energy one at either end, gives

$$
 h_j=H=(1+p)^2/4,\qquad h_k=L=(1-p)^2/4 .
$$

Take any spare index $i$ and project (2) onto this same change. In the first equation the coefficient of the component of $C$ is $2h_i+p(p+1)/2>0$. Thus $A$ must first transfer $p$ from $j$ to $i$, forcing $h_i=L$. In the reverse order $B_0$ would first have to lower the energy at $i$ by $p$, requiring $h_i=H$. This is impossible. Its coefficient must vanish,

$$
 0=2L+p(p-1)/2=(1-p)(1-2p)/2.
$$

At $p=1$ the total energy would be one. Therefore $p=1/2$. The only possible pattern allowing a change is one entry $9/16$ and 23 entries $1/16$.

## The second moment forces a common line

On $W$ each $H_i$ has trace of its square $3581-4-23=3554$ by the [charge-one trace](MixedMaximum.md#a-degree-seven-test). The trace identity uses commuting energies and holds for every $e_i$ independently of maximality. Here $J$ has one energy two and 23 energies one at $i$.

The pattern allowing a change has $\sum_i h_i^2=13/32$. The uniform pattern has $1/6$. But

$$
 24\cdot3554 > 196584\cdot13/32.
$$

Thus some joint eigenspace has neither pattern. It is invariant under every $X_{jk}$. There these operators commute by (2) for overlapping pairs, since $H_j$ acts by a scalar. For disjoint pairs the products at modes one and zero vanish, the latter by the squared norm $(x_{ij}^2,x_{kl}^2)=0$. This proves commutation in that case too.

Choose a common real unit eigenvector $z$ there. Its eigenvalue on multiplication by a matrix $U$ is $\operatorname{tr}(DU)$ for a real symmetric matrix $D$ with trace two and nonconstant diagonal. This same line works in all orthogonally rotated frames by linearity. On the line (2) gives

$$
 D_{ij}D_{ik}=D_{ii}D_{jk}\qquad(i,j,k\ \text{distinct}).
$$

Diagonalize $D$ and rotate any two unequal eigenvalues to make $D_{jk}\ne0$. Every eigenvalue outside this pair must vanish. If two nonzero eigenvalues remained, rotate one with a zero eigenvalue to eliminate the other. Thus $D=2vv^t$ for a unit $v$.

## Two Ising vectors

Let $a$ now denote the stress corresponding to $vv^t$. Then $az=2z$. The perpendicular unit vectors $a\pm z/\sqrt2$ have mean cubic 4, since $Q(a)=1$ and $(a,z^2)=2$. The [unitary upper bound](Slope.md#the-sharp-bound) is 4. Both directions therefore attain it. Halving them gives two perpendicular Ising vectors. The [two-Ising theorem](https://arxiv.org/pdf/1705.09022#page=10) identifies $V$ with Moonshine.

This argument only starts once the matrix table exists. The [flat-direction criterion](FlatDirections.md) is one way to produce it. Establishing its hypothesis in an arbitrary candidate remains open.

[Licenses and reuse](../../LICENSING.md)
