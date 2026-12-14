# From a shared energy to the Monster

Let $B$ be the real weight-two space with multiplication $xy=x_{(1)}y$, positive invariant form and total stress $\omega$. A direction in the question means a real state $e$ satisfying $e^2=2e$ and $\|e\|^2=1/2$. This defines a Virasoro stress of central charge one. The coincidence asks for two linearly independent solutions of $ex=2x$.

## Why that would be enough

For unit $x$, the cubic $Q(x)=(x^2,x)$ has maximum $M\le4$. Indeed at a maximum $x^2=Mx$ with $M>0$, so $2x/M$ is a Virasoro vector of charge $8/M^2$ by skew symmetry and $V_1=0$. The [unitary Virasoro list](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf#page=1) starts at $1/2$, then $7/10$. Thus any stationary value above $\sqrt{80/7}$ is 4. A maximizer at 4 gives an Ising vector $x/2$.

Suppose there is a unit $z\perp e$ with $ez=2z$. The two perpendicular unit vectors $p=e+z/\sqrt2$ and $q=e-z/\sqrt2$ have mean cubic
$$
\frac{Q(p)+Q(q)}2=Q(e)+\tfrac32(e,z^2)=1+3=4.
$$
Both attain 4. Squaring $p+q=2e$ now shows $pq=0$. Thus $p/2$ and $q/2$ are perpendicular Ising vectors. By [Abe, Lam and Yamada, Theorem A.1](https://arxiv.org/pdf/1705.09022#page=10), this identifies the VOA with Moonshine. Conversely a perpendicular Ising pair gives the required stress by addition. The known example comes from the shortest lines of the Leech lattice, as explained in [the earlier argument](../free-points/Coincidence.md).

## Why a steep cubic can work

The following details supply the preliminary inequality used in the slope proof. The weight-five note proves Norton's inequality $\|xy\|^2\le(x^2,y^2)$ by taking the squared norm of $w(x,y)$. It follows that $\|xy\|\le4\|x\|\|y\|$. Indeed maximize $\|x^2\|=N$ on the unit sphere. Stationarity gives $x(x^2)=N^2x$ and for $y=x^2/N$, $N^2=\|xy\|^2\le NQ(y)$.

Let $a=\|x^2-Q(x)x\|>0$, $b=Q(x)$ and $y=(x^2-bx)/a$. Put $h=(xy,y)$, $u=(y+x)/\sqrt2$, $v=(y-x)/\sqrt2$, $C=2\sqrt2 a$. Expansion gives
$$
F=Q(u)+Q(v)=\frac{3a+Q(y)}{\sqrt2},\qquad
\Delta=Q(u)-Q(v)=\frac{b+3h}{\sqrt2}.
$$
Since $\|xy\|^2\ge a^2+h^2$, Norton gives $aQ(y)\ge a^2+h^2-bh$. Use $h^2-bh=4h^2-(b+3h)h\ge-(b+3h)^2/16$ to obtain $F\ge C-\Delta^2/(4C)$. With $D=8-F$ we have $|\Delta|\le D$ and
$$
D-D^2/(4C)\le8-C.
$$
Thus a large transverse slope produces two nearly maximizing, exactly perpendicular directions. The remaining difficulty is to show that the nearby genuine maximizers are themselves perpendicular. The [local proof](Local.md) resolves this down to a sharp threshold for the local method.
