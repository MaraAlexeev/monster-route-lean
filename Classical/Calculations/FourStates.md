# Four states on two units of charge

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal for review, 15 December. Use the hypotheses and notation of [SmallSupport](SmallSupport.md), including unitarity. Take $C=2$.

**If at least four independent weight-two states have energy two for $a$, then the algebra $A$ contains one of the following configurations.**

1. Two perpendicular Ising vectors.
2. A real stress of charge $4/5$ or $6/7$.
3. A metric copy of the real symmetric matrices of order two with product $XY+YX$ and form $\operatorname{tr}(XY)/2$.

The conclusion up to this list is local. Identifying Moonshine then uses respectively [the two Ising argument](../Notes/Two-Ising-vectors.md), [TwoCharges](../AxisMoments/TwoCharges.md), and [OneToTwentyFour](../AxisMoments/OneToTwentyFour.md). These project arguments require their own review. No signed gap or classification of the subalgebra is used to get the list.

A single triangle can occupy three dimensions. The proof extends [TriangleAlgebra](../AxisMoments/TriangleAlgebra.md) to all possible minimum charges for the four-state test. The last case uses two different stationary points of a cubic on a sphere.

## 1. Seven small possibilities

Let $D=A\cap a^\perp$, choose a maximum $y$ of the cubic on the unit sphere of $D$, and put $T=(y^2,y)$. At $T=0$ we have configuration 3 as in SmallSupport. Otherwise put
$$
 r=6/[m(m+1)],\quad c=1-r,\quad T=4r/\sqrt{1-r^2},\quad
 p=(c/2)a+\tfrac12\sqrt{1-r^2}\,y .
$$
This is the stress of smallest charge in $A$. By SmallSupport, $3\le m\le9$. For a unit tangent eigenvector $x$ write $yx=-bTx$. Its $p$-energy $h=c-2rb$ is between $3c-2$ and one. The minimal-model list gives the following pairs $(h,b)$ by [exact arithmetic](four_states.py). Indices 5 and 6 give configuration 2 directly.

| Index | Pairs |
|---|---|
| 3 | $(0,1/2),(1/2,0),(1/16,7/16)$ |
| 4 | $(1/10,1),(7/16,7/16),(3/5,1/6)$ |
| 7 | $(3/4,2/3)$ |
| 8 | $(7/9,5/6)$ |
| 9 | $(4/5,1)$ |

## 2. Indices 4, 7, 8 and 9

At these four indices every tangent eigenvalue of multiplication by a maximizing unit vector is negative. If $b=1$ occurs, both $-y/2\pm\sqrt3 x/2$ are also maxima by the mean calculation of SmallSupport. The three maximizing vectors sum to zero. A nonzero direction perpendicular to them in $D$ would have its square pair negatively with each, impossible. Such a direction exists because $\dim D\ge3$. Thus $b=1$ is excluded.

Choose a tangent eigenvector $x$ with $x^2\in\langle a,y,x\rangle$. For index 4, if energy $7/16$ occurs, choose $x$ there. Its Virasoro self-fusion has possible highest weights $0,3/2$ only, by the [minimal fusion rule](../AxisMoments/TriangleSpectra.md). On weight two include also the descendant $p$. There are no other tangent outputs. In every remaining nonempty case only one tangent energy remains. Maximize the cubic on its unit sphere to obtain the required $x$ by stationarity. Choose the sign for $d=(x^2,x)/T\ge0$.

The three-space is closed. In the $y,x$ plane the cubic divided by $T$ is
$$
         u^3-3buv^2+dv^3,\qquad u^2+v^2=1.
$$
Thus every stationary point on this circle is stationary on the whole sphere in $D$. Besides $v=0$ the stationary equation reads
$$
       (1+2b)u^2-duv-bv^2=0 .
$$
At the solution $u=-s<0,v>0$, one has $(1+3b)s^2\le b$. The new critical value from the first coordinate is
$$
 T'=T(b/s-(1+b)s)\ \ge\ 2T b^{3/2}/\sqrt{1+3b}>0.
$$
Its stress has index $n\ge m$ and $T'=4r_n/\sqrt{1-r_n^2}$ with $r_n=6/[n(n+1)]$. The perpendicular eigenvalue of projected multiplication in the plane is $-T(1+b)s$ by subtraction from the trace. Consequently its energy $h'$ for that stress satisfies
$$
 (1-h')^2=r_n^2+(1-r_n^2)b(1+b)T^2/4,\qquad h'<1 .
$$
This follows on substituting the expression for $T's$. The exact check tests the finitely many $n>m$ allowed by the lower bound on $T'$ against the weight list. There is no match.

Thus $T'=T$ and $s=b/(1+b)$. The product of the two roots in $u/v$ is $-b/(1+2b)$. On the other line $u^2=1/(2+2b)$, and the squared critical value is $T^2(2b-1)^2(1+b)/2$. This is nonzero for the four remaining pairs $(m,b)=(4,7/16),(4,1/6),(7,2/3),(8,5/6)$. In each case it lies strictly between consecutive allowed squared values by the exact check, a contradiction.

## 3. One local Ising vector

At index 3 put $f=a-p$, a stress of charge $3/2$. If the zero space for $p$ in $A$ has dimension at least two, it is the energy-two algebra of $f$ in $A$. Split $f$ by maximizing the centered cubic there as in SmallSupport. Its smaller part has charge at most $3/4$, hence $1/2$ or $7/10$. The first gives a perpendicular Ising pair, and the second leaves charge $4/5$.

We may therefore assume the zero space is just $\mathbb R f$. The rest of the tangent space splits into $X,Y$ at $p$-energies $1/2,1/16$. By the Ising fusion rules $XX$ lies in the span of $a,y$, $XY\subseteq Y$, and $YY$ is perpendicular to $Y$. For any unit $x\in X$ we have $x^2=2a$ since $yx=0$. If $\dim X\ge2$ two orthonormal elements of $X$ and $a$ give configuration 3 by polarization.

In the remaining case $Y$ is nonzero. For one-dimensional $X$ choose a unit $x$ there and a unit eigenvector $z\in Y$ for $L_x$. If $X=0$, omit $x$ below. The space spanned by $a,y,x,z$ is closed by the fusion and eigenvector rules. Write $xz=T d z$ with $d\ge0$ by orienting $x$, taking $d=0$ in its absence. On the $y,x,z$ unit sphere the cubic divided by $T=4/\sqrt3$ is
$$
       u^3-3buw^2+3dvw^2,\qquad b=7/16 .
$$
Here $v=0$ if $x$ is absent.

We show this sphere always contains a forbidden stationary value. For a positive stationary value $\lambda$ of the divided cubic write $(u,v,w)=\lambda(t,l,\sqrt R)$. The equations with $w>0$ are
$$
 R=t(t-1)/b,\qquad l=dR,\qquad 1+2bt=2d^2 R.
$$
Conversely any solution with $R>0$ gives a stationary point upon normalizing. Its inverse squared value is
$$
 N(t)=\lambda^{-2}=t^2+R+d^2 R^2=t(7t^2+24t-24)/7 .
$$
The charge of its stress is $1-1/\sqrt{1+3N(t)}$. Hence
$$
 N(t)=N_n=\big((n(n+1)/6)^2-1\big)/3,\qquad n\ge3.
$$

For $d=0$ take $t=-8/7$. Then $N_4<N(t)<N_5$, impossible. For $d>0$ the two roots lie in $(-8/7,0)$ and $(1,\infty)$. Denote the first by $t$. The other is $t'=8(1-t)/(7t+8)$ by the quadratic equation. On $[-8/7,0]$ the polynomial $N$ is strictly decreasing and below $N_5$. So $N(t)=N_3$ or $N_4$. Either choice makes the other stationary value impossible.

| $N(t)$ | Interval for $10^4t$ | Strict bounds on $N(t')$ |
|---|---|---|
| $N_3$ | $(-2387,-2386)$ | $N_4,N_5$ |
| $N_4$ | $(-6452,-6451)$ | $N_9,N_{10}$ |

These are rational endpoint evaluations since $t'$ decreases with $t$ and $N$ increases on $[1,\infty)$. This proves the list of configurations.

## Scope

The hypothesis counts states, including the stress itself, below a specified local stress. It does not follow from the dimension of the ambient weight-two space alone. No existence of the local stress or new result in the literature is claimed. In particular an ordinary oscillator plane with no lattice states contributes only three states in its matrix algebra. The four-state condition is sufficient and is not asserted to be necessary for that particular plane to yield coordinates.
