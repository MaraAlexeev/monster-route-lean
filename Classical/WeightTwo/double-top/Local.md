# A sharp gap for the slope test

Work on the real weight-two space of the proposed theory, with product $xy=x_{(1)}y$, $Q(x)=(x^2,x)$ and $a(x)=\|x^2-Q(x)x\|$ for unit $x$.

**Local theorem.** A single value
$$
a(x)>\sqrt{1270/161}=2.808593733\ldots
$$
forces the double top. This improves the [earlier sufficient bound of 2.81](../../AxisMoments/Slope.md). It applies equally to the second eigenvalue of multiplication by any unit vector, since the odd cubic has a zero in the leading plane.

More precisely, if there is no perpendicular Ising pair, every stationary value of $a$ at least $2.8084$ equals $\sqrt{1270/161}$ and is supported on a five-dimensional Norton–Sakuma algebra of type 4B. The numerical bound is sharp for this local method. That algebra by itself realizes equality without a perpendicular Ising pair. No trial VOA violating the hypotheses is inferred.

## Locating the pair

Maximize $a$ if necessary. At a stationary $x$ with $a=a(x)\ge2.8084$, put $b=Q(x)$ and $y=(x^2-bx)/a$. The orthonormal pair is stationary for $(x^2,y)$, since $y$ achieves its fiber maximum. Varying $x$ out of the plane and rotating the pair gives
$$
x^2=bx+ay,\qquad xy=ax+(b/2)y .
$$
Set $X=\sqrt2 x$, $Y=\sqrt2 y$, $k=\sqrt2 a$, $\lambda=\sqrt2 b$. Then
$$
 X^2=\lambda X+kY,\qquad XY=kX+(\lambda/2)Y,
 \qquad C=(X^2,Y)=2k>7.943.
$$

Here are the details of the small change in the [slope estimate](../../AxisMoments/Slope.md#two-nearby-axes). Put $u=(Y+X)/2$, $v=(Y-X)/2$, $D=8-Q(u)-Q(v)$. By equation (1) there,
$$
 D-D^2/(4C)\le8-C,\qquad 0\le D\le16 .
$$
Concavity on $[.0572,16]$ gives $D<.0572$. Also $|5\lambda/4|=|Q(u)-Q(v)|\le D$, so $|\lambda|<.046$. Each component of $Q>4-.0572$ contains a normalized Ising direction $p$ by the [unitary gap](https://www.physics.rutgers.edu/~friedan/papers/Commun_Math_Phys_107_535_1986.pdf). On $p^\perp$ multiplication has spectrum in $\{0,1/8,1\}$. At distance $r\le.156$ the loss is at least $(3-3r^2/4-4r)r^2$, which exceeds $.0572$ on the boundary. Thus $u=p+l$, $v=q+m$ for distinct normalized Ising directions, with $\|l\|^2+\|m\|^2<.156^2$.

Write $P=p-q$, $R=p+q$, $d=X-P$, $z=Y-R$, $T=\|d\|$, $Z=\|z\|$, $\alpha=(p,q)$. Then $T^2+Z^2<.221^2$. With $A=L_p-3pp^t$, $B=L_q-3qq^t$, the [same expansion](../../AxisMoments/Slope.md#excluding-every-positive-overlap) gives
$$
 8-C\ge4\alpha+2(pq,z)+2Z^2+3T^2
     -T\sqrt{T^2+4Z^2}-4ZT^2-.037(T^2+Z^2).
$$
Indeed $A,B$ are positive contractions, $(A+B-I)^2+(A-B)^2\le I$, and the discarded axis error is at most $3(\|l\|^2+\|m\|^2)^2$. Bound the square-root term first by $2T^2+9Z^2/16$, then by $1.5T^2+.8Z^2$. The last five terms are therefore bounded below by **each** of
$$
 1.4 Z^2,\qquad 1.16Z^2+.57T^2 .
$$

If $\alpha=0$, $p/2,q/2$ are perpendicular Ising vectors, so $e=(p+q)/2$ has charge one and both $p,q$ have energy two. Otherwise write $pq=\gamma R+w$, $w\perp R$, $\gamma=4\alpha/(1+\alpha)$. Since $(R,z)=-\alpha-Z^2/2$, the first bound yields
$$
 .057>8-C\ge 4\alpha-2\gamma\alpha-\|w\|^2/(1.4-\gamma).
$$
For $\beta=(q,\tau_{p/2}q)$ the Ising spectrum gives
$$
 \|w\|^2=4\alpha+12\alpha^2-7(1-\beta)/128-32\alpha^2/(1+\alpha).
$$
The [pair table, Lemma 10.2](https://arxiv.org/pdf/2101.10315#page=39) gives $(256\alpha,256\beta)$ in
$$
 (4,4),(5,13),(6,6),(8,0),(13,13),(32,256),(4,32).
$$
The first six lower bounds exceed $.0576$. The only survivor is $(4,32)$, type 4B. The second bound now gives
$$
 .057>4\alpha-2\gamma\alpha+(1.16-\gamma)Z^2-2\|w\|Z+.57T^2 .
$$
Completing the square gives $T<.1$. Also $Z<.17$ since $\|w\|<.1$, $1.16-\gamma>1.09$ and the quadratic already exceeds $.057$ at $.17$ and increases thereafter.

## Why no outside component survives

Let $O,E$ be the odd and even subspaces for the symmetry exchanging $p,q$ **inside** their 4B algebra. Then $P\in O$, $R\in E$, $OO\subset E$, $OE\subset O$. No extension of this symmetry is needed. Orthogonally project $X,Y$ to $X_o\in O$, $Y_e\in E$ and put $i=X-X_o$, $j=Y-Y_e$, $s=\|i\|$, $t=\|j\|$.

Test the equation for $XY$ against $i$ and the one for $X^2$ against $j/2$. Since $(X,Y)=(X_o,Y_e)=0$, the sum is
$$
 ks^2+(k/2)t^2=(Y_e,i^2)+2(X_o,ij)+\tfrac32(i^2,j)-(\lambda/2)(i,j).
$$
Replacing $Y_e$ by $R$ and $X_o+3i/4$ by $P$ costs at most $4Zs^2+8Tst$, since $\|X_o+3i/4-P\|\le T$ and $\|uv\|\le4\|u\|\|v\|$ by the cubic and Norton bounds. In $(R,i^2)+2(P,ij)$ the contractions $A,B$ contribute at most $2s^2+2st$. Write $h=(p,i)=(q,i)$ and $l'=(p,j)=-(q,j)$. The discarded rank-one terms contribute
$$
 6h^2+12hl'\le6(h+l')^2\le\tfrac32(Zs+Tt)^2 ,
$$
because $2(h+l')=(R,i)+(P,j)=-(z,i)-(X_o-P,j)$. Consequently
$$
 (k-2-4Z-1.5Z^2)s^2+(k/2-1.5T^2)t^2
 \le (2+.023+8T+3ZT)st .
$$
The quadratic form is positive definite even at $k=3.97$, $Z=.17$, $T=.1$. Thus $i=j=0$.

## The remaining two-dimensional calculation

In the [4B table, Table 1](https://www.degruyterbrill.com/document/doi/10.1515/jgt-2012-0048/pdf#page=5), scale multiplication by four so the norm-one axes square to four times themselves. Use the central axis $r$ and orthonormal pairs $u_1,v_1$ and $u_2,v_2$. The four other axes are
$$
 r/8+(\sqrt{35}/8)u_i\ \pm\ (\sqrt7/4)v_i ,
$$
with $p,q$ the two plus choices. These equations define the new basis from the axes. Direct substitution gives, with $a_0=4\sqrt{5/7}$ and $b_0=3\sqrt{5/7}$,
$$
 r^2=4r,\quad ru_i=0,\quad rv_i=v_i,\quad
 u_i^2=a_0u_i,\quad u_iv_i=b_0v_i,\quad v_i^2=r+b_0u_i ,
$$
and products between different pairs vanish. The symmetry just swaps the indices. As $X\in O$,
$$
 X=c(u_1-u_2)+d'(v_1-v_2),\qquad c^2+(d')^2=1 .
$$
The cubic vanishes there. Writing $h=c^2$ gives
$$
 a(x)^2=\|X^2\|^2/4
 =(1-h)^2+\frac5{14}(3+h)^2+\frac{90}7h(1-h)
 =\frac{1270}{161}-\frac{23}2(h-13/23)^2 .
$$
Stationarity excludes both endpoints by the height bound and thus requires $h=13/23$. This proves the gap. Conversely this choice really attains equality in the 4B algebra. [Castillo-Ramírez, Proposition 3.11](https://www.degruyterbrill.com/document/doi/10.1515/jgt-2012-0048/pdf#page=16) shows its only norm-one axes are the five displayed, all mutually nonorthogonal.

**First unresolved step.** Produce a direction above the strict threshold from holomorphicity and the gap at weight one. No lower bound of this strength follows here. The proof used the hypotheses only through the general local Ising and positivity rules. The [rational check](check_local.py) verifies the numerical inequalities and polynomial identity.

## A failed shortcut through the exceptional case

The tempting new signs in 4B give nothing beyond the central Ising sign. In the orthonormal notation above put
$$
 e=r/2,\quad f_i=\sqrt{7/20}\,u_i,\quad H=e+f_1+f_2 .
$$
The three commuting charges are $1/2,7/10,7/10$. The same table gives another decomposition $H=y+y'$ of commuting charges $21/22,52/55$ with
$$
 y=\frac7{22}r+\frac{\sqrt{35}}{22}(u_1+u_2)+\frac{\sqrt{14}}{11}(v_1+v_2).
$$
This can be checked by squaring, pairing and using $H y=2y$. The parity involutions of $y,y'$ on the *whole* VOA are respectively $\tau_e,1$.

Indeed $v_i$ has energies $(1/2,3/2)$ for $e,f_i$ and is primary by grading and orthogonality. The two factors are simple currents. [Virasoro fusion, Lam–Yamauchi (2.2)](https://arxiv.org/pdf/1311.2829#page=4) switches Ising energies $0,1/2$ and fixes $1/16$. It switches tricritical energies $0,3/2$ and $1/10,3/5$, fixing $3/80,7/16$. The sums of the energies before and after the switch must agree modulo one. To see this, the complementary translation of $v_i$ is zero by unitarity, so its modes preserve complementary energy and shift total energy integrally. Its field cannot annihilate a nonzero state identically, by associativity with a second $v_i$ and the vacuum coefficient. Thus the two switches occur together or both labels are fixed.

On the first kind of row the $H$ energy is in $\tfrac1{10}\mathbb Z$. On the fixed rows it is $11/80,43/80,75/80$ modulo one. Multiplying by $2640$ gives residues $0$ and $3$ modulo eight. In the other decomposition the two Kac weights are $(k^2-1)/528$ and $(l^2-1)/440$, so the same residue is
$$
 5(k^2-1)+6(l^2-1)\pmod8 .
$$
Residue zero forces both $k,l$ odd, and residue three forces $k$ even and $l$ odd. The parity signs are $(-1)^{k-1},(-1)^{l-1}$ by the fusion rule. Since the same total energy determines both sign decompositions, simultaneous diagonalization of the two different frames is unnecessary.
