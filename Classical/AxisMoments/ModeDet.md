# Three matrix coordinates force an integral charge

[Applications to geometry](EqualDivisions.md#8-a-test-on-one-direction) · [Six-coordinate version](SixCoordinates.md)

**Classical research draft · 12 December 2026.** AI-generated argument for human review. The proof works on the algebraic direct sum of the finite grades. It requires no completion or convergence of operator series.

## Statement

Let $V$ be a VOA of CFT type with $V_1=0$, a compact real form, and positive invariant inner product with $\|\mathbf1\|=1$. Use real states throughout. Write $u_nv$ for the coefficient of $z^{-n-1}$ in $Y(u,z)v$, $uv=u_1v$ on weight two, and $\partial=L_{-1}$ for translation. Suppose the real weight-two algebra contains a copy of the real symmetric $3\times3$ matrices with

$$
X\cdot Y=XY+YX,\qquad (X,Y)=\frac c2\operatorname{tr}(XY).
$$

Then **$c$ is a positive integer**. The identity matrix need not map to the ambient stress tensor. The claim also applies to any larger symmetric matrix algebra by restriction to three coordinates.

The method uses a determinant with one row and one column for each positive integer up to a chosen cutoff. The indices are energy changes at two different coordinates. A third coordinate suffices to compute commutators. The determinant test has an antecedent in [Nikolov, Stanev and Todorov, Theorem 5.1 and Lemma 5.2](https://arxiv.org/pdf/hep-th/0110230#page=16). There the starting point is a Lie algebra of bilocal modes, and their symmetric determinant has a different norm factor. Here we derive the needed identities inside the ambient VOA from the finite multiplication table. Positivity matters. [Ashihara and Miyamoto, Theorem 1](https://arxiv.org/pdf/0806.4308#page=2) construct VOAs for arbitrary complex values of the matrix parameter.

## From the table to the singular products

Write $p_i=E_{ii}$ and $x_{ij}=E_{ij}+E_{ji}=x_{ji}$ for $i\ne j$. Each $p_i$ has norm squared $c/2>0$ and $p_i^2=2p_i$. Thus $L^i_n=(p_i)_{n+1}$ are Virasoro modes of charge $c$. Put $H_i=L^i_0$ and $D_i=L^i_{-1}$. The table gives

$$
p_ix_{ij}=x_{ij},\qquad x_{ij}^2=2(p_i+p_j),\qquad
 \|x_{ij}\|^2=c,\qquad x_{ij}x_{jk}=x_{ik}
$$

for distinct labels in the last identity. Products of entries on disjoint coordinates vanish.

In fact the form condition follows from the multiplication table and invariance. The displayed basis elements are simultaneous eigenvectors of multiplication by the $p_i$ with distinct joint eigenvalues, hence orthogonal. Moreover $(x_{ij},x_{ij})=(p_i,x_{ij}^2)=2(p_i,p_i)=2(p_j,p_j)$. Thus a single positive parameter $c$ describes the restricted form.

For weight-two states $u,v$ we use

$$
(u_n)^*=u_{2-n},\qquad u_2v=0,\quad u_3v=(u,v)\mathbf1,\qquad
 \|u_0v\|^2=(u^2,v^2).
$$

The first three facts use $V_1=0$ and invariance. For the last one, $u_0u=\partial(u^2)/2$ by skew symmetry. Hence $[u_2,u_0]=(u_0u)_2+2(u^2)_1=(u^2)_1$, which gives the norm. These identities also show that a weight-two state $p$ with $p^2=2p$ gives Virasoro modes of charge $2(p,p)$ by the ordinary mode commutator.

Consequently the $p_i$ have mutually commuting modes. In fact all nonnegative products across disjoint coordinates vanish, including the zeroth by the norm identity. Put $t=\omega-p_i-p_j$. Since $t^2=2t$ and $t x_{ij}=0$, the same norm identity gives $\|t_0x_{ij}\|^2=2(t x_{ij},x_{ij})=0$. Thus

$$
\partial x_{ij}=(D_i+D_j)x_{ij}.
$$

The state $x_{ij}$ is primary of weight one for each of $p_i,p_j$ by the table, $V_1=0$ and orthogonality to those stresses.

For distinct $i,j,k$, put $x=x_{ij}$, $y=x_{jk}$ and $w=x_{ik}$. The decisive identity is

$$
x_0 y=D_i w .
$$

Indeed $\|x_0y\|^2=(x^2,y^2)=2c$ and $\|D_iw\|^2=2c$ by the Virasoro commutator. Since $D_i y=0$ and $V_1=0$,

$$
L^i_1 x_0y=(D_i x)_2y+2x_1y=2w,\qquad
 (D_i x)_2y=D_i(x_2y)-x_2D_i y=0.
$$

The inner product of the two proposed equal states is therefore $2c$. Positivity gives equality. In particular, for any integers $m,n$,

$$
[(x_{ij})_m,(x_{jk})_n]
   =(D_iw)_{m+n}+m w_{m+n-1}
   =[H_i,w_{m+n-1}]+(m-1)w_{m+n-1}.                 \tag{1}
$$

## Resolving two energy changes

On each finite total grade the three $H_i$ are commuting self-adjoint maps. For a real triple $\lambda$ write $V_N[\lambda]$ for the joint eigenspace in $V_N$, interpreted as zero for missing eigenvalues or negative grade. Let $P_{N,\lambda}$ be the corresponding orthogonal projection, and $\epsilon_i$ the $i$th coordinate vector. For integers $a,b$, define the operator $A_{ij}(a,b)$ on each such input space by

$$
A_{ij}(a,b)v
 =P_{N-a-b,\lambda-a\epsilon_i-b\epsilon_j}
   (x_{ij})_{a+b+1}v,\qquad v\in V_N[\lambda].
$$

This defines a map on all finite sums by linearity. Its adjoint there is $A_{ij}(-a,-b)$ by the mode adjoint and orthogonality of the projections. Also $A_{ij}(a,b)=A_{ji}(b,a)$.

The unprojected mode $(x_{ij})_m$ preserves the third energy and has total change $1-m$ in $H_i+H_j$. For the latter, the commutator with $H_i+H_j$ is $(\partial x_{ij})_{m+1}+2(x_{ij})_m=(1-m)(x_{ij})_m$. There is no assumption that individual energy changes or joint eigenvalues are integral.

For distinct $i,j,k$ and all integer indices,

$$
[A_{ij}(a,b),A_{jk}(d,e)]
    =\mathbf1_{b+d=0}\, b\, A_{ik}(a,e).             \tag{2}
$$

To check this, take $m=a+b+1$, $n=d+e+1$ in (1). On input $V_N[\lambda]$, project to the output with changes $(-a,-b-d,-e)$ in positions $i,j,k$ and total grade $N-a-b-d-e$. The $i$ change can only come from the first mode and the $k$ change only from the second. Since the two pair sums are fixed, this determines the two intermediate changes in either order of application, even in the presence of fractional energies. Thus the projected left side is exactly the stated commutator, including when an intermediate space vanishes. On the right $w$ preserves the $j$ energy. If $b+d=0$, the projected $H_i$ commutator contributes $-a$ and the other term contributes $m-1$, giving the coefficient $b$.

## Vacuum and commutators on one pair

The creation identity $Y(x_{ij},z)\mathbf1=\exp(z\partial)x_{ij}$ gives, for $a,b>0$,

$$
A_{ij}(-a,-b)\mathbf1
 =\frac{D_i^{a-1}D_j^{b-1}x_{ij}}{(a-1)!(b-1)!},
 \qquad \|A_{ij}(-a,-b)\mathbf1\|^2=abc.             \tag{3}
$$

Indeed $\partial$ commutes with both $D_i,D_j$ and agrees with their sum on $x_{ij}$. Its powers on that state expand by the binomial theorem, and the two energies select one term. For a weight-one primary the squared norm multiplier for $D_i^s$ is $s!(s+1)!$ by $[L^i_1,D_i]=2H_i$. The two multipliers apply independently. All $A_{ij}(a,b)$ with either index nonnegative annihilate $\mathbf1$, since the only energies in the creation series at these two coordinates are strictly positive.

Fix $i,j$ and abbreviate $A=A_{ij}$. The third coordinate $k$ gives, for any nonzero integer $h$,

$$
A(s,t)=h^{-1}[A_{ik}(s,h),A_{kj}(-h,t)] .          \tag{4}
$$

By Jacobi and (2), $A(a,b)$ commutes with $A(s,t)$ whenever $a+s\ne0$ and $b+t\ne0$. In particular all operators with both indices strictly negative commute with each other. So do all operators with both indices strictly positive.

For $a,b>0$, a matching contraction gives

$$
A(a,b) A(-a,-b)\mathbf1=abc\,\mathbf1
$$

by adjunction, (3) and the one-dimensional grade zero. For a mismatch let $a,a',b,b'$ be positive integers with $a\ne a'$ and $b\ne b'$. Put

$$
X=A(a,b),\qquad Y=A(-a,-b'),\qquad Z=A(-a',-b).
$$

Use (4) on $Y$ with **$h=-1$**. Equation (2) gives

$$
[X,Y]=(a/h)[U,W],\qquad U=A_{jk}(b,h),\quad W=A_{kj}(-h,-b').
$$

The term from commuting $X$ with $W$ vanishes since $b\ne b'$. Both $U$ and $W$ annihilate the vacuum by their signs. Thus $[X,Y]\mathbf1=0$, and exchanging the two coordinates gives $[X,Z]\mathbf1=0$. Furthermore

$$
[W,Z]=0,\qquad [U,Z]=b A_{ki}(h,-a'),\qquad
 [W,A_{ki}(h,-a')]=-h A(-a',-b').
$$

Jacobi now gives

$$
XYZ\mathbf1=[[X,Y],Z]\mathbf1=ab\, A(-a',-b')\mathbf1.       \tag{5}
$$

Here $X\mathbf1=0$ and both single commutators vanish on the vacuum, as just proved. There is no claim that the single commutators are zero as operators.

## The determinant

Set $B_{ab}=A(-a,-b)/\sqrt{ab}$ for positive integers $a,b$. Then

$$
B_{ab}^* B_{ab}\mathbf1=c\,\mathbf1,\qquad
 B_{ab}^* B_{ab'} B_{a'b}\mathbf1=B_{a'b'}\mathbf1
 \quad(a\ne a',\ b\ne b').
$$

The operator $B_{ab}^*$ commutes with every creation operator whose row and column both differ from $a,b$. Thus in a product indexed by a permutation we can place all unrelated factors to the left and use the displayed vacuum formulas on the remaining factors.

For $\sigma\in S_n$ put $v_\sigma=\prod_{a=1}^n B_{a,\sigma(a)}\mathbf1$, a state of grade $n(n+1)$. Then

$$
(v_\sigma,v_\tau)=c^{\,\#\mathrm{cycles}(\sigma^{-1}\tau)} .
$$

Indeed, contracting a common edge removes a fixed point with factor $c$. Contracting an unmatched edge removes one position from a longer cycle and reconnects the other two endpoints with coefficient one. The remaining labels can be any distinct positive integers on each side, and the empty product is the vacuum. This proves the formula by induction.

For $\Delta_n=\sum_\sigma\operatorname{sgn}(\sigma)v_\sigma$ it follows that

$$
\|\Delta_n\|^2=n!\sum_{\pi\in S_n}\operatorname{sgn}(\pi)c^{\,\#\mathrm{cycles}(\pi)}
              =n!\prod_{\ell=0}^{n-1}(c-\ell).
$$

Inserting the new letter as a singleton contributes $c$, and inserting it after any of the $n-1$ earlier letters changes sign without changing cycle count. This proves the last equality starting with $n=1$. If $c>0$ is nonintegral, taking $n=\lfloor c\rfloor+2$ gives exactly one negative factor, contradicting positivity.

The argument requires only the given matrix copy. It neither produces that copy nor identifies the VOA generated by it.
