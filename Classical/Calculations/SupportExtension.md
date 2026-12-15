# Four supported states through charge two

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, 15 December 2026. Use the hypotheses, metric, product and notion of a real stress from [SmallSupport](SmallSupport.md). Write $A=\ker(L_a-2)$ in weight two and $C=2(a,a)$. The dimension includes $a$.

**The extension in [SmallAudit](SmallAudit.md) passes.** If $C\le2$ and $\dim A\ge4$, then $A$ contains a perpendicular Ising pair, a stress of charge $4/5$ or $6/7$, or the metric symmetric-matrix algebra of [FourStates](FourStates.md), with just the following alternative.

* At $C=19/10$, the remaining algebra has dimension **four or five**. Its table is respectively a 2A algebra plus a perpendicular tricritical stress, or the 4B table. Section 3 derives these tables, including the bound on the whole support. Neither table contains any of the three target configurations.

In particular **six states suffice for the local list at every $C\le2$**. Section 3 uses a mode identity as well as weight-two multiplication. The global identification in the three target cases remains conditional on the external steps listed in FourStates. With additional ambient inputs, §4 removes the four-dimensional exception from the global criterion. This leaves only the five-dimensional 4B case. There is no existence theorem here for such a support.

I checked the original circle enumeration with the full rectangular Kac ranges. The four rational survivors, the single remaining index nine, both of its root coordinates and the final strict charge bracket agree. The four forward-difference checks also pass. Below is a shorter proof. A direction transverse to the circle removes that entire enumeration. In the Ising case two polynomial signs of degree six suffice in place of the difference tests.

## 1. A second tangent direction removes the circle search

Take $C<2$, since [FourStates](FourStates.md) handles equality. Use the closure and maximum argument in [SmallSupport](SmallSupport.md) and the first part of [SmallAudit](SmallAudit.md). Thus $D=A\cap a^\perp$ has dimension at least three, $y$ maximizes the centered unit cubic there, and $T=(y^2,y)>0$. If $T=0$, polarization would give a highest vector of energy one for a charge-$C/2$ stress, impossible below charge one.

Put $c_j=1-6/[j(j+1)]$, $r_j=1-2c_j/C$, and $T_j^2=32r_j^2/[C(1-r_j^2)]$ when $r_j>0$. The maximizing stress has smallest charge $c_m$, with $3\le m\le9$, $r=r_m$, $T=T_m$. Write $E=D\cap y^\perp$. For an eigenvector in $E$ of stress energy $h$, its $y$ eigenvalue is $-bT$, where
$$
 b=\frac{1-h-r}{2r}\le1.
$$
The table of FourStates applies as a superset of energies. Each $b$ increases when $C$ decreases at fixed $m,h$. This discards the old $b=1$ entries, including index nine. Indices five and six give the result immediately.

Consider $m=4,7,8$. If a unit $x\in E$ has energy $7/16$ at index four, its square belongs to $\langle a,y\rangle$, and $xz=0$ for every $z\in E\cap x^\perp$. Indeed self-fusion allows only $0,3/2$, with the vacuum descendant included, and fusion with $3/5$ allows only $3/80$, absent here. The projections along $a,y$ vanish in $xz$ by orthogonality. Take a unit $y$-eigenvector $z$ there. It exists since $\dim E\ge2$.

In all other cases $E$ has one energy. Choose unit $x$ maximizing its cubic, with $d=(x^2,x)/T\ge0$. The three-space $\langle a,y,x\rangle$ is closed. Choose a unit eigenvector $z$ of $x$ in $E\cap x^\perp$, with $xz=eTz$. This orthogonal complement is invariant by closure and the metric. The same second variation and two-point mean as in SmallSupport, now **inside $E$**, give
$$
                 -d\le e\le d/2 .
$$
These bounds hold also in the $7/16$ case just described with $e=d=0$.

Use the negative stationary point $-s y+v x$ of the circle, $s,v>0$, $s^2+v^2=1$, as in FourStates. Write $t$ for its positive cubic divided by $T$. The two coordinates of stationarity give
$$
         t=b/s-(1+b)s=2bs+dv .
$$
It gives a stress of charge $c_n$, $n\ge m$, $t=T_n/T_m\le1$. If $(-sy+vx)z=T\mu z$, the new stress energy on $z$ is $h'_z=1-r_n+2r_n\mu/t$ by the centering formula. In the one-energy case $\mu=bs+ve$. **For the $7/16$ case** we have $\mu=b_zs$ with the parameter of $z$. Then $0<b_z\le b$, $xz=0$, and $t=2bs$. Thus $h'_z\in(1-r_n,1]$, impossible since the largest Kac energy at most one is $1-2/(n+1)\le1-r_n$ for $n\ge4$.

For the one-energy case put $W=bs/t$. The two bounds on $e$ give
$$
  3bs-t\le bs+ve\le t/2,\qquad
  1-3r_n+6r_n W\le h_z'\le1 .
$$
Consequently $W\le(9-n)/18$ by the same Kac ceiling and $r_n\le6/[n(n+1)]$. If $n\ge7$, then $W\le1/9$. Substituting $s=Wt/b$ into the first stationarity equation gives
$$
       t^2=\frac{b^3}{W(b+(1+b)W)}
       \ge\frac{81 b^3}{1+10b}.
$$
For $m=7,8$ the right side is at least $72/23$ since $b\ge2/3$. For $m=4$ it is at least $9/64$ since $b\ge1/6$. But in this latter case $t^2\le T_7^2/T_4^2\le91/775<9/64$. Indeed for $n>m$ the ratio
$$
   \frac{(C-2c_n)^2 c_m(C-c_m)}{(C-2c_m)^2 c_n(C-c_n)}
$$
increases up to $C=2$ by logarithmic differentiation. Thus $n\ge7$ is impossible.

Only $m=4,h=3/5$ remains. If $n=5,6$ we are done. If $n=4$, then $t=1$ and $s=b/(1+b)$. Here $b=1$ is impossible since it would give $t=2bs+dv$ with $s=1/2$, $d=0$, forcing $e=0$ and $h'_z=1$. The other stationary line has squared critical ratio $L=(2b-1)^2(1+b)/2<1$ by the root product in FourStates. Orient it to have nonnegative value, allowing zero. Its stress has charge $c''=C(1-\rho'')/2>7/10$. With $D_0=2/5$, the formula
$$
 (\rho'')^2=\frac{Lr^2}{1-r^2+Lr^2}
 =\frac{(D_0-2r)^2(D_0+r)}{4r-3D_0^2r+D_0^3}
$$
gives $c''\le7/8$. Indeed this is automatic for $r\le1/5$, and otherwise the ratio after removing $(D_0-2r)^2$ is decreasing to $5/8$ at $r=3/10$. Thus $\rho''\ge5(r-1/5)/4$. The only possible charges are $4/5,6/7$.

## 2. Ising minimum

Write $p$ for the Ising stress. If its zero space in $A$ has dimension at least two, the centered split of $a-p$ costs less than $3/2$. Its smaller piece has charge $1/2$ or $7/10$. In the latter case the larger piece lies in $[7/10,4/5)$ and must also cost $7/10$. This is exactly the split treated in §3.

Otherwise write $X,Y$ for the $1/2,1/16$ parts of $E$. The fusion rules of FourStates apply unchanged. If $\dim X\ge2$, take orthonormal $x,z\in X$. Then $xz=0$, $x^2\in\langle a,y\rangle$, and the circle above has $b>0$, $t=2bs$. The new stress gives energy one on $z$. The identical argument works in $Y$ when $X=0$, since $YY\subseteq\langle a,y\rangle$ then. We are left with $\dim X=1$, $Y\ne0$.

On the $y,x$ circle with $x$ unit in $X$, the parameter $b=(1/2-r)/(2r)$ and $d=0$ give $s^2=b/(1+3b)$. Write $q$ for the deficit from one of the in-plane transverse stress energy at the negative stationary point. Its transverse multiplication eigenvalue is $-T(1+b)s$. Hence
$$
 q=r_n(1+2b)/b,\qquad
 q^2=\frac{1/2-r}{13/8-7r/4},\qquad
 1-c_n=\frac{3q^2}{2-q}.
$$
The middle equality follows by squaring $T_n/T=2bs$, and the last by $r_n=(1/2-r)q$ and $C=1/(1-r)$. Thus $q=2/(n+1)$ and $C=c_n+c_{n+1}=2-12/[n(n+2)]$. At $n=3$ the original $1/16$ violates $h\ge3/C-2$. For $4\le n\le6$ one of the two charges suffices.

For $n\ge7$ put $u=n(n+2)-12$, $b=3/u\le1/17$, $k=(7+30b)/16$. Take $z\in Y$ a unit eigenvector of $x$, writing $xz=dTz$ after orienting $x$ to make $d\ge0$. Here $d$ refers to this mixed product only. The centered cubic on the closed four-space in coordinates $y,x,z$, divided by $T$, is
$$
            y_0^3-3by_0x_0^2-3ky_0z_0^2+3dx_0z_0^2 .
$$
The stationary point of [SmallAudit](SmallAudit.md) proportional to $(-U,l,\sqrt R)$ exists for every $d$. Indeed take $0<U\le1/(2k)$,
$$
 \eta=\frac{1-2kU}{2-4bU},\quad R=\frac{U(U+1)}{k+b\eta},\quad
 l=\sqrt{R\eta},\quad d=(1-2bU)l/R .
$$
The last expression varies continuously from infinity to zero. These equations give projected square equal to the vector in units of $T$. Its squared norm is
$$
 N(U)=U^2+U(U+1)\frac{1+\eta}{k+b\eta}
     =U^2+\frac{U(U+1)(3-(4b+2k)U)}{2k+b-6bkU}.
$$
It increases strictly. The denominator is positive decreasing and the numerator of the fraction increases since $4b+2k\le4/3$ and $U\le8/7$. At the endpoint $N=U^2(3+2U)\le2368/343<8$. Since $T_5^2/T_3^2\le1/8$, its new index $j$ is three or four. The radial eigenvalue is one and the diagonal of projected multiplication in these units is $(-U,bU,1/2)$. Thus the two tangent energies have sum
$$
       S=2-3r_j-2r_j(1-b)U,\qquad N(U)=(T_3/T_j)^2 .
$$

**Index three.** Here $N=1$. At $U=3/16$, use $\eta<3/5$, $k\ge7/16$ to obtain $N<1$. At $U=3/8$, use $(1+\eta)/(k+b\eta)\ge1/k>20/11$ to obtain $N>1$. Thus $3/16<U<3/8$, which implies $1/8<S<1/2$ since $r_3=1/[2(1+2b)]$. No two Ising labels have such a sum.

**Index four.** Here
$$
 r_4=\frac{3-8b}{10(1+2b)},\qquad
 N_4=\frac{7(13+12b)}{(3-8b)^2(3+4b)}.
$$
For $n=7$, $N_4=471359/101695$ exceeds the endpoint $13298624/3307949$. Otherwise $0<b\le3/68$. Put $Z=(3-8b)(1-b)$. To show $7/10<S<7/8$, it suffices that
$$
 \frac{9+186b}{8Z}<U<\frac{2+25b}{Z}.
$$
The lower test is at most $17/20<1/(2k)$, and an upper test outside the interval is automatic. For either test $U=A/Z$ inside the interval the sign of $N(U)-N_4$ equals that of
$$
 P=A(24Z^2+24AZ(1-b)-(7+83b+90b^2)A^2)(3+4b)
 -7(13+12b)(1-b)^2((7+38b)Z-3b(7+30b)A).
$$
For the lower test the coefficients of $512P$ in ascending powers are
$$
 (-480525,10072525,10846100,-512487000,-2414100400,-4057545200,-2379048000).
$$
Even the first three terms sum to a negative value at $3/68$. For the upper test the coefficients of $P$ are
$$
 (81,21141,-90882,-1769688,-6765120,-10408176,-5787936).
$$
Here $(P-81)/b$ decreases to a positive value at $3/68$. This proves both strict bounds. The tricritical energies below $7/8$ are $0,3/80,1/10,7/16,3/5$, with no pair sum in $(7/10,7/8)$. This finishes the extension.

## 3. What the exceptional split actually permits

Suppose $a=p+f_1+f_2$ is a commuting orthogonal split of charges $1/2,7/10,7/10$. The following classification uses the local identity in [Tricritical §1](Tricritical.md). For **any** unit $w$ of $f_i$-energy $3/2$,
$$
                \|w^2-(30/7)f_i\|^2=1.                 \tag{1}
$$
The mode calculation there is pointwise. It needs neither the global multiplicity one nor the recovery in §2 of that note. In detail, self-fusion is the vacuum channel, so the remainder has energy zero. Putting $A_0=45/7$, $B$ equal to the left side, its double commutator gives $(w_{-1}w,L_{f_i}w_{-1}w)=6(A_0+B+1)$. The level-two and level-four Gram calculations give $2A_0B+4(66/7)$ for the same quantity. Equating them proves (1). Here $L_{f_i}$ denotes multiplication energy and $w_{-1}=w_{(-1)}$.

Off the three stresses, all states are simultaneous highest vectors upon joint diagonalization. The labels must sum to two. The only possibilities, ordered as $p,f_i,f_j$ with $j\ne i$, are
$$
       X_i=(1/2,3/2,0),\qquad Y_i=(1/16,3/2,7/16).
$$
Use these letters for their spaces. For a unit $x\in X_i$, fusion and the metric give
$$
                    x^2=2p+(30/7)f_i.
$$
Two orthonormal such vectors have zero product by polarization. But $(p+5f_i+\sqrt7 x)/8$ is Ising by squaring, and would give energy one on the other vector. Hence $\dim X_i\le1$.

For a unit $y\in Y_i$, the corresponding square is
$$
 y^2=(30/7)f_i+p/4+5f_j/4+w,\qquad w\in X_j .
$$
Indeed self-fusion at $f_i$ is vacuum, at $f_j$ it allows $0,3/2$, and at $p$ it allows $0,1/2$. Formula (1) gives $\|w\|^2=7/16$. In particular $X_j$ is a line. Also $X_iY_i=0$ by fusion since the output labels would sum to $1/2$ and none of the three stress projections occurs. If both spaces were occupied, apply (1) to $(x+y)/\sqrt2$. The remainder is the mean of two distinct unit vectors, impossible. Thus $Y_i$ excludes $X_i$ and then also $Y_j$.

Here is the change of frame if $Y_i\ne0$. Choose the sign of a unit $x\in X_j$ so $w=\sqrt7 x/4$ for one unit $y$. This holds for every unit $y$ by continuity on the sphere and evenness in $y$. Fusion gives $xY_i\subseteq Y_i$, so polarization gives $xy=\sqrt7 y/4$. Put
$$
     e=(p+5f_j+\sqrt7 x)/8,\qquad g=p+f_j-e .
$$
These are commuting stresses of charges $1/2,7/10$. We obtain $ey=y/2$, $gy=0$, $y^2=2e+(30/7)f_i$. The preceding energy-one argument now gives $\dim Y_i=1$. In $\langle p,f_j,x\rangle$, let $x'$ be unit perpendicular to $e,g$. The trace of $L_e$ there is $(5/2+5\cdot7/2)/8=5/2$, so $ex'=x'/2$, $gx'=3x'/2$. Also $x'y=0$, because this product lies in the line $Y_i$ and $(x',y^2)=0$. Thus this case has the same table after changing the Ising center.

Consequently, relabelling the frame if needed, $A$ consists of $p,f_1,f_2$ and one or two orthogonal unit vectors $x_i$ with
$$
       px_i=x_i/2,\qquad f_i x_i=3x_i/2,\qquad
       x_i^2=2p+(30/7)f_i .
$$
Products on different branches vanish by fusion. This is the stated direct sum or the [4B table](../WeightTwo/double-top/Local.md).

To see exactly what fails locally, write a stress as $Pp+\sum_i(B_i f_i+D_i x_i)$ with an absent $D_i$ set to zero. Squaring gives
$$
 P(1-P)=\sum_i D_i^2,\qquad B_i(1-B_i)=15D_i^2/7,\qquad
 D_i(P+3B_i-2)=0 .
$$
Its charge is $P/2+7(B_1+B_2)/10$ by pairing with $a$. With no active $D_i$ this is a subset sum of the three charges. With one active term $P=1/8,7/8$, giving $1/2,7/10$ plus an optional $7/10$. With two, $P=4/11,7/11$, giving $52/55,21/22$. Thus neither target single charge occurs. The only Ising stresses are $p$ and $(p+5f_i\pm\sqrt7 x_i)/8$, pairwise nonorthogonal. The matrix unit of configuration three would require a charge-two stress, impossible below charge two.

This classifies the support **given the split**. It does not assert that every ambient theory realizes either table, or that a displayed 4B subalgebra alone exhausts an arbitrary ambient weight-two space. The local charge and energy hypotheses are what make the exhaustion work.

## 4. A separate global consequence

Assume now the full ambient results used in [FewPieces](FewPieces.md), including [Tricritical](Tricritical.md), the pair and peak results and their recognition inputs. **If the ambient theory is not Moonshine, the exceptional split with at least four supported states must give the full five-dimensional table.**

Suppose instead we have exactly the four-dimensional table $p,f_1,f_2,x_1$. The unique ambient $3/2$ line of $f_1$ is spanned by $x_1$, so its Ising center is $p$. Write $e$ for the center of $f_2$ and $v$ for its ambient unit vector at energy $3/2$. Then $(e+f_2)v=2v$. If $e=p$, this forces $v\in A$ by positivity, impossible since none of our four states has $f_2$-energy $3/2$.

Thus $p,e$ are distinct. Their parity signs commute because these are the signs of $f_1,f_2$. Under the cited results the two centers belong to a common Ising triple $T$ with sign product one. Let $T_1,T_2$ be the triples attached to the two tricritical stresses. At least one equals $T$. Indeed, if both differed from $T$, the cross-overlap estimate in FewPieces would give $25\cdot1024(f_1,f_2)\ge224$, contradicting orthogonality.

If $T_2=T$, its total stress is $e+f_2$ and supports $p$. Thus $(p,f_2)=1/4-1/32>0$, impossible. If $T_1=T$, its total stress is $p+f_1$ and supports $e$. Now $a=(e+f_2)+(p+f_1-e)$ with the last summand a stress. Positivity and the weight-two ceiling again put $v$ in $A$, the same contradiction.

This last argument needs the **exact** dimension, as a fifth state may occur in the full support of four specified vectors. Subject to the cited global inputs, the unresolved case for $C\le2$ and $\dim A\ge4$ has $C=19/10$, $\dim A=5$, and precisely the 4B table. It is not a counterexample to ambient recognition.
