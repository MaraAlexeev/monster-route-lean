# The 4B search misses its target in Moonshine

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation for review. Use the VOA hypotheses and notation of the [4B note](FourB.md). For the first section only, use the **reference** peak count and moment identities of [BabyMoments](../AxisMoments/BabyMoments.md). There is no assertion that an unknown theory realizes the formal moment.

## A zero and 69,615 nearby lines

Fix the two peak lines \(v_1,v_2\) supplied by 4B. Set \(H_i=A_{c_{v_i}}\), \(\mu=3/7,\ \lambda=45/7\). For every reference peak line choose a unit representative \(x\) and record \(d_i=(v_i,x)^2,\ h_i=(H_i x,x)\). The angle table gives five rows including the diagonal.

| Row | Ising overlaps scaled by 1024 | \(784d\) | \(49h/9\) | \(L=1-49h/9+196d\) |
|---|---|---:|---:|---:|
| A | 4,4 | 0 | 0 | 1 |
| B | 8,8 | 0 | 1 | 0 |
| C | 13,5 | 1 | 5/4 | 0 |
| D | 32,0 | 16 | 3 | 2 |
| E | diagonal | 784 | 35 | 162 |

Row D against the first peak forces A or B against the second. Indeed the first Ising sign fixes \(x\) but negates \(v_2\), so \(d_2=0\). Row E forces A. The same holds in reverse. We count occurrences, with the two fixed peak lines ordered.

Write \(\Sigma\) for summation over the 13,571,955,000 reference lines. The known moments give \(\Sigma d_i=m=3105000\), \(\Sigma h_i=837m\), and fourth moment \(\alpha q^2+\beta U\) with \((\alpha,\beta)=(88128,28296)/49\). Here \(q=\|x\|^2\) as a polynomial in a test vector. As \(H_i\) has trace 837 and \(\operatorname{tr} H_1H_2=833\mu^2=153\), polarization yields

\[
\begin{aligned}
\Sigma d_1^2&=\alpha+\beta\lambda,&\Sigma d_1d_2&=\alpha/3,\\
\Sigma d_1h_2&=837\alpha/3+153\beta,&
\Sigma h_1h_2&=\alpha(837^2+306)/3+\beta(38\cdot153+153\cdot837).
\end{aligned}
\]

The last term uses \(U(H_1)=38H_1+153I\). Thus \(\Sigma L_1L_2=278784\).

For a unit \(z\perp v_1\) with \(H_1 z=\rho z\), the coefficient of \(a^4 b^2\) in the sixth moment at \(a v_1+bz\), divided by 15, gives

\[
 R(\rho)=\Sigma d_1^2(z,x)^2
 =\frac{1620+360(\lambda+6\rho)+260(9\rho^2+6\lambda\rho)}{343\cdot15}.
\]

Indeed the cubic map \(t\mapsto A_{c_t}t\) has first three coefficients \(\lambda v_1,3\rho z,3A_{c_z}v_1\), accounting for the last term. In the support of \(H_2\), the part in \(W\) has trace \(833\mu=357\) and the remainder 480. Thus \(\Sigma d_1^2h_2=357 R(\mu)+480 R(0)\).

Set \(c=1/784,\ d=1/49\). The polynomial \(d_1(d_1-c)\) vanishes except on D and E. Consequently

\[
\begin{aligned}
\#D &=\frac{\Sigma d_1^2-1-c(m-1)}{d(d-c)}=3968055,\\
\#DB &=\frac{\Sigma d_1^2h_2-c\Sigma d_1h_2}{d(d-c)(9/49)}=3898440,\\
\#DA &=69615=\#AD,\qquad
\#AA =278784-4(69615)-2(162)=0 .
\end{aligned}
\]

The same formulas with indices reversed justify the second orientation without assuming a symmetry exchanging the two lines. The [rational check](peak_pairs.py) reconstructs all 25 entries and the marginal totals.

**Consequence.** The common zero-energy space \(N\) contains no reference peak. The rank-gap argument would make every line of total rank at most 2353 a peak. Thus even one such line in \(N\) is impossible in the reference algebra. If the cited recognition and compact-real-form arguments hold, two such lines in any candidate would imply Moonshine and hence a contradiction. The sufficient criterion is logically valid but unusable.

## A different existence test in 1,105 dimensions

This part uses only the 4B VOA hypotheses, without the reference moments. For \(y\in Y\) write

\[
 T_y=\mu^{-1}\operatorname{pr}_Y A_{m_1(y)}|_Y,\qquad
 b(y)=(y,T_y y).
\]

Compression is essential because the full action can also hit \(v_1\). The trilinear product is symmetric by the symmetry of \(U\). For every unit \(y\),

\[
 u(y)=\|c_y\|^2=\frac37+\frac{27}{14}\|T_y y\|^2.
\]

Indeed the derivation of (1) in the 4B note applies with \(Y\) in place of \(W\). The second tricritical energy is zero. The \(3/5\) part of \(c_y\) for the first stress therefore lies in \(m_1(Y)\), and pairing the square identity with \(f_1\) gives exactly the same equation. Also \(\operatorname{tr} T_y=0,\ \operatorname{tr} T_y^2=54\). For the second trace subtract the squared off-diagonal blocks \(2\mu^2\) between \(v_1,Y\) and the \(W\)-block norm 6 from \(38\mu\), and divide by \(\mu^2\).

**Claim.** Any unit \(y\in Y\) with \(b(y)>17\sqrt{10}/45\) suffices for recognition. The maximum in Moonshine is \(\sqrt3\), attained at exactly 69,615 unit vectors.

To prove the test, maximize \(b\) and write \(B=b(y)>0\), so \(T_y y=B y\). On the plane spanned by \(v_1,y\),

\[
 F(t)=u\left(\frac{tv_1+y}{\sqrt{1+t^2}}\right)
 =\frac{45t^4+18t^2+12Bt+3+27B^2/2}{7(1+t^2)^2},
\qquad
 F'(t)=\frac{12(2t+B)(6t^2-9Bt/2+1)}{7(1+t^2)^3}.
\]

Stationarity on the circle implies stationarity globally here. The intersection of the \(+1\) space of the first sign and the \(-1\) space of the second on \(X\) is \(\mathbb Rv_1+Y\), preserved by the cubic gradient of the even invariant \(u\). In directions of \(Y\) perpendicular to \(y\), both \(b\) and \(\|T_y y\|^2\) have zero derivative by the eigenvector equation and symmetry.

For \(B>17\sqrt{10}/45\) the smaller positive root of the quadratic has \(z=t^2<5/72\). Substitution gives

\[
 B^2=\frac{(12z+2)^2}{81z},\qquad
 F(t)=3+\frac{2(6z-1)^2}{21z(1+z)}>\frac{189}{55}.
\]

Both expressions decrease for \(0<z<1/6\). The ceiling \(45/7\) forces \(z\ge1/48\), hence \(B\le\sqrt3\). Below the ceiling [FourPeaks](../AxisMoments/FourPeaks.md) gives recognition. At equality the new peak has \((v_1,x)=1/7\) and \(H_2 x=0\), hence row DA, which gives a perpendicular Ising pair.

Conversely for every DA peak orient \(x\) by \((v_1,x)=1/7\). The first sign fixes it and the second negates it. Thus \(x=(v_1+4\sqrt3\,y)/7\) for unit \(y\in Y\). Pair \(A_{c_x}x=\lambda x\) with \(v_1\) to get \(b(y)=\sqrt3\). Conversely every such maximizing \(y\) gives this DA peak. Hence the count above is exact in the reference. What remains is to force a high cubic value without assuming the reference model.

## A third trace for a first test

On \(\operatorname{Sym}(Y)\) let \(J(A)=\operatorname{tr}(A)I,\ H(A)=\sum_i(T_i,A)T_i,\ F(A)=\sum_iT_iAT_i\) using an orthonormal basis of \(Y\) and Frobenius pairing. Polarize the quartic formula just obtained to get

\[
 U_Y=(J+2I)/7+(9/14)(H+2F).
\]

On the \(T_y\) subspace \(H=54I,\ U_Y=54\mu I\). Indeed only \(m_1(Y)\) contributes there. Its orthonormal basis acts by \(\sqrt\mu\,T_i\) on \(Y\). The scalar pieces are orthogonal by tracelessness. The \(D\) piece is orthogonal since \(\operatorname{tr}_X A_d A_{m_1(y)}=0\) for \(d\in D\), the \(W\) trace also vanishes by the 4B note, and the other diagonal blocks contribute zero. Thus \(F(T_y)=-(83/9)T_y\). Symmetry of the product gives \((z,F(T_y)w)=\operatorname{tr}(T_z T_y T_w)\), hence

\[
 \operatorname{tr} T_y^3=-\tfrac{83}9 b(y).
\]

## Stress energies and the limit of three traces

Suppose \(T_y y=B y\) for unit \(y\), and \(T_y w=z w\) with \(w\perp y\). At any real stationary root \(t\) of the angular calculation the eigenvalue of \(A_{c_x}\) on \(w\), with \(x=(tv_1+y)/\sqrt{1+t^2}\), is

\[
 h_t(z)=\frac{1+3t^2+9z^2+(6t+9B/2)z}{7(1+t^2)} .
\]

Indeed \(U_Y(yy^t)\) acts by \(1/7+(9/14)(2z^2+Bz)\) on \(w\). The missing \(v_1\) component vanishes since \(T_y y\) is parallel to \(y\). The cross term from \(c(v_1,y)\) gives \(2\mu tz\). The two signs exclude every other block. The stress \(3c_x/(2F(t))\) therefore has energy \(3h_t(z)/(2F(t))\), between 0 and \(3/2\).

At \(B=\sqrt3,\ t=1/(4\sqrt3)\), the peak spectrum requires \(h_t(z)\in\{0,3/7\}\). The first three traces and dimension then determine all multiplicities.

| \(z/\sqrt3\) | \(-1/12\) | \(-17/36\) | \(1/9\) | \(-2/3\) |
|---|---:|---:|---:|---:|
| multiplicity off \(y\) | 576 | 0 | 513 | 15 |

The zero has a second check. At the other positive stationary root \(t=2/\sqrt3\), the discarded value \(-17/36\) would give \(h_t=-1/16\), violating positivity.

**Low formal control.** With \(B=1\) there is just one real stationary root \(t=-1/2\). The following *formal spectrum* for \(T_y\) off \(y\) passes the three traces, dimension, transverse bounds \([-1,1/2]\), and the energy inequalities.

| \(z\) | \(-2/3\) | \(-1/6\) | \(1/3\) | 0 |
|---|---:|---:|---:|---:|
| multiplicity | 57 | 184 | 203 | 660 |

Here \(F(-1/2)=57/35\), giving charge \(105/38>1\). This is a test of necessary inequalities only. An approach using only those single-direction data needs at least one new input.

### A second stress to test

Every stationary \(y\) also gives an individual stress \(r\in C_{00}\). Write \(D_0=4+15 B^2\). Fusion and \(T_y y=B y\) give

\[
 c_y=\tfrac27 f_1+B m_1(y)+d,\qquad d\in C_{00}.
\]

At the always-real stationary root \(t=-B/2\) the middle component cancels. Substitution identifies the stress \(3c_x/(2F(t))=f_1+r\) with \(r=14d/D_0\). Since \(df_1=df_2=0\), this is an orthogonal sum. The individual charge is \(196/(5D_0)\). Its energies on \(Y\) are \(7/5\) on \(y\) and \((18z^2+3Bz+8/5)/D_0\) on the transverse eigenspaces, by subtraction of the \(f_1\) energy. For the reference maximum this gives charge \(4/5\), with transverse energies \(1/40,1/15,2/5\) at multiplicities \(576,513,15\). The low formal example instead gives charge \(196/95\).

## One peak line already suffices to set up the test

Drop the second peak \(v_2\) entirely. Assume the real Ising vector \(e\) and one peak \(v_1\), equivalently a 2A pair in the setting of BabyMoments. Use the whole 1,938-dimensional \(1/10\) eigenspace \(\widetilde Y\) of \(f_1\) on \(X\) in place of \(Y\), defining the compression anew. In the preceding argument:

* The \(3/5\) energy space of \(f_1\) on \(C\) is still exhausted by \(m_1(\widetilde Y)\). The one-stress computation in the 4B note uses only the simple-current switch of \(v_1\), its spectrum and the two \(C\) traces against \(f_1\).
* The first sign alone has fixed space \(\mathbb Rv_1+\widetilde Y\) on \(X\). The same projection of the square rule, stationarity calculation, threshold, energy formula and complementary stress \(r\) hold with the second energy omitted. A D peak alone supplies a perpendicular pair. In the reference the number of maximizing unit vectors is now \(\#D=3968055\), obtained with the fourth moment alone.
* The trace of \(T_y^2\) is \((38\mu-2\mu^2)/\mu^2=260/3\) since there is no separate \(W\) term. Orthogonality to the zero-energy part follows directly from the full second trace. Repeating the \(F(T_y)\) computation gives \(\operatorname{tr}T_y^3=-44b(y)/3\). At the reference maximum, the transverse multiplicities on \((-1/12,-17/36,1/9,-2/3)\) for \(T_y/\sqrt3\) become \((1024,0,891,22)\).

This version assumes one peak line and still requires a large cubic value. It does not produce the first Ising vector or the first 2A pair.

### Fourth moment at a stationary direction

The mixed third trace with \(f_1,r,r\) gives \(\operatorname{tr}_{\widetilde Y} A_r^2=7(c+c^2)\) where \(c=196/(5D_0)\). Indeed \(r\) kills \(v_1\), commutes with \(f_1\), and \(10 A_{f_1}\) is the required projection away from \(v_1\). Substitute the individual energies above, using the \(7/5\) energy on \(y\) itself. Equivalently, for the sum over all eigenvalues \(z\) of \(T_y\), including \(B\),

\[
 7D_0^2(c+c^2)
 =\sum_z(18z^2+3Bz+8/5)^2+8(21B^2+8/5)+16.
\]

The last two terms correct the top line by adding four to its numerator before squaring. The previous traces now give

\[
 \operatorname{tr} T_y^4=52/9+(44/3)B^2 .
\]

Even this stronger test allows \(B=1\). Take transverse values \((-5,-2,-1,1,2,0)/6\) with multiplicities \((34,13,866,796,130,98)\). The four traces and the energy bounds hold, as checked in [the script](peak_pairs.py). This is only a single-direction spectrum. Matrix identities involving different directions remain to be tested.
