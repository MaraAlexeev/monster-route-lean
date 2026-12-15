# Independent audit of the sectional bound

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

**Verdict.** The revised [SectionalGaps](SectionalGaps.md) proves $g<16/3$ under its VOA and cubic assumptions. I independently found both errors in the earlier trial. The sign of $H-Q$ was reversed in $(u,u_2v)$, and two projected diagonal entries omitted terms from the determinant metric. The revised matrix, six-point average, second variation and final numerical contradiction all check.

I use a positive unitary real form of a CFT-type VOA with $V_1=0$, the full weight-two product and the real unit cubic ceiling $4$. The ceiling is a separate hypothesis here. Once it is available the proof uses no other trace laws.

## 1. Conventions and the extremal plane

Write $B$ for the complex bilinear metric and $(p,q)=B(\bar p,q)$ for the Hermitian metric. Normalize the vacuum to length one. All modes have VOA indices. Put $T=L_{-1}, E=L_1$. For a quasi-primary $p$ of weight $d$,

$$
p_m^*=(-1)^d(\bar p)_{2d-2-m},\quad
[E,p_m]=(2d-2-m)p_{m+1},\quad [p_m,T]=m p_{m-1}.
$$

All weight-two inputs are quasi-primary. Use $pq=p_1q$ on weight two and $W(p,q)=p_0q-T(pq)/2$. Then $EW=0$ and $W$ is alternating by skew symmetry. Commuting $p_2$ across $r_0$ and subtracting the translated part yields

$$
B(W(p,q),W(r,l))=\mathcal R(p,q;r,l)
=B(pr,ql)-B(pl,qr).
$$

In particular the real gap is $\|W(x,y)\|^2$, so Norton holds. Let $g$ be its positive global maximum on orthonormal pairs, attained at $x,y$. The case of maximum zero is immediate. Write $C=[L_x,L_y]$, where $L_p$ here means multiplication by $p$. The derivatives in $x,y$ give $Cy=gx$, $Cx=-gy$. Indeed $\mathcal R(x,y;r,l)=B(r,Cl)$, and the full gradients are $2Cy,-2Cx$.

Keep the variables of SectionalGaps, with $z=(x+iy)/\sqrt2$, $Z=\bar z$, $w=zZ$, $u=z^2$, $N=\|w\|^2$, $s=\|u\|^2$, $N=g+s$. Then $K=[L_Z,L_z]=iC$, $Kz=-gz$, $KZ=gZ$. For $a=wz$, $b=uZ$ this gives $a-b=gz$. Write

$$
\begin{gathered}
 A=(w,w^2),\quad P=\|a\|^2,\quad Q=\|b\|^2,\quad
 J=(b,a)=Q+gs,\quad P-J=gN,\\
 C_0=(w,u\bar u),\quad H=\|uz\|^2,\quad
 e=A-P,\quad c=C_0-J,\quad t=J-H,\\
 h=|(z,w)|^2=|(z,u)|^2,\quad j=|(Z,u)|^2.
\end{gathered}
$$

Thus $h+j\le s$, and $(u,Ku)=H-Q=gs-t$. For real unit $m,n$ the Gram bound $|B(m,Cn)|\le\|W(x,y)\|\,\|W(m,n)\|\le g$ gives $\|K\|\le g$, hence $t\ge0$. The Gram of $W(z,w),W(Z,u)$ is $\left(\begin{smallmatrix}e&c\\c&c+t\end{smallmatrix}\right)$, so $e\ge0$.

## 2. Modes through weight four

Put $k=W(Z,z)$, $v=z_0Z=Tw/2-k$, so $Ev=2w$ and $\bar k=-k$. The commutators are

$$
 [Z_m,z_n]=k_{m+n}+\frac{m-n}2w_{m+n-1}
 +\binom m3\delta_{m+n,2}I,\qquad
 [z_m,z_n]=\frac{m-n}2u_{m+n-1}.
$$

In particular $k_2=[Z_1,z_1]$, giving $K$ on weight two. Since $k$ has weight three and $\bar k=-k$, one has $k_m^*=k_{4-m}$. The two minus signs cancel. For later use put $p=z_0w$, $q=Z_0u$, $r=u_0Z$. Their derivative parts are $Ta/2,Tb/2,Tb/2$, and their orthogonal parts are $W(z,w),W(Z,u),-W(Z,u)$. Hence

$$
\begin{gathered}
 \|p\|^2=A,\quad \|q\|^2=\|r\|^2=Q+C_0-H,\\
 (p,q)=C_0,\quad (p,r)=2J-C_0,\quad (q,r)=Q-C_0+H.
\end{gathered}
$$

The commutators and $v=Tw-Z_0z$ give

$$
 z_1v=p+r/2,\qquad Z_1v=T\bar a-\bar r/2,\qquad Z_2v=gZ+\bar a.
$$

Let $F=(k,w_1k)$. The imaginary self-adjoint mode $k_2$ has zero diagonal pairing on any real or purely imaginary vector. Also $(k,k_2Tw/2)=(k,k_1w)=(k,w_1k)$ by adjunction and skew symmetry modulo translations. Therefore

$$
 -2F=(v,k_2v)=\|z_1v\|^2-\|Z_1v\|^2=A+4J-C_0-4P.
$$

The other needed values follow from $w_1Tw=3T(w^2)/2$, the cancellation of the imaginary cross terms and commuting $Z_2$ across $z_0$.

$$
\begin{aligned}
 \|v\|^2&=N+g,\qquad (v,w_1v)=3A/2+F,\\
 \|z_0v\|^2&=3A/2-F+\|gZ+\bar a\|^2=2A-C_0/2+P+g^2,\\
 (w,k_3v)&=-F,\qquad (w,w_2v)=A .
\end{aligned}
$$

For the penultimate value use $Ek_1w=3Kw$ and $(w,Kw)=0$.

**The sign correction.** Direct computation on $Z$ avoids ambiguity about the bilinear form.

$$
 u_2v=[u_2,z_0]Z=([u_1,z_1]+(uz)_1)Z=uw-zb+(uz)Z.
$$

Since $L_z^*=L_Z$, the result is

$$
 \boxed{M:=(u,u_2v)=C_0-Q+H.}
$$

Equivalently $(\bar u_0 u,v)=C_0-(W(\bar u,u),k)=C_0-(Q-H)$. Both calculations give the same sign.

## 3. The weight-five Gram

Use $X=z_{-2}w$, $Y=z_{-1}v$, $U=Z_{-2}u$, $D=X-2Y$. Commuting the adjoint modes across the negative modes gives the real symmetric Gram

$$
\begin{array}{c|ccc}
 &X&Y&U\\\hline
 X&4N+3A&3A-C_0/2-2gN+2h&3C_0\\
 Y&&N+g+3A&5M/2+2h\\
 U&&&4s+3C_0-H+Q
\end{array}
$$

Here $Z_4v=2B(Z,w)\mathbf1$ and $z_4v=2B(z,w)\mathbf1$ by pairing with the vacuum. The two leftover terms in the $Y$ cross entries each equal $2h$. The other parts of these entries are $-F+5A/2$ and $5M/2$. One also gets

$$
 (z_{-1}w,z_0v)=-F+3A/2,\qquad (Z_{-1}u,z_0v)=3M/2 .
$$

The lowering table is

$$
\begin{array}{c|ccc}
 & D&X&U\\\hline
 E&-6z_0v&4z_{-1}w&4Z_{-1}u\\
 E^2&-24p-6r&12p&12q\\
 E^3&-48a-12b&24a&24b
\end{array}
$$

The fourth lowering vanishes. The orthogonal projection at weight five is $\Pi=I-TE/8+T^2E^2/112-T^3E^3/2016$, since $[E,T]=2L_0$ gives coefficients $8,14,18$ in the three successive cancellations. To compute projected entries one weights the level $0,1,2,3$ Grams by $1,-1/8,1/112,-1/2016$.

For the $X,U$ block, skew symmetry makes $\Pi(p_{-2}q)$ alternating in weight-two $p,q$. The determinant and $W$ terms have coefficients $2$ and $2/7$ as in [WeightFiveReferee](../WeightTwo/double-top/WeightFiveReferee.md), after dividing that antisymmetrized formula by four. The determinant contributes $2(N-h),2(s-j),-2h$ in the three entries. Directly, $\|z_{-1}w\|^2=N+2A+h$, $\|Z_{-1}u\|^2=s+2C_0-H+Q+j$, and $(z_{-1}w,Z_{-1}u)=2C_0+h$. The terms $h,j$ come from moving a third mode all the way through.

For the $U,D$ entry, the sum before simplifying is

$$
 3C_0-5M-4h+\frac92 M
 -\frac{18}7 C_0-\frac9{14}(Q-C_0+H)+\frac47J+\frac17Q .
$$

For $D,D$ the four unweighted entries are

$$
\begin{aligned}
 &8N+4g+3A+2C_0+8gN-8h,\\
 &36(2A-C_0/2+P+g^2),\\
 &576A+288(2J-C_0)+36(Q+C_0-H),\\
 &2304P+1152J+144Q.
\end{aligned}
$$

For $X,D$ they are $4N-3A+C_0+4gN-4h$, $-24(-F+3A/2)$, $-288A-72(2J-C_0)$ and $-1152P-288J$. The full corrected matrix, writing $[B_1,B_2]=(\Pi B_1,\Pi B_2)$, becomes

$$
\begin{aligned}
 [D,D]&=12g+8s-3g^2+5gs/4-8h-6e/7+2c+9t/28,\\
 [X,D]&=(4-g)N-4h+(3e+c)/7,\\
 [U,D]&=4(c+2t)/7-4h,\\
 [X,X]&=2(N-h)+2e/7,\\
 [U,U]&=2(s-j)+2(c+t)/7,\\
 [X,U]&=-2h+2c/7.
\end{aligned}
$$

Every entry agrees with the revision. At $s=0$ the whole $U$ row vanishes and $[D,D]=3g(4-g)-6e/7$, as required.

## 4. A direct second variation

Write $u=m+in$ for real $m,n$. For any real $P_1,P_2$ the nonnegative expression

$$
 g\big(\|P_1\|^2\|P_2\|^2-(P_1,P_2)^2\big)
 -\mathcal R(P_1,P_2;P_1,P_2)
$$

vanishes at $(x,y)$. Its quadratic coefficient along any real line through this pair is therefore nonnegative. Add the two second-order inequalities for directions $(m,-n)$ and $(n,m)$. No orthogonality of $m,n$ is needed. For the area terms the sum of coefficients is

$$
 2s-(h+j)-6\big((x,m)(y,n)-(x,n)(y,m)\big)
 =2s-4h+2j.
$$

Here $h+j$ is the sum of the four squared plane components, and $h-j$ is twice the displayed determinant. For the curvature terms the sum is

$$
 \sum_{p=x,y}\sum_{q=m,n}\|W(p,q)\|^2
 -6\mathcal R(x,y;m,n).
$$

The cross terms are $-4\mathcal R(x,y;m,n)-2\mathcal R(m,y;x,n)+2\mathcal R(n,y;x,m)$, giving the stated minus six by the cyclic identity. Now

$$
\begin{aligned}
 \sum \|W(p,q)\|^2
 &=\|W(z,u)\|^2+\|W(Z,u)\|^2
 =C_0-Q+C_0-H=2c+gs+t,\\
 -2\mathcal R(x,y;m,n)&=(u,Ku)=H-Q=gs-t.
\end{aligned}
$$

Combining the two sides gives $2c+4gs-2t\le g(2s-4h+2j)$, hence

$$
 \boxed{c-t\le -g(s+2h-j).}
$$

This confirms the transverse-operator proof independently. The opposite variation gives $c+2t\le g(2s+h-2j)$. The two inequalities together imply $c\le-gh$. In particular, interchanging the signs of the variations on just one side of the calculation would give a false strengthening when $j>h$.

## 5. The six-point inequality

For real unit $p$, write $p^2=f(p)p+\mu y_0$ for a unit $y_0\perp p$ and $\mu>0$. Diagonalize the compression of $L_p$ to this plane in an orthonormal basis $r,q$ with $p=dr-lq$, $y_0=lr+dq$, $d,l>0$. Since $(p,rq)=0$, the mixed terms of $f(p)$ cancel. With $\kappa=(rq,y_0)$ and $b_0=(py_0,y_0)$, expansion gives

$$
 \mu\kappa=dl\big((p^2,y_0^2)-\mu^2-b_0^2\big)\ge0,\quad
 \mu=dl\big(df(r)+lf(q)-\kappa\big),\quad
 f(p)=d^3 f(r)-l^3 f(q).
$$

The inequality uses $\|py_0\|^2\ge\mu^2+b_0^2$ and Norton. Bounding $\mu$ by dropping $\kappa$ and then expanding $2\mu^2+f(p)^2$ gives a positive mixed coefficient $2d^3l^3$. The cubic ceiling gives $2\mu^2+f(p)^2\le16(1-d^2l^2+2d^3l^3)\le16$. The $\mu=0$ case follows from the ceiling alone. Thus $\|p^2\|^2\le8+f(p)^2/2$.

On $p=(e^{i\theta}z+e^{-i\theta}Z)/\sqrt2$, let $\alpha=B(z,w)$ and $\beta=B(z,u)$. Direct expansion gives

$$
 p^2=w+\operatorname{Re}(e^{2i\theta}u),\qquad
 f(p)=\frac1{\sqrt2}\operatorname{Re}\left(3e^{i\theta}\alpha+e^{3i\theta}\beta\right).
$$

Choose $\theta_0$ so $e^{3i\theta_0}\beta$ is purely imaginary, with any choice allowed for $\beta=0$. At all six angles $\theta_0+k\pi/3$ the third harmonic vanishes. The six-point means of $\|p^2\|^2,f(p)^2$ are $N+s/2=g+3s/2$ and $9h/4$ because the only remaining nonconstant frequencies are $\pm2,\pm4$. This proves

$$
 \boxed{\tfrac32s-\tfrac98h\le8-g.}
$$

## 6. The revised certificate

The squared projected norm of $D+X/2-U$ is nonnegative. Expanding the matrix above yields

$$
 4g^2-33g/2
 \le (29/2+g/4)s-5h/2-2j-5e/14+c-47t/28 .
$$

Using the second variation leaves the nonpositive terms $-19t/28-5e/14$. With $g\ge16/3$ the coefficient of $j$ is $g-2>0$, so $j\le s-h$ gives

$$
 4g^2-33g/2\le (25/2+g/4)s-(3g+1/2)h
 \le \frac23(25/2+g/4)(8-g).
$$

For the last inequality one needs $3g+1/2\ge3(25/2+g/4)/4$, automatic here. At $16/3$ the left side is $232/9=696/27$ and the right side is $664/27$. The former increases and the latter decreases thereafter, proving the strict bound. In fact the same argument gives $25g^2-57g-400\le0$ whenever $g\ge4$, or $g\le (57+\sqrt{43249})/50<53/10$.

## 7. Optional sharpening with the same matrix

The proved bound restricts the remaining range to $4\le g<16/3$. Set $d=(g-4)/2\in[0,2/3)$ and $b=2(4-d)/7=(12-g)/7$. With $D+dX-U$ the same expansion gives

$$
\begin{aligned}
 (3+2d)g(g-4)-2d^2g
 &\le \big(10+5g/4-2d(g-4)+2d^2\big)s
 -(4d+2d^2)h-2j\\
 &\quad +2(d^2+3d-3)e/7+bc-47t/28 .
\end{aligned}
$$

The coefficient of $e$ is negative. Substitute $c\le t-g(s+2h-j)$. Since $b\le8/7$ the remaining coefficient of $t$ is negative, and $bg\ge32/7>2$ permits replacing $j$ by $s-h$. One obtains

$$
 g(g^2/2-g-4)
 \le (21g/4-g^2/2)s+(2-4d-2d^2-3bg)h .
$$

The coefficient of $s$ is $8+5g/4-(g-4)^2/2\le44/3$. The coefficient of $h$ is at most $2-96/7=-82/7<-11$. Hence the six-point inequality gives, after division by $g$,

$$
 g^2/2-g-4\le \tfrac23(21/4-g/2)(8-g),
 \qquad g^2+31g-192\le0.
$$

Thus the same argument yields $\displaystyle g\le(\sqrt{1729}-31)/2$. This last step does not assert that equality is attained.
