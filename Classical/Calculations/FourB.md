# Four exact product identities around a 4B subalgebra

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation for independent review. No recognition theorem is used in deriving the identities. I have not proved that a perpendicular pair exists. Paths in this note refer to `Classical`.

## A strict ambient maximum

Use the five-dimensional algebra and normalization of `WeightTwo/double-top/Local.md`. Write $p_\pm,q_\pm$ for its two pairs of unit axes and $r$ for its central unit axis. Suppose only that the algebra is contained in a finite-dimensional real commutative algebra with positive invariant form and that all five axes act as positive contractions on the orthogonal complement. This follows from the Ising spectrum for a VOA. It is a separate hypothesis if one only knows trace laws.

Take $h=c^2=13/23$, $j=d^2=10/23$, $c,d>0$, $s^2=5/14$ and
$$
 x=\big(c(u_1-u_2)+d(v_1-v_2)\big)/\sqrt2.
$$
Then $p=x^2$ is perpendicular to $x$, $xp=Ax$, $A=\|p\|^2=1270/161$. At $(x+tz)/\|x+tz\|$ for $z\perp x$, the loss of squared slope has quadratic coefficient
$$
 D(z)=2A\|z\|^2+9(p,z)^2-2(p,z^2)-4\|xz\|^2.
$$
There are no mixed terms between the subalgebra and its orthogonal complement by invariance. On the algebra separate the odd tangent under exchange of indices, giving $46hj=260/23$ on the unit tangent by the polynomial of Local.md. For the even tangent use the basis $r,(u_1+u_2)/(s\sqrt2),(v_1+v_2)/(scd\sqrt2)$. With $G$ its metric, the three leading minors of $D-5G$ are $26885/3703,33216530/85169,1946745910/48139$ by direct substitution.

On the complement write $x=a(p_+-q_+)+b(p_--q_-)$ and $p=a'(p_++q_+)+b'(p_-+q_-)-12r/161$. Here $a+b=8c/\sqrt{70}$, $a-b=4d/\sqrt{14}$, $a'+b'=4(3+h)/7$, $a'-b'=12\sqrt5 cd/7$, all four coefficients nonnegative. A difference of positive contractions has norm at most one. Thus $\|L_x\|^2\le64h/70$ and $L_p\le 8(3+h)I/7$ there. Consequently $D\ge (4476/805)G$ on the complement. This proves $D>5G$ on the entire tangent space, with no global cubic bound. Other orientation choices follow by sign changes in the restricted table.

## Exact products in the full space

For the rest take the stronger VOA setting of `AxisMoments/BabyMoments.md`, including the fusion rules and trace calculations there. This is **not** claimed to follow from the four trace laws alone. Let $e=r/2$, $f=\omega-e$, $X=\ker(L_e-1/2)$ and $C=\ker L_e$. Put $c(x,y)=xy-2(x,y)e$, $c_x=c(x,x)$ and $A_a=L_a|_X$ for $a\in C$. Write $v_i$ for the two unit directions of the 4B table, $f_i=7c_{v_i}/30$ for the two tricritical stresses, and $g=f-f_1-f_2$, with $(g,g)=221/20$. These stresses commute as Virasoro actions, by the zero products and positivity. Denote joint energies for $f_1,f_2$ by subscripts in **tenths**. Outside $v_1,v_2$ in $X$, set
$$
 Y=X_{10},\quad Z=X_{01},\quad W=X_{11},\quad N=X_{00}.
$$
Their dimensions are $1105,1105,833,1326$. In the following table take the product of the two spaces, then orthogonally project to the indicated part of $C$. For this ordered tensor product map $P$, the assertion is $PP^*=bI$ on the entire target.

| Inputs | Target | Dimension | $b$ |
|---|---|---:|---:|
| $Y,Z$ | $C_{11}$ | 21658 | 10 |
| $W,N$ | $C_{11}$ | 21658 | 9 |
| $Y,N$ | $C_{10}$ | 23205 | 12 |
| $W,Z$ | $C_{10}$ | 23205 | 7 |

Exchange the subscripts for two more identities with target $C_{01}$. The projection is essential for the last row, which can also have output in $C_{16}$. These are statements about all inputs together, not assertions that multiplication by each fixed vector is surjective.

### Trace inputs and dimensions

We use full symmetry of $U(x,y,z,w)=(c(x,y),c(z,w))$ and $c_x^2=4c(x,A_{c_x}x)/3$ from BabyMoments. On $C$ write $B_a=L_a|_C$. The needed traces are
$$
\begin{aligned}
 \operatorname{tr} A_a A_b&=38(a,b)+68(f,a)(f,b),\\
 \operatorname{tr} A_a A_b A_d&=5(ab,d)+4\sum_{\rm cyc}(a,b)(f,d)+8(f,a)(f,b)(f,d),\\
 \operatorname{tr}B_a&=2\dim(C)(f,a)/(f,f),\\
 \operatorname{tr}B_a B_b&=2406(a,b)+2584(f,a)(f,b).
\end{aligned}
$$
These are the primary traces of BabyMoments and `AxisMoments/BabySquare.md` expanded using $A_f=3I/2$, $B_f=2I$, $\dim C=96256$. Multiplication by an $f$-primary is traceless on both spaces. By the peak calculation of BabyMoments, $A_{f_i}$ has energies $3/2$ once on $v_i$, $1/10$ with multiplicity 1938 and zero otherwise. The mixed second trace yields $\dim W=833$, giving all four dimensions on $X$.

On $C$ the transverse energies of $f_i$ are among $0,1/10,3/5,3/2$. Indeed, besides $f_i$ every eigenvector orthogonal to it is highest by grading, and the two spin labels are excluded by the $v_i$ simple current switch in the final section of Local.md. For an $e$-vacuum top the Ising switch changes energy by $1/2$, whereas a fixed tricritical label changes by zero, impossible modulo one. On the $1/10$ space of $A_{f_i}$ the map
$$
 m_i(x)=c(v_i,x)
$$
has squared scale $\mu=3/7$ by full symmetry and $A_{c_{v_i}}=(30/7)A_{f_i}$. Its image has $f_i$ energy $3/5$ by tricritical fusion and retains the other energy since $v_i$ is in the other vacuum top. This last assertion uses vanishing complementary translation. The trace of $B_{f_i}^2-B_{f_i}/10$ after removing $f_i$ is $2907/5$, exactly exhausted by these 1938 vectors. Thus $m_i$ fills the entire $3/5$ space, with no $3/2$ space, and the first trace gives 45696 vectors at $1/10$.

In particular $C_{66}=0$, $\dim C_{61}=\dim C_{16}=833$, $\dim C_{60}=\dim C_{06}=1105$. Now $\operatorname{tr}B_{f_1} B_{f_2}$ gives $\dim C_{11}=21658$. Subtraction gives $\dim C_{10}=\dim C_{01}=23205$ and $D=C_{00}\ominus\mathbb Rg$ of dimension 24309.

### Two families of quadratic forms on 833 variables

For $y\in Y$ put $L_y=A_{m_1(y)}|_W$ and similarly $M_z=A_{m_2(z)}|_W$ for $z\in Z$. The former annihilates the $f_1$ vacuum space in $X$ before restriction, since fusion of $3/5$ with zero cannot land in $X$. It commutes with $A_{f_2}$, so only $W$ can contribute on the $1/10$ space of $f_2$. In particular for every $d\in C$
$$
 \operatorname{tr}_W L_y (A_d)_{WW}=10\operatorname{tr}_X A_{f_2} A_{m_1(y)} A_d=14(m_1(y),d).
$$
Consequently the $L_y$ from an orthonormal basis of $Y$ are traceless, pairwise orthogonal and of squared Frobenius norm 6. The same is true of the $M_z$, and the two families are orthogonal to each other.

For $x\in W$, put $u=\|c_x\|^2$ and $q=(x,x)$. Fusion $1/10$ times $1/10$ allows only zero and $3/5$ as primary energies. Since $C_{66}=0$, the $3/5$ component for $f_1$ of $c_x$ lies in $m_1(Y)$. The component on $f_1$ is $(2q/7)f_1$. Pairing the square identity with $f_1$ gives
$$
 2u/15=2q^2/35+(3/5)\|\operatorname{pr}_{m_1(Y)}c_x\|^2.
$$
Hence for orthonormal bases indexed by $i$
$$
 \sum_i(x,L_i x)^2=\sum_i(x,M_i x)^2=\frac{2}{21}\left(u-\frac37q^2\right). \tag{1}
$$

### A fourth-order contraction from (1)

Write $R_E:C\to\operatorname{Sym}(E)$ for $a\mapsto(A_a)_{EE}$ and $U_E=R_E R_E^*$ with Frobenius metric. In particular $U_E(xx^t)$ has quadratic form $z\mapsto U(x,x,z,z)$. Put $\Lambda=(R_W|_D)^*(R_W|_D)$. The image from $D$ is traceless in all four blocks by the first three $A$ traces, using $A_{f_i}$ and $A_{f_1}A_{f_2}$ as scaled projections after removing $v_i$. Elements of $D$ preserve these blocks and kill $v_i$ by commuting with both actions and orthogonality to $f_i$.

On symmetric matrices let $J(T)=\operatorname{tr}(T)I$, $F(T)=\sum_i L_i T L_i$, $H(T)=\sum_i\operatorname{tr}(L_i T)L_i$. Polarizing (1) gives
$$
 U_W=(J+2I)/7+7F+(7/2)H .
$$
The scalar image comes from $g,f_1,f_2$ and has eigenvalue $833[(13/10)^2/(g,g)+2(1/10)^2/(7/20)]=175$. The two families above have eigenvalue 14. All remaining nonzero spectrum is that of $\Lambda$, since fusion leaves only $D$ besides these images. Consequently $F(I)=(390/49)I$ and $F(L_i)=(-51/49)L_i$.

Set $w=833$, $m=1105$, $\delta=390/49$, $\beta=-51/49$. On symmetric matrices
$$
 \operatorname{tr}F=w\delta/2,\quad
 \operatorname{tr}F^2=(36m+6m\beta)/2.
$$
Indeed the trace of $T\mapsto ATA^t$ is $((\operatorname{tr}A)^2+\operatorname{tr}A^2)/2$. Apply this first to $L_i$ and then to $L_iL_j$, summing and using $F(L_i)=\beta L_i$. Since $H$ is six times a projection, the last display and the scalar action give
$$
 \operatorname{tr}U_W=145775,\qquad \operatorname{tr}U_W^2=1037085,
 \qquad \operatorname{tr}\Lambda=114660,\qquad \operatorname{tr}\Lambda^2=573300.
$$
The last two traces do **not** assert $\Lambda^2=5\Lambda$.

### Why the four constants are exact

For $E=Y,Z,N$ put $K_E=R_E^*R_E$. On $D$ the respective Gram forms are $14I-\Lambda,14I-\Lambda,10I+\Lambda$. Indeed use $10\operatorname{tr}A_{f_i} A_a A_b$ and then the full second trace for $a,b\in D$. In addition to $D$, the support of $K_Y$ is contained in $\langle g,f_1\rangle\oplus m_1(Y)$ by fusion. The corresponding support for $Z$ uses $f_2,m_2(Z)$, and for $N$ only $g$ besides $D$. Thus for $E=Z,N$ the compression of $K_Y,K_E$ to the common support $\mathbb Rg\oplus D$ suffices in taking the trace of their product. The actions of $g$ on $Y,Z,N$ are $7/5,7/5,3/2$.

Let $P$ be multiplication on $Y\otimes E$, with $E=Z,N$ in turn. By fusion the images lie in $C_{11},C_{10}$ respectively. Put $\alpha=(7/5)A_g|_E/(g,g)$ as a scalar. Full symmetry of $U$ gives
$$
 \operatorname{tr}PP^*=1105(\dim E)\alpha,\qquad
 \operatorname{tr}(PP^*)^2=\operatorname{tr}(K_Y K_E)
 =1105(\dim E)\alpha^2+\operatorname{tr}_D[(14I-\Lambda)(K_E)_{DD}].
$$
For the second equality pair $U(y_i,e_j,y_k,e_l)$ as $U(y_i,y_k,e_j,e_l)$ before summing the squares. For the first, pair equal indices and use tracelessness on $D$. These two traces are $216580,2165800$ and $278460,3341520$. Thus $\|PP^*-bI\|_F^2=0$ at $b=10,12$ respectively.

Finally, $A_a$ for $a\in C_{11}$ has only the two off-diagonal pairs $Y,Z$ and $W,N$ by fusion. For $a\in C_{10}$ these pairs are $Y,N$ and $W,Z$. In each case $A_a v_i=0$ by orthogonality to $c(v_i,X)$. The two block norms sum to $19\|a\|^2$ by the second trace, proving 9 and 7.

### One application and the missing step

For $P:Y\otimes Z\to C_{11}$ and $Q:W\otimes N\to C_{11}$, $P^*P/10$ and $Q^*Q/9$ are orthogonal projections. They are unchanged by partial transposition by full symmetry of $U$. The map $Q^*P/\sqrt{90}$ is an explicit partial isometry between the two ranges. These are exact tests for candidate block tables. For example, the radical of $Q(-,x)$ is precisely the set of $w\in W$ for which $w\otimes x$ is perpendicular to the second range.

For $0\ne x\in N$ the rank of $c(x,-)$ is the sum of the four ranks from $Y,Z,W,N$, since their outputs land in pairwise orthogonal spaces and both $v_i$ are killed. By the proposed rank-gap and four-peak arguments in `AxisMoments/PeakIdeal.md` and `AxisMoments/FourPeaks.md`, **two distinct real lines in $N$ with sum at most 2353 would suffice**. Finding even one such line remains open here. The exact projection ranks refer to products on whole tensor spaces and do not imply exceptional ranks on decomposable inputs. The four identities were obtained with the stronger VOA hypotheses, including the square identity which the cited work derives with a fifth trace.

Run `python3 -B stationary.py` and `python3 -B crossing.py` here. They check the scalar arithmetic and the Hessian, not the VOA hypotheses or existence of a new axis.

### Optional way to detect the 21658-dimensional space

Here also use the BabySquare square rule and its vector identity (5). For $y\in Y,z\in Z$ set $a=m_1(y),b=m_2(z)$. The full $A_a,A_b$ are supported on $\mathbb Rv_1+Y+W$ and $\mathbb Rv_2+Z+W$, with $W$ invariant in both. Consequently $[A_a,A_b]$ is just $[L_y,M_z]$ extended by zero. Also $ab=0$ by $C_{66}=0$ and fusion.

For $d\in C_{00}$ one has $d m_1(y)=m_1(A_d y)$. In fact differentiate
$$
 A_{d c_x}x=A_{c_x} A_d x+A_d A_{c_x}x/3
$$
at $x=v_1$ in direction $y$. Using $df_1=0$, $A_d v_1=0$ and $A_{c_{v_1}} y=\mu y$ gives $A_{d m_1(y)}v_1=\mu A_d y$. Since $d m_1(y)$ lies in $m_1(Y)$ and $A_{m_1(y)}v_1=\mu y$, this proves the claim.

For primed variables of the same types, the square rule and reversal give
$$
 \langle [L_y,M_z],[L_{y'},M_{z'}]\rangle_F
 =2(aa',bb')=2\mu^2(c(y,y'),c(z,z'))=2\mu^2(c(y,z),c(y',z')) .
$$
Indeed only $C_{00}$ can contribute to the middle pairing by fusion, and on it the preceding differentiation applies to both sides. Thus the map $Y\otimes Z\to\mathfrak{so}(W)$ given by the commutator has rank exactly 21658 and every nonzero squared singular value equals $180/49$. This is an additional test using the two sets of quadratic forms alone.
