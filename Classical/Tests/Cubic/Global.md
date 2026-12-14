# A charge-two saddle forced by the multiplication table

Classical argument for review. [Mixed traces](global/mixed_trace.py) · [Exact plane](global/plane_exact.py) · [Continuous test](global/near.py) · [Rational coefficients](global/dual.txt)

Assume the positive real primary multiplication and mixed traces of [SharpSign](../../Notes/SharpSign.md). Use its full algebra, charge convention and Norton inequality. No vertex algebra or lattice realization is required.

**Result.** Suppose $e^2=2e$ has charge two. Delete the lines of $e$ and $\omega-e$ from its energy spectrum.

* If the remaining energies belong to $\{0,1/9,1/3,4/9,7/9,1\}$, then $e$ is a saddle. The squared norm of the cubic restricted to the energy-one space is exactly **528**. All sums of squared products between the six spaces are forced.
* If every remaining energy is within $10^{-7}$ of that set, $e$ cannot be a global maximum. Arbitrarily many distinct energies in each interval are allowed. No multiplicities are assumed.

This recovers the saddle in [PlaneSaddle](../../AxisMoments/PlaneSaddle.md) from spectral support alone. In that paper a particular lattice triangle proves the saddle. Here positivity and short traces force a large cubic on the flat directions.

**Limit.** This excludes one neighborhood of possible spectra. The [separate control](Controls.md) shows why a genuine global maximum plus these particular aggregated tests cannot by themselves exclude charge two. The full identities on individual vectors leave room for further constraints. I have no proof that the full cubic must attain 4.

## 1. What global optimality says on every plane

Put $x=e-\omega/12$, $X=F_x$, $n=11/12$, $a=5/3$. Then $(x,x)=n$ and $x*x=ax$. Write $u=x/\sqrt n$, $b=a/\sqrt n$. A full global maximum at $e$ implies that the primary maximum is $b$. One could otherwise replace $x$ in $e$ by a primary vector of equal length and larger cubic. This preserves every term involving $\omega$.

For any unit $y\perp x$ in primary space let $r=(Xy,y)$, $\lambda=r/a$. The second variation at $e$ gives $r\le a/2$ and Norton gives $r\ge-1/6$. On $su+y$, the primary upper bound gives
$$
|f(y,y,y)|\le b\inf_s\big((1+s^2)^{3/2}-s^3-3\lambda s\big)
=b(1+\lambda)\sqrt{1-2\lambda}.
$$
For $\lambda<1/2$ substitute $s=\lambda/\sqrt{1-2\lambda}$ at the minimum. At equality let $s\to\infty$.

On the space $D$ where $1-\epsilon\le h\le1$ the restricted cubic consequently satisfies $|f(y,y,y)|^2\le (90/11)\epsilon$ for all its unit vectors. For unit $y,z\in D$, polarization using $6f(y,y,z)=f((y+z)^3)-f((y-z)^3)-2f(z^3)$ bounds $|f(y,y,z)|$ by three times the diagonal ceiling. Here $f(v^3)$ abbreviates $f(v,v,v)$. Fixing each basis vector $z$ bounds the operator norm of its restricted slice, hence
$$
\sum_{i,j,k\in D} f(v_i,v_j,v_k)^2\le 9(90/11)(\dim D)^2\epsilon. \tag{1}
$$
All basis sums use orthonormal bases.

## 2. Three more conditional equations

Choose a primary transverse eigenbasis $v_i$. Write $r_i=h_i-1/6$, $w_{ijk}=f(v_i,v_j,v_k)^2$ and $Y_i=F_{v_i}$. For a polynomial $p$ on two variables let $T_i(z^j w^k)=\operatorname{tr}(X^jY_iX^kY_i)$, extended linearly. Then
$$
\sum_{j,k}p(r_j,r_k)w_{ijk}=T_i(p)-\frac{r_i^2}{n}\big(p(a,r_i)+p(r_i,a)\big). \tag{2}
$$
The subtracted row and column use the primary line $u$. Start with the six polynomials $1,z,z^2,zw,z^3,z^2w$ evaluated as in [MixedMaximum](../../AxisMoments/mixed_maximum.py). Add, in order,
$$
 2H_5-2(a+r_i)H_4,\quad z^4-z^2w^2,\quad z^5-3z^4w+2z^3w^2,
 \qquad H_m=\sum_{j=0}^m z^j w^{m-j}. \tag{3}
$$

### The second variation of the seventh identity

Let $S_j=\sum_i r_i^j\operatorname{proj}_{x^\perp}(v_i*v_i)$ in primary space. For $0\le j\le4$, $S_j=0$ by the first five traces with a transverse insertion. Indeed every surviving tree pairs that insertion with a multiple of $x$. Let $T_6^*=\operatorname{tr}X^6$. For $r=r_i$, the first polynomial in (3) has trace
$$
 \tfrac47 C_2(r)+rT_6^*/n+(v_i*v_i,S_5). \tag{4}
$$
Here $C_2$ is the coefficient of $s^2$ on the forest side of [the seventh identity](../Traces/Seventh.md) evaluated at $x+s v_i$. In the pure seventh trace this coefficient is $7T_i(H_5)/2$. The mixed trace contributes $2(a+r)T_i(H_4)+\operatorname{tr}(X^5 F_{v_i*v_i})$ before multiplication by $-7/4$. This gives (4). For reproducibility the five forest coefficients before their scalar multipliers, with $p=ar+2r^2$, are
$$
n^2(2a+3r),\quad n(a^3+2a^2r+4ar^2+4r^3),\quad
n(5a^2r+4ar^2),\quad 2a^3p+2a^2pr+p^2r,\quad
a^3p+4ar^2p+2a^4r+4a^2r^3.
$$
The first variation of the same identity gives $4S_6=(5aI+2X)S_5$. Both variations require the polynomial identity on arbitrary arguments.

### Two independent mixed identities

The other two traces in (3), in order, equal
$$
\begin{aligned}
 U={}&(116nar-23nr^2+38na^2)/9+77n^2/27
        +(37a^3r+16ar^3-53r^4)/3,\\
 V={}&(76n^2a+25n^2r)/27+14na^2r-83nar^2/9+13na^3/18-13nr^3/3\\
 &+11a^4r/6+91a^3r^2/6+5r^5+16ar^4/3-82a^2r^3/3 .
\end{aligned}
$$

Here is a finite proof by tensor norms. [mixed_trace.py](global/mixed_trace.py) gives the complete rational combinations in its function `terms`. The two residuals are one linear combination of forests plus $-T_i(z^4-z^2w^2)$ at degree six, and one plus $T_i(z^5-3z^4w+2z^3w^2)$ at degree seven. Before specialization each diagram has two marked $y$ leaves and the other leaves $x$. Take the squared norm after separately symmetrizing the two sets of leaves. For each pair of diagrams the program joins the $y$ slots in both orders and averages all permutations of the remaining slots. Each contraction uses at most twelve or fourteen cubic vertices respectively. It uses the same short-graph reductions and fourteen-vertex calibration as [Seventh](../Traces/Seventh.md), undoing the factor $\sqrt3$ at every cubic vertex. Both squared norms are exactly zero. Hence the residuals vanish for arbitrary inputs by positivity.

To specialize a forest, components with one $y$ vanish. An unmarked tree with $k$ cubic vertices gives $na^k$. The tree with two $y$ leaves gives $r^j a^{k-j}$ where $j$ counts vertices along their joining path. This produces $U,-V$ as above. The degree-six relation alone needs no fourteen-vertex calibration.

The optional [two additional checks](global/identities.py) give $T_i(z^4-z^3w)$ and $T_i((z-w)^6)$ by the same method. The last check uses up to sixteen vertices, with both calibrations in the existing graph evaluator. In its degree-eight residual the seven-cycle with one fork becomes $-7aV$ because the fork has two $x$ leaves. The pure eight-cycle terms are $-T_i((z-w)^6)$ by symmetry. Neither optional check enters the saddle proof.

## 3. The exact support

Index the shifted central values $R_j$ by $0,\ldots,5$ in increasing order. Through power five the scalar moments force the dimensions
$$
 d=(11142,149688,10692,21384,3888,88)
$$
by Vandermonde inversion. As $\sum_j R_j=a$, the polynomial $\prod_j(z-R_j)$ and the first five cancellations give $S_6=aS_5$. The first variation now gives $(aI+2X)S_5=0$. This is impossible for nonzero $S_5$ since the transverse spectrum starts at $-1/6$.

Write $W_{ijk}$ for the sum of the squared entries in one ordered triple of blocks. Permuting the three indices preserves it. Energy-zero multiplication commutes with $L_e$ by Norton equality, so $W_{0jk}=0$ for $j\ne k$. On the 41 allowed unordered types, sum (2) over each input block for all nine tests. This gives a rational system of rank 34. In the next display $[ijk]$ denotes $W_{ijk}$. Two row combinations give
$$
\begin{aligned}
 [555]-528={}&\tfrac{47}{260}[122]+\tfrac{16703}{21060}[125]+\tfrac{24287}{1053}[155]
 +\tfrac{423}{8320}[233]+\tfrac{82897}{21060}[245]+\tfrac{49279}{2340}[255]+\tfrac{8182}{1053}[355],\\
 528-[555]={}&\tfrac{10663}{2673}[155]+\tfrac{73}{15840}[223]+\tfrac{73}{14080}[233]+\tfrac{707}{13365}[235]
 +\tfrac{13283}{26730}[245]+\tfrac{11086}{4455}[255]+\tfrac{14629}{21384}[355].
\end{aligned}
$$
[plane_exact.py](global/plane_exact.py) obtains each combination by appending the seven single-coordinate rows, solving for $[555]$ and substituting back. All masses are nonnegative, hence $[555]=528$. Setting either list of seven masses to zero raises the system to full rank.

The cubic on the flat space therefore does not vanish, by polarization. In a unit direction $y$ there with nonzero cubic, $Q(e\cos t+y\sin t)=2+t^3 f(y,y,y)+O(t^4)$. Both signs occur.

## 4. Perturbing every energy

Set $\epsilon=10^{-7}$. For a proposed global maximum suppose every $r_i$ lies within $\epsilon$ of some $R_j$. Denote the resulting bands by $j$. For any polynomial expanded as $P(R_j+z)=\sum_k P_{jk}z^k$ write $D_j(P)=\sum_{k>0}|P_{jk}|\epsilon^k$. For each degree-five Lagrange polynomial $L$ at these six centers the [rational calculation](global/near.py) gives $196882\max_j D_j(L)<1$. Its actual sum over energies is the corresponding integer $d_j$ by the first five moments. The number in that band must therefore be exactly $d_j$.

For this part we use all triples, including those with a single index in the lowest band. The [coefficient file](global/dual.txt) gives six vectors $c_j$ followed by six vectors $m_j$, each divided by $10^{12}$. Write $\eta_j(z)=c_j+(z-R_j)m_j$. Use the nine polynomials in the order above. For a basis direction $v_i$ in band $j$, take the combination of (2) with coefficients $\eta_j(r_i)$. Use $g_j(z)$ for its coefficient of the first polynomial in (3), numbered 6 starting at zero.

**Right side.** Let $B(z)$ be the nine right sides at $r_i=z$, replacing $S_5$ by zero and $T_6^*$ by $T_6^0=a^6+\sum_j d_j R_j^6$. Define $F_j(z)=\eta_j(z)\cdot B(z)$ and $J(z)=\prod_j(z-R_j)$. Put
$$
 P=\operatorname{interp}_5(F_j(R_j)),\quad V_0=\operatorname{interp}_5(g_j(R_j)),\quad
 \alpha=\sum_j d_j R_j g_j(R_j)/n .
$$
Here interpolation is at the six centers. The sum of $P$ is $\sum d_jF_j(R_j)>527.999$. Also $T_6^*-T_6^0=\sum_i J(r_i)$, since all lower moments agree. Therefore the absolute loss on the scalar terms is at most
$$
 \sum_j d_j D_j(F_j-P+\alpha J)
 +\left(\sum_jd_j D_j(zg_j/n)\right)\left(\sum_jd_j D_j(J)\right)<1.21 .
$$
The script reconstructs each $F_j$ by rational interpolation on $0,\ldots,8$, enough by its degree.

The unknown transverse trace in (4) need not vanish here. Write $v=[z^5]V_0>0$ and $A=13858/3$. The contribution of $V_0$ to this term is $v\|S_5\|^2$. For the error, the map sending a diagonal matrix of coefficients to the corresponding weighted sum of primary squares has operator norm at most $\sqrt A$ in Frobenius norm, being the restriction of the adjoint of $z\mapsto F_z$. Hence completing the square lower-bounds the transverse contribution by
$$
 -\frac{A}{4v}\sum_j d_j D_j(g_j-V_0)^2> -0.001.
$$
Thus the full right side exceeds 526.78.

**Left side.** Average each triple polynomial over all six permutations, carrying each band with its energy. Subtract one on band triple $555$. On every one of the 56 unordered band triples the resulting polynomial is bounded above by $l_i+l_j+l_k$ for the corresponding bands. To reproduce the constants, expand in deviations from the three centers. If the constant plus the absolute variation bound is nonpositive, skip the box. Otherwise allocate each absolute linear term to its own slot. Distribute the positive part of the constant and the sum of absolute higher terms equally among the slots. Take the maximum allocated value per band as $l_j$. All degree-$k$ terms are weighted by $\epsilon^k$. Direct rational evaluation gives
$$
 3A\sum_j d_j l_j <396.78.
$$
By (2) for $p=1$ each direction has total mass at most $A$. The weighted left side is therefore at most $W_{555}+396.78$. The certified difference gives $W_{555}>130$, where this time 5 denotes the whole highest band. Inequality (1) gives $W_{555}<0.058$. This proves the continuous exclusion.

## Reproduction

From the project root run

    python3 -B Classical/Tests/Cubic/global/mixed_trace.py
    python3 -B Classical/Tests/Cubic/global/plane_exact.py
    python3 -B Classical/Tests/Cubic/global/near.py

The three checks require the standard library and the existing AxisMoments scripts. The optional longer check `python3 -B Classical/Tests/Cubic/global/identities.py` also verifies the extra sixth and eighth rows. The numerical search for coefficients is separate from every rational check.
