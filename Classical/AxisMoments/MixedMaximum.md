# A charge bound for every local maximum

**13 December update.** [A fourth-trace bound and a rational certificate](ChargeTwo.md) exclude the second charge-two spectrum. The earlier tests below explain which constraints it satisfied.

[Research plan §2](../ResearchPlan.md#2-try-to-force-one-axis-without-counting-any) · [Charge-two control](RealDegree.md#3-a-control-for-an-attempted-lower-bound) · [Exact checks](mixed_maximum.py)

**Classical research draft for review.** Let $V$ be a strongly rational holomorphic VOA of CFT type at charge 24 with $V_1=0$ and a compact real form. Assume the invariant form is positive on every real grade, with vacuum norm one. The ordinary character is $j-744$ by holomorphic modularity, the vacuum pole and $V_1=0$. Hence $\dim V_2=196884$. On the unit sphere of the real space $B=V_2$ consider $q(u)=(u_{(1)}u,u)$.

**Every positive local maximum has value greater than $\sqrt{20/13}$.** Equivalently, the associated Virasoro vector has charge $c<26/5$. The proof uses modularity of **two commuting energies** on the entire VOA. It also rules out the original charge-two spectrum. A different integer spectrum at charge two survives this test and 54 mixed trace equations on sums of squared products. Existence of even one Ising axis remains open.

## A degree-seven test

At a positive local maximum of value $M$ put $e=2u/M$. As in the [critical-value calculation](Count.md#4-an-alternative-that-counts-real-roots-directly), $e^2=2e$ and $c=2(e,e)=8/M^2$. On $u^\perp$ the constrained second variation in a unit direction $y$ is $3M((ey,y)-1)$. Thus $e_{(1)}$ has energies $h\le1$ there. In particular $e\ne\omega$.

The vectors $e$ and $f=\omega-e$ generate commuting Virasoro actions. Indeed $(e,\omega)=(e,e)$ by invariance, and skew symmetry gives $e_{(0)}e=L(-1)e=e_{(0)}\omega$ since $V_1=0$. Thus all nonnegative products of $e$ with $f$ vanish. Each energy is nonnegative on every grade. For either action, an eigenvector of negative energy in the first grade exhibiting one would be killed by its positive modes. The norm square of its $L(-1)$ descendant would then be negative.

Put $a=c/24$. On grade $n$ the energies are $h,n-h$. Sum the following function over a joint eigenbasis, with multiplicities,

$$
Z(z,w)=\sum_{n,h} \exp\!\big(2\pi i[(h-a)z+(n-1-h+a)w]\big).
$$

Convergence is locally normal by $0\le h\le n$ and ordinary character convergence. On compact subsets derivatives of total order $t$ cost at most a constant times $(n+1)^t$, absorbed by halving the lower bound on imaginary parts. Apply [Krauel–Miyamoto, Theorem 1](https://arxiv.org/pdf/1501.00124#page=4) to the vacuum, including its final analyticity clause. Both conformal vectors have modes of index $>1$ killing the vacuum, so analyticity of this single vacuum trace supplies the required analyticity for its Virasoro descendants. This gives invariance under simultaneous modular substitution. The one-dimensional multiplier is trivial since $T$ acts trivially and its conjugates generate the group. This use of the theorem requires no rationality of the Virasoro subalgebras.

For $t\ge2$ take the diagonal derivative with coefficient on each term

$$
R_t(n,h)=\sum_{j=1}^{t-1}(-1)^j
 \binom{t-1}{j}\binom{t-1}{j-1}(h-a)^j(n-1-h+a)^{t-j}.
$$

The result transforms with weight $2t$. Here is a direct check. For the slash action of weight zero by simultaneous real Möbius substitutions, diagonal restriction of this constant-coefficient differential operator intertwines translations and dilations with weight $2t$. For the infinitesimal action $z^2\partial_z+w^2\partial_w$, the terms of order $t-1$ cancel since the displayed coefficients $A_j$ obey
$(j+1)j A_{j+1}+(t-j)(t-j-1)A_j=0$ with $A_0=A_t=0$. The remaining action is $\tau^2\partial_\tau+2t\tau$ on the result, as required. These infinitesimal identities integrate on the connected real group. Derivatives are divided by $2\pi i$.

For $t=2,3,4,5,7$, multiply by $E_{14-2t}/\Delta$, taking $E_0=1$. The resulting weight-two differential is holomorphic away from the cusp, hence has zero residue there. Since $V_1=0$ this gives

$$
\sum_{h\text{ on } B} R_t(2,h)+k_t R_t(0,0)=0,\qquad
(k_2,k_3,k_4,k_5,k_7)=(-141444,73764,-28404,8244,324).
$$

These are the $q^1$ coefficients of the multipliers, using $1/\Delta=q^{-1}+24+324q+\cdots$. The analogous first derivative with coefficients $1-a,-a$ has weight two and leading pole zero. Multiplying by $E_4^3/\Delta$ gives $\sum_B h=2a\dim B$. There is no $E_2$ step at $t=6$.

## A nonnegative polynomial

Delete the energies $2,0$ on $e,f$ and write $\sum'$ for the remaining sum of $196882$ terms. Suppose $s=c-26/5\ge0$. On $[0,1]$ the polynomial

$$
P(h)=h(1-h)\left(\frac52+7a-\frac{26}{15}-h\right)
 (h-4/15)^2(h-3/5)^2
$$

is nonnegative. Its top two coefficients have ratio $[h^6]P/[h^7]P=-7/2-7a$, the same as for $R_7(2,h)$. Eliminate degree seven using that residue and degrees five down to one using the lower identities. This yields

$$
\begin{aligned}
\sum' P(h)={}&-\frac{1426334}{16875}s-\frac{395197}{6750}s^2
-\frac{1545601}{54000}s^3-\frac{7667}{1125}s^4\\
&-\frac{20069}{21600}s^5-\frac{77}{720}s^6-\frac5{768}s^7 .
\end{aligned}
$$

The [script](mixed_maximum.py) checks at eight rational values, sufficient because each moment of order $j$ has degree at most $j$ in $c$ under triangular elimination with the sixth moment set arbitrarily to zero. Thus $s=0$ and every remaining energy is $0,4/15,3/5$ or $1$. The first four sums starting with power zero give respective multiplicities $986,1233468/11,70876,141752/11$, impossible. This proves the strict bound. The [Ising threshold](Count.md#4-an-alternative-that-counts-real-roots-directly) is much higher.

## Two tests on products of different vectors

At charge two use the nine transverse energies $h_i=i/9$, $0\le i\le8$. Both rows below satisfy the first five trace identities, with all energies strictly below one.

| Multiplicities in energy order | Seventh residue |
|---|---:|
| 12762, 141701, 14441, 965, 19637, 4175, 1067, 1067, 1067 | $32919040/6561$ |
| 11150, 149596, 268, 10480, 21172, 292, 292, 3220, 412 | $0$ |

The second row adds three successive shifts of the sixth difference vector $(1,-6,15,-20,15,-6,1)$ with coefficients $-1612,-1777,-655$. This preserves powers zero through five.

For each transverse eigenspace take an orthonormal basis $D_i$ and put

$$
W_{ijk}=\sum_{v\in D_i,y\in D_j,z\in D_k}(vy,z)^2 .
$$

These numbers are symmetric and nonnegative. Require also $W_{0jk}=0$ for $j\ne k$. For $v\in D_0$ the positive $e$-modes annihilate $v$ by grading and orthogonality. The norm calculation gives $e_{(0)}v=0$, so $e_{(1)}$ commutes with multiplication by $v$.

Write $x=e-\omega/12$, $n=(x,x)=11/12$, $b=5/3$, $r_i=h_i-1/6$. On $\omega^\perp$ let $F_v$ denote projected multiplication. Then $F_x x=bx$ and $F_x v=r_i v$ for $v\in D_i$. For any such $v$ compute $C_{pq}(i)=\operatorname{tr}(F_x^p F_v F_x^q F_v)$ from the [primary trace formulas](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space), derived from [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16). Repeated inputs kill the alternating remainder. These traces depend only on $i$ for the six pairs below. In a diagonal basis the terms involving $x/\sqrt n$ give the subtraction in

$$
\sum_{j,k} r_j^p r_k^q W_{ijk}
=|D_i|\left(C_{pq}(i)-\frac{r_i^2}{n}(b^p r_i^q+r_i^p b^q)\right),
\qquad (p,q)=(0,0),(1,0),(2,0),(1,1),(3,0),(2,1).
$$

**Both spectra admit exact nonnegative solutions.** The script lists two supports of 43 unordered triples selected by linear programming. It solves on each support by rational elimination, checks positivity and substitutes back into all 54 equations. Distinct permutations of a triple carry the same value. From the repository root run `python3 -B Classical/AxisMoments/mixed_maximum.py`. No external packages are used.

```text
Charge bound and nonintegral equality case passed
Seventh residual 32919040/6561 positive triples 43
Seventh residual 0 positive triples 43
```

These are aggregate masses. The calculation does not supply a trilinear form whose matrices satisfy the trace identities on individual vectors, or verify global maximality. The [matrix test](MatrixTest.md) now excludes both displayed supports and a third one. The second spectrum still passes the [grade-three test](ThermalTest.md).

[Licenses](../../LICENSING.md)
