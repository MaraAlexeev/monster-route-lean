# Sharp bounds on both endpoint eigenspaces

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematical review, 15 December 2026

**Pass.** Either equality forces the other. The two interior energies and their multiplicities then follow. The smaller charge is $1/2$ or $8$. Both cases occur in the reference table. Charge $8$ by itself does **not** force equality, even there.

Assume the positive table and trace laws of [Foundations, §§1–3](../Reconstruction/Foundations.md). The argument below uses only the energy interval and the first five moments from that note. Take $e^2=2e$ with $c=2(e,e)$ in $[1/2,12]$, interchanging the two parts of the split if necessary. Put $d=24-c$. Let $M_h$ be the full multiplicity of energy $h$ for $L_e$. The transverse list omits one copy each of $2$ and $0$, coming from $e$ and $\omega-e$ respectively.

## The two bounds and the converse

Write $\langle p\rangle$ for the sum of $p(h)$ over the transverse list with multiplicity. With $t=c/12$, $a=2-2t$ and $X=F_{e-c\omega/24}$ one has
$$
\langle h^j\rangle=\sum_{k=0}^j\binom jk t^{j-k}\operatorname{tr}(X^k)-(a+t)^j .
$$
This removes just the centered line from the primary space. Substitution gives
$$
\begin{aligned}
\langle 1\rangle&=196882,\\
\langle h\rangle&=16407c-2,\\
\langle h^2\rangle&=1271c^2+2310c-4,\\
\langle h^3\rangle&=93c^3+465c^2+900c-8,\\
\langle h^4\rangle&=(13c^4+120c^3+534c^2+864c-32)/2,\\
\langle h^5\rangle&=(7c^5+100c^4+740c^3+2720c^2+3840c-512)/16 .
\end{aligned}
$$

Set
$$
Q_c(h)=h^2-\frac{c+4}{8}h+\frac{c^2+7c+4}{248},\qquad
D(c)=c^2-55c+748,\qquad
f(c)=\frac{(2c-1)(5c+22)(7c+68)}{2D(c)}.
$$
Then $Q_d(2-h)=Q_c(h)$, $248Q_c(2)=D(c)$ and $248Q_c(0)=D(d)$. Both endpoint values are positive since $D$ decreases to $D(24)=4$ on $[0,24]$. Writing $Q=Q_c$, the displayed moments give
$$
\begin{aligned}
\langle hQ^2\rangle &= 2Q(2)^2 f(c),&
\langle(2-h)Q^2\rangle &=2Q(0)^2 f(d),\\
\langle h(2-h)Q\rangle &=0,&
\langle h^2(2-h)Q\rangle &=0 .
\end{aligned}
$$
The first two identities give exact nonnegative differences
$$
\begin{aligned}
2Q(2)^2\big(f(c)-(M_2-1)\big)&=\sum_{0<h<2}M_h hQ(h)^2,\\
2Q(0)^2\big(f(d)-(M_0-1)\big)&=\sum_{0<h<2}M_h (2-h)Q(h)^2 .
\end{aligned}
$$
Thus either bound is sharp exactly when every interior energy is a root of $Q$. Conversely, if at most two interior energies occur, interpolate $Q$ there by a polynomial $p$ of degree at most one. The two orthogonality identities give $\langle h(2-h)Q^2\rangle=\langle h(2-h)Qp\rangle=0$. This proves the converse without presupposing the positions of the energies.

In fact at least two distinct interior energies occur for every split. For $W_j=\langle h^{j+1}(2-h)\rangle$,
$$
W_0W_2-W_1^2=\frac{31}{2}c^2d^2(5c+22)(142-5c)>0.
$$
The two roots are distinct and interior throughout the range. Their discriminant is $(cd+368)/1984$, the vertex is at $(c+4)/16$ in $(0,2)$, and both endpoint values are positive.

## Why the two integral bounds force the charge

Assume **both right-hand bounds** $m=f(c)$ and $n=f(d)$ are integers, as equality implies. Integrality of the actual dimensions alone would give no such conclusion. The following argument allows an initially irrational charge. Since $f$ increases on $[1/2,12]$ by inspection of its factors, $0\le m\le\lfloor f(12)\rfloor=617$. Define
$$
A_m(x)=70x^3+(953-2m)x^2+(2498+110m)x-1496(m+1).
$$
This is $2D(x)(f(x)-m)$ after cancellation. The charge is a common root of $A_m(x)$ and $A_n(24-x)$. Their sum has degree at most two. In the coordinate $x=12+v$ its quadratic and linear coefficients are $6946-2(m+n)$ and $62(m-n)$, which cannot both vanish for integers $m,n$. Hence an irrational charge would have a distinct **real** quadratic conjugate solving both equations.

* If $m=0$, the only possible charge is $1/2$.
* If $m=1$, then $A_1(x)=(5x+44)(14x^2+67x-68)$. An irrational positive root would have conjugate $z\in(-6,-5)$. There $D(24-z)=z^2+7z+4<0$ and the numerator of $f(24-z)$ is positive. This contradicts $n\ge0$.
* For $2\le m\le617$, $A_m'(x)\ge210x^2-562x+2498>0$ on $x\ge0$. On $0\le u\le10$,
  $$
  -A_m(-u)\ge -A_2(-u)=(70u+31)(u-7)^2+2969-278u>0 .
  $$
  For $u>10$ the numerator of $f(-u)$ is negative and $D(-u)>0$. Thus $A_m$ has only one real root, excluding a distinct real conjugate.

Now $c$ is rational. The leading coefficient of $A_m$ makes $u=70c$ integral, so $35\le u\le840$. The entire remaining check uses integer division.

~~~python
def F(u):
    return divmod((u-35)*(u+308)*(u+680), 2*(u*u-3850*u+3665200))

assert [(u, F(u)[0], F(1680-u)) for u in range(35, 841) if F(u)[1] == 0] == [
    (35, 0, (96255, 0)), (560, 155, (2295, 0)), (728, 363, (1040, 533120))
]
~~~

The numerator and denominator in $F(u)$ represent $f(u/70)$. The last candidate $c=52/5$ fails because $f(24-c)=17685/17$. In particular testing the first bound alone would miss an obstruction.

The two surviving charges give the following **full** dimensions. The interior multiplicities follow from $W_0=1271cd$ and $W_1=31cd(3c+5)$ on the two roots.

| Smaller charge | $M_0$ | Lower interior energy and dimension | Higher interior energy and dimension | $M_2$ |
|---:|---:|---:|---:|---:|
| $1/2$ | 96,256 | $1/16$, 96,256 | $1/2$, 4,371 | 1 |
| $8$ | 2,296 | $1/2$, 126,976 | $1$, 67,456 | 156 |

## A sharp octad and a control

Use the reference algebra in [Recovery, conventions and §1.2](../Reconstruction/Recovery.md), with shortest lines as in [SignReview](../Reconstruction/SignReview.md). For an octad $O$ let $e$ be the diagonal orthogonal projector onto its eight coordinates in $J=\operatorname{Sym}_{24}$. Its product square is $2e$, and its squared norm is $8/2$. This is the whole eight-coordinate stress.

The symmetric $8\times8$ block gives 36 independent vectors of energy two. Every shortest line supported in $O$ contributes one more by the ordinary line action. There are $2\binom82=56$ two-position lines and $2^7/2=64$ even-sign octad lines. Already $36+56+64=156=1+f(8)$. This proves sharpness using only vectors from the even subalgebra, without needing any information about the complement.

For comparison, project onto eight positions that do not form an octad. Such a set exists since there are only 759 octads. There are now just 56 supported lines, and the remaining summand has energies $1/2,1$ by formula (4) of Recovery. Thus $M_2=92$ and both inequalities are strict. A charge-half example is the usual shortest-line axis in the reference table, as in [Two Ising vectors, the triangle](../Notes/Two-Ising-vectors.md).

These calculations classify the equality spectra. They do not classify all sharp charge-eight stresses up to automorphism or establish that every abstract table contains an extremizer.
