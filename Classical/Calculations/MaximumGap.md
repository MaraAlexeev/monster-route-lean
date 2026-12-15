# A uniform improvement from the mixed sixth traces

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research draft for review, 15 December. **Proposed result.** Assume the positive real multiplication table and four mixed traces in [Foundations](../Reconstruction/Foundations.md), using their repeated fifth and [Seventh](../Tests/Traces/Seventh.md) consequences. Use in addition the new deductions [GlobalSeven §3](GlobalSeven.md), pending separate review. No group action, axis, VOA, or integral multiplicity argument is used in the new step.

For the **global** maximum $M$ of the full cubic on the unit sphere I obtain
$$
       c=\frac8{M^2}<\frac{259}{50}=5.18,\qquad
       M>\frac{20}{\sqrt{259}} .
$$
The previous bound was $c<5.2$ even locally. The increment is small and the goal is $c=1/2$, or $M=4$. The point of the improvement is the obstruction. If a maximum is too small, many directions have nearly zero second variation there. The maximum inequality makes their mutual cubic products small. The two new trace identities force those **same** products to be large. The contradiction persists after perturbing the spectrum.

## 1. Weighted directions at a maximum

Let $q$ be a maximizing unit vector, $e=2q/M$, $f=\omega-e$. Then $e^2=2e$. On the transverse space $V=\langle e,f\rangle^\perp$ of dimension $196882$ choose an orthonormal eigenbasis $u_i$ of $L_e$ with energies $h_i\in[0,1]$ by Norton and the second variation. Put $d_i=1-h_i$ and $W_{ijk}=(u_iu_j,u_k)^2$, counting ordered indices.

Use arbitrary numbers $0\le p_i\le1$, the diagonal matrix $P$ of these numbers and $D=I-L_e|_V$. Write $N=\sum p_i$, $H=\sum p_i d_i$ and
$$
        T=\sum p_i p_j p_k W_{ijk}.
$$
Then
$$
                T\le M^2 N (3+9H/4). \tag{1}
$$

Indeed put $F(v)=(v^2,v)$. At unit $v\perp e$, $h=(ev,v)$, compare $a q\pm\sqrt{1-a^2}v$ to the maximum with $a=h/(2-h)$. This gives
$$
 |F(v)|\le M(1+h/2)\sqrt{1-h}.
$$
For $h=1$ take $a\uparrow1$ in the original inequality. Therefore on $V$ the absolute cubic is bounded by $(3M/2)\|v\|^2\sqrt{(Dv,v)}$. Fix $w=u_i$ and a unit $v\in V$ perpendicular to $w$. Add the cubic on $w\pm\sqrt3 v$ and subtract $2F(w)$. The result is $18(w,v^2)$. Since $w$ is a $D$ eigenvector, this gives
$$
 |(w,v^2)|^2\le\frac{M^2}{36}\big(4\sqrt{d_i+3(Dv,v)}+\sqrt{d_i}\big)^2
 \le M^2\big(\tfrac34d_i+\tfrac32(Dv,v)\big).
$$
The last step is weighted Cauchy. Without the small-deficit estimate the same identity and $|F(z)|\le M\|z\|^3$ give $|(v,w^2)|\le M$ for perpendicular unit vectors, on interchanging them.

Compute $\sum_{j,k}p_jp_k W_{ijk}$ as the squared Frobenius norm of $P^{1/2} L_w P^{1/2}$ on $V$, compressing before multiplication by $P^{1/2}$. The row and column through $w$ contribute at most $3M^2$ by the last estimate and the ordinary diagonal bound. Diagonalize the remaining block on $V\cap w^\perp$. For each orthonormal eigenvector $v$ substitute $P^{1/2}v$ in the squared estimate by homogeneity. Since its norm is at most one, summing gives a bound $M^2(3d_iN/4+3H/2)$ on this block. Multiply by $p_i$ and sum to get (1).

## 2. A test near the extreme spectrum

Assume $5.18\le c\le5.2$. Take $r=4/15,\ s=3/5$, $A=(1-r)^2(1-s)^2$ and set
$$
 p(x)=x(x-r)^2(x-s)^2/A,\quad
 g(x)=A p(x)(1-x)(2.27-x),\qquad p_i=p(h_i).
$$
These weights lie in the unit interval. On the charge interval,
$$
 N\ge12680,\qquad
 \sum_i g(h_i)\le1.67,\qquad H\le 1.67/(1.27 A)<15.283 .
$$
Indeed the first sum uses the first five moments. In the second one increase $2.27$ to $5/2+7c/24-26/15$ and use the seventh trace. The third follows at once.

Use the eight symmetric functions of two energies
$$
 K(x,y)=(1,x+y,x^2+y^2,xy,x^3+y^3,xy(x+y),(x-y)^4,xy(x-y)^2).
$$
Let $b(x,y)$ be their linear combination with coefficient vector
$$
 \frac1{10000}(-5870,21347,-125370,153786,196836,-161772,-88651,-336869).
$$
The coefficients were found by maximizing the score at $h=1$ on a grid, then rounding downward in the constant term. No approximation enters these inequalities:
$$
\begin{aligned}
 b(x,y)&\le p(x)p(y)+180(g(x)+g(y)),\quad 0\le x,y\le1,\\
 \sum_{j,k}W_{ijk} b(h_j,h_k)&\ge108-500d_i,\\
 \sum_{j,k}W_{ijk}p_j&\le950 .
\end{aligned} \tag{2}
$$
The last bound uses $p(x)\le .003+x(20x-7)^2/169$. By symmetry of $W$ in **all** slots, the cost of the two error terms in the first line is at most $360\cdot950\sum g(h_j)$ after summing with weights $p_iW_{ijk}$. Consequently
$$
  \frac{T}{N}\ge108-\frac{500H+360\cdot950\cdot1.67}{12680}>62,
  \qquad
  \frac{T}{N}\le\frac8{5.18}(3+9H/4)<58 .
$$
This proves the claim using the previous exclusion of $c>5.2$.

## 3. Verifying the polynomial bounds

[Exact checker](maximum_gap.py), with the [mixed row formulas](../AxisMoments/mixed_maximum.py). Run with ordinary Python and assertions. The six old mixed traces on the transverse basis use the centered energies $x-c/12,y-c/12$ with $n=c(24-c)/48$, $b_0=2-c/6$ in that script. Expand back to obtain the first six entries of $\sum W_{ijk} K(h_j,h_k)$ for fixed $i$. For the last two use GlobalSeven (5) with $h=h_i$ and subtract from the corresponding full sum for each function $\phi$ the contributions
$$
 \frac{4h^2}{c}\phi(2,h)+\frac{4(2-h)^2}{24-c}\phi(0,h).
$$
These are the two orders involving respectively $e$ and $f$ normalized. At $h=0$ the commutator vanishes. The formulas therefore remain valid there.

To check (2), interpolate the pointwise polynomial on the unit square in bidegree $(7,7)$. For the two row tests multiply the differences by $c(24-c)$ and rescale the charge interval to $[0,1]$. Bidegree $(7,6)$ suffices in $(c,h)$ as each centered mixed moment uses at most three copies of the centered stress, with at most the single denominator $n$ from deleting its line. Convert the univariate power bases to Bernstein bases one coordinate at a time. Subdivide at midpoints until all coefficients are nonnegative. The pointwise test takes 94 rectangles, both row tests pass before subdivision. This checks intervals and includes both endpoints.
