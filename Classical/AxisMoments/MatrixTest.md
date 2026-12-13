# A direction forced by the multiplication

**13 December update.** [A fourth-trace bound and a rational certificate](ChargeTwo.md) exclude the second charge-two spectrum. The earlier tests below explain which constraints it satisfied.

[Physics tests](../PhysicsTests.md) · [The original tables](MixedMaximum.md) · [Rational checks](matrix_test.py)

**Proposed classical result.** Suppose the second charge-two spectrum in [MixedMaximum](MixedMaximum.md) occurs. Then the multiplication and the energy operator together determine a nonzero vector perpendicular to both stress tensors. Every symmetry fixing the chosen energy fixes this vector.

The physics idea is to compare products that use the **same states**. [Keller, Mathys and Zadeh](https://arxiv.org/pdf/1705.05862#page=20) study sums of squares of three-point coefficients. [Kos, Poland and Simmons-Duffin](https://arxiv.org/abs/1406.4858) use matrix positivity for mixed correlators. These suggest the question here. The inequalities below come from the weight-two algebra of this theory.

## A basis-independent vector

Use the positive real setting of [MixedMaximum](MixedMaximum.md). The stress tensors are $e,f=\omega-e$. Write $D_i$ for the transverse eigenspace of multiplication by $e$ with energy $h_i=i/9$ and dimension $d_i$, and $P_i$ for its orthogonal projector. The candidate dimensions are

```text
11150 149596 268 10480 21172 292 292 3220 412
```

In each $D_i$ square the members of any orthonormal basis and add. Project perpendicular to $e,f$ and call the result $s_i$. This is a contraction with the inverse metric, independent of the chosen basis. We will prove

$$
\|4s_2+4s_5+s_6\|^2 > 1\,206\,000.
$$

The weights $4,4,1$ came from searching for a short combination that separates the scalar trace constraints from the matrix bound. They count 2,532 terms with repetition, so the average square has transverse length greater than $0.43$. The vector need not be an axis. The stabilizer of $e$ could itself be trivial.

## The matrix bound

On $P=\omega^\perp$ let $F_a$ be multiplication by $a$ projected back to $P$. Put $x=e-\omega/12$, $n=(x,x)=11/12$, $r_i=h_i-1/6$. Then $F_x$ acts by $r_i$ on $D_i$ and by $5/3$ on $x$. Use the trace pairing on symmetric matrices and define, with $a$ ranging over an orthonormal basis of $P$,

$$
K(Y)=\sum_a F_a Y F_a,\qquad A=13858/3,\qquad U=155/3.
$$

The [primary trace formulas](../Notes/Local-algebra-next.md#the-equations-on-the-traceless-space) give $K(I)=AI$, $K(F_z)=899 F_z$ and $\langle F_z,F_w\rangle=A(z,w)$. On the orthogonal complement of the identity and these multiplication matrices, the [fourth trace contraction](SchurCheck.md) gives $K^2=(148/3)K+(1085/9)I$. The two roots are $U,-7/3$. This uses only traces through order four, without assuming the Monster action.

For $R=\sum_i l_i P_i$ let $s=\sum_i l_i s_i$. The component of $R$ along the multiplication matrices has squared norm

$$
\frac{1}{A}\left(\frac{(\sum_i l_i d_i r_i)^2}{n}+\|s\|^2\right).
$$

Indeed $\langle R,F_z\rangle$ pairs $z$ with the sum of squares projected to $P$, whose $x$ component is known. Bounding the remaining eigenvalues gives

$$
\langle R,KR\rangle\le
U\sum_i d_i l_i^2+(A-U)\frac{(\sum_i d_i l_i)^2}{196883}
+\frac{899-U}{A}\left(\frac{(\sum_i l_i d_i r_i)^2}{n}+\|s\|^2\right).
$$

For the left side write $M_{ij}=\langle P_i,KP_j\rangle$. In terms of the squared products $W_{ijk}$ summed over the three transverse bases,

$$
M_{ij}=\sum_k W_{ijk}+\delta_{ij}d_i r_i^2/n.
$$

The last term comes from the single basis vector $x/\sqrt n$ in the sum defining $K$.

## Certifying the lower bound

Take $l_2=l_5=4,l_6=1$ and all other entries zero. In the notation of [the 54 mixed equations](MixedMaximum.md) let $B_{ipq}$ be their right sides, with the factor $d_i$ included. The integer array `dual` in [matrix_test.py](matrix_test.py) gives coefficients $c_{ipq}$ after division by 1100. Its columns are ordered $(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)$. For every allowed unordered triple, the script checks

$$
\sum_{(i,j,k)} \left(l_i l_j-\sum_{p,q}c_{ipq}r_j^p r_k^q\right)\ge0
$$

over its distinct permutations. Multiply by the corresponding nonnegative $W_{ijk}$ once per orbit and sum. This proves

$$
\langle R,KR\rangle\ge
\sum_{i,p,q}c_{ipq} B_{ipq}+\sum_i l_i^2d_i r_i^2/n
=\frac{1388658164}{1485}.
$$

The upper bound with $s=0$ is less than 713,864. Keeping $s$ and solving gives $\|s\|^2\ge51326864441056/42551685$, as claimed. The deduction applies to **all realizations** of this spectrum.

## Three tables that fail

The two earlier tables with 43 positive triples each fail the lower eigenvalue bound. The form $\langle R,(K+7I/3)R\rangle$ is negative on $P_6-P_3$ for the first and on $P_6-P_5$ for the second. This leaves the earlier feasibility claims for the 54 scalar equations intact.

We found a third table for the second spectrum by adding linear inequalities from violating eigenvectors, then solving the equations again over the rationals. It has 55 positive triples. The script verifies the following stronger tests on the span of the nine projectors and the projector onto $x$.

* The projection of $K$ back to this span has eigenvalue $A$ on the identity and lies between $-7/3$ and $899$ on its orthogonal complement.
* For $Y$ a polynomial of degree at most four in $F_x$, perpendicular to $I,F_x$, the projected length of $(K-74I/3)Y$ is at most $27\|Y\|$. Indeed $Y$ is orthogonal to all multiplication matrices by the trace argument below. The two remaining eigenvalues give exactly this length before projection.

**Even this third table cannot come from a multiplication.** For any transverse $w$ the traces $\operatorname{tr}(F_x^k F_w)$ vanish for $0\le k\le4$ by the primary formulas. Every surviving contraction would have to pair $w$ with $x$, since projected multiplication of $x$ by itself is a multiple of $x$. The alternating term in the fifth trace vanishes. The $x$ line contributes zero too. Thus

$$
\sum_i r_i^k(s_i,w)=0,\qquad k=0,1,2,3,4.
$$

For $w\in D_j$, a nonzero entry $(s_i,w)$ requires $W_{iij}>0$. If at most five such indices occur, the Vandermonde matrix forces every entry to vanish. More generally any nonzero sequence must change sign at least five times after zeros are removed. Otherwise put a polynomial root between successive opposite signs. A polynomial of degree at most four could then make every nonzero summand positive.

For $s_8$ the only possible components in the table are in $D_1,D_7$. For $j=1$ the allowed indices $i$ are $1,3,4,7,8$. For $j=7$ they are $1,4,7,8$. This forces $s_8=0$. But the matrix bound at $R=P_8$ forces $\|s_8\|^2>35329$.

### A test that persists when the zeros are filled

Set $p(i)=(i-1)(i-3)(i-4)(i-7)/140$. It equals one at 8. Since $i$ is affine in $r_i$, the last moment identity applies to $p$. On $D_1\oplus D_7$ only $i=2,5,6$ can offset the contribution at 8, since $W_{00j}=0$ there. Cauchy–Schwarz gives

$$
\|s_8\|^2\le
\left(\sum_{i=2,5,6}d_i p(i)^2\right)
\sum_{i=2,5,6}\left(W_{ii1}+W_{ii7}\right)
+d_8\sum_{j\notin\{1,7\}}W_{88j}.
$$

Indeed each squared norm of a projected sum of basis squares is at most the number of terms times the sum of their squared norms, bounded by the corresponding $W$ with both basis indices free. The first factor is less than 19. Together with the lower bound from $R=P_8$ this is a linear necessary condition on any replacement table.

These contradictions eliminate three particular assignments of products. Feasibility of the spectrum itself remains open.

Run `python3 -B Classical/AxisMoments/matrix_test.py` from the repository root. All arithmetic uses the Python standard library.

[Licenses](../../LICENSING.md)
