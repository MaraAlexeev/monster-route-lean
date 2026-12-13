# The charge-two candidate forces high energies in grade three

**13 December update.** [A fourth-trace bound and a rational certificate](ChargeTwo.md) exclude the second charge-two spectrum. The earlier tests below explain which constraints it satisfied.

[Charge bound and candidate](MixedMaximum.md) · [Exact certificates](thermal_test.py)

**Classical research note for review.** Assume the compact holomorphic charge-24 setup of [MixedMaximum](MixedMaximum.md), with $V_1=0$. Consider its surviving charge-two spectrum for $e$, with complementary vector $f=\omega-e$. The transverse multiplicities at $h=i/9$, $0\le i\le8$, are

```text
11150 149596 268 10480 21172 292 292 3220 412
```

The grade-three residue test **admits nonnegative integer multiplicities**, even with all energies in ninths. It also forces the following counts of joint Virasoro primaries in grade three, with no spacing assumption on that grade. Here $h$ is the $e$-energy.

| Energy range | Required count |
|---|---:|
| $h>2$ | at least 5 |
| $h>5/2$ | at least 4 |
| $h>8/3$ | at least 3 |
| $h>11/4$ | at least 2 |
| $h>2789/1000$ | at least 1 |
| $h\ge299/100$ | at most 5 |

**If grade three also has energies in ninths, exactly five joint primaries have $h=3$.** The commutant of $\operatorname{Vir}(f)$ would then have dimension six in grade three, including the derivative of $e$. Indeed zero $f$-energy forces the positive $f$-modes and its translation to vanish by positivity and the norm identity. Knowing the grade-two energies alone does not justify the spacing assumption.

## Residues and primary counts

The physics precedents are the use of moments and positivity in [Chiang et al., *The Geometry of the Modular Bootstrap*](https://arxiv.org/abs/2308.11692) and of integer degeneracies in [Fitzpatrick and Li, *Improving modular bootstrap bounds with integrality*](https://arxiv.org/abs/2308.08725). Here both energies are holomorphic. We use simultaneous modularity from [Krauel and Miyamoto, Theorem 1](https://arxiv.org/pdf/1501.00124#page=4) as in the [degree-seven test](MixedMaximum.md#a-degree-seven-test).

Let $T_t(n)=\sum_{V_n} R_t(n,h)$ use the diagonal derivative there with $a=1/12$. Its modular weight is $2t$. For $t=2,\ldots,11,13$ write

$$
q^2 E_4^i E_6^j/\Delta^2=\sum_{k\ge0} z_k q^k,
\qquad 4i+6j=26-2t,\quad j\in\{0,1\}.
$$

Multiplication by $E_4^i E_6^j/\Delta^2$ gives weight two. Its zero cusp residue reads

$$
T_t(3)+z_1T_t(2)+z_3T_t(0)=0.
$$

The character gives $\dim V_3=21493760$. The first derivative with coefficient $h-an$ is a holomorphic weight-two form, hence zero. Thus $\sum_{V_3}h=5373440$.

Remove the two vacuum descendants at energies $0,3$. For each transverse grade-two primary of energy $h$, remove its $f$-translation at $h$ and, if $h>0$, its $e$-translation at $h+1$. These are all descendants in this grade since $V_1=0$. Orthogonality and their squared norms $2(2-h),2h$ on unit inputs follow by commuting the adjoint modes. The orthogonal complement consists of joint primaries. This leaves $21111144$ primaries.

An explicit solution gives the following primary multiplicities for $h=i/9$ in increasing order.

```text
 0– 6     860672 13471226 4564 1371991 3498815 1671 1761
 7–13    1527241    74241 99391 33317 96915 31581 4469
14–20      29323     2707 0 1051 203 0 0
21–27          0        0 0 0 0 0 5
```

The script adds back the descendants and checks every displayed residue exactly. This gives a solution to a finite system. Extending it to a modular function or to operator products remains open.

## Why one solution bounds every solution

Write $\mu(P)$ for the sum of $P(h)$ on grade-three joint primaries. The residue equations determine it for degrees through 11 and for every degree-13 polynomial whose roots sum to $S=169/12$. Indeed $R_t(3,h)$ has nonzero leading coefficient since all its leading terms have the same sign. Interchanging $h-a$ and $2-h+a$ multiplies it by $(-1)^t$. Thus its center is $1+a=13/12$ and the ratio of its two highest coefficients at $t=13$ is $-S$. Subtracting the appropriate multiple leaves degree at most 11. There is no multiplier of the required weight at $t=12$. We may therefore use the integer solution above to evaluate all the following sums.

For each strict lower threshold $b$ in the table set

$$
r=(107,359,664,1048,1565)/1000,\quad
d=S-b-2\sum r_i,\quad
P(h)=h(h-b)(d-h)\prod_i(h-r_i)^2.
$$

Here $\max r_i<b<3<d$ and $b+d>6$. The polynomial is nonpositive below $b$ on $[0,3]$ and increasing above it, since even $(h-b)(d-h)$ increases there. Hence the count above $b$ is at least $\mu(P)/P(3)$. The script checks that each ratio lies strictly between the stated bound minus one and the bound.

For the upper bound take $r=(20,119,436,819,1325,1737)/1000$, $d=S-2\sum r_i$ and $P(h)=(d-h)\prod_i(h-r_i)^2$. This is nonnegative on $[0,3]$ and increasing from $299/100$ to $3$ since $d+\max r_i>6$. Pair $d-h$ with one factor $h-\max r_i$ to see this. The ratio $\mu(P)/P(299/100)$ is less than six.

Finally take the monic polynomial with roots

$$
\frac1{9}(0,1,3,4,7,8,9,10,13,16,17,26)
\qquad\text{and}\qquad 17/12.
$$

They sum to $S$. On the ninths grid the polynomial is nonpositive below $3$, and $4<\mu(P)/P(3)<5$. This forces at least five at $3$. The previous upper bound gives equality.

Run `python3 -B Classical/AxisMoments/thermal_test.py` from the repository root. Only the Python standard library is needed.

[Licenses](../../LICENSING.md)
