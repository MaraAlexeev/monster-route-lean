# The same-energy experiment fails at six

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

[Question at weight two](HairQuestion.md) · [A simpler experiment at six](HairSixth.md) · Exact coefficient calculation (additional notebook, hair_same_energy.py)

**Private calculation.** Apply exactly the proposed one-input experiment at weights $`(6,6)`$, with a single uniform auxiliary on the same full energy band. Exchange semicircles. There are two pure primary inputs at those weights with identical ordinary stress measurements and even identical separate chiral densities, yet the exchange expectations differ. This occurs in Moonshine itself.

The lower-energy experiment in the main question remains interesting for precisely this reason. A rule saying that geometry never distinguishes primary labels at any energy would be false.

## Sphere traces before changing coordinates

Use [the setting and two primary unit vectors](HairSixth.md) $`u,v`$ of chiral weight six. Use a positive real basis and real choices of these vectors. Write


```math
T_n(s,t)=\operatorname{Tr}_{V_n}\big(Y(u,s)Y(u,t)-Y(v,s)Y(v,t)\big).
```


Let $`C\ge4`$ be the difference of squared returns in that note. Then


```math
T_n(s,t)=C\,\tau(n-1)(st)^{-6},
```


where $`\tau`$ gives the coefficients of $`\Delta=q\prod_{j>0}(1-q^j)^{24}`$ and vanishes at nonpositive indices. Here is an argument needing only ordinary modularity of one-point traces.

There is no pole at $`s=t`$. Each lower-weight OPE coefficient has zero trace on every shell. Indeed the vacuum contributions cancel and one-point functions of positive primaries below twelve vanish by the cusp argument. This vanishing extends to Virasoro descendants by commuting stress modes through the trace, or by Zhu recursion. At weight twelve the surviving primary contribution is a multiple of $`\Delta`$, the only cusp form up to scale. So the collision value has the stated dependence on $`n`$ and scales as $`t^{-12}`$.

To see that no other terms occur, use induction on $`n`$. With $`t=1`$ the only possible poles are now at zero and infinity. The Laurent coefficient $`s^{n-j-6}`$ comes from transitions between shells $`n`$ and $`j`$. If $`j<n`$, cycling the two finite matrix blocks gives the reverse coefficient on shell $`j`$, which is zero by induction. Hence no powers above $`-6`$ occur. And the rational trace obeys $`T_n(s,1)=s^{-12}T_n(1/s,1)`$ by homogeneity and locality, so no powers below $`-6`$ occur either. This works from the vacuum upwards. At $`n=2`$ the stress diagonal cancels by Ward and the middle coefficient is exactly $`C`$ by the return calculation.

## A finite calculation for the physical local coordinates

A trace over all states includes descendants. They must be transformed in their actual local coordinates. Simply substituting $`\tau(5)=4830`$ as the factor at six gives the wrong answer.

On the semicircle cover $`w^2=(z+1)/(z-1)`$ put the unknown at $`i,1`$ and the auxiliary at $`-i,-1`$. Make the Möbius change


```math
y=\frac{w+i}{(1+i)(w+1)} .
```


The unknown points become $`s=1,t=1/2`$. Their primary derivative factors multiply to $`2^{-18}`$. The auxiliary punctures become zero and infinity. In oppositely rotated local coordinates $`x=-iz`$ and $`x=i/z`$, the germs to $`y`$ and $`1/y`$ are respectively $`f(x)/2`$ and $`f(x)`$, where


```math
f(x)=1+x-\sqrt{1+x^2}.
```


These rotations cancel in the equal-level trace. Use the unitary bra convention, hence the adjoint germ operator at the outgoing puncture. The maps have real expansions in the rotated coordinates. The conformal anomaly common to the sheets is removed by the vacuum ratio.

Put $`f(x)=\exp(\sum_{j>0}c_j x^{j+1}\partial_x)x`$. The coefficients through degree drop six are


```math
-1/2,\quad -1/4,\quad -1/16,\quad 1/48,\quad 5/192,\quad 1/320 .
```


For the normalized germ the operator on states is $`E=\exp(\sum c_j L_j)`$. With $`X`$ the difference of the two products in $`T_n`$, the required unaveraged chiral difference is therefore


```math
2^{-18}\operatorname{Tr}_{V_n}\big(E^\dagger X\,2^{-L_0}E\big)
                         \quad(s=1,\ t=1/2).
```


Only finitely many terms survive. The rational script (additional notebook, hair_same_energy.py) computes them. Expand the exponentials and cycle the incoming word to the left, changing the shell as in the next formula. For clarity the elementary rule for an incoming positive word $`A`$ of weight drop $`a`$ and an outgoing positive word $`B`$ of drop $`b`$ is


```math
\operatorname{Tr}_{V_n}(B^\dagger X 2^{-L_0}A)
 = 2^{-(n-a)}\operatorname{Tr}_{V_{n-a}}(A B^\dagger X).
```


For traces $`T_n(W)=\operatorname{Tr}_{V_n}(W X)`$ of Virasoro words put


```math
D_j=\sum_{z=s,t}\left(z^{j+1}\partial_z+6(j+1)z^j\right).
```


For $`j>0`$ cycle modes by


```math
\begin{aligned}
 T_n(W L_j)&=D_jT_n(W)+T_{n-j}(L_j W),\\
 T_n(L_{-j} W)&=T_{n-j}(W L_{-j})-D_{-j}T_{n-j}(W).
\end{aligned}
```


Otherwise commute modes into order, keeping the central term at charge 24. A leading zero mode multiplies by $`n`$. The empty word was determined above.

The resulting factors relative to the unaveraged difference $`C/2^{14}`$ at auxiliary level two are

| Auxiliary level | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Factor | 1 | $`-20`$ | $`179`$ | $`-933`$ | $`97927/32`$ |

An independent calculation with Virasoro Gram matrices (additional notebook, hair_same_energy_review.py) reproduces all five ratios.

In particular the two chiral diagonal responses with the uniform **full** level-six auxiliary differ by


```math
a-b=\frac{97927 C}{32\cdot2^{14}\dim V_6}.
```

## Same chiral marginals as well

The single auxiliary response on the primary band is Hermitian. Diagonalize its compression to the chosen two-dimensional span. Denote the two eigenvectors by $`+,-`$ and the eigenvalues by $`A,B`$. Their separation is at least $`|a-b|`$. The doubled measured operator is the chiral response times its conjugate on the opposite side, with vacuum normalization on both sides.

Compare the two pure inputs


```math
\frac{|+,\bar+\rangle+|-,\bar-\rangle}{\sqrt2},
 \qquad
 \frac{|+,\bar-\rangle+|-,\bar+\rangle}{\sqrt2}.
```


Their individual chiral densities agree. Their ordinary stress expectations all agree. Their exchange expectations differ by $`(A-B)^2/2>0`$. This is a difference in exact normalized expectations. Nothing here makes the tiny signal an experimentally realistic test of gravity. These comparisons need the stipulated boundary preparations, including coherent superpositions. They need not preserve a specified discrete charge.
