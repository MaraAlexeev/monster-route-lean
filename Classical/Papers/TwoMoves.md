# Thirteen points and fifteen primes

*AI-generated research note · 15 December 2026 · For independent review*

**Can an elliptic curve explain the Monster's order?** Here are two calculations which can be compared exactly. The first starts with elliptic curves, uses no Monster elements and gives the entire order. The second starts with two actual Monster elements and detects all fifteen primes on one vector. There is a suggestive overlap in their geometry. The evidence so far does not show why there must be a group.

## 1. Computing the integer from curves

For each prime $p$ look at the set $S_p$ of supersingular $j$-invariants over the algebraic closure of $\mathbb F_p$. Keep $p$ if every one belongs to $\mathbb F_p$. This is [Ogg's condition](https://www.numdam.org/article/SDPP_1974-1975__16_1_A4_0.pdf#page=8). For each retained prime set

$$
 t_p=\begin{cases}
 24/(p-1)&\text{if there is just one invariant},\\
 1&\text{otherwise}.
 \end{cases}
$$

Let $D$ be the least common multiple of the orders of all finite groups of rational $12\times12$ matrices. Then the integer

$$
 \boxed{D\prod_{p\ \mathrm{retained}}p^{t_p}}
$$

is exactly the order obtained by [counting pairs of axes](Crayon.md). This is a numerical identity. We chose dimension twelve in looking for a common expression for the exponents.

**Verification.** The [reduced-form calculation](../Calculations/Finite/Primes.md) determines the primes without using a supplied list. [Minkowski's theorem](https://arxiv.org/pdf/1011.0346#page=3) gives $v_p(D)=r+v_p(r!)$ for $r=\lfloor 12/(p-1)\rfloor$. To see the two terms, fit $r$ copies of the rational cyclotomic representation of order $p$ into twelve dimensions. Rotate them independently and also permute the copies.

| $p$ | $v_p(D)$ | $t_p$ | Sum |
|---|---:|---:|---:|
| 2 | 22 | 24 | 46 |
| 3 | 8 | 12 | 20 |
| 5 | 3 | 6 | 9 |
| 7 | 2 | 4 | 6 |
| 11 | 1 | 1 | 2 |
| 13 | 1 | 2 | 3 |
| 17, 19, 23, 29, 31, 41, 47, 59, 71 | 0 | 1 | 1 |

The starting point for this calculation is [Duncan and Swisher, Theorem 1.2 and Remark 1.3](https://arxiv.org/pdf/2602.09135#page=2). Their elliptic formula gives the correct exponents for $p>3$ and gives 36 and 18 at 2 and 3. The factorial valuations $v_2(12!)=10$ and $v_3(6!)=2$ account numerically for both differences. This does not extend their proof of a modular-function identity at those primes.

There is also a quick arithmetic check. The six denominators of $B_{2k}/(4k)$ for $1\le k\le6$, with $B_n$ the Bernoulli numbers, are $24,240,504,480,264,65520$. Their product is $D$. The [integer script](../Calculations/Finite/primes.py) verifies both calculations.

**A failed explanation.** Each prime power in $D$ can occur separately. They cannot all occur in one finite rational twelve-dimensional group. Average a positive rational form. An order-13 element forces its determinant to have square class 13. A subgroup of order 49 forces the same determinant to be a square. The [alternating-matrix argument](../Calculations/Finite/Primes.md) proves the contradiction and describes genuine local symmetry groups on the Leech torus for the five singleton primes. This rules out one tempting way to turn the formula into a construction.

## 2. A plane from a marked curve

Take $i^2=-1$ over $\mathbb F_3$ and work in $\mathbb F_9$. The curve

$$
 E:\ y^2=x^3+ix+1
$$

has thirteen rational points. Mark $P=(0,1)$ and label $aP$ by $a$ modulo 13. The line $y=1$ meets the cubic at $P,3P,9P$. Adjoin the origin $O$ and write $D_0=\{0,1,3,9\}$.

**Draw thirteen points in a circle.** Mark those four. Rotate all four together one step at a time. Each pair of points is marked together just once, because the twelve ordered nonzero differences of $D_0$ give all twelve nonzero residues. This constructs the points and lines of the projective plane of order three. In the cyclic labeling, point $P_r$ lies on line $L_s$ if $r+s\in D_0$. These combinatorial lines are not lines cutting the original plane cubic in four points.

![Thirteen cyclic labels and the difference set of four marked points. The three nonzero points are the intersection of the two prime tests.](figures/thirteen.svg)

In the [Norton generators implemented by Seysen](https://mmgroup.readthedocs.io/en/latest/api.html#mmgroup.bimm.Norton_generators), let $U$ be the order-13 move taking the indices $(r,s)$ to $(r-1,s+1)$. Take $X$ to be triality, the first Monster component of the incident product $P_0L_0$ in the Bimonster implementation. We use the explicit choices in the [word file](../Calculations/Finite/crayon.py). The curve labels the plane. The [new construction](Flag.md) gives explicit rules for this lift. Translation by $P$ and the curve automorphism $(x,y)\mapsto(x+1+i,y)$ alone give a group of order just 39.

## 3. One vector detects the primes

Use right actions on the 196,884 ternary coordinates of the existing matrix model. Put a single 1 in coordinate $A_{1,0}$ and zeros elsewhere. The first-return times of this vector under $U$ and under $UXU^2XU^3X^{-1}$ are 13 and 59. Both primes therefore divide the order of $\langle U,X\rangle$. By the [maximal-subgroup list](https://arxiv.org/abs/2411.12230) and the [order-59 correction](https://arxiv.org/abs/2607.28900), the only maximal type containing 59 is $59{:}29$, which has no factor 13. Thus this pair generates the Monster. This short test presupposes the existing group and the subgroup theorem.

Now vary the three gaps between applications of triality,

$$
 W_a(r,s)=U^a X U^r X U^s X.
$$

At $a=1$ the [eleven return times](../Calculations/Finite/Crayon.md)

$$
 13,\ 119,\ 66,\ 95,\ 94,\ 41,\ 29,\ 92,\ 59,\ 71,\ 62
$$

already contain all fifteen primes. We found the family by searching short words. A vector's period can be a proper divisor of a word's order. We checked the orders separately.

For each prime $q$ mark $a$ if **some** $W_a(r,s)$ has order divisible by $q$. Among the 105 pairs of different primes, exactly one pair of tests has an intersection of size three. It is 29 and 41. Put $C=\{1,3,9\}$. The two sets are

$$
 S_{29}'=\mathbb F_{13}\setminus(\{0\}\cup(-C)),\qquad
 S_{41}'=\{0\}\cup C\cup(-C).
$$

Their intersection is $C$, precisely the three intersections with $y=1$. They are also exactly the three values of $a$ for which **all fifteen** primes occur as $r,s$ vary. The witnesses for different primes can differ. This is a finite observation in one specified model.

**Check.** A multiplier conjugates $U$ to $U^3$ and fixes $X$. Cyclic shifts conjugate the product. These symmetries reduce the 2,197 triples to 253 representatives. The [power check](../Calculations/Finite/check_orders.py) verifies each proposed order $n$ by testing $g^n=1$ and moving an explicit vector by $g^{n/q}$ for each prime $q\mid n$. The [incidence check](../Calculations/Finite/incidence.py) compares all prime pairs.

## 4. What survived attempts to break the interpretation?

* **Changing the marking matters.** Reversing triality replaces $C$ by $-C$. Choosing the incident pair $P_0,L_1$ instead gives **four** exponents with all fifteen primes, namely $1,5,8,12$. This uses the same $U$ and the same word pattern. It rules out a rule valid for every incident pair in these coordinates.
* **Three points are easy to obtain.** The multiplier forces any invariant triple to be a multiple of $C$. Adjoining zero then always gives a difference set. The [curve calculation](../Calculations/Finite/Incidence.md) also shows why the unmarked curve cannot single out this triple.
* **Even a smaller group passes a simpler test.** The order of $U^aX$ alone is largest precisely for $a\in C$. A group of order 5,616 acting on the plane reproduces that maximum criterion and has neither 29 nor 41 as a factor.

The clean remaining question is why the **particular** marked pair in §2 gives these two prime supports. A worthwhile proof would derive them from the action of the two moves on geometric data, without looking up the orders of products in the Monster. [Two moves from thirteen points](Flag.md) constructs the matrices directly and leaves the explanation of the prime supports open.

[Reproduction and dependencies](../Calculations/Finite/README.md) · [The finite group argument](Crayon.md)
