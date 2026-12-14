# Review of the affine test

Classical argument for review, 13 December 2026

**Verdict.** The [single-cubic characterization](../Commutators/AxisCubic.md), [vector test](VectorTest.md) at $m=11000$, and [passage to degree $2m$](Torsion.md) check out. The $22{,}000$ rank test uses the two quadratics and both tensor equations. Its corank counts all real centered Ising axes. The proof does not bound this count away from zero.

The skew coefficient in the affine calculation is $1930/9+38108/9=40038/9$. The gcd step works also over dual numbers after choosing an invertible coordinate, so the reducedness argument is valid. The sign is real by finiteness of the complex orthogonal stabilizer, and the projector contraction then recovers a real $v$. On the analytic side the inside-pair contribution to the second moment of the vector test has upper bound $2A(A+k)$ as stated. In fact its exact value is $2[(899+992/3)k+1930/9]$ by the fourth trace. The two slots coinciding at the same endpoint give $899k$ each. The opposite endpoints give the partial transpose of $K^2$, which acts as $(992/3)K+(1930/9)I$ on symmetric pairs killed by both contractions. The simpler bound suffices. The isomorphism from degree $2m$ needs both surjectivity and injectivity. The latter follows because the degree-$r$ kernel of multiplication by $t$ is generated over the leading quotient in degrees at most $m$, and that quotient ends in degree $m-1$.

## Why the leading estimates cannot give existence by themselves

Keep the table and **all coefficients of positive degree** in the unknown vector fixed. In the first tensor equation only, change the constant of $p$ from $17$ to $17+\delta$. The leading forms, estimates at infinity, and degree bounds are unchanged. For the four-equation system **every** nonzero $\delta$ precludes a solution. Indeed the norm and square equations force $(v,v)=564$ and $v*v=92v$. On the triple $(v,v,v)$ the original equation holds automatically by the numerical radial identity, while the modification adds $92\cdot564\delta$.

Even for the **single** tensor equation alone choose $\delta=1/(5j+1)$ with $j$ any nonnegative integer. The origin fails the equation. The metric contraction is unchanged since the slices have trace zero. The matrix contraction in §3 of AxisCubic gains $\delta A I$. Its skew part is unchanged. Thus $w=s v$ and the same $q=Q(s)$ are forced. The two polynomials of §4 become $g+\delta N A$ and $h+\delta A$. Modulo five these are
$$
4s^2(s-2)+3,\qquad 2s^2-s.
$$
The only roots of the latter over an algebraic closure are $0,3$. The former takes values $3,4$ there. Its leading coefficient remains a unit, so the characteristic-zero gcd is one. There is no affine complex point.

These modifications can be arbitrarily small. They are controls for arguments insensitive to lower coefficients. They change the equation, so they cannot serve as counterexamples for the original trace problem.
