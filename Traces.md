# What survives at high temperature?

*Part of [The route to the Monster](README.md)*

## The idea in everyday terms

Imagine two books of accounts. Each page records what happens at one energy level. You are allowed to see only totals. Worse, when you follow an individual transaction, it can take you from one page to another.

There is a way to make the page changes useful. Suppose one operation takes you down three pages and a second brings you back. Start on page ten and total all the round trips. Now start on page seven, do the operations in reverse order and total the trips again. You get exactly the same number. In linear algebra this is the rule that the trace of a product is unchanged when you swap the two factors, even if the two spaces have different dimensions.

Consequently a difference on page ten can tell you something about page seven. Repeat the trick and you reach the beginning of the book, where there are no earlier transactions. This gives equations that every possible book must satisfy.

Why call this temperature? We can give later pages less weight, as statistical mechanics does for high energies. Turning up the temperature gradually removes that preference. In our equations there is a remarkable cancellation. After rescaling, the coefficients forget how far the symmetry shifted the page numbers. What remains is a familiar multiplication rule from the original algebra. That offers a way to test whether two apparently different books could agree in every essential respect.

## A relation common to all twists

Fix a symmetry of period $N$ and an irreducible lowest twisted module $S$. Write $Z_S(v)$ for the formal series whose coefficient of $Q^k$ is the trace of the weight-preserving mode of $v$ on level $k/N$ above the bottom. Extend linearly over weights.

Take homogeneous $u,v$ of weights $p,q$, with $p>0$. Suppose the allowed mode numbers of $u$ lie in $a+\mathbb Z$ where $a=r/N$ and $0\le r<N$. Put

$$
D_a(u,v)=\sum_{i\ge0}\binom{p+a}{i}u_{i-2}v.
$$

In Zhu's square coordinates write $u[m]v$ for the coefficient of $z^{-m-1}$ in $Y(e^{pz}u,e^z-1)v$. The identity proved in [Ward](VOAProof/Ward.lean) is

$$
Z_S(D_a(u,v))+\sum_{m\ge0} H_m(a,Q) Z_S(u[m]v)=0,
$$

where, for each $i\ge0$, we use both values $t=a\pm(i+1)$ and set

$$
H_m(a,Q)=\frac{1}{m!}\sum_{i\ge0}\sum_{t=a\pm(i+1)}
(i+1)t^m\frac{Q^{N|t|}}{1-Q^{N|t|}}.
$$

Every coefficient involves only finitely many terms. The outer mode sum also truncates. Crucially the $H_m$ do not involve $S$.

<details>
<summary>Where the signs and the denominator come from</summary>

Let $A_t=u_{p-1+t}v_{q-1-t}$ and let $B_t$ be the reverse product. The commutator $A_t-B_t$ has trace series

$$
C_t=\sum_{m\ge0}\frac{t^m}{m!}Z_S(u[m]v).
$$

This is twisted Jacobi at index zero followed by [a polynomial change of coordinates](VOAProof/FractionalBracket.lean). Jacobi at index $-2$ gives the difference between the negative-side $A_t$ and the positive-side $B_t$, each with multiplicity $i+1$.

For $t<0$, moving a mode around the trace gives $A=Q^{N|t|}B$ for their trace series. Hence $A=-Q^{N|t|}C_t/(1-Q^{N|t|})$. For $t>0$ one has $B=Q^{N|t|}A$, hence $B=Q^{N|t|}C_t/(1-Q^{N|t|})$. Both contributions therefore enter the displayed relation with the same sign. The Lean proof [telescopes the coefficients](VOAProof/TraceDelay.lean) directly.

</details>

## The limit

Set $Q=\exp(-x/N)$ and $\lambda=ix/(2\pi)$, with $i$ here the imaginary unit. As $x$ decreases to zero, [the scalar limit](VOAProof/ThermalCoefficients.lean) is

$$
\lambda^{m+2} H_m(a,Q)\longrightarrow
\begin{cases}
(m+1)G_{m+2}(0)&m\text{ even},\\
0&m\text{ odd}.
\end{cases}
$$

Here $G_{m+2}(0)$ denotes the constant term in LeanVOA's normalization. The first coefficient is $-1/12$. The dependence on $a$ has disappeared. The even coefficients are exactly those that occur in LeanVOA's change back to the ordinary Zhu circle product.

There is a subtlety about convergence. We used numerical limits of the scalar coefficients. We have made no analytic assumption on the twisted trace series. [The determinant argument](VOAProof/LimitRows.lean) explains how to exploit this distinction. On a finite space, a matrix killing a nonzero formal column has zero determinant. If its entries converge absolutely at a point, its numerical determinant is zero there as well. Even after a common linear rescaling of the rows, their limits cannot supply a basis.

## What this establishes

The identity, scalar limit and determinant argument are checked in Lean. Applying them to uniqueness requires fitting enough relations into one finite space and showing that their rescaled limits, together with the vacuum normalization, span it. Even uniqueness of a twist would leave the problem of identifying the algebra built from that twist.
