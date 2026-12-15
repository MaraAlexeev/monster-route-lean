# What the four traces already force at a Potts stress

Assume the real table in [Two interior energies, §2](../../Papers/TwoEnergies.md) and a stress $e$ with the Potts spectrum. Put $f=\omega-e$, $D=L_e$, and delete the two unit lines. Index the remaining spaces $U_i$ by

$$
 h=(0,1/15,2/5,2/3),\qquad d=(57477,129168,8671,1566).
$$

Thus $Z=\ker D=\mathbb R f\oplus U_0$. Write $W_{ijk}$ for the squared Hilbert–Schmidt norm of the restriction of the ambient cubic tensor to $U_i\times U_j\times U_k$, with **one** ordering of the three spaces. The only nonzero entries up to permutation are

| $ijk$ | $W_{ijk}$ | $ijk$ | $W_{ijk}$ |
|---|---:|---|---:|
| 000 | $2485765296/29$ | 111 | 191283456 |
| 011 | 173350632 | 112 | 24764376 |
| 022 | 5977608 | 113 | 2913456 |
| 033 | 459816 | 123 | 1664832 |
| 333 | 68208 | | |

**Proof.** For a unit $y\in U_i$ put $Y=L_y$. The six full traces $\operatorname{tr}(D^pYD^qY)$ for $(p,q)=(0,0),(1,0),(2,0),(1,1),(3,0),(2,1)$ depend only on $i$. Expand $D=L_x+I/15$ for $x=e-j/15$, $j=\omega/2$. Then $(x,x)=29/75$, $x^2=28x/15+29j/225$, and $xy=(h_i-1/15)y$. These determine each trace by §2, including its repeated fifth. The 24 equations are

$$
\sum_{j,k} h_j^p h_k^q W_{ijk}
=d_i\left(\operatorname{tr}(D^pYD^qY)-
\sum_{(l,r)=(2,2/5),(0,58/5)}
\frac{(2-|l-h_i|)^2}{r}(l^p h_i^q+l^q h_i^p)\right).
$$

Here $0^0=1$. The subtractions count both orientations at the deleted lines. Direct substitution confirms the displayed table by [potts.py](potts.py), using just the full traces.

To prove uniqueness, take the difference from this solution. If the first index is zero the last two coincide by endpoint commutation. The four equations with $q=0$ therefore kill this slice by Vandermonde inversion. For each remaining first index the difference is a symmetric three-by-three matrix on the positive levels. In the basis of columns $1,h,h^2$, all pairings vanish except possibly the last diagonal by the six equations. The matrix must be proportional to $ww^t$ with $w=(4,-9,5)$ perpendicular to the first two columns. Full symmetry makes the difference $s w^{\otimes 3}$. The entries 133 and 233 are both zero in the proposed table and would change in opposite signs. Nonnegativity forces $s=0$.

In fact every unit $y\in U_i$ gives block squared norms $W_{ijk}/d_i$. Compare its six equations with the average. For a positive first index the zero-index block can only join $0,i$, and the marginal at zero is recovered by the four equations with $q=0$. The same three-by-three argument then applies. Every first index has a vanishing interior entry so the residual multiple is zero. For index zero use the diagonal argument directly.

**Consequences.** Both $Z+\mathbb R e+U_3$ and $Z+\mathbb R e+U_2$ are subalgebras. Negation of $U_2$ gives a sign on the second subalgebra. For a unit vector in $U_3$ its multiplication compressed to $U_3$ has squared norm $392/9$. For a unit vector in $U_0$ the corresponding squared norm is $8$. No nontrivial choice of signs on whole levels fixing the endpoints can extend to the table, since 111, 112 and 113 are nonzero. Recovering a complex splitting of $U_3$ or a larger global maximum requires more information than these block sums.

**Control.** All transverse energies are below one, so this stress gives a strict local maximum at $\sqrt{10}$. The argument is conditional on the spectrum and does not identify it as the global maximum. In particular the order-three action and weight-three mode identities used in *PottsCubic* require justification under the four table laws alone. Separately, the repaired charge-two spectrum passes the 54 aggregate equations and seventh relation in *MixedMaximum*, yet fails the mean-square inequalities of *ChargeTwo*. See the [charge-two calculation](../../AxisMoments/ChargeTwo.md). Neither set of aggregate tests supplies a competing table.
