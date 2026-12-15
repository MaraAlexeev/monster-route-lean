# Independent check of the three-energy proof

*Independent AI check of [Three interior energies](../../Papers/ThreeEnergies.md) · 15 December 2026. The argument uses the cited trace identities.* The centered primary line contributes $-3a^7/4$ and the remaining zero-energy lines contribute $(k-1)g_0$. Both are needed. In the conjugacy argument, the Vandermonde matrix is invertible because the roots are distinct. Its determinant and the rational-function denominators remain nonzero under every field embedding. The point at infinity of the modular sieve is covered by the leading coefficient $5k+900$.

[check_levels.py](check_levels.py) independently verifies the first factorization by interpolation with degrees at most $(19,3)$ in $(c,k)$ after multiplying by $D^2$. Each determinant term has degree at most six in $c$ and one in $k$. Replacing column $i$ gives degree at most $9-i$. After $k=-B/A$ the cubic formulas clear with $48A(578c-7)$ and have degree at most 14. The script also recovers all ten sieve survivors and the four charges and products by testing divisors of the primitive quartics.

## Alternative rationality proof using only the product

Keep $k$ fixed as an integer. Write $P=h^3+u h^2+(v h-A)/b$ with $b=48(578c-7)$. Put

$$
 N=b^3D,\qquad Q=b^3\operatorname{disc}(P)
   =u^2v^2 b-4v^3+4u^3Ab^2-27A^2 b-18uvAb.
$$

Both have degree at most nine in $c$, and $N/Q$ is the **integer** product of the multiplicities. If $c$ is irrational, its primitive minimal polynomial of degree at least two divides both $kA+B$ and $N-mQ$, for that integer $m$. Reduce modulo any prime below after clearing powers of 2 and 3. Unless $5k+900$ vanishes, the quartic keeps its degree, so the primitive factor keeps its degree as well by Gauss's lemma. Thus some residue $m$ gives a gcd of degree at least two. The test retains the exceptional leading-coefficient residue automatically.

| Prime | All retained residues of $k$ | Remaining $k$ in $1,\ldots,96256$ |
|---:|---|---:|
| 67 | 8, 21 | 2874 |
| 71 | 33, 57 | 80 |
| 73 | 39, 58 | 1 |
| 79 | 35, 57 | 0 |

This rules out irrational charges independently of both resultants. [conjugates.py](conjugates.py) computes the gcd tests by polynomial division modulo each prime, interpolating the degree-nine polynomials by forward differences. Run this script, the interpolation check and the [block check](potts.py) with Python 3.9 or later and assertions enabled. The [main calculation](three_levels.py) also requires SymPy.
