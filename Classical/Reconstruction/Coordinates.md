# Recovering the 98,280 directions from 300 matrices

**Classical argument for review · 14 December 2026**

Assume only the metric coordinate algebra $`J`$ inside the positive table of [the reconstruction](Recovery.md) and the mixed trace identities through four. We will recover the two actions needed in that argument. We prescribe no lattice, lines, decomposition of the complement, or group of automorphisms. We do assume the embedding of $`J`$.

## Statement

Take a real commutative metric algebra $`B`$ of dimension 196,884 with positive invariant form, $`\omega b=2b`$ and $`\|\omega\|^2=12`$. Write $`L_b`$ for multiplication. Require the four mixed trace identities on $`\omega^\perp`$ in [the project’s conventions](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/Local-algebra-next.md#the-equations-on-the-traceless-space). Suppose $`B`$ contains the symmetric matrices of order 24 with product $`D H+H D`$, metric $`\operatorname{tr}(DH)/2`$, and $`I=\omega`$. This subalgebra is $`J`$.

The operators $`\pi(D)=L_D|_{W}`$ on $`W=J^\perp`$ admit an orthogonal decomposition into

* 98,280 one-dimensional summands with action $`2u^tDu`$ for unit vectors $`u\in\mathbb R^{24}`$,
* 4,096 summands of dimension 24 with action $`\operatorname{tr}(D) I/16+D/2`$.

Here we count lines with multiplicity. The subsequent geometry argument distinguishes the directions. This result concerns the action on $`W`$. Products between members of $`W`$ require a separate argument.

## 1. Four different indices

In any orthonormal coordinate frame put $`P_i=E_{ii}`$, $`S_{ij}=E_{ij}+E_{ji}`$ for $`i\ne j`$, $`H_i=\pi(P_i)`$ and $`X_{ij}=\pi(S_{ij})`$. All are self-adjoint by invariance, and $`\sum H_i=2I_W`$.

We give two ways to check the elementary relations used below. First, the full traces of words of length at most four with inputs from $`J`$ depend only on its known metric and product. Subtract the traces on $`J`$. The same traces on $`W`$ must therefore agree with those in the standard example. This includes the squared norm of any quadratic relation, since transposition reverses words. In the reference action the formulas in the statement are known, and one can check the relations there. Here is also a direct check that avoids using that example.

Multiplication operators of commuting symmetric matrices commute. Indeed they can be diagonalized in one orthonormal frame, and mutually annihilating coordinate idempotents have commuting multiplications by the [Norton equality argument](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative). We also have $`H_i\ge0`$ by that inequality. In particular $`X_{ij}`$ commutes with $`H_i+H_j`$ and with every spare $`H_k`$. For distinct $`i,j,k`$,
```math
 C_{ij}=[H_i,X_{ij}]=[X_{ik},X_{jk}].
```
To see this, take the two commuting matrix pairs $`P_i+P_k\pm S_{ik}`$ and $`S_{ij}\mp S_{jk}`$ and average their commutator equations.

For distinct $`i,j,k,l`$ we claim
```math
 X_{ij}X_{kl}=X_{ik}X_{jl}=X_{il}X_{jk}.
```
For $`A=S_{12},B'=S_{34},C=S_{13},D=S_{24}`$ the traces of $`L_A^2 L_{B'}^2`$ and $`L_A L_{B'} L_C L_D`$ on the full table are 52 and 50. Indeed on traceless matrix inputs the fourth full trace is
```math
166[(ab,cd)+(ad,bc)]-116(ac,bd)
+52[(a,b)(c,d)+(a,c)(b,d)+(a,d)(b,c)] .
```
This follows by inserting the scalar line in the primary trace. On $`J`$ the two traces are 4 and 2. For a check, each $`S_{ij}`$ acts by $`S_{ij}\otimes I+I\otimes S_{ij}`$ on symmetric tensors. Expanding the four factors and tracing with $`(I+\mathrm{swap})/2`$ gives those numbers. The two traces on $`W`$ are both 48. The two products in the claim are symmetric, both have squared norm 48, and their inner product is 48. Relabeling proves the claim.

The common product commutes with each $`H_i+H_j`$ among those four indices by choosing the pairing that contains them. It therefore commutes with every one of the four $`H_i`$ separately. Commuting it with $`H_i`$ gives $`C_{ij}X_{kl}=0`$. Rotate the last two coordinates by 45 degrees. The same identity becomes $`C_{ij}(H_k-H_l)=0`$. Transposition gives
```math
 (H_k-H_l) C_{ij}=0. \tag{1}
```

## 2. When can the energies change?

Split $`W`$ into irreducible real invariant subspaces for all $`\pi(D)`$. Orthogonal complements are invariant, so this requires no semisimplicity assumption. Work on one such subspace. Diagonalize the $`H_i`$ together and call their list of eigenvalues on a joint eigenspace a weight.

A nonzero component of $`X_{ij}`$ between two different weights can change only entries $`i,j`$, with their sum fixed. The same component of $`C_{ij}`$ is multiplied by the nonzero change in entry $`i`$. By (1), the other 22 entries of both weights all equal some $`s`$.

Suppose both $`i`$ and $`j`$ differ from $`s`$ at the source. For a spare index $`k`$, neither $`X_{ik}`$ nor $`X_{jk}`$ can change that weight, since each would leave two unequal spare entries. Their commutator then preserves the source weight space. This contradicts the specified component of $`C_{ij}`$. Transposition gives the same conclusion at the destination. Neither endpoint can be uniform, since the other would then have two exceptional entries. Thus the change simply moves one exceptional value between coordinates.

Join weights connected by such a change. Each connected component spans an invariant sum of weight spaces. If there are changes, irreducibility forces the entire list of weights to have the form
```math
 s(1,\ldots,1)+\delta e_i,\qquad \delta=2-24s\ne0
```
with the same $`s`$ throughout. Here $`e_i`$ denotes a coordinate vector.

If no changes occur, all $`C_{ij}`$ vanish. The displayed commutator relation handles pairs of $`X`$'s sharing one index, and disjoint pairs commute. Thus all operators commute and the irreducible summand is one-dimensional.

## 3. Rotating the coordinate frame

In dimension greater than one the preceding description holds in every rotated frame. The number $`\delta`$ is continuous in the frame. Indeed the sum of the cubic traces of $`H_i-I/12`$ on this summand is its dimension times
```math
 \delta^3\left((23/24)^3+23(-1/24)^3\right).
```
During a rotation in any coordinate plane at least one $`H_k`$ remains unchanged. Its fixed spectrum contains $`s`$ or $`s+\delta=2-23s`$, so $`s`$ has only finitely many choices. By continuity it is constant, and plane rotations suffice to reach every rank-one projection.

Consequently $`U_D=(\pi(D)-s\operatorname{tr}(D)I)/\delta`$ takes each rank-one projection to an orthogonal projection. Images of a complete frame sum to the identity and are pairwise orthogonal. Spectral decomposition gives $`U_D^2=U_{D^2}`$. Polarization gives the ordinary action with multiplicity. Explicitly $`U_{S_{ij}}`$ exchanges the $`i,j`$ projection spaces isometrically since its square is their sum and its anticommutator with the first projection equals itself. The identity
```math
 U_{S_{ij}}U_{S_{jk}}+U_{S_{jk}}U_{S_{ij}}=U_{S_{ik}}
```
makes these identifications consistent on triples. Each irreducible summand is one copy of the 24-dimensional action.

On a scalar summand write $`\pi(D)=\operatorname{tr}(RD)`$ with $`R`$ symmetric, positive semidefinite, of trace two. Diagonalize $`R`$ and rotate two disjoint coordinate pairs by 45 degrees. The four-index product identity gives $`(r_i-r_j)(r_k-r_l)=0`$ for any four different eigenvalue positions. Thus all but at most one eigenvalue agree. Write $`R=sI+\delta uu^t`$, $`\delta=2-24s`$. This includes the constant action with $`\delta=0`$. In particular $`\delta\le2`$.

## 4. Counting the two kinds of summands

Let $`n,m`$ count scalar and natural summands, and let $`S_k,T_k`$ be the corresponding sums of $`\delta^k`$, once per summand. For traceless $`D`$ write $`p_j=\operatorname{tr}D^j`$. The third and fourth full trace formulas give $`900p_3`$ and $`432p_4+39p_2^2`$. On $`J`$ the eigenvalues are $`\lambda_i+\lambda_j`$ for $`i\le j`$, so subtract $`28p_3`$ and $`32p_4+3p_2^2`$. On $`W`$ the answers are
```math
 872p_3,\qquad 400p_4+36p_2^2.
```

Average over orthogonal conjugates of the **input** $`D`$. This does not presume any symmetry of the unknown table. For a uniformly distributed unit vector $`u`$,
```math
 \mathbb E(u^tDu)^3=\frac{8p_3}{24\cdot26\cdot28},\qquad
 \mathbb E(u^tDu)^4=\frac{48p_4+12p_2^2}{24\cdot26\cdot28\cdot30}.
```
For example, expand $`\prod_i(1-2z\lambda_i)^{-1/2}`$ for a standard Gaussian and divide the resulting moments by the even radial moments. The polynomials $`p_4,p_2^2`$ are independent on traceless matrices. Compare coefficients to get
```math
 S_3/2184+T_3=872,\qquad S_4=16\cdot98280,\qquad T_4=256.
```
As written these equations alone would not exclude large negative scalar $`\delta`$. But $`R\ge0`$ gives $`s+\delta=(2+23\delta)/24\ge0`$, so $`-2/23\le\delta\le2`$. Hence $`n\ge98280`$. Since $`n+24m=196584`$, put $`m=4096-q`$ and $`n=98280+24q`$ for $`q\ge0`$.

Hölder's inequality and the tangent bound for the fourth root give
```math
\begin{aligned}
 S_3&\le n^{1/4}S_4^{3/4}\le 8\cdot98280+48q,\\
 T_3&\le m^{1/4}T_4^{3/4}\le512-q/32.
\end{aligned}
```
Now $`48/2184<1/32`$. Even one fewer natural summand would make the required third trace impossible. Thus $`q=0`$ and both inequalities are equalities. Every scalar $`\delta`$ is 2 and every natural $`\delta`$ is $`1/2`$, proving the assertion.

## The remaining question

The reconstruction now starts from $`J`$ alone. It still requires this 300-dimensional subalgebra. None of the comparisons above shows that every positive table satisfying the trace identities contains it. See [the arithmetic checks](checks.py).
