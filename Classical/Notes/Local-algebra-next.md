# Finitely many possible Moonshine cubics

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private classical research note, 9 December 2026. This argument is proposed for review. I make no priority claim.

**Theorem.** The complex weight-two algebras, with normalized form and stress tensor, of strongly rational holomorphic VOAs of CFT type at charge 24 with zero weight one have only finitely many isomorphism classes. Each algebra has a finite stabilizer, a closed orthogonal orbit and a representative over the algebraic numbers.

In fact this holds for every complex solution of the equations below, whether realized by VOAs or not. Each solution is infinitesimally rigid modulo orthogonal changes of basis. No positive real form and no nonidentity symmetry are assumed.

The key step is an exact identity for the remaining infinitesimal variation $`h`$ after a change of basis. Six contractions of the trace equations give


```math
-137417280\,h=0.
```


This result leaves open how many of the orbits are realized. In particular it does not prove the existence of a commuting Ising pair. The [reconstruction proof](Orbifold-next.md) gives the additional argument needed for finiteness of the VOAs themselves.

## The equations on the traceless space

Write $`B=V_2`$, with product $`x_1y`$, normalized invariant pairing $`(1,1)=1`$ on the vacuum and stress tensor $`\omega`$. By modularity $`\dim B=196884`$. The form on $`B`$ is nondegenerate, the product commutative and its cubic symmetric. Put


```math
E=\omega^\perp,\qquad u=\omega/\sqrt{12},\qquad
 \lambda=1/\sqrt3.
```


Then $`u`$ has norm one and acts by $`\lambda`$ times the identity. The restricted symmetric tensor $`f(x,y,z)=(x_1y,z)`$ for $`x,y,z\in E`$ determines the entire product. Write $`F_x`$ for the symmetric matrix representing $`f(x,-,-)`$ in orthonormal coordinates. All transposes and contractions below are complex bilinear.

I use the nonalternating part of the trace formulae in [Matsuo, Corollary 4.1 and Remark 4.3](https://arxiv.org/pdf/math/0007169#page=16), including the mixed fifth trace. Remark 4.3 explicitly extends Norton's formulae to the holomorphic, $`C_2`$-cofinite case of this shape. This extension matters because the large-group hypothesis of the preceding calculation is unavailable. The modular reason is that the trace of a positive-weight Virasoro primary through weight ten has neither a vacuum pole nor a constant term. There are no cusp forms in those weights. No sixth trace is used. The [direct sphere calculation](Sphere.md) verifies the precise coefficients here. It also finds a discrepancy in the alternating term of the arXiv version. That term cancels throughout this proof.

Write $`g_{ij}`$ for the metric, $`f_{ijk}`$ for the cubic, $`[ij|kl]=\sum_r f_{ijr}f_{rkl}`$ and $`[ij|k|lm]=\sum_{r,s} f_{ijr}f_{rks}f_{slm}`$. Here numbered slots refer to the inserted vectors, and internal indices run through an orthonormal basis of $`E`$. Put $`C(1,\ldots,r)=\mathrm{tr}(F_1\cdots F_r)`$. The needed equations are


```math
\begin{aligned}
 C(1)&=0,\\
 C(1,2)&=A g_{12}, & A&=4620-2/3,\\
 C(1,2,3)&=899 f_{123},\\
 C(1,2,3,4)&=a([12|34]+[14|23])+b[13|24]\\
 &\quad +m(g_{12}g_{34}+g_{14}g_{23})+n g_{13}g_{24},\\
 a&=496/3,\quad b=-116,\quad m=965/9,\quad n=40/3 .
\end{aligned}
```


The following difference is alternating in all five slots. Only its cancellation under addition of the transposed expression in slots 1 and 2 will be needed.


```math
C(1,2,3,4,5)-\sum_{\mathrm{cyc}}
 \left(
 \frac{89}3[12|3|45]+4[14|3|25]-22[15|3|24]
 +\frac{185}9 g_{12}f_{345}+\frac{10}3 g_{13}f_{245}
 \right).
```

Here is a check of the conversion from Matsuo's full-space constants. For $`x\in E`$ the full multiplication matrix has blocks


```math
R_x=\begin{pmatrix}0&\lambda x^t\\ \lambda x&F_x\end{pmatrix}.
```


A full tree with two cubic vertices contributes the restricted tree plus $`\lambda^2`$ times its metric pairing. A full tree with three vertices contributes its restricted tree plus the two terms obtained by replacing either end by $`\lambda^2 g`$ and keeping the remaining cubic. The term replacing both ends vanishes. On a cyclic trace remove all contributions passing through $`u`$. Two successive internal slots cannot both carry $`u`$. At length four a single visit subtracts $`2\lambda^2`$ from each adjacent tree coefficient, and two visits subtract $`\lambda^4`$ from each adjacent metric coefficient. At length five one visit subtracts $`\lambda^2`$ from the first cyclic tree coefficient and two visits subtract $`\lambda^4`$ from the adjacent metric coefficient. Hence the two metric coefficients at length five are


```math
8+(60-22)/3-1/9,\qquad 8+(8-22)/3 .
```

## Remove the rotations

Let $`h`$ be the derivative of $`f`$ in the equations, equivalently the coefficient of $`\epsilon`$ in a solution over $`\mathbb C[\epsilon]/(\epsilon^2)`$. Write $`H_x`$ for its slices. Differentiating the first two traces shows $`\mathrm{tr}(H_x)=0`$ and that $`D`$ given by


```math
(Dx,y)=\mathrm{tr}(H_xF_y)
```


is skew. For a skew matrix $`L`$ the infinitesimal orthogonal action has slices


```math
H_x=[L,F_x]-F_{Lx}.
```


Its $`D`$ equals $`(2K-A)L`$, where $`K(L)=\sum_i F_i L F_i`$ over an orthonormal basis. Indeed $`\mathrm{tr}([L,F_x]F_y)=2\mathrm{tr}(LF_xF_y)=2(K(L)x,y)`$.

On skew matrices the fourth trace gives


```math
K^2=(a-b)K+(m-n)I.
```


To see this identify matrices with two-tensors. The entry of $`K^2`$ between $`x\otimes y`$ and $`z\otimes t`$ is $`\mathrm{tr}(F_xF_zF_tF_y)`$. Antisymmetrizing leaves the indicated two terms. The two roots are $`845/3`$ and $`-1/3`$. Thus $`2K-A`$ has possible eigenvalues $`-4056,-4620`$ and is invertible. This proves that the infinitesimal stabilizer vanishes. Subtracting a unique infinitesimal rotation, we can and do impose


```math
\sum_{ij}h_{xij} f_{yij}=0 \quad\text{for every }x,y .
```

There is a shorter illustration in the presence of a positive real form. On symmetric two-tensors killed by both metric and product contraction, the same calculation gives $`K^2=(a+b)K+(m+n)I`$. This subspace is invariant since the second and third trace equations give $`K(g)=Ag`$ and $`K(F_x)=899F_x`$. The larger eigenvalue there is $`52-1/3`$. But the differentiated third trace gives $`(K_{12}+K_{13}+K_{23})h=899h`$. On a real positive model even complex variations obey the Hermitian bound $`3(52-1/3)<899`$. On an arbitrary complex solution the three operators need not be Hermitian. The next argument replaces the inequality.

## Six contractions over the complex numbers

All expressions here are symmetric three-tensors. Each graph is a product of trivalent tensors. Vertex 0 carries $`h`$ and each other vertex carries $`f`$. An edge contracts one index at each end. Fill any unused ports by external indices and average over all six permutations of the three external indices. The order of the external ports therefore has no effect. A pair of digits denotes one edge.

| Tensor | Edges |
|---|---|
| $`H=h`$ | one vertex 0 and no edges |
| $`X`$ | 01 02 12 |
| $`Y`$ | 01 02 03 12 23 34 |
| $`Z`$ | 01 02 03 13 24 34 |
| $`W`$ | 01 02 03 14 24 34 |
| $`T`$ | 01 02 03 16 24 26 35 36 45 |

Use the following graphs to contract the differentiated trace equations. The listed cycle has the order of the trace slots. Equivalently, place the chosen trace equation inside that cycle, differentiate its tensors only, and contract against the unchanged exterior $`f`$ tensors. On the trace side move $`h`$ once around the cycle, adding the terms. On the other side replace one cubic at a time by $`h`$. In row 6 add the same construction with the first two **input ports** exchanged before contracting, so the alternating term disappears on differentiation. Take trace side minus tree side except in that final row, where the sign is reversed for display.

| Row | Edges | Cycle |
|---|---|---|
| 1 | 01 02 12 | 012 |
| 2 | 01 02 12 14 24 34 | 012 |
| 3 | 01 02 12 13 24 34 | 012 |
| 4 | 01 02 13 14 23 24 | 0132 |
| 5 | 01 02 03 14 25 26 35 36 46 | 0253 |
| 6 | 01 02 14 25 26 35 36 45 46 | 01452 |

To simplify, erase metric contractions in the usual way. A self-loop on either tensor gives zero. A double edge from $`h`$ to $`f`$ gives zero by the choice of rotation. Replace a pure $`f`$ cycle of length two, three or four by its ordinary trace formula. These rules give, in order,


```math
\begin{aligned}
0&=3X-899H,\\
0&=2Y,\\
0&=2Z-\frac{2549}{3}X+\frac{1085}{9}H,\\
0&=2W+\frac{4826444}{9}H,\\
0&=2T+\frac{4826444}{9}X,\\
0&=\frac{10186924}{9}X-1364Z-2T-\frac{12033520112}{27}H
       +\frac{356}{3}Y+\frac{202}{3}W .
\end{aligned}
```

For instance row 1 is the third trace differentiated and symmetrized. In row 2 the differentiated right side vanishes by a double edge. So does the term with $`h`$ at vertex 0 after collapsing the pure triangle on vertices 1, 2 and 4. The other two terms agree after symmetrization and give $`Y`$ each. Rows 3–6 use exactly the same rules. The [standalone rational calculation](check_local_rigidity.py) expands every entry, including all the placements in row 6. It checks all possible first pure short-cycle reductions recursively in the diagrams encountered. It uses indexed tensors with abstract summed indices, so no arrays of dimension 196883 need be allocated.

Substitution gives


```math
X=\frac{899}{3}H,\quad Y=0,\quad Z=\frac{1145233}{9}H,\quad
 W=-\frac{2413222}{9}H,\quad T=-\frac{2413222}{9}X.
```


The last row becomes $`-137417280H=0`$. Hence every infinitesimal variation was an orthogonal change of basis.

## From rigidity to finiteness

Use the affine scheme defined by the displayed equations on the coefficients of $`f`$ in fixed orthonormal coordinates, imposing the fifth equation by cancelling the alternating term. The group $`O(E)`$ acts on it. At every complex solution the tangent dimension equals $`\dim O(E)`$, since the infinitesimal stabilizer vanishes and all tangents are along the orbit. Its algebraic stabilizer is therefore finite.

Here are details on the passage to global finiteness. Every $`SO(E)`$ orbit has dimension $`d=\dim SO(E)`$. Any boundary of such an orbit consists of smaller-dimensional orbits, an impossibility. Thus each orbit is closed. At a closed point the local dimension is at least $`d`$ from its orbit and at most $`d`$ from its tangent space. Hence the scheme is smooth there, with a single component through that point. The closed irreducible $`SO(E)`$ orbit of dimension $`d`$ is that component. A finite-type scheme has only finitely many components. Passing to the full orthogonal group can only merge orbits. Finally these equations have rational coefficients, so the components after extending from the algebraic closure of the rationals to $`\mathbb C`$ come from components over that algebraic closure. Each contains an algebraic point. This proves the theorem.

## Checks and the outstanding problem

I found the six contractions by generating graphs with a distinguished cubic, eliminating graph relations over the rationals, then isolating a small witness. I rewrote the verification using index lists and the six specified contractions alone. The two calculations agree.

The independent consistency tests in the script close two ports of the undifferentiated fifth equation with the metric, which kills the alternating term. The adjacent closure reduces on both sides to $`(12458342/3)f`$, and the nonadjacent closure to $`808201f`$. The test on a projected Moonshine Ising axis gives fifth moment $`151637275/1327104`$. A negative control increases the first fifth-order tree coefficient by one and decreases the second by one. That error would be invisible on a repeated axis, but breaks the adjacent closure, giving $`12452948/3`$ on the tree side. I tested this perturbation separately and left the correct constants in the script.

The obstruction is now discrete. Rigidity does not show that the solution scheme has a single orthogonal orbit, that every orbit has a nonidentity finite stabilizer, or that a weight-two symmetry extends to the whole VOA. The extension of symmetries follows separately by [reconstruction](Orbifold-next.md). A useful next target would be an invariant function separating the Moonshine orbit from the remaining components whose value can independently be forced by VOA identities. Finiteness supplies no such value by itself.
