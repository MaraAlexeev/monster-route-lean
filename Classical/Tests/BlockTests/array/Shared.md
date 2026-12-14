# Can the proposed path comparisons hold simultaneously?

**Yes, for the auxiliary matrices.** The [two final arrays](Family.md) admit one simultaneous assignment for every constraint in [Reviewer 2's proposal](../../Averages/Reviewer2.md#the-two-other-proposals), including the radial block. The assignment persists throughout a relatively open subset of the 430-dimensional space of totals. Whether it can come from actual products is a further question.

[Exact checker](shared.py) · [Output A](shared.txt) · [Output B](shared2.txt) · [Independent review](../review/Shared.md)

## What is being compared?

For blocks $A,B$ and intermediate block $j$, form the family $F_u P_j F_v$ over basis vectors $u\in A,v\in B$. Write $R_{AB;jk}$ for its Frobenius inner product with the family at $k$, summed over $u,v$. Write $S_{AB;jk}$ for the pairing with that second family transposed. Equivalently the signed contraction is
$$
 S_{AB;jk}=\sum f_{uwx}f_{vzx}f_{uzy}f_{vwy}
$$
with $u,v,w,z$ in blocks $A,B,j,k$ and $x,y$ unrestricted. We require the reversal symmetries within the pairs and the exchange symmetry $S_{AB;jk}=S_{jk;AB}$. The two inner Gram matrices $R\pm S$ for each fixed $A,B$ must be positive semidefinite by splitting the products into symmetric and skew parts.

For fixed $j,k$ the outer matrix $R$ must also be positive semidefinite. It is the Gram matrix of the blocks $P_j K(P_A)P_k$ as $A$ varies. In this note $U,H,H_2$ and the labels include the radial line $0$ with $r_0=a$. We use zero transverse sums of squares for the examples throughout.

## Choosing the unsigned data

Make $R_{AB;jk}=0$ when $j\ne k$. Put
$$
 R_{AB;jj}=U_{jA}U_{jB}/d_j+E^{(j)}_{AB}.
$$
Use the nonnegative residual matrices in [the intermediate product test](../path/Paths.md#2-the-intermediate-product-matrix-itself). Divide each by $r_{14}-r_1$. Place the residual for weight $r_{14}-r$ at block 1, and the residual for weight $r-r_1$ at block 14. Extend them by zero on the radial index, and take all other residuals zero.

These two weights interpolate every affine function. Thus the unweighted sum over $j,k$ and its first moment agree with the required fourth and fifth traces. The radial contribution is already present in the scalar part since $K(P_0)=X^2/n$ and the summed block squares are parallel to $x$. The residuals kill $1,r$, so the partial sums over $A$ with these two weights are $A_0 U_{jB}$ and $899r_j U_{jB}$ respectively at $j=k$, and zero otherwise, where $A_0=13858/3$. The [independent check](../review/Shared.md#the-unsigned-gram-data-even-admit-positive-matrices) even constructs positive diagonal matrices realizing this unsigned Gram data.

## Choosing the signed data

For each ordered pair $i,j$, impose the following five sums.

| Sum over $k,l$ | Required value for basis vectors $u\in i,v\in j$, summed over both |
|---|---|
| $S_{ij;kl}$ | $\operatorname{tr}(F_u F_v F_u F_v)$ |
| $r_k S_{ij;kl}$ | $\operatorname{tr}(X F_u F_v F_u F_v)$ |
| $S_{ik;jl}$ | $899\|u*v\|^2$ |
| $r_k S_{ik;jl}$ | $\operatorname{tr}(X F_{u*v} F_u F_v)$ |
| $r_k r_l S_{ik;jl}$ | $\operatorname{tr}(X F_{u*v} X F_u F_v)$ |

The weight $r_l$ in the fourth row follows by transposition. The [double insertion](../path/double.md) in the last row uses $H_2$. This is information beyond $U,H$. With any radial index the entry is already prescribed by $S_{0B;jk}=r_j r_k W_{jkB}/n$ and the exchange symmetries. Subtract these contributions once.

Here is a rational completion procedure on the fourteen transverse indices. Split each block indicator into its projection onto $1,r$ in the dimension-weighted inner product and the orthogonal remainder. Evaluate the four slots multilinearly. Whenever two slots carry $1,r$ in one of the combinations in the table, use the prescribed sum. Use zero for every undetermined combination. Direct substitution checks consistency of overlapping prescriptions and all $5\cdot15^2=1125$ equalities.

Finally test $R\pm S$ for the 120 unordered pairs. For transverse pairs the checker proves strict positivity. If $Y=R\pm S$, it verifies $\lfloor1000Y\rfloor-16I\succeq0$ with entrywise floors. The discarded matrix has operator norm at most 15 by the absolute row sums. For a radial outer pair $0,B$ the quadratic form is exactly
$$
 \frac{1}{2n}\sum_{j,k} W_{Bjk}(r_j y_j\pm r_k y_k)^2,
$$
so its zero directions are harmless.

## Why the completion persists

Write $T=\Delta U,J=\Delta H$ as in [the dimension argument](Family.md#3-why-no-hidden-equality-reduces-the-dimension), and $L=\Delta H_2$. The six lowest rows of that system show that $T,J,L$ respectively kill polynomials of degrees at most $3,2,1$. The prescribed contractions with a radial external label are unchanged by the same rows. For example the variable part of an opposite radial sum with one weight contracts the variation of $W$ with $r_k^2r_l$.

Write $D_r=\operatorname{diag}(r)$. Consider changes in the five transverse targets after subtracting the radial contributions.

* Rows one through three kill both $1$ and $r$ on either side. Their radial subtractions change by combinations of $D_r T D_r,D_r J D_r,D_r J,J D_r$.
* Row four, oriented as in the table, kills $1,r$ on the right and $1$ on the left. Its change is
$$
 \tfrac{496}{3}(T D_r+J)-116D_r T-(aJ D_r+D_r L)/n .
$$
The left action of $r$ need not vanish.
* Row five kills $1$ on both sides. This follows from the [double insertion](../path/double.md) and the radial subtraction with change $a(D_r L+L D_r)/n$.

Two prescriptions can overlap only when at least three slots lie in $\{1,r\}$. With three such slots, arrange the occupied pair first. If it is $(1,1)$ or $(1,r)$, each prescription has zero change by the preceding list. If it is $(r,r)$, there is no prescribed opposite contraction on that pair. The two available adjacent contractions agree because the two slots are identical. With four occupied slots, the changes vanish unless all four are $r$. In the latter case the one double insertion is unambiguous. Thus agreement at the checked point continues to hold. The unsigned construction persists by the proven kernels and ranks, and strict positivity on transverse pairs is open.

The missing condition is concrete. One needs **one family of multiplication matrices** $F_u$ from which all these inner products and traces arise. The auxiliary construction gives no such factorization.
