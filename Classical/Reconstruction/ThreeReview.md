# Independent review of the three-coordinate extension

**AI review, 14 December 2026.** [SeedReview](SeedReview.md) passes. The saturation argument eliminates all higher representations. A given metric $`J_3`$ extends to $`J_{24}`$. The proof still needs the initial $`J_3`$. The extension alone uses only the diagonal fifth in addition to the lower mixed traces, by the last paragraph below.

## Shifts and scalar terms

The displacement of $`[X_{ij}(t),X_{jk}(s)]`$ in positions $`i,j,k`$ is $`(t,s-t,-s)`$. This recovers both parameters even when one is zero. A reversed ordered pair changes the signed shift, so brackets on two outgoing or two incoming arrows of positive size vanish. The same-pair commutation for different sizes, and commutation with a zero component on the same pair, follow by writing one nonzero arrow as $`[E_{ik},E_{kj}]`$. Jacobi gives the diagonal differences and the ordinary $`\mathfrak{sl}_3`$ brackets. All spectral projections defining the arrows are real. After saturation, $`E_{ij}E_{ji}`$ with any one $`j\ne i`$ is the coordinate projection on the natural copies of this size.

On a complex tensor piece, the polynomial highest weights $`(a+b,b,0)`$ have a common zero eigenvector for each fixed rank-one input by taking the tensor product of zero eigenvectors. Hence $`F\ge0`$. Averaging the normalized scalar traces gives $`A_2=\mathrm{tr}(F_0^2)/5`$ and $`A_3=12\mathrm{tr}(F_0^3)/35`$. The scalar contribution to (2) is therefore
```math
\frac{h\,\mathrm{tr}(F_0^2)-3\mathrm{tr}(F_0^3)}5.
```
It is nonnegative, with equality for a nonconstant scalar only when $`F`$ has rank one and no nontrivial factor occurs. Cross terms between the scalar and the quadratic trace of a factor integrate to zero since that quadratic trace is invariant under rotation.

## The positivity check

The normalized coefficients from the character expansion are $`I_2=(p_2(y)-2)/8`$ and $`I_3=3p_3(y)/20`$. In particular the stated ratio and its bound have the right normalization. For $`d\ge4`$ the residual in parentheses in §3 is at least $`t(6d-21)/20+3t^2/4>0`$. The cases with $`d\le3`$ and positive ratio are precisely the three symmetric powers listed.

In §4 the real curvature form has a positive Hermitian extension. On the specified two wedges the negative cross term uses $`\rho(S_{23})v_2`$ and $`\rho(S_{13})v_1`$, whose inner product is $`\sqrt a`$. The diagonal subtraction from the distinguished factor is $`0,(a-1)t^2`$. The spectator subtractions left after averaging are nonnegative losses on the diagonal only, so discarding them preserves positivity. The constant terms on both diagonals are $`4(h-at)/3`$ after averaging permutations. This gives exactly (3).

Put $`q=4s/t`$. The determinant divided by $`t^2`$ is $`q(q+(a-1)(2-t))-a(1-t)^2`$. At the proposed threshold $`(7-2a)/5-t`$ it equals $`-11/25+t/5`$ for $`a=2`$ and $`-54/25+6t/5`$ for $`a=3`$. Each is strictly negative throughout the corresponding nonnegative-threshold range. This excludes both factors at equality. For $`a=1`$, $`q\ge|1-t|`$ suffices. Two surviving natural factors would require $`h\ge2\min t`$ and $`h<7\min t/4`$ simultaneously.

## Independent trace evaluation and a shorter count

For a separate check of the earlier draft take $`X=S_{12}`$, $`Y=P_1-P_2`$, $`Z=H-\omega/8`$ and $`B[h]=-\mathrm{Tr}_W([H_1,X_{12}]^2 T_H)/2`$. Restoring the scalar line adds $`1/3`$ to the first tree coefficient and $`1/9`$ to the adjacent metric coefficient in the cyclic fifth law. Direct rational contraction, grouped by starting position with the word shifted left, gives
```math
\begin{aligned}
ZXXYY&:\quad (385/2,\ 686/3,\ -847/6,\ 1267/6,\ -847/6),\\
ZXYXY&:\quad (-847/6,\ -406/3,\ 63/2,\ 70/3,\ 77/3).
\end{aligned}
```
The totals are $`350,-196`$. The lists in the earlier draft gave the same calculation grouped by coefficient, each coefficient summed over all five starting positions. Thus $`B=282-5=277`$ and $`B[h]=(350+196)/4+282/4-10=197`$.

The revision correctly omits the weighted commutator entirely. Use $`T_4=B`$ to obtain $`S_4`$ from the fourth diagonal trace. Then the cubic with one $`H`$ gives $`T_5`$, and the fifth diagonal gives $`S_5`$. At this stage $`S_4[h]=S_5`$ since $`h=\delta`$ on every nonconstant scalar piece. Therefore the fourth power with one $`H`$ gives $`T_4[h]`$ by subtraction. Continue as in [Border §4](Border.md). All these weighted traces are coefficients of diagonal powers since $`T_D,T_H`$ commute. The same coefficient extraction in [BorderReview §3](BorderReview.md) works for the final projector at rank three. Its two natural energies are $`1`$ and $`11/16`$. No assertion about the fifth hypothesis in the subsequent reconstruction is needed here.
