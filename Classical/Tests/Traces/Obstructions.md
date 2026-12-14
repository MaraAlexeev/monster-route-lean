# Two tests that still leave room for failure

## A scalar spectrum with a strict local maximum

The [seventh trace](Seventh.md) helps bound the height of the cubic. Does it force the maximizing stress to admit a further independent direction on which it acts by zero? At the level of scalar moment equations there is an obstruction.

Consider charge $c=2$. On the $196882$ transverse dimensions take the following proposed energies.

| Energy, to within $10^{-9}$ | Multiplicity |
|---|---:|
| 0.0624124343284105 | 38,703 |
| 0.08760008438716238 | 74,963 |
| 0.18248612638057396 | 50,002 |
| 0.28205752810645796 | 13,443 |
| 0.4293053362707346 | 2,656 |
| 0.5373395598825378 | 15,353 |
| 0.8645326621137522 | 1,762 |

Hold the last value fixed. Let $F$ be the six errors in the sums of $h,\ldots,h^5$ and $h^7-(49/12)h^6$ against the required values from the first five and adjusted seventh traces. The [rational check](splitcheck.py) finds that at the given center $h_0$ the Jacobian $J$ in the first six variables has inverse with maximum row sum below $1/2$. The residual has maximum norm below $4\cdot10^{-10}$. The second derivative of each scalar test is bounded by 165 on $[0,1]$.

On the closed cube of radius $10^{-9}$, the map $h\mapsto h-J^{-1}F(h)$ has Lipschitz constant at most $165\cdot196882\cdot10^{-9}/2<0.02$. Its displacement at the center is below $2\cdot10^{-10}$, so it maps the cube into itself. Its fixed point is an exact solution of these scalar equations. Every transverse energy is strictly between $0.06$ and $0.87$.

With this spectrum only the complementary stress would be killed. The Hessian at the stress would be strictly negative on the tangent space, and the derivative of normalized squaring there would have norm below $0.87$. Starting nearby would lead back to the same stress. This checks the limits of an iteration argument. We have no example of a full table realizing the proposed spectrum.

## One direction left in the six-index calculation

This is a separate test in the known Moonshine algebra, using the definitions and character inputs of [SixIndices](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/SixIndices.md#the-remaining-scalar). There, the last scalar sought is the value of
$$
 \mu(H)=\sum_{abcdef}H_{abcdef}\operatorname{tr}(G_{ab}G_{cd}G_{ef})
 \quad\text{on}\quad H_{abcdef}=f_{acf}f_{bde}.
$$
After averaging kernels by cyclic rotations of the three pairs and reversal of the six slots, the invariant space has dimension 59. Triangle contractions and the forbidden smaller skew representation on the shifted pairs give a subspace of dimension 51 on which one knows the required values.

Suppose one were also given every change in the answer under swapping the two coordinates in a single unshifted pair. These would determine the functional on the averaged differences $D-(ef)D$ for every invariant six-tensor $D$, with $(ef)$ interchanging the last pair. The cyclic symmetry covers the other two pairs. **Even this extra information leaves exactly one direction undetermined, and the desired scalar depends on it.**

The [exact rank calculation](lastslot.py) takes all 415 diagrams in the [ordered six-slot spanning calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/ordered_six.py). After symmetrization, identifying opposite differences and dropping zeros, there are 103 candidate differences. The ranks of integer Gram matrices, in order, are
$$
 51 \quad\longrightarrow\quad 58 \quad\longrightarrow\quad 59
$$
for the earlier tests, those tests with all the differences, and then adjoining $H$. Thus the component of the averaged $H$ perpendicular to the enlarged test space is nonzero. Adding a multiple of the inner product against that component to $\mu$ leaves all the supplied comparisons unchanged. This is a limitation of linear comparisons of functionals. It gives no alternative table or actual set of blocks with different scalar.

The dimension here is a count of independent scalar tests. The [plane argument](../Commutators/Circle.md) concerns the dimension of a span of matrices. Neither implies the other.
