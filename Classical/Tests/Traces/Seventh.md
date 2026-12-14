# The seventh trace and a lower bound from the table alone

Classical argument for independent review, 13 December 2026. [Exact calculation](seventhTable.py) · Running the script prints the projection and exact inner products.

Use the positive primary table and mixed traces through four in [SharpSign](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md), and the fifth trace modulo alternation. The latter follows from the [short-trace proof](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/FifthFromRanks.md). Equivalently, having the fifth identity whenever any two arguments coincide suffices, since the difference is then alternating by polarization.

**Claim.** Every positive local maximum of the full cubic on the unit sphere is strictly greater than $\sqrt{20/13}$. In particular the maximum of the primary cubic satisfies
$$
\max_{\|u\|=1}f(u,u,u)>\frac{34}{\sqrt{1833}}.
$$
The same full-cubic bound was obtained under VOA assumptions in [MixedMaximum](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/MixedMaximum.md). Here the new ingredient is a tensor identity valid on every primary input. We use no modularity, higher graded spaces, axis or group action.

## The identity

Write $n=(x,x)$, $X=F_x$, $v=x*x$. Then
$$
\begin{aligned}
\operatorname{tr}X^7-\tfrac74\operatorname{tr}(X^5F_v)
={}&-\tfrac{637}{54}n^2(x,v)-\tfrac{91}3n(v,Xv)
-\tfrac{1421}{36}(x,v)(v,v)\\
&-14(v,X^3v)-\tfrac{133}{12}(v*v,Xv).
\end{aligned} \tag{1}
$$

To prove this, take the seven homogeneous polynomials of degree seven in the display, in the order of the five terms on the right, the mixed trace and the pure trace. Regard them as symmetric tensors with the ordered tensor inner product. The [prior seventh-moment computation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/seventh.py) supplies the graph shapes. We instead calculate the entire Gram matrix, including both trace norms and their mutual pairing. The $ij$ entry averages all $7!$ ways to join the input leaves, introducing at most fourteen cubic vertices. The scripts do not appeal to a symmetry-invariant dimension count. In particular no axis norm from a reference table enters.

For reproducibility, `seventhTable.py` uses the existing [closed-graph evaluator](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/higher_graphs.py) and [primary trace expansions](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/independent_hexagon.py). Internally each cubic has scale $\sqrt3$, removed by dividing a closed value with $2k$ vertices by $3^k$. At a loop, digon, triangle or square apply the known traces. For a pentagon the nonalternating formulas for two orders differing by a transposition add to the sum of the two true values. Thus reduction may carry an unresolved pentagon to a different graph with the opposite coefficient. Encountering the same graph with opposite sign determines its value.

The only additional value used is the graph on two copies of $\mathbb Z/7$ with cross differences $0,1,3$. To obtain it use the [overlap calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/Fourth.md#4-evaluating-the-closed-graphs). Replace a hexagon by two pentagons with a common edge, distributing the six external wires in two consecutive groups of three on the two outer paths. Add the four choices obtained by independently swapping the first two attachments on each path. Either pentagon can now be expanded by the nonalternating trace. Equating expansions gives a linear equation because all terms have at most fourteen vertices. In `calibrate(14)` the printed attachment order is $(0,1,4,2,10,6)$ in its canonical labels, the coefficient is $54$, and the scaled value is $157036919740266730200321584$. No classification of larger graphs is needed.

The transcript in the archive gives the lower triangular Gram entries as rational numbers. Eliminating the first six rows gives positive pivots throughout and last diagonal remainder zero. The coefficients of the seventh tensor against the first six are
$$
(-637/54,-91/3,-1421/36,-14,-133/12,7/4).
$$
Positive definiteness makes the residual tensor zero, proving (1). In the diagram for the fifth forest, the central cubic meets two copies of $v$ and $Xv$.

## The maximum

At a positive local maximum $q$ of value $M$, put $e=2q/M$. Then $e^2=2e$ by constrained differentiation and $c=2(e,e)=8/M^2$. On $q^\perp$ the constrained Hessian is $3M(L_e-I)$, so all transverse energies are at most 1. They are nonnegative by [Norton](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#2-why-all-the-energies-are-nonnegative). This excludes $e=\omega$.

For $x=e-c\omega/24$, put $t=c/12$, $a=2-2t$, $n=c(24-c)/48$. Then $v=ax$. Consequently (1) gives
$$
\operatorname{tr}X^7-\tfrac74a\operatorname{tr}X^6
=-\tfrac{637}{54}n^3a-\tfrac{2513}{36}n^2a^3-\tfrac{301}{12}na^5. \tag{2}
$$
Use the polynomial of [MixedMaximum](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/MixedMaximum.md#a-nonnegative-polynomial),
$$
P(h)=h(1-h)(5/2+7c/24-26/15-h)(h-4/15)^2(h-3/5)^2.
$$
In $P(X+t)$ the top two coefficients are $1,-7a/4$, matching (2). Take the primary trace, use [the first five powers](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md#3-one-nonnegative-polynomial), and subtract $P(a+t)$ for the line $x$. For $s=c-26/5$ the sum of $P$ over the remaining $196882$ energies is
$$
-\frac{1426334}{16875}s-\frac{395197}{6750}s^2-\frac{1545601}{54000}s^3
-\frac{7667}{1125}s^4-\frac{20069}{21600}s^5-\frac{77}{720}s^6-\frac5{768}s^7.
$$
The script checks this identity at eight rational points, sufficient by degree. For $s\ge0$ every summand $P(h)$ is nonnegative and the extra linear factor is strictly positive on $[0,1]$. Thus $s=0$ and only $0,4/15,3/5,1$ can occur. The first four moments, starting with the dimension, would give respective multiplicities $986,1233468/11,70876,141752/11$, impossible. Therefore $c<26/5$. The full bound follows immediately. Since $a/\sqrt n$ decreases with $c$ there and is the value of the primary cubic on $x/\sqrt n$, the primary bound follows as well.

## Reproduce and test the limit

From this directory run `python3 -B seventhTable.py`, then `python3 -B gap.py` for the separate [charge exclusion](ChargeGap.md). Both use the standard library and the linked project scripts. Run with assertions enabled.

**First missing step.** The seventh relation gives a constraint between two moments. It leaves the sixth moment free. At charge two the spectrum in [MixedMaximum](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/MixedMaximum.md#two-tests-on-products-of-different-vectors) with multiplicities beginning $11150,149596,268$ satisfies (2) and the Hessian test. The [separate matrix argument](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/ChargeTwo.md) excludes that particular spectrum. We have no proof that the global maximum reaches the interval of [ChargeGap](ChargeGap.md).
