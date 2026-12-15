# Nine simultaneous attachments to a genus-two curve

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research draft, December 15. The nine-by-nine case has had a first informal independent check. The two larger cases passed the same [local audit](TailPI.md). Work on the complex stack with labelled node parameters.

## Result for review

Join a smooth genus-two curve $C$ to a rational curve $R$ at **nine** nodes. Join a third smooth curve to $R$ at $q$ further nodes, $2\le q\le11$. Assume stability. For any section of $12\lambda$ vanishing at least twice along the nonseparating boundary, the simultaneous coefficient of the square of **each** of these $9+q$ parameters vanishes.

In genus twenty the third curve has genus $11-q$. The case $q=9$ removes all five undetermined coefficients in the test of [JointReview](JointReview.md). The two larger cases went beyond that degree test. No middle separating estimate is needed here. This tests a restriction of the nonseparating coefficient. It does **not** prove that coefficient vanishes everywhere or that genus-twenty partition functions agree.

### Local orders

Take the simultaneous square coefficient $A$ on the ordered gluing source. This is intrinsic since each node is nonseparating and the product of the squares divides the local section. Fix the third curve and its marks. The varying factors in the line of $A$ are $12\lambda$ on $C$ and cotangent squares at all marks on $C$ and $R$. The graph contribution to the Hodge determinant is constant by ordered residues. Permuting the nine paired attachments preserves $A$, since the possible Hodge sign disappears in the twelfth power.

Write $z_1,\ldots,z_{9+q}$ for the central marks. A pair collision at $R$ involving one of the first nine labels introduces an extra nonseparating node. In coordinates on the unbubbled curve the coefficient of the squared differentials has a pole of order at most two. Indeed the two cotangent squares contribute four powers of the separation in bubble coordinates, and the section has a zero of order at least two. The same holds on $C$. If the same two labels collide on both sides, the two bubbles form a genus-one piece with two exits. In the two smoothing parameters of the exits the section has total order at least twelve by the [elliptic pencil test](../Notes/Genus19Proof.md). The order survives extraction at the old nodes, which have independent smoothing parameters.

Clear the central poles involving the first nine labels by multiplying the differential coefficient by $\prod_{a<b}(z_a-z_b)^2$. Denote the result by $B$, retaining the outer differentials. **In each $z_k$ for $1≤k≤9$ its line degree is $d=2(9+q-1)-4=12+2q$**, by changing coordinate at infinity. Along a simultaneous collision on $C$ and $R$ with both separations vanishing simply, the order of $B$ in ordinary differential frames is at least $12-4-4+2=6$.

## The small degree in the sextic

Write $C:y^2=f(x)$ with $f$ a binary sextic, and $y_a^2=f(x_a)$ at the nine distinct projections. Trivialize $\lambda$ by the wedge of $dx/y$ and $x\,dx/y$, and each cotangent by $dx_a/y_a$. In these frames the coefficient of $B$ is
$$
 \operatorname{Disc}(f)^2\left( L(f)+\sum_{i<j} Q_{ij} y_i y_j\right),                 \tag{1}
$$
where $L$ is linear in the sextic coefficients. The coefficients of $L$ and the $Q_{ij}$ depend on the projections, central points and fixed data. They are independent of $f$.

For fixed distinct $x_a$ the affine cover of sextic space adjoining the nine square roots is finite free with square-free monomial basis. The nine linear forms have distinct prime divisors, so the cover is irreducible. Away from the zero sextic at most six evaluations vanish, and any such evaluations are independent. Thus the complete intersection is normal. The cotangent frames extend across a branch mark by $dx/y=2dy/f'$ on the fiber. At a general discriminant point the curve is integral nodal, the displayed differentials still form a dualizing basis and a transverse smoothing is detected to order one by the discriminant. Hence division by the discriminant squared is regular in codimension one and extends on the normal cover. Under $(f,y)\mapsto(t^2 f,t y)$ the coefficient scales by $t^{24+18}$ before division. The discriminant square scales by $t^{40}$. Weighted degree two gives (1). This also works over varying distinct projections.

For $k$ outside $i,j$, $Q_{ij}$ has line degree two in $x_k$ before accounting for poles. Indeed under $x'=1/x,\ y'=y/x^3$, one has $(dx'/y')^2=x^2(dx/y)^2$. At $x_k=x_l$ with $l$ outside $i,j$ the coefficient is regular. Choose opposite sheets for $k,l$ and average over the independent signs with the character of $y_i y_j$. Only this pair contributes. On equal sheets along a simultaneous simple collision on the two components the identical extraction gives order at least six.

At $x_k=x_i$, average with the product of the common sign and the sign for $j$. After dividing by $y_i y_j$ this selects
$$
 Q_{ij}+(y_k/y_i)Q_{kj}.                                              \tag{2}
$$
The ratio is $\pm(1+c(x_k-x_i)+\cdots)$ with $c=f'(x_i)/(2f(x_i))$. Compare two general sextics with distinct $c$, leaving the projected configuration fixed. On opposite sheets both expressions are regular, so $Q_{ij},Q_{kj}$ have at most simple poles. On equal sheets along a simultaneous simple collision both expressions have order at least six. Their difference shows each coefficient has order at least five. This also works with $j$ in place of $i$.

## The short proof when q is at most nine

Write $X_{ab}=[x_a,x_b]$ and $Z_{ab}=[z_a,z_b]$ for homogeneous brackets. Fix $i,j$ and an ordinary label $k$ outside this pair. Let
$$
 P_{ij}=Q_{ij}X_{ij}^2\prod_{a\notin\{i,j\}}^{9} X_{ia}X_{ja}.
$$
Only the two factors involving $k$ matter here. This is regular of degree four in $x_k$, and has degree at most $d$ in $z_k$ as a section on the two projective lines. On a simultaneous simple collision of $k$ with **any** of the eight other labels its order is at least six. For $i$ or $j$ the cleared factor supplies the sixth order.

Interpolate $x_a=h(z_a)$ by a degree-four rational map through the nine general pairs. There are ten homogeneous coefficients and nine linear conditions. On the graph of an honest degree-four map the only solutions are proportional, since a cross product of degree eight with nine roots vanishes identically. This proves the required open statement, including absence of base points and simple derivatives at the selected labels.

Keep the map and the other eight pairs fixed. As $z_k$ varies on this graph the degree is at most $4\cdot4+d\le46$, while the eight meetings require at least $8\cdot6=48$ zeros. Hence $Q_{ij}=0$. This works for every pair. The remaining $L(f)$ is regular in $x_k$ even at projected collisions by testing opposite sheets. It has degree two in $x_k$, and satisfies the same eight order-six conditions by testing equal sheets. Its graph degree is at most $8+d<48$, forcing zero. This last step works up to $q=11$.

## Extension to ten or eleven further attachments

Fix a general homogeneous lift $H$ of $h$ and substitute $x_a=H(z_a)$ in $P_{ij}$ for all nine labels. For ordinary labels the pullback uses the degree-four homogeneous frame in $x_a$. The marked two are held general, so meromorphic dependence on those two is sufficient. Form
$$
 S_{ij}=\frac{P_{ij}|_H}{\displaystyle\prod_{1\le a<b\le9} Z_{ab}^6}.
$$
For fixed $z_i,z_j$ this is a symmetric multihomogeneous polynomial in the seven ordinary labels, each of degree $d+16-48=2q-20$. Indeed the preceding order-six calculation removes each diagonal involving an ordinary label. Regularity in codimension one suffices on the product of seven lines. Dependence on the remaining two labels is regular on the general fibers used below, as their images are distinct. The $S$ transform by relabeling.

If $z_k$ is another preimage of $h(z_i)$, write $H(z_k)=\rho H(z_i)$ using the chosen homogeneous representatives. Regularity on opposite sheets implies
$$
 S_{kj}=-\rho^4 S_{ij}.                                               \tag{3}
$$
For this identity normalize the two projected lifts equal first. The denominators used to define $P_{kj}$ and $P_{ij}$ have opposite first terms at equality. On opposite sheets $y_k=-y_i$, so (2) forces the numerators to be negatives. For the general lifts the denominator ratio is $-\rho^7$ to first order, and the ordinate ratio is $-\rho^3$. The common sixth-power factor cancels. This is first proved with just two labels over that image, then extends to a third **distinct** preimage by polynomial regularity in the ordinary labels.

Place three distinct points of a regular fiber in positions $i,k,l$. Applying (3) to each pair forces $S_{ij}=0$, since the three signs multiply to $-1$ and the scaling ratios telescope. For $q=10$ there is no ordinary dependence, so this proves vanishing.

For $q=11$ fix general $z_i,z_j$ in disjoint regular fibers. Interpolate the seven ordinary quadratic variables on the three remaining preimages of $h(z_i)$. Values are zero if two of them use distinct preimages by the preceding argument, even when other ordinary points coincide, by extension. Only the three constant assignments can remain. Thus the polynomial lies in the span of the three seventh tensor powers of the quadratic Lagrange polynomials for those three points. Doing the same with $j$ puts it in another such span. These spans intersect trivially. The six quadratics are projectively distinct, since their pairs of roots differ. Their seventh powers as **symmetric tensors** are independent. Indeed a product of five linear functionals on the three-dimensional quadratic space separates any one from the other five, and two more nonzero factors give degree seven. Hence every $S_{ij}$ vanishes. General interpolation recovers $Q_{ij}=0$, and the preceding argument for $L$ finishes.

### Limits

All nine simultaneous orders on the genus-two side are exactly two. If one is raised the weighted degree in the hyperelliptic calculation changes, and the order-six argument need not persist. Nor does vanishing on this graph identify a section over a general smooth complementary curve. A useful next problem is to decide which part of the sign argument survives when the rational component carries more weight or is replaced by a smooth curve of positive genus.
