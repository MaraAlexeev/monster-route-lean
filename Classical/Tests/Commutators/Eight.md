# What would seven commutators require?

This note is an extension beyond the proof for six. It identifies necessary conditions for failure at the next value. There is no known example here meeting them.

Work at order five. Suppose the largest dimension of $\operatorname{span}_b[X_a,X_b]$ with $a$ fixed is seven and the family does not commute. Choose a noncommuting irreducible block. The maximum there must still be seven by [the exclusion of six](Seven.md). On this block the necessary conditions are
$$
 d=8,\qquad m\ge9,\qquad h\in\{4,5\}.
$$
Here $d$ is the number of active directions, $m$ the dimension of the space $K$ of leading quadratic relations, and $h$ the height of their ideal.

## 1. Why nine active directions are impossible

The [commutator bound](Weights.md) and [seven-variable proof](Seven.md) give $8\le d\le9$. Suppose $d=9$. Use the notation of [the weight calculation](Weights.md#1-the-weights) just for this paragraph and the next two. Then $k=7$ and the kernel of $C_{x,-}$ in the active space has dimension two for generic $x$. Choose $x$ of maximal rank with as many distinct weights as possible. Such points contain a nonempty open set. If at most six weights occur, [the separation argument](Weights.md#4-separating-the-groups-by-insertion) applies and contradicts noncommutation. Thus all seven weights are distinct. By equation (4) there, the entire commutator space $R$ is $U=C_{x,V}$, of dimension seven.

Write $V_h=\partial_x^5 Z_h$ as in equation (9) of that calculation. If all are zero the evaluation rank is zero. Otherwise fix $V_h\ne0$. By [the spanning property](Weights.md#3-every-group-is-spanned-by-its-interactions-with-two-others) there are $i,j$ with $\gamma_{ij}^h\ne0$. In (9) for this pair only five indices occur, those outside $i,j$. The cubes of these five normalized linear forms in two variables have rank four, and any four are independent by the Vandermonde determinant. Thus the five vector coefficients of the cubes must be proportional to a single scalar relation with no zero entries. The coefficient at $h$ is nonzero, so all five $V_l$ for $l\notin\{i,j\}$ are nonzero and collinear.

The generic evaluation rank is therefore at most three, even counting $V_i,V_j$. The insertion functionals give the same rank as the skew operators evaluated on $S(x)$ in [the evaluation bound](RankBounds.md#3-how-many-commutators-can-vanish-at-a-generic-point). This holds on an open set of active $x$, and insertion of any central direction in a commutator is zero. The bound therefore holds everywhere by polynomiality. That estimate gives $\dim R\le3\cdot4/2=6$, contrary to seven. Hence $d=8$.

## 2. Which heights could remain?

We now use $K$ for the leading quadrics. The [additional quadratic relation](Extra.md) gives $m\ge9$. The [large-component argument](HeightThree.md) gives $h\ge4$.

Suppose $h\ge7$. Take seven quadrics and a cubic as in [the complete intersection proof](OneMore.md#4-a-complete-intersection-to-extend-the-functional). The quotient has dimension $384$ and last degree nine. An additional independent quadric has nonzero leading class and all its multiples have zero moment since $9+2=11$. The last layer is killed by perfect pairing. Representatives of degree eight suffice for the remaining cubics. Shifted interpolation applies since $384(23/117)^5<1$, giving commutation.

Suppose $h=6$. Choose six quadrics and two cubics. The dimension is $576$, the last degree is ten, and $576(23/117)^5<1$. The argument of [the height-four calculation](HeightFour.md#2-four-quadrics-and-three-cubics) through its equation (1) applies with six chosen quadrics and two cubics. Indeed the quotient by $K$ has dimension two, so both chosen cubics are independent modulo all linear multiples of $K$. The pairing makes $bQ$ scalar for each quadratic lift $Q$ and $bC$ affine for each cubic $C$. There are at least $m-6\ge3$ independent extra quadratic classes, so $bQ=0$. If every $bC=0$, the preceding interpolation gives commutation. Otherwise some nonconstant affine $L$ satisfies
$$
 LQ=\sum_{i=1}^6 A_i F_i
$$
for every quadratic lift $Q$, with affine $A_i$ and the six selected lifts $F_i$.

The [linear-factor proof](HeightFour.md#3-a-linear-annihilator-forces-a-factor) works with five regular quadrics in place of three. In detail, after homogenizing and reducing modulo $L$, the restrictions have height at least five. If all six are independent, choose five regular combinations and complete by a sixth $g$. Three independent extra classes give three independent linear syzygies of the restrictions. Their coefficients on $g$ are independent because the five regular quadrics have no linear syzygies. In the Koszul calculation with $v_1,v_2,v_3$, the only change is that the skew matrices now have size five. The same cyclic sum forces them to vanish and gives the same contradiction. Hence the restriction span has dimension five. One may take $F_6=LM$. Cancelling $L$ as in that proof gives $m-5\ge4$ affine forms with independent linear parts whose products with $M$ have zero bracket.

## 3. Conditioning in four variables

Let $E$ be the affine subspace defined by **all** affine polynomials $L'$ with $[ML']=0$. It is nonempty since $[M]\ne0$, so no linear combination of these equations is a nonzero constant. Its dimension is at most four. The functional $\nu(p)=\mu(M^2p)$ descends through degree nine to $E$. If $\dim E\le3$, [the conditioning step](HeightFour.md#4-conditioning-gives-a-joint-eigenvector) already supplies the forbidden joint eigenvector.

For $\dim E=4$, $\nu$ is positive definite on squares of nonzero affine polynomials on $E$, by the choice of all the defining affine relations. Write the restricted sphere as $q_E-b_E=0$ in orthonormal coordinates centered at the nearest point to the origin in the $x$-space. Then $b_E>0$, by applying $\nu$ to this equation.

Some leading component of the restricted square equation must be independent of $q_E$. Otherwise subtract a vector multiple of the sphere equation from the square equation to leave a vector of affine polynomials on $E$. Each has zero squared moment under $\nu$, by the original equations and the degree budget. Thus they are zero polynomials on $E$. Every point of the sphere in $E$ would satisfy both equations. Their square differential on $E$ would have rank at most one, contradicting [the real axis spectrum](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md).

The sphere and an independent quadric now have relatively prime leading forms, since $q_E$ is irreducible. Complete the pair by two cubics using [the absence of common zeros at infinity](Curves.md). The quotient has dimension 36 and last degree six. The remaining cubic equations fit since $6+3=9$. Thus $\nu$ descends to a linear combination of evaluations at real axes. Degree-three indicator polynomials exist by $36(23/117)^3<1$. As before, an indicator $p$ with $\nu(p^2)>0$ gives a nonzero $[Mp]$ with
$$
 \|(X_i-v_i I)[Mp]\|^2=\nu((x_i-v_i)^2p^2)=0
$$
for the corresponding axis $v$. This contradiction excludes height six.

## The outstanding test

The two remaining heights use eight variables. Four quadrics and four cubics give last degree twelve, beyond our degree-eleven moments. Five quadrics and three cubics give last degree eleven. In that second case the elements $bQ$ in the pairing calculation can be affine instead of constant. For any two quadratic lifts $Q_i,Q_j$, their affine forms $L_i=bQ_i$ satisfy $L_iQ_j=L_jQ_i$ in the quotient. Whether these relations, together with positivity and the geometry of the large components, force another reduction is open here.

The conditions $d=8,m\ge9,h\in\{4,5\}$ concern one noncommuting irreducible block at $k=7$. They are not a classification of arbitrary families.
