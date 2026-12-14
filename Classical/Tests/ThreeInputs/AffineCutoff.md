# A stopping degree for the original affine sign equations

Classical argument for review. Assume the [primary trace hypotheses](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/Notes/SharpSign.md) and the Grassmannian calculation in [GrassmannSigns](GrassmannSigns.md). Let $L_D$ be the span of products of the original quadratic generators with arbitrary multipliers of degree at most $D-2$. Use the notation $r(1,D)$ of [the polynomial rank test](https://github.com/MaraAlexeev/monster-route-lean/blob/da3b6b621996e8e17235ec926beac129a7ed02d3/Classical/AxisMoments/RankTest.md).

**Proposition.** For $N=196883$ set $b=\lfloor N/2\rfloor$ and
$$
D=b(N-b+2)+N+6=9\,691\,122\,693 .
$$
Then every affine linear form vanishing on all solutions belongs to $L_D$. Thus $r(1,D)$ is the exact rank of affine linear evaluation and $r(1,D)>2$ if and only if there is a third solution. This degree is still far beyond direct calculation. The criterion does not assert that a third point exists.

## 1. Removing the zero endomorphism

Use $H=I-2Q$. By §1 of [CubicDegree](CubicDegree.md) the affine equations are equivalent by linear recombination to $H(x*y)=Hx*Hy$. Put $c=\operatorname{tr}(H^2)/N$. In products through degree three $H^2=cI$, through degree four $(1-c)H=0$ and through degree five $c^2=c$. Thus $c(H^2-I)=0$ through degree five.

For now adjoin $Q^2=Q$, equivalent to $H^2=I$. All congruences below refer to these enlarged generators. A relation through degree $d$ becomes a relation for the original system upon multiplying it by $c$, through degree at most $d+3$. Indeed each multiplier of an idempotency entry has degree at most $d-2$, and its product with that entry times $c$ has a certificate through $d-2+5$.

## 2. Rank selectors

Let $C$ be $Q$ or $I-Q$, so $C^2=C$. Write $t=\operatorname{tr} C$. For every $0\le s\le N$,
$$
\prod_{j=s}^{N}(t-j)\ \bigwedge^s C=0
\qquad\text{through degree }N+1.\tag{1}
$$
In fact, the partial trace obtained by summing determinants with a final common row and column index gives
$$
\sum_i(\bigwedge^{s+1} C)_{I i,J i}=(t-s)(\bigwedge^s C)_{I,J}
$$
through degree $s+1$. Expand the bordered determinant. Besides the diagonal contribution $t\det C_{I,J}$, the contraction replaces each column in turn by the corresponding column of $C^2$ with a minus sign. Start at $s=N$ and descend, giving (1). Write $P(t)=\prod_{j=0}^N(t-j)$ and $e_a(t)=\prod_{0\le j\le N,\ j\ne a}(t-j)/(a-j)$. In particular
$$
P(t)=0,\qquad e_a(t)\bigwedge^{a+1} C=0
$$
through degrees $N+1$ and $N+a+1$, respectively. The latter follows from (1) with $s=a+1$.

Fix an affine linear form $B(Q)$ vanishing on all solutions, including $Q=0$ and $I/2$. Fix a proposed negative rank $1\le r<N$. Choose $C=Q$ for $r\le N/2$ and $C=I-Q$ otherwise. With $a=\min(r,N-r)$, the selector $e=e_a(t)$ is exactly $e_r(\operatorname{tr} Q)$ by interpolation. Let the sign of the $C$-space be $\sigma$, so $H=\sigma(2C-I)$.

## 3. A contraction of Plücker equations

Set $k=2(N-a)+4$ and $L=ak/2$. By GrassmannSigns every homogeneous Plücker polynomial of degree $k$ vanishing at the rank-$r$ sign planes belongs to the cubic ideal in the Plücker coordinate ring. Indeed the spectral sequence identifies the cokernel with sections on the reduced zero scheme by the restriction map. Equivalently, restriction is surjective by the spectral sequence and the dimensions agree. Use the Plücker coordinates of the smaller side, with the volume and metric duality converting to the complementary Grassmannian when necessary. Write $B(Q)=b_0+\langle Y,C\rangle$ for appropriate $b_0,Y$ depending on this choice of side.

For a decomposable $p$ let $\rho(p)_{ij}=(\iota_{e_i} p,\iota_{e_j} p)$, with $\iota$ contraction by a basis vector using the Euclidean metric. For a real $a$-plane with orthogonal projector $C$, one has $\rho(p)=(p,p)C$ on the representing line. This is immediate in a basis adapted to the plane. Thus
$$
\big[b_0(p,p)+\langle Y,\rho(p)\rangle\big](p,p)^{k/2-1}
$$
vanishes on all the indicated sign planes, which are real. For
$$
p=z_1\wedge\dots\wedge z_a
$$
this gives the polynomial identity
$$
\big[b_0(p,p)+\langle Y,\rho(p)\rangle\big](p,p)^{k/2-1}=\sum_l f(w_l,w'_l,w''_l) B_l(p).\tag{2}
$$
Here $B_l$ is homogeneous of Plücker degree $k-3$. Each input on the right is either a contraction $w$ of $p$ with $a-1$ covectors, or a contraction of its metric volume dual with $N-a-1$ covectors. The prescribed signs are $\sigma$ in the first case and $-\sigma$ in the second. Their product is $-1$ in every summand. Equation (2) holds identically in the $z_i$ since every Plücker relation vanishes on their wedge.

Apply the following formal linear functional to the $z$-variables only. On a monomial pair its slots in all possible ways, assigning zero unless the two slots of every pair have the same column label $i$. Each pair of coordinates $j,l$ of the same column contributes $C_{jl}$. Sum the products over all pairings. Denote this by $\mathcal W_C$. It acts as the Gaussian moment with covariance $C$ when $C$ is a real orthogonal projection, but no choice of square root occurs in its polynomial definition. The result on (2) has degree $L$ in $C$.

Each term on the right of (2) vanishes after this operation and multiplication by $e$, through degree at most $L+N+3$. To see this, first replace $f$ by $f(H-,H-,H-)$. This differs by a combination of the enlarged equations through degree three in $H$, since
$$
(Hx*Hy,Hz)-(x*y,z)=(Hx*Hy-H(x*y),Hz)+(x*y,(H^2-I)z).
$$
The factors from the contracted $z$-terms and selector cost $L+N$. Then replace the three occurrences of $H$ one by one by the prescribed signs.

* For a contraction of $p$, the free index comes from a single $z_i$ in each summand. In the pairing that carries it, the change is $HC-\sigma C=2\sigma(C^2-C)$, through degree two. There are $L-1$ other pairs, the selector and at most two other $H$ factors.
* For a contraction of the volume dual the change is $H+\sigma I=2\sigma C$ on its free index. In the alternating volume form the other $a$ variable slots are exactly $z_1,\ldots,z_a$. Each must be paired outside this occurrence of $p$, as all the column labels inside are distinct. The resulting contraction therefore inserts $a+1$ copies of $C$ into alternating slots, giving a linear combination of entries of $\bigwedge^{a+1}C$. With the selector, (1) kills these through degree $N+a+1$. The $L-a$ remaining pairs and at most two further $H$ factors again give the stated bound.

The replacements multiply the original term by $-1$. Subtraction and division by two show
$$
 e\,\mathcal W_C\!\left(\big[b_0(p,p)+\langle Y,\rho(p)\rangle\big](p,p)^{k/2-1}\right)=0
$$
through degree $L+N+3$.

## 4. Recovering the selector

Expand $(p,p)$ as the Gram determinant of the $z_i$. Every paired term in $\mathcal W_C((p,p)^{k/2})$ is a product of traces $\operatorname{tr}(C^{j})$ with total exponent $L$. Indeed the original Gram contractions and the new pairings form alternating cycles. Since $C^2=C$, it follows through degree $L$ that this polynomial is a polynomial $F(t)$ of degree at most $L$. Also $F(a)>0$. Evaluate at the ordinary projector onto the first $a$ coordinates. The result is the expected $k$th power of the absolute determinant of a real $a\times a$ matrix of independent standard Gaussians, strictly positive because $k$ is even and the determinant is nonzero on an open set. The moment formula here follows by differentiating $\exp(\sum x_{ij}^2/2)$.

Likewise $\mathcal W_C(\rho(p)(p,p)^{k/2-1})$ reduces through degree $L$ to $G(t)C$ with $\deg G\le L-1$. In addition to cycles, there is one path joining the two free slots. It contains at least one new pairing because the free slots are slots of the original $z$'s, hence it contributes $C^j$ with $j\ge1$. Testing the same rank-$a$ projector as above gives $G(a)=F(a)$ by the pointwise formula for $\rho$.

Both $e_a(t)(F(t)-F(a))$ and $e_a(t)(G(t)-G(a))$ are divisible by $P(t)$. Thus (1) gives
$$
e\,F(a) B(Q)=0
$$
through degree $L+N+3$, and $F(a)$ can be cancelled. This argument includes the case where the rank-$r$ sign set is empty.

At $r=N$, (1) for $C=I-Q$, $a=0$ gives $e_N(\operatorname{tr}Q)(I-Q)=0$ through degree $N+1$, and the cubic invariance equation gives $e_N f= -e_N f$ through degree $N+3$ by substituting $H=-I+2(I-Q)$. Thus $e_N=0$ and $e_N B(Q)=0$ through degree $N+4$. At $r=0$ one has $e_0(\operatorname{tr}Q)Q=0$ by (1), and $B(0)=0$. Sum all the selectors multiplied by $B(Q)$ to obtain $B(Q)=0$ through degree $b(N-b+2)+N+3$ in the enlarged system.

Finally $B(I/2)=0$, so $B$ is linear in $H$ with no constant term. By §1 the above calculation kills $c B$ through degree $D$ in the original system. Its product $(1-c)B$ already vanishes through degree four. This proves the assertion about affine linear forms. Conversely any genuine nonconstant solution lies outside the affine line through the two constants, so evaluation at the three points gives three independent functionals for all degree bounds.

## 5. Counting all solutions in the original coordinates

One can also certify the full count with quadratic growth of both degree parameters. Set
$$
 L_*=b(N-b+2),\qquad m_*=L_*+N+2,\qquad B_*=L_*+b+N+3.
$$
For each $m\ge0$, the number $r(m,B_*+m+3)$ is the rank of evaluation of polynomials of degree at most $m$ on all the solutions. In particular
$$
\boxed{r(9\,691\,122\,689,19\,382\,343\,823)
 =\text{the dimension of the full affine coordinate ring}.}
$$
The additional argument uses only contractions and the same Grassmannian cutoff.

### 5.1. Extending the contractions by two Plücker factors

For a fixed interior rank use $a,C,e,k,L$ as in §§2–3. For even $j=k,k+2$ let $\gamma_j>0$ denote the $j$th absolute determinant moment for $a$-by-$a$ independent standard Gaussians. For every homogeneous Plücker polynomial $U$ of degree $k$, the two relations
$$
\begin{aligned}
 e\,\mathcal W_C(U(p)(p,p))/\gamma_{k+2}
 &=e\,\mathcal W_C(U(p))/\gamma_k,\\
 e\,\mathcal W_C(U(p)\rho(p)_{ij})/\gamma_{k+2}
 &=e\, C_{ij}\mathcal W_C(U(p))/\gamma_k
\end{aligned}\tag{3}
$$
hold modulo the enlarged system through degree $N+L+a+1$. Here is a direct verification using pairings only.

Inside a contracted expression we may replace $C z_i$ by $z_i$. In each pairing the replaced slot contributes $C^2-C$, exactly as in §3. If the original expression had $2j$ variable slots and one extra $C$, the replacement costs at most $j+1$ before including the selector. We also have the formal integration-by-parts identity
$$
\mathcal W_C(z_i H)= C\,\mathcal W_C(\nabla_{z_i} H)
$$
for any scalar polynomial $H$. This follows by pairing the displayed occurrence of $z_i$ with each variable occurrence having the same column label.

Let $p_s=z_1\wedge\dots\wedge z_s$, with $p_0=1$. Fix $1\le s\le a$, set $z=z_s$, $q=p_{s-1}$, and $D_q=(q,q)I-\rho(q)$ with $\rho(1)=0$. Exterior contraction gives $(p_s,p_s)=z^tD_qz$. Apply integration by parts to the first $z$ to get
$$
\mathcal W_C(U(p)(p_s,p_s))=
\mathcal W_C\big(U(p)\operatorname{tr}(C D_q)
 +(C D_q z,\nabla_z U(p))\big).
$$
The columns of $\rho(q)$ are polynomial linear combinations of $z_1,\ldots,z_{s-1}$ by expanding the contractions in the wedge. Thus inside the pairings $C D_q z$ may be replaced by $D_q z$ and $C\rho(q)$ by $\rho(q)$. We have $\operatorname{tr}\rho(q)=(s-1)(q,q)$. Also $U(p)$ has degree $k$ in $z$ and is unchanged upon adding to $z$ any multiple of a preceding column. Consequently
$$
(D_q z,\nabla_z U(p))=k(q,q)U(p).
$$
After multiplication by $e$, replace $t$ by $a$ since $e(t-a)=0$ through degree $N+1$ by (1). This gives
$$
e\,\mathcal W_C(U(p)(p_s,p_s))
=(k+a-s+1)e\,\mathcal W_C(U(p)(p_{s-1},p_{s-1}))
$$
through degree $N+L+s$. Iteration gives the factor $\prod_{j=1}^a(k+j)$. It equals $\gamma_{k+2}/\gamma_k$ by taking $C$ to be an actual rank-$a$ projector and $U(p)=(p,p)^{k/2}$ in the same computation, which uses idempotency alone. This proves the first formula.

For the second formula use
$$
\big((p,p)C-C\rho(p)\big)_{ij}=(Ce_i\wedge p,e_j\wedge p).
$$
After multiplying by $U(p)$ and applying $\mathcal W_C$, the left wedge in the pairing on the right has one explicit $C$ and exactly one variable of each column label. None of those variables can pair with another in this wedge. Their Wick pairs therefore supply $a$ more copies of $C$ in the same alternating slots. As in §3 the resulting minor vanishes after multiplication by $e$, through degree $N+a+1+L$. Replace $C\rho(p)$ by $\rho(p)$ inside the pairings at this same cost, then apply the first formula. This proves (3).

### 5.2. A bounded multiplication table

Use one real unit Plücker representative for each rank-$r$ sign. At even degree each value is independent of the orientation chosen. By GrassmannSigns, evaluation in degree $k$ and also in degree $k+2$ is onto all functions on this finite set, with kernel the indicated sign ideal at the respective degree. Choose degree-$k$ representatives $U_s$ for the individual point indicators. Define
$$
 E_s=e\,\mathcal W_C(U_s(p))/\gamma_k .
$$
At a genuine rank-$r$ projector the Gaussian argument gives the indicator value. At every other projector rank the selector is zero. These polynomials have degree at most $N+L$.

For the enlarged system, the calculation of §3 applies to **any** degree-$j$ expression in the sign ideal. After Wick contraction and multiplication by $e$ it vanishes through degree $N+aj/2+3$. In particular, at $j=k$ use the difference of $(p,p)^{k/2}$ and $\sum_s U_s$ in the given rank. By §4 it gives $e=\sum_s E_s$ through degree $N+L+3$, even if the set of signs is empty.

At $j=k+2$ use
$$
 U_s(p)\big(\rho(p)_{ij}-C(s)_{ij}(p,p)\big),
$$
where $C(s)$ is the corresponding smaller projector at the sign $s$. This vanishes on all sign planes of this rank. By (3) the resulting relation is
$$
 C_{ij} E_s=C(s)_{ij} E_s
$$
through degree $N+L+a+3$. It also gives the same rule for each entry of $Q$ with value $Q(s)_{ij}$, even when $C=I-Q$.

Include the point $Q=0$ with $E_0=e_0(\operatorname{tr} Q)$. The endpoint calculations of §4 and summation over ranks now give
$$
 1=\sum_s E_s,\qquad Q_{ij} E_s=Q(s)_{ij}E_s
$$
through degree $B_*$ in the enlarged system. Here $s$ ranges over all solutions with $H^2=I$. For any polynomial $p_0(Q)$ of degree at most $m$, first multiply the first equality by $p_0$, then use the second successively in each monomial. This obtains $p_0=\sum_s p_0(Q(s)) E_s$ through degree $B_*+m$. No products of the $E_s$ are required.

Finally multiply this reduction by $c$ and use §1 to return to the original equations, through degree $B_*+m+3$. The remaining term $(1-c)p_0$ equals $(1-c)p_0(I/2)$ through degree $m+3$ by expanding in $H$ and using $(1-c)H=0$. Thus every polynomial of degree at most $m$ that vanishes on the actual solution set has a certificate at the stated bound. Conversely a certificate implies vanishing. The polynomials $c E_s$ together with $1-c$ interpolate the entire solution set, including $H=0$, in degree at most $m_*$. The previously proved reducedness identifies the point count with the affine coordinate ring dimension. This proves the boxed formula.
