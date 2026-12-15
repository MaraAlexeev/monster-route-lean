# Independent review of the marked-node Hessian test

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research note, December 14, 2026. Work on the complex stable-curve stacks with ordered marks and integral nonnegative weights.

**Verdict.** I accept the 74 argument in [BridgeBreaker](BridgeBreaker.md) and the 78 exclusion in [jet_all.py](jet_all.py). Section 3 below proves 78 by hand. The script deliberately relaxes compatibility among leading coefficients. Keeping a small part of that compatibility gives a further proposed bound of **79**, proved separately in §§4–5 for review. I do not infer existence at an endpoint.

Write $s$ for the sum of the weights on a nonzero section of
$$
12\lambda+\sum b_i\psi_i-2\Delta_{\rm irr},\qquad g+n=11.
$$
At the bridge of mark $i$ let $k_i$ be the order, and $a_i$ the minimum of the smaller exponent over the nonzero monomials of its leading form. A **child** is any of the nonzero sections obtained by taking such a monomial on the ordered normalization. The mark of weight $b_i$ is replaced by weights $2+r,2+k_i-r$. There is a child with smaller new weight $2+a_i$.

## 1. Geometry and citations

**Incidence and specialization.** [Barros, Theorem 1.2 and the paragraph following it](https://arxiv.org/pdf/1705.05290#page=4) give dominance on each component, with the free markings added by base change. [Corollary 2.4](https://arxiv.org/pdf/1705.05290#page=8) gives pointed normalization dominance and [Corollary 2.7](https://arxiv.org/pdf/1705.05290#page=9) gives dominance to prescribed surface points when $3\delta+\ell\le p$, where $p$ is the polarization genus. The required triples $(p,\delta,\ell)$ are
$$
(7,1,3),\quad(8,1,2),\quad(9,1,1),\quad(11,2,0).
$$
For the last case the first node has already been resolved. Forget its two inverse images. For the original genus-ten pointed family use $(11,1,1)$ and forget the inverse images. Branch pairs in Barros are unordered within each pair. One can either order the branches after pullback or test the nonzero locus of the whole leading form. The latter descends. Dominance of the two maps in isolation would be insufficient on an arbitrary reducible space. Here the prescription map has a dominating component and the normalization map is dominant there. Over general surface points the linear conditions are independent, so the good nodal members form a nonempty open of the projective kernel. Thus nonvanishing holds at a general point of this kernel for general surface and tuple. The finitely many relevant open conditions can be imposed together. The surface varies before this specialization.

**Linear conditions.** On a primitively polarized Picard-rank-one K3 every member of $|H|$ is integral. Any vector subsystem of dimension at least three defines a rational map with surface image. Otherwise a general hyperplane cuts its nondegenerate image curve at at least two distinct general points. The closures of the corresponding fibers give distinct curve components of a member. Generic separability now shows that each new general double point costs three vector dimensions so long as at least three remain. In genus eight this proves independence of three first jets directly by $9\to6\to3\to0$. Simple points can be imposed last. The derivative pairs for the marked system are therefore jointly independent in genera eight and nine, and pairwise independent in genus seven.

**Hessian ranks.** [Knutsen, Theorem 1.1](https://arxiv.org/pdf/math/0008169#page=2) gives 3-very ampleness for $p\ge7$ here, and 5-very ampleness at $p=11$. The forbidden divisor has $H$-degree at most $2k+2$, which is too small. A double point plus a value of its quadratic term in any tangent direction has length four. Hence the quadratic terms have no common zero on the exceptional line and their span has dimension at least two. Another general double point may be imposed on both this system and its triple-point kernel in genera $p=8,9,11$, since the latter has dimension at least $p-5\ge3$. The two dimensions drop by three together. General simple points decrease both dimensions by one until the smaller vanishes. On the double-double systems used for pairwise persistence the remaining vector dimensions after the simple points are respectively $2,4,6$. The last case uses the resolved point as one double point. Thus Hessian rank at least two survives. In genus seven the single double plus three simple points also leaves dimension two and rank two.

**Degrees and the missing locus.** [Farkas–Popa, Lemma 2.1](https://arxiv.org/pdf/math/0305112#page=5) gives the pencil degrees $g+1,6g+18$ of $\lambda,\Delta_{\rm irr}$ in genera six through nine. Each marked base point costs one cotangent degree. For genus ten the blowup system $H-2F$ has square $16$. It is very ample since the length-three double point downstairs plus the conditions of a length-two scheme upstairs cost at most five. In particular on the exceptional line two distinct directions test two quadratic values, and an infinitesimal direction tests a value and its derivative in the blowup chart. The latter can use a cubic coefficient transversely. Equivalently push down the ideal of the length-two scheme tensored with $\mathcal O(-2F)$, a subideal of the double-point ideal of relative colength two, as seen from these tests. Containing the exceptional line costs three more conditions for a triple point. Thus a general Lefschetz pencil has integral members, total Euler number $24+1+16=41$, and $41-2(2-20)=77$ singular fibers. Its Hodge degree is $2+10-1=11$. These give
$$
d=s-24\quad (6\le g\le9),\qquad d=b-22\quad(g=10).
$$
The unpointed bad locus has codimension at least two. Adding each point on a member gains at most one dimension, and marking its unique node instead of a smooth point costs one more condition on the discriminant. These codimension bounds persist over general tuples by the fiber dimension theorem. The class thus extends to the stated degree on the fixed projective system. For nonvanishing one can use the covering pointed families first and then fix general points. A general tuple on a smooth member imposes independent evaluations, and the incidence over general surface points is a projective bundle.

**Bridge symbols.** [Knudsen's universal-curve identification](https://arxiv.org/pdf/1106.1588#page=2) applies after forgetting only the chosen mark. Locally the total curve has equation $xy=t$. The chosen nonseparating node contributes both branch conormals to the restriction of $-\Delta_{\rm irr}$. The rigid three-pointed bridge has constant marked cotangent, the other marks keep theirs, and an ordered residue trivializes the Hodge quotient. Extra boundary conditions from nodes that become nonseparating are effective and can be dropped. This gives precisely the child weights above, including the two shifts by $2$. The two conormals split on the ordered cover. At other nodes one uses disjoint smoothing parameters in a local chart.

## 2. Local calculation and the script

Use gradient coordinates $\eta$ at the mark and coordinates $z$ on the kernel, with Hessian $M(z)$ there. Near a general node the moving critical point of the local defining function $f$ is $-M^{-1}\eta+O(\eta^2)$. In the Morse chart centered at that point the mark has two independent normal linear coordinates, whose product is, up to a unit,
$$
\tfrac12\eta^{\mathsf T}M^{-1}\eta.
$$
This follows by expanding $-f$ at the critical point, using $f(0)=0$. Since the two coordinates are independent and the whole symbol survives specialization, the pulled-back order equals $k_i$. A local frame for the polynomial and a local frame for the stabilized pullback agree up to a unit across the codimension-two marked-node locus. Both the transition and its inverse extend on the smooth parameter space.

For the nonzero part $P_i$ of gradient degree $k_i$, every term has the factor $(xy)^{a_i}$. In the fraction field of the $z$ variables this gives divisibility by
$$
Q_i^{a_i},\qquad Q_i=\eta^{\mathsf T}\operatorname{adj}(M(z))\eta .
$$
One may check divisibility by specialization at general $z$, so choosing local branches introduces no rationality issue. Two independent linear forms among its coefficients imply content one. Gauss's lemma gives polynomial divisibility and the quotient has $z$-degree $d-k_i-a_i$.

In genera eight and nine take all other gradient pairs among $z$. Extracting the part of degree $k_i$ preserves each of their ideal powers. The order of $Q_i$ in each such ideal is zero by the separate double-double rank checks. Orders add since the graded ring of a coordinate ideal is a domain. Thus the quotient still has each required order, and disjoint coordinate groups add their lower degrees. The consequences are
$$
\begin{array}{ll}
g=7 & d\ge k_i+k_j\ (i\ne j),\qquad d\ge k_i+a_i,\\
g=8,9,10 & d\ge\sum_i k_i+\max_i a_i .
\end{array}
$$
There is no summation of the individual Hessian costs. In genus seven a pair exhausts all four coordinates, so the persistence proof only gives the separate Hessian estimate there.

The script tests exactly a relaxation of these conditions. For a genuine section set the trial cap to $\max_i a_i$. This is at most $\lfloor d/3\rfloor$ since $k_i\ge2a_i$. For each mark at its true order there is a true child with smaller exponent at most that cap. Induction implies that the child passes. Searching first for the smallest such exponent and then the smallest feasible order at fixed cap can only reduce the budget used. This remains true when different marks attain their minima on different monomials. The genus-seven pair test uses the two largest necessary orders. I reproduced first allowed values $61,70,74,78$ as the tests were enabled. A passing tree need not correspond to one section.

## 3. A hand proof of 78

Genus six gives $s\ge24$. In genus seven the bridge at weight $w$ therefore has order at least $20-s+w$, so
$$
2s\ge44+w,\qquad 3s\ge64+w+w'
$$
for distinct marks in the second inequality.

In genus eight write weights $A,B,C$, $D=A+B$, and orders $p,q,k$. Set $N=k+a_C$. At $A,B$ keep $C$ in the genus-seven single-mark bound. At $C$ use the larger new weight $2+k-a_C$. This gives
$$
p\ge18-B-C/2,\quad q\ge18-A-C/2,\quad N\ge38-2D.
$$
Consequently $p+q\ge36-s$ and $s-24\ge p+q+N$ imply $s+D\ge49$. Equality would require $p=18-B-C/2$ even though $2D+C=49$ makes $C$ odd. Also $s-24\ge N$ gives $s+2D\ge62$. Using the orders at the two marks other than a chosen weight $u$, retaining the opposite one of those two on each child, gives $s+u\ge40$. In summary,
$$
s+D\ge50,\qquad s+2D\ge62,\qquad s+u\ge40.
$$

For genus nine take weights $R,Q$, orders $h,k$, and $N=k+a_Q$. At $Q$ use the child with weights $(R,u,C)$, $u=2+a_Q$, and take $D=R+u$. At $R$ take both new weights for $D$. The three inequalities give
$$
N\ge44-2R,\qquad N\ge34-R,\qquad 3h\ge50-Q.
$$
The inequality $N\ge34-R$ alone gives $2R+Q\ge58$, enough for 74 by the final genus-ten test. Using all three and $R+Q-24\ge h+N$ gives
$$
2R+Q\ge\max\{63.5-R/4,\ 56+R/2\}.
$$
The only integral exception to $2R+Q\ge62$ is $R=10,Q=41$. Here $h\ge3$, $N\ge24$ and $d=27$, so $N=24$ and the child $(10,u,C)$ has $s+u=40$. Equality forces $C=30-2u$, orders $3,0,13-u$ and every Hessian cost zero. The order at $u$ is at least $18-10-C/2=u-7$, hence $u\le7$. At $C$ the extremal child $(10,u,2,15-u)$ has total $27$. Its orders at $10$ and $15-u$ sum to at least $3+1$, exceeding degree three. This excludes the exception.

At genus ten take the smaller new weight for $R$. Then $2R+Q=6+k_1+a_1$ and $b-22\ge k_1+a_1$. Thus $b\ge78$.

## 4. A further compatibility test

The following strengthening is independent of the greedy search. Consider a parent in genus eight or nine and two distinct marks $i,j$. At the generic simultaneous bridge the four node parameters are disjoint coordinate pairs with ideals $I_i,I_j$. Each individual vanishing holds there by density on its chosen branch. The terms of bidegree $(k_i,k_j)$ can be extracted in either order. Indeed $I_i^{k_i}\cap I_j^{k_j}=I_i^{k_i} I_j^{k_j}$ in these coordinates. The extra effective factor dropped in forming a child is a unit at this generic double bridge. The remaining bridge is nonseparating already on the normalization and the two new marks are on the common core.

* Every child at $j$ inherits order at least $k_i$ at $i$. If the joint term is zero it inherits at least $k_i+1$.
* A nonzero joint term yields some child at $j$ of exact order $k_i$ at $i$. All its leading exponents at $i$ are at least $a_i$ because the original $i$-leading coefficients outside that range vanish identically. The ordered conormal splitting and the commutation of the two extractions give this assertion intrinsically.

Put $N_i=k_i+a_i$ and $d_j=d+4-b_j+k_j$, the degree of every child at $j$. If $d_j<N_i$, the child's single Hessian estimate rules out a nonzero joint term. Hence $d_j\ge k_i+1$ and the $i$-leading form has order at least $k_j+1$ at the other bridge. On the K3 parameter space this last assertion applies along the general point of $B_i\cap B_j$. Indeed [Barros, Corollaries 2.4 and 2.7](https://arxiv.org/pdf/1705.05290#page=8) apply with $(8,2,1)$ or $(9,2,0)$. There the two prescribed nodes have independent derivative groups, with the other marks smooth. Stabilization at the two disjoint nodes gives both local marked-node charts. Pulling back the $i$-leading form preserves the extra vanishing in the $j$ ideal. A polynomial in the gradient coordinates satisfies the corresponding ideal-power condition globally if it does so at the general point of that linear space. The same Gauss argument of §2 gives
$$
d\ \ge\ N_i+\sum_{j\ne i}\bigl(k_j+\mathbf 1_{\{d_j<N_i\}}\bigr).
\tag{1}
$$
This uses exact orders only at the original single bridges. It does not assume that independent leading coefficients occur jointly.

## 5. Hand calculation with compatibility, giving 79

Return to genus eight and the notation $A,B,C,D,p,q,k,N$ of §3. The extremal child at $C$ inherits $p,q$. Its larger new mark has order at least $18-D-a_C$. Pairing that order with either inherited order in genus seven gives
$$
N\ge38-2D+\max(p,q).
\tag{2}
$$

**Eliminating $s+D=50$.** Assume equality and put $x=A-p,\ y=B-q$. Then $C=50-2D$, $d=26-D$, $x,y\le7$ by the order bounds in §3, and (2) gives $x+y\ge12+\max(p,q)$.

If $p,q\ge1$, one of $x,y$ equals seven, say $x$. The child at $A$ has degree $d_A=d-3\ge k+q$ by inheritance, so $k\le d-4=22-D$. The child at $C$ has total at most 26. Its genus-seven pair bound $3s_7\ge64+D$ forces $D\le14$, whereas $D=x+y+p+q\ge15$.

Thus $\min(p,q)=0$. Now $d-N\le x+y-12$, so $d_A=d+4-x<N$ and $d_B=d+4-y<N$. Both penalties in (1) apply. This forces $x+y\ge14+\max(p,q)$, hence $x=y=7$, $p=q=0$, $D=14$ and $N=10$. Since $9=d_A<N$, §4 gives $k\le8$. But in the extremal child at $C$ the genus-seven pair bound with weights $7,2+k-a_C$ gives $k+N\ge19$. This contradiction proves
$$
s+D\ge51.
$$

**Two small refinements.** Write the three genus-eight weights as $(R,u,C)$ with orders $p,q,k$. If $s+u=40$, equality in the pair estimate forces $p=R/2-2$, $q=0$, $k=18-u-R/2$ and $a_C=0$. The child at $u$ inherits $p,k$, giving $u\le4$. Inequality (2) gives $R+u\ge18$, so $s+u\ge41$ whenever $R\le13$. If $R=10$ and $s+u=41$, then $p\ge3$, $k\ge13-u$ and $q\le1$. Inheritance at $u$ gives $u\le5+q\le6$, but $14-u\ge k+a_C\ge21-2u$ by (2), requiring $u\ge7$. Thus $s+u\ge42$ for $R=10$.

**Genus nine.** With the notation of §3 the improved estimates give
$$
N\ge45-2R,\qquad
N\ge34-R+\mathbf 1_{\{R\le13\}}+\mathbf 1_{\{R=10\}},\qquad
3h\ge50-Q .
$$
Combining with $d\ge h+N$ gives $2R+Q\ge64.25-R/4$ and also $2R+Q\ge56+R/2$ plus $3/4$ for each applicable indicator. By integrality this gives at least 63 for $R\le8$, $R=10$, $11\le R\le13$ and $R\ge14$. The only remaining case is $R=9,Q=44$. Here $d=29$, $h\ge2$, $N\ge27$, so equality is forced. But $d_R=29+4-9+2=26<N$. Equation (1) now demands $d\ge N+h+1$, impossible.

This proves $2R+Q\ge63$. The genus-ten calculation of §3 gives
$$
\boxed{b\ge79}.
$$
The proposed extra unit depends on the compatibility argument in §4. The same separating-symbol restriction as in [RefereeSurface](RefereeSurface.md) would give order at least 79 on the genus-ten separating divisor. Application to contracted coefficients presupposes the lower-genus agreement and a common sewing trivialization. These tests give no unrestricted genus-twenty equality.
