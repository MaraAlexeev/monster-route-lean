# Two tests for the nine-attachment coefficient

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, December 15, 2026. I take the marked K3 and bridge results in [JetReferee §§1–4](JetReferee.md), with [JointReview](JointReview.md), as inputs to the first argument. I take the del Pezzo models and pencil degrees in [Genus19, Step 2](../Notes/Genus19.md) as stated. I checked the local deductions and did not consult the external papers. All orders use stack parameters over the complex numbers.

**Conclusion for review.** Let $F$ be any section of $12\lambda$ in genus 20 vanishing twice on the nonseparating divisor. The simultaneous square coefficient on the $9+9$ graph in JointReview is zero. There are two routes. The first uses a directed bound in genus nine. The second is an audit of [the alternative interpolation](NineInterpolation.md) using a varying outer sextic. Its extension to $9+10$ and $9+11$ also passes. Section 5 checks a stronger argument with a smooth genus-ten complement. None needs the order 79 at the middle divisor or proves that the genus-19 two-point section is zero.

## 1. A stronger bound with one prescribed small weight

Use the notation of JetReferee. A section on genus $g$ with $11-g$ marks of weights $b_i$ has class $12\lambda+\sum b_i\psi_i-2\Delta_{\rm irr}$ and $s=\sum b_i$. All inequalities below are necessary for a nonzero section.

**An extra step in low genus.** The quartic del Pezzo pencil through six general marks in genus five gives $s\ge20$ from $60-80+s\ge0$. In genus six every mark of weight $w$ satisfies
$$
 2s\ge38+w .
$$
Indeed the quintic del Pezzo system $|-2K|$ through five general points gives a polynomial of degree $72-94+s=s-22$. Its order along curves singular at that mark is at least the bridge order, which is at least $20-(s-w)-4$ by genus five. Only this lower bound is used.

Here are details of the specialization. On the quintic del Pezzo, $-K$ is very ample. Products of two hyperplanes through the chosen point have no other base point and give arbitrary leading quadratics there. Thus the singular system has general member with just an ordinary node, by Bertini. A reducible one-node member is excluded by the Hodge index calculation in Genus19. Four additional general points impose independent conditions and preserve the good open. Indeed independence holds successively, and the incidence of bad members with four points gains at most four dimensions, just as for the full system. The singular locus at the chosen point in the five-point system is therefore a nonempty linear space of codimension two. On the full system the worse singularities have codimension at least two by Lefschetz, and marking a singular point costs another condition on the discriminant. These codimensions persist for general tuples by incidence. Hence the line and polynomial extend from the good open in the fixed projective system, with degree computed by the pencil. At a general member singular at the chosen mark, stabilize by the universal curve as in [BridgeRecursion](BridgeRecursion.md). The bridge ideal pulls into the linear-space ideal and the local frames agree up to a unit by extension across codimension two. This step needs no dominance on normalized nodal curves. Nonzero pullback on the original system uses coverage of general marked smooth curves.

**Genus nine.** For two weights $R,V$ I obtain
$$
 \boxed{4R+V\ge75}.
$$
In particular $R=2$ requires $V\ge67$. At $V$ let $k$ be the bridge order and $a$ the smallest exponent in the initial symbol, in the twisted line. Write $K=k+a$. The genus-nine Hessian bound gives $R+V-24\ge K$. Use the extremal genus-eight child
$$
 (R,u,C)=(R,2+a,2+K-2a), \qquad d=K-a+R-20 .
$$
At $u$ let the bridge order be $q$. At $C$ let $N_C$ be the order plus the smallest exponent. JetReferee (2) and the sum of costs give
$$
 d\ge N_C+q,\quad N_C\ge38-2(R+u)+q,
 \qquad K+a+3R\ge54+2q .
$$
Now take any child at $u$. Its genus-seven weights are $(R,C,2+b,2+q-b)$. At $C$ write $L$ for the order and $e$ for the smallest exponent. The genus-six child has total $R+8+q+L$ with a mark of weight $2+L-e$. The extra step above and the genus-seven single Hessian estimate give
$$
 C+R+q-20\ge L+e\ge24-2R-2q,
 \qquad K-2a+3R\ge42-3q .
$$
Twice the previous bound plus this one gives $3K+9R\ge150+q$. Equality $K+3R=50$ requires $q=0,a=4,d=N_C$. But the child at $u$ has degree $d+4-u+q=d-2<N_C$. The joint penalty in JetReferee (1) would require $d\ge N_C+1$. Thus $K+3R\ge51$, proving the bound.

## 2. What happens to all five coefficients

Consider a genus-nine component joined to a genus-ten component by two nodes $x,v$. First extract $x$ at weight two in the original section. If the result is nonzero, its first order $V$ along $v$ gives the genus-nine section with weights $(2,V)$ after fixing a general complementary curve. The other nonseparating zeros on the genus-nine side survive. Hence the $x^2$ coefficient is divisible by $v^{67}$. The same holds on every further degeneration of this ordered branch, since all lower orders vanish identically. In a local frame the condition is $F\in(x^3,x^2v^{67})$. It survives other independent attachment extractions.

Apply this to the central rational configuration with groups of nine and $m$ attachments in JointReview. Suppose its simultaneous square coefficient is nonzero. Take its **actual** first order $r$ at the central split into the two groups. The leading term on the nine-point rational half with joining mark $z$ has weights $(2^9,r)$. When $z$ collides with any attachment $i$, the bubble meets the genus-nine remainder by two edges, the old attachment $x_i$ and the new edge $v$. Smoothing the middle node and other irrelevant edges exhibits the preceding two-exit branch. Consequently the collision order is at least 67, regardless of $r$.

Move just $z$ past nine general fixed points on the line. Blowing up the meetings gives $\deg\psi_z=9-2=7$ and each other degree one. Therefore
$$
 7r+18\ge9\cdot67=603,\qquad r\ge84 .
$$
This rules out all five values 79 through 83 at once, since $7\cdot83+18=599$. It does not require treating higher jets as global sections. The two endpoints of the scaling test in JointReview are on this same split, so its remaining degree is at most $18m-168$. This proves vanishing for $m=9$ and below. For $m=10$ the estimate leaves **12**. The same moving-mark argument works with $p$ attachments on one half and gives $(p-2)r+2p\ge67p$ when the components are stable and the indicated collisions give the same two-exit branch.

## 3. Audit of the independent sextic interpolation

I find the alternative alternative valid. The following checks isolate its dependencies.

* For distinct base points $x_i$, adjoining nine square roots $y_i^2=f(x_i)$ to the affine space of binary sextics gives a finite free complete intersection. It is irreducible by the independent valuations at the nine evaluation hyperplanes. Away from $f=0$ at most six evaluations vanish, and their rows are independent by interpolation. Hence the complete intersection is normal. Trivialize the Hodge line by $dx/y\wedge x\,dx/y$ (wedge in the space of sections) and the marked lines by $dx_i/y_i$. At a simple branch mark use $2dy/f'$. At the generic discriminant the two forms still frame the dualizing differentials of the integral nodal curve, and the smoothing is transverse. Removing the square of the sextic discriminant then leaves a regular function in codimension one, hence everywhere. For $y\mapsto c y$, $f\mapsto c^2f$, its degree is $24+18-40=2$. The free squarefree basis gives exactly a linear form in $f$ and terms $q_{ij}y_i y_j$.
* Clear central poles by the squared Vandermonde in all 18 points. Fix $k\notin\{i,j\}$. In $x_k$ the homogeneous degree of $q_{ij}$ is 2, using $\det(x,dx)/y$ of degree $-1$. Possible poles occur only at other marked base points. At $x_k=x_l$ on opposite sheets the raw outer expression is regular. Averaging over the unrestricted signs isolates $q_{ij}$ when $l\notin\{i,j\}$. For $l=i$ it isolates $q_{ij}+(y_k/y_i)q_{kj}$ up to a unit. Two general sextics give ratios with the same constant and distinct first derivatives, proving at most a simple pole in each coefficient. The same holds at $j$. The two extra bracket factors give outer degree four. The central degree in $z_k$ is $34-4=30$.
* Choose a degree-four map $x=h(z)$ through the nine pairs. Existence for general data follows by specializing to nine points of a degree-four graph. Any second solution of the linear interpolation equations has cross-product of degree eight vanishing at nine points, hence is proportional by coprimality. Full rank, coprimality and nonzero derivatives at the marks are open conditions. Along this graph the cleared degree is at most $30+16=46$.
* At a paired meeting, the [elliptic two-exit bound](../Notes/Genus19Proof.md) gives total order at least twelve in stable coordinates. Returning to raw coordinates costs four on each component and central clearing restores two. On matching sheets the order is at least six. The same sign averaging works, now with the matching sign. At $i,j$ the derivative separation costs one order, restored by the bracket factor. Thus the eight meetings give at least 48 zeros. Varying the data kills every $q_{ij}$. The remaining linear form has no outer poles by opposite-sheet regularity and a still smaller degree. The proof uses neither a separating estimate nor any prescribed boundary jet.

**Extension to $9+10$ and $9+11$.** In the notation of NineInterpolation, the bracket multiplier $D_{ij}=P_{ij}/Q_{ij}$ has ratio $D_{kj}/D_{ij}$ tending to $\rho^2\cdot\rho^6\cdot(-1/\rho)=-\rho^7$. The factors are the squared bracket with $j$, the six labels outside $i,j,k$, and $X_{ki}X_{ji}/(X_{ik}X_{jk})$. The opposite-sheet ordinate ratio is $-\rho^3$, so regularity gives $S_{kj}=-\rho^4S_{ij}$. The denominator in the $Z$ variables is common. At three distinct preimages, all three expressions extend with the two special images distinct in each, and the signs around the cycle force zero. For $9+10$ the ordinary degree is zero. For $9+11$ it is two. Interpolating separately in the seven ordinary variables leaves only constant choices of one of three points. Repeating for the other disjoint fiber gives six projectively distinct Lagrange quadratics in all. Their seventh tensor powers are independent by degree-five separation followed by two further linear factors. This argument takes place in a tensor power, before any multiplication of the seven quadratic forms. I found no issue with this extension.

## 4. Negative check

The [nine-point moving pencil](NinePointControl.md) correctly counts the extra nodes under its stated genericity assumptions. The two projection image genera are $10b-8$ and $8(a-1)$ and the normalized branch count is $g(B)+8$. The displayed degree bound is 32 at $(a,b)=(4,3)$. The three-triples specialization for adjoints works uniformly over the Picard variety, and the small cases follow from $g(B)\le8(a-1)$. This test supplies no negative degree. The sextic proof avoids imposing a pencil through nine pairs on a fixed outer curve.

## 5. Check of the alternative moving-node net

I get the same stronger conclusion assuming the geometric inputs in [Middle](Middle.md). On the genus-eleven K3 take the ten-dimensional incidence $I=\mathbb P(\mathcal F)$ of a singular member with a chosen singular point $p$. Add nine points $q_i$ on that member downstairs. This incidence has dimension 19 and is irreducible. Indeed the universal divisors are flat with integral fibers by Picard rank one, as are their fiber products. General tuples occur because their hyperplanes leave a net, which meets the discriminant. A nonzero section on general normalized pointed curves pulls back nontrivially by varying the surface first and then using all nine free marks. Its zero incidence has dimension at most 18. For general fixed $q_i$ this excludes containment of **any** curve component in its zero set. Loci of codimension at least two on $I$ miss the general tuple after adding the marks, as do the loci marking a singular point upstairs.

The curve downstairs on $I$ has class $\xi^9$. The first jet bundle of $H$ has $c_1=3H$, $c_2=3H^2+24$, giving respective degrees $84,60$ for $\xi,H_p$. For $p=q_i$ and the other eight general points, the singular section is unique up to scale by $12-3-8=1$. The eight evaluations on that singular system are independent, and the bad members miss the general tuple by the incidence bound with $p$ fixed. Locally solve for the section $s_p$ as $p$ varies. The remaining equation $s_p(q_i)=0$ starts with the nondegenerate quadratic in $p-q_i$ from the ordinary Hessian, since value and first derivatives at $p$ vanish identically. Each of its two branches on the normalization meets the exceptional divisor once. At this point the strict transform is smooth and the marked point lifts on each branch. Thus the degree of the line on the normalization is
$$
 84(s-22)+120-2s=82s-1728,
$$
negative through $s=21$. In particular all orders of total weight below 22 vanish at the nine-edge graph with a smooth genus-ten complement, by taking a first homogeneous normal term. No claim about higher coefficients taken separately is needed.

**Next test.** Try the same incidence with ten marks and one moving multisection. A free hyperplane on the surface appears too expensive. Its 20 choices give normalized degree $84$ for $H_q$ and $2\cdot60/20=6$ for the exceptional intersection, since the strict transform meets the exceptional curve twice whenever the moving node is on the hyperplane. The extra cost above a fixed weight-two mark is $2(84-6+2)=160$, exceeding the margin $88$ at total weight 20. A lower-degree motion or additional vanishing is needed.
