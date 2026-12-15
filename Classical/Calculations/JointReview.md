# Joint bridge symbols and a test on the nonseparating coefficient

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Independent review, December 14, 2026. Local reading and calculation only. All orders are stack smoothing orders over the complex numbers.

**Assessment.** I accept the implication to **at least 79** in [JetReferee §§4–5](JetReferee.md) given the geometric inputs there. I checked the specialization argument against the earlier local notes, taking the cited theorems on K3 dominance, very ampleness and pencils as stated. I did not independently check their original texts. Nothing here gives sharpness at 79. The last section proposes a new restriction on the first possible nonseparating term. Its most useful example is an interpolation test with just five coefficients on a rational component with eighteen attachments.

## The order of the two operations

At the general double bridge work on the cover ordering the two flags at each bridge. Both rigid components attach twice to the same smooth core. In completed coordinates trivialize the line of the original section and write its function as
$$
f=\sum c_{\alpha\beta}(w) x^\alpha y^\beta ,
$$
with $x,y$ pairs of node parameters and $w$ tangent to the stratum. Each individual order persists by density along its branch. Thus only $|\alpha|\ge k_i$, $|\beta|\ge k_j$ occur. At both equalities the coefficients transform as the two conormal symmetric powers tensored with the original line. In particular, cross-dependence of a change of frame or of the tangent coordinates cannot supply a missing coefficient from lower orders. Each node equation changes by a unit after ordering. This also preserves the support in individual exponents.

Normalizing the $j$ bridge does not turn either of the two $i$ nodes into a separating node. Both new $j$ marks lie on the core. The extra effective divisor dropped in defining the $j$ child is therefore absent at this generic point. Equivalently, the equation factors retained from $-2\Delta_{\rm irr}$ at $i$ occur already in the corresponding line on the child. This matters when reading the orders of $f$, which is expressed in a frame of the **twisted** line.

Consequently every nonzero $j$ child has $i$ order at least $k_i$. A nonzero joint symbol selects at least one such child of exact order $k_i$. Its entire leading support at $i$ has both exponents at least $a_i$ by extracting in the other order. Its single Hessian test costs at least $N_i=k_i+a_i$. If $d_j<N_i$, the joint symbol is zero and **every** child inherits at least $k_i+1$. In particular $d_j\ge k_i+1$. This argument works with either order zero and does not require every individual leading coefficient to survive jointly.

## Passing to the polynomial

Here is a way to make the specialization in §4 explicit. When the joint symbol vanishes,
$$
 f\in I_i^{k_i+1} I_j^{k_j}+ I_i^{k_i} I_j^{k_j+1}
$$
at the general double bridge. The same containment holds along that branch throughout the locus with smooth core, by vanishing of the joint symbol there. Near an integral K3 member with the two prescribed ordinary nodes and no others, stabilize the two disjoint marks successively. Each ideal pulls into the corresponding gradient ideal. The comparison of local frames with the polynomial is by a unit, since both frames and their transition and inverse extend across the codimension-two exceptional sets in the smooth parameter space. Extracting degree $k_i$ in the first gradient pair now leaves order at least $k_j+1$ in the second.

For this step only the existence of general such double-nodal members is needed. No dominance of their map to the *whole* double bridge is required. The incidence triples $(8,2,1),(9,2,0)$ satisfy $3\delta+\ell\le p$. The respective vector dimensions after imposing the two double points and remaining simple points are 2 and 4. The coordinate ideal condition checked generically holds globally for the polynomial by expanding in the relevant gradient variables. A general ordinary node makes the Hessian quadratic at $i$ nonzero modulo the $j$ ideal. Thus dividing by its stated power preserves this extra order. Taking the other independent derivative pairs simultaneously **as coordinates** adds their required orders even though the checks were pairwise. This proves equation (1) in §4. It does not add independent Hessian costs.

For the earlier *single* leading terms the stronger dominance is essential. The normalization with the free marks, and with the resolved pair forgotten in genus ten, must meet the nonzero locus of the symbol on the same incidence component on which the surface points can be prescribed. This is precisely the componentwise input used in §1. For the four triples there the quantities $3\delta+\ell$ are $6,5,4,6$. General surface specialization follows after imposing the finitely many opens. In the rank calculation a vector subsystem of dimension at least three cannot map to a curve on a primitive rank-one K3, since two general fibers would force a reducible hyperplane member. Thus an additional general double point costs three dimensions on both kernels where used. In genus seven the three additional simple conditions leave two dimensions, retaining Hessian rank two. Two independent linear Hessian entries suffice for content one. The pencil degrees give $12(g+1)-2(6g+18)=-24$ and $12\cdot11-2\cdot77=-22$. The genus-ten resolved point contributes no extra discriminant. These checks agree with [BridgeBreaker](BridgeBreaker.md) and [RefereeSurface](RefereeSurface.md).

## Integer audit

I recalculated §5 using the genus-seven inequalities $2s_7\ge44+w$ and $3s_7\ge64+w+w'$ for distinct positions. The extremal $C$ child has degree $D+k-20$. Pairing the order at $2+k-a_C$ with the inherited larger order gives $D+k-20\ge18-D-a_C+\max(p,q)$.

* If $s+D=50$, then $x,y\le7$ and $x+y\ge12+\max(p,q)$. When both orders are positive, choose $x=7$. The $A$ child gives $k\le22-D$. Hence $s_7(C)\le26$, forcing $D\le14$ despite $D\ge15$.
* If the smaller order is zero then $d_A-N\le y-8$ and $d_B-N\le x-8$. Both are negative. The two penalties force $x=y=7$, $p=q=0$, $N=10$. From $d_A=9$ we get $k\le8$, while $3(18+k)\ge73+k-a_C$ requires $k+N\ge19$. Thus $s+D\ge51$.
* With $s+u=40$, the inherited orders already cost the entire parent degree in the $u$ child, giving $u\le4$. The improved pair estimate gives $R+u\ge18$. For $R=10$ and $s+u=41$, the integer lower bounds on $p,k$ are $3,13-u$, so $q\le1$. The $u$ child gives $u\le5+q$, while $14-u\ge21-2u$ requires $u\ge7$.
* For genus nine I get $4(2R+Q)\ge257-R$ and $4(2R+Q)\ge224+2R+3[ R\le13 ]+3[ R=10 ]$. The only integral possibility below 63 is $(9,44)$. Then $h=2,N=27,d=29,d_R=26$, so the joint penalty requires degree 30.

Finally $2R+Q=6+k_1+a_1\ge63$ and $b-22\ge k_1+a_1$, giving $b\ge79$. The ordered $10+10$ gluing loses no factor of two. Under the sewing hypotheses of [Genus20Test](../Notes/Genus20Test.md), this gives agreement through weight 78 in that channel.

## A cross-channel test using a moving rational component

Let $F$ be a genus-20 section of $12\lambda$ with orders at least 2 on $\Delta_{\rm irr}$ and 79 on $\Delta_{10}$. Take $2\le p,q\le 11$. Join a smooth genus-$(11-p)$ curve to a central rational component by $p$ nodes and a smooth genus-$(11-q)$ curve to the same component by $q$ other nodes. The arithmetic genus is $22-p-q+(p+q)-2=20$. All these nodes are nonseparating. Take the simultaneous coefficient of the square of every attachment parameter. This is an intrinsic section since the product of all the squares divides $F$ locally. With the outer curves fixed the central line is
$$
2\sum_{i=1}^{p+q}\psi_i
$$
on the ordered rational moduli space. The Hodge contribution is constant by normalization and ordered graph residues. New boundary zeros survive the extraction.

Place the first group at $t a_i$ and the second at $b_j$ on a fixed projective line, choosing general nonzero finite constants with all $b_j/a_i$ distinct. Vary $t$ over a projective line. At $0$ and $\infty$ the moving group bubbles off. Each new edge separates a component of genus $(11-p)+(p-1)=10$ from its counterpart. At the $pq$ mixed meetings only one point of each group bubbles off. The new edge is nonseparating by a path through either outside curve. One blowup at each meeting, including the two multiple meetings, gives stable fibers and transverse smoothing. The two multiple meetings contribute one separating zero of order at least 79 each.

The graph of a moving point has self-intersection two before the blowups, then $2-2-q=-q$. Each fixed point goes from zero to $-p$. The central line therefore has degree $4pq$. Subtract the forced mixed zeros of total degree $2pq$ and the two separating zeros of total degree 158. The remainder has degree
$$
2pq-158.
$$
Thus when $pq<79$ the simultaneous coefficient vanishes identically, since at $t=1$ these families cover general configurations. For $p=q=8$ the degree is $-30$. This example alone can also be excluded by a genus-three quartic pencil on an outside component.

The same argument gives a bound for the **whole germ**. Assign weight $q$ to each first-group smoothing variable and $p$ to each second-group smoothing variable. In a first nonzero weighted normal form the ordered node equations transform by separate units, so each monomial with exponents $(u_i,v_j)$ gives a section of the corresponding tensor product of cotangent lines. At the three types of additional boundary the prescribed zeros survive, since their parameters are independent of the attachment variables. The degree test requires
$$
q\sum_i u_i+p\sum_j v_j\ \ge\ 2pq+158 .
$$
If the weighted order were smaller, applying the test to a nonzero component of the minimal form would contradict coverage. Thus all lower-weight terms vanish, including after specializing further on that ordered stratum. Cutting one node at weight two simply subtracts its weighted contribution from this lower bound.

**The near equality $p=q=9$ is more informative.** Here the outside curves both have genus two. The residual degree is just four. After the indicated factors are removed, the entire restriction along each such family is determined by five Taylor coefficients at one end. Equivalently, if the separating coefficients at 79 through 83 vanish after these attachment extractions, the simultaneous square coefficient is zero for all central configurations. This is an implication about a jet in a compatible local frame. It does not assert that higher coefficients individually give global sections.

To see the relation to the outstanding nonseparating term, first cut just one of the $p$ attachments. The normalization is a genus-19 curve with two ordered marks. Its weight-two coefficient is the first possible nonseparating difference. At the remaining attachments take the simultaneous square coefficient of that section, measuring orders in the original Hodge and cotangent lines with the remaining zeros retained. This is exactly the section just tested. Even if a remaining edge becomes separating after the first cut, its square factor persists in these coordinates. The test therefore constrains an explicit family of deeper coefficients of the genus-19 two-point term.

**First gap.** The five residual values have not been determined. Even their vanishing would only test a particular boundary coefficient of the genus-19 two-point section. There is no injectivity result here for that restriction, and no proof of vanishing at a general nonseparating node or on all genus-20 curves.
