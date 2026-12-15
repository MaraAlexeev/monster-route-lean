# The entire nine-node comparison

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research proposal, December 15. Inputs are the genus-eleven K3 dominance, separation hypotheses and unpointed class formulas from [Middle](Middle.md). Work over the complex numbers on the ordered moduli stack. Weights are nonnegative integers.

## Result for review

For nine marks on a genus-ten curve,
$$
 H^0\left(\overline{\mathcal M}_{10,9},12\lambda+\sum b_i\psi_i-2\Delta_{\rm irr}\right)=0
 \quad\text{if}\quad s=\sum b_i\le21.
$$
Fewer marks follow by adding zero weights. Pull back and multiply by the effective cotangent corrections. The nonseparating class pulls back unchanged in codimension one.

Thus, in genus twenty, join a genus-two curve directly to a genus-ten curve by nine nodes. For any section of $12\lambda$ vanishing at least twice along the nonseparating divisor, its **total order in the nine node parameters is at least 22**. The product of the nine squares only gave 18. This applies before degenerating the genus-ten curve into a rational curve and an outer curve, so it includes the nine-by-nine test and both larger graphs of [NineInterpolation](NineInterpolation.md). Interpolation remains independent and applies also outside genus twenty.

Indeed, a first nonzero normal form of degree below 22, after ordering the nodes and fixing the opposite side generally, gives a nonzero section on the genus-ten side with exactly the indicated weights. Each node conormal is the product of the two marked cotangent lines. The Hodge contribution from the graph is constant by ordered residues. Nonseparating zeros inside the genus-ten component survive by independence of the node parameters. Vanishing of the low symbols extends along the whole gluing source. Cutting one node first at power two therefore leaves total order at least 20 in the other eight on this boundary test of the genus-nineteen two-point coefficient. There is no assertion of injectivity on that test.

## Why a net works

Fix a very general primitive K3 surface $(S,H)$ with $H^2=20$ and $\operatorname{Pic}(S)=\mathbb Z H$. Let $I$ be the smooth incidence of $(p,D)$ with $D\in|H|$ singular at $p$. It is the bundle of projective eight-spaces cut out by first jets over $S$. Write $h$ for $H$ from the point and $\xi$ for the hyperplane class from $|H|$. The proper transform on the blowup at $p$ has genus ten. By [Middle](Middle.md) these curves dominate moduli as the surface varies. Thus for any given nonzero section choose a very general surface on which its pullback with nine free marks is generically nonzero.

Impose nine general points $q_i$ of $S$ on $D$, **allowing the singular point to move**. This leaves the singular members of a net with a chosen singular point. The incidence curve $B$ has cycle $\xi^9$ in $I$.

* The incidence over $I$ with nine ordered points downstairs has dimension 19. Its fibers are products of integral curves by Picard rank one. The universal Cartier curves are flat, so the product incidence is irreducible. The map to $S^9$ dominates since the net through the points meets the discriminant hypersurface. Its general fiber is pure one-dimensional by the dimension theorem and the nine equations. Any proper closed subset of the incidence has dimension at most 18 and meets this general fiber in at most finitely many points. In particular no component lies in the zero locus of the section. The fibers are generically reduced by generic smoothness on the smooth open.
* By the very ample blowup system and Lefschetz argument of Middle, bad proper transforms other than integral smooth or one-node curves have codimension at least two in $I$. The corresponding incidence with nine points has dimension at most 17 and misses a general tuple. A mark at an unresolved node similarly costs two conditions. Thus only $q_i=p$ needs special treatment. On each normalized branch of $B$ lift the fixed point to the moving blowup by properness. The lifted marks remain disjoint since the projected points are distinct.
* At $p=q_i$ the other eight points impose independent conditions on the projective eight-space of sections singular there, leaving a single member with a general ordinary node and no further singularity. Independence follows by choosing points successively. Bad members with eight points have dimension at most fifteen, so miss a general eight-tuple. Near this solution the eight-point system has a unique section $s_p$ up to scale for each nearby $p$. Its remaining equation $s_p(q_i)=0$ starts with the nondegenerate quadratic given by the Hessian of $s_{q_i}$ at $q_i$ in the displacement $p-q_i$, since $s_p$ and its derivative vanish at $p$. This is an ordinary node of $B$. Both branches meet the exceptional divisor in the moving blowup once, and the lifted markings are smooth points.

## The degree

By the projective bundle formula the degrees on $B$ are
$$
 \int_I \xi^{10}=\int_S c_2(J^1 H)=3\cdot20+24=84,\qquad
 \int_I h\xi^9=\int_S H\,c_1(J^1 H)=60 .
$$
Here $J^1 H$ fits in the jet sequence with factors $\Omega^1_S\otimes H$ and $H$. By adjunction each marked cotangent has degree $84-2=82$, since its downstairs point is constant and the exceptional divisor subtracts one on each branch just described. From $\lambda=11\xi-h,\ \Delta_{\rm irr}=77\xi-7h$ the total degree on the normalizations is
$$
12(11\cdot84-60)-2(77\cdot84-7\cdot60)+82s=82s-1728.
$$
At $s=21$ this is $-6$. The section is nonzero on each component, a contradiction. At $s=22$ the test degree is 76 and the argument stops.

## Next comparison

A free moving tenth mark cut by a hyperplane costs too much, as checked in [TailPI](TailPI.md). The real issue is whether ten marks can lie on a covering family with sufficiently little movement. A different possibility is to consider a higher-dimensional linear system of singular curves and intersect with incidence conditions involving several moving points at once. Keep track of the cost of resolving the marks and of dominance in all marked moduli.
