# A weight-two primary insertion through genus eighteen

[Overview](../FirstDirection.md) · [Diagram argument](OneEnd.md) · [Exact degree checks](check_one_mark.py)

**Proposed classical proof for human review · 13 December 2026.** An unmarked partition function gives a number. With one marked point we can instead insert a chosen weight-two state. If every such primary insertion vanishes, a surface with this mark cannot distinguish a primary direction. The result below puts a lower bound on the genus at which it could first do so.

**Proposed result.** Let $V$ be a strongly rational holomorphic vertex operator algebra of CFT type, central charge 24, with $V_1=0$. For every primary $u\in V_2$ the unnormalized one-point evaluation vanishes identically on smooth curves of genus $1\le g\le18$. The argument uses no positivity assumption. The geometric claim used below is

$$
H^0(\overline{\mathcal{M}}_{g,1},12\lambda+2\psi-2\delta_{\mathrm{irr}})=0
\qquad (1\le g\le18).
$$

All orders refer to smoothing parameters on the complex stack. We use additive notation for line bundles. The same degree arguments work for a line bundle having the displayed rational first Chern class.

The proof adapts the local arguments in [HairGravitySums](HairGravitySums.md), [Genus18](Genus18.md) and [Genus19Proof](Genus19Proof.md). The new genus-eighteen step only needs one collision of two pairs cut from three handles. It uses four independent moving marks on the genus-fifteen pencil.

## 1. The primary section

For $u\perp\omega$ in weight two, $L_1u=0$ since $V_1=0$, and $L_2u=0$ by the invariant pairing. Positive modes of higher index vanish by grading. In particular the positive part of a change of formal coordinate acts trivially, while a coordinate dilation contributes the weight-two character. The insertion therefore gives a map from the square of the tangent line at the mark to the coinvariant line. The marked module is the vacuum module of conformal dimension zero. The coinvariant bundle has rank one and first Chern class $12\lambda$ on the compactification. This gives the class $12\lambda+2\psi$ for the evaluation.

See [Damiolini, Gibney and Tarasca on coordinates, §§2.3 and 6](https://arxiv.org/pdf/1901.06981#page=11), [their Chern class calculation, §5.1](https://arxiv.org/pdf/1910.01658#page=12), and [Carpi and Codogni, Definition 7.1](https://arxiv.org/pdf/2605.26972#page=42) for the unmarked normalization. We work with the primary class itself, without dividing by the vacuum section, which can vanish.

At the first nonzero genus for this insertion, the order at a generic irreducible node is at least two. Indeed [Damiolini, Gibney and Tarasca, equation (47) and Theorem 8.5.1](https://arxiv.org/pdf/1909.04683#page=43) give the formal sewing map retaining the external insertion. The vacuum term propagates to the same insertion one genus lower. At genus one the normalization is a sphere with two additional vacua, and the primary evaluation is zero. The coefficient of the smoothing parameter uses $V_1=0$. This proves the required order in a regular sewing frame. A generic separating node gives the same double zero by applying the lower-genus assertion on the marked component. Only the nonseparating order is used below.

## 2. Leading coefficients and collisions

Suppose a nonzero section of $12\lambda+2\psi$ vanishes at least twice on the nonseparating boundary. Successively cut $b$ handles, extracting the first nonzero coefficient each time. The result on $\overline{\mathcal{M}}_{h,1+2b}$, $h=g-b\ge1$, is a nonzero section of

$$
12\lambda+2\psi_*+\sum_{i=1}^b m_i(\psi_{i,+}+\psi_{i,-}),
\qquad 2\le m_1\le\cdots\le m_b\le M=m_{b+1},
$$

with order $M$ on the next nonseparating divisor. The star is the original external mark.

For clarity, label the local branches of the boundary. Each chosen node has independent parameter $q$, well defined up to a unit. Divide by the actual power $q^m$ and restrict to $q=0$. The conormal line is the tensor product of the branch cotangent lines, while the ordered normalization adds a trivial residue line to the Hodge bundle. At multiple nonseparating nodes the local equation is divisible by the product of the required powers. Dividing by one and restricting preserves all the others. This proves monotonicity and regularity on the entire ordered gluing source. See [Arbarello and Cornalba, Lemmas 1.3–1.4](https://arxiv.org/pdf/math/9803001#page=4) and [Agostini and Barros, (5.1)](https://arxiv.org/pdf/2008.12826#page=19).

A collision order means the order on the stable rational-tail divisor carrying exactly the indicated two marks. We need two bounds.

* For the ends of the same pair $i$ the order is at least $12m_i-12$. Just before that cut, restrict the first nonzero coefficient at an unmarked elliptic tail, writing $a$ for the tail order. On the varying elliptic component the bundle is $12\lambda+a\psi$ with cusp order at least $m_i$. A cubic pencil gives $12+a\ge12m_i$. Cutting the cusp of that tail leaves the asserted factor along its attaching node. Subsequent extractions preserve it.
* For ends of different pairs $i<j$ the order is at least $m_j$. Just before cutting pair $j$, the attaching node and the node to be cut are both nonseparating. Their simultaneous factors survive as above.

We keep the boundary zeros in the section until taking a degree. A complete test family with a point outside its divisor must have nonnegative degree after subtracting the known zeros. For a finite cover we divide each degree by the same total degree of the cover. If the cover is disconnected, choose all tuples over one general fiber outside the divisor so that the argument applies on every component.

## 3. First tests through genus seventeen

A simple base point of a surface pencil gives a mark of cotangent degree one after blowup. In genus one use plane cubics with $(\deg\lambda,\deg\delta_{\mathrm{irr}})=(1,12)$. In genus two use bidegree $(2,3)$ on the quadric, with $(2,20)$. The systems cover general curves in their genera. For genus two the two maps are the hyperelliptic map and a general base-point-free degree-three pencil. Their coprime degrees give birationality and arithmetic genus two gives smooth image. A general pencil in either system has only irreducible one-node singular members by Bertini, transversality to the discriminant and the dimensions of reducible loci. The degree bounds at $M=2$ are $-10$ and $-14$ respectively.

For genera three through nine and eleven use a general primitive K3 pencil, with degrees $h+1,6h+18$ and one marked base point. Its degree bound at $M=2$ is $-22$. See [Farkas and Popa, §2 and Lemma 2.1](https://arxiv.org/pdf/math/0305112#page=5) and [Barros on the genus-eleven theorem](https://arxiv.org/pdf/1705.05290#page=1). Up to $h-1$ general prescribed marks can be base points. On a smooth member the restricted system is the complete canonical system and the general marks impose independent conditions. Over the locus of independent tuples the incident pencils form a projective bundle. Its good open subset is nonempty because a transverse canonical base divisor spans its defining hyperplane, so contains an independent subset of the required size. Thus the pencils cover a dense set of pointed curves.

For genus ten cut once to genus nine. The bound is $120+2+2M-72M<0$. For genera twelve through fifteen cut $b=g-11$ times to genus eleven. There are at most nine base marks and the bound is

$$
144+2+2bM-84M<0.
$$

In particular genus thirteen gives $146-80M\le-14$.

For genera sixteen and seventeen cut to genus fifteen. The following pencil and computation also serve for the collision test in genus eighteen.

### The genus-fifteen pencil and independent multisections

Use a general twice-pointed curve on the canonical surface $S\subset\mathbb P^6$ cut out by four quadrics. The two marks are base points of a pencil in $|C|$. The published input is [Farkas and Verra, Theorem 3 and pp. 6–7](https://www.mathematik.hu-berlin.de/~farkas/note16.pdf#page=6), [Agostini and Barros, Lemma 4.6](https://arxiv.org/pdf/2008.12826#page=18) and [their equation (6.1)](https://arxiv.org/pdf/2008.12826#page=21). The pencil has no separating fibers, and

$$
K_S=H,\quad H^2=16,\quad HC=19,\quad C^2=9,\qquad
\deg\lambda=22,\quad \deg\delta_{\mathrm{irr}}=145.
$$

Here is the freeness argument for $3H-C$. Exactly four independent quadrics contain $C$ and $28-4=h^0(C,2H)=24$, so quadrics restrict surjectively. The restriction sequence and Kodaira vanishing give $H^1(S,2H-C)=0$, hence $H^1(S,C-H)=0$ by duality. At an arbitrary point $p$ choose a smooth integral hyperplane section $B$ through it. Then $h^0(B,C)\le h^0(S,C)=3$, while $h^0(B,H-p)\ge5$. A nonzero section of $C-H+p$ on $B$ would contradict this by multiplication. Since $K_B=2H|_B$, duality gives $H^1(B,3H-C-p)=0$. A section nonzero at $p$ lifts from $B$ by $H^1(S,2H-C)=0$. Thus $3H-C$ is globally generated and

$$
D=H+10(3H-C)
$$

is very ample. Its numbers are $HD=306$, $d=CD=499$, $D^2=4496$.

For each extra mark choose an independent general curve of class $D$ away from the pencil base and the nodes. Take the normalized fiber product over the pencil, then separate colliding marks. Each moving mark has degree $w=2+306/499$ before collisions, by intersection with the relative canonical class on the blown-up pencil. For each two moving marks there are $D^2$ transverse intersections, with $d^{s-2}$ choices of the other marks for $s$ moving marks. The normalized collision degree is $e=4496/499^2$. Each simple collision adds one to the cotangent degree of both involved marks and creates a rational tail. With weights $u,v$ and required order $a$ on the tail, its net cost is $(u+v-a)e$.

These counts use independent very ample systems. Successive general curves avoid earlier branch values as branch values of their own maps, meet earlier curves transversely and off the branch points, and avoid triple intersections and nodes. On a fixed general smooth twice-pointed fiber a proper bad locus of $s$ additional marks has dimension at most $s-1$. Each tuple imposes one condition per independent curve, so general curves avoid the whole bad locus on that fiber. This proves coverage without a connectedness assumption.

In genera sixteen and seventeen fix the star and one further mark as base points. The number $s$ of moving marks is one or three. Even ignoring all collision zeros, the bound is at most

$$
264+M(2+3w+6e-145)<0
$$

for $M\ge2$.

## 4. Genus eighteen, first degree test

The families here are plane sextics with four fixed nodes, plane quartics and plane cubics, of genera $6,3,1$. Blow up the four centers for sextics. The system there is $|-2K_S|$ on the quintic del Pezzo surface. General genus-six curves occur this way, as in [Müller, introduction](https://msp.org/ant/2014/8-5/ant-v8-n5-p03-s.pdf#page=2). The respective degrees $(\lambda,\delta_{\mathrm{irr}})$ are $(6,47),(3,27),(1,12)$ from the blowup and Euler formulas. A general pencil is Lefschetz and has integral fibers. On the del Pezzo, a decomposition $A+B=-2K_S$ with $AB=1$ would imply $A^2=2a-1$ for $a=(-K_S)A\le5$ after interchanging components, contradicting $5(2a-1)\le a^2$ by Hodge index. In the two plane systems the component degrees rule out a unique transverse intersection.

The fixed marks needed below number thirteen, five and three, respectively. The complete linear systems obtained by restriction on a smooth fiber have projective dimensions fourteen, thirteen and eight, respectively. Completeness follows from regularity of the surface. Independence and coverage follow by the same base-divisor incidence argument as for K3 surfaces.

For each moving pair take an independent general plane line avoiding base points, nodes and the four centers. For plane degree $d$ choose two distinct intersection points in order and take the normalized closure, of degree $d(d-1)$ over the pencil. Take the normalized fiber product of the covers. General ordered points on a fixed smooth fiber determine their line, with finitely many choices of pair for each line. Thus the independent lines can avoid any proper bad locus of tuples on that fiber. Their restrictions give simply branched covers for a general pencil. For the sextics note that cubics through the four centers restrict onto all cubics on the line by correcting a lift by the line times a conic. Products give the full sextic restriction. General choices give transverse intersections and disjoint branch values, and no triple collisions.

Before collisions each moving mark costs $2-3/d$. The within-pair collision degree is $(2d-2)/(d(d-1))=2/d$ by simple branching and the local model $t=u^2$ with ordered points $u,-u$. Marks on different lines meet with normalized degree $1/d^2$. Thus a pair of weight $m$ costs at most

$$
2m(2-3/d)+(2m-12m+12)\,2/d.
$$

For two pairs $i<j$ a cross collision costs at most $m_i/d^2$ per choice of ends. Between intact order-two pairs covered by §5 the net cost is at most zero.

**Genus six.** Cut twelve handles. Fix the star and six pairs, moving the other six. A moving pair costs $4-m_i/3\le10/3$. There are sixty choices of ends on different lines. With $M=m_{13}$ the bound is

$$
0\le72+2+20+12M+60M/36-47M=94-100M/3.
$$

Thus the first thirteen orders are two.

## 5. The collision that must vanish to fourth order

We may now cut three handles of order two by §4. The nonzero coefficient on $\overline{\mathcal{M}}_{15,7}$ has one external mark and three pairs, all of weight two. Suppose two ends of distinct pairs have collision order $a=2$ or $3$. Take the first nonzero coefficient at this divisor. The three-pointed sphere is rigid, leaving a section on $\overline{\mathcal{M}}_{15,6}$ with the external mark, a mark of weight $a$, the two surviving ends of the affected pairs and one untouched pair. Its nonseparating order is at least two.

Fix the star and the new weight-$a$ mark as the two base points of the preceding pencil. Move the other four marks independently. The untouched pair has collision order at least twelve. For the five other pairs of moving marks the order is at least two, since the corresponding collision divisors before the extraction were between different original pairs. All these factors survive the extraction at a disjoint pair of marks. Thus the degree bound is

$$
0\le264-290+5+8w+(-8+5\cdot2)e
=-\frac{14461}{249001}<0.
$$

This contradiction excludes both low orders.

The statement holds for every two different pairs among any initial segment of at least three handles all cut at order two. Indeed choose these two and a third first. The simultaneous square coefficient in those three parameters is intrinsic and nonzero whenever the longer initial square coefficient is nonzero. All choices of three ordered handles give the same construction up to relabelling. The fourth power of the collision parameter survives division and restriction in the other independent node parameters. In particular it remains after still later cuts of higher orders. This reordering is only used for an initial sequence with all orders two.

## 6. Genus eighteen, final two degree tests

**Genus three.** Cut fifteen handles. Fix the star and last two pairs, moving the first thirteen pairs. Each costs one and all their cross costs are nonpositive by §5. With $M=m_{16}$ the bound is

$$
0\le36+2+4M+13-27M=51-23M.
$$

Thus the first sixteen orders are two.

**Genus one.** Cut seventeen handles. Fix the star and last pair, moving the first sixteen. Each costs $-4/3$ and cross costs are nonpositive. With $M=m_{18}$ this gives

$$
0\le12+2+2M-64/3-12M=-22/3-10M,
$$

an impossibility.

This proves the proposed pointed vanishing through genus eighteen, subject to review of the geometric arguments.

## 7. Consequence for multiplication

Consider a connected trivalent graph with one external leg and $v$ cubic vertices. Its $(3v-1)/2$ internal edges include a spanning tree on $v$ vertices. Cutting the other edges gives $g=(v+1)/2$ pairs of marks on a sphere, in addition to the external primary. Thus $g\le18$ allows $v\le35$.

By the sewing theorem in §1 the identically zero marked evaluation gives zero in every simultaneous coefficient at these cuts. Use rational coordinates at the marks on the sphere and extract the coefficient of weight two at each cut. The result is the sum of sphere amplitudes over dual bases of the full weight-two space on the paired marks. Root the remaining tree at the external primary. Fuse sibling leaves successively by taking the double-pole coefficient in their positions. This inserts $a_{(1)}b$ at each vertex, still of weight two. The last two-point coefficient pairs with the original primary. These are iterated Laurent coefficients of the zero rational function, so the full weight-two diagram pairs to zero with every external primary. Compare the [unmarked extraction](HairFiniteGenus.md#from-partitions-to-cubic-graphs).

To restrict to the primary cubic, write the internal primary projector as the full weight-two projector minus projection onto $u=\omega/\sqrt{12}$. Each stress factor contracts the two other inputs at that vertex by the metric divided by $\sqrt3$, since $u_{(1)}$ acts as $I/\sqrt3$ there. Multiple stress factors can be resolved by the same rule. Every correction reduces to closed factors times a smaller one-ended diagram or a direct stress pairing with the external primary, which is zero. Induction on $v$ gives vanishing for the primary diagrams. The metric on the primary space is nondegenerate, so these pairings detect the output vector even without positivity.

**Limit.** The argument excludes a nonzero one-ended output through 35 vertices in this VOA setting. It does not prove genus-19 pointed vanishing, control arbitrary diagrams, or supply a nontrivial symmetry. The separate [genus-19 proposal](Genus19Proof.md) has no external mark.
