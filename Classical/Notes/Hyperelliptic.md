# Primary insertions on hyperelliptic curves in all genera

[Overview](../AllSizes.md) · [The sharp bound](SharpSign.md) · [One-ended diagrams](OneEnd.md)

**13 December 2026 · Proposed classical argument for human review**

**Scope.** No positivity is needed. The strongest conditional result is [§6](#6-a-collision-criterion), which reduces all genera to a search for one algebraic identity. [Subsequent calculations](../FirstGap.md#reading-the-geometric-obstruction) rule out the entire proposed range of powers. The underlying vanishing question remains open.

Let $V$ be strongly rational and holomorphic of CFT type, with central charge 24 and $V_1=0$. For a weight-two primary $u$ write $F_g(u)$ for its one-point evaluation on a pointed genus-$g$ curve. Use the unnormalized section of class $12\lambda+2\psi$, as in [OneMark §1](OneMark.md). The mark is unrestricted. Let $I_g$ be the ideal of the inverse image of the smooth hyperelliptic locus under forgetting that mark.

**Proposed theorem.** If $F_j(u)$ vanishes identically for $1\le j\le b$, where $b\ge 2$, then on smooth pointed curves

$$
F_g(u)\in I_g^{4b+10}\qquad(g>b).
$$

Thus, taking just $b=2$, the value and every transverse derivative through order 17 vanish in every genus. The proposed finite argument [through genus eighteen](OneMark.md) raises 17 to 81. The arguments in §§4–6 only require the starting genera one and two.

## 1. The starting genera

The genus-one cubic pencil, with one base mark, has degrees $(\lambda,\psi,\delta_{\mathrm{irr}})=(1,1,12)$. In genus two use a pencil of curves of bidegree $(2,3)$ on the quadric, with degrees $(2,1,20)$. They cover general pointed curves. In genus two, take the degree-two map and a general base-point-free degree-three pencil. Their product is birational by coprimality and the image is smooth by arithmetic genus. A general second member through a general marked point gives the pencil. The reducible loci have codimension at least two, and general pencils meet the one-node locus transversely. In each case the primary section at the first nonzero genus vanishes to order at least two at an irreducible node. The constant term is the lower-genus value, with the sphere one-point value zero, and the linear term uses $V_1=0$. Consequently the degree after removing those zeros is at most $-10$ or $-14$, respectively. This proves the starting statement for $b=2$.

## 2. The normal derivative at a node

Work on smooth local deformation charts with automorphisms retained on the charts. Along smooth hyperelliptic curves of genus $g\ge3$ their local locus is the fixed locus of the hyperelliptic involution on the deformation space of the **unmarked** curve. The involution is unique there, and deformations preserving it are double covers of genus zero. Pull back this condition along the smooth forgetful map at the free mark. Thus its conormal is the anti-invariant part of the unmarked cotangent.

We use the same description near a general nodal double cover with one ordinary double point. Its normalization $X$ has genus $g-1\ge2$ and the points $p_+,p_-$ above the node are distinct and interchanged by the hyperelliptic involution. In the deformation space $S$ of $(X,p_+,p_-)$ let $J$ denote the ideal of deformations preserving the involution **with the two points exchanged**. This fixed locus is smooth since a finite-order action linearizes in characteristic zero. Equivalently choose eigenparameters by averaging lifts of cotangent coordinates. On its fixed locus the underlying smooth $X$ stays hyperelliptic and the two points stay conjugate.

Use a plumbing chart $S\times\Delta_q$ with branch coordinates exchanged by the action. One can take a coordinate on one branch varying in the family and use its involutive transport on the other. The relation $z_+z_-=q$ leaves $q$ invariant. This is a local deformation chart because $S$ covers the equisingular deformations and $q$ is an independent smoothing parameter. Add the free mark locally away from the plumbing disks by smooth pullback. The inverse image of the unmarked fixed branch is cut out by $J$, extended without change in $q$ and in the free mark. Smoothings in that branch are hyperelliptic. The old involution has $2g$ fixed points on $X$, and the smoothing adds two on the neck.

Set $r=4b+10$. Assume by induction the lower value belongs to $I_{g-1}^r$, or is identically zero. On our plumbing chart,

$$
F_g(u)\in (J^r,q^2).
$$

Indeed [Damiolini, Gibney and Tarasca, (47) and Theorem 8.5.1](https://arxiv.org/pdf/1909.04683#page=43) identify the evaluation modulo $q^2$ in the sewing frame with the lower evaluation and two vacua. The coefficient of $q$ vanishes since $V_1=0$. The lower evaluation is pulled back by forgetting $p_+,p_-$, so its required power of the ideal pulls back into $J^r$. The mark can vary independently of $q$ in these coordinates. Multiplication by any change-of-frame unit preserves the ideal containment. Using an arbitrary nonequivariant family in place of this chart could lose one order here.

Suppose we have shown vanishing through normal degree $t-1$ in genus $g$, with $0\le t<r$. It holds on the entire fixed branch of the chart by density of $q\ne0$ and local freeness of the graded pieces of $J$. The degree-$t$ symbol lies in the primary line tensored with $\operatorname{Sym}^t(J/J^2)$. Its coefficients vanish at least twice at $q=0$, because $J$ is generated by parameters independent of $q$ and $F_g(u)\in (J^r,q^2)$. For $t=0$ this just means the restricted value.

## 3. The double-cover family

Take a general branch divisor of type $(2g+2,2)$ on $\mathbb P^1_x\times\mathbb P^1_s$. Form the double cover $\pi$ with square-root line $L=\mathcal O(g+1,1)$ and project to $\mathbb P^1_s$. A general branch divisor is smooth and the projection of this divisor to $\mathbb P^1_s$ is simply branched with distinct branch values. Indeed restriction to each fiber is surjective on binary forms, and a triple root or two double roots imposes at least two conditions on the fiber polynomial. Transversality at a single double root follows from smoothness of the branch divisor. Each singular fiber of the double cover is integral with one ordinary node and transverse smoothing, and the two branches at the node are exchanged. The number of these fibers is $8g+4$ by Riemann–Hurwitz applied to the branch divisor of genus $2g+1$ and degree $2g+2$ over the base.

Lift a fixed general $x_0$ to the double cover to mark a point, making the corresponding degree-two base change. This avoids the nodes and may be taken unramified over the singular fibers. All degrees below are divided by two. The relative dualizing line is $\pi^*\mathcal O(g-1,1)$, by the double-cover formula or adjunction. Since $\pi_*\mathcal O=\mathcal O\oplus L^{-1}$, the relative Hodge bundle is $\mathcal O(1)^g$ before base change, and the cotangent degree at the mark is one.

Along this family the conormal in §2 before base change is

$$
(p_*\omega_p^2)^-
 =H^0(\mathbb P^1_x,\mathcal O(g-3))\otimes\mathcal O_{\mathbb P^1_s}(1).
$$

Here $p$ denotes the family of double covers. On the smooth locus use the cotangent description by holomorphic quadratic differentials. On a local universal chart at a node the pushforward of the relative dualizing square describes **logarithmic** cotangents, by [Wolpert, Theorem 11 and Corollary 14](https://arxiv.org/pdf/1204.3680#page=21). The map from ordinary to logarithmic cotangents changes $dq$ to $q(dq/q)$ and fixes the other generators in an equivariant chart. The exceptional direction is invariant, so the anti-invariant summands are isomorphic even at the node. The calculation then uses $\pi_*\mathcal O$ above, with no sign ambiguity because the dualizing bundle is squared. These statements concern the pullback of the ambient cotangent, not the cotangent of the pencil itself.

It follows that a leading symbol of degree $t$ after subtracting the double nodal zeros belongs, on the marked cover of the base, to a sum of identical line bundles of normalized degree

$$
12g+2+t-2(8g+4)=t-4g-6.
$$

This is negative for $t<r$ since $g\ge b+1$. The families sweep a dense subset of the marked hyperelliptic locus. At any fixed $s$ the branch polynomial is arbitrary, and the lift of a general $x_0$ supplies a general point. Alternatively vary the $x$ coordinate by projective transformations. The symbol vanishes identically. Induction first over $t$ and then over $g$ proves the proposed theorem.

## 4. Two identical spheres and many independent tubes

Use two copies of the sphere with a mark at infinity on the first carrying $u$, and a vacuum at infinity on the second. Take $n\ge3$ distinct finite points on each, with coordinates $x_i,y_i$ and local parameters $z-x_i,w-y_i$. Plumb the matching disks by independent parameters $q_i$. The genus is $n-1$. For $y_i=x_i$ every smooth result has an involution exchanging the two spheres and the branches of each neck. Its $2n$ fixed points on those necks prove hyperellipticity by Riemann–Hurwitz. No involution fixing the external mark is required.

Let $C_k=\sum_a e_a\otimes e^a$ with bases dual for the invariant form on $V_k$. Successive sewings of the two sphere blocks in disjoint disks give conformal blocks by [Gui, Theorem 11.5 and its proof](https://arxiv.org/pdf/2011.07450#page=45). For absolute locally uniform convergence in the simultaneous plumbing use [Gui, (13.2) and Theorem 13.1](https://arxiv.org/pdf/2011.07450#page=54). In the power series in all $q_i$ the coefficient of $\prod q_i^{k_i}$ is

$$
R_{\mathbf k}(x,y)=
 \sum_{a_1,\ldots,a_n}
 (u,Y(e_{a_1},x_1)\cdots Y(e_{a_n},x_n)\mathbf1)
 (\mathbf1,Y(e^{a_1},y_1)\cdots Y(e^{a_n},y_n)\mathbf1).
$$

Here the two lists at position $i$ are in $V_{k_i}$. The expression denotes the rational function underlying the sphere expansions. Use the vacuum module on every sewing disk and its contragredient identified by the invariant pairing. Ordinary integral grading gives an actual power series. Position derivatives can be computed by Cauchy integration over small fixed circles in the $q_i$ since convergence is locally uniform. The smooth-point vanishing with its jets applies to the sewn block itself, as it does to any local section of the dual coinvariant line paired against the primary evaluation. It gives

$$
\left.\partial_x^\alpha\partial_y^\beta R_{\mathbf k}(x,y)\right|_{y=x}=0
 \qquad (|\alpha|+|\beta|<r).
$$

Thus no global boundary description of the hyperelliptic locus at the multiple-node curve is needed. One can pad short lists by $C_0=\mathbf1\otimes\mathbf1$.

Let $B$ be the vertex subalgebra of $V\otimes V$ generated by all $C_k$, with $D=L_{-1}$ and $D_-=D\otimes 1-1\otimes D$, using $1$ for an identity operator. At zero derivatives the conclusion is that all sphere words in $B$ pair to zero against $u\otimes\mathbf1$ at infinity. Indeed words in the generators have zero rational function and taking operator-product coefficients in any disjoint clusters gives words in their iterated products. This works equally well with one insertion of $D_- C_2$ and any number of ordinary generators, by the degree-one identity. More generally up to $r-1$ such exceptional insertions are allowed.

Write $N=\dim V_2$. The trace of primary multiplication is zero, for instance by the genus-one primary identity on the torus in each grade. Thus $\sum_{a\in V_2} (e_a)_{(1)}e^a=(N/6)\omega$, where the sum means over a basis. Pairing with $\omega$ gives $2N$ and $(\omega,\omega)=12$. In the singular product of $C_2$ with $C_2$ the terms of total output weight two come only from weights $(2,0)$ and $(0,2)$ because $V_1=0$. Differentiating with opposite signs on the first input multiplies the two terms by $-2+4$ and $-4+2$, respectively, and raises the pole order from six to seven. Therefore

$$
(D_- C_2)_{(6)}C_2=\tfrac N3 A,\qquad
 A=\omega\otimes\mathbf1-\mathbf1\otimes\omega.
$$

The undifferentiated pole of order six similarly gives $T=\omega\otimes\mathbf1+\mathbf1\otimes\omega\in B$. Hence arbitrary sphere words with entries from $B$ and at most $r-1$ copies of $A$ pair to zero against $u\otimes\mathbf1$.

## 5. A sufficient algebraic step

For condition (*) it would suffice to prove

$$
A_{(j)}A\in B \quad\text{for every integer } j.
$$

In particular $(\operatorname{Vir}(V)\otimes\operatorname{Vir}(V))^{\mathrm{flip}}\subseteq B$ would do. If (*) holds, expand any two $A$ fields around one another. Each Laurent coefficient lies in $B$ and the number of $A$ fields drops by two. By induction starting with zero and one such fields, all coefficients vanish after pairing, hence the original rational function vanishes. We may therefore use any number of the fields $\omega\otimes\mathbf1$ and $\mathbf1\otimes\omega$. Fusing their zero modes with each $C_k$ gives all derivatives in each factor independently. The identities of §4 now hold in every derivative order. A rational function regular near a generic diagonal point with zero Taylor expansion vanishes identically. Thus $R_{\mathbf k}$ vanishes for independently varying $x$ and $y$.

Here is why this would settle all one-ended diagrams. Use full weight-two products first. Subdivide each internal edge by a bivalent vertex. All trivalent vertices go on the first sphere, all bivalent vertices on the second. Each new edge is a matched weight-two insertion. To treat the external slot, place an additional weight-two slot on the first sphere, paired with the external slot of the trivalent vertex via a further bivalent vertex on the second sphere. The extra first-sphere slot is tested against $u$ at infinity.

On the first sphere reorder the insertions into groups of three, with the extra singleton placed to their left, and take the three modes $(3,1,-1)$ within each group, in left-to-right operator order. Each group sends the vacuum to a scalar multiple of itself with scalar $(a,b_{(1)}c)$. Here $L_1V_2=0$ ensures the weight-two vacuum pairing has no descendant correction. Use mode $-1$ for the extra slot. On the second sphere order into the specified pairs, taking modes $(3,-1)$ to obtain their metric. The two orders are independent because the sphere variables are now independent and locality allows the required expansions. The result is exactly the graph paired with $u$. Splitting each internal weight-two contraction into its primary and stress parts removes stress terms by induction on the number of trivalent vertices, as in [OneMark §7](OneMark.md). For that induction we use the hypothesis for all $u$ simultaneously. This would prove all one-ended primary outputs vanish.

**The gap.** The fixed number of transverse derivatives does not by itself give independent positions. Even a nonzero function $(x_1-y_1)^r$ has the stated vanishing there. The regular products in (*) do not follow merely from the singular Virasoro brackets. Already the weight-four product requires attention.

For instance the first attempt to isolate $A_{(-1)}A$ fails. Write $S=L_{-4}\mathbf1\otimes\mathbf1+\mathbf1\otimes L_{-4}\mathbf1$. The [weight-four Casimir](Sphere.md) gives the singleton terms and the second full trace gives the mixed part, so

$$
(C_2)_{(3)} C_2=4620 C_2+8319 S+2542 T_{(-1)}T .
$$

After subtracting $4620 C_2$, the coefficient of $\omega\otimes\omega$ is $5084=2\cdot2542$. The surviving square is the sum of the two stress tensors squared. It gives no separate square of their difference. The [weight-six calculation](OddSix.md) checks a larger list.

## 6. A collision criterion

Here is a substantially weaker, finite sufficient condition. Let $E_j$ be the linear span in $V\otimes V$ of iterated mode products on the vacuum in which **at most $j$ occurrences of $A$** and arbitrarily many elements of $B$ are allowed, with arbitrary bracketing. Take $A^s$ to mean the state $A_{(-1)}^s(\mathbf1\otimes\mathbf1)$, not a multiplication in the Griess algebra.

**Proposed criterion (C).** If, for any single $s$ with $2\le s\le9$,

$$
A^s\in E_{s-1},
$$

then all one-point evaluations $F_g(u)$ vanish in every genus, and so do all primary one-ended diagrams. In (C) one may replace $E_{s-1}$ by $E_{s-2}$ since $A$ is odd under factor exchange and $B$ is even. One finite identity, including a linear combination of any number of the allowed words, would suffice. We have no such identity here.

### The first symbol in all genera

Suppose one insertion $u$ has a nonzero evaluation somewhere. Take the smallest finite order $m$ of vanishing along the pointed hyperelliptic locus over **all genera**, then the smallest $g$ attaining it. Such a finite order exists because a nonzero holomorphic section cannot vanish formally to every order at a point of a connected smooth chart, and the smooth moduli space is irreducible. The base cases give $g\ge3$, and §3 gives $m\ge18$. The previous genus vanishes to order at least $m+1$. Apply §§2–3 with $r=m+1$ to this genus and to the one leading symbol in degree $m$. It is nonzero, forcing

$$
m\ge4g+6.
$$

On a fixed smooth hyperelliptic curve with a general mark the symbol, up to the one-dimensional primary line, belongs to

$$
\operatorname{Sym}^m H^0(\mathbb P^1,\mathcal O(g-3)).
$$

In an affine coordinate on the quotient this is a symmetric polynomial $H(z_1,\dots,z_m)$ of degree at most $g-3$ **in each variable**. We use its polarization, so the arguments may be different.

The smooth matched sewings of §4 with $n=g+1$ cover an open set of the pointed hyperelliptic locus. Use the deformation chart of the two nodal spheres, with the auxiliary vacuum mark on the second sphere forgotten. Fix the external mark at infinity and the first two node positions at zero and one on the first sphere. The $n-2$ remaining matched positions vary independently because even on the first sphere alone they parameterize its marked deformations. The $n$ smoothing variables are independent of them since the position variations are equisingular and each plumbing opens just its specified node to first order. The rank is therefore $n-2+n=2g$ at the nodal curve, and persists near it. This is the dimension of the smooth pointed hyperelliptic locus. The latter is irreducible by the branch configuration description. Thus some smooth matched sewing has nonzero symbol.

### Stress insertions read the symbol

On this sewn curve take $m$ additional points in a common small open disk of the quotient away from the tubes, the external mark and the branch values. Label both lifts by the same local parameter. In the two-sphere expression insert $A$ at each of the $m$ extra positions. This means the difference between inserting the stress tensor at the first lift and inserting it at the second. The sewing parameters are held fixed.

Here is the reason for using the *first* nonzero symbol. By propagation of vacua, first add vacuum insertions at all $2m$ lifts. On the space of pointed curves with coordinates the Virasoro operator $L_{-2}$ on one of these vacuum slots acts on the coinvariant class by a first-order operator. Its principal symbol is the Schiffer variation at that lift, represented in its local coordinate $t$ by $\pm t^{-1}\partial_t$ at just that disk. This follows from the anchor of Virasoro uniformization and the action on the trivial tensor bundle descending to coinvariants in [Damiolini, Gibney and Tarasca §§2 and 6, especially (32)–(34)](https://arxiv.org/pdf/1901.06981#page=29). Equivalently glue back that disk by the infinitesimal coordinate shift represented by this Laurent field. On forgetting the added points and coordinates, the duality pairing with a quadratic differential $f(t)(dt)^2$ is the residue $\pm f(0)$ by the Čech description of Serre duality. The same sign convention applies on both sheets.

Apply these operators at distinct auxiliary slots to the class with only the original $u$ and vacua. On constant input tensors the action inserts the specified mode. In a local line frame the product of the operators has top symbol the product of their individual tangent fields. All order-zero terms from frames, all derivatives hitting coefficients of previous operators, and all other terms of differential order below $m$ vanish when applied to the initial evaluation at this curve. Indeed its entire jet through order $m-1$ vanishes, also after adding the vacuum marks and choosing coordinates. Its $m$-th derivative factors through the normal space.

Consequently the value with the $m$ stress differences is $H(z_1,\dots,z_m)$ times a nowhere-zero local factor. The factor includes $m!$, the frame of the external line and a nonzero local evaluation factor for each point. Indeed evaluation at the two lifts of an anti-invariant quadratic differential gives opposite values in common coordinates, so their difference is twice evaluation. On the unbranched disk that evaluation is evaluation of a section of $\mathcal O(g-3)$ times a nonzero holomorphic factor. Changes of disk coordinate give the ordinary invertible change of trivialization. In particular the resulting expression has a regular extension through coincidences of the $m$ arguments. In using the sewn block as the dual frame, its propagation after adding vacua is the original sewn block by the independent sphere formula. This block is nonzero for small sewing parameters by its vacuum term.

### A repeated argument

The position identities of §4 hold with $r=m$ because the minimal order is at least $m$ in **every** genus. Thus all sphere expressions with fewer than $m$ copies of $A$ and arbitrarily many $B$ entries vanish. This includes iterated products within individual entries, by extracting Laurent coefficients in disjoint groups of positions. The ability to use arbitrarily many tubes, including during such replacements, is why the minimum was taken across genera.

Coalesce $s$ of the $m$ stress differences at an unbranched point, taking successive constant Laurent coefficients around the same last point. By regularity of the total expression this evaluates its extension there. On each coefficient in the sewing parameters the operation produces $A^s$ at that point. Indeed the same coordinates on the two copies give exactly the tensor-product vertex operator, and the constant coefficient uses mode $-1$. Exchange with the sewing sum is legitimate by integrating on fixed nested circles of distinct positive radii away from the tubes, where the simultaneous sewing series converges locally uniformly. The symbol calculation, and hence the removable extension, work for all nearby matched smoothings, not only a single curve.

By (C) each coefficient vanishes, since the replacement needs fewer than $s$ occurrences of $A$ and there are just $m-s$ elsewhere. The nonzero local evaluation factors above imply

$$
H(x,\ldots,x,z_{s+1},\ldots,z_m)=0
$$

on a disk and hence identically. This conclusion does not depend on how the coordinate on the original sphere is related to a rational parameter on the quotient. They are related by a locally invertible holomorphic map on this disk.

Choose the largest $k<s$ for which $P=H(x,\ldots,x,z_{k+1},\ldots,z_m)$ with $k$ copies of $x$ is nonzero. There is such a $k$ since $H\ne0$ and $s\le m$. For every $j>k$ setting $z_j=x$ kills $P$. Its first derivative in $z_j$ also vanishes there. Differentiate the identically zero restriction with $k+1$ copies of $x$ and use symmetry to identify the $k+1$ derivative terms. Therefore $\prod_{j>k}(z_j-x)^2$ divides $P$. Its degree in $x$ gives

$$
2(m-k)\le k(g-3),\qquad
 2m\le k(g-1)\le8(g-1),
$$

contrary to $m\ge4g+6$. This proves the criterion. Once the original one-point section vanishes in every genus, the ordinary sphere cuts and primary projection of [OneMark §7](OneMark.md) apply without any genus bound.

**Numerical limit of this test.** The argument gives $k\ge\lceil(8g+12)/(g-1)\rceil$ for any nonzero leading symbol. For a single relation of length ten, $k=9$ is still allowed from genus 21 onward. A relation of length nine suffices uniformly.
