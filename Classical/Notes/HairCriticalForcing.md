# What critical point counts can see at charge one

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private classical argument for review. **Existence in an arbitrary candidate remains open.** There is a genuine topological signal in Moonshine, and a limitation even there. When the weight-two cubic passes the charge-one level, at least 24 relative homology classes occur over $`\mathbb F_2`$. The Euler change is even. In fact only charges eight and sixteen have odd Euler change. This counts the entire crossing, including possible isolated stresses and singularities of the moving locus.

I give two separate obstructions to transferring the result. The whole ordered topology can survive with every proper charge above one. If one fixes the first two trace laws numerically instead, a local perturbation theorem still lets all rational proper charges disappear. These are tests of proposed methods. Neither perturbed table is offered as a VOA.

## 1. Put every proper split on the same sphere

Take a strongly rational unitary holomorphic VOA of CFT type at charge 24 with $`V_1=0`$. Write $`B=\mathbb R w\oplus P`$ for real weight two, with $`w=\omega/\sqrt{12}`$ of unit length and acting by $`\lambda=1/\sqrt3`$. Use the product $`xy=x_1y`$ and vacuum-normalized metric. A proper stress excludes zero and $`\omega`$. Let $`f`$ denote the symmetric primary cubic, also written $`f(u)=f(u,u,u)`$. Write $`F_u`$ for its symmetric matrix slice. The full product on primaries is


```math
uv=F_u v+\lambda(u,v)w.
```


A critical point on $`S(P)`$ has $`F_u u=b u`$ with $`b=f(u)`$. Set


```math
z=\frac{b}{\sqrt{b^2+4\lambda^2}},\qquad
 e=\frac{1-z}{\lambda}w+\frac{2u}{\sqrt{b^2+4\lambda^2}}.
```


Substitution gives $`e^2=2e`$ and charge


```math
c=2\|e\|^2=12(1-z).
```


Conversely projecting the square equation onto $`w`$ and $`P`$ gives these formulas with $`u`$ the normalized primary component of any proper stress. Antipodes give complements. Real solutions are genuine Virasoro vectors under the VOA hypotheses by the [weight-two calculation](HairMoving.md). In abstract tables we use “charge” only for the displayed length. The target is


```math
b_1=22/\sqrt{69}.
```


The spherical Hessian on $`u^\perp\cap P`$ is $`6F_u-3bI`$. This is a positive multiple of $`L_e-I`$ there. Thus nullity counts the energy-one directions and positive index counts the energies above one, without asserting actual motion from nullity.

Let $`b_c`$ invert the charge formula on $`0<c<24`$. For small $`\epsilon>0`$ form the compact pair


```math
(X_+,X_-)=
 (\{f\ge b_c-\epsilon\},\{f\ge b_c+\epsilon\})\subset S(P).
```


There are only finitely many critical values by semialgebraicity and Sard. Choose the band to exclude every other critical value. Denote total relative Betti number over $`\mathbb F_2`$ by $`D(c)`$ and relative Euler characteristic by $`E(c)`$. Both stabilize. If $`D(c)>0`$ then a real stress of that exact charge exists, by the gradient deformation lemma. This implication needs no nondegeneracy.

## 2. All parity jumps in the known theory

In Moonshine, for $`1\le k\le23`$ integral,


```math
D(k)\ge {24\choose k},\qquad E(k)\equiv {24\choose k}\pmod2.
```


For every other proper charge the Euler change is even. The Euler characteristic of the **critical locus itself** has the same parity rule.

Here is the calculation. On these invariant compact pairs, passing to the fixed pair of an involution preserves Euler parity and cannot increase total relative mod-two Betti number. To see the chain argument, take a finite cell structure with cells fixed pointwise or interchanged in pairs, compatible with the pair. In relative chains $`C`$ over $`\mathbb F_2`$ put $`D=1+g`$ for the involution. The permuted cell basis gives


```math
\ker D=C_{\rm fixed}\oplus \operatorname{im} D
```


as chain complexes, where the first term means chains on the fixed pair. The long exact sequence for the map onto $`\operatorname{im}D`$ gives $`b(\ker D)\le b(C)+b(\operatorname{im}D)`$ on total Betti numbers. Cancel the image term. Paired cells account for Euler parity.

For these linear involutions one can obtain the cells by [ordinary semialgebraic triangulation, Theorem 2.6](https://josefer-ucm.github.io/articulos/tams3.pdf#page=4). Model the compact quotient in plus and minus coordinates by $`(x,y)\mapsto(x,yy^t)`$. Triangulate it compatibly with the images of the fixed points and the subspace in the pair. Each open simplex outside the fixed set lifts to two copies by covering space theory. Each lift extends to its closed simplex. At a fixed boundary point the fiber is a singleton, so use compactness. At a free boundary point use a covering chart and the connected interior of a sufficiently small simplex neighborhood in triangulation coordinates. Fixed simplices lift once. This gives the stated cells.

Use this result successively. Each involution only needs to act on the preceding fixed problem.

1. The FLM sign leaves the real weight-two part of $`V_\Lambda^+`$.
2. Restrict further by the lattice characters $`\beta\mapsto(-1)^{(a,\beta)}`$ for basis vectors $`a`$ of the Leech lattice. Every norm-four momentum is detected. Otherwise it would belong to $`2\Lambda`$ by unimodularity, contradicting the minimum. This leaves exactly the real symmetric oscillator matrices $`Q(A)`$ of [the oscillator calculation](HairAxisGeometry.md). They satisfy $`Q(A)^2=2Q(A^2)`$ and $`\|Q(A)\|^2=\operatorname{tr}(A^2)/2`$.
3. On this restricted problem every orthogonal change of the 24 real coordinates preserves the metric, full stress and product. Use the 24 coordinate sign changes. This leaves diagonal matrices. No lift of these last involutions to lattice or Moonshine is needed.

Throughout take the primary hyperplane and its unit sphere. Restricting to a fixed sphere commutes with taking critical points, since at a fixed point the spherical gradient is itself fixed. It also commutes with forming the displayed pair.

The remaining proper stresses are diagonal projectors. Choosing $`k`$ ones gives charge $`k`$. All are nondegenerate on the remaining primary sphere. In the complementary tangent space orthogonal to the projector and its complement, multiplication has eigenvalue two on the $`k-1`$ traceless selected directions and zero on the $`23-k`$ traceless omitted directions. Thus at the $`k`$ crossing the diagonal pair attaches exactly $`\binom{24}{k}`$ Morse handles of index $`k-1`$ for the superlevel filtration. In particular its relative Betti sum is that binomial coefficient. Take the band small enough also to separate the integer levels. Iteration gives both assertions on the pair, and the same Euler argument on the critical set gives the last assertion. Finally


```math
(1+x)^{24}=(1+x^8)(1+x^{16})\quad\text{over }\mathbb F_2.
```

In particular an argument seeking an **odd** index sum at charge one must fail on the intended example. The total relative homology is a better target. The integer Euler jump could still be nonzero. This calculation needs no classification of [the moving families](HairAxisGeometry.md).

## 3. The ordered filtration cannot set the scale

Keep $`w`$, its action and the metric fixed, and replace just $`f`$ by $`sf`$ for $`0<s<1`$. The critical directions on the primary sphere are identical, including all degeneracies, and all level pairs and attaching data agree after the increasing reparametrization $`b\mapsto sb`$. Even the projective eigenline equations $`u\wedge F_u u=0`$ define the very same scheme. The symmetry group preserving the metric and stress is unchanged.

This change actually **improves** Norton's inequality. In the difference $`(x^2,y^2)-\|xy\|^2`$, the $`w`$ parts of the inputs cancel by invariance and scalar multiplication. For the remaining primary inputs the new difference is $`s^2`$ times the old one plus


```math
(1-s^2)\lambda^2(\|x\|^2\|y\|^2-(x,y)^2).
```


In particular every proper stress has all transverse energies strictly between zero and two, by applying the inequality to that stress and a transverse unit eigenvector. Harmonicity and proportionality of the slice Gram to the metric also survive.

Starting in Moonshine, $`s=1/2`$ already puts **every** proper charge above one. Indeed for any primary unit $`u`$, $`|f(u)|\le4`$ by the unitary Virasoro lower bound. A maximum $`M`$ of the full cubic on the unit sphere is positive, and rescaling a maximizer by $`2/M`$ gives a stress of charge $`8/M^2\ge1/2`$. Thus $`|sf(u)|\le2<b_1`$. The new table still has all the moving families as critical directions. Its charges above one evade the discrete series restriction below one.

Using the full sphere instead of the primary one does not rescue an argument from the ordered topology. Here are details. On each meridian $`tw+\sqrt{1-t^2}u`$ the full cubic is


```math
p_s(t,b)=\lambda(3t-2t^3)+sb(1-t^2)^{3/2},\qquad b=f(u).
```


It has one interior maximum and one interior minimum. Its stationary equation in $`r=t/\sqrt{1-t^2}`$ is $`\lambda(1-r^2)=sbr`$. The maximum $`M_s(b)`$ exceeds $`\lambda`$ and is strictly increasing in $`b`$, by the partial derivative in $`b`$ at that point. The minimum is $`-M_s(-b)`$. Choose an increasing odd homeomorphism of the value line fixing $`\pm\lambda`$ and taking $`M_1(b)`$ to $`M_s(b)`$ throughout the compact range. Match meridians by inverting on each corresponding monotone branch after this common value change. These increasing homeomorphisms fit continuously, including the extrema by uniqueness on each closed branch. Compactness and endpoint agreement give continuity at the two poles too. This is an equivariant homeomorphism of the full filtered spheres up to the common value change.

The loss here is the **numerical** trace scale. In particular the second primary trace changes by a factor $`s^2`$.

## 4. Exact first and second traces allow all rational levels to disappear

There is a separate obstruction that keeps the first two traces exactly, with every mixed input. Arbitrarily near the real Moonshine table there are positive metric tables satisfying those two identities on which the primary cubic is Morse, all critical values are distinct, and **no proper real charge is rational**. The same is true near any actual unitary candidate. In this statement the perturbations need not satisfy Norton or Virasoro unitarity. The two obstructions have different scopes.

Write $`d=196883`$ and $`A=13858/3`$. In primary coordinates the constraints are


```math
\operatorname{tr}F_u=0,\qquad (F_u,F_v)_{\rm HS}=A(u,v).
```


At the initial table use two stronger facts. First $`\|F_u\|_{\rm op}\le4`$ for unit $`u`$, by the real symmetric multilinear norm theorem of Banach applied to the preceding diagonal cubic bound. Second on symmetric matrices


```math
K\colon H\mapsto\sum_i F_i H F_i,\qquad K\succeq -(7/3)I
```


in the sense of self-adjoint operators on that matrix space. Indeed the [third and fourth traces](Local-algebra-next.md#remove-the-rotations) give eigenvalues among $`A,899,155/3,-7/3`$.

Use ordered tensor norms and let $`\operatorname{Sym}`$ be averaging. The transpose of the derivative of the constraints, absorbing a factor two in the symmetric multiplier $`H`$, has image


```math
N(H,l)=\operatorname{Sym}(H_{ia} f_{ajk}+l_i\delta_{jk}).
```


By expanding its norm,


```math
3\|N\|^2=A\|H\|^2+2(H,K(H))+(d+2)\|l\|^2+4(H,F_l).
```


As $`\|F_l\|=\sqrt A\|l\|`$ in Hilbert–Schmidt norm, completing the square gives


```math
\|N\|^2\ge1500\|H\|^2+65000\|l\|^2.
```


Thus the transpose is injective. The constraints define a smooth manifold nearby, with this image as the normal space at the starting cubic.

Fix a subspace $`U`$ of dimension $`r\le30`$. On restricting the first **two** slots of $`N`$ to $`U`$ the norm is at most


```math
\sqrt r\,(4\|H\|+\|l\|).
```


Indeed if the $`H`$ slot is restricted, sum the slice norm bounds $`\|F_j H\|_{\rm HS}\le4\|H\|_{\rm HS}`$ over an orthonormal basis $`j`$ of the other restricted slot. The same bound works if $`H`$ acts in the unrestricted slot, dropping one restriction. The three metric terms each cost at most $`\sqrt r\|l\|`$. Consequently projection onto the symmetric tensors with at least two legs in $`U`$ has norm at most $`\sqrt{3r}(4\|H\|+\|l\|)`$, strictly less than $`\|N\|`$ for nonzero $`N`$, since $`90(16/1500+1/65000)<1`$.

The normal space therefore has zero intersection with that tensor subspace. Equivalently, tangent perturbations project **onto** it. By compactness of the Grassmannians this remains true in a sufficiently small neighborhood on the constraint manifold. Taking $`U`$ to be a single line shows that the value and entire spherical gradient at each direction vary freely to first order. Their linear tests are exactly the tensors $`\operatorname{Sym}(u\otimes u\otimes v)`$. Taking the plane through two nonparallel directions also allows independent value changes there.

For clarity, the ordinary parameter argument is as follows.

* The universal spherical gradient is transverse to zero by this surjectivity. Regular values of the projection from its zero manifold onto the parameter manifold give Morse functions by Sard.
* Adding a prescribed value gives $`d`$ independent equations with only $`d-1`$ direction variables. Its projection has measure zero. Exclude this set for every $`b_c`$ with rational $`c`$ in the proper range, including $`b_{12}=0`$.
* Near any Morse parameter the finitely many critical points continue smoothly. The derivative of a critical value is just variation of the cubic at that point. Two nonantipodal distinct critical points can therefore have equal values only on a local hypersurface. Antipodal ties would have value zero. Taking countably many charts suffices.

This proves the claimed perturbation theorem. The higher trace identities were used to understand the tangent space at the **starting** table only. Near Moonshine the irrational examples must violate the third mixed trace. Indeed the earlier [positive infinitesimal rigidity argument](Local-algebra-next.md#remove-the-rotations) uses the fourth identity at the starting point but differentiates only through the third. In a transverse slice to rotations this gives injective derivative, hence isolation for those equations. The perturbed table with irrational charges cannot be a rotation of Moonshine.

## 5. Even many nearly correct levels are possible

At Moonshine choose arbitrarily small disjoint closed bands about the 23 integer charges strictly between zero and 24, with regular endpoints in the corresponding primary cubic values. In all sufficiently close perturbations the relative homology of **each band** persists. Indeed both endpoint levels stay regular throughout linear interpolation by compactness. Flow in disjoint collars of the levels with velocity $`-(\partial_t f_t)\nabla f_t/\|\nabla f_t\|^2`$, cut off away from the levels. This transports both bounding superlevel sets.

Now use the Morse perturbations in §4. In the band about $`k`$ there must be at least $`\binom{24}{k}`$ critical points, since each Morse attachment can contribute at most one to the total relative Betti number. Their values are all distinct. Consequently one can keep both first trace identities exactly and realize **at least $`2^{24}-2`$ distinct irrational proper charges**, distributed in arbitrarily narrow neighborhoods of the integer charges, while missing all rational ones. The 24 nearby charges around one need not yield a single charge exactly one.

## First unsupported step

A sufficient upstream statement is $`D(1)>0`$ in every candidate. The first missing implication is from the VOA identities to nonzero relative homology **at the numerically specified level** $`22/\sqrt{69}`$. Morse inequalities on the whole sphere do not locate it. Parity does not detect it even in Moonshine. The Smith proof used a particular sign and its fixed algebra, precisely the kind of structure missing upstream. The perturbations explain why an argument using only the ordered topology or only the first two exact traces cannot fill that step. Neither excludes an argument combining Norton, the exact scale and higher mixed identities.
