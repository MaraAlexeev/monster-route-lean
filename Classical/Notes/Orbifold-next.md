# Reconstruction from the Griess algebra

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

Private research note for independent review, 9 December 2026.

## Result and limits

Call a complex VOA quiet here if it is strongly rational and holomorphic of CFT type at central charge 24 with $`V_1=0`$. Give $`B=V_2`$ its product $`ab=a_1b`$. I obtain the following reconstruction statement.

**Theorem.** Every algebra isomorphism $`V_2\to V'_2`$ between two quiet theories extends uniquely to a VOA isomorphism.

In particular $`\operatorname{Aut}(V_2)=\operatorname{Aut}(V)`$ by restriction. The trace criterion now needs only a multiplicative involution of the finite algebra with trace 276. The elementary abelian criterion likewise needs only a subgroup of the algebra automorphism group. No symmetry assumption is needed for the reconstruction itself. Finding that involution, or proving that all the possible finite algebras are isomorphic, remains open in this argument.

The proof has three ingredients. The mixed trace identities determine the five-point function. A dimension calculation shows that two insertions and Virasoro descendants span all states through weight four. Finally a first difference in more points could only have simple pair poles and at worst a simple pole when any three points meet. On the sphere this forces it to vanish.

## Classical inputs

Write $`(a,b)\mathbf1=a_3b`$ and normalize the invariant form by $`(\mathbf1,\mathbf1)=1`$. Let $`L_a`$ denote multiplication on $`B`$, reserving $`L(m)`$ for Virasoro. The conformal vector is twice the algebra unit. Both the linear functional $`(a,\omega)`$ and the form are algebraic invariants by the first two trace formulae


```math
\operatorname{tr} L_a=32814(a,\omega),\qquad
 \operatorname{tr} L_aL_b=4620(a,b)+5084(a,\omega)(b,\omega).
```


For the mixed traces use the [direct sphere derivation](Sphere.md). Compare [Matsuo, Corollary 4.1, Remark 4.3 and (2.2)](https://arxiv.org/pdf/math/0007169). Remark 4.3 explains applicability of the trace formulae to rational holomorphic $`C_2`$-cofinite theories of this shape. There is no prior large-group hypothesis here. The character is $`J=j-744`$ by ordinary modularity.

Here are details on the hypothesis behind this use of the trace formulae and on generation. At $`c=24`$, Virasoro decomposition through the required weights splits orthogonally into vacuum descendants and Verma descendants of positive-weight primaries, with nondegenerate forms on the primary multiplicity spaces. This follows by induction using the invariant form and the Virasoro determinant formula. For $`1<c<25`$ the real Kac zeros at this charge come from equal indices and are nonpositive, with only the usual level-one vacuum singular vector to quotient out at zero. This statement about the form needs no positive real structure on $`V`$.

Every positive-weight primary $`w`$ through weight eleven has vanishing one-point trace by [Zhu modularity](https://doi.org/10.1090/S0894-0347-96-00182-8). It is a scalar cusp form, since the ordinary multiplier is trivial, the vacuum coefficient vanishes and $`V_1=0`$. In particular $`\operatorname{tr}_B o(w)=0`$. The same holds on the primary summand $`P=\omega^\perp\cap B`$ in the sense of taking the diagonal block. The matrix coefficient against the vacuum descendant $`\omega`$ vanishes by Virasoro Ward identities.

For dual bases $`p_i,p^i`$ of $`P`$, it follows that


```math
\lambda_k=\sum_i (p_i)_{3-k}p^i
```


lies in the vacuum Virasoro module for $`k\le11`$. Pairing with a weight-$`k`$ primary gives the just-mentioned trace up to sign by invariance and skew symmetry. Also $`L(m)\lambda_k=(m+k-2)\lambda_{k-m}`$ for $`m>0`$, so all nonvacuum descendant pairings vanish inductively. Adding the $`\omega`$ basis term gives the analogous Casimirs for $`B`$. These are exactly the vacuum projections used in Matsuo's trace calculation in §2.2. This is why the calculation survives without any assumption about the size of the fixed space of the automorphism group.

**Generation.** The Casimir generation result is due to [Tuite and Van, Proposition 4.4 and the case $`\ell=2`$](https://arxiv.org/pdf/1401.5229#page=20). Here is a direct verification with Zhu's algebra. Put $`U=\langle B\rangle`$. If $`V/U`$ is nonzero, its lowest nonzero grade as a $`U`$-module has weight $`h\ge3`$. Write $`[v]`$ for the action on this top. Let $`\kappa_j=\sum_i(e_i)_{3-j} e^i`$ use dual bases of **all** of $`B`$. Zhu's residue relation with denominator $`z^3`$ gives


```math
[\kappa_6+2\kappa_5+\kappa_4]=0 .
```


Indeed this sums $`\operatorname{Res}_z(1+z)^2z^{-3}Y(e_i,z)e^i`$, which lie in $`O(U)`$ by the higher-denominator circle relation. By skew symmetry and $`D=L(-1)`$,


```math
\kappa_5=\tfrac12D\kappa_4-\tfrac1{24}D^3\kappa_2 .
```


For $`n\ge1`$ and homogeneous $`b\in U`$, Zhu reduction gives


```math
[L(-n)b]=(-1)^n((n-1)h+\operatorname{wt} b)[b].
```


For $`n=1`$ use translation. For $`n=2`$ use $`\omega*b`$ and $`[\omega]=hI`$. The higher cases follow from the circle residues for $`\omega`$ giving $`[L(-n)b]+2[L(1-n)b]+[L(2-n)b]=0`$ for $`n\ge3`$.

By the vacuum projection already justified, Matsuo's specialization after (2.9) applies. With $`v_{r,s,\ldots}=L(-r)L(-s)\cdots\mathbf1`$, it gives


```math
\kappa_2=32814v_2,\qquad
 \kappa_4=8319v_4+2542v_{2,2},
```

```math
\kappa_6=3492v_6+1302v_{4,2}+\tfrac{1271}{2}v_{3,3}
            +124v_{2,2,2}.
```


In particular $`[\kappa_5]=-2[\kappa_4]+[\kappa_2]`$. The top relation reduces to


```math
(124h^3-434h^2+374h)I=0,
```


impossible for $`h\ge3`$. Hence $`U=V`$. No simplicity or rationality assumption on $`U`$ entered this calculation. It relies on the actual vacuum line in $`V`$. Applying the same argument to a putative graph subalgebra of $`V\oplus V'`$ would leave open the possibility of an extra weight-zero state.

## The span through weight four

Set $`d=\dim P=196883`$. Write $`P_h`$ for the full space of Virasoro primaries of weight $`h`$. Expanding $`J`$ and subtracting the descendants described above gives


```math
\dim P_3=21296876,\qquad
 \dim P_4=842609326,\qquad
 \dim P_5=19360062527.
```


In particular the weight-five subtraction is $`20245856256-2-3d-2\dim P_3-\dim P_4`$.

### Weight three

Identify $`a\wedge b`$ with $`v\mapsto(b,v)a-(a,v)b`$, using the metric $`-\operatorname{tr}(XY)/2`$ on skew endomorphisms. Define


```math
C(a\wedge b)=[L_a,L_b].
```


This kills $`\omega\wedge B`$ and takes values in $`\wedge^2P`$. It is self-adjoint since its matrix element on $`c\wedge d'`$ is $`(ac,bd')-(ad',bc)`$. Here $`d'`$ is a vector. The quartic trace formula gives $`C^2=282C`$, since its three product-pairing coefficients are $`166,-116,166`$ and all other terms cancel on skewing. Taking the trace in an orthonormal basis of $`B`$ gives


```math
\operatorname{tr}C
 =\tfrac12\left(\left\|\sum_i e_i^2\right\|^2-\sum_i\operatorname{tr}L_{e_i}^2\right)
 =\tfrac12(12\cdot32814^2-4620\dim B-5084\cdot12).
```


Squared norms always mean the complex bilinear form. Division by $`282`$ gives exactly $`\dim P_3`$.

For $`a,b\in P`$, $`a_0 b-\tfrac12 L(-1)(ab)`$ is primary by the Virasoro commutator and $`V_1=0`$. Its zero mode on $`B`$ equals $`C(a\wedge b)`$ by the mode commutator. Thus the displayed primaries span $`P_3`$ and the zero-mode map on $`P_3`$ is injective.

### Weight four

Use the product metric on symmetric tensors, identified with self-adjoint endomorphisms by $`a\otimes b\mapsto(v\mapsto (b,v)a)`$. Write $`a\odot b=(a\otimes b+b\otimes a)/2`$. Define


```math
T=\ker(\mu:\operatorname{Sym}^2P\longrightarrow B),\quad
 \mu(a\odot b)=ab,\qquad
 K(a\odot b)=\tfrac12(L_aL_b+L_bL_a)
```


with $`K`$ defined on $`\operatorname{Sym}^2 B`$. Since $`(ab,\omega)=2(a,b)`$, tensors in $`T`$ are also trace free. For $`X=\sum a\otimes b\in T`$, the state $`v_X=\sum a_{-1}b`$ is primary. For instance $`L(1)`$ gives $`3\sum a_0 b`$, zero by symmetry and the product condition. Higher modes follow directly. The adjoint of $`a_{-1}`$ is $`a_3`$. In commuting it past $`c_{-1}`$, retain the extra contraction $`c_{-1}a_3 b`$. Explicitly


```math
(a_{-1}b,c_{-1}e)=(ab,ce)-(ae,bc)+2(ac,be)
                +(a,c)(b,e)+(a,e)(b,c).
```


Thus the Gram operator on $`T`$ is $`K+2I`$.

Here are details of the spectrum calculation. Put $`u=\omega/\sqrt{12}`$, $`k=2/\sqrt{12}`$. Then $`L_u=kI`$. The orthogonal complement of $`T`$ in $`\operatorname{Sym}^2P`$ consists of $`I_P`$ and the compressed multiplications $`D_p=\operatorname{pr}_P L_p|_P`$ for $`p\in P`$. Indeed these span the image of the adjoint of $`\mu`$, and


```math
\operatorname{tr}D_p=0,\qquad
 \operatorname{tr}(D_pD_r)=(4620-2k^2)(p,r).
```


Thus $`T`$ is nondegenerate, of dimension $`d(d+1)/2-d-1`$.

The operator $`K`$ is self-adjoint by invariance of the product metric. It preserves $`T`$. In fact for $`X\in\operatorname{Sym}^2P`$ one has


```math
(KX)u=k\mu(X),\qquad
 \operatorname{tr}(KX)=4620\operatorname{tr}X,\qquad
 \operatorname{tr}(L_pKX)=900(p,\mu(X)),
```


by the first three trace identities. On $`T`$, symmetrizing the quartic trace on each pair gives


```math
K^2=50K+104 I .
```


The coefficients come from the two crossed product pairings with coefficient $`(166-116)/2`$ each and the two crossed metric pairings with coefficient $`52`$ each. Hence the eigenvalues are $`52,-2`$.

For reproducibility the trace on $`\operatorname{Sym}^2 B`$ is


```math
\tfrac12(12\cdot32814^2+4620\dim B+5084\cdot12)
```


by summing diagonal pairings as for $`C`$. Subtract the traces of the compressions to the following four perpendicular spaces.

| Space | Trace to subtract |
| --- | ---: |
| $`\mathbb C u\otimes u`$ | $`k^2`$ |
| $`u\odot P`$ | $`2k^2 d`$ |
| $`\mathbb C I_P`$ | $`4620-k^2`$ |
| $`D(P)`$ | $`(900-2k^2)d`$ |

The first two follow from $`L_u=kI`$. For $`I_P`$ subtract the $`u,u`$ entry from $`\operatorname{tr}(K I_P)`$. For $`D(P)`$ subtract the two off-diagonal blocks from $`\operatorname{tr}(L_pKX)`$, obtaining $`(D_p,KX)=(900-2k^2)(p,\mu(X))`$. This gives $`\operatorname{tr}_T K=6738184800`$. The $`52`$-eigenspace has dimension


```math
(\operatorname{tr}_T K+2\dim T)/54=842609326.
```


Its Gram form is nondegenerate, so its images fill $`P_4`$. This finishes the span calculation.

## Correlation functions

Identify the two Griess algebras by the given map. Use vacuum sphere functions of weight-two primaries $`a_i\in P`$ at finite coordinates $`z_i`$. They are rational by VOA locality and associativity, with poles only at coincidences. At infinity in any one coordinate the function is $`O(z_i^{-4})`$ by primarity. Insertions of $`\omega`$ or Virasoro descendants can always be treated by the ordinary sphere Ward identities. More explicitly a stress-tensor insertion is determined by its singular parts at the other points and its decay at infinity. Contour coefficients then insert its modes on existing states. Thus agreement for up to $`r`$ primary insertions implies agreement with arbitrary Virasoro descendants on those insertions or of the vacuum at additional points, counting only the original primary insertions.

Two- and three-point functions agree by form and product. More generally, at a first discrepancy of arity $`n`$, only simple pair poles can survive. Higher poles read the vacuum pairing, the absent weight one, and the Griess product, all already matched in the remaining shorter functions. Thus if $`H`$ is the difference and $`\Delta=\prod_{i<j}(z_i-z_j)`$, then $`N=\Delta H`$ is polynomial of degree at most $`n-5`$ in each coordinate. This settles $`n=4`$.

At $`n=5`$, $`N`$ is a constant in the coordinates and alternating in the labels. In the ordered expansion $`|z_1|>\cdots>|z_5|`$, the coefficient of $`z_1^{-4}z_2^{-3}z_3^{-2}z_4^{-1}z_5^0`$ in $`1/\Delta`$ is one. Read successively the leading power in each variable. Hence the difference of that coefficient, projected to alternating labels, is exactly $`N`$. But the alternating coefficient is Matsuo's (2.2), the alternating vacuum component of


```math
(a_1)_3(a_2)_2(a_3)_1(a_4)_0 a_5 .
```


The [sphere calculation](Sphere.md) gives this form with nonzero coefficient **26** in the fifth trace, with all other terms made from the Griess product and metric. This corrects the coefficient 52 printed in Corollary 4.1 of the arXiv version under its stated normalization. The [independent check](Review-reconstruction.md) distinguishes the two on an explicit Moonshine example. The coefficient 52 in the fourth trace is unchanged. The traces themselves agree by hypothesis. Thus $`N=0`$ at five.

Now let $`n\ge6`$ be a first discrepancy. Through weight four there is a canonical isometry of the two state spaces matching all expressions with at most two primary insertions and arbitrary Virasoro descendants. Indeed those expressions span, and their Gram pairings agree by four-point equality, including the Ward identities and the usual coordinate inversion for the adjoint. Nondegeneracy on each full weight space identifies their kernels as well.

Bring three points together, for example $`z_1=t+\epsilon x`$, $`z_2=t+\epsilon y`$, $`z_3=t`$, with $`x,y`$ generic. Factorization here is ordinary rational associativity. The coefficient in degree $`h-6`$ in $`\epsilon`$ inserts at $`t`$ the weight-$`h`$ part of the local triple product $`Y(a_1,x)Y(a_2,y)a_3`$, read first in an ordered region. For $`h\le4`$ this state agrees under the preceding isometry, because its pairing against every spanning test uses at most $`3+2=5`$ primary insertions. Its contribution with the remaining $`n-3`$ insertions also agrees, since resolving it in the span uses at most $`2+(n-3)<n`$. A product mode or descendant in this argument may be read by a further local expansion of the corresponding rational function. Thus $`H`$ has at worst a simple pole in every such triple collision.

The three colliding differences in $`\Delta`$ now imply that $`N`$ vanishes to order at least two on every triple diagonal. Indeed the terms of total degree below two in the two difference coordinates vanish for generic $`x,y`$, and hence identically. Restrict to $`z_1=z_2=t`$. Each remaining index $`j`$ requires divisibility by $`(t-z_j)^2`$. Their product has degree $`2(n-2)`$ in $`t`$ whereas the restricted numerator has degree at most $`2(n-5)`$. The restriction is therefore zero. Every pair is the same. This removes all poles of $`H`$, and decay gives $`H=0`$. The contradiction proves equality at all arities.

Finally send a word of modes of elements of $`B`$ on the vacuum to the corresponding word in the second theory. The Ward identities include the conformal vector, and invariant pairings of all such words agree by coefficient extraction and adjunction. Generation and nondegeneracy on both sides identify the spaces of relations. The resulting linear isomorphism preserves vacuum, conformal vector and all generator modes, hence all fields by iteration. Generation makes it unique.

## Consequence for recognition

For a single candidate every multiplication-preserving involution of the finite weight-two algebra lifts. If its trace is 276 the separate scalar criterion identifies the marked pair. If there is an elementary abelian subgroup of order eight in the finite algebra automorphism group, it acts faithfully on the VOA, and the rank argument supplies that trace. Establishing either finite algebra hypothesis universally would still require a new argument.

The model-target implication from an isomorphism to the particular Moonshine Griess algebra is already a theorem of [Dong, Griess and Lam](https://arxiv.org/pdf/math/0506321). Their argument uses the known frame. Here the claim compares arbitrary quiet theories and extends the **specified map** without using a frame. No assertion of bibliographic priority is intended.


## Optional strengthening

The same span holds through weight five. This improves triple regularity but the proof does not need it.

### Weight five

Use antisymmetric tensors in $`\ker C\cap\wedge^2P`$. Write $`\sum a\otimes b`$ for such a tensor, suppressing its index. Then $`\sum a_0b=0`$ by injectivity above, and skew symmetry gives $`\sum a_{-1}b=0`$ as well. Consequently $`\sum a_{-2}b`$ is primary by the Virasoro commutator. For the Gram calculation the adjoint of $`a_{-2}`$ is $`a_4`$. Commuting it past $`c_{-2}`$, and using $`(a_0c)_2|_B=[L_a,L_c]-L_{ac}`$, gives


```math
(a_{-2}b,c_{-2}e)=(ab,ce)-(ae,bc)+3(ac,be)+4(a,c)(b,e).
```


Upon skewing, the product pairings vanish on the kernel by the formula for the matrix elements of $`C`$. The remaining form is four times the tensor product metric. The kernel is nondegenerate since $`C`$ is self-adjoint with simple minimal roots. Its dimension is


```math
d(d-1)/2-\dim P_3=19360062527.
```


This proves the required span at five.
