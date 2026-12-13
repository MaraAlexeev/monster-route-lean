# The obstruction through powers six and seven

[Overview](../FirstGap.md) · [Collision criterion](Hyperelliptic.md#6-a-collision-criterion) · [First four powers](LowPowers.md) · [Transfer](GramReduction.md) · [Four fields](LeechProbes.md) · [Six fields](SixthOrder.md)

**13 December 2026 · AI-generated argument for human review**

This is a separate test for powers six and seven using [the first reduction](LowPowers.md). The [four-field argument](LeechProbes.md) also uses the spanning argument below.

At $w\le14$, $j\le5$, inequality (3) there excludes $n\ge3$. We need only four $G$'s. Define

$$
Z_t=(C_2)_{(7-t)} C_2 \quad (t=12,14).
$$

**Additional spanning assertion.** Through these weights and budgets it suffices to add to the one-pair span

$$
D A_0^b Z_t,\qquad t=12,14,\qquad b+\#A(D)\le j,\qquad(4)
$$

where $D$ is an ordered negative-mode monomial in $T,A$.

First take $j=0$. Modulo fewer $G$'s and negative diagonal Virasoro descendants of strictly lower outputs, the four-$G$ amplitude is an alternating polynomial of degree $w-6$ by the same pole argument. Simultaneous translation differentiates it to $T_{-1}$ of a lower output, which is zero here. Dividing out the Vandermonde leaves a translation-invariant symmetric polynomial of degree $w-12$. Degrees zero through two have dimensions $1,0,1$ respectively (subtract the mean of the four variables). Thus we can have only one new vector each at weights twelve and fourteen. By (1) each $Z_t$ is a four-$G$ expression allowing free diagonal modes. Its nonzero projection to unequal primary weights of total weight $t$, verified below, proves it is a generator. Indeed fewer $G$'s involve only matched primary weights, and negative descendants have zero projection to total primary weight $t$.

Now apply (2) with the $j$ additional $A$ fields. Enlarge the quotient by **negative** $T,A$ descendants of outputs of strictly smaller weight, charging each negative $A$ to the budget. For each single $x_l$ move its $A$ outside and expand toward infinity. Its mixed factors have leading power $x_l^2$, up to a scalar. The powers from its mode are $x_l^{-m-2}$. Every positive power of $x_l$ in the product therefore uses $m<0$, a negative descendant removed by the quotient. Thus (2), already polynomial, is independent of all $x_l$. In the constant coefficient at each outer variable only $A_0$ survives. Taking all such constant coefficients successively yields, up to a nonzero scalar, $A_0^j$ on the four-$G$ function with no $A$ fields. Terms with outer zero modes and inner negative modes are still negative descendants since commuting $A_0$ past a negative mode preserves its index and respects the budget. The pure $A,A$ poles used in proving polynomiality have already been removed by induction on $j$. This proves (4), by induction first on the budget and then output weight. Commuting $A_0$ through one-pair expressions keeps them in the one-pair span with the adjusted budget.

## Detecting the new generators

For $t=12$ use splits $(p,q)=(0,12),(2,10),(3,9),(4,8),(5,7)$. For $t=14$ take $p=2,3,4,5,6$ and $q=14-p$. Each projection of $Z_t$ to the corresponding primary pair is nonzero. Here is the exact test [split_test.py](split_test.py), using the four-point formula of [the sphere calculation](Sphere.md).

Write $H$ for the weight-two primary space, $d=196883$, and $M_r(a,b)=a_{(3-r)} b$ for $a,b\in H$. Let $K_r$ be the Gram tensor of its projection to primary weight $r$, taking the vacuum at $r=0$. The desired squared norm is $\langle K_p,K_q\rangle$ by contracting the two metric tensors in $Z_t$. In this contraction we may restrict both weight-two inputs to $H$, since $q>2$ and any stress input produces only descendants of weight-two or vacuum vectors in that slot. This includes stress as the second input by skew symmetry. No positive form is assumed. A nonzero contraction is sufficient.

For entries ordered $(a,b,c,d')$, use the three pairing tensors of shapes $ab|cd',ac|bd',ad'|bc$, then the three tensors of the same shapes using inner products of **full** weight-two products. The raw Gram tensor for $M_r$ has coordinates

$$
(\mathbf1_{r=0},\ \mathbf1_{r\ge4}\binom{r-1}{3},\ \mathbf1_{r=4},
 \ \mathbf1_{r\ge2},\ \max(0,r-2),\ -\mathbf1_{r\ge3}).
$$

Indeed evaluate at $a(x), b(0), c(1),d'(\infty)$ and take $x^{r-4}$, using weight-two adjointness. The last three rational functions are $x^{-2}/(1-x),x^{-1}/(1-x)^2,-x^{-1}/(1-x)$.

For each $h<r$ subtract $v^t G^{-1} v\, K_h$, where $G$ is the Virasoro Gram matrix at level $r-h$ and highest weight $h$, omitting parts one only for $h=0$. The coefficient $v_s$ for each basis word $s$ is obtained by applying its adjoint to $M_r$, then projecting to primaries. Use $L_i M_r=(r+i-2)M_{r-i}$ for $i>0$ since the inputs are primary. This gives the exact primary projection recursively.

For completeness, set $u=1/3$ and $l=13858/3$. The tensor contractions, with the second and third columns referring to equal and unequal shapes, are

| Kinds | Same | Different |
|---|---:|---:|
| pairing, pairing | $d^2$ | $d$ |
| pairing, product | $d^2u$ | $d(l+u)$ |
| product, product | $d^2u^2+dl^2$ | $du^2+2dlu+899dl$ |

To verify these, split a full product tensor into the primary product tensor and $u$ times the corresponding pairing. Primary multiplication is traceless, and its second and third trace constants are $l,899$ by subtracting the stress contributions from $4620,900$. The crossed contraction of two primary product tensors is the contraction of a primary cubic with its triple multiplication trace, yielding $899dl$. All other entries follow by the single and double traces.

The script uses $1000000007$ as modulus and checks each pivot is invertible. Since it reduces rational expressions modulo this prime, a nonzero result certifies the rational result is nonzero. For the displayed splits in order the residues are

* Weight twelve gives $942257967,103775355,193535120,255583400,835653677$.
* Weight fourteen gives $88082383,877621959,571716283,860311625,630072224$.

## Excluding cancellation

In a putative expression for a vacuum-pair descendant remove generators of largest total primary weight first. At $t=14$ project to each of the unequal pairs above, including the reversed pairs, and to their entire descendant modules. Only (4) with this $t$ contributes. Each ordered negative-mode word on the nonzero projected tensor is independent by PBW, as both highest weights are positive. On the primary projection $A_0^b$ contributes exactly $(p-q)^b$. For each monomial the resulting polynomial of degree at most five has ten distinct roots, so all coefficients vanish. At $t=12$ repeat using only $p=2,3,4,5$ and the reversals. Eight distinct roots still suffice, and no vacuum PBW relation intervenes. This removes every term of (4), including any unexamined lower components of these terms.

Finally apply the one-pair argument of [the first reduction](LowPowers.md) up through $k=7$ (the primary multiplicities at 6 and 7 are $312092484374$ and $3898575000125$ by the same subtraction). Thus $A^s\notin E_{s-1}$ also at $s=6,7$.

**First additional issue.** At $s=8$ the translation-invariant symmetric polynomials in four coordinates include one of degree three and two of degree four. The single generator per weight used here no longer suffices without an argument about their images. At $s=9$ one must allow six $G$ fields as well.
