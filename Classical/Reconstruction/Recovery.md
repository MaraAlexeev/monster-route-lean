# How the missing products are determined

*AI-generated mathematical draft for independent review · 14 December 2026*

Imagine erasing the action of nearly half the states of the Griess algebra. Can the remaining data tell us how to put the products back? We give two reconstructions. The first starts with the entire part inherited from the Leech lattice. The second retains only 300 coordinate states and how they act on 98,280 unnamed lines. In the second problem even the angles between the underlying directions are missing.

The proposed conclusions concern **real positive multiplication tables**. They are conditional on the retained data. The separate [coordinate argument](Coordinates.md) recovers the lines from the 300-dimensional algebra alone. The [extension argument](Completion.md) reduces the existence question further to a small symmetric matrix subalgebra. Neither reconstruction assumes that the unknown table is a vertex algebra or carries any nonidentity symmetry.

## Statement and conventions

Let $`B`$ be a commutative real algebra of dimension $`196884`$ with positive inner product, symmetric cubic $`f(a,b,c)=(ab,c)`$, and a vector $`\omega`$ of squared length 12 acting by $`2I`$. Write $`L_a b=ab`$. On $`P=\omega^\perp`$ put $`x*y=\operatorname{proj}_P(xy)`$ and $`F_xy=x*y`$. Use the mixed primary trace identities through degree four in [the equation list](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/Local-algebra-next.md#the-equations-on-the-traceless-space). Step 2 also uses the listed degree-five identity when an input repeats. We take that identity explicitly in this chapter. [The preliminary lemmas](Foundations.md) explain how it follows from the four shorter laws.

The coordinate algebra $`J`$ consists of the symmetric matrices on $`E=\mathbb R^{24}`$, with product $`DH+HD`$, pairing $`\operatorname{tr}(DH)/2`$ and identity matrix corresponding to $`\omega`$. For any nonzero coordinate vector write $`P_x=xx^t/(x^tx)`$. Thus $`P_u=uu^t`$ for a unit vector and $`P_x=xx^t/4`$ for a lattice vector of squared length four, called norm four below. The distinguishing feature of an ordinary line is the rule

```math
L_D v=2(u^tDu)v \quad(D\in J),\qquad v\in J^\perp,\quad \|v\|=\|u\|=1. \tag{1}
```

1. **With the even subalgebra marked.** Suppose $`B`$ contains an isometric copy $`A`$ of the standard even Leech weight-two subalgebra, containing $`\omega`$ and marked by an isomorphism respecting $`\omega`$. The marking extends to an isometric algebra isomorphism onto the real Griess algebra. Precisely two such extensions exist, differing by the sign on $`M=A^\perp`$.
2. **With the line actions retained.** Suppose $`B`$ contains the specified $`J`$ and 98,280 mutually orthogonal lines satisfying (1). Their $`u`$'s, up to sign, can be read from their eigenvalues. No geometry of the $`u`$'s is prescribed, even distinctness. Then $`B`$ is isometrically isomorphic to the real Griess algebra. The isomorphism matches $`J`$ by an orthogonal coordinate change and the lines by the resulting correspondence, with choices of signs on their vectors.

The [classical group theorem of Höhn–Seysen, Theorem 5.7](https://arxiv.org/pdf/2508.01037#page=25), then identifies the group as the Monster. We use this external theorem after complexification. Here is why it also gives the real group. Every complex algebra automorphism fixes $`\omega`$ and preserves the trace-zero primary space by the first trace. It preserves the complex bilinear form there by the second trace. In a real orthonormal basis $`g^*=\overline g^{-1}`$ is therefore also an automorphism. The positive Hermitian automorphism $`gg^*`$ has finite order by the theorem, so is the identity. Thus $`g`$ is both unitary and orthogonal and has real entries. The constructions below produce actual symmetries before this identification. All products here have the weight-two normalization, in which the algebra unit is $`\omega/2`$.

### Trace rules used

For clarity, the primary identities through four read

```math
\begin{aligned}
\operatorname{tr}F_a&=0,\\
\operatorname{tr}F_a F_b&=(13858/3)(a,b),\\
\operatorname{tr}F_a F_b F_c&=899 f(a,b,c),\\
\operatorname{tr}F_a F_b F_c F_d
&=\tfrac{496}3[(a*b,c*d)+(a*d,b*c)]-116(a*c,b*d)\\
&\quad+\tfrac{965}9[(a,b)(c,d)+(a,d)(b,c)]+\tfrac{40}3(a,c)(b,d).
\end{aligned}
```

For Step 2 let $`g_{ij}=(x_i,x_j)`$, $`f_{ijk}=f(x_i,x_j,x_k)`$ and $`[ij|k|lm]=((x_i*x_j)*x_k,x_l*x_m)`$ on $`P`$. For five inputs with any two equal we additionally assume

```math
\operatorname{tr}(F_{x_1}F_{x_2}F_{x_3}F_{x_4}F_{x_5})
=\sum_{\mathrm{cyc}}\left(\tfrac{89}{3}[12|3|45]+4[14|3|25]-22[15|3|24]
+\tfrac{185}{9}g_{12}f_{345}+\tfrac{10}{3}g_{13}f_{245}\right).
```

In the splitting $`\mathbb R\omega\oplus P`$, with unit vector $`\omega/\sqrt{12}`$, a primary $`a`$ has off-diagonal column $`a/\sqrt3`$, top entry zero and lower block $`F_a`$. Thus on primary inputs

```math
\operatorname{tr}L_a^2=4620\|a\|^2,\qquad
\operatorname{tr}L_a L_b L_c=900 f(a,b,c). \tag{2}
```

More generally the full traces of words of length at most four on a marked subalgebra containing $`\omega`$ are determined by its metric and multiplication. Expand each factor along $`\omega`$ and use the block description. A term visiting the scalar line reduces to a pairing of products in the subalgebra. The primary term is given above. For the reference table see [Matsuo, Corollary 4.1](https://arxiv.org/pdf/math/0007169#page=16).

We use three finite-dimensional consequences proved in [SharpSign, §§2–5](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md). These are project arguments to review along with this proof.

* If $`p^2=2p`$ and $`pv=0`$, then $`[L_p,L_v]=0`$ by equality in Norton's inequality. In particular the energy operators of mutually annihilating such elements commute.
* $`f(w,w,w)\le4`$ on the unit sphere.
* If $`e^2=2e`$ and $`\|e\|^2=1/4`$, its multiplication has spectrum in $`\{2,0,1/2,1/16\}`$, its 2-space is its own line, and the sign negating precisely the $`1/16`$-space preserves all products. Call such $`e`$ an axis.

Only the last two consequences use the fifth identity here. We use neither a general fusion rule nor a classification of possible actions on an unknown complement.

## 1. Keep the even Leech subalgebra

### 1.1. The sign comes from a norm count

For any metric subalgebra $`A`$ of dimension 98,580 containing $`\omega`$, put $`M=A^\perp`$. Let $`X,Y,Z`$ be the sums of squared cubic coefficients on ordered orthonormal basis triples of types $`AAA,AMM,MMM`$, respectively. In $`Y`$ the first position is fixed. Closure kills $`AAM`$ and invariance gives $`AM\subseteq M`$. Sum the first formula in (2) over an adapted orthonormal basis. The contribution of $`\omega/\sqrt{12}`$ is $`196884/3`$. Thus

```math
X+Y=4620\cdot98579+196884/3,\quad
2Y+Z=4620\cdot98304,\quad
Z=2(X-228418368). \tag{3}
```

In the reference algebra the defining parity gives $`Z=0`$. Its even subalgebra therefore has $`X=228418368`$. A copy of this metric subalgebra has the same $`X`$. Positivity now gives $`MMM=0`$ coefficient by coefficient. The map $`+I_A\oplus(-I_M)`$ is an automorphism. The same test works for **any** such subalgebra with this value of $`X`$.

It remains to determine $`D_a=L_a|_M`$ for $`a\in A`$. These operators determine $`mn`$ completely since $`mn\in A`$ and $`(mn,a)=(D_a m,n)`$. By subtracting the known trace on $`A`$ from each full trace, the traces of all words of length at most four in $`D_a`$ agree with the reference. Consequently **every matrix relation of degree at most two** in these operators transfers from the reference. Expand the squared Hilbert–Schmidt norm of the difference, using symmetry of the generators and the fixed dimension for constant terms.

### 1.2. Recover the coordinate action

The standard reference has $`A=J\oplus\bigoplus_x\mathbb R v_x`$ where $`x`$ runs over the 98,280 shortest Leech lines, $`v_x`$ is unit, and (1) holds with $`u=x/2`$. Its complement has the form $`E\otimes S`$ with $`\dim S=4096`$ and

```math
D_H=\left(\frac{\operatorname{tr}H}{16}I+\frac H2\right)\otimes I_S,\qquad
D_{v_x}=c_x (I-8P_x)\otimes G_x. \tag{4}
```

Here $`G_x`$ is a symmetric orthogonal involution on $`S`$, with $`G_xG_y=(-1)^{(x,y)}G_yG_x`$. The matrix labels multiply up to sign by addition modulo $`2\Lambda`$. The nonzero $`c_x`$ can absorb line signs. The reference facts are recorded in [MixedRigidity, §1](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/MixedRigidity.md#1-exactly-what-is-supplied), with [Seysen, §§5, 9–10](https://arxiv.org/pdf/2002.10921#page=33). The [single oscillator calculation](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/HairFiniteGenus.md) uses half our coordinate matrix normalization. Step 2 below recovers (4), including $`|c_x|=1/(8\sqrt2)`$, from the line data.

On the unknown $`M`$ set $`U_H=2D_H-(\operatorname{tr}H)I/8`$. The relations $`U_I=I`$ and $`U_H^2=U_{H^2}`$ transfer, with $`H^2`$ the ordinary matrix square. Here is the elementary representation argument we will use twice. Polarization gives the symmetrized products. The diagonal units act as projections $`Q_i`$ summing to $`I`$ and mutually orthogonal, since on $`\operatorname{im}Q_i`$ the squared lengths of all other projections sum to zero. The image $`T_{ij}`$ of $`E_{ij}+E_{ji}`$ squares to $`Q_i+Q_j`$ and satisfies $`Q_iT_{ij}+T_{ij}Q_i=T_{ij}`$. It vanishes on the other summands and exchanges these two isometrically. For distinct $`i,j,k`$,

```math
T_{ij}T_{jk}+T_{jk}T_{ij}=T_{ik}.
```

On the $`k`$-th summand only the first product acts. Identify all summands with the first using these exchanges. In these identifications every exchange is the identity between its two copies, proving $`U_H=H\otimes I_S`$, with $`\dim S=98304/24=4096`$.

### 1.3. Recover each line matrix and its commutation law

Temporarily divide $`D_{v_x}`$ by the same $`c_x`$ as in the reference and call the result $`R_x`$. It commutes with $`U_H`$ for every symmetric $`H`$ preserving $`\mathbb R x`$, by quadratic transfer. Using diagonal projections and exchanges within $`x^\perp`$ gives

```math
R_x=P_x\otimes B_x+(I-P_x)\otimes C_x
```

with symmetric $`B_x,C_x`$. The relation $`R_x^2=I+48U_{P_x}`$ transfers and gives $`B_x^2=49I`$, $`C_x^2=I`$. Let $`H`$ interchange $`x/2`$ and a perpendicular unit direction and vanish elsewhere. The transferred trace $`\operatorname{tr}(R_x U_H R_x U_H)`$ equals $`2\operatorname{tr}(B_x C_x)=-14\cdot4096`$. Thus $`\|B_x+7C_x\|_{\mathrm{HS}}^2=0`$. We have (4) with $`C_x`$ in place of $`G_x`$.

Write $`H_x=I-8P_x`$. For distinct lines the trace of $`H_x H_y H_x H_y`$ is $`120,24,-72`$ when $`|(x,y)|=0,1,2`$, respectively. On their two-plane $`H_xH_y`$ has determinant 49 and trace $`-14+4(x,y)^2`$, and it is the identity on the other 22 coordinates. Thus the trace of its square is $`22+(-14+4(x,y)^2)^2-98`$, always nonzero. Comparing $`\operatorname{tr}(R_xR_yR_xR_y)`$ gives

```math
\operatorname{tr}(C_x C_y C_x C_y)=4096(-1)^{(x,y)}.
```

An orthogonal matrix with extremal trace is $`I`$ or $`-I`$ accordingly, by its squared distance to that matrix. This proves the signed commutation law.

### 1.4. One simultaneous identification

The shortest vectors span $`\Lambda/2\Lambda`$ over $`\mathbb F_2`$. One direct proof that they generate the lattice is given in §2.4 below. The mod-two inner product is alternating and nonsingular by evenness and unimodularity. Choose a basis from the shortest vectors. The $`2^{24}`$ ordered monomials in the corresponding 24 involutions have distinct characters under conjugation by those involutions. Indeed a nonzero difference of binary labels pairs oddly with some basis vector. The monomials are orthogonal in the Hilbert–Schmidt metric and their number is $`4096^2`$. They form a basis of the full real matrix algebra.

The map sending the chosen monomials to their reference counterparts preserves products and transposes, as the squares and commutation laws coincide. It is orthogonal conjugation on the underlying spaces. To see this, transport matrix units. The diagonal units become mutually orthogonal nonzero projections summing to the identity, hence of rank one. Transport a unit vector from the first range by the images of the first column of units to get the required orthonormal basis. After this single change of coordinates every $`C_x`$ is $`\epsilon_x G_x`$, $`\epsilon_x=\pm1`$, since the common conjugation eigenspace has dimension one.

For a triangle of shortest lines choose representatives $`x+y+z=0`$. Then $`\operatorname{tr}(H_x H_y H_z)=112`$ by expansion, and $`G_xG_yG_z=\pm I`$. The third trace on $`M`$ therefore gives $`\epsilon_x\epsilon_y\epsilon_z=1`$. We next absorb these signs without changing any vector in $`A`$.

### 1.5. Fix the marking pointwise

Here is the binary detail. Write $`\epsilon_x=(-1)^{b_x}`$. The space of assignments $`b`$ adding to zero on all triangles has dimension at most 24. Use the [ordinary Golay coordinates of the Leech lattice, Wilson §5.3](https://webspace.maths.qmul.ac.uk/r.a.wilson/simplegroups_files/notes5.pdf#page=11). Before division by $`\sqrt8`$ the shortest lines are pairs $`(4,\pm4)`$ on two positions, signed octads $`(\pm2)^8`$ with an even number of minus signs, and $`(-3,1^{23})`$ with one marked position and signs from the binary Golay code $`\mathcal C`$. Opposite vectors give the same line.

* On $`(4,-4)_{ij}`$ the labels are $`d_i+d_j`$ by triangles on three positions, obtained by fixing a base position. Those on $`(4,4)_{ij}`$ are $`d_i+d_j+k`$ for one bit $`k`$, since subtracting two such pairs sharing a position gives a difference pair. Flip all eight signs of an octad in four disjoint pairs. Each difference is a pair line. Starting with the all-positive octad gives $`\sum_{i\in O}d_i+4k=0`$. Thus $`d\in\mathcal C`$ by self-duality and the span of the octads. Together with $`k`$ there are at most 12 bits, since complementing $`d`$ changes nothing.
* In the kernel of this restriction each octad label $`g_O`$ is independent of signs, by flipping two at a time. For a fixed sign pattern $`w\in\mathcal C`$ the odd line has label $`t_w`$ independent of its marked position, since differencing two marked positions gives a pair line. Mark a position outside $`O`$ and compare patterns $`w,w+O`$. Their difference is a signed octad, with even parity by self-duality. Thus $`t_{w+O}+t_w=g_O`$. Since octads span, the function $`t`$ is affine on $`\mathcal C/\langle\mathbf1\rangle`$ and determines every $`g_O`$. This gives at most 12 more bits.

For the span assertion, the octads form the Steiner system on five positions. A weight-12 word has an octad meeting it in at least five positions, hence six by self-duality and the minimum distance eight. Subtracting that octad gives another octad. The all-ones word is the sum of all octads, since 253 pass through each position. This covers the remaining weights by complementation. These code properties also follow by puncturing the doubly even self-dual $`[24,12,8]`$ code, as in [FollowTheTurn](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/FollowTheTurn.md).

Conversely, all 24 bits of lattice characters $`b_x=(w,x)\bmod 2`$ occur by generation and unimodularity. Thus every remaining sign has this form. Conjugation by the corresponding reference monomial on $`S`$ removes all signs while fixing $`A`$ pointwise. The resulting identification intertwines every $`D_a`$ and thus all products by §1.1. Any further orthogonal identification fixing $`A`$ commutes with all coordinate matrices and hence acts by $`I_E\otimes T`$. It commutes with the full monomial basis, so $`T=\pm I`$. Both choices work. This proves Step 1.

## 2. Keep only the coordinate algebra and its ordinary line actions

Let $`V`$ be the orthogonal sum of the 98,280 supplied lines, and set $`A=J\oplus V`$, $`M=A^\perp`$. These three spaces $`J,V,M`$ are invariant under $`L_D`$ for $`D\in J`$, by symmetry. **Closure of $`A`$ is still to be proved.**

### 2.1. The 98,304 other dimensions

Use a variable coordinate projection $`p=tt^t`$, $`\|t\|=1`$. The first four full power traces of $`L_p`$ are independent of $`t`$. For verification put $`a=11/6`$, $`n=23/48`$, $`s=1/12`$ and $`X=F_{p-\omega/24}`$. Then the primary traces $`T_j=\operatorname{tr}X^j`$ for $`0\le j\le 4`$ are

```math
196883,\quad 0,\quad (13858/3)n,\quad 899an,\quad
(644/3)a^2 n+(2050/9)n^2.
```

Indeed the primary part squares under $`*`$ to $`a`$ times itself. On the plane of $`p,\omega-p`$, $`L_p`$ has eigenvalues 2 and 0. On the complement it is $`X+sI`$, omitting the primary line with eigenvalue $`a+s`$. Consequently $`\operatorname{tr} L_p^k=2^k+\sum_{j=0}^k\binom{k}{j}s^{k-j}T_j-(a+s)^k`$ for $`k>0`$.

For the following bookkeeping let $`B_k`$ denote the trace left **after provisionally subtracting** the proposed complementary spectrum $`9/16`$ on 4,096 dimensions and $`1/16`$ on $`23\cdot4096`$. The $`J`$ contribution $`2^k+23`$ is known.

| $`k`$ | $`\operatorname{tr} L_p^k`$ | $`B_k=\operatorname{tr} L_p^k-(2^k+23)-4096[(9/16)^k+23(1/16)^k]`$ | $`B_k/98280`$ |
|---|---:|---:|---:|
| 1 | 16407 | 8190 | $`1/12`$ |
| 2 | 3581 | 1890 | $`1/52`$ |
| 3 | 1458 | 675 | $`5/728`$ |
| 4 | $`1531/2`$ | 315 | $`1/312`$ |

The last column equals the spherical mean of $`[2(t,u)^2]^k`$ for **any** unit $`u`$. The mean is $`2^k(2k-1)!!/[24\cdot26\cdots(24+2k-2)]`$, by taking moments of one Gaussian coordinate and dividing by the even radial moment.

On $`M`$ use the nonnegative polynomial $`q(h)=(h-1/16)^2(h-9/16)^2`$. By the table and (1), the spherical average over $`t`$ of $`\operatorname{tr}_M q(L_p)`$ is zero. Indeed subtracting the actual average over $`V`$ leaves precisely the provisional spectrum for this polynomial, including the correct dimension at degree zero. Continuity and positivity force $`q(L_p)|_M=0`$ for **every** $`p`$. Thus $`U_p=2L_p|_M-I/8`$ is a projection. In any orthonormal coordinate frame these projections sum to $`I`$, hence are mutually perpendicular. Spectral decomposition of any symmetric $`H`$ now gives $`U_H^2=U_{H^2}`$ with $`U_H=2L_H|_M-(\operatorname{tr}H)I/8`$. Section 1.2 recovers $`M=E\otimes S`$ and the first formula in (4). In particular the proposed spectrum is exact at every $`p`$, and $`B_k`$ is the actual trace on $`V`$ for each $`t`$.

### 2.2. Every ordinary line splits a coordinate into two axes

For a supplied unit $`v`$ at the direction $`u`$, let $`p=P_u`$. Then $`pv=2v`$, so $`(\omega-p)v=0`$. Norton equality gives $`[L_p,L_v]=0`$, and $`v^2`$ is in the 2-space of $`p`$. On $`J`$ this space is $`\mathbb Rp`$ and on $`M`$ it is zero. The remaining part $`V_u`$ consists of the supplied lines at this same unoriented direction. Projection onto $`J`$ gives $`4p`$ because $`(v^2,D)=2(u^tDu)`$.

In fact for **every** unit $`w\in V_u`$, the two unit vectors $`p\pm w/\sqrt2`$ have cubic values $`4\pm f(w,w,w)/(2\sqrt2)`$. The bound of four forces $`f(w,w,w)=0`$. Polarization kills the entire cubic on $`V_u`$. Thus $`w^2=4p`$, and

```math
e^\pm=\tfrac12 p\pm\tfrac{1}{2\sqrt2}w
```

are axes with zero product. Their operators commute. The only simultaneous energies summing to 2 are $`(2,0)`$ and $`(0,2)`$, each with a one-dimensional top line. Hence $`\dim V_u=1`$. This proves distinctness even if the input list had allowed repetitions.

### 2.3. Which lines can multiply?

Choose any rank-one coordinate projection $`p'=tt^t`$ with $`t\perp u`$. Then $`p'v=0`$, so $`L_v`$ commutes with $`L_{p'}`$. As $`t`$ varies on the perpendicular unit sphere, a different supplied direction $`w`$ has energy $`2(t,w)^2`$. It can avoid both $`1/16`$ and $`9/16`$ simultaneously with every other supplied direction. Each forbidden equality cuts out a proper closed set of empty interior, and there are finitely many. On $`J`$ the energies are $`0,1,2`$. For such a $`t`$ the sum of the two exceptional eigenspaces is exactly $`M`$. Thus $`L_v`$ preserves $`M`$ and $`A`$, proving closure of $`A`$.

A nonzero cubic on three distinct ordinary lines at directions $`u,w,z`$ requires $`(t,w)^2=(t,z)^2`$ for every $`t\perp u`$, by the same commutation. The two projections to $`u^\perp`$ are equal up to sign, since their rank-one matrices agree. The directions lie in a common plane and, after orienting $`w,z`$, their difference is parallel to $`u`$. Its length is nonzero. The same argument holds cyclically.

For a precise angle check let $`\alpha,\beta,\gamma`$ be their angles modulo $`\pi`$ in this plane. Equal squared projections say $`\beta+\gamma=2\alpha\pmod\pi`$ since the lines are distinct. Cycling gives $`3(\alpha-\beta)=0\pmod\pi`$, and similarly for the other differences. Thus all three absolute inner products are $`1/2`$. The third line is uniquely determined by the first two. Repeated line coefficients have already vanished since $`v^2=4p`$.

If two distinct lines have zero product, the two axis operators for the first act equally on the second. Their sum has energy $`h=2(u,w)^2`$ there. The axis spectrum permits only $`0,1/8,1`$ for $`h`$ in this case. If the product is nonzero it has no component in $`J`$ by (1) and orthogonality. By the previous paragraph $`h=1/2`$. To dispose of $`h=1`$ take the trace on $`V`$ of

```math
h(h-1/8)(h-1/2)(h-2).
```

The four $`B_k`$ give zero. At all allowed values, including 2 on the original line, only $`h=1`$ contributes, with negative value. Thus it never occurs.

Whenever $`h=1/2`$ the product must be nonzero. The two axis energies on this space are $`0,1/2`$ in one order or the other, so $`L_v=\sqrt2(L_{e^+}-L_{e^-})`$ has square $`I/2`$ there. This fixes the magnitude of the unique cubic coefficient at $`1/\sqrt2`$. Its sign is still unknown.

### 2.4. The directions reconstruct the lattice

Put $`x=2u`$ for each direction, choosing either orientation. These 98,280 vectors have squared length four and distinct ones have absolute inner products $`0,1,2`$. Their integral span $`\Lambda`$ has even integral Gram form and full rank by $`B_1`$. It is discrete since it lies in the dual of the span over $`\mathbb Z`$ of any 24 independent ones. For $`w\in E`$ of squared length $`r`$, the averages over this list of $`(w,x)^2,(w,x)^4,(w,x)^6`$ are

```math
r/6,\qquad r^2/13,\qquad 5r^3/91.
```

These follow by multiplying the last column in §2.1 by $`(2r)^k`$.

No nonzero vector of the dual lattice can pair with every listed $`x`$ by integers of magnitude at most two. Otherwise summing $`t^2(t^2-1)(t^2-4)=0`$ on those pairings and dividing by $`r`$ gives

```math
15r^2-105r+182=0.
```

The discriminant is 105, whereas squared lengths in the dual are rational by inversion of the integral Gram matrix. A shortest representative in any nonzero coset of $`\Lambda^*/\Lambda`$ would have exactly the forbidden bound by comparison with $`w\pm x`$. Thus $`\Lambda`$ is unimodular. A norm-two vector would also have that bound by Cauchy–Schwarz and integrality. Any extra norm-four line would have it by the minimum applied to $`w\pm x`$. This proves absence of roots and completeness of the list.

By [Conway's characterization of the Leech lattice](https://doi.org/10.1007/BF01389796), this is the Leech lattice. An independent identification using the spherical code is in [the shell review](ShellReview.md). In particular the recovered shortest vectors generate it. For any fixed shortest $`x`$ the counts of lines $`y`$ at $`|(x,y)|=0,1,2,4`$ are

```math
46575,\qquad 47104,\qquad 4600,\qquad 1.
```

Use the total and the second and fourth pairing moments at $`r=4`$, with the last entry already known. The 4,600 neighbors of $`x`$ at absolute pairing two give 4,600 ordered pairs $`(y,z)`$ completing a triangle with $`x`$, since the third line exists and is unique by §2.3.

We can now count the entire squared cubic on $`A`$ without knowing a single triangle sign. On $`J`$, diagonalizing $`H`$ gives $`\operatorname{tr}_J L_H^2=26\operatorname{tr}H^2+(\operatorname{tr}H)^2`$ by summing $`(\lambda_i+\lambda_j)^2`$ over $`i\le j`$. Summed over an orthonormal basis of $`J`$ this is $`26\cdot600+48=15648`$. The $`JVV`$ terms have three placements and each line contributes $`\|4P_x\|^2=8`$ per placement. The $`VVV`$ terms have 4,600 ordered pairs per first line and squared size $`1/2`$. Thus

```math
X=15648+3\cdot98280\cdot8+98280\cdot4600/2=228418368.
```

Equation (3) gives $`MMM=0`$ and the involution fixing $`A`$ and negating $`M`$. The only entries still undetermined within $`A`$ are the signs on the triangles.

### 2.5. How inner products determine commutation signs

Write $`v_x`$ for the chosen unit line state. Let $`\tau_x`$ be the sign of the axis $`e^+`$ in §2.2. On $`J`$ it is the identity because the $`P_x`$ energies $`0,1,2`$ cannot include a summand $`1/16`$ among the two axis energies. On ordinary lines the energy $`1/8`$ requires two $`1/16`$ summands. The other allowed energies have none. Hence $`\tau_x v_y=(-1)^{(x,y)}v_y`$. These statements use the simultaneous eigenspaces of the two axes, so they do not require a separate invariance assumption for each line under an individual axis operator.

Since $`\tau_x`$ fixes $`J`$, on $`M`$ it commutes with all $`H\otimes I_S`$. It acts there by $`-I_E\otimes G_x`$ for a symmetric orthogonal involution $`G_x`$, by the same elementary matrix units as in §1.2. At $`P_x`$ energy $`1/16`$ the two axis energies are $`0,1/16`$ in some order. At $`9/16`$ they are $`1/2,1/16`$. The sign specifies which is assigned to $`e^+`$. Taking their difference gives

```math
D_x:=L_{v_x}|_M=\frac{1}{8\sqrt2}H_x\otimes G_x,\qquad H_x=I-8P_x.
```

Conjugate $`D_y`$ by $`\tau_x`$ and use its action on $`v_y`$. This proves $`G_xG_y=(-1)^{(x,y)}G_yG_x`$. Section 1.4 now identifies all $`G_x`$ with their reference counterparts under one orthogonal conjugation and individual changes of sign. Changing the orientation of the **state** $`v_x`$ changes $`G_x`$ to its negative. We may therefore match every $`D_x`$ with the reference. The signs of the products within $`A`$ still require proof.

### 2.6. One signed equation fixes all the remaining products

Take $`m,n\in M`$. In $`A\oplus M`$ the matrix $`L_m`$ has only off-diagonal blocks, with lower block mapping $`a`$ to $`D_a m`$ for $`D_a=L_a|_M`$. Apply (2) to $`v_x,m,n`$. Expanding the two diagonal blocks of the trace, with $`a,b`$ ranging over an orthonormal basis of $`A`$, gives the operator identity

```math
900 D_x=\sum_{a,b} f(v_x,a,b)D_aD_b+\sum_a D_aD_xD_a. \tag{5}
```

For example the first trace contributes $`\sum_{a,b} f(v_x,a,b)(D_a m,D_b n)`$ and the second gives $`\sum_a(D_a n,D_xD_a m)`$. This identity keeps the signs of individual products.

Pair (5) with $`D_x`$ by matrix trace. Here $`\operatorname{tr}H_x=16`$, $`\operatorname{tr}H_x^2=72`$ and $`\operatorname{tr}D_x^2=2304`$. We calculate all contributions except the first sum on two ordinary lines.

* In the first sum the terms meeting $`J`$ give $`2\operatorname{tr}(D_x^2D_{4P_x})=7424`$, since $`D_{4P_x}=(I/4+2P_x)\otimes I`$ and $`2\cdot32(72/4+2\cdot49)=7424`$.
* For the second sum over $`J`$, put $`d_H=(\operatorname{tr}H)I/16+H/2`$. With $`H`$ running over an orthonormal basis for $`\operatorname{tr}(HK)/2`$ we have, on symmetric $`K`$,

```math
\sum_H d_H K d_H=\tfrac9{16}K+\tfrac14(\operatorname{tr}K)I.
```

Indeed use $`\sqrt2 E_{ii}`$ and $`E_{ij}+E_{ji}`$ for $`i<j`$. Then $`\sum(\operatorname{tr}H)^2=48`$, $`\sum(\operatorname{tr}H)H=2I`$ and $`\sum HKH=K+(\operatorname{tr}K)I`$. The contribution is $`32[(9/16)72+16^2/4]=3344`$.
* For each ordinary line $`y`$ in the second sum the contribution is $`(-1)^{(x,y)}\operatorname{tr}(H_xH_yH_xH_y)/4`$. Use §1.3 and $`\operatorname{tr}H_x^4=2424`$. The sum is

```math
(120\cdot46575-24\cdot47104-72\cdot4600+2424)/4=1032432.
```

Thus the remaining 4,600 terms must sum to

```math
900\cdot2304-7424-3344-1032432=1030400=4600\cdot224.
```

For a triangle choose orientations summing to zero. Then $`\operatorname{tr}(P_xP_y)=1/4`$ for each pair and $`\operatorname{tr}(P_xP_yP_z)=-1/8`$. Expanding gives $`\operatorname{tr}(H_x H_y H_z)=24-24+48+64=112`$. Hence **each** remaining term satisfies

```math
\left|f(v_x,v_y,v_z)\operatorname{tr}(D_xD_yD_z)\right|
\le \frac{112\cdot4096}{\sqrt2(8\sqrt2)^3}=224.
```

Every term must equal its positive upper bound. In particular the measured matrices determine every sign,

```math
f(v_x,v_y,v_z)=\frac{\operatorname{tr}(G_xG_yG_z)}{4096\sqrt2}.
```

The same argument applies to the reference table. After the simultaneous matching in §2.5 the products on $`A`$ coincide. The remaining products follow from $`MMM=0`$ and invariance as in §1.1. This completes the second reconstruction.

## What a test would detect

Reverse just one triangle coefficient, making the same change in all six orders, while keeping the action on $`M`$ fixed. The metric, commutativity, the line actions, the magnitudes and the sign fixing $`A`$ survive. For each of the three vertices the left side of (5) paired with $`D_x`$ is unchanged and the right side loses $`2\cdot(224-(-224))=896`$. Thus an actual signed identity detects the error. Reversing a basis vector and **all** its occurrences instead changes no identity.

The sign recovered by (3) preserves the original division. Symmetries mixing the two parts follow by transporting the classical triality of the reconstructed table, described in [Seysen §8](https://arxiv.org/pdf/2002.10921#page=20). The calculations do not assume that exchange at the start. The [separate coordinate proof](Coordinates.md) supplies the lines required in Step 2 if $`J`$ is given. What remains open is the existence of $`J`$ itself under the trace laws. The argument gives no unrestricted Moonshine uniqueness statement.
