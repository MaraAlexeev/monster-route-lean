# AI check of the Leech reconstruction

**Verdict.** The sign argument and all four proposed contraction constants pass. There is a shorter dependency list for this stage. Once the Leech directions and the stated matrix action on the complement are available, the first four trace laws suffice directly. The proof below also gives uniqueness fixing the even subalgebra pointwise when it was given to begin with. This is a real weight-two calculation only.

## Conventions and the assumed input

Write $`E=\mathbb R^{24}`$, $`J=\operatorname{Sym}(E)`$ with product $`AB+BA`$, form $`\operatorname{tr}(AB)/2`$, $`I=\omega`$, and $`B=J\oplus V\oplus M`$ orthogonally. The basis of $`V`$ consists of unit vectors $`v_x`$ indexed by the shortest lines $`x=\pm2u_x`$ of the Leech lattice. Write $`P_x=u_x u_x^t`$. Assume only
```math
 Dv_x=2(u_x^t D u_x)v_x,\qquad
 T_D=L_D|_M=(\operatorname{tr} D/16+D/2)\otimes I_S,
 \quad M=E\otimes S,\quad \dim S=4096 .
```
The notation adds a scalar to a matrix using the identity. No parity or products inside $`V\oplus M`$ are assumed. In fact the symmetric-matrix input for $`M`$ follows when the lines are given. For arbitrary rank-one $`P`$ subtract the $`J`$ moments $`2^k+23`$ and the $`V`$ moments $`98280\cdot2^k(1/2)_k/(12)_k`$ from the first four full traces of $`L_P`$. The latter follow by shifting $`X=P-\omega/24`$ and using $`X*X=(11/6)X`$, $`\|X\|^2=23/48`$. The residual moments are $`94208(1/16)^k+4096(9/16)^k`$. Hence the trace of $`((T_P-1/16)(T_P-9/16))^2`$ is zero. Here $`(a)_k`$ denotes rising factorial, and the spherical moments use the Leech design. The resulting projections $`2(T_P-I/16)`$ sum to identity on a frame, so are pairwise perpendicular. Spectral decomposition and polarization give a unital Jordan representation. The symmetric swaps act by isometries between the corresponding blocks by their squares. Their products on triples of distinct indices identify these isometries consistently, giving the displayed tensor model.

For primary $`a,b,c,d`$, the full traces at orders two and three are $`4620(a,b)`$ and $`900(ab,c)`$. At order four they are
```math
166((ab,cd)+(ad,bc))-116(ac,bd)
+52((a,b)(c,d)+(a,c)(b,d)+(a,d)(b,c)).
```
Indeed restore the scalar row and column in [the primary identities](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/Local-algebra-next.md). In the fourth trace the adjacent-tree coefficients increase by $`2/3`$ and the two adjacent metric coefficients increase by $`1/9`$ before converting the trees to full products. Also use the Norton inequality with equality implying commutation, as derived in [SharpSign §2](https://github.com/MaraAlexeev/monster-route-lean/blob/12c797af8bbef2c5abacb34193e6cb91860ebdbb/Classical/Notes/SharpSign.md).

## First four traces directly

Fix $`v=v_x`$, $`P=P_x`$, $`u=u_x`$. For every symmetric $`D`$ supported on $`u^\perp`$ one has $`Dv=D^2v=0`$, hence $`[L_D,L_v]=0`$ by Norton equality. This is already a strong selection rule.

* The joint kernel on $`B`$ is $`\mathbb RP+\mathbb Rv`$ by taking $`D=I-P`$. Thus $`v^2=4P+b_xv`$ by invariance. Apply this to every line.
* The eigenvalues of $`L_{I-P}`$ on $`M`$ are $`23/16,31/16`$. On $`J`$ they are $`0,1,2`$, and on the lines they are $`0,3/2,15/8,2`$. Thus $`L_v`$ preserves $`M`$. Its restriction is $`(I-P)\otimes Q+P\otimes R`$, with $`Q,R`$ symmetric on $`S`$, by commutation with all symmetric matrices on $`u^\perp`$.
* For $`y\ne x`$ the product $`v v_y`$ is orthogonal to $`J,v,v_y`$. On the other lines it can mix only identical characters of all such $`D`$. Projecting $`u_y`$ onto $`u^\perp`$ therefore determines the partner up to reflection through $`u^\perp`$ and overall sign. At absolute cosine zero there is no other line. At $`1/4`$ the distinct reflection would have absolute cosine $`7/8`$ with the original, impossible. At $`1/2`$ it is the shortest line $`z=y-x`$ after choosing $`(x,y)=2`$. Write $`v v_y=c_{xyz}v_z`$. The constants are symmetric by invariance.

The three vanishing traces $`\operatorname{Tr}(L_P^k L_v)=0`$ for $`k=0,1,2`$ follow by shifting to $`P-\omega/24`$ and using the first three laws. Their only possible diagonal contributions have energies $`2,1/16,9/16`$ with coefficients $`b_x,23\operatorname{tr}Q,\operatorname{tr}R`$. Vandermonde gives $`b_x=0`$.

Similarly $`\operatorname{Tr}(L_P^k L_v^2)`$ for $`k=0,1,2`$ are $`4620,2110,1138`$. For example $`Xv=(23/12)v`$ and $`(X^2,v^2)=(11/6)(23/12)+23/144`$ for $`X=P-\omega/24`$. Subtract $`16\cdot2^k`$ from the block $`P,v`$. Inverting the three remaining moments at $`1/2,1/16,9/16`$ gives
```math
\sum_{y:\,|(x,y)|=2}c_{xyz}^2=2300,\qquad
23\operatorname{tr}Q^2=736,\qquad \operatorname{tr}R^2=1568 .
```
The sum has 4600 terms, counting partners separately. Cauchy gives
```math
1884=\operatorname{Tr}L_v^4\ \ge128+2300^2/4600+736^2/94208+1568^2/4096=1884 .
```
Thus every $`c^2=1/2`$, $`Q^2=I/128`$ and $`R^2=49I/128`$.

For unit $`w\perp u`$ take $`D=uw^t+wu^t`$. The alternating trace $`\operatorname{Tr}(L_D L_v L_D L_v)`$ is $`52-116\cdot4=-412`$. The $`P,v`$ contribution vanishes. On the paired lines the two $`D`$-eigenvalues are opposite, giving $`-2\sum_{y:\,|(x,y)|=2}(w,u_y)^2=-300`$. The sum is 150 by the shell moments, or average over $`w`$ since $`4600(3/4)/23=150`$ and the other terms are constant. On $`M`$ the trace is $`\operatorname{tr}(QR)/2`$. Hence $`\operatorname{tr}(QR)=-224`$ and $`R=-7Q`$ by equality in Cauchy. Write
```math
H_x=8P_x-I,\qquad \Gamma_x=-8\sqrt2 Q,\qquad
T_x=L_{v_x}|_M=H_x\otimes\Gamma_x/(8\sqrt2).
```
Each $`\Gamma_x`$ is a symmetric orthogonal involution.

At this point $`A=J+V`$ is closed. The cubic on $`M^3`$ vanishes because
```math
\sum_{a\in\mathrm{ONB}(A)}\operatorname{Tr} T_a^2
=98304\cdot105/16+98280\cdot2304
=2310\cdot98304 .
```
Here $`T_a=L_a|_M`$, $`\sum_{D\in\mathrm{ONB}(J)} T_D^2=(105/16)I`$ and $`\operatorname{Tr}T_x^2=2304`$. The trace sum over an orthonormal basis of $`M`$ is twice this number plus the squared norm on $`M^3`$, by invariance. The second law gives exactly twice this number. This argument uses positivity.

## Recovering the commutators

For $`x\perp y`$ Norton equality gives commuting multiplications, and the two $`H`$ factors commute and are invertible. For absolute cosine $`t=1/4,1/2`$, the full alternating trace at $`v_x,v_y,v_x,v_y`$ is respectively $`-6,-14`$. The even part contributes $`0,4`$. Indeed there is no all-line closed path. A first multiplication by $`v_x`$ sends a participating shortest label $`l`$ to $`l\pm x`$ with $`(l,x)=\mp2`$. The next multiplication by $`v_y`$ shifts this by $`\pm y`$, changing its pairing with $`x`$ from $`\pm2`$ by $`\pm1`$ or $`\pm2`$. The next $`x`$ step cannot stay on lines. A path through $`J`$ is possible only in the triangle case. Starting at $`J`$ the itinerary runs through one of $`x,y`$, the third line and the other of $`x,y`$ back to $`J`$, contributing $`4c^2(2t^2)=1`$ to the trace. Its four cyclic placements give 4. Two visits to $`J`$ are impossible since the labels alternate.

On $`M`$ use
```math
\operatorname{tr}(H_xH_yH_xH_y)=(64t^2-14)^2-76,
```
which is $`24,-72`$ respectively, by the trace and determinant on the span of the two directions. Thus $`\operatorname{tr}(\Gamma_x\Gamma_y)^2`$ interpreted as the trace **of the square** is $`-4096,+4096`$ respectively. Orthogonality forces
```math
\Gamma_x\Gamma_y=(-1)^{(x,y)}\Gamma_y\Gamma_x .
```

Alternatively, under the hypotheses of SharpSign, the proposed Ising route gives exactly the same result. The normalized cubic bound excludes $`b_x\ne0`$ on one of $`P/2\pm v/(2\sqrt2)`$. The two axes multiply to zero and their operators commute. At total energies $`0,1/8,1/2`$ the individual pairs are $`(0,0),(1/16,1/16),(0,1/2)`$ up to exchange. At $`1/16,9/16`$ exactly one component is $`1/16`$. Thus the sign product is the identity on $`A`$ and negation on $`M`$, proving parity including $`M^3`$. The positive-choice sign fixes $`J`$ pointwise and acts on $`M`$ by $`I\otimes\Gamma_x`$. Recover $`T_x`$ by $`\sqrt2(L_+-L_-)`$, giving the displayed sign convention. Conjugating the signs gives the commutator rule. No VOA lifting is needed.

## Testing the triangle saturation

For $`m,n\in M`$ contract $`\operatorname{Tr}(L_v L_m L_n)=900(T_xm,n)`$ against $`T_x`$ in the two free indices. Because $`L_m,L_n`$ are off diagonal in $`A\oplus M`$, this gives
```math
900\operatorname{Tr}T_x^2
=\sum_{a\in\mathrm{ONB}(A)}
\bigl(\operatorname{Tr}(T_x T_a T_{va})+
\operatorname{Tr}(T_x T_a T_x T_a)\bigr).
```
The two orders in the first trace agree by transpose and cyclicity. The known contributions are as follows.

* The first sum for $`a\in J`$ and $`a=v`$ gives $`2\operatorname{Tr}(T_{4P}T_x^2)=7424`$.
* The second sum for $`a\in J`$ gives $`3344`$ since $`\sum_D T_D T_x T_D`$ replaces $`H_x`$ by $`9H_x/16+(\operatorname{tr}H_x)I/4`$, with $`\operatorname{tr}H_x=-16`$ and $`\operatorname{tr}H_x^2=72`$.
* The second sum for $`a\in V`$ gives $`(46575\cdot120-47104\cdot24-4600\cdot72+2424)/4=1032432`$ by the commutators and the four absolute cosines $`0,1/4,1/2,1`$.

On a triangle $`\operatorname{tr}(H_xH_yH_z)=-112`$, since the product of signed cosines is $`-1/8`$. Each remaining term $`c_{xyz}\operatorname{Tr}(T_x T_y T_z)`$ is at most $`224`$ by orthogonality. The remainder is $`900\cdot2304-7424-3344-1032432=4600\cdot224`$, so every term attains this bound. In particular
```math
\boxed{\Gamma_x\Gamma_y\Gamma_z=-\sqrt2\,c_{xyz} I .}
```
Reversing the convention for all $`H`$ reverses the minus sign. This contraction does not presume that the triple matrix is scalar.

## Isometry and uniqueness over the even subalgebra

Choose 24 shortest representatives giving a basis of $`\Lambda/2\Lambda`$. Shortest vectors generate the Leech lattice, also immediate in standard Golay coordinates from the two-position vectors, octads and one odd vector. The pairing modulo two is nondegenerate by unimodularity. Ordered products of the 24 matrices give $`2^{24}=4096^2`$ nonzero simultaneous eigenvectors under conjugation by the generators, with all characters distinct. Hence they span the full real matrix algebra. The relations on the generators determine all products of this basis. Two realizations are therefore conjugate by an orthogonal map. Explicitly, the algebra isomorphism respects transpose, so the images of matrix units give orthogonal rank-one projections on the diagonal and consistent isometries between their images off the diagonal.

After aligning these 24 matrices each remaining $`\Gamma_x`$ is fixed up to sign by its conjugation character. If individual line signs are free, changing those line orientations also aligns all triangle constants by the boxed equation. Thus the full cubic agrees, since $`M^3=0`$ and the $`AMM`$ entries fix the missing products by invariance.

For a **given even algebra** the line signs cannot be changed arbitrarily. The ratios of the aligned matrices are signs whose bit function $`h`$ sums to zero on every shortest triangle. The following proof shows that all such functions are characters of $`\Lambda/2\Lambda`$.

Use standard Golay coordinates suppressing $`1/\sqrt8`$. The shortest types are $`4(e_i\pm e_j)`$, octads with entries $`\pm2`$ and an even number of minus signs, and
```math
 w(c,i)_j=(-1)^{c_j}(1-4\delta_{ij}),\qquad c\in C/\langle\mathbf1\rangle .
```
Using either representative of $`c`$ gives the same line. Put $`a_i=h(w(0,i))`$. Differences of the odd vectors give $`h(4(e_i-e_j))=a_i+a_j`$. Triangles involving two plus labels and a difference label give $`h(4(e_i+e_j))=a_i+a_j+t`$ for a single bit $`t`$.

On any octad, flipping two opposite signs changes its bit by $`a_i+a_j`$. Start with four plus and four minus signs. Flip four disjoint opposite pairs to reach the negative, the same line. Thus $`a`$ is perpendicular to every octad. Octads span $`C`$ and $`C`$ is self-dual, giving at most 12 bits for $`a`$. For the spanning assertion, the 759 octads cover every five positions exactly once by minimum weight and counting. Subtract an octad meeting any nonzero word in at least five positions to decrease the weight.

Pair flips of either kind determine all signs on one octad from one bit. Choose 11 octads generating $`C/\langle\mathbf1\rangle`$ and specify those bits. For $`i`$ outside one of these octads $`O`$, the difference $`w(c,i)-w(c+O,i)`$ is an allowed octad vector by self-orthogonality. For fixed $`c`$, changing $`i`$ costs a two-position difference. Thus all odd bits follow, and all remaining octads follow by differencing odd labels and applying pair flips. This is at most $`12+1+11=24`$ bits. All $`2^{24}`$ lattice characters work and are distinguished by the shortest labels. Hence agreement on the chosen basis forces all ratios to be $`+1`$. There are exactly two orthogonal lifts of the identity on the even algebra between completions, differing by negation throughout $`M`$, since the commutant of both full matrix factors is scalar.

## Independent moment check for the proposed removal of the lines

Assume the proposed block decomposition and $`24s+\delta=2`$, $`s\ge0`$. This step does not establish the decomposition. Put $`p_j=\operatorname{tr}D^j`$ for traceless symmetric $`D`$. The spherical averages of $`(u^tDu)^k`$ for $`k=4,5`$ have numerators $`12p_2^2+48p_4`$ and $`160p_2p_3+384p_5`$, respectively, over $`24\cdot26\cdots(24+2k-2)`$. These follow by expanding the Gaussian generating function $`\det(I-2tD)^{-1/2}`$ and removing the radial moment. The polynomial pairs are independent, for instance by Newton identities in 24 variables with $`p_1=0`$.

Consequently averaged fourth and fifth trace comparison separately gives scalar sums $`98280\cdot 2^k`$ and natural sums $`4096\cdot2^{-k}`$. The scalar sum of $`\delta^4(2-\delta)`$ vanishes termwise by positivity. Thus exactly 98280 scalar blocks have $`\delta=2`$, and any others have $`\delta=0`$. Order two gives $`\sum_{\mathrm{nat}}\delta^2=4096/4`$. Order four and Cauchy force at least 4096 natural copies, exhausting the dimension. Equality gives $`|\delta|=1/2`$ throughout. Use the **natural fifth sum** to force every sign positive. The inequality $`s\ge0`$ alone would allow negative $`\delta`$. The comparison uses only moments whose right sides are already determined in $`J`$, including the pure fifth.

## A star suffices to produce the matrix algebra

Let $`e_1,\ldots,e_{24}`$ be orthogonal charge-one stresses summing to $`\omega`$, and take unit vectors $`p_i`$ in the joint energy spaces $`(1,i)`$ for $`i>1`$. Here $`(a,b)`$ as an energy label means one at those two positions and zero elsewhere. It suffices to check
```math
 \|p_i^2\|^2=4,\qquad \|p_i p_j\|^2=1\quad (i\ne j).
```
In fact it suffices to check the **sums** against $`23\cdot4`$ and $`\binom{23}2`$, successively. All that follows uses the Norton inequality and its equality rule.

The operators of stresses are positive with spectrum in $`[0,2]`$. Orthogonality of stresses implies their product vanishes by positivity and invariance, so their operators commute. Invariance fixes the stress projection of $`p_i^2`$ as $`2(e_1+e_i)`$, already of squared norm four. Thus the first test forces exactly this square and $`h_i^\pm=(e_1+e_i\pm p_i)/2`$ are stresses.

Set $`q_{ij}=p_i p_j`$. Multiplication by $`p_i`$ commutes with $`L_{e_k}`$ for every $`k\notin\{1,i\}`$, since $`e_kp_i=0`$. Applying this on both sides of the product shows that $`q_{ij}`$ has energy label $`(i,j)`$ by the total energy. On the joint space with energy one at $`j`$, zero outside $`1,i,j`$, the operator $`L_{p_i}`$ is invariantly defined and $`L_{e_1+e_i}=I`$. Positivity of both $`L_{h_i^\pm}`$ gives $`-I\le L_{p_i}\le I`$ there. Thus $`\|q_{ij}\|\le1`$, proving the aggregate version of the second test. Equality implies $`p_i q_{ij}=p_j`$ and likewise $`p_j q_{ij}=p_i`$.

Now $`h_i^+`$ kills $`p_j-q_{ij}`$, so their multiplication operators commute. Apply this commutation to $`p_j`$ to obtain
```math
e_1-e_i=h_i^+(2(e_1+e_j)-p_i)=(p_j^2-q_{ij}^2)/2.
```
Hence $`q_{ij}^2=2(e_i+e_j)`$. Disjoint edges multiply to zero since their squares are perpendicular and Norton applies. Apply the same commutation to $`p_k`$ with $`i,j,k`$ distinct to obtain $`0=(q_{jk}-q_{ij}q_{ik})/2`$. This gives all matrix products, and the different energy labels give orthogonality. The argument does not establish that the bare frame alone supplies the star or its two norm tests.

### One stress and a list of unit tangents

The remaining stresses can be **computed**, if one has a charge-one stress $`e=e_1`$ and 23 unit vectors $`p_i`$ of $`e`$-energy one satisfying
```math
(p_i^2)^2=4p_i^2,\qquad
\sum_i p_i^2=2\omega+44e,\qquad
\sum_{i<j}\|p_i p_j\|^2=\binom{23}{2}.
```
Put $`r_i=p_i^2/2`$. It is a stress by the first test. Invariance gives $`\|r_i\|^2=(r_i,\omega)=1`$ and $`(r_i,e)=1/2`$. Thus $`(L_{r_i}e,e)=1`$ and $`(L_{r_i}p_i,p_i)=2`$, both at the top spectral bound. Hence $`r_i e=2e`$ and $`r_i p_i=2p_i`$. Now $`e_i=r_i-e`$ is a charge-one stress annihilating $`e`$, and $`e_i p_i=p_i`$. The second test says that the $`e_i`$ sum to $`\omega-e`$. Distinct stresses have nonnegative pairing by positivity of their operators, so the norm of this sum forces pairwise orthogonality. The energies on $`p_i`$ from $`e`$ and $`e_i`$ already sum to two, so every other stress kills it. This gives all the preceding star hypotheses.

## Comparison with the circulated Recovery draft

I checked [Recovery.md](Recovery.md) including the aggregate test in §2.1, angle selection in §§2.2–2.4, matrix conventions and the signed control. The provisional subtraction in §2.1 works because only the *average* is used first. The repeated-direction argument applies to the entire common character space, and does not require distinctness as input. The lattice-dual polynomial has discriminant 105 as claimed. In §§2.5–2.6 the draft uses $`H=I-8P`$, $`G=-\Gamma`$, the opposite choices to this report for **both** factors. The product matrix is unchanged and the displayed positive sign for the cubic in that convention is correct. A single reversed triangle has two ordered appearances at each vertex, each decreasing the contraction by 448, giving a deficit of 896. The reference-comparison argument and its marked uniqueness also pass. My direct four-trace variant begins after the shell is known. It does not by itself eliminate the repeated fifth trace from the earlier direction-recovery argument.

## Check on extension from smaller symmetric matrices

The proposed oscillator projector works under the additional decomposition and saturation hypotheses supplied for this check. Write $`H=L_{I_n}`$, $`\Omega=\omega-I_n`$, $`U=\ker H`$. Assume on the complement of the smaller matrix algebra the scalar blocks have $`s\delta^2=0`$ and natural blocks have $`\delta-4s=\delta^2`$ with the two possible types $`(s,\delta)=(0,1),(1/16,1/2)`$. There are $`24-n`$ ordinary copies. Assume also the stated products for the unit vectors $`x_{u,a}`$ in those copies, for $`u`$ in the coordinate space and $`a`$ in the multiplicity space.

For traceless $`D`$ with $`p_3\ne0`$, average the proposed expression
```math
 L_D^3-\frac{4p_3}{(n+4)p_2} H L_D^2
```
over conjugates of $`D`$, where $`p_j=\operatorname{tr}D^j`$. The scalar average vanishes by the second and third spherical moments and $`s\delta^2=0`$. On natural blocks the average is $`p_3\delta^2(\delta-4s)/(n+4)=p_3\delta^4/(n+4)`$. Multiply by $`H-(n/16+1/2)I`$, then divide by the ordinary value, nonzero for $`n\ne8`$. This detects just the standard copies outside the smaller matrix algebra. For $`y\in U`$ perpendicular to $`\Omega`$, one has $`y\perp\omega`$ and $`yD=0`$ for every coordinate input by positive energies. Thus pairing the polynomial with $`L_y`$ has zero trace. After shifting $`I_n`$ to a primary, it sends $`y`$ to a multiple of itself, and all contractions with a single $`y`$ vanish. The alternating fifth vanishes by repeated $`D`$. The contribution of the matrix algebra is zero since $`L_y`$ kills it.

At $`n=8`$ restrict to seven coordinates. The additional ordinary copy consists of the swaps with position eight. Every half-shifted natural block restricts to a half-shifted natural block plus a constant scalar. Scalar blocks retain the required condition, and the extra ordinary products follow from the standard action, with the mixed square term $`S_{i8}x_{i,a}=x_{8,a}`$ independent of $`i`$.

For unit $`a`$, $`x_{u,a}^2=2P_u+2r_a`$ gives $`(r_a,\Omega)=1/2`$ by invariance. The projector trace above is $`2n\sum_a(y,r_a)`$ for an orthonormal basis of multiplicities. Hence $`\sum_a r_a=\Omega`$ since $`\|\Omega\|^2=(24-n)/2`$. Norton positivity on bivectors follows from the positive operator $`K+I/3`$ in SharpSign §2. For $`u\perp v`$ the Gram matrix on $`x_{u,a}\wedge x_{v,a}`$ and $`P_u\wedge S_{uv}`$ has diagonals $`4\|r_a\|^2-1,1`$ and cross term one. Thus $`\|r_a\|^2\ge1/2`$. For perpendicular $`a,b`$, Norton on $`x_{u,a},x_{v,b}`$ gives $`(r_a,r_b)\ge0`$. The sum identity forces equality throughout, for every rotated basis.

Finally $`U`$ is closed by Norton commutation with $`H`$. On $`U`$, each $`L_{r_a}`$ is positive since $`2r_a=x_{u,a}^2-2P_u`$, $`P_u`$ annihilates $`U`$, and $`L_{x^2}\ge L_x^2`$ by Norton. Their sum is $`2I`$, so $`0\le L_{r_a}\le2I`$. Now $`L_{r_a}\Omega=2r_a`$ gives
```math
\|L_{r_a}\Omega\|^2=2=2(\Omega,L_{r_a}\Omega).
```
Thus $`\Omega`$ has only energies zero and two for that operator, proving $`r_a^2=2r_a`$. Together with the existing coordinate stresses these give a full frame. Each $`x_{u,a}`$ has $`r_a`$-energy one for coordinate $`u`$ by expectation and the already occupied $`P_u`$-energy one. The mixed star products have norm one, since $`x_{1,a}x_{1,b}=r_{(a+b)/\sqrt2}-r_{(a-b)/\sqrt2}`$ for perpendicular $`a,b`$. The previous star argument applies. This checks the projector and closing argument conditional on the stated block restrictions and products.
