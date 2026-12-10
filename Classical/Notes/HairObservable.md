# A mixing symmetry from the first transverse momenta

[Research handoff](../README.md) · [Technical index](README.md) · Private AI research note for expert review

The [exchange proof](HairExchange.md) now gives an order-three product without assuming a change of presentation in advance. See [two energy evolutions](HairReturns.md) for the shortest overview. The separate linear reconstruction below is proposed for review. Private argument. Assume the identification in [the sparse-line argument](HairSparseLine.md). Take the real weight-two algebra with product $`xy=x_1y`$, its positive form, and the selected stress $`e`$. No lattice coordinates, group elements, current operators or choice of a frame need be supplied.

* The eigenspaces at $`1`$ and $`3/4`$ for multiplication by $`e`$ recover the first transverse momenta as 552 points on 276 equiangular lines in a measured 23-space.
* Weight-two products suffice to choose another real stress $`d`$ for which
  

```math
u=\exp(48\pi i\,d_1)
```


  is an actual sign on the entire theory. It sends exactly one of each of the 276 pairs of momentum states to the twisted half for the original sign $`z=\exp(48\pi i\,e_1)`$. This gives many choices of a mixing involution.

The proof uses the [oscillator recognition](HairOneAxis.md) and [identification and meeting calculation](HairAxisGeometry.md). In particular, it uses the interpretation of an even oscillator copy in the **same** theory as a Leech presentation, with that very copy on its line. There is no appeal to a triality automorphism, a preassigned group action or simplicity of the Monster. The choices only use weight two. The correctness proof uses more information.

## 1. A measurement giving all 552 points

Write $`E=e_1`$ and let $`D`$ and $`P`$ be its real eigenspaces at $`1`$ and $`3/4`$ on weight two. For verification let $`a`$ be a squared-length-six Leech vector in the selected direction and $`h=a/\sqrt6`$. On ordinary momentum $`\beta`$, the energy is $`(a,\beta)^2/12`$ modulo integers. In the twisted summand it is $`1/16`$ or $`9/16`$ modulo integers. This proves the exponential formula for $`z`$ at **every** grade. We identify this exponential by its actual scalar action. There is no general exponentiation rule for arbitrary component energies.

At weight two the ordinary states are the oscillator quadratics and one inversion-even line $`X_\beta`$ per opposite pair of shortest vectors. Write $`X_\beta`$ for a real unit representative as needed. Thus


```math
D=\{v_k=h(-1)k(-1)\mathbf1:k\perp h\},\qquad
 P=\bigoplus_{\beta^2=4,\ (a,\beta)=3}\mathbb R X_\beta.
```


The first identification is isometric. Choosing $`(a,\beta)=3`$ picks one representative of each participating lattice pair. These are precisely the first off-line momenta by transverse energy, up to longitudinal translation and reversal. Indeed reduce a lattice representative along $`a`$ to $`|(a,\beta)|\le3`$. The transverse squared length is at least $`4-9/6=5/2`$ with equality precisely here, allowing reversal. The complementary energy is $`5/4`$. The translate $`\beta-a`$ ties $`\beta`$ in total grade. All further translates have higher total grades.

Apply multiplication by every $`v\in D`$ on $`P`$. In the checking model the double contraction gives


```math
v_k X_\beta=\sqrt{3/2}\,(k,\beta-a/2) X_\beta.
```


Consequently these operators commute on $`P`$ and their simultaneous eigenlines are simple. Identify each joint eigenfunctional with a vector by the measured form and divide by $`\sqrt{3/2}`$. The recovered points are exactly $`p_\beta=\beta-a/2`$. Neither a basis nor the sign of an exponential state matters.

Here is the count. The shortest shell has size 196560 by the theta series. It integrates spherical moments through degree six. Indeed the [harmonic theta series](https://www.math.rwth-aachen.de/~Gabriele.Nebe/papers/venklat.pdf#page=8) of positive even degree through six has weight at most 18 and vanishes to order at least two, hence vanishes by division by $`\Delta^2`$. Odd moments vanish by inversion. Write $`n_j`$ for the counts with $`(a,\beta)=j>0`$. The minimum applied to $`a\mp\beta`$ bounds $`j`$ by three. Integrating the second, fourth and sixth powers and taking one half gives


```math
\sum j^2 n_j=98280,\qquad
             \sum j^4 n_j=272160,\qquad
             \sum j^6 n_j=1166400.
```


Thus $`(n_1,n_2,n_3)=(48600,11178,552)`$.

The involution $`\beta\mapsto a-\beta`$ reverses the transverse point. For distinct nonopposite points, both $`\beta-\gamma`$ and $`\beta-(a-\gamma)`$ are nonzero. Their minimum norms give $`1\le(\beta,\gamma)\le2`$. Hence the transverse inner product is $`\pm1/2`$, giving common absolute normalized inner product $`1/5`$. This is the [classical 276-line configuration](https://arxiv.org/abs/1809.05739). It spans $`D`$ and has second moment


```math
\sum_\beta p_\beta p_\beta^t=60 I_D.
```


Indeed the sum $`S`$ of the orthogonal projectors on the lines satisfies $`\mathrm{tr}(S)=276`$ and $`\mathrm{tr}(S^2)=276+276\cdot275/25=276^2/23`$. Equality in Cauchy–Schwarz makes it scalar. Doubling and restoring lengths gives the formula.

## 2. Read a whole presentation and find a first crossing

Use the Euclidean space $`\mathbb R h\oplus D`$ with a formal unit $`h`$. Set $`a=\sqrt6\,h`$ and reconstruct $`\beta=a/2+p_\beta`$. Write $`Q(A)`$ for the quadratic represented by a symmetric matrix, with convention $`Q(hh^t)=e`$. The full map $`Q`$ is measured by


```math
Q(hk^t+kh^t)=v_k,\qquad
 Q(kl^t+lk^t)=v_k v_l-2(k,l)e.
```


Indeed free contraction gives $`Q(A)Q(B)=Q(AB+BA)`$. A unit direction $`w`$ has stress $`Q(ww^t)`$.

In any presentation obtained this way, the common eigenlines of all multiplications by $`Q(A)`$ on the orthogonal complement of the quadratics recover **all** shortest pairs. The eigenfunctional of $`X_\lambda`$ is $`A\mapsto\lambda^t A\lambda/2`$, determining the pair. In the twisted half at weight two one half-mode acts on a ground state. There $`Q(A)_1`$ acts on the oscillator index by


```math
(\mathrm{tr} A)I/16+A/2
```


and trivially on the multiplicity index in the sense of tensoring with identity. This follows first for rank-one projectors by counting the half-mode in that direction, then by linearity. Symmetric matrices have no common eigenvector there, even with multiplicities, by applying any multiplicity functional. This proves the test. In particular one can always find a squared-length-six direction as a sum of shortest representatives with inner product $`-1`$, by the 552 count applied to any such direction. Existence of norm six follows from the theta series.

For the **first** crossing only the small shell is needed to find a suitable vector. Take $`\beta,\gamma`$ there with inner product two, reversing a transverse point if needed. Put $`\delta=\beta-\gamma`$, a shortest vector perpendicular to $`a`$. There is a shell point $`\lambda`$ perpendicular to $`\delta`$, since


```math
\sum_\lambda(\lambda,\delta)^2=240<552
```


and the pairings are integral. Thus


```math
b=\delta+\lambda,\qquad b^2=8,\qquad (a,b)=3.
```


Even the line $`X_\delta`$ can be obtained as the nonzero weight-two product of $`X_\beta`$ and $`X_\gamma`$, by the leading exponential term.

The [meeting calculation, §§5–7](HairAxisGeometry.md) gives three presentations at the projector of $`b`$. Call a presentation's real projective family of quadratic stresses its chart. If $`t`$ is either companion sign to $`z`$, the signs are $`z,t,zt`$, commuting, and $`t`$ on the original retained algebra acts by the momentum character $`(-1)^{(b,\cdot)}`$. The reverse description holds in the $`t`$ chart, using its own norm-eight representative along the same stress. The next step locates the other charts in the measured algebra.

## 3. A rank-one test for the three choices

A short geometric prescription would take the three tangent planes at this point to the real charge-one solutions $`xx=2x`$. Indeed the moving locus is the finite union of charts from the meeting theorem, and the semialgebraic set has only finitely many isolated points. Each tangent plane plays precisely the role of $`D`$ in the polarization formula of §2.

Here is a smaller test involving only products between three-dimensional spaces. It also explains why an arbitrary solution of the linear tangent equation would be unsafe.

Recover the 24 perpendicular norm-eight lines of the frame of $`b`$ as follows. The [class count in §7](HairAxisGeometry.md) gives exactly these lines in its class modulo twice the lattice. For every other representative $`c`$ in this frame, $`(b\pm c)/2`$ are shortest. Conversely every decomposition $`b=\rho+\sigma`$ into perpendicular shortest vectors gives $`c=\rho-\sigma`$ of that class. Thus one can read all frame lines by §2. Likewise **every** norm-eight direction in any recovered chart is accessible as such a sum.

Use $`b_1=b,b_2,\ldots,b_{24}`$ for the frame and $`f_i`$ for the corresponding quadratic stresses. For each $`i>1`$ take the joint energy $`(1,1)`$ space $`D_i`$ for $`f_1,f_i`$ on weight two. The twisted energies exclude it. In the oscillator part it has the mixed term, and in the ordinary momenta exactly the pairs of $`(b_1\pm b_i)/2`$, by equality of the two projected energies with the total. Thus $`\dim D_i=3`$.

For distinct $`i,j>1`$ select the three lines in $`D_i`$ on which a nonzero vector multiplies $`D_j`$ with **rank one**. Match them across positions by nonzero products. Taking the span of the 23 matched lines in each case gives exactly the three desired tangent planes. Applying §2 at $`f_1`$ with any such plane gives its actual chart and an all-grades sign by the norm-six exponential formula.

To verify this test, introduce only a local comparison algebra. The lattice generated by $`(b_i\pm b_j)/2`$ is the even-coordinate-sum sublattice of the orthogonal root sum with roots $`b_i/2`$. In it use inversion invariants. These embed both in the retained algebra and in the product of the 24 rank-one root theories. Lattice cocycles can be matched on this common lattice since their commutators agree, and the inversion lift can be matched by a square-root character, chosen unitary. In the root product use simultaneous half-turns about the Cartan direction (enforcing even sum) and a perpendicular direction (inversion). The invariant space is precisely the common algebra.

Take orthonormal current triples $`j_i^r`$ in these three axes, with contraction $`\delta_{rs}`$ at a position and the usual compact convention making their pair products real. Suppress the creation operators on different factors. Then $`D_i`$ has basis $`j_1^r j_i^r`$ for $`r=1,2,3`$. Indeed these three vectors are invariant and have the stated energies. For $`i\ne j`$,


```math
(j_1^r j_i^r)(j_1^s j_j^s)=\delta_{rs} j_i^r j_j^r.
```


Only the double pole at position one contributes. The three possible outputs are independent, proving the rank and matching rules.

For each $`r`$, the even oscillator of $`j_1^r`$ lies in the common algebra and determines the corresponding Leech chart by the recognition and meeting results. Its normalized weight-four primary acts by $`-6`$ on every $`j_1^r j_i^r`$, by the odd oscillator top. In the recovered chart the $`-6`$ space inside $`f_1`$-energy one in weight two is exactly its 23 mixed oscillators. Indeed the only other states there are momentum tops of squared longitudinal length two, on which the quartic acts by $`2^2-2/2=3`$, as in [the quartic calculation](HairAxisGeometry.md). Thus the matched planes really are those of the three charts. This argument uses the root model to check products on the common subalgebra only. It never extends a rotation of that model to the full theory.

## 4. Cross twice to get mixing

The first companion sign $`t`$ commutes with $`z`$, so choosing it alone cannot move a retained vector to the added half. In its measured chart find a second norm-eight projector where $`z`$ interchanges the other two planes in the rank test. This is a finite search on recovered shortest pairs. Here is a reason for success.

In this chart write $`b_*`$ for a norm-eight vector on the shared line. The restriction of $`z`$ is its momentum character. There exists a norm-eight vector $`c`$ with $`(b_*,c)`$ odd. In the space modulo twice the lattice, unimodularity and primitivity give $`2^{23}`$ classes odd against $`b_*`$. Addition of $`b_*`$ toggles squared norm divided by two modulo two on them. Thus $`2^{22}`$ such classes are singular. At most 98280 are represented by shortest vectors, and every remaining one has norm-eight representatives by the class count.

At the projector of $`c`$, the two companion oscillator quartics have the form $`-J/2\pm C X_c`$, $`C\ne0`$, with $`J`$ the original quartic **in this chart**. This is the three-axis calculation of [§5](HairAxisGeometry.md). The momentum character fixes $`J`$ and reverses $`X_c`$, hence interchanges the companion copies, their signs and their measured planes.

Choose either exchanged plane. Form its chart and a norm-six stress $`d`$ there by §§2–3. Its sign $`u`$ commutes with $`t`$. The third sign there is $`tu`$. Consequently


```math
zuz=tu,\qquad uzu=zt.
```


In particular for $`zv=v`$ and $`tv=-v`$ one has $`zuv=-uv`$. On the original small shell the $`t`$ signs of $`X_\beta`$ and $`X_{a-\beta}`$ are opposite because $`(a,b)=3`$. Thus exactly 276 of the measured eigenlines are carried into the added half. The other 276 remain retained. Every assertion here concerns a single automorphism of the full theory.

One can even cycle the three signs by an actual symmetry. Repeat the second crossing with $`z,t`$ interchanged. It gives another involution fixing $`z`$ by conjugation and interchanging $`t,zt`$. Composing the two involutions acts as a three-cycle on the signs and therefore on the three nontrivial simultaneous character spaces. This argument proves order three on those labels. The order of the composite on individual vectors would require a separate check.

## Where the reasoning would first fail with weaker information

The identification of the selected stress as an actual oscillator on the norm-six line is doing work already in §1. A count with complementary energy below one excludes the entire shell it is being asked to predict. By itself it supplies neither the $`E=3/4`$ multiplicity nor the simultaneous diagonalization on that space. Obtaining these without the earlier recognition argument would require another theorem.

There is also a strict obstruction to using **only** the subalgebra generated by the original shell, its mixed oscillators and the stresses. All of them are retained, so all products stay retained. Even there their momentum support stays in $`(a,\lambda)=0\pmod3`$, because each generating momentum satisfies this and momentum adds. Other shortest momenta occur by the count above. The rank test uses access to the ambient weight-two algebra, including its other eigenspaces. The passage from a candidate measured plane to a genuine sign on every grade uses oscillator identification. Neither a rank count nor an equality of dimensions substitutes for that step.
