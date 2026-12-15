# Eleven flags, the fixed-point limit and the forty-point sphere

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Technical review by Reviewer 2, 15 December. I reviewed [ElevenFlags](ElevenFlags.md) through §5, taking the earlier K3 geometry, covering pencils and ordered boundary-symbol results of [FlagRecursion](FlagRecursion.md), [TwelveFlags](TwelveFlags.md) and [TwelveAudit](TwelveAudit.md) as inputs. Throughout, $F$ is an **unmarked** genus-twenty section of $12\lambda$ with a double zero along the irreducible boundary. The earlier separating estimates give at least two on every other node too.

**Conditional pass through §5.** I find a larger consequence of the one-flag argument. At every valence $10\le d\le40$ the simultaneous incident squares vanish. At the sphere with twenty loops the weighted order is at least **84** using the pair exclusions too. In particular the forty-point paired sphere coefficient vanishes identically. The argument below does not prove vanishing of the full genus-twenty section. It uses no externally marked section.

## 1. The one-flag argument can keep going

Write $P(d,C)$ for vanishing of the incident squares and of every monomial with one flag of weight $3\le c\le C$ and all others two. A single raised flag belongs to a genuine attachment because a loop contributes its exponent twice. All assertions include arbitrary degenerations inside the other components.

I obtain
$$
 P(d-1,d-1+k)\ \Longrightarrow\ P(d,d+k)
 \qquad(d\ge11,\ k\ge0).
$$
The case $k=0$ already starts with [TwelveFlags §14](TwelveFlags.md). Sections 1–4 of ElevenFlags give the stronger start $P(10,12)$, so we can take $k=2$.

First exclude the squares at $d$. If their symbol is nonzero, fix the opposite data and all but one central point generally. In ordinary cotangent frames this gives a nonzero quadratic differential on a projective line. At a pole of order $t\ge1$, bubbling the moving flag with its partner produces a new edge of order $4-t\le3$ on the remaining $(d-1)$-flag sphere. Order below two violates the node floors. Orders two and three violate the preceding induction hypothesis. If the partner is the loop mate the new edge even has the elliptic bridge floor twelve. This would leave a regular quadratic differential, impossible.

Now take $c=3,\ldots,d+k$ in increasing order. **Vary only the point of weight $c$.** Every collision that occurs on this test line is with an ordinary point. The ordinary points remain distinct and fixed. A pole of order $t$ gives a new edge with exponent
$$
 e=c+2-t .
$$
Every other flag retained by the smaller sphere has weight two. Thus $e\ge d+k$ by the induction hypothesis and node floors. Equivalently,
$$
 t\le c+2-d-k .
$$
For $c\le d+k-2$ there are no poles. For $c=d+k-1$ there are at most $d-1$ pole powers. For $c=d+k$ there are at most $2(d-1)$. Each bound is strictly below the required $2c$ on the projective line. The last step uses **double poles**. Stopping the recurrence at the last value with no possible pole loses the gain.

Here are checks on the monomial interpretation.

* Factor out the square of every incident edge once. Set all residual ordinary edge parameters to zero. Successive vanishing at the distinguished edge makes its next coefficient intrinsic. A different term with a second raised edge is in the ideal of those residual ordinary variables. It cannot alter this coefficient. In particular no two-raised hypothesis has entered this induction.
* At a collision use one ordered chart with the new parameter $v$ and all old parameters. The two colliding cotangent frames contribute $v^{c+2}$, which accounts for the displayed exponent. The new edge connects the remaining sphere to a stable three-pointed bubble. The old distinguished edge becomes internal to its complement. A loop with just one endpoint on the bubble becomes an ordinary attachment at its remaining endpoint. Two endpoints of the same loop on the bubble occur only in the square test. Then that loop is internal. All unaltered loops are counted as before.
* Apply the $(d-1)$-flag vanishing in this same chart **before** extracting any newly internal edge powers. It holds for the full complementary family, including the central bubble just made part of the complement. Equivalently, after the new ordinary squares are divided out and their residual parameters set to zero, the series is divisible by $v^{d+k}$ in the original frame for $v$. The extra old-edge coefficients preserve this divisibility. Changes of ordered node coordinates by units preserve the corresponding monomial ideal. This also explains why a pole need not define a globally meaningful arbitrary higher Taylor coefficient.
* In the forty-flag case a collision of ends from different loops leaves a sphere with eighteen loops and three attachments to the new trivalent component, of weights $2,2,e$. The component is stable. No smoothing of it is required. A collision of mates gives the bridge case instead. The single-raised test at forty itself is vacuous, and the square test uses the preceding valence.

Consequently $P(d,d+2)$ holds throughout the stated range. In particular the bouquet order is at least 82 by parity already from $P(10,10)$. The lower bound $d+22$ of ElevenFlags also holds in its stated range. At forty flags that bound alone gives 62, the same effective bound as $d+21$ after rounding.

## 2. Two raised flags and the next possible bouquet weight

At every valence $d\ge10$ in this problem the following further lists vanish, with all remaining flags of weight two.
$$
 x\ge y\ge3,\qquad x+y\le11 .
$$
At ten, sums through eight have total at most 24. Sum nine has a weight at least five at total 25. Sums ten and eleven are precisely the earlier and newly proved pairs. For the induction step take these lists in increasing order of $x+y$ at $d$, so the one-flag result and the smaller lists establish componentwise minimality. If $x,y$ are mates, lowering their common edge lowers both entries.

Vary $x$. A pole of order at least two at any ordinary flag would leave $x'=x+2-t\le x$ and $y$ at the smaller sphere. All these cases vanish by the two-flag induction there, the one-flag result or the node floors. At the point $y$ itself, any ordinary order $r$ with $x+y+r\le d+1$ would leave only a single exceptional entry at the smaller sphere. This is excluded by $P(d-1,d+1)$. The same statement holds for mates, since the new bridge is still an attachment and the old loop is internal. Hence the order at $y$ is at least $d+2-x-y$. The remaining $d-2$ simple poles would have to satisfy
$$
  2x\le (d-2)-(d+2-x-y)=x+y-4 .
$$
This contradicts $x\ge y$. This proof also covers a raised position paired by a loop with the other raised position when a collision with an ordinary flag changes that loop into an attachment.

Thus for any $d\ge10$ the lists of total $2d,2d+1,2d+2$ are gone. At forty all edges are loops and every weighted order is even. This proves the asserted lower bound **84**. At weight 84 one loop of weight four is excluded too, leaving two loops of weight three as an untested possibility. A single raised loop of weight five is also excluded at its own weight.

## 3. Checks on the two new net tests

The ordinary-degree section on the incidence away from the finite base locus has pencil degree $m$ and moving-point twist $c$. In the notation of ElevenFlags and TwelveFlags §9 write $A$ for the evaluation kernel and $D$ for its spatial first derivative. Along a general point of a ramification component,
$$
 D a_0=z\alpha+O(z^2),\qquad D b_0=\beta+O(z),\qquad
 \alpha\wedge\beta\ne0 .
$$
The last inequality follows from simple vanishing of the determinant. For a local member equation equal to a unit times $XY-t$, its spatial gradient on the incidence is a unit times $Y\,dX+X\,dY$. This proves the claimed invertible comparison of transverse linear coordinates. In particular the comparison uses the gradient in the surface with the member held fixed.

For §2.1, fix the singular member and one branch conormal. Vanishing of the value and the one unwanted derivative condition leaves dimension ten in the twelve-dimensional vector space. Modulo the given defining section, restriction to the integral member is injective. Its nine-dimensional image is killed by nine general evaluations, chosen successively off the finite zeros of a nonzero remaining section. Failure for either branch therefore has dimension at most $2+8+8=18$ in the marked singular incidence. Over a general ordered nine-tuple this misses the generic point of every one-dimensional component. Consequently the pencil tangent has both transverse components nonzero there. A polynomial of degree $m<a$ vanishing to order $a$ on that pencil is zero. A single allowed degree-$a$ monomial cannot cancel on the tangent. The increase of order by one follows. This argument requires that the smaller homogeneous degrees have already vanished.

For §2.2, write the inverse Hessian in the covector basis $\alpha,\beta$ as the matrix with entries $A,C,C,E$. The exterior identification, derivative and determinant division give the matrix with entries $E,-C,-C,A$ for the restricted quadratic. It is a scalar multiple of the Hessian. This is a statement about the leading **transverse** quadratic. Higher terms disappear because each occurrence of the dual $b_0^*$ brings one factor of $D a_0$.

The incidence excluding a rank drop below two has dimension at most $2+\dim\operatorname{Gr}(2,9)=16$, since the base of the pencil is finite. The triple-point incidence has dimension at most $2+5+9=16$ by length-six separation. Thus even at singular points of $B$ the kernel $K$ is a line and its second-jet image is a subbundle. A quadratic form of rank one is still a nonzero vector in the symmetric square. The remaining quotient by this line is locally free, so generic membership extends over the reduced divisor. In a local rank-two minor the original jet map diagonalizes to $(1,1,f_B)$ up to units. With constant lines suppressed this gives
$$
  Q\simeq K(3H),\qquad
  0\to W\otimes\mathcal O_S(-H)\to J^1H(-H)\to Q(-H)\to0 .
$$
The twisted jet sequence has boundary $1\mapsto\pm c_1(H)\ne0$, so $H^0(J^1H(-H))=0$. Together with $H^1(-H)=0$ this proves $H^0(Q(-H))=0$. At $c=5$ division of $T$ by $B$ now gives the impossible untwisted square. At $c=6$ the target instead is $H^0(Q)$, and the following additional check is essential.

## 4. The fixed-point limit in §5

After the genus and loop reductions the two opposite branches $x,y$ of the moving marked bubble and the nine fixed attachments lie on a genus-ten normalization. The relevant eleven-flag list is $(3^4,2^7)$ at the first possible total 26. Both the central sphere and the opposite component remain stable when two of their marks bubble off. The unstable three-pointed outside case of [ExitAudit](ExitAudit.md) cannot occur.

Take the first nonzero order $n$ at the opposite collision of $x$ and $q_i$, retaining the full central variable $x$. Taking the coefficient in this independent parameter preserves the central pole bounds. The central weight-three differential has at most seven simple poles, all at ordinary sites. A pole against a three would give $(5,3,3)$ at ten and weight 25. Thus the ordinary order at $q_i$ is at most one if $b_i=3$ and at most zero if $b_i=2$, since in the latter case there are only six other possible poles. The stable central order is consequently at most seven or five, respectively. The two bubbles joined by the old $x,q_i$ edges have genus one. Their two exits are the new central edge and the opposite edge. The independent exit ideal bound of [ExitAudit](ExitAudit.md) therefore gives
$$
 n\ge5\quad(b_i=3),\qquad n\ge7\quad(b_i=2).
$$
Only the weaker uniform bound five is needed. The central bubble just used to obtain the bound and the later central bubble of $x,y$ need not coexist. The lower bound holds for the **whole central section** along the opposite divisor. It therefore persists when one subsequently extracts the $x,y$ central coefficient. That extraction is at stable order six, with all smaller powers zero by absence of a mutual pole. This avoids applying an order estimate to a nonintrinsic mixed derivative.

Here is a direct check on the sign and size of the correction at $p=q_i$. On the normalized nodal branch use $X$ at $x$, $Y$ at $y$, $q_i=(\delta,0)$, and $XY=t$. In the punctured family the bubble carrying the moving point has coordinate $r=X/u$, where $u,v$ are the coordinates of that point and $t=uv$. Its two node relations are
$$
 X(1/r)=u,\qquad Yr=v .
$$
As $\delta\to0$ insert the additional bubble with coordinate $w=X/\delta$, carrying $q_i$ at $w=1$. The new relations are $X(1/w)=\delta$, $w(1/r)=u'$ and $Yr=v'$. Hence on the conormal lines
$$
 u=\delta u',\qquad v=v',\qquad t=\delta u'v'
$$
up to regular invertible factors. Equivalently the old frame $dX$ at $x$ pulls back to $\delta\,dw$. The old attachment at $q_i$ is measured by the adjunction frame $dX/X=dw/w$ at $w=1$. This has **no** further power of $\delta$. The frame at the moving point is $dr/r$ at $r=1$ up to a unit. These are relative differentials. The Hodge determinant is unchanged under contraction of the rational chain. A simple discriminant equation in the complete linear system is $t$ times a unit even at the limiting ordinary node. The restriction to the net may have a multiple zero there, and the same $t$ already accounts for it.

In particular, with $f$ the old undivided $u^3v^3$ coefficient, the stable $u'^3v'^3$ coefficient on the opposite collision equals $\delta^3 f$ up to a unit. Lower transverse terms cannot contribute. The opposite bound gives $\operatorname{ord}_\delta f\ge2$ or $\ge4$ respectively. This is the mixed $uv$ coefficient after dividing by $t^2$ on the punctured branch, up to an invertible analytic function. One can check the same subtraction by dividing first. The opposite stable order then falls by two and the transformed $uv$ contributes one more power, for a total loss of three.

For the last identification one must avoid a choice of pencil complement that degenerates as $q_i$ is approached. On the non-base open let $L$ denote a member through $p$ and $J$ the volume-form identification of cotangent with tangent. With $m=a=2$ the divided pencil form is
$$
 s_p(L)=T_p(JD_pL,JD_pL)
$$
up to the fixed nonzero conventions on the constant lines. Indeed contraction of the exterior image of a linear form on $A$ against $JD_pL$ supplies $\det(D_p)$ times its value on $L$, in the determinant trivialization induced by evaluation. The determinant of $D$ in that trivialization is precisely the full jet determinant. Both factors cancel on taking the square. The right side now has intrinsic twist $4H+2H=6H$ and involves no local frame of $A$. This identity extends off the invertible locus and its right side makes sense at a base point. Along the normalized branch choose a nonvanishing generator of the kernel member $L$. Since $J(Y\,dX+X\,dY)$ is a unit times $X\partial_X-Y\partial_Y$ up to sign, the Hessian evaluated twice on this vector yields a nonzero unit times $XY$. Its coefficient is still a unit at the limiting ordinary node. The preceding vanishing of $f$ thus really gives $\ell(q_i)=0$ in $K(3H)$.

Finally, $H^1(\mathcal O_S)=0$ lifts a section of $Q$ to a global first jet, and $H^0(\Omega^1_S(H))=0$ makes this the jet of its projected global section. At a base point the image of $W$ is exactly the derivative plane by rank two. Vanishing at each $q_i$ forces the projected section to belong to $W$. Thus $\ell=0$ and divisibility by $B$ leaves twist one, as required. This confirms the exclusion of $(6,3,3)$ at ten.

## 5. Numerical and dependency checks

For the ten-flag tests the following table records the actual pencil degree in the connected case with no extra loop cost, the moving exponent, the divided transverse order used, and the final twist $c+2m-3a$.

| Raised entries | $m$ | $c$ | $a$ | Twist | Additional point |
|---|---:|---:|---:|---:|---|
| $(4,4,3)$ | 1 | 4 | 2 | 0 | The retained four rules out total 26. |
| $(8,3)$ | 3 | 8 | 5 | $-1$ | The unique degree-four term is $u^2v^2$. |
| $(7,4)$ | 3 | 7 | 4 | 1 | The eleven-flag $(4,4,3)$ is gone. |
| $(5,4,3)$ | 2 | 5 | 2 | 3 | Apply the Hessian line calculation. |
| $(6,5)$ | 3 | 6 | 4 | 0 | The eleven-flag $(5,4,3)$ is gone. |
| $(12)$ | 6 | 12 | 8 | 0 | All pairs through sum eleven are gone. |
| $(6,3,3)$ | 2 | 6 | 2 | 4 | Apply the fixed-point limit. |

The small-genus and elliptic bridge checks for $(12)$ are exactly [TwelveAudit §7](TwelveAudit.md). In positive genus deficit $e$ the fiber degree is at most $m-2e$, at most four in the twelve case and one in the other cases. The stated vanishing orders beat these degrees at a good singular member through a general point. A raised loop in $(6,3,3)$ instead leaves degree zero when $e=0$. Even an ordinary loop precludes the proposed quadratic term because in the eleven-flag list of total 26 a loop mate needs an ordinary zero of $12-2b$ against only nine possible simple poles. Divided order three then gives $6-9<0$ at degree zero or twist one at degree two.

In the eleven-flag $(4,4,3)$ test the extra zero at the second four is decisive. Ordinary order zero there would require the ten-flag $(8,3)$. In the $(5,4,3)$ test only the eight ordinary simple poles remain. For the three pairs of sum eleven, even ten simple poles cannot supply the largest degree. Componentwise smaller terms in each step are excluded in the order given in ElevenFlags. After the fixed-point result, at $(3^4)$ the three zeros against the other threes would require nine pole powers at seven ordinary sites. This gives the claimed minimum 27 at eleven. The subsequent cutoffs leave only $(3^5)$ at ten and 25, or at eleven and 27. These statements through §5 do not assert those symbols exist.

## 6. What is still missing in genus twenty

With the common **unmarked** sewing and lower-genus hypotheses of [GraphCutReview](GraphCutReview.md), the bouquet result kills the full difference of the paired forty-point weight-two sphere functions for arbitrary distinct points, before any double-pole extraction. This is stronger information than their cubic contractions alone. It does not by itself compare the two partition sections away from this locus.

For precision, if $F\ne0$ take the successive first nonzero nonseparating orders as in [Genus19Proof §1](../Notes/Genus19Proof.md), now in genus twenty. They satisfy $2\le m_1\le\cdots\le m_{20}$ and give a nonzero sphere symbol with the two weights $m_i$ on each pair. The all-two sequence is excluded. If the first nineteen equal two, the last $c$ must be at least six by §2. At a last-pair endpoint the mate collision has stable order at least $12c-12$ by the elliptic test just before the last cut. Each other collision has stable order at least $c$ since its node is also nonseparating before that cut. The thirty-eight ordinary poles have order at most two each. The degree condition gives $12c-12\le76$, so this subcase leaves only $c=6,7$. If an earlier order rises, there are at least two raised loops and this last single-loop argument does not exclude them. The order 84 list with two threes is one example still to test. This is a list of necessary conditions, with no claim of realization.

In particular, the square coefficient on the generic irreducible boundary is a section on the **two-pointed** genus-nineteen normalization. Its all-square specialization after nineteen more cuts vanishes. Injectivity of that operation has not been shown. The geometrically distinct **one-pointed** genus-nineteen primary problem would require its own marked estimates. Neither it nor unrestricted Moonshine recognition follows here.

## 7. An additional finite reduction for independent review

This part is a proposed extension. It uses the moving-line pencils of [Genus19Proof §§1,3](../Notes/Genus19Proof.md) as further inputs. It is independent of the fixed-point limit. I obtain
$$
  m_1=\cdots=m_{15}=2,\qquad m_{18}\le3,\qquad
  m_{19}\le4,\qquad m_{20}\le8 .
$$
Under these additional inputs, to prove global vanishing it would suffice to rule out a much shorter list of deeper ordered symbols.

For a plane model of degree $D$, move each selected pair by a separate general line and fix the remaining marks among simple base points. Use the normalized cover and collision degrees of Genus19Proof. The moving cost for a pair of order $a$ before interaction with other pairs is at most
$$
   2a(2-3/D)+(2a-12a+12)\,2/D.
$$
For two such pairs of orders $a_i\le a_j$ the four cross collisions cost at most $4a_i/D^2$ altogether because each has stable order at least $a_j$. All these are upper bounds for the degree **after** subtracting known zeros. Nonzero sections require a nonnegative upper bound. In particular the order $M$ on the next irreducible divisor subtracts $M$ times the pencil discriminant degree.

### Fifteen orders

Cut fourteen handles and put $M=m_{15}$. On the genus-six sextic pencil fix the first seven pairs and move the last seven. The individual moving cost is $4-a/3$ and the cross cost is at most $a_i/9$. The entire moving cost is at most 28. Indeed at order two throughout it is $70/3+42/9=28$. Each subsequent integral level occurs on a terminal segment of $k$ of the seven moving orders by monotonicity. It changes the bound by
$$
    -k/3+\binom{k}{2}/9 = k(k-7)/18\le0 .
$$
Thus $0\le72+14M+28-47M=100-33M$, giving $M\le3$. If $M=3$ and the first order is two, the fixed contribution is at most 40 instead of 42. This makes the bound $-1$.

The remaining possibility with $M=3$ has every one of the first fifteen orders equal to three. Fix five pairs and move nine. The upper degree is now
$$
 72+30+9\cdot3+\binom 92\cdot3/9-47\cdot3=0.
$$
Hence there is a collision of marks of distinct moving pairs with stable order **exactly three**. Otherwise the positive normalized cross collision degrees would force a strictly smaller upper bound. Take the first coefficient at such a two-point rational tail. The two old marks on the tail are replaced by one attaching point of weight three. Their mates remain as two more marks of weight three. There are twelve intact pairs. This extraction preserves the order three at the irreducible divisor and all collision floors for the intact pairs by independence of the corresponding nodes. This use of a single leading coefficient requires no two-tail exclusion of the kind proved in Genus19Proof §2.

Move eight of the intact pairs. Fix the other four pairs and the three isolated marks, eleven fixed marks in all. This is within the fourteen-point capacity on the sextic. The upper bound becomes
$$
     72+33+8\cdot3+\binom82\cdot3/9-47\cdot3=-8/3 .
$$
This rules out $M=3$ entirely.

### Eighteen and nineteen orders

For a plane quartic the individual cost is $6-5a/2$, and the cross cost at most $a_i/4$. For $r\le 18$ moving pairs, the bound is largest when all their weights are two. Increasing one terminal segment of size $k$ by one changes it by $-5k/2+\binom{k}{2}/4\le0$. The maximum is $r+\binom r2/2$.

After seventeen cuts take the smooth genus-three plane quartic pencil. Fix the first three pairs, all of order two, and move fourteen. Then
$$
    0\le36+12+14+91/2-27m_{18}.
$$
At $m_{18}=4$ the right side is $-1/2$, proving $m_{18}\le3$.

After eighteen cuts take a genus-two plane quartic with an ordinary node at a fixed point and blow up that point. On this surface the system $4H-2E$ uses the pullback $H$ of a plane line and exceptional curve $E$. Its members cover genus two. Indeed on a smooth genus-two curve take the complete series $K+p+q$ for general distinct points with $p+q\not\sim K$. It is a base-point-free net. By Riemann–Roch it fails to separate a length-two scheme $Z$ precisely when $Z\sim p+q$. This divisor is unique in its system. Thus the map is birational and identifies just $p,q$. The resulting integral plane quartic has arithmetic genus three and the two-branch singularity accounts for the full genus deficit one, giving an ordinary node.

The system on the blowup is very ample since $2H-E$ is the cubic scroll embedding. A Lefschetz pencil has twelve simple base points, Hodge degree two and discriminant degree $4+12+4=20$ by the blowup and Euler characteristic. No one-node fiber splits. An exceptional component meets the residual divisor in three points counted with multiplicity. For two positive plane degrees $a,4-a$ the intersection on the blowup is $a(4-a)-b(2-b)\ge2$ where $b,2-b$ are the multiplicities. The restricted system on a smooth member is complete by regularity and has degree twelve and projective dimension ten. A reduced transverse base divisor spans its hyperplane because another independent section cannot vanish on that whole divisor. Hence ten general prescribed base points are allowed by the same independent-evaluation and openness argument as in Genus19Proof. General moving lines avoid the blown-up point. The moving degrees and collision counts are unchanged from the smooth quartic case. In particular all quartic sections on a line lift, since one can correct the first jet at the fixed node by adding a multiple of that line times a cubic. Two general projected points determine the moving line.

Fix the first five pairs, all of order two, and move thirteen. This gives
$$
    0\le24+20+13+78/2-20m_{19}=96-20m_{19},
$$
hence $m_{19}\le4$.

### The remaining sequences

Write $k$ for the number of threes among $m_{16},m_{17},m_{18}$, $b=m_{19}$ and $c=m_{20}$. At the last-pair endpoint, the ordinary pole against a member of an earlier pair has order at most its earlier weight. The same degree test as in §6 gives
$$
 12c-12\le 2\sum_{i=1}^{19} m_i=2(36+k+b),\qquad
 b\le c\le 7+\left\lfloor (k+b)/6\right\rfloor\le8 .
$$
If $b=2$, then $k=0$ and §2 leaves only $c=6,7$. Otherwise $b=3$ or $4$ and $0\le k\le3$. These restrictions give at most 41 sequences, two with $b=2$, then $5+5+5+6$ with $b=3$ and $4+4+5+5$ with $b=4$. Further inequalities can narrow this list. These counts do not assert that any of the remaining coefficients are nonzero.
