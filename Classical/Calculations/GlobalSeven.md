# A second operator on commutator outputs

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research mathematics for review, December 15. Assume the positive real table and four mixed primary traces of [Foundations](../Reconstruction/Foundations.md). The repeated fifth follows there. No vertex algebra input is needed.

**A nonzero stress of charge at most 0.70337 forces at least three orthogonal stress pieces.** In fact, at charge at most $7/10$ its complementary endpoint has dimension at least 1,570, including the complementary stress. I do not prove the existence of a stress that small. The calculation also gives **two mixed sixth-degree identities**, with no charge restriction. Their proofs use the full space of commutator outputs. The moment method itself has a strict feasibility control below.

## 1. Normalizations

Use $j=\omega/2$, $P=j^\perp$, $X=F_x$ for primary multiplication by $x\in P$, and $L_x$ for full multiplication. Put
$$
 \mathcal L=\operatorname{span}\{[L_x,L_y]\},\qquad \Pi:\mathfrak{so}(P)\to\mathcal L
$$
for the orthogonal projector. We use **Hilbert–Schmidt** metric, so $x\wedge y$ corresponds to $(xy^t-yx^t)/\sqrt2$. We extend skew operators by zero on $j$. Define
$$
 W_x y=[L_x,L_y]/\sqrt{564}=\sqrt{282}\Pi(x\wedge y),\qquad
 T_x Z=\frac{141}{26}\Pi(XZ+ZX),\qquad T_{x+t j}=T_x+3t I.
$$
Here $W$ ignores scalar input parts. The skew projector formula in Foundations implies $\dim \mathcal L=21,296,876$, $W_x^*W_x=L_{x^2}-L_x^2$, and $W_x^* Z=-\sqrt{564}\,Zx$ for $Z\in\mathcal L$. The [transport equation](SelectionPI.md) with its [audit](FlowAudit.md) gives
$$
 T_x W_x y=W_{x^2}y+W_x(xy) \tag{1}
$$
also on full inputs.

## 2. Two matrix identities

For primary $x$ define the following self-adjoint endomorphisms of $\mathcal L$.
$$
 I_x=\|x\|^2 I,\quad U=T_{x*x},\quad A=T_x^2,\quad M=W_x W_x^*,\quad
 D(Z)=\Pi(X^2Z+ZX^2),\quad E(Z)=\Pi(XZX).
$$
Then
$$
 \boxed{564D=25 I_x+17 U+5 A+\tfrac{121}3 M,\qquad
 564E=-I_x-5U+7A-29M.} \tag{2}
$$

Here is a finite proof by scalar contractions. Take a standard real Gaussian $x$ in $P$ with independent variance-one coordinates. Form the Gram matrix of the six endomorphisms in the indicated order using $\mathbb E\operatorname{tr}(B C)$. Its upper triangle is

| | $I_x$ | $U$ | $A$ | $M$ | $D$ | $E$ |
|---|---:|---:|---:|---:|---:|---:|
| $I_x$ | 825537394812762580 | 0 | 222889184419487820 | 2364871983230640 | 116214170012802160/3 | 3543114939414700/3 |
| $U$ | | 10458891629412304 | 5827937737214736 | 117736115903328 | 375336057436496 | −79325751849760/3 |
| $A$ | | | 144859573604557188 | 176604173854992 | 11352350097614864 | 1341962094121532 |
| $M$ | | | | 742955490010656 | 163071286969552 | −41246511624240 |
| $D$ | | | | | 778628316609213512/423 | 25591984802302880/423 |
| $E$ | | | | | | 7155791076923788/423 |

The [exact script](global_sixth.py) checks all entries and multiplies the matrix by each of the two coefficient vectors in (2). Both products vanish. Thus each residual has expected squared norm zero. Since the Gaussian has full support and all maps are polynomial, both identities hold everywhere.

For reproducibility, compute each entry by a trace on $P\otimes P$ with $(1-\mathrm{flip})/2$. Use a cyclic sequence of letters, one per factor except that $A$ gives two $T$ letters. Before each letter insert
$$
 \Pi=\frac{1+\sum_i (\sqrt3 F_i)\otimes (\sqrt3 F_i)}{846}
$$
on the skew part. These are all the projectors required by idempotence and cyclicity. For $I_x$ use $\|x\|^2$ times identity. For $T$ use $141/26$ times $X$ on either one of the two factors, summed. For $U$ replace $X$ here by $F_{x*x}$. For $D$ use $X^2$ on either one, summed, and for $E$ use $X$ on both. For $M$ use $282\,xx^t$ on either one, summed. The last prescription follows since $xx^t\otimes I+I\otimes xx^t$ restricts to $(x\wedge -)(x\wedge -)^*$ on the exterior square.

Join the four $x$ slots in the three possible pairings and add. Each remaining closed contraction has at most twelve cubic vertices in the scaling $\sqrt3 f$. Suppress degree-two vertices, multiplying by 196,883 for a circle. The [short graph procedure](../AxisMoments/higher_graphs.py) applies two-, three- and four-cycles by the primary trace rules, and exchanges attachments on five-cycles using antisymmetry after subtracting the fifth formula. Concretely a swap changes the scalar $v$ to $v'$ with $v+v'$ given by the two lower expressions. A path to a shorter cycle or two paths of opposite parities to the same graph determines $v$. No sixth law, reference eigenvalues or exceptional fourteen-vertex value are installed. The coefficient conversion divides by $\sqrt3$ for every occurrence of $F$ outside the projectors, including twice per $F_{x*x}$.

## 3. Full multiplication and the two mixed sixth formulas

The full operator $L_x$ on a primary input has extra column $x/\sqrt3$ from the unit-length scalar direction. Thus $\Pi [L_x,[L_x,Z]]$ is $(D-2E)(Z)$ plus the compression of $\{xx^t,Z\}/3$, which contributes $2M/3$ **after** multiplication by 564. Since $T_{x^2}=U+I_x$, (2) gives
$$
 564\Pi[L_x,[L_x,Z]]
 =\left(27T_{x^2}-9T_x^2+99M\right)Z . \tag{3}
$$
It holds for all full $x$ because adding $tj$ to $x$ changes neither side. In particular the right side is positive semidefinite along the full flow.

Take a stress $e$ with $c=2\|e\|^2$, $t=c/12$, $x=e-tj$, $u=\|x\|^2=3t(2-t)$ and $x*x=(2-2t)x$. For this paragraph let $S=T_e$ and $M=W_eW_e^*$. Then
$$
\begin{aligned}
 564\Pi[L_e,[L_e,Z]]&=(9S(6I-S)+99M)Z,\\
 564\Pi(L_e Z L_e)&=\left(7S^2+(72t-10)S+(24t+288t^2)I-29M\right)Z .
\end{aligned} \tag{4}
$$
In the second equation the primary block is $E+t(26/141)T_x+t^2 I$ before multiplying by 564. Substitute $T_x=S-3t I$.

On $H=\operatorname{im}W_e$ the eigenvalues of $S$ are exactly $2+h$ for all the interior energies $0<h<2$ of $L_e$, counted with multiplicity. Indeed $W_e^*W_e=L_e(2I-L_e)$ and (1) intertwines $2I+L_e$ with $S$. On $H^\perp=\{Z\in\mathcal L:Ze=0\}$ we have $M=0$. The first equation in (4) proves **$0\le T_e\le 6I$** there, hence on the whole space. More precisely
$$
 \{Z\in\mathcal L:[L_e,Z]=0\}=\ker T_e\oplus\ker(6I-T_e).
$$
For this last equality apply (4) and use that the left operator has quadratic form $564\|[L_e,Z]\|_{\rm HS}^2$. In particular it is enough to find a new skew operator commuting with $L_e$ to force an extreme eigenvalue here. Such a skew operator need not be a commuting primary input.

Now take $y$ unit of interior energy $h$ and write $Y=L_y$ in a **full** orthonormal energy basis with energies $h_i$. Set $r=h(2-h)$, $d_{ij}=h_i-h_j$. We have $Z=[L_e,L_y]$, $Z_{ij}=d_{ij}Y_{ij}$, $\|Z\|^2=564r$, $S Z=(2+h)Z$, $MZ=r Z$. Pair both equations in (4) against $Z$ and divide by 564. The result is
$$
\boxed{\begin{aligned}
 \sum_{i,j}Y_{ij}^2d_{ij}^4 &=r(72+108r),\\
 \sum_{i,j}Y_{ij}^2d_{ij}^2 h_i h_j
 &=r(8-40h+36h^2+168t+72th+288t^2).
\end{aligned}} \tag{5}
$$
At either endpoint both sides vanish by commutation. Both sums count ordered pairs. For $0<c<24$, if deleting just the unit directions along $e,\omega-e$, subtract from the first sum
$$
 2\left(\frac{h^2(2-h)^4}{6t}
 +\frac{(2-h)^2h^4}{6(2-t)}\right)
$$
and from the second $2h^3(2-h)^2/(3t)$. These subtractions account for the symmetric pairs with one index on a chosen line. Other copies of the endpoints remain. For example at $c=1/2,h=1/2$ the full second sum and its subtraction are both $9/2$.

## 4. A lower bound on an endpoint dimension

For any primary input $x$ the transport has the following moments.
$$
\begin{array}{c|l}
 i&\operatorname{tr}_{\mathcal L}(T_x^i)\\\hline
0 &21,296,876\\
1 &0\\
2 &5,750,004\|x\|^2\\
3 &3,204,036(x*x,x)\\
4 &3,635,388\|x\|^4+2,166,048\|x*x\|^2
\end{array}
$$
For an independent check after (2), replace every square $T_x^2$ by $(564D-25I_x-17U-121M/3)/5$. This reduces each trace to at most two letters. Use the same two tensor factors and projector as in §2 but leave all $x$ slots open. Cycles through length four suffice in every contraction, with the only remaining trees a metric, a cubic or two cubic vertices joined along one edge. [The open check](global_seven.py) asserts this at each reduction and verifies the three coefficients of degrees three and four separately. For example the traces of $T_x$ against $D,I_x,U,M$, divided formally by $(x*x,x)$, are $9698412/47,0,5750004,64728$ respectively.

Suppose now $0<c<1$. The stress $e$ has $B_2(e)=\mathbb R e$. Otherwise the unit of that endpoint allows a further split by the centered cubic as in [CommutingRank](CommutingRank.md), contradicting the minimum allowed charge $1/2$ for both pieces. Write
$$
 k=\dim B_0(e)-1 .
$$
With $x=e-tj$ as in §3, the $i$-th trace $R_i$ of $S=T_e$ restricted to $H^\perp$ is
$$
 R_i=\operatorname{tr}_{\mathcal L}(T_x+3t I)^i
    -\operatorname{tr}_P (F_x+(2+t)I)^i+(4-t)^i+k\,2^i.
$$
Indeed the line $x$ of $F_x$ would contribute $(2-2t+2+t)^i$. Of the remaining eigenvalues only the $k$ extra zero-energy states fail to contribute to the row image $H$. Thus after subtracting $k\,2^i$ from each term the five values are
$$
\begin{aligned}
 &21099994,\\
 &5307812c-393762,\\
 &1209992c^2+2807064c-787516,\\
 &253952c^3+1747656c^2+2992392c-1575000,\\
 &49712c^4+661248c^3+3175872c^2+3744000c-3149872 .
\end{aligned}
$$

The matrix $(R_{i+j})_{0\le i,j\le2}$ is positive semidefinite by sums of squares. Increasing the parameter $k$ preserves this since its coefficient is $(1,2,4)^t(1,2,4)$. The exact open check also verifies two strict determinant tests. For each proposed pair $(C,K)$ below, substitute $c=(1/2+C z)/(1+z)$ and $k=K$. The determinant has degree at most six in $c$ by the displayed degrees. After multiplying by $(1+z)^6$ all seven coefficients are strictly negative. The test includes both endpoints.
$$
\begin{array}{c|c|c}
 C& K&\text{Consequence whenever }c\le C\\\hline
 70337/100000&0 & \dim B_0(e)\ge2\\
 7/10&1568 & \dim B_0(e)\ge1570
\end{array}
$$
In the second case the exact real threshold at $c=7/10$ is $k\ge6701164869672371978/4271128540588369$. Even the first conclusion splits the complementary stress once more. Taking a nonzero linear combination of two pieces perpendicular to $j$ then gives a primary square annihilated by the third.

**Controls.** The determinant at $k=0$ changes sign between $0.70337$ and $0.70338$. At $c=1,k=0$, both $(R_{i+j})_{i,j\le2}$ and $(6R_{i+j+1}-R_{i+j+2})_{i,j\le1}$, with indices starting at zero, are positive definite. The second test uses the full bound $0\le S\le6$. Thus these two tests alone do not rule out trivial endpoints there. This checks scalar moments only. The output list and a table realizing it have not been constructed.

## 5. Three strictly interior levels determine a sum of squares on each level

Assume exactly three different $h\in(0,2)$ occur. Either endpoint can be called the first part, with its charge $c$ and $t=c/12$. Put $A=B_2(e)$, $A'=A\ominus\mathbb R e$ and $k=\dim A'$. For an orthonormal basis $v$ of $A'$, we have
$$
 \boxed{\left.\sum_v L_v^2\right|_{B_h}
        =\frac{k h(11h-6t)}{6t(30t+11)} I_{B_h}.} \tag{6}
$$
In particular if $k>0$, every interior energy is at least $6t/11$. If the other endpoint also has an extra direction, every interior energy is at most $(10+6t)/11$. These statements hold for all vectors of each level, even in the presence of repeated eigenvalues.

Here are the details. Use $L_i$ for the power sums of $h$ after removing just the two stress lines. They are given through $i=5$ in [TwoEnergies](TwoEnergies.md). Write $G_i=2L_{i+1}-L_{i+2}$, and let $P(z)=z^3+bz^2+d z+o$ have the three interior energies as its roots. Then
$$
 o=-(G_3+bG_2+dG_1)/G_0,\qquad
 K=\tfrac12(L_4+bL_3+dL_2+oL_1)=kP(2).
$$
Indeed the first weighting deletes both endpoints and the second deletes the zero endpoint.

For a unit $y$ at interior energy $h$ use $M_{ab}=\sum_{ij}Y_{ij}^2 h_i^a h_j^b$ in the full basis of (5). These moments are symmetric in $a,b$. Those of total degree through three follow from the trace identities through five. Explicitly for $M_{00},M_{10},M_{20},M_{11},M_{30},M_{21}$ substitute $L_e=L_x+t I$ in $\operatorname{tr}(L_e^aY L_e^bY)$ and use the full primary formulas with $x*x=(2-2t)x$, $x*y=(h-t)y$. For the fifth trace trees only the component of $y*y$ along $x$ matters, since all other leaves are $x$. The [symbolic check](global_three.py) performs these substitutions.

If one of the two indices is an endpoint, a nonzero entry forces the other to be at energy $h$. Indeed multiplication by an endpoint vector commutes with $L_e$. Consequently $\sum_{ij}Y_{ij}^2 P(h_i)(h_j-h)=0$. Calling the second and first right sides of (5) $q,w$ respectively gives all remaining fourth moments.
$$
\begin{aligned}
 M_{31}&=h(M_{30}+bM_{20}+dM_{10}+oM_{00})-bM_{21}-dM_{11}-oM_{10},\\
 M_{22}&=M_{31}-q/2,\qquad
 M_{40}=M_{31}+w/2+3q/2.
\end{aligned}
$$
Set $J=M_{40}+bM_{30}+dM_{20}+oM_{10}$. Taking the remainder in $h$ modulo $P(h)$ gives the simple identity
$$
 (30t+11)(3t J-P(2)h^2)\equiv K h(11h-6t)\pmod{P(h)} .
$$
Both this and its complementary formula are checked with $b,d,t$ symbolic. Now $J=2P(2)\sum_{v\in\mathcal B_A}\|v y\|^2$. The direction $e/\sqrt{6t}$ contributes $h^2/(6t)$. Subtract it and divide by $6tP(2)$ and $30t+11$ as in the congruence. Polarization proves (6).

### 5.1. A dimension and charge restriction

For unit $v\in A'$ the trace of $L_v$ on each block is zero and the trace of $L_v^2$ on each block is independent of $v$. In fact both operators vanish on $B_0(e)$, and the four traces after multiplying by $L_e^i$ for $0\le i\le3$ determine the four remaining block traces by Vandermonde. For the first operator the mixed words vanish by orthogonality, and for the second their values use $\|v\|=1$, $ev=2v$ and $v\perp j,e$ only.

Suppose $k>0$. Summing (6) over the interior blocks and dividing by $k$ leaves
$$
 \operatorname{tr}_A L_v^2
 =4620-\frac{11(L_2-4k)-6t(L_1-2k)}{6t(30t+11)}.
$$
The normalized unit direction in $A$ contributes two off-diagonal entries of size $2/\sqrt{6t}$. Thus for the slice $B_v$ of the cubic restricted to $A'$,
$$
 \operatorname{tr} B_v=0,\qquad
 \|B_v\|^2_{\rm HS}
 =\frac{2\left(2(44-c)k-(c+4)(5c+22)\right)}{c(5c+22)}.
$$
Hence
$$
 k\ge\frac{(c+4)(5c+22)}{2(44-c)}>1.
$$
No endpoint has dimension two. At $k\ge3$ [the endpoint bound](TwoEnergies.md) already gives $c>6/5$ since $F(6/5)<3$.

If $k=2$, let $p$ be the positive maximum of the restricted cubic, allowing zero if it vanishes. At a maximizing unit $v$ the symmetric trace-free matrix $B_v$ has eigenvalues $p,-p$. The two pieces obtained from the plane $\langle e,v\rangle$ have charges $s,c-s$ with $1/2\le s\le c/2$, so
$$
 p^2=\tfrac12\|B_v\|_{\rm HS}^2
 =\frac{8(c-2s)^2}{c s(c-s)}
 \le \frac{16(c-1)^2}{c(c-1/2)} .
$$
The difference of the last upper bound and the explicit value from the internal trace factors as
$$
 \frac{(5c-6)(34c^2+135c-132)}{c(2c-1)(5c+22)} .
$$
Here $c\ge1$ already by the existence of two pieces. The quadratic is strictly positive in this range. Thus **every endpoint of dimension greater than one has charge at least $6/5$**, with an axis at equality. This consequence concerns exactly three interior energies. It does not apply with a fourth level present.

### 5.2. Failed tests and what remains

Once those row equations have been imposed, the symmetry of the remaining aggregated interior tensor gives no further algebraic equation in $b,d,t$ in my test. [The computation](three_int2.py) removes both endpoint contributions by $P$ and $zP$, then compares the moments with all three powers in $\{0,1,2\}$ after exchanging the first two positions. All nine comparisons cancel identically. This test precedes positivity or integrality and does not solve the three-interior classification.

The quadratic transport identities give no monotonicity of the least eigenvalue along the primary cubic flow by themselves. Indeed for $\dot x=x*x-(x*x,x)x$ equation (3) gives
$$
 \dot T_x=\tfrac13 T_x^2-I-(x*x,x)T_x
       +\tfrac{564}{27}\Pi[L_x,[L_x,\cdot]]-\tfrac{11}3 M
$$
on the unit sphere. The two final operators have opposite signs. On $\ker M$ one is gone, but the kernel moves. The exact transport preserves row rank and does not supply a rank drop. In particular none of this forces the first nonzero singular primary square unconditionally.
