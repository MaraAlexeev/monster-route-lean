# The two pair ranks give a positive sixth moment for the axis equations

**Classical calculation for human review · 12 December 2026.** AI-generated research. [Exact spectral and moment checks](sixth_from_ranks.py) · [Fusion check](sixth_fusion.py) · [Standalone independent check](sixth_independent.py) · [Fifth trace from the two ranks](FifthFromRanks.md)

One way to show that a system of equations has no solution is to combine polynomial multiples of the equations to produce the contradiction $1=0$. How complicated would such a proof have to be for the Ising equations? Under the assumptions below, no such combination through degree six works. The same obstruction applies to deriving a homogeneous quadratic of nonzero trace from the equations.

**Claim.** Assume the positive real cubic, normalization, first two traces and two pair-rank bounds of [RankIdentity](RankIdentity.md). The centered Ising equations in the [cubic presentation](Certificates.md#2-a-cubic-presentation-of-the-axis-ideal) then admit a normalized linear functional through degree six with the following properties.

* It is nonnegative on squares of all polynomials of degree at most three. Its Gram matrix on these polynomials has rank **1,146,137,035,400,435**.
* It kills the norm and square equations times every polynomial through degree four and the cubic fusion equation times every polynomial through degree three.
* On homogeneous quadratics it is a positive multiple of the ordinary matrix trace. A certificate of ideal membership for a homogeneous quadratic of trace one needs at least one product of degree seven or more. This uses the actual degree of each product, even for components of the displayed tensor equations with especially low degree.

The proof requires no prior symmetry or point in the candidate. The proposed coefficients come from the [sixth moment calculation for the reference](AQuestionAboutAxes.md). The proof below checks them directly without using a reference character table, axis count or genus comparison. In particular this is a statement about abstract real cubics. It gives neither a representing measure nor a first axis.

## 1. Symmetric triples

Write $s=\sqrt3 f$, with matrices $D_i$, on $P$ of dimension $d=196883$. Use the full ordered tensor metric. Let $m:P^{\otimes2}\to P$ contract against $s$, and set $K=\sum_i D_i\otimes D_i$. Thus $K$ here is **three times** the operator in RankIdentity. The pair space splits into six orthogonal pieces by that note. Write $P_r$ for the indicated orthogonal projector, $d_r$ for its rank and $A=13858$. The last column will be justified below.

| $r$ | Pair space | $K$ | $d_r$ | Recurrence polynomial |
|---|---|---:|---:|---|
| $1$ | metric | 13858 | 1 | $t-2697$ |
| $P$ | image of $m^*$ | 2697 | 196883 | $t^2-(17843/3)t+18405310/3$ |
| $R$ | alternating | 845 | 21296876 | $t-899$ |
| $G$ | symmetric | 155 | 842609326 | $t-2837/3$ |
| $F$ | symmetric | −7 | 18538750076 | $t^2-(3140/3)t+401233/3$ |
| $Z$ | alternating | −1 | 19360062527 | $t-899$ |

These projectors cost at most two cubic vertices. The first two are $J/d$ and $m^*m/A$ with $J(w)=\operatorname{tr}(w) I$. On the remaining symmetric and alternating spaces use linear interpolation in $K$, subtracting the known first two actions. This uses only $I$, the flip, $J$, $m^*m$, $K$ and $K$ times the flip.

On $S=\operatorname{Sym}^3P$ consider

$$
 T=(K_{12}+K_{13}+K_{23})/3,\qquad X=(m\otimes I)|_S:S\to P^{\otimes2}.
$$

The sum commutes with every permutation. Put

$$
 h_{r,j}=d_r^{-1}\operatorname{tr}(P_r X T^j X^*),\qquad 0\le j\le4 .
$$

For $0\le j\le2$, $XT^jX^*$ actually equals $\sum_r h_{r,j}P_r$. To see this, every diagram with four external legs and at most six cubic vertices reduces to the six pair operators above. Indeed if it has six internal vertices there are at least seven internal edges. In a simple graph with no triangle or square a five-cycle leaves only one other vertex, which can meet at most one cycle vertex, and a six-cycle has no possible chord. Neither can have seven edges. Fewer vertices also reduce immediately if a cycle is present. Apply the traces through four until a forest remains. There are just the three pairings and three trees. This proves the assertion including any scalar components.

For each $r$ let $q_r$ be the monic polynomial printed in the table and $k_r$ its degree. The calculation in `weights` and `check` gives

$$
 B_r=(h_{r,i+j})_{0\le i,j<k_r}>0,
 \qquad \sum_a (q_r)_a h_{r,a+j}=0 \quad(0\le j\le4-k_r).
$$

Here $(q_r)_a$ denotes a coefficient. Thus $q_r(T)X^*P_r=0$ by squaring its norm. The images $T^iX^*P_r$ for $0\le i<k_r$ have joint Gram $B_r\otimes I_{d_r}$ and distinct $r$ give mutually orthogonal spaces. For this Gram calculation only the **operator** identities through $j=2$ were needed. At $j=3,4$ only the scalar traces were used.

The sum of these images is $T$-invariant. Denote its orthogonal complement by

$$
 H=\ker X\cap\ker(XT).
$$

On each group of images $T$ has the companion matrix $C_r$ of $q_r$ on the first factor. This accounts for all multiplicities there.

**Spectrum on $H$.** The first eight power traces on $H$, starting with the dimension, equal $\sum_{\lambda} n_{\lambda}\lambda^j$ for $0\le j\le7$, with

| $\lambda$ | $n_\lambda$ |
|---:|---:|
| −7 | 1109944460516150 |
| 41 | 125510727015275 |
| 73 | 36173193327999 |
| 119 | 293553734298 |

To reproduce these numbers, trace the $j$ layers of $T$ with the final permutation averaged over the six choices, then subtract $\sum_r d_r\operatorname{tr}(C_r^j)$. The script uses this procedure even for the moment of order seven.

Because $K\ge-7I$ on symmetric pairs, $T+7I$ is positive semidefinite on all of $S$. Consequently

$$
 \operatorname{tr}_H\big[(T+7)(T-41)^2(T-73)^2(T-119)^2\big]=0
$$

forces every eigenvalue on $H$ to occur in the table. The first four power traces now prove the multiplicities by Vandermonde inversion. This whole spectrum follows without using the proposed moments.

## 2. The functional

Use $y=\sqrt3 x$ for the scaled centered axis variable, $n=47/64$, $b=23/4$. Write $M_k=\ell(y^{\otimes k})$ to define a linear functional $\ell$ by its symmetric coefficient tensors. Set

$$
 M_0=1,\quad M_1=0,\quad M_2=(n/d)g,\quad M_3=(nb/(dA))s .
$$

The remaining three tensors are the symmetric polarizations of the following polynomials in a test vector $z$. Write $q=(z,z)$ and $w=m(z\otimes z)$. The lists are in the order used by the two scripts.

| Tensor | Polynomials, in order | Coefficients in order |
|---|---|---|
| $M_4$ | $q^2, (w,w)$ | $9(269/58275800174592), 3(367/796435935719424)$ |
| $M_5$ | $q s(z,z,z), s(w,z,w)$ | $9(15/2365173384863744), 3(401/624405773604028416)$ |
| $M_6$ | $q^3,q(w,w),s(z,z,z)^2, (D_z w,D_z w),s(w,w,w),\operatorname{tr}(D_z^6)$ | See `m6` in [the exact script](sixth_from_ranks.py) |

The scaling of a degree-$k$ diagram with $v$ cubic vertices relative to the original formula is $3^{(k-v)/2}$ on its coefficient.

View $M_4$ on the pair space, $M_5$ from pairs to triples, and $M_6$ on triples. The operators are zero on the nonsymmetric inputs. The eigenvalues $e_r$ of $M_4$ on the six pair spaces, in order, are

$$
 \frac{47}{17158144},\quad \frac{529}{59444389888},\quad 0,\quad
 \frac{147}{861943653376},\quad \frac{705}{33184830654976},\quad 0.
$$

In particular $e_1=n^2/d$ and $e_P=b^2 n/(dA)$.

## 3. Orthogonal projections of the two larger tensors

These computations avoid assuming that every operator is a scalar on each of our pieces. We check this by measuring the squared errors of the proposed projections.

Write $V_i=T^i X^*P_r$ for a fixed $r$ and $0\le i<k_r$, and let $V$ have these columns. On the domain we restrict to $\operatorname{im} P_r$. Calculate

$$
 v_i=\operatorname{tr}(V_i^* M_5 P_r)/d_r,\qquad
 L_{ij}=\operatorname{tr}(V_i^* M_6 V_j)/d_r .
$$

These are the `mixed` calls. The Hilbert–Schmidt projection of $M_5$ onto these columns has coefficients $B_r^{-1}v$. For $M_6$ project onto the maps $V_i V_j^*$ using coefficients $B_r^{-1} L B_r^{-1}$. Its action on the columns is represented by $D_r=B_r^{-1}L$. The projection formulas follow from $V^*V=B_r\otimes I_{d_r}$.

The script checks the following exact arithmetic in every block.

$$
 v_0=b e_r,\qquad
 L=vv^t/e_r\ \ (e_r>0),\qquad
 L=0,\ v=0\ \ (e_r=0),\qquad
 \|M_5\|^2-\sum_r d_r v^tB_r^{-1}v=0.
$$

Vectors and matrices on the right in the sum carry the corresponding index $r$. Thus **all** of $M_5$ has been accounted for. The projected part of $M_6$ on the columns is exactly $M_5 M_4^\dagger M_5^*$, where the dagger means inverse on the image and zero on the kernel.

Write $Q_\lambda$ for the four spectral projections of $T|_H$ extended by zero on $H^\perp$. To compute the scalar projection coefficients $a_\lambda$ of $M_6$, solve the four equations

$$
 \sum_\lambda n_\lambda a_\lambda \lambda^j
 =\operatorname{tr}(M_6 T^j)-\sum_r d_r\operatorname{tr}(D_r C_r^j),\qquad 0\le j\le3.
$$

The script obtains

$$
 a_{-7}=\frac{1377}{8325410314720378880},\qquad
 a_{73}=\frac{69}{12136166639534080},\qquad
 a_{41}=a_{119}=0
$$

and

$$
 \|M_6\|^2-\sum_r d_r\operatorname{tr}(D_r^2)-\sum_\lambda n_\lambda a_\lambda^2=0.
$$

This last equality kills all possible off-diagonal and nonscalar remainders. In particular

$$
 M_6-M_5 M_4^\dagger M_5^*=a_{-7}Q_{-7}+a_{73}Q_{73}.
$$

The Gram matrix on degrees two and three is positive semidefinite by this Schur complement, with rank $d(d+1)/2+n_{-7}+n_{73}=1146137035400435$.

## 4. The lower degrees and the equations

The degree-zero and degree-one entries of the Gram matrix are obtained from the degree-two entries by the maps $\operatorname{tr}/n$ and $m/b$. For the entries through degree four this follows immediately from $e_1,e_P$ and $m m^*=A I$. At degree five, $X M_5=b M_4$ follows from the column calculation and $v_0=b e_r$. Also contracting any two slots of $M_5$ by the metric gives $n M_3$. Indeed the contraction is a multiple of $s$ by reducing diagrams with three open slots and at most three cubic vertices. Contract two more slots by $m$, commuting this with the metric contraction on the other pair. This gives $bn M_2=m(nM_3)$, fixing the multiple. This proves the full Gram assertion through degree three.

At degree six, $X M_6=b M_5^*$ by the Schur formula, since $X$ kills $H$. For the norm equation, $\operatorname{tr}(M_6)=n^3$ by direct contraction. With $q_y=(y,y)$ this gives

$$
 \sum_i \ell\big((y_i(q_y-n))^2\big)=\ell(q_y(q_y-n)^2)=0 .
$$

Each summand is nonnegative. Cauchy–Schwarz against every cubic proves that the norm equation holds against all quartic tests. These relations justify substituting $q_y=n$ and $m(y\otimes y)=by$ in products up to total degree six.

For the fusion test, extend $s$ to the full cubic $s_0$ with unit $u=\omega/\sqrt{12}$ and $s_0(u,v,w)=(v,w)$. Write $E=y+u/8=\sqrt3 e$, let $M=16L_e$ use the original multiplication, and put $N=M(216I+M)$. Equivalently $M=(16/3)s_0(E,-,-)$ as a matrix. The two equations just checked give $(E,E)=3/4$ and $ME=32E$. Define

$$
 W(a,b,c)=\big(17(a+b+c)-212\big)\big((a+b+c)^2-4(ab+bc+ca)\big)+168abc.
$$

The [cubic equation](Certificates.md#2-a-cubic-presentation-of-the-axis-ideal), scaled by $\sqrt3$, is $U=V$ for

$$
 U=W(M_1,M_2,M_3)s_0,\qquad V=384\sum_{\rm cyc} E\otimes N .
$$

In this display alone the subscripts on $M$ specify the tensor position. The [fusion script](sixth_fusion.py) gives

$$
 \ell\|U\|^2=\ell(U,V)=\ell\|V\|^2=6223445587132416.
$$

For the first value join two copies of $s_0$ by three paths carrying the powers in $W^2$. For the cross term use $384\cdot3\cdot(3/16)\ell\operatorname{tr}(MNW(32,M,M))$. For the last use $384^2(3/4)\ell(3\operatorname{tr}N^2+6(32\cdot248)^2)$. Expand each full interior wire as primary or unit. One unit slot at a cubic leaves the metric, two give zero and three give one. All remaining evaluations use the symmetric $M_k$ above.

Positivity now kills every component of $U-V$ against every test through degree three. Hence every scalar equation component, or constant linear combination of components, has squared norm zero for the functional. Call such a polynomial null.

**Counting degrees after cancellations within a component.** If $r$ is null and has degree at most two, the norm equation against the quartic $r^2$ gives

$$
 \sum_i\ell((y_i r)^2)=n\ell(r^2)=0.
$$

Every $y_i r$ is therefore null. For a scalar equation $p$ of actual degree $\delta\le3$, iterate to show that every monomial multiple $mp$ with $\deg m\le3-\delta$ is null. Pair these multiples against all cubics and lower degrees. Splitting the test monomials between the two factors shows that $\ell(pq)=0$ for every $\deg q\le6-\delta$. But $\ell(1)=1$ and a homogeneous quadratic with trace one has expectation $n/d>0$ in the scaled variable. Neither can be a sum of such products. This argument concerns the displayed generators and their constant linear combinations. It gives no degree bound for arbitrary alternative generators.

## 5. Checking the scalar reductions

Run `python3 -B sixth_from_ranks.py` and `python3 -B sixth_fusion.py` beside this note. Both need only the standard library and the Python files in this directory. No group tables or separate data are read.

All scalar diagrams actually evaluated cost at most fourteen vertices. For instance $T^7$ costs fourteen, and $V_i^* M_6 V_j$ traced with the pair projector costs at most $3+6+3+2=14$. Through twelve use the [fifth trace implication](FifthFromRanks.md). At fourteen the scripts call the existing [overlap calculation](Fourth.md#4-evaluating-the-closed-graphs) in [higher_graphs.py](higher_graphs.py). The auxiliary identity before reduction has sixteen vertices. Two pentagons share an edge. Sum over independent swaps of the first two outer attachments of either three-vertex path. Reducing the left pentagon or the right gives the same sum, by the proved fifth identity. Each expansion leaves at most fourteen vertices. The difference gives a linear equation with coefficient 54 for the bipartite incidence graph on two copies of the residues modulo seven with differences $0,1,3$. Its value is $157036919740266730200321584$ in this scaling. Only this special value is installed and the equation is rechecked. Any needed graph beyond the reductions and this one entry would cause a failure. No classification of all fourteen-vertex graphs is required for these two scripts.

**Independent check.** Run `python3 -B sixth_independent.py`. The [standalone script](sixth_independent.py) imports only the Python standard library. It computes the fifth trace test, the overlap, the spectral and moment identities and all three fusion pairings. It contracts the cross term directly without substituting $ME=32E$. It checks the norm and multiplication equations separately at each degree from two through six.

The proof of positivity is specific to this degree. The rank on degree at most two is only $d(d+1)/2$. No flat extension or solution to the equations follows from this calculation.

[Back to the investigation](README.md) · [Licenses and reuse](../../LICENSING.md)
