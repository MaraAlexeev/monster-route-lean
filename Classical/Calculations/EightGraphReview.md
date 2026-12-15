# Independent check of the charge-eight graph

[Research papers](../Papers/README.md) · [Supporting calculations](README.md) · AI-generated working note for review

Research calculation, 15 December. I checked [EightAxes](EightAxes.md) §§2–3 from its stated trace data and [Foundations](../Reconstruction/Foundations.md). Those sections pass. The following also determines the whole peak geometry inside the 156-dimensional algebra and gives an elementary abelian sign group on the full algebra. No recognition theorem or reference table is needed for these deductions.

## 1. Audit of the peak argument

Write $j=e/2$, $V=A\cap j^\perp$. Here $j$ is the identity on $A$ and acts by $1/4$ on $H$. The trace of a word of length three in symmetric matrices is fully symmetric by transposition and cyclicity, so ordinary polarization is valid. The nonunit restriction of the cubic tensor has squared norm $155(44-2)=6510$.

For a basis $a_i$ of $A$ starting at $j$ and $B_i=L_{a_i}|_A$, the tetrahedron identity can be checked entrywise. The $(k,l)$ entry of $\sum_i B_i B_m B_i$ is $\operatorname{tr}(B_kB_mB_l)$, by symmetry of all three cubic tensors. Pair with $B_m$ and sum over $m$. The resulting tetrahedron has value $156+3\cdot155\cdot44+20\cdot6510=150816$. The squared norm of $\sum_i B_i^2$ is $156^2+155\cdot44^2=324416$. Hence the sum of $\Delta_A$ is $173600$, precisely ten times the gap sum $156^2-(156+155\cdot44)=17360$. Thus (2) makes the sum of the nonnegative $\Delta_H$ zero.

Only **after** simultaneous diagonalization on $H$ does the norm of $u_i=P_A(y_i^2)$ equal $\operatorname{tr}(P_A L_{y_i}^2)$ for a unit joint eigenvector $y_i$. Each $a_k y_i$ is a scalar multiple of $y_i$, so equality follows by summing their squared norms. This distinction rules out an otherwise possible circular use of (1). The eigenvalue functional is linear in $a$. There is no requirement that it preserve products.

With $u_i=j/4+v_i$, the cubic mean is
$$
 \frac{1}{64}+\frac34\frac{15}{16}+\frac{64\cdot6510}{126976}
 =\frac{23}{32}+\frac{105}{32}=4.
$$
Each unit $u_i$ is a global maximizer by the independently proved ceiling. These peaks lie in $A$ and the 4-eigenspace of $L_{u_i}$ is the peak line. Therefore the eigenvalues on $H$ lie in $\{0,1/8,1\}$. For **any** peak $u\in A$ we have $(u,j)=1/4$ by pairing $u^2=4u$ with $j$. Thus the same first and second traces on $H$ apply to this $u$,
$$
 \operatorname{tr}_H L_u=126976/16=7936,\qquad
 \operatorname{tr}_H L_u^2=126976/256+768\cdot15/16=1216.
$$
The multiplicities for $0,1/8,1$ are $65280,61440,256$. Since $L_u y_i=(u,u_i)y_i$ and both vectors are unit, the last multiplicity proves that every such $u$ occurs, exactly 256 times. Thus the 496 points constructed in §3 exhaust **all** peaks in $A$. Each has 240 neighbors at angle cosine $1/8$ and 255 perpendicular points. The perpendicular pair conclusion uses none of the extra geometry below.

## 2. The multiplication and the graph

Write $X$ for these 496 points and $D$ for their $0,1$ adjacency matrix at overlap $1/8$. The first two moments divided by 256 give
$$
 \sum_{u\in X}u=124j,\qquad
 \sum_{u\in X} uu^t=3I_A+28jj^t.
$$
Thus $X$ spans $A$. Its Gram matrix is $G=I+D/8$, and $G^2=3G+(7/4)J$ where $J$ is all ones. Consequently $D^2=128I+8D+112J$, giving the strongly regular parameters $(496,240,120,112)$.

There is a useful way to obtain line closure. For $u\in X$, the full sign $\tau_u$ negating the $1/8$-space of $L_u$ is an automorphism by Foundations. It preserves $A,H$ and acts diagonally on the joint eigenbasis of $H$. Conjugating $L_a|_H$ by it does nothing, hence $L_{\tau_u a}|_H=L_a|_H$ for $a\in A$. The action is faithful by the spanning identity. Thus $\tau_u$ fixes $A$ pointwise. In particular the only eigenvalues of $L_u$ on $A$ are $4,1,0$.

On the fixed algebra of $\tau_u$, negating the 1-space of $L_u$ also defines an automorphism $\sigma_u$. Indeed the zero-space preserves all energies by Norton equality, and the cubic on the 1-space vanishes by the zero diagonal block in the $v=b$ calculation of Foundations §3. The peak line itself preserves every space. These facts kill all cubic entries odd in that 1-space. This sign preserves $A$ and its peaks.

For adjacent $u,v$ the projection of $v$ to the 1-space is $uv-u/2$. Therefore
$$
 w=\sigma_u(v)=u+v-2uv=\sigma_v(u)
$$
is another point. Pairing with $u,v$ gives $1/8$ in both cases. Applying the same signs again shows that each edge belongs to a distinguished triple with the same rule on every pair. For perpendicular $u,v$ we have $uv=0$ by Norton since $(u^2,v^2)=0$. Thus the graph and the distinguished triples determine all products of the spanning set.

## 3. Binary geometry without graph classification

For any distinguished triple a point cannot see exactly one member. If it misses $u$ it is fixed by $\sigma_u$ and has equal adjacency to the other two. Let $n_i$ count points seeing exactly $i$ members. The single and pair incidence sums give
$$
 n_1+2n_2+3n_3=3\cdot240,\qquad n_2+3n_3=3\cdot120.
$$
Thus $n_1=3n_3$ and both vanish. The three adjacency rows add to zero over $\mathbb F_2$.

Take the binary vector space $T$ freely generated by $X$ modulo just the distinguished triple relations $u+v+w=0$. In the remainder of this section sums of labels are binary. Adjacency defines an alternating form $B$ on $T$ by the row relation. The 496 generator rows are distinct by their intersection counts; hence all generators are distinct in $T$. Adjacent generators have sum in $X$. Let $W$ consist of all sums $w=u+v$ of distinct perpendicular generators. Their rows have weight $2(240-112)=256$, so $W,X,\{0\}$ are disjoint.

Here is the key closure assertion. If $y\in X$ and $B(y,w)=0$ then $y+w\in X$. For $y=u,v$ this is immediate. If $y$ sees both then add $u$ and then $v$, using the adjacent sum rule twice. If $y$ misses both and is distinct from them, there is a common neighbor $t$ of $u,v,y$. In fact there are exactly 48. For $u,v,y$ pairwise perpendicular put $u'=u-j/4$ and likewise for the others. The primed vectors have pairwise overlap $-1/16$ and $(u'v',y')=1/32$ by the zero products and the unit rule. Therefore
$$
 \operatorname{tr}_H L_uL_vL_y
 =126976/16^3-3\cdot768/16^2+64/32=24.
$$
Each common neighbor contributes $256/8^3=1/2$ and all other vertices contribute zero. Now $t$ and $t+w$ are points by the previous case. They miss each other and both see $y$, so the same adjacent sum rule gives $y+w$.

For $B(y,w)=1$, the point $y$ sees just one of $u,v$, and adding it to that one shows that $y+w\in W$. Hence $\{0\}\cup X\cup W$ is closed under translation by every generator and exhausts $T$. Each $w\in W$ has exactly $496-256=240$ ordered representations as a perpendicular pair, by the closure assertion. Thus
$$
 |W|=496\cdot255/240=527,\qquad |T|=1+496+527=1024.
$$
All nonzero elements have positive row weight, proving nondegeneracy of $B$. The indicator $Q$ of $X$ satisfies $Q(a+y)=Q(a)+Q(y)+B(a,y)$ for every $a\in T$ and generator $y$ by the rules just proved. Iterating proves polarization on all of $T$. This is a nondegenerate quadratic space of dimension ten of plus type, with 496 nonsingular labels. The triples are exactly the adjacent binary lines. The entire metric multiplication on $A$ is determined up to isomorphism by these data because the Gram matrix fixes the relations among the spanning real vectors.

For example, any maximal totally $B$-isotropic space through a nonsingular label has dimension five. Its quadratic form restricts to a nonzero linear functional. The 16 points on which this functional is one are pairwise perpendicular. Their **real** sum is $4j$ by comparing its squared norm and its pairing with $j$. Their charge-half axes therefore sum to $e$.

## 4. The signs realize this same ten-dimensional group on the whole algebra

All full signs $\tau_u$ commute because each fixes all of $A$. In order to show $\tau_u\tau_v=\tau_w$ on a distinguished triple, it is important to check the energy-one block $U$ as well as $H$.

Write $P_u$ for projection onto the negative space of $\tau_u$ in the full algebra. It has rank 96256. The overlap formula for peaks with $t=(u,v)$ and $d=\|uv\|^2$ is
$$
 P_u=\frac{64}{7}(L_u-L_u^2+12uu^t),\qquad
 \operatorname{tr} P_uP_v=\left(\frac{64}{7}\right)^2
 \left(\frac{1127}{2}-76t+248t^2+26d\right).
$$
Here are details to reproduce the trace. Put $\Omega=\omega/2$, $c=1/12$, $x=u-c\Omega$, $y=v-c\Omega$, $q=47/48$, $r=t-1/48$, $h=4-2c$. Thus $x*x=h x$, and
$$
 s=\|x*y\|^2=d-t^2/3-4c(4t-ct)+2c^2(q+r).
$$
The primary fourth trace, with the scalar-line corrections, gives
$$
 \operatorname{tr} L_x^2 L_y^2
 =166h^2r+50s+(966q^2+1086r^2)/9.
$$
Indeed the corrections to the projected trace are $2(h^2r+s)/3+(q^2+r^2)/9$. Expanding $L_u-L_u^2=(c-c^2)I+(1-2c)L_x-L_x^2$ gives the uncorrected two-factor pairing $1127/2-172t+104t^2+50d$. The rank-one terms add $24(4t-d)+144t^2$. This yields the displayed formula. The common negative dimensions are 48128 for adjacent peaks, where $d=11/16$ by the triple product, and 47104 for perpendicular ones.

On a distinguished triple there is no joint sign pattern with exactly one minus. Suppose only $\tau_u$ is negative on a nonzero joint space. Choose an $L_v$-eigenvector $b$ in it, possible since all three signs fix $v$. In the fixed algebra of $\tau_v$, the sign $\sigma_v$ sends $u$ to $w$ and $b$ to $\pm b$. Hence $L_u b=b/8$ forces $L_w b=b/8$, a contradiction. Counting signed dimensions with one, two or three minuses, the single sum is $3\cdot96256$, twice the pair sum $3\cdot48128$. This forces the dimension with three minuses to vanish as well. Thus the distinguished triple relation holds everywhere.

The universal construction of $T$ gives a homomorphism $T\to\operatorname{Aut}(B_{\rm full})$ from these signs. It is faithful already on $H$ by nondegeneracy of $B$. The traces of a nonidentity sign are 4372 on $X$ and 276 on $W$, the second obtained from the perpendicular common negative dimension. Equivalently the action has the following complete list of multiplicities, indexed by characters $a\mapsto(-1)^{B(a,b)}$.

| Character label $b$ | Number of labels | Multiplicity | Energy space |
|---|---:|---:|---|
| Zero | 1 | 2452 | $A\oplus Z$ |
| Nonsingular | 496 | 256 | $H$ |
| Nonzero singular | 527 | 128 | $U$ |

To verify this table, for $a\in X$ the sum of signs over $b\in X$ is $496-2\cdot240=16$, and for $a\in W$ it is $496-2\cdot256=-16$. The sum over $W$ is minus one minus that sum for every nonzero $a$. These values reproduce the traces and the total dimension, hence determine multiplicities by character orthogonality. The full signs fix $A\oplus Z$ pointwise and the known $H$-eigenvalues realize exactly the nonsingular characters. The remaining space is $U$.

All steps after §1 are optional for the perpendicular pair argument. In particular the proof of the count of 496 peaks assumes no signed geometry of $U$.
