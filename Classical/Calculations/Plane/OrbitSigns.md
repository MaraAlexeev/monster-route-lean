# Six sign choices that the plane relations cannot detect

*AI-generated calculation for independent review · 15 December 2026 · [Main result](LineRigidity.md)*

*Notation and right actions are from [FromFlag.md](FromFlag.md), [Forced.md](Forced.md) and [SignLift.md](SignLift.md).*

Keep the point and star matrices, the Singer matrix $U$, all singleton cycles and the pair orientation. A **gauge** here means a change of basis that acts identically outside the octad symbols. Among invertible block-preserving changes of this kind commuting with $U$ and $\widehat Q$, the exact group is
$$
(C_2)^6.
$$
All 64 choices give different second matrices $V=G^{-1}XG$. They are simultaneously conjugate descriptions of one representation. They pass every matrix word equality involving $X,U,\widehat Q$ that the original solution passes. They also preserve the distinguished line, the unsigned conjugate translations and all periods on the marked symmetric vector. Thus even imposing all those equalities cannot determine the signed conjugates in this fixed basis.

The six signs act on 78 coordinates in total. A common reversal on all 78 is invariant under **every** signed permutation of the short symbols induced by a collineation acting on the stars. Even flag equivariance leaves this choice.

## 1. Where the ambiguity lives

Work with Pauli labels modulo the center, writing the operation as addition. Write $s(S)=\sum_{i\in S}s_i$ for a subset of the thirteen points, and $w_L=s(L)$ for a line. Since the stars have just the full-set relation, $s(S)$ determines $S$ up to complementation. Their span $T$ is a totally isotropic subspace of dimension twelve for the nondegenerate alternating commutator pairing, so $T^\perp=T$.

The 13 line incidence vectors have binary Gram matrix $J+I$ of rank twelve. They lie in the even subspace, on which passage to star labels is injective since thirteen is odd. Hence the $w_L$ span $T$.

At the marked line, $w_{L_0}=(\Omega,0)$ by the local star formula modulo the center. A short label pairs to one with this vector exactly when it is a singleton $W$. Thus a short label avoids singletons throughout its Singer orbit exactly when it belongs to $T$. Here we used that Singer rotation preserves the short set and sends each line to the next.

We will show that the short labels in $T$ are precisely
$$
s_i+s_j\quad (i\ne j),\qquad w_L+w_M\quad (L\ne M).
$$
Every orbit of the first kind meets a pair symbol. Every label of the second kind is an octad symbol.

## 2. The exclusion argument uses only small subsets of the plane

Suppose $s(S)$ is short, with $|S|\leq 6$ after complementation. Choose any line $L$ and rotate it to $L_0$. In the new coordinates set $A=S\setminus L_0$. The translation component of $s(S)$ has coefficient vector $A$ on the affine rows, up to adding $\Omega$ if $0\in S$. Thus the weight of the codeword $\sum_{i\in A}B_i$ must be $0,8,16$ or $24$.

Two configurations are impossible for $A$.

* A noncollinear triple has weight $3\cdot8-2\cdot 3\cdot4+4\cdot3=12$.
* Four affine points containing a collinear triple have weight $4\cdot8-2\cdot6\cdot4+4(4\cdot3+1)-8\cdot3=12$.

Indeed each pair of affine rows meets in four positions. A triple intersection contains the three infinity points and also its common line when collinear. Four affine rows share just the infinity points. Adding $\Omega$ preserves weight twelve. The exclusions hold with **any** line deleted.

The translation component is zero modulo $\Omega$ exactly when $S$ lies on the chosen line, since $|A|\le6<9$. For a short label in $T$ this is precisely the pair case. Its phase vanishes on every affine row. Two distinct positions have the same incidence pattern on those nine rows only if both are infinity points. The patterns for an affine point, a line and an infinity point are respectively a singleton, one of the twelve distinct affine triples, and the full set. For $i,j$ in the infinity triple, the two pair labels are $s_i+s_j$ and $s_i+s_j+w_{L_0}$. The latter is the sum of the stars of the other two points of $L_0$. Hence among subsets of a line exactly the two-point subsets work.

The remaining possibilities follow without enumerating orbits.

* Three noncollinear points have a disjoint line, violating the triple test.
* For four points off a common line, choose three noncollinear ones. A line through the fourth missing the chosen three exists because there are four lines through a point. Delete it.
* For five points containing a full line, delete a different line missing the fifth point. This leaves a collinear triple and the fifth point. If there is a collinear triple but no full line, join one of the two outside points to a member of the triple, avoiding the second outside point. This leaves a noncollinear triple. If there is no collinear triple, any secant leaves a noncollinear triple.
* Six points have a collinear triple since fifteen pairs cannot all lie on distinct lines. A full line and two extra points fail the four-point test by deleting a line through one extra point and avoiding the other. Otherwise delete a line containing three. The remaining three must be collinear. Their line and the first meet outside the set, so $S=L\mathbin\triangle M$.

The two lines in that last description are unique. Any other line contains at most two points of $S$.

## 3. Realizing all the survivors

Every star pair rotates to a pair of points on $L_0$, giving precisely the pair symbols of §2 on that line. To see that every line difference is short, rotate one constituent line to $L_0$. Let $M$ be the other, $r=M\cap L_0$ its infinity point, $A=M\setminus\{r\}$ and $F$ the six affine points outside $A$. Use sets of affine points also as coefficient masks.

The sum of the three rows for $A$ has weight sixteen. Its complement $d$ has coefficients $F$ and positions the six points $F$ together with the two other affine lines parallel to $M$. The three pair intersections in the formula for $\theta(A)$ are all $I\cup\{M\}$, with $I=L_0\setminus\{0\}$. Consequently
$$
\theta(d)=\theta(A)=[I\cup\{M\}]=
\begin{cases}
F+I & r=0,\\
F+\{r\} & r\ne0.
\end{cases}
$$
The last expressions denote phase masks on the twelve rows. For $r=0$ the affine stars on $A$ have cancelling phases because $A$ is one of the three distinguished triples. For $r\ne0$ they have combined phase $F$ because $A$ meets each distinguished triple once. Using $s_0=(\Omega,I)$ gives
$$
w_{L_0}+w_M =
\begin{cases}
(A,I)=D_{d,F} & r=0,\\
(F,F+\{r\})=D_{d,\varnothing} & r\ne0.
\end{cases}
$$
In the first case $|F|/2=3$ and $[F]$ is the affine mask $F$, as required for the positive octad label modulo the center. A line difference can never be a pair symbol at any rotation, by the six-point description and the pair test. It is never a singleton because it lies in $T$.

This proves the classification. There are $\binom{13}{2}=78$ line differences. Translation of the two line subscripts has six orbits of length thirteen indexed by their difference up to sign.

We can also locate these 78 coordinates among the octads. Two line differences use the same octad exactly when their affine masks agree up to complement among the nine affine points.

* A pair containing $L_0$ has an affine mask of size three. Its complement, of size six, comes from the two other parallel affine lines. This gives twelve doubletons. In each case the two line pairs are from a single pencil. Their differences up to sign are distinct because the four indices in a pencil are a translate of the plane difference set.
* A pair of nonparallel affine lines has a mask of size four. This mask determines the pair. In affine coordinates over $\mathbb F_3$, its four points sum to the intersection $c$, since each of the two pairs sums to $-c$. Joining $c$ to the four points recovers both lines. This gives 54 singletons.

Thus every exceptional cycle meets thirteen distinct octads. Their union meets 66 octads.

## 4. Exact commutant and effect on the signed action

On the octad space $\widehat Q$ acts diagonally by the characters of the short labels. These are all distinct since the commutator pairing is nondegenerate. Hence any commuting gauge is diagonal, with entries $\pm1$ over $\mathbb F_3$. Commutation with the signed permutation of $U$ means the signs are constant on its unsigned cycles. Any cycle meeting a singleton or a pair has prescribed sign $+1$. The six remaining cycles are independent. This proves the stated commutant for gauges supported on the octad subspace.

A nontrivial gauge cannot commute with $X$. On each octad every entry of $X$ is nonzero, so commutation would make the sign constant there. No octad is entirely made of the exceptional labels. For a fixed translation component in $T$, its affine coefficients determine which affine stars occur when we write the element using the twelve stars other than $s_0$. This leaves at most eight choices for the three infinity stars. Within one octad there are just two possible translation components, so at most sixteen of its 64 labels lie in $T$. Thus the 64 matrices are distinct.

Since $G$ commutes with $\widehat Q$ and $U$, evaluation of any word in the new matrices is just conjugation of the original evaluation by $G$. In particular $V^{-1}t_eV=G^{-1}Y_eG$ has the same tensor and unsigned actions. On an octad, a signed translation from $E$ to $E+A$ acquires the extra factor $G(E)G(E+A)$. A changed sign here violates the coherent signed action required by Forced.md, which is uniquely determined by the tensor block.

The full flag stabilizer together with Singer rotation leaves only the common sign among these six. On lines other than $L_0$ the flag stabilizer has two transitive classes, according as the line passes through the marked point or misses it. This follows by affine translations and the linear stabilizer of the marked direction. The unordered line pair with indices $0,1$ rotates to the pair with indices $12,0$. These represent the two classes, so all six signs agree. The resulting common reversal is invariant under any collineation permuting the star labels, since line differences are an intrinsic family.

## 5. A small control and the scope of the result

Take $e=B_1$, so $t_e=p_1$. On the six positive short representatives of $w_{L_1}+w_{L_j}$ for $j=2,\ldots,7$, check the signs of $V^{-1}p_1V$. In that order the prescribed signs are
$$
+,\ -,\ -,\ -,\ -,\ -.
$$
Each input represents one exceptional cycle. To see the signs and destinations directly, recall that $L_1$ passes through $P_0$. For $j\ne3$ among these six tests the two affine lines are nonparallel. The octad of their four-point mask contains the four affine points, no infinity points and the two other parallel lines in each of the two directions. Indeed these four lines meet the mask in one point each, which accounts for all eight positions. The row $B_1$ therefore meets this octad in two lines through $P_0$, and in two more lines if $P_1\in L_j$. The latter happens just for $j=2$ in the test list. The sign $(-1)^{|B_1\cap d|/2}$ is accordingly positive just there. The translation is nontrivial and these octads contain only one exceptional coordinate apiece.

For $j=3$ the two lines are parallel. The octad has six affine points and two lines through $P_0$, so its intersection with $B_1$ consists of those two lines. The sign is negative. The other exceptional label of this octad differs from the given one by $s_0$, since summing the four line labels through $P_0$ counts every other point once. Its phase difference $I$ has zero affine mask. But translation by the two line positions changes the affine phase on their six affine points, so cannot reach that other label.

All six destinations therefore leave the exceptional set. These six signs distinguish all 64 choices, or one sign suffices when the full flag symmetry is imposed. The adjacent [orbit_signs.py](orbit_signs.py) verifies the formulas, the orbit counts and these six tests.

The commutant statement concerns simultaneous changes of basis fixing the other summands pointwise. It does not claim that all solutions of a shorter list of global word relations arise by such a change.

There is a separate exact statement for purely local data. On an isolated octad assume the local powers and the prescribed **unsigned** translations for all twelve conjugates. Then every possible matrix is a diagonal conjugate of the stated Fourier matrix. Indeed, the restrictions span the even subsets modulo complements. Strip the known scalar from the diagonal $t_e$ to get the characters $M_A(E)=(-1)^{|A\cap E|}$. Their conjugates $P_A=V^{-1}M_AV$ now form a group with $P_AP_B=P_{A+B}$ acting by signed regular translations. Define $g(F)$ by $\delta_0 P_F=g(F)\delta_F$. The group law gives $\delta_F P_A=g(F)g(F+A)\delta_{F+A}$. Conjugating $V$ by the diagonal $g$ therefore gives the exact signed translations, preserving both local power laws. Forced.md §3 applies, giving $X$ on this block. Conversely each diagonal conjugate has the same unsigned translations and power laws. The all-constant sign is precisely the redundant choice per block.

Hence the first unsupported implication would be to infer exact signed compatibility in the given basis from unsigned data and word identities. The counterexamples concern that implication alone. They do not refute uniqueness up to simultaneous conjugacy.

## 6. Even an unrestricted simultaneous conjugacy gives no further matrices

Suppose $V=G^{-1}XG$ for some invertible $G$ over $\mathbb F_3$ commuting with $U$ and $\widehat Q$. The latter commutation is automatic if the same point and star words in the two moves recover exactly the same fixed point and star operators. Assume the singleton cycles and diagonal action agree with $X$. Allow the cycles at a pair to have the form
$$
aV=\alpha_{ij}b,\qquad bV=c,\qquad cV=\alpha_{ij}a
$$
in the notation of Forced.md. There is no initial assumption on the form of $G$.

* The Pauli central sign separates the tensor block. On that block $G=I\otimes B$ because all bit phases separate spin indices and the translations act transitively on them. Outside that block each short symbol carries its own distinct nontrivial character, so $G$ is diagonal on short symbols and preserves the symmetric subspace.
* The singleton cycles and $XG=GV$ force $B$ diagonal, with its entry $i$ equal to the sign of every $W_{d,i}$. Commuting with $U$ gives $BR=RB$, so entries agree across the support graph of $R$. This graph is connected, as checked below. Remove the common scalar from $G$. Then all Singer cycles meeting any singleton are fixed pointwise.
* Write $\lambda,\mu$ for the two signs of $G$ on $B_{ij},C_{ij}$. If they differ, $bG=\lambda c$, so $bGV$ lies in the symmetric block while $bXG=cG$ lies in the short block. Thus $\lambda=\mu$, and $cXG=cGV$ yields $aG=\lambda\alpha_{ij} a$. The diagonal matrices map to diagonal matrices because they are precisely the symmetric matrices fixed by either move $X$ or $V$.
* Consequently the eigenvalues $\lambda\alpha_{ij}$ must agree across the support graph on off-diagonal entries of the symmetric square of $R$. Indeed an edge from $ij$ to $kl$ has nonzero coefficient $R_{ik}R_{jl}+R_{jk}R_{il}$. Comparing $GU$ with $UG$ at this coefficient gives equality. This graph too is connected. Write $\gamma$ for the common sign.

The two graph checks are small finite calculations in [orbit_signs.py](orbit_signs.py) using the $24\times24$ matrix of FromFlag.md modulo three. Join two vertices whenever either direction has nonzero coefficient. Starting at position $1$ in the first graph and at $\{1,2\}$ in the second graph, the cumulative neighborhood sizes are respectively $1,20,24$ and $1,99,276$.

By §§1–3, among the pairs only the three pairs of infinity points can have $\lambda\ne1$. Their six symbols belong to six different Singer cycles because a star pair determines a unique joining line and rotates to the distinguished line exactly once. Thus $\alpha_{ij}=\gamma$ outside those three, and each infinity pair has its own choice $\alpha_{ij}=\gamma\lambda_{ij}$. Every such possibility occurs by taking $\gamma I$ on the symmetric block, the identity on the tensor block, and negating the two full star-pair cycles for each chosen infinity pair. Independently, one can use all six signs from §4. Nothing else can change the octad action, since the short block of $G$ now has every entry determined.

This gives $2^{10}$ distinct matrices when orientations are free. The common orientation on ordinary pairs and the three exceptional orientations are read off from the pair cycles. Once those four bits are fixed, the six octad-only choices are distinct by §4. If the distinguished line is preserved, Forced.md §4 imposes $\alpha_{ij}=1$ for all pairs. This sets $\gamma$ and all three $\lambda_{ij}$ equal to $1$, leaving exactly the original 64 matrices. This last result concerns matrices obtained by **simultaneous conjugacy**. The [line argument](LineRigidity.md) separately proves that every solution with the specified inputs is equivalent.
